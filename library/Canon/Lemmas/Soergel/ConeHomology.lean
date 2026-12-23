import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Canon.Lemmas.Soergel.CochainComplex
import Canon.Lemmas.Soergel.Bridge
import Canon.Lemmas.Soergel.Crossing

/-!
# The triply graded homology of a cone

For a homomorphism `f : A → B` of homological degree one with `d f + f d = 0`, the complex
`(A → B)` (`Soergel.BimoduleComplex.cone`) contains `B` as a subcomplex with quotient `A`.

* `Soergel.BimoduleComplex.coneShortComplex_shortExact`: the Hochschild cohomology groups of the
  terms of `B`, `(A → B)` and `A` form a short exact sequence of cochain complexes.
* `Soergel.HHH.exists_cone_exact`: the long exact sequence
  `⋯ → HHH B b → HHH (A → B) b → HHH A b → HHH B (b + 1) → ⋯` of triply graded homologies.
* `Soergel.HHH.IsEvenFree`, `Soergel.HHH.isEvenFree_cone`: the parity argument of Elias and
  Hogancamp (Proposition 2.14, for two terms). If the triply graded homologies of `A` and `B` are
  free of finite rank and vanish in odd homological degree, the same holds for `(A → B)`, and the
  ranks add up.
-/

open CategoryTheory

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N P : BimoduleComplex k n}

/-- The identity is a homomorphism of bimodules of homological degree zero. -/
theorem IsHom.refl (M : BimoduleComplex k n) : M.IsHom M 0 LinearMap.id :=
  ⟨fun _ => rfl, fun _ => rfl, fun a b m hm => by rwa [add_zero]⟩

/-- The composite of two homomorphisms of bimodules is a homomorphism of bimodules. -/
theorem IsHom.comp {p q r : ℤ} {f : M.carrier →ₗ[k] N.carrier} {g : N.carrier →ₗ[k] P.carrier}
    (hg : N.IsHom P q g) (hf : M.IsHom N p f) (h : p + q = r) : M.IsHom P r (g ∘ₗ f) := by
  subst h
  refine ⟨fun i => ?_, fun i => ?_, fun a b m hm => ?_⟩
  · rw [LinearMap.comp_assoc, hf.1 i, ← LinearMap.comp_assoc, hg.1 i, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, hf.2.1 i, ← LinearMap.comp_assoc, hg.2.1 i, LinearMap.comp_assoc]
  · have := hg.2.2 a (b + p) (f m) (hf.2.2 a b m hm)
    rwa [add_assoc] at this

/-- The sum of two homomorphisms of bimodules is a homomorphism of bimodules. -/
theorem IsHom.add {q : ℤ} {f g : M.carrier →ₗ[k] N.carrier} (hf : M.IsHom N q f)
    (hg : M.IsHom N q g) : M.IsHom N q (f + g) := by
  refine ⟨fun i => ?_, fun i => ?_, fun a b m hm => add_mem (hf.2.2 a b m hm) (hg.2.2 a b m hm)⟩
  · rw [LinearMap.add_comp, LinearMap.comp_add, hf.1 i, hg.1 i]
  · rw [LinearMap.add_comp, LinearMap.comp_add, hf.2.1 i, hg.2.1 i]

/-- The map induced on Hochschild cohomology by the identity is the identity. -/
theorem hochschildCohomologyMap_id (a j b : ℤ) (x : M.hochschildCohomology a j b) :
    hochschildCohomologyMap LinearMap.id (IsHom.refl M) a j b b (add_zero b) x = x := by
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  rfl

/-- The map induced on Hochschild cohomology by a composite is the composite of the induced
maps. -/
theorem hochschildCohomologyMap_comp {p q r : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    {g : N.carrier →ₗ[k] P.carrier} (hg : N.IsHom P q g) (hf : M.IsHom N p f) (h : p + q = r)
    (a j b b' b'' : ℤ) (hb : b + p = b') (hb' : b' + q = b'') (hb'' : b + r = b'')
    (x : M.hochschildCohomology a j b) :
    hochschildCohomologyMap (g ∘ₗ f) (hg.comp hf h) a j b b'' hb'' x =
      hochschildCohomologyMap g hg a j b' b'' hb' (hochschildCohomologyMap f hf a j b b' hb x) := by
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  rfl

/-- The map induced on Hochschild cohomology by a sum is the sum of the induced maps. -/
theorem hochschildCohomologyMap_add {q : ℤ} {f g : M.carrier →ₗ[k] N.carrier}
    (hf : M.IsHom N q f) (hg : M.IsHom N q g) (a j b b' : ℤ) (hb : b + q = b')
    (x : M.hochschildCohomology a j b) :
    hochschildCohomologyMap (f + g) (hf.add hg) a j b b' hb x =
      hochschildCohomologyMap f hf a j b b' hb x + hochschildCohomologyMap g hg a j b b' hb x := by
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  rfl

/-- The maps induced on Hochschild cohomology by equal homomorphisms are equal. -/
theorem hochschildCohomologyMap_congr {q : ℤ} {f g : M.carrier →ₗ[k] N.carrier}
    (hf : M.IsHom N q f) (hg : M.IsHom N q g) (h : f = g) (a j b b' : ℤ) (hb : b + q = b')
    (x : M.hochschildCohomology a j b) :
    hochschildCohomologyMap f hf a j b b' hb x = hochschildCohomologyMap g hg a j b b' hb x := by
  subst h
  rfl

/-- If `g ∘ f` is the identity, so is the composite of the maps induced on Hochschild
cohomology. -/
theorem hochschildCohomologyMap_leftInverse {f : M.carrier →ₗ[k] N.carrier}
    {g : N.carrier →ₗ[k] M.carrier} (hf : M.IsHom N 0 f) (hg : N.IsHom M 0 g)
    (h : g ∘ₗ f = LinearMap.id) (a j b : ℤ) (x : M.hochschildCohomology a j b) :
    hochschildCohomologyMap g hg a j b b (add_zero b)
      (hochschildCohomologyMap f hf a j b b (add_zero b) x) = x := by
  rw [← hochschildCohomologyMap_comp hg hf (add_zero 0) a j b b b (add_zero b) (add_zero b)
    (add_zero b), hochschildCohomologyMap_congr _ (IsHom.refl M) h, hochschildCohomologyMap_id]

/-- The morphism of the cochain complexes of Hochschild cohomology groups induced by a chain map
of complexes of graded bimodules. -/
def hochschildComplexMap (f : M.carrier →ₗ[k] N.carrier) (hf : M.IsHom N 0 f)
    (hfd : f ∘ₗ M.d = N.d ∘ₗ f) (a j : ℤ) : M.hochschildComplex a j ⟶ N.hochschildComplex a j where
  f b := ModuleCat.ofHom (hochschildCohomologyMap f hf a j b b (add_zero b))
  comm' b b' hbb' := by
    have h : b + 1 = b' := hbb'
    ext x
    have h1 := LinearMap.congr_fun (M.hochschildComplex_d a j b b' h) x
    have h2 := LinearMap.congr_fun (N.hochschildComplex_d a j b b' h)
      (hochschildCohomologyMap f hf a j b b (add_zero b) x)
    change ((N.hochschildComplex a j).d b b').hom
        (hochschildCohomologyMap f hf a j b b (add_zero b) x) =
      hochschildCohomologyMap f hf a j b' b' (add_zero b')
        (((M.hochschildComplex a j).d b b').hom x)
    rw [h1, h2]
    exact (hochschildCohomologyMap_hochschildMap f hf hfd a j b b' h x).symm

section Cone

variable (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f)
  (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0)

/-- The inclusion of `B` in the complex `(A → B)` is a homomorphism of bimodules. -/
theorem isHom_coneInr : B.IsHom (cone A B f hf hd) 0 (coneInr A B f hf hd) :=
  (isBimodHom_zero_iff_isHom 0 _).1 (isBimodHom_coneInr A B f hf hd)

/-- The projection of the complex `(A → B)` onto `A` is a homomorphism of bimodules. -/
theorem isHom_coneFst : (cone A B f hf hd).IsHom A 0 (coneFst A B f hf hd) :=
  (isBimodHom_zero_iff_isHom 0 _).1 (isBimodHom_coneFst A B f hf hd)

/-- The inclusion of `A` in the complex `(A → B)` is a homomorphism of bimodules. -/
theorem isHom_coneInl : A.IsHom (cone A B f hf hd) 0 (coneInl A B f hf hd) :=
  (isBimodHom_zero_iff_isHom 0 _).1 (isBimodHom_coneInl A B f hf hd)

/-- The projection of the complex `(A → B)` onto `B` is a homomorphism of bimodules. -/
theorem isHom_coneSnd : (cone A B f hf hd).IsHom B 0 (coneSnd A B f hf hd) :=
  (isBimodHom_zero_iff_isHom 0 _).1 (isBimodHom_coneSnd A B f hf hd)

/-- The inclusion of `B` in the complex `(A → B)` is a chain map. -/
theorem coneInr_comp_d :
    coneInr A B f hf hd ∘ₗ B.d = (cone A B f hf hd).d ∘ₗ coneInr A B f hf hd := by
  refine LinearMap.ext fun m => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cone_d_apply]
  simp

/-- The projection of the complex `(A → B)` onto `A` is a chain map. -/
theorem coneFst_comp_d :
    coneFst A B f hf hd ∘ₗ (cone A B f hf hd).d = A.d ∘ₗ coneFst A B f hf hd := by
  refine LinearMap.ext fun m => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cone_d_apply]
  simp

/-- The sequence `B → (A → B) → A` of the cochain complexes of Hochschild cohomology groups, in a
fixed internal degree and Hochschild degree. -/
def coneShortComplex (a j : ℤ) : ShortComplex (CochainComplex (ModuleCat k) ℤ) :=
  ShortComplex.mk
    (hochschildComplexMap (coneInr A B f hf hd) (isHom_coneInr A B f hf hd)
      (coneInr_comp_d A B f hf hd) a j)
    (hochschildComplexMap (coneFst A B f hf hd) (isHom_coneFst A B f hf hd)
      (coneFst_comp_d A B f hf hd) a j)
    (by
      ext b x
      change hochschildCohomologyMap (coneFst A B f hf hd) (isHom_coneFst A B f hf hd) a j b b
        (add_zero b) (hochschildCohomologyMap (coneInr A B f hf hd) (isHom_coneInr A B f hf hd)
          a j b b (add_zero b) x) = 0
      obtain ⟨φ, rfl⟩ := B.hochschildClass_surjective a j b x
      rw [hochschildCohomologyMap_hochschildClass, hochschildCohomologyMap_hochschildClass,
        hochschildClass_eq_zero_iff]
      refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero]
      rfl)

/-- The sequence `B → (A → B) → A` of the cochain complexes of Hochschild cohomology groups is
short exact. -/
theorem coneShortComplex_shortExact (a j : ℤ) :
    (coneShortComplex A B f hf hd a j).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun b => ?_
  have h1 : ∀ x : B.hochschildCohomology a j b,
      hochschildCohomologyMap (coneSnd A B f hf hd) (isHom_coneSnd A B f hf hd) a j b b
        (add_zero b) (hochschildCohomologyMap (coneInr A B f hf hd) (isHom_coneInr A B f hf hd)
          a j b b (add_zero b) x) = x :=
    hochschildCohomologyMap_leftInverse _ _ rfl a j b
  have h2 : ∀ x : A.hochschildCohomology a j b,
      hochschildCohomologyMap (coneFst A B f hf hd) (isHom_coneFst A B f hf hd) a j b b
        (add_zero b) (hochschildCohomologyMap (coneInl A B f hf hd) (isHom_coneInl A B f hf hd)
          a j b b (add_zero b) x) = x :=
    hochschildCohomologyMap_leftInverse _ _ rfl a j b
  have h3 : ∀ z : (cone A B f hf hd).hochschildCohomology a j b,
      hochschildCohomologyMap (coneInl A B f hf hd) (isHom_coneInl A B f hf hd) a j b b
          (add_zero b) (hochschildCohomologyMap (coneFst A B f hf hd)
            (isHom_coneFst A B f hf hd) a j b b (add_zero b) z) +
        hochschildCohomologyMap (coneInr A B f hf hd) (isHom_coneInr A B f hf hd) a j b b
          (add_zero b) (hochschildCohomologyMap (coneSnd A B f hf hd)
            (isHom_coneSnd A B f hf hd) a j b b (add_zero b) z) = z := by
    intro z
    rw [← hochschildCohomologyMap_comp (isHom_coneInl A B f hf hd) (isHom_coneFst A B f hf hd)
        (add_zero 0) a j b b b (add_zero b) (add_zero b) (add_zero b),
      ← hochschildCohomologyMap_comp (isHom_coneInr A B f hf hd) (isHom_coneSnd A B f hf hd)
        (add_zero 0) a j b b b (add_zero b) (add_zero b) (add_zero b),
      ← hochschildCohomologyMap_add,
      hochschildCohomologyMap_congr _ (IsHom.refl _)
        (LinearMap.ext (coneInl_coneFst_add_coneInr_coneSnd A B f hf hd)),
      hochschildCohomologyMap_id]
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro z hz
    refine ⟨hochschildCohomologyMap (coneSnd A B f hf hd) (isHom_coneSnd A B f hf hd) a j b b
      (add_zero b) z, ?_⟩
    have hz' : hochschildCohomologyMap (coneFst A B f hf hd) (isHom_coneFst A B f hf hd) a j b b
        (add_zero b) z = 0 := hz
    have := h3 z
    rw [hz', map_zero, zero_add] at this
    exact this
  · rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    have hxy' : hochschildCohomologyMap (coneInr A B f hf hd) (isHom_coneInr A B f hf hd) a j b b
        (add_zero b) x = hochschildCohomologyMap (coneInr A B f hf hd)
        (isHom_coneInr A B f hf hd) a j b b (add_zero b) y := hxy
    rw [← h1 x, ← h1 y, hxy']
  · rw [ModuleCat.epi_iff_surjective]
    intro x
    exact ⟨hochschildCohomologyMap (coneInl A B f hf hd) (isHom_coneInl A B f hf hd) a j b b
      (add_zero b) x, h2 x⟩

end Cone

end BimoduleComplex

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A linear map conjugated by two linear equivalences, composed with the inverse of the first
one. -/
theorem conj_comp_symm {X Y X' Y' : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
    (e₁ : X' ≃ₗ[k] X) (e₂ : Y' ≃ₗ[k] Y) (φ : X →ₗ[k] Y) :
    (e₂.symm.toLinearMap ∘ₗ φ ∘ₗ e₁.toLinearMap) ∘ₗ e₁.symm.toLinearMap =
      e₂.symm.toLinearMap ∘ₗ φ := by
  ext x
  simp

/-- **The long exact sequence of a cone.** For a homomorphism `f : A → B` of homological degree
one with `d f + f d = 0`, the triply graded homologies of `B`, of the complex `(A → B)` and of
`A` sit, in every internal degree `a` and Hochschild degree `j`, in a long exact sequence
`⋯ → HHH B b → HHH (A → B) b → HHH A b → HHH B (b + 1) → ⋯`. -/
theorem HHH.exists_cone_exact (A B : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier)
    (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (a j : ℤ) :
    ∃ (α : ∀ b, HHH B a j b →ₗ[k] HHH (cone A B f hf hd) a j b)
      (β : ∀ b, HHH (cone A B f hf hd) a j b →ₗ[k] HHH A a j b)
      (δ : ∀ b, HHH A a j b →ₗ[k] HHH B a j (b + 1)),
      (∀ b, Function.Exact (α b) (β b)) ∧ (∀ b, Function.Exact (β b) (δ b)) ∧
        ∀ b, Function.Exact (δ b) (α (b + 1)) := by
  have hS := coneShortComplex_shortExact A B f hf hd a j
  let eA : ∀ b, HHH A a j b ≃ₗ[k] (A.hochschildComplex a j).homology b := fun b =>
    (HHH.nonempty_linearEquiv_homology A a j b).some
  let eB : ∀ b, HHH B a j b ≃ₗ[k] (B.hochschildComplex a j).homology b := fun b =>
    (HHH.nonempty_linearEquiv_homology B a j b).some
  let eC : ∀ b, HHH (cone A B f hf hd) a j b ≃ₗ[k]
      ((cone A B f hf hd).hochschildComplex a j).homology b := fun b =>
    (HHH.nonempty_linearEquiv_homology (cone A B f hf hd) a j b).some
  let φ : ∀ b, (B.hochschildComplex a j).homology b →ₗ[k]
      ((cone A B f hf hd).hochschildComplex a j).homology b := fun b =>
    (HomologicalComplex.homologyMap (coneShortComplex A B f hf hd a j).f b).hom
  let ψ : ∀ b, ((cone A B f hf hd).hochschildComplex a j).homology b →ₗ[k]
      (A.hochschildComplex a j).homology b := fun b =>
    (HomologicalComplex.homologyMap (coneShortComplex A B f hf hd a j).g b).hom
  let χ : ∀ b, (A.hochschildComplex a j).homology b →ₗ[k]
      (B.hochschildComplex a j).homology (b + 1) := fun b => (hS.δ b (b + 1) rfl).hom
  refine ⟨fun b => (eC b).symm.toLinearMap ∘ₗ φ b ∘ₗ (eB b).toLinearMap,
    fun b => (eA b).symm.toLinearMap ∘ₗ ψ b ∘ₗ (eC b).toLinearMap,
    fun b => (eB (b + 1)).symm.toLinearMap ∘ₗ χ b ∘ₗ (eA b).toLinearMap,
    fun b => ?_, fun b => ?_, fun b => ?_⟩
  · have h : Function.Exact (φ b) (ψ b) :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hS.homology_exact₂ b)
    exact Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := (eB b).symm) (e₂ := (eC b).symm)
      (e₃ := (eA b).symm) (conj_comp_symm (eB b) (eC b) (φ b))
      (conj_comp_symm (eC b) (eA b) (ψ b)) h
  · have h : Function.Exact (ψ b) (χ b) :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (hS.homology_exact₃ b (b + 1) rfl)
    exact Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := (eC b).symm) (e₂ := (eA b).symm)
      (e₃ := (eB (b + 1)).symm) (conj_comp_symm (eC b) (eA b) (ψ b))
      (conj_comp_symm (eA b) (eB (b + 1)) (χ b)) h
  · have h : Function.Exact (χ b) (φ (b + 1)) :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (hS.homology_exact₁ b (b + 1) rfl)
    exact Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := (eA b).symm)
      (e₂ := (eB (b + 1)).symm) (e₃ := (eC (b + 1)).symm)
      (conj_comp_symm (eA b) (eB (b + 1)) (χ b))
      (conj_comp_symm (eB (b + 1)) (eC (b + 1)) (φ (b + 1))) h

/-- The middle term of a short exact sequence of modules whose outer terms are free of finite
rank is free of finite rank, and the ranks add up. -/
theorem free_finite_finrank_of_shortExact [Nontrivial k] {X Y Z : Type*} [AddCommGroup X]
    [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z] {α : X →ₗ[k] Y} {β : Y →ₗ[k] Z}
    (hα : Function.Injective α) (hβ : Function.Surjective β) (h : Function.Exact α β)
    [Module.Free k X] [Module.Finite k X] [Module.Free k Z] [Module.Finite k Z] :
    Module.Free k Y ∧ Module.Finite k Y ∧
      Module.finrank k Y = Module.finrank k X + Module.finrank k Z := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property β LinearMap.id hβ
  obtain ⟨e, -⟩ := h.splitSurjectiveEquiv hα ⟨l, hl⟩
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, by
    rw [e.finrank_eq, Module.finrank_prod]⟩

/-- The triply graded homology of `M` is *even and free*: in every tridegree it is a free module
of finite rank, and it vanishes in every odd homological degree. -/
def HHH.IsEvenFree (M : BimoduleComplex k n) : Prop :=
  ∀ a j b : ℤ, Module.Free k (HHH M a j b) ∧ Module.Finite k (HHH M a j b) ∧
    (Odd b → Subsingleton (HHH M a j b))

/-- **The parity argument** (Elias–Hogancamp, Proposition 2.14, for two terms). If the triply
graded homologies of `A` and of `B` are even and free, then so is that of the complex `(A → B)`,
and in every tridegree its rank is the sum of the ranks of those of `A` and of `B`. -/
theorem HHH.isEvenFree_cone [Nontrivial k] (A B : BimoduleComplex k n)
    (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0)
    (hA : HHH.IsEvenFree A) (hB : HHH.IsEvenFree B) :
    HHH.IsEvenFree (cone A B f hf hd) ∧
      ∀ a j b : ℤ, Module.finrank k (HHH (cone A B f hf hd) a j b) =
        Module.finrank k (HHH B a j b) + Module.finrank k (HHH A a j b) := by
  have key : ∀ a j b : ℤ, (Module.Free k (HHH (cone A B f hf hd) a j b) ∧
      Module.Finite k (HHH (cone A B f hf hd) a j b) ∧
      Module.finrank k (HHH (cone A B f hf hd) a j b) =
        Module.finrank k (HHH B a j b) + Module.finrank k (HHH A a j b)) ∧
      (Odd b → Subsingleton (HHH (cone A B f hf hd) a j b)) := by
    intro a j b
    obtain ⟨α, β, δ, h1, h2, h3⟩ := HHH.exists_cone_exact A B f hf hd a j
    have hδ : ∀ b (x : HHH A a j b), δ b x = 0 := by
      intro b x
      rcases Int.even_or_odd b with hb | hb
      · have := (hB a j (b + 1)).2.2 hb.add_one
        exact Subsingleton.elim _ _
      · have := (hA a j b).2.2 hb
        rw [Subsingleton.elim x 0, map_zero]
    have hβ : Function.Surjective (β b) := fun z => (h2 b z).1 (hδ b z)
    have hα : Function.Injective (α b) := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by ring⟩
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨z, rfl⟩ := (h3 b' x).1 hx
      exact hδ b' z
    have i1 := (hA a j b).1
    have i2 := (hA a j b).2.1
    have i3 := (hB a j b).1
    have i4 := (hB a j b).2.1
    refine ⟨free_finite_finrank_of_shortExact hα hβ (h1 b), fun hb => ?_⟩
    have hA' := (hA a j b).2.2 hb
    have hB' := (hB a j b).2.2 hb
    refine ⟨fun y y' => ?_⟩
    have h0 : ∀ y : HHH (cone A B f hf hd) a j b, y = 0 := by
      intro y
      obtain ⟨x, rfl⟩ := (h1 b y).1 (Subsingleton.elim _ _)
      rw [Subsingleton.elim x 0, map_zero]
    rw [h0 y, h0 y']
  exact ⟨fun a j b => ⟨(key a j b).1.1, (key a j b).1.2.1, (key a j b).2⟩,
    fun a j b => (key a j b).1.2.2⟩

end Soergel
