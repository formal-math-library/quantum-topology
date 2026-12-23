import Canon.Lemmas.Soergel.Crossing
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.FiniteType

/-!
# Hochschild cohomology of the Soergel bimodule on two strands

This file prepares the computation of the triply graded homology of the braids `σ_1^m` on two
strands, whose minimal complexes have the shape `B → B → ⋯ → B → R` with `B = R ⊗_{R^s} R (1)`.

* `Soergel.BimoduleComplex.cohomologyMap`: a homogeneous map of bimodules induces a map on
  Hochschild cohomology; `Soergel.BimoduleComplex.sliceEquiv`: a bimodule summand of a complex
  which is all of the complex in one homological degree has the Hochschild cohomology of the
  complex in that degree, and the differential of the complex induces the map induced by its
  component (`Soergel.BimoduleComplex.hochschildMap_cohomologyMap`).
* `Soergel.quotientRangeEquivHHHOfEqZero`, `Soergel.sliceEquivHHH`,
  `Soergel.subsingleton_HHH_of_injective_cohomologyMap`: the triply graded homology of a complex
  in one homological degree, from the maps induced on Hochschild cohomology by the components of
  the differential into and out of that degree.
* On two strands, over any commutative ring: the multiplication `B → R` and the map `R → B`,
  `1 ↦ x_0 ⊗ 1 - 1 ⊗ x_1`, are injective on Hochschild cohomology, with cokernels the triply
  graded homologies of the positive and of the negative crossing
  (`Soergel.Crossing.quotientRangeMulMapEquiv`, `Soergel.Crossing.quotientRangeUnitMapEquiv`);
  hence the Hochschild cohomology of `B` is free of finite rank in every degree
  (`Soergel.Crossing.finrank_hochschildCohomology_soergel`), the multiplication by
  `x_0 ⊗ 1 - 1 ⊗ x_1` on `B` is injective on Hochschild cohomology with a free cokernel of known
  rank (`Soergel.Crossing.finrank_quotient_range_unitMap_comp_mulMap`), and the multiplication by
  `x_0 ⊗ 1 - 1 ⊗ x_0` induces zero (`Soergel.Crossing.cohomologyMap_theta_zero`).
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

section Extension

variable {k : Type} [CommRing k] {A B C : Type} [AddCommGroup A] [Module k A] [AddCommGroup B]
  [Module k B] [AddCommGroup C] [Module k C]

/-- A module with an injective map from a module `A` whose cokernel is projective is the product
of `A` and the cokernel. -/
theorem nonempty_linearEquiv_prod_of_injective (f : A →ₗ[k] B) (hf : Function.Injective f)
    [Module.Projective k (B ⧸ LinearMap.range f)] :
    Nonempty (B ≃ₗ[k] A × (B ⧸ LinearMap.range f)) := by
  obtain ⟨l, hl⟩ := LinearMap.exists_rightInverse_of_surjective (LinearMap.range f).mkQ
    (Submodule.range_mkQ _)
  have hex : Function.Exact f (LinearMap.range f).mkQ := by
    intro y
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  exact ⟨(hex.splitSurjectiveEquiv hf ⟨l, hl⟩).1⟩

/-- A module with an injective map from a free module whose cokernel is free is free. -/
theorem free_of_injective_of_free_quotient (f : A →ₗ[k] B) (hf : Function.Injective f)
    [Module.Free k A] [Module.Free k (B ⧸ LinearMap.range f)] : Module.Free k B := by
  obtain ⟨e⟩ := nonempty_linearEquiv_prod_of_injective f hf
  exact Module.Free.of_equiv e.symm

/-- A module with a map from a finitely generated module whose cokernel is finitely generated
is finitely generated. -/
theorem finite_of_injective_of_finite_quotient (f : A →ₗ[k] B) (hf : Function.Injective f)
    [Module.Finite k A] [Module.Free k (B ⧸ LinearMap.range f)]
    [Module.Finite k (B ⧸ LinearMap.range f)] : Module.Finite k B := by
  obtain ⟨e⟩ := nonempty_linearEquiv_prod_of_injective f hf
  exact Module.Finite.equiv e.symm

/-- The rank of a module with an injective map from a free module of finite rank whose cokernel
is free of finite rank is the sum of the two ranks. -/
theorem finrank_of_injective_of_free_quotient [Nontrivial k] (f : A →ₗ[k] B)
    (hf : Function.Injective f) [Module.Free k A] [Module.Finite k A]
    [Module.Free k (B ⧸ LinearMap.range f)] [Module.Finite k (B ⧸ LinearMap.range f)] :
    Module.finrank k B = Module.finrank k A + Module.finrank k (B ⧸ LinearMap.range f) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_prod_of_injective f hf
  rw [e.finrank_eq, Module.finrank_prod]

variable (f : A →ₗ[k] B) (g : B →ₗ[k] C)

/-- The map from the cokernel of `f` to the cokernel of `g ∘ f` induced by `g`. -/
def cokerMap : (B ⧸ LinearMap.range f) →ₗ[k] (C ⧸ LinearMap.range (g ∘ₗ f)) :=
  (LinearMap.range f).mapQ (LinearMap.range (g ∘ₗ f)) g (by
    rintro _ ⟨a, rfl⟩
    exact ⟨a, rfl⟩)

/-- The map induced by an injective map `g` from the cokernel of `f` to the cokernel of `g ∘ f`
is injective. -/
theorem cokerMap_injective (hg : Function.Injective g) : Function.Injective (cokerMap f g) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | _ b =>
    rw [cokerMap, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨a, ha⟩ := hx
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨a, hg ha⟩

/-- The image of the cokernel of `f` in the cokernel of `g ∘ f` is the image of the range
of `g`. -/
theorem range_cokerMap :
    LinearMap.range (cokerMap f g) =
      (LinearMap.range g).map (LinearMap.range (g ∘ₗ f)).mkQ := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Submodule.Quotient.induction_on with
    | _ b => exact ⟨g b, ⟨b, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨Submodule.Quotient.mk b, rfl⟩

/-- The cokernel of the map from the cokernel of `f` to the cokernel of `g ∘ f` is the cokernel
of `g`. -/
def quotientRangeCokerMapEquiv :
    ((C ⧸ LinearMap.range (g ∘ₗ f)) ⧸ LinearMap.range (cokerMap f g)) ≃ₗ[k]
      (C ⧸ LinearMap.range g) :=
  (Submodule.quotEquivOfEq _ _ (range_cokerMap f g)).trans
    (Submodule.quotientQuotientEquivQuotient (LinearMap.range (g ∘ₗ f)) (LinearMap.range g) (by
      rintro _ ⟨a, rfl⟩
      exact ⟨f a, rfl⟩))

/-- If `g` is injective and the cokernels of `f` and of `g` are free, then the cokernel of
`g ∘ f` is free. -/
theorem free_quotient_range_comp (hg : Function.Injective g)
    [Module.Free k (B ⧸ LinearMap.range f)] [Module.Free k (C ⧸ LinearMap.range g)] :
    Module.Free k (C ⧸ LinearMap.range (g ∘ₗ f)) := by
  have : Module.Free k ((C ⧸ LinearMap.range (g ∘ₗ f)) ⧸ LinearMap.range (cokerMap f g)) :=
    Module.Free.of_equiv (quotientRangeCokerMapEquiv f g).symm
  exact free_of_injective_of_free_quotient (cokerMap f g) (cokerMap_injective f g hg)

/-- If `g` is injective and the cokernels of `f` and of `g` are free and finitely generated,
then the cokernel of `g ∘ f` is finitely generated. -/
theorem finite_quotient_range_comp (hg : Function.Injective g)
    [Module.Finite k (B ⧸ LinearMap.range f)] [Module.Free k (C ⧸ LinearMap.range g)]
    [Module.Finite k (C ⧸ LinearMap.range g)] :
    Module.Finite k (C ⧸ LinearMap.range (g ∘ₗ f)) := by
  have : Module.Free k ((C ⧸ LinearMap.range (g ∘ₗ f)) ⧸ LinearMap.range (cokerMap f g)) :=
    Module.Free.of_equiv (quotientRangeCokerMapEquiv f g).symm
  have : Module.Finite k ((C ⧸ LinearMap.range (g ∘ₗ f)) ⧸ LinearMap.range (cokerMap f g)) :=
    Module.Finite.equiv (quotientRangeCokerMapEquiv f g).symm
  exact finite_of_injective_of_finite_quotient (cokerMap f g) (cokerMap_injective f g hg)

/-- If `g` is injective and the cokernels of `f` and of `g` are free of finite rank, then the
rank of the cokernel of `g ∘ f` is the sum of their ranks. -/
theorem finrank_quotient_range_comp [Nontrivial k] (hg : Function.Injective g)
    [Module.Free k (B ⧸ LinearMap.range f)] [Module.Finite k (B ⧸ LinearMap.range f)]
    [Module.Free k (C ⧸ LinearMap.range g)] [Module.Finite k (C ⧸ LinearMap.range g)] :
    Module.finrank k (C ⧸ LinearMap.range (g ∘ₗ f)) =
      Module.finrank k (B ⧸ LinearMap.range f) + Module.finrank k (C ⧸ LinearMap.range g) := by
  have : Module.Free k ((C ⧸ LinearMap.range (g ∘ₗ f)) ⧸ LinearMap.range (cokerMap f g)) :=
    Module.Free.of_equiv (quotientRangeCokerMapEquiv f g).symm
  have : Module.Finite k ((C ⧸ LinearMap.range (g ∘ₗ f)) ⧸ LinearMap.range (cokerMap f g)) :=
    Module.Finite.equiv (quotientRangeCokerMapEquiv f g).symm
  rw [finrank_of_injective_of_free_quotient (cokerMap f g) (cokerMap_injective f g hg),
    (quotientRangeCokerMapEquiv f g).finrank_eq]

end Extension

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N P : BimoduleComplex k n}

/-- Composition with a homogeneous map of bimodules commutes with the Koszul differentials. -/
theorem compLeft_koszulD_of_isBimodHom {s t : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N s t f) (φ : Finset (Fin n) → M.carrier) :
    LinearMap.compLeft f (Finset (Fin n)) (M.koszulD φ) =
      N.koszulD (LinearMap.compLeft f (Finset (Fin n)) φ) := by
  funext I
  rw [LinearMap.compLeft_apply, Function.comp_apply, koszulD_apply, koszulD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, theta_apply, theta_apply, map_sub, hf.xl, hf.xr]
  rfl

/-- Composition with a map of bimodules of bidegree `(s, t)` maps the Koszul cochains of
bidegree `(a, b)` to those of bidegree `(a + s, b + t)`. -/
theorem compLeft_mem_hochschildCochain_of_isBimodHom {s t : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N s t f) {a j b a' b' : ℤ} (ha : a + s = a') (hb : b + t = b')
    {φ : Finset (Fin n) → M.carrier} (hφ : φ ∈ M.hochschildCochain a j b) :
    LinearMap.compLeft f (Finset (Fin n)) φ ∈ N.hochschildCochain a' j b' := by
  subst ha hb
  intro I
  refine ⟨?_, fun hI => ?_⟩
  · have h := hf.mem _ _ _ (hφ I).1
    rwa [show a + 2 * j + s = a + s + 2 * j by ring] at h
  · rw [LinearMap.compLeft_apply, Function.comp_apply, (hφ I).2 hI, map_zero]

/-- Composition with a homogeneous map of bimodules maps cocycles to cocycles. -/
theorem compLeft_mem_hochschildCocycle_of_isBimodHom {s t : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N s t f) {a j b a' b' : ℤ} (ha : a + s = a') (hb : b + t = b')
    (φ : Finset (Fin n) → M.carrier) (hφ : φ ∈ M.hochschildCocycle a j b) :
    LinearMap.compLeft f (Finset (Fin n)) φ ∈ N.hochschildCocycle a' j b' := by
  have h1 := (Submodule.mem_inf.mp hφ).1
  have h2 : M.koszulD φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
  refine Submodule.mem_inf.mpr ⟨compLeft_mem_hochschildCochain_of_isBimodHom hf ha hb h1, ?_⟩
  rw [LinearMap.mem_ker, ← compLeft_koszulD_of_isBimodHom hf, h2, map_zero]

/-- Composition with a homogeneous map of bimodules maps coboundaries to coboundaries. -/
theorem compLeft_mem_hochschildCoboundary_of_isBimodHom {s t : ℤ}
    {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N s t f) {a j b a' b' : ℤ}
    (ha : a + s = a') (hb : b + t = b') (φ : Finset (Fin n) → M.carrier)
    (hφ : φ ∈ M.hochschildCoboundary a j b) :
    LinearMap.compLeft f (Finset (Fin n)) φ ∈ N.hochschildCoboundary a' j b' := by
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  exact ⟨LinearMap.compLeft f (Finset (Fin n)) ψ,
    compLeft_mem_hochschildCochain_of_isBimodHom hf ha hb hψ,
    (compLeft_koszulD_of_isBimodHom hf ψ).symm⟩

/-- The map induced on Hochschild cohomology by a map of bimodules of bidegree `(s, t)`, from
bidegree `(a, b)` to bidegree `(a', b') = (a + s, b + t)`. -/
def cohomologyMap {s t : ℤ} (f : M.carrier →ₗ[k] N.carrier) (hf : IsBimodHom M N s t f)
    (a j b a' b' : ℤ) (ha : a + s = a') (hb : b + t = b') :
    M.hochschildCohomology a j b →ₗ[k] N.hochschildCohomology a' j b' :=
  Submodule.mapQ _ _
    ((LinearMap.compLeft f (Finset (Fin n))).restrict
      (p := M.hochschildCocycle a j b) (q := N.hochschildCocycle a' j b')
      (compLeft_mem_hochschildCocycle_of_isBimodHom hf ha hb))
    (fun φ hφ => compLeft_mem_hochschildCoboundary_of_isBimodHom hf ha hb φ.1 hφ)

/-- The induced map sends the class of a cocycle to the class of its composite with the map of
bimodules. -/
theorem cohomologyMap_hochschildClass {s t : ℤ} (f : M.carrier →ₗ[k] N.carrier)
    (hf : IsBimodHom M N s t f) (a j b a' b' : ℤ) (ha : a + s = a') (hb : b + t = b')
    (φ : M.hochschildCocycle a j b) :
    cohomologyMap f hf a j b a' b' ha hb (M.hochschildClass a j b φ) =
      N.hochschildClass a' j b' ⟨LinearMap.compLeft f (Finset (Fin n)) φ.1,
        compLeft_mem_hochschildCocycle_of_isBimodHom hf ha hb φ.1 φ.2⟩ :=
  rfl

/-- The maps induced on Hochschild cohomology compose. -/
theorem cohomologyMap_cohomologyMap {s t s' t' s'' t'' : ℤ} (f : M.carrier →ₗ[k] N.carrier)
    (hf : IsBimodHom M N s t f) (g : N.carrier →ₗ[k] P.carrier) (hg : IsBimodHom N P s' t' g)
    (hgf : IsBimodHom M P s'' t'' (g ∘ₗ f)) (a j b a' b' a'' b'' : ℤ) (ha : a + s = a')
    (hb : b + t = b') (ha' : a' + s' = a'') (hb' : b' + t' = b'') (ha'' : a + s'' = a'')
    (hb'' : b + t'' = b'') (x : M.hochschildCohomology a j b) :
    cohomologyMap g hg a' j b' a'' b'' ha' hb' (cohomologyMap f hf a j b a' b' ha hb x) =
      cohomologyMap (g ∘ₗ f) hgf a j b a'' b'' ha'' hb'' x := by
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  rfl

/-- If `inc' ∘ g = d ∘ inc` for maps of bimodules `inc`, `inc'` into a complex `M` and a map of
bimodules `g` between their sources, then on Hochschild cohomology the map induced by the
differential of `M` after the map induced by `inc` is the map induced by `inc'` after the map
induced by `g`. -/
theorem hochschildMap_cohomologyMap {A A' : BimoduleComplex k n} {s t s' t' u w : ℤ}
    (inc : A.carrier →ₗ[k] M.carrier) (hinc : IsBimodHom A M s t inc)
    (inc' : A'.carrier →ₗ[k] M.carrier) (hinc' : IsBimodHom A' M s' t' inc')
    (g : A.carrier →ₗ[k] A'.carrier) (hg : IsBimodHom A A' u w g)
    (h : ∀ x, inc' (g x) = M.d (inc x)) (a₀ j b₀ a b b' a₁ b₁ : ℤ) (ha : a₀ + s = a)
    (hb : b₀ + t = b) (hb' : b + 1 = b') (ha₁ : a₀ + u = a₁) (hb₁ : b₀ + w = b₁)
    (ha' : a₁ + s' = a) (hb'' : b₁ + t' = b') (x : A.hochschildCohomology a₀ j b₀) :
    M.hochschildMap a j b b' hb' (cohomologyMap inc hinc a₀ j b₀ a b ha hb x) =
      cohomologyMap inc' hinc' a₁ j b₁ a b' ha' hb''
        (cohomologyMap g hg a₀ j b₀ a₁ b₁ ha₁ hb₁ x) := by
  obtain ⟨φ, rfl⟩ := A.hochschildClass_surjective a₀ j b₀ x
  rw [cohomologyMap_hochschildClass, cohomologyMap_hochschildClass,
    cohomologyMap_hochschildClass, hochschildMap_hochschildClass]
  congr 1
  apply Subtype.ext
  funext I
  exact (h (φ.1 I)).symm

/-- **A term of a complex computes its Hochschild cohomology in one homological degree.** Let
`inc : A → M` and `pr : M → A` be maps of bimodules of bidegrees `(s, t)` and `(-s, -t)` with
`pr ∘ inc = 1`, and let `inc ∘ pr` be the identity on the part of `M` of homological degree `b`.
Then the Hochschild cohomology of `M` in homological degree `b` is that of `A` in homological
degree `b - t`, with the internal degree shifted by `s`. -/
def sliceEquiv {A : BimoduleComplex k n} {s t : ℤ} (inc : A.carrier →ₗ[k] M.carrier)
    (hinc : IsBimodHom A M s t inc) (pr : M.carrier →ₗ[k] A.carrier)
    (hpr : IsBimodHom M A (-s) (-t) pr) (hpi : ∀ x, pr (inc x) = x) (a₀ j b₀ a b : ℤ)
    (ha : a₀ + s = a) (hb : b₀ + t = b) (hip : ∀ p, ∀ m ∈ M.piece p b, inc (pr m) = m) :
    A.hochschildCohomology a₀ j b₀ ≃ₗ[k] M.hochschildCohomology a j b :=
  LinearEquiv.ofLinearMap (cohomologyMap inc hinc a₀ j b₀ a b ha hb)
    (cohomologyMap pr hpr a j b a₀ b₀ (by rw [← ha]; ring) (by rw [← hb]; ring))
    (by
      refine LinearMap.ext fun x => ?_
      obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
      rw [LinearMap.comp_apply, cohomologyMap_hochschildClass, cohomologyMap_hochschildClass,
        LinearMap.id_apply]
      congr 1
      apply Subtype.ext
      funext I
      exact hip _ _ ((Submodule.mem_inf.mp φ.2).1 I).1)
    (by
      refine LinearMap.ext fun x => ?_
      obtain ⟨φ, rfl⟩ := A.hochschildClass_surjective a₀ j b₀ x
      rw [LinearMap.comp_apply, cohomologyMap_hochschildClass, cohomologyMap_hochschildClass,
        LinearMap.id_apply]
      congr 1
      apply Subtype.ext
      funext I
      exact hpi _)

/-- The Hochschild cohomology vanishes in the bidegrees in which the complex has no nonzero
element. -/
theorem hochschildCohomology_subsingleton_of_piece (M : BimoduleComplex k n) {a j b : ℤ}
    (h : M.piece (a + 2 * j) b = ⊥) : Subsingleton (M.hochschildCohomology a j b) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  obtain ⟨ψ, rfl⟩ := M.hochschildClass_surjective a j b y
  have hφ : φ.1 = 0 := by
    funext I
    have := ((Submodule.mem_inf.mp φ.2).1 I).1
    rwa [h, Submodule.mem_bot] at this
  have hψ : ψ.1 = 0 := by
    funext I
    have := ((Submodule.mem_inf.mp ψ.2).1 I).1
    rwa [h, Submodule.mem_bot] at this
  have : φ = ψ := Subtype.ext (hφ.trans hψ.symm)
  rw [this]

end BimoduleComplex

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- If the map induced by the differential out of homological degree `b` is injective on
Hochschild cohomology, then the triply graded homology vanishes there. -/
theorem HHH.subsingleton_of_injective {a j b : ℤ}
    (h : Function.Injective (M.hochschildMap a j b (b + 1) rfl)) :
    Subsingleton (HHH M a j b) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x', rfl⟩ := HHH.mk_surjective M a j b x
  obtain ⟨y', rfl⟩ := HHH.mk_surjective M a j b y
  have hx : x' = 0 := Subtype.ext (h ((LinearMap.mem_ker.mp x'.2).trans (map_zero _).symm))
  have hy : y' = 0 := Subtype.ext (h ((LinearMap.mem_ker.mp y'.2).trans (map_zero _).symm))
  rw [hx, hy]

/-- If the map induced by the differential out of homological degree `b` vanishes on Hochschild
cohomology, then the triply graded homology is the cokernel of the map into it. -/
def HHH.equivQuotientRange {a j b : ℤ} (h : M.hochschildMap a j b (b + 1) rfl = 0) :
    HHH M a j b ≃ₗ[k] (M.hochschildCohomology a j b ⧸
      LinearMap.range (M.hochschildMap a j (b - 1) b (sub_add_cancel b 1))) :=
  Submodule.Quotient.equiv _ _
    ((LinearEquiv.ofEq _ ⊤ (by rw [h, LinearMap.ker_zero])).trans Submodule.topEquiv) (by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, by rw [h, LinearMap.ker_zero]; trivial⟩, hx, rfl⟩)

section TwoTerm

variable {k : Type} [CommRing k] {n : ℕ} {M A A' : BimoduleComplex k n} {s t s' t' u w : ℤ}
  (inc : A.carrier →ₗ[k] M.carrier) (hinc : IsBimodHom A M s t inc)
  (pr : M.carrier →ₗ[k] A.carrier) (hpr : IsBimodHom M A (-s) (-t) pr)
  (hpi : ∀ x, pr (inc x) = x)
  (inc' : A'.carrier →ₗ[k] M.carrier) (hinc' : IsBimodHom A' M s' t' inc')
  (pr' : M.carrier →ₗ[k] A'.carrier) (hpr' : IsBimodHom M A' (-s') (-t') pr')
  (hpi' : ∀ x, pr' (inc' x) = x)
  (g : A.carrier →ₗ[k] A'.carrier) (hg : IsBimodHom A A' u w g)
  (hgd : ∀ x, inc' (g x) = M.d (inc x))

include hinc hpr hpi hinc' hgd in
/-- Let `A` be the term of a complex `M` in homological degree `b`, let `M` vanish in
homological degree `b - 1`, and let `g : A → A'` be the component of the differential into the
term `A'` of homological degree `b + 1`. If the triply graded homology of `M` vanishes in
homological degree `b`, then `g` is injective on Hochschild cohomology. -/
theorem cohomologyMap_injective_of_subsingleton_HHH (a₀ j b₀ a b a₁ b₁ : ℤ) (ha : a₀ + s = a)
    (hb : b₀ + t = b) (ha₁ : a₀ + u = a₁) (hb₁ : b₀ + w = b₁) (ha' : a₁ + s' = a)
    (hb' : b₁ + t' = b + 1) (hip : ∀ p, ∀ m ∈ M.piece p b, inc (pr m) = m)
    (hbot : ∀ p, M.piece p (b - 1) = ⊥) (hH : Subsingleton (HHH M a j b)) :
    Function.Injective (cohomologyMap g hg a₀ j b₀ a₁ b₁ ha₁ hb₁) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hd : M.hochschildMap a j b (b + 1) rfl (cohomologyMap inc hinc a₀ j b₀ a b ha hb x) = 0 := by
    rw [hochschildMap_cohomologyMap inc hinc inc' hinc' g hg hgd a₀ j b₀ a b (b + 1) a₁ b₁ ha hb
      rfl ha₁ hb₁ ha' hb', hx, map_zero]
  have h0 : HHH.mk M a j b ⟨_, LinearMap.mem_ker.mpr hd⟩ = 0 := Subsingleton.elim _ _
  rw [HHH.mk_eq_zero_iff] at h0
  obtain ⟨z, hz⟩ := h0
  have hsub := M.hochschildCohomology_subsingleton_of_piece (a := a) (j := j) (hbot _)
  rw [Subsingleton.elim z 0, map_zero] at hz
  have hx0 : sliceEquiv inc hinc pr hpr hpi a₀ j b₀ a b ha hb hip x = 0 := hz.symm
  exact (LinearEquiv.map_eq_zero_iff _).mp hx0

include hinc hpr hpi hinc' hpr' hpi' hgd in
/-- Let `A` and `A'` be the terms of a complex `M` in the homological degrees `b` and `b + 1`,
and let `g : A → A'` be the component of the differential. If `g` is injective on Hochschild
cohomology, then the triply graded homology of `M` vanishes in homological degree `b`. -/
theorem subsingleton_HHH_of_injective_cohomologyMap (a₀ j b₀ a b a₁ b₁ : ℤ) (ha : a₀ + s = a)
    (hb : b₀ + t = b) (ha₁ : a₀ + u = a₁) (hb₁ : b₀ + w = b₁) (ha' : a₁ + s' = a)
    (hb' : b₁ + t' = b + 1) (hip : ∀ p, ∀ m ∈ M.piece p b, inc (pr m) = m)
    (hip' : ∀ p, ∀ m ∈ M.piece p (b + 1), inc' (pr' m) = m)
    (hinj : Function.Injective (cohomologyMap g hg a₀ j b₀ a₁ b₁ ha₁ hb₁)) :
    Subsingleton (HHH M a j b) := by
  refine HHH.subsingleton_of_injective M fun x y hxy => ?_
  obtain ⟨x₀, rfl⟩ := (sliceEquiv inc hinc pr hpr hpi a₀ j b₀ a b ha hb hip).surjective x
  obtain ⟨y₀, rfl⟩ := (sliceEquiv inc hinc pr hpr hpi a₀ j b₀ a b ha hb hip).surjective y
  have hx := hochschildMap_cohomologyMap inc hinc inc' hinc' g hg hgd a₀ j b₀ a b (b + 1) a₁ b₁
    ha hb rfl ha₁ hb₁ ha' hb' x₀
  have hy := hochschildMap_cohomologyMap inc hinc inc' hinc' g hg hgd a₀ j b₀ a b (b + 1) a₁ b₁
    ha hb rfl ha₁ hb₁ ha' hb' y₀
  have h := (hx.symm.trans hxy).trans hy
  rw [hinj ((sliceEquiv inc' hinc' pr' hpr' hpi' a₁ j b₁ a (b + 1) ha' hb' hip').injective h)]

include hinc hpr hpi hinc' hgd in
/-- Let `A` and `A'` be the terms of a complex `M` in the homological degrees `b` and `b + 1`,
and let `g : A → A'` be the component of the differential. If `g` induces the zero map on
Hochschild cohomology, then so does the differential of `M` out of homological degree `b`. -/
theorem hochschildMap_eq_zero_of_cohomologyMap_eq_zero (a₀ j b₀ a b a₁ b₁ : ℤ) (ha : a₀ + s = a)
    (hb : b₀ + t = b) (ha₁ : a₀ + u = a₁) (hb₁ : b₀ + w = b₁) (ha' : a₁ + s' = a)
    (hb' : b₁ + t' = b + 1) (hip : ∀ p, ∀ m ∈ M.piece p b, inc (pr m) = m)
    (h0 : ∀ x, cohomologyMap g hg a₀ j b₀ a₁ b₁ ha₁ hb₁ x = 0) :
    M.hochschildMap a j b (b + 1) rfl = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x₀, rfl⟩ := (sliceEquiv inc hinc pr hpr hpi a₀ j b₀ a b ha hb hip).surjective x
  have hx := hochschildMap_cohomologyMap inc hinc inc' hinc' g hg hgd a₀ j b₀ a b (b + 1) a₁ b₁
    ha hb rfl ha₁ hb₁ ha' hb' x₀
  rw [h0, map_zero] at hx
  exact hx

include hgd in
/-- Let `A` and `A'` be the terms of a complex `M` in the homological degrees `b` and `b + 1`,
let `g : A → A'` be the component of the differential, and let the differential of `M` out of
homological degree `b + 1` induce the zero map on Hochschild cohomology. Then the triply graded
homology of `M` in homological degree `b + 1` is the cokernel of the map induced by `g` on
Hochschild cohomology. -/
def quotientRangeEquivHHHOfEqZero (a₀ j b₀ a b a₁ b₁ c : ℤ) (ha : a₀ + s = a)
    (hb : b₀ + t = b) (ha₁ : a₀ + u = a₁) (hb₁ : b₀ + w = b₁) (ha' : a₁ + s' = a)
    (hb' : b₁ + t' = c) (hc : b + 1 = c) (hip : ∀ p, ∀ m ∈ M.piece p b, inc (pr m) = m)
    (hip' : ∀ p, ∀ m ∈ M.piece p c, inc' (pr' m) = m)
    (h0 : M.hochschildMap a j c (c + 1) rfl = 0) :
    (A'.hochschildCohomology a₁ j b₁ ⧸
      LinearMap.range (cohomologyMap g hg a₀ j b₀ a₁ b₁ ha₁ hb₁)) ≃ₗ[k] HHH M a j c :=
  (Submodule.Quotient.equiv _ _ (sliceEquiv inc' hinc' pr' hpr' hpi' a₁ j b₁ a c ha' hb' hip')
    (map_range_of_comm
      (sliceEquiv inc hinc pr hpr hpi a₀ j b₀ a (c - 1) ha (by rw [hb, ← hc]; ring)
        (by rw [← hc, add_sub_cancel_right]; exact hip))
      (sliceEquiv inc' hinc' pr' hpr' hpi' a₁ j b₁ a c ha' hb' hip')
      (cohomologyMap g hg a₀ j b₀ a₁ b₁ ha₁ hb₁)
      (M.hochschildMap a j (c - 1) c (sub_add_cancel c 1))
      (fun x => hochschildMap_cohomologyMap inc hinc inc' hinc' g hg hgd a₀ j b₀ a (c - 1) c a₁
        b₁ ha (by rw [hb, ← hc]; ring) (sub_add_cancel c 1) ha₁ hb₁ ha' hb' x))).trans
    (HHH.equivQuotientRange M h0).symm

include hgd in
/-- Let `A` and `A'` be the terms of a complex `M` in the homological degrees `b` and `b + 1`,
let `M` vanish in homological degree `b + 2`, and let `g : A → A'` be the component of the
differential. Then the triply graded homology of `M` in homological degree `b + 1` is the
cokernel of the map induced by `g` on Hochschild cohomology. -/
def quotientRangeEquivHHH (a₀ j b₀ a b a₁ b₁ c : ℤ) (ha : a₀ + s = a)
    (hb : b₀ + t = b) (ha₁ : a₀ + u = a₁) (hb₁ : b₀ + w = b₁) (ha' : a₁ + s' = a)
    (hb' : b₁ + t' = c) (hc : b + 1 = c) (hip : ∀ p, ∀ m ∈ M.piece p b, inc (pr m) = m)
    (hip' : ∀ p, ∀ m ∈ M.piece p c, inc' (pr' m) = m)
    (hbot : ∀ p, M.piece p (c + 1) = ⊥) :
    (A'.hochschildCohomology a₁ j b₁ ⧸
      LinearMap.range (cohomologyMap g hg a₀ j b₀ a₁ b₁ ha₁ hb₁)) ≃ₗ[k] HHH M a j c :=
  quotientRangeEquivHHHOfEqZero inc hinc pr hpr hpi inc' hinc' pr' hpr' hpi' g hg hgd a₀ j b₀ a b
    a₁ b₁ c ha hb ha₁ hb₁ ha' hb' hc hip hip' (by
      have hsub := M.hochschildCohomology_subsingleton_of_piece (a := a) (j := j) (hbot _)
      exact LinearMap.ext fun x => Subsingleton.elim _ _)

end TwoTerm

/-- Let `A` be the term of a complex `M` in homological degree `b`, let `M` vanish in
homological degree `b - 1`, and let the differential of `M` out of homological degree `b` induce
the zero map on Hochschild cohomology. Then the triply graded homology of `M` in homological
degree `b` is the Hochschild cohomology of `A`. -/
def sliceEquivHHH {k : Type} [CommRing k] {n : ℕ} {M A : BimoduleComplex k n} {s t : ℤ}
    (inc : A.carrier →ₗ[k] M.carrier) (hinc : IsBimodHom A M s t inc)
    (pr : M.carrier →ₗ[k] A.carrier) (hpr : IsBimodHom M A (-s) (-t) pr)
    (hpi : ∀ x, pr (inc x) = x) (a₀ j b₀ a b : ℤ) (ha : a₀ + s = a) (hb : b₀ + t = b)
    (hip : ∀ p, ∀ m ∈ M.piece p b, inc (pr m) = m) (hbot : ∀ p, M.piece p (b - 1) = ⊥)
    (h0 : M.hochschildMap a j b (b + 1) rfl = 0) :
    A.hochschildCohomology a₀ j b₀ ≃ₗ[k] HHH M a j b :=
  (sliceEquiv inc hinc pr hpr hpi a₀ j b₀ a b ha hb hip).trans
    ((Submodule.quotEquivOfEqBot _ (by
      have hsub := M.hochschildCohomology_subsingleton_of_piece (a := a) (j := j) (hbot _)
      rw [LinearMap.range_eq_bot]
      refine LinearMap.ext fun x => ?_
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply])).symm.trans
      (HHH.equivQuotientRange M h0).symm)

namespace Crossing

section Slices

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The multiplication map `B → R` is a map of bimodules of bidegree `(1, 0)`. -/
theorem isBimodHom_mulMap : IsBimodHom (soergel k n i) (regular k n) 1 0 (mulMap k n i) where
  xl j t := LinearMap.congr_fun (mulMap_comp_xl k n i j) t
  xr j t := LinearMap.congr_fun (mulMap_comp_xr k n i j) t
  mem p q t ht := by
    rw [add_zero]
    exact mulMap_mem k n i p q t ht

/-- The map `R → B`, `c ↦ c (x_lo ⊗ 1 - 1 ⊗ x_hi)`, is a map of bimodules of bidegree
`(1, 0)`. -/
theorem isBimodHom_unitMap : IsBimodHom (regular k n) (soergel k n i) 1 0 (unitMap k n i) where
  xl j f := LinearMap.congr_fun (unitMap_comp_xl k n i j) f
  xr j f := LinearMap.congr_fun (unitMap_comp_xr k n i j) f
  mem p q f hf := by
    rw [add_zero]
    exact unitMap_mem k n i p q f hf

/-- The inclusion of the `B`-term into the complex of the positive crossing is a map of
bimodules of bidegree `(1, -1)`. -/
theorem isBimodHom_inlHM :
    IsBimodHom (soergel k n i) (positiveHM k n i) 1 (-1) (inlHM k n i) where
  xl j t := ext_HM k n i rfl (mul_zero _).symm
  xr j t := ext_HM k n i rfl (mul_zero _).symm
  mem p q t ht := by
    have ht : t ∈ (if q = 0 then soergelPiece k n i (p + 1) else ⊥) := ht
    refine (mem_positiveHM_piece_iff k n i _ _ _).mpr ⟨?_, ?_⟩
    · show t ∈ (if q + -1 = -1 then soergelPiece k n i (p + 1) else ⊥)
      by_cases hq : q = 0
      · rw [if_pos hq] at ht
        rw [if_pos (by rw [hq]; norm_num)]
        exact ht
      · rw [if_neg hq] at ht
        have h0 : t = 0 := (Submodule.mem_bot k).mp ht
        rw [h0]
        exact zero_mem _
    · show (0 : MvPolynomial (Fin n) k) ∈ _
      exact zero_mem _

/-- The projection of the complex of the positive crossing onto its `B`-term is a map of
bimodules of bidegree `(-1, 1)`. -/
theorem isBimodHom_fstHM :
    IsBimodHom (positiveHM k n i) (soergel k n i) (-1) (- -1) (fstHM k n i) where
  xl j m := rfl
  xr j m := rfl
  mem p q m hm := by
    rw [mem_positiveHM_piece_iff] at hm
    show fstHM k n i m ∈ (if q + - -1 = 0 then soergelPiece k n i (p + -1 + 1) else ⊥)
    by_cases hq : q = -1
    · rw [if_pos hq] at hm
      rw [if_pos (by rw [hq]; norm_num), neg_add_cancel_right]
      exact hm.1
    · rw [if_neg hq, Submodule.mem_bot] at hm
      rw [hm.1]
      exact zero_mem _

/-- The inclusion of the `R`-term into the complex of the positive crossing is a map of
bimodules of bidegree `(0, 0)`. -/
theorem isBimodHom_inrHM : IsBimodHom (regular k n) (positiveHM k n i) 0 0 (inrHM k n i) where
  xl j f := ext_HM k n i (mul_zero _).symm rfl
  xr j f := ext_HM k n i (mul_zero _).symm rfl
  mem p q f hf := by
    have hf : f ∈ (if q = 0 then polyPiece k n p else ⊥) := hf
    refine (mem_positiveHM_piece_iff k n i _ _ _).mpr ⟨?_, ?_⟩
    · show (0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) ∈ _
      exact zero_mem _
    · show f ∈ (if q + 0 = 0 then polyPiece k n (p + 0) else ⊥)
      rw [add_zero, add_zero]
      exact hf

/-- The projection of the complex of the positive crossing onto its `R`-term is a map of
bimodules of bidegree `(0, 0)`. -/
theorem isBimodHom_sndHM :
    IsBimodHom (positiveHM k n i) (regular k n) (-0) (-0) (sndHM k n i) where
  xl j m := rfl
  xr j m := rfl
  mem p q m hm := by
    rw [mem_positiveHM_piece_iff] at hm
    show sndHM k n i m ∈ (if q + -0 = 0 then polyPiece k n (p + -0) else ⊥)
    rw [neg_zero, add_zero, add_zero]
    exact hm.2

/-- The inclusion of the `R`-term into the complex of the negative crossing is a map of
bimodules of bidegree `(0, 0)`. -/
theorem isBimodHom_inlN : IsBimodHom (regular k n) (negativeHM k n i) 0 0 (inlN k n i) where
  xl j f := ext_N k n i rfl (mul_zero _).symm
  xr j f := ext_N k n i rfl (mul_zero _).symm
  mem p q f hf := by
    have hf : f ∈ (if q = 0 then polyPiece k n p else ⊥) := hf
    refine (mem_negativeHM_piece_iff k n i _ _ _).mpr ⟨?_, ?_⟩
    · show f ∈ (if q + 0 = 0 then polyPiece k n (p + 0) else ⊥)
      rw [add_zero, add_zero]
      exact hf
    · show (0 : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) ∈ _
      exact zero_mem _

/-- The projection of the complex of the negative crossing onto its `R`-term is a map of
bimodules of bidegree `(0, 0)`. -/
theorem isBimodHom_fstN :
    IsBimodHom (negativeHM k n i) (regular k n) (-0) (-0) (fstN k n i) where
  xl j m := rfl
  xr j m := rfl
  mem p q m hm := by
    rw [mem_negativeHM_piece_iff] at hm
    show fstN k n i m ∈ (if q + -0 = 0 then polyPiece k n (p + -0) else ⊥)
    rw [neg_zero, add_zero, add_zero]
    exact hm.1

/-- The inclusion of the `B`-term into the complex of the negative crossing is a map of
bimodules of bidegree `(-1, 1)`. -/
theorem isBimodHom_inrN :
    IsBimodHom (soergel k n i) (negativeHM k n i) (-1) 1 (inrN k n i) where
  xl j t := ext_N k n i (mul_zero _).symm rfl
  xr j t := ext_N k n i (mul_zero _).symm rfl
  mem p q t ht := by
    have ht : t ∈ (if q = 0 then soergelPiece k n i (p + 1) else ⊥) := ht
    refine (mem_negativeHM_piece_iff k n i _ _ _).mpr ⟨?_, ?_⟩
    · show (0 : MvPolynomial (Fin n) k) ∈ _
      exact zero_mem _
    · show t ∈ (if q + 1 = 1 then soergelPiece k n i (p + -1 + 2) else ⊥)
      by_cases hq : q = 0
      · rw [if_pos hq] at ht
        rw [if_pos (by rw [hq]; norm_num), show p + -1 + 2 = p + 1 by ring]
        exact ht
      · rw [if_neg hq] at ht
        have h0 : t = 0 := (Submodule.mem_bot k).mp ht
        rw [h0]
        exact zero_mem _

/-- The projection of the complex of the negative crossing onto its `B`-term is a map of
bimodules of bidegree `(1, -1)`. -/
theorem isBimodHom_sndN :
    IsBimodHom (negativeHM k n i) (soergel k n i) (- -1) (-1) (sndN k n i) where
  xl j m := rfl
  xr j m := rfl
  mem p q m hm := by
    rw [mem_negativeHM_piece_iff] at hm
    show sndN k n i m ∈ (if q + -1 = 0 then soergelPiece k n i (p + - -1 + 1) else ⊥)
    by_cases hq : q = 1
    · rw [if_pos hq] at hm
      rw [if_pos (by rw [hq]; norm_num), show p + - -1 + 1 = p + 2 by ring]
      exact hm.2
    · rw [if_neg hq, Submodule.mem_bot] at hm
      rw [hm.2]
      exact zero_mem _

end Slices

section TwoFacts

variable (k : Type) [CommRing k]

/-- On two strands the multiplication map `B → R` is injective on Hochschild cohomology. -/
theorem cohomologyMap_mulMap_injective (a j a' : ℤ) (ha : a + 1 = a') :
    Function.Injective (cohomologyMap (M := soergel k 2 0) (N := regular k 2) (mulMap k 2 0)
      (isBimodHom_mulMap k 2 0) a j 0 a' 0 ha
      (add_zero 0)) :=
  cohomologyMap_injective_of_subsingleton_HHH (M := positiveHM k 2 0) (A := soergel k 2 0)
    (A' := regular k 2)
    (inc := inlHM k 2 0) (hinc := isBimodHom_inlHM k 2 0) (pr := fstHM k 2 0)
    (hpr := isBimodHom_fstHM k 2 0) (hpi := fun _ => rfl) (inc' := inrHM k 2 0)
    (hinc' := isBimodHom_inrHM k 2 0) (g := mulMap k 2 0) (hg := isBimodHom_mulMap k 2 0)
    (hgd := fun t => (d_inlHM k 2 0 t).symm) a j 0 a' (-1) a' 0 ha (by norm_num) ha (add_zero 0)
    (add_zero a') (by norm_num)
    (fun p m hm => ext_HM k 2 0 rfl (sndHM_eq_zero_of_mem_piece k 2 0 hm (by norm_num)).symm)
    (fun p => positiveHM_piece_eq_bot k 2 0 (by norm_num) (by norm_num))
    (HHH_positiveHM_subsingleton_neg_one k a' j)

/-- On two strands the cokernel of the multiplication map `B → R` on Hochschild cohomology is
the triply graded homology of the positive crossing in homological degree zero. -/
def quotientRangeMulMapEquiv (a j a' : ℤ) (ha : a + 1 = a') :
    ((regular k 2).hochschildCohomology a' j 0 ⧸
      LinearMap.range (cohomologyMap (M := soergel k 2 0) (N := regular k 2) (mulMap k 2 0)
      (isBimodHom_mulMap k 2 0) a j 0 a' 0 ha
        (add_zero 0))) ≃ₗ[k] HHH (positiveHM k 2 0) a' j 0 :=
  quotientRangeEquivHHH (M := positiveHM k 2 0) (A := soergel k 2 0) (A' := regular k 2)
    (inc := inlHM k 2 0) (hinc := isBimodHom_inlHM k 2 0) (pr := fstHM k 2 0)
    (hpr := isBimodHom_fstHM k 2 0) (hpi := fun _ => rfl) (inc' := inrHM k 2 0)
    (hinc' := isBimodHom_inrHM k 2 0) (pr' := sndHM k 2 0) (hpr' := isBimodHom_sndHM k 2 0)
    (hpi' := fun _ => rfl) (g := mulMap k 2 0) (hg := isBimodHom_mulMap k 2 0)
    (hgd := fun t => (d_inlHM k 2 0 t).symm) a j 0 a' (-1) a' 0 0 ha (by norm_num) ha (add_zero 0)
    (add_zero a') (add_zero 0) (by norm_num)
    (fun p m hm => ext_HM k 2 0 rfl (sndHM_eq_zero_of_mem_piece k 2 0 hm (by norm_num)).symm)
    (fun p m hm => ext_HM k 2 0 (fstHM_eq_zero_of_mem_piece k 2 0 hm (by norm_num)).symm rfl)
    (fun p => positiveHM_piece_eq_bot k 2 0 (by norm_num) (by norm_num))

/-- On two strands the map `R → B`, `c ↦ c (x_0 ⊗ 1 - 1 ⊗ x_1)`, is injective on Hochschild
cohomology. -/
theorem cohomologyMap_unitMap_injective (a j a' : ℤ) (ha : a + 1 = a') :
    Function.Injective (cohomologyMap (M := regular k 2) (N := soergel k 2 0) (unitMap k 2 0)
      (isBimodHom_unitMap k 2 0) a j 0 a' 0 ha
      (add_zero 0)) :=
  cohomologyMap_injective_of_subsingleton_HHH (M := negativeHM k 2 0) (A := regular k 2)
    (A' := soergel k 2 0)
    (inc := inlN k 2 0) (hinc := isBimodHom_inlN k 2 0) (pr := fstN k 2 0)
    (hpr := isBimodHom_fstN k 2 0) (hpi := fun _ => rfl) (inc' := inrN k 2 0)
    (hinc' := isBimodHom_inrN k 2 0) (g := unitMap k 2 0) (hg := isBimodHom_unitMap k 2 0)
    (hgd := fun f => (d_inlN k 2 0 f).symm) a j 0 a 0 a' 0 (add_zero a) (add_zero 0) ha
    (add_zero 0) (by omega) rfl
    (fun p m hm => ext_N k 2 0 rfl (sndN_eq_zero_of_mem_piece k 2 0 hm (by norm_num)).symm)
    (fun p => negativeHM_piece_eq_bot k 2 0 (by norm_num) (by norm_num))
    (HHH_negativeHM_subsingleton_zero k 2 0 a j)

/-- On two strands the cokernel of the map `R → B`, `c ↦ c (x_0 ⊗ 1 - 1 ⊗ x_1)`, on Hochschild
cohomology is the triply graded homology of the negative crossing in homological degree one. -/
def quotientRangeUnitMapEquiv (a j a' : ℤ) (ha : a + 1 = a') :
    ((soergel k 2 0).hochschildCohomology a' j 0 ⧸
      LinearMap.range (cohomologyMap (M := regular k 2) (N := soergel k 2 0) (unitMap k 2 0)
      (isBimodHom_unitMap k 2 0) a j 0 a' 0 ha
        (add_zero 0))) ≃ₗ[k] HHH (negativeHM k 2 0) a j 1 :=
  quotientRangeEquivHHH (M := negativeHM k 2 0) (A := regular k 2) (A' := soergel k 2 0)
    (inc := inlN k 2 0) (hinc := isBimodHom_inlN k 2 0) (pr := fstN k 2 0)
    (hpr := isBimodHom_fstN k 2 0) (hpi := fun _ => rfl) (inc' := inrN k 2 0)
    (hinc' := isBimodHom_inrN k 2 0) (pr' := sndN k 2 0) (hpr' := isBimodHom_sndN k 2 0)
    (hpi' := fun _ => rfl) (g := unitMap k 2 0) (hg := isBimodHom_unitMap k 2 0)
    (hgd := fun f => (d_inlN k 2 0 f).symm) a j 0 a 0 a' 0 1 (add_zero a) (add_zero 0) ha
    (add_zero 0) (by omega) (zero_add 1) (zero_add 1)
    (fun p m hm => ext_N k 2 0 rfl (sndN_eq_zero_of_mem_piece k 2 0 hm (by norm_num)).symm)
    (fun p m hm => ext_N k 2 0 (fstN_eq_zero_of_mem_piece k 2 0 hm (by norm_num)).symm rfl)
    (fun p => negativeHM_piece_eq_bot k 2 0 (by norm_num) (by norm_num))

end TwoFacts

section UnitMul

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The multiplication by `x_lo ⊗ 1 - 1 ⊗ x_hi` on `B`, as the composite `B → R → B`, is a map
of bimodules of bidegree `(2, 0)`. -/
theorem isBimodHom_unitMap_comp_mulMap :
    IsBimodHom (soergel k n i) (soergel k n i) 2 0 (unitMap k n i ∘ₗ mulMap k n i) :=
  ((isBimodHom_unitMap k n i).comp (isBimodHom_mulMap k n i)).congr_deg (by norm_num)
    (by norm_num)

end UnitMul

section TwoRanks

variable (k : Type) [CommRing k]

/-- The Hochschild cohomology of the polynomial ring is free. -/
theorem free_hochschildCohomology_regular (n : ℕ) (a j : ℤ) :
    Module.Free k ((regular k n).hochschildCohomology a j 0) := by
  have := free_polyPiece k n
  exact Module.Free.of_equiv ((HHH.equivOfD (regular k n) rfl a j 0).symm.trans
    (HHH.regularEquiv k n a j)).symm

/-- The Hochschild cohomology of the polynomial ring is finitely generated in every degree. -/
theorem finite_hochschildCohomology_regular (n : ℕ) (a j : ℤ) :
    Module.Finite k ((regular k n).hochschildCohomology a j 0) := by
  have := finite_polyPiece k n
  exact Module.Finite.equiv ((HHH.equivOfD (regular k n) rfl a j 0).symm.trans
    (HHH.regularEquiv k n a j)).symm

/-- On two strands the multiplication by `x_0 ⊗ 1 - 1 ⊗ x_1` on `B` is injective on Hochschild
cohomology. -/
theorem cohomologyMap_unitMap_comp_mulMap_injective (a j a' : ℤ) (ha : a + 2 = a') :
    Function.Injective (cohomologyMap (M := soergel k 2 0) (N := soergel k 2 0)
      (unitMap k 2 0 ∘ₗ mulMap k 2 0) (isBimodHom_unitMap_comp_mulMap k 2 0) a j 0 a' 0 ha
      (add_zero 0)) := by
  intro x y hxy
  have e := fun z => cohomologyMap_cohomologyMap (M := soergel k 2 0) (N := regular k 2)
      (P := soergel k 2 0) (mulMap k 2 0) (isBimodHom_mulMap k 2 0) (unitMap k 2 0)
      (isBimodHom_unitMap k 2 0) (isBimodHom_unitMap_comp_mulMap k 2 0) a j 0 (a + 1) 0 a' 0
      rfl (add_zero 0) (by omega) (add_zero 0) ha (add_zero 0) z
  exact cohomologyMap_mulMap_injective k a j (a + 1) rfl
    (cohomologyMap_unitMap_injective k (a + 1) j a' (by omega)
      ((e x).trans (hxy.trans (e y).symm)))

/-- The range of the map induced on Hochschild cohomology by the multiplication by
`x_0 ⊗ 1 - 1 ⊗ x_1` on `B`, in terms of the two maps `B → R → B`. -/
theorem range_cohomologyMap_unitMap_comp_mulMap (a j a' : ℤ) (ha : a + 2 = a') :
    LinearMap.range (cohomologyMap (M := soergel k 2 0) (N := soergel k 2 0)
      (unitMap k 2 0 ∘ₗ mulMap k 2 0) (isBimodHom_unitMap_comp_mulMap k 2 0) a j 0 a' 0 ha
      (add_zero 0)) =
    LinearMap.range ((cohomologyMap (M := regular k 2) (N := soergel k 2 0) (unitMap k 2 0)
      (isBimodHom_unitMap k 2 0) (a + 1) j 0 a' 0 (by omega) (add_zero 0)) ∘ₗ
      (cohomologyMap (M := soergel k 2 0) (N := regular k 2) (mulMap k 2 0)
      (isBimodHom_mulMap k 2 0) a j 0 (a + 1) 0 rfl (add_zero 0))) := by
  congr 1
  refine LinearMap.ext fun x => ?_
  exact (cohomologyMap_cohomologyMap (M := soergel k 2 0) (N := regular k 2)
      (P := soergel k 2 0) (mulMap k 2 0) (isBimodHom_mulMap k 2 0) (unitMap k 2 0)
      (isBimodHom_unitMap k 2 0) (isBimodHom_unitMap_comp_mulMap k 2 0) a j 0 (a + 1) 0 a' 0
      rfl (add_zero 0) (by omega) (add_zero 0) ha (add_zero 0) x).symm

/-- On two strands the cokernel of the multiplication by `x_0 ⊗ 1 - 1 ⊗ x_1` on the Hochschild
cohomology of `B` is free. -/
theorem free_quotient_range_unitMap_comp_mulMap (a j a' : ℤ) (ha : a + 2 = a') :
    Module.Free k ((soergel k 2 0).hochschildCohomology a' j 0 ⧸
      LinearMap.range (cohomologyMap (M := soergel k 2 0) (N := soergel k 2 0)
        (unitMap k 2 0 ∘ₗ mulMap k 2 0) (isBimodHom_unitMap_comp_mulMap k 2 0) a j 0 a' 0 ha
        (add_zero 0))) := by
  rw [range_cohomologyMap_unitMap_comp_mulMap]
  have h1 : Module.Free k (HHH (positiveHM k 2 0) (a + 1) j 0) := free_HHH_positiveHM k _ _ _
  have h2 : Module.Free k (HHH (negativeHM k 2 0) (a + 1) j 1) := free_HHH_negativeHM k _ _ _
  have := Module.Free.of_equiv (quotientRangeMulMapEquiv k a j (a + 1) rfl).symm
  have := Module.Free.of_equiv
    (quotientRangeUnitMapEquiv k (a + 1) j a' (by omega)).symm
  exact free_quotient_range_comp _ _
    (cohomologyMap_unitMap_injective k (a + 1) j a' (by omega))

/-- On two strands the cokernel of the multiplication by `x_0 ⊗ 1 - 1 ⊗ x_1` on the Hochschild
cohomology of `B` is finitely generated. -/
theorem finite_quotient_range_unitMap_comp_mulMap (a j a' : ℤ) (ha : a + 2 = a') :
    Module.Finite k ((soergel k 2 0).hochschildCohomology a' j 0 ⧸
      LinearMap.range (cohomologyMap (M := soergel k 2 0) (N := soergel k 2 0)
        (unitMap k 2 0 ∘ₗ mulMap k 2 0) (isBimodHom_unitMap_comp_mulMap k 2 0) a j 0 a' 0 ha
        (add_zero 0))) := by
  rw [range_cohomologyMap_unitMap_comp_mulMap]
  have h1 : Module.Finite k (HHH (positiveHM k 2 0) (a + 1) j 0) := finite_HHH_positiveHM k _ _ _
  have h2 : Module.Free k (HHH (negativeHM k 2 0) (a + 1) j 1) := free_HHH_negativeHM k _ _ _
  have h3 : Module.Finite k (HHH (negativeHM k 2 0) (a + 1) j 1) := finite_HHH_negativeHM k _ _ _
  have := Module.Finite.equiv (quotientRangeMulMapEquiv k a j (a + 1) rfl).symm
  have := Module.Free.of_equiv
    (quotientRangeUnitMapEquiv k (a + 1) j a' (by omega)).symm
  have := Module.Finite.equiv
    (quotientRangeUnitMapEquiv k (a + 1) j a' (by omega)).symm
  exact finite_quotient_range_comp _ _
    (cohomologyMap_unitMap_injective k (a + 1) j a' (by omega))

/-- On two strands the rank of the cokernel of the multiplication by `x_0 ⊗ 1 - 1 ⊗ x_1` on the
Hochschild cohomology of `B` is the sum of the ranks of the triply graded homologies of the
positive and of the negative crossing. -/
theorem finrank_quotient_range_unitMap_comp_mulMap [Nontrivial k] (a j a' : ℤ)
    (ha : a + 2 = a') :
    Module.finrank k ((soergel k 2 0).hochschildCohomology a' j 0 ⧸
      LinearMap.range (cohomologyMap (M := soergel k 2 0) (N := soergel k 2 0)
        (unitMap k 2 0 ∘ₗ mulMap k 2 0) (isBimodHom_unitMap_comp_mulMap k 2 0) a j 0 a' 0 ha
        (add_zero 0))) =
      Module.finrank k (HHH (positiveHM k 2 0) (a + 1) j 0) +
        Module.finrank k (HHH (negativeHM k 2 0) (a + 1) j 1) := by
  rw [range_cohomologyMap_unitMap_comp_mulMap]
  have h0 : Module.Free k (HHH (positiveHM k 2 0) (a + 1) j 0) := free_HHH_positiveHM k _ _ _
  have h1 : Module.Finite k (HHH (positiveHM k 2 0) (a + 1) j 0) := finite_HHH_positiveHM k _ _ _
  have h2 : Module.Free k (HHH (negativeHM k 2 0) (a + 1) j 1) := free_HHH_negativeHM k _ _ _
  have h3 : Module.Finite k (HHH (negativeHM k 2 0) (a + 1) j 1) := finite_HHH_negativeHM k _ _ _
  have := Module.Free.of_equiv (quotientRangeMulMapEquiv k a j (a + 1) rfl).symm
  have := Module.Finite.equiv (quotientRangeMulMapEquiv k a j (a + 1) rfl).symm
  have := Module.Free.of_equiv
    (quotientRangeUnitMapEquiv k (a + 1) j a' (by omega)).symm
  have := Module.Finite.equiv
    (quotientRangeUnitMapEquiv k (a + 1) j a' (by omega)).symm
  have hE := cohomologyMap_unitMap_injective k (a + 1) j a' (by omega)
  rw [finrank_quotient_range_comp _ _ hE,
    (quotientRangeMulMapEquiv k a j (a + 1) rfl).finrank_eq,
    (quotientRangeUnitMapEquiv k (a + 1) j a' (by omega)).finrank_eq]

/-- On two strands the Hochschild cohomology of `B` is free. -/
theorem free_hochschildCohomology_soergel (a j : ℤ) :
    Module.Free k ((soergel k 2 0).hochschildCohomology a j 0) := by
  have := free_hochschildCohomology_regular k 2 (a - 1) j
  have h2 : Module.Free k (HHH (negativeHM k 2 0) (a - 1) j 1) := free_HHH_negativeHM k _ _ _
  have := Module.Free.of_equiv
    (quotientRangeUnitMapEquiv k (a - 1) j a (sub_add_cancel a 1)).symm
  exact free_of_injective_of_free_quotient _
    (cohomologyMap_unitMap_injective k (a - 1) j a (sub_add_cancel a 1))

/-- On two strands the Hochschild cohomology of `B` is finitely generated in every degree. -/
theorem finite_hochschildCohomology_soergel (a j : ℤ) :
    Module.Finite k ((soergel k 2 0).hochschildCohomology a j 0) := by
  have := finite_hochschildCohomology_regular k 2 (a - 1) j
  have h2 : Module.Free k (HHH (negativeHM k 2 0) (a - 1) j 1) := free_HHH_negativeHM k _ _ _
  have h3 : Module.Finite k (HHH (negativeHM k 2 0) (a - 1) j 1) := finite_HHH_negativeHM k _ _ _
  have := Module.Free.of_equiv
    (quotientRangeUnitMapEquiv k (a - 1) j a (sub_add_cancel a 1)).symm
  have := Module.Finite.equiv
    (quotientRangeUnitMapEquiv k (a - 1) j a (sub_add_cancel a 1)).symm
  exact finite_of_injective_of_finite_quotient _
    (cohomologyMap_unitMap_injective k (a - 1) j a (sub_add_cancel a 1))

/-- On two strands the rank of the Hochschild cohomology of `B` is the sum of the ranks of the
Hochschild cohomology of the polynomial ring and of the triply graded homology of the negative
crossing. -/
theorem finrank_hochschildCohomology_soergel [Nontrivial k] (a j : ℤ) :
    Module.finrank k ((soergel k 2 0).hochschildCohomology a j 0) =
      Module.finrank k (HHH (regular k 2) (a - 1) j 0) +
        Module.finrank k (HHH (negativeHM k 2 0) (a - 1) j 1) := by
  have := free_hochschildCohomology_regular k 2 (a - 1) j
  have := finite_hochschildCohomology_regular k 2 (a - 1) j
  have h2 : Module.Free k (HHH (negativeHM k 2 0) (a - 1) j 1) := free_HHH_negativeHM k _ _ _
  have h3 : Module.Finite k (HHH (negativeHM k 2 0) (a - 1) j 1) := finite_HHH_negativeHM k _ _ _
  have := Module.Free.of_equiv
    (quotientRangeUnitMapEquiv k (a - 1) j a (sub_add_cancel a 1)).symm
  have := Module.Finite.equiv
    (quotientRangeUnitMapEquiv k (a - 1) j a (sub_add_cancel a 1)).symm
  rw [finrank_of_injective_of_free_quotient _
    (cohomologyMap_unitMap_injective k (a - 1) j a (sub_add_cancel a 1)),
    (quotientRangeUnitMapEquiv k (a - 1) j a (sub_add_cancel a 1)).finrank_eq,
    (HHH.equivOfD (regular k 2) rfl (a - 1) j 0).finrank_eq]

end TwoRanks

section ThetaZero

variable {k : Type} [CommRing k]

/-- The operator `m ↦ x_i m - m x_i` is a map of bimodules of bidegree `(2, 0)`. -/
theorem isBimodHom_theta {n : ℕ} (M : BimoduleComplex k n) (i : Fin n) :
    IsBimodHom M M 2 0 (M.theta i) where
  xl j m := by
    rw [theta_apply, theta_apply, map_sub, M.xl_comm_apply i j, M.xl_xr_comm_apply j i]
  xr j m := by
    rw [theta_apply, theta_apply, map_sub, M.xl_xr_comm_apply i j, M.xr_comm_apply i j]
  mem p q m hm := by
    rw [add_zero]
    exact M.theta_mem i hm

variable (M : BimoduleComplex k 2)

/-- On two strands the operator `m ↦ x_0 m - m x_0` maps Koszul cocycles to Koszul
coboundaries: it is homotopic to zero on the Koszul complex. -/
theorem compLeft_theta_zero_mem_hochschildCoboundary {a j b : ℤ}
    {φ : Finset (Fin 2) → M.carrier} (hφ : φ ∈ M.hochschildCocycle a j b) :
    LinearMap.compLeft (M.theta 0) (Finset (Fin 2)) φ ∈ M.hochschildCoboundary (a + 2) j b := by
  have h1 := (Submodule.mem_inf.mp hφ).1
  have h2 : M.koszulD φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
  have e : a + 2 + 2 * (j - 1) = a + 2 * j := by ring
  refine ⟨fam (φ {0}) 0 (φ {0, 1}) 0, mem_hochschildCochain_two M ?_ ?_ ?_ ?_ ?_, ?_⟩
  · intro I
    rw [e]
    rcases finset_fin_two I with rfl | rfl | rfl | rfl
    · rw [fam_empty]
      exact (h1 _).1
    · rw [fam_zero]
      exact zero_mem _
    · rw [fam_one]
      exact (h1 _).1
    · rw [fam_pair]
      exact zero_mem _
  · intro hj
    rw [fam_empty]
    exact (h1 {0}).2 (by
      rw [Finset.card_singleton]
      intro h
      exact hj (by rw [← h]; norm_num))
  · intro _
    rw [fam_zero]
  · intro hj
    rw [fam_one]
    exact (h1 {0, 1}).2 (by
      rw [Finset.card_pair (by decide)]
      intro h
      exact hj (by rw [← h]; norm_num))
  · intro _
    rw [fam_pair]
  · refine fam_ext ?_ ?_ ?_ ?_
    · have h := congrFun h2 {0}
      rw [koszulD_zero] at h
      rw [koszulD_empty, LinearMap.compLeft_apply, Function.comp_apply]
      exact h.symm
    · rw [koszulD_zero, fam_empty, LinearMap.compLeft_apply, Function.comp_apply]
    · have h := congrFun h2 {0, 1}
      rw [koszulD_pair, Pi.zero_apply, sub_eq_zero] at h
      rw [koszulD_one, fam_empty, LinearMap.compLeft_apply, Function.comp_apply]
      exact h.symm
    · rw [koszulD_pair, fam_one, fam_zero, map_zero, sub_zero, LinearMap.compLeft_apply,
        Function.comp_apply]

/-- On two strands the operator `m ↦ x_0 m - m x_0` induces the zero map on Hochschild
cohomology. -/
theorem cohomologyMap_theta_zero (a j b a' : ℤ) (ha : a + 2 = a')
    (x : M.hochschildCohomology a j b) :
    cohomologyMap (M.theta 0) (isBimodHom_theta M 0) a j b a' b ha (add_zero b) x = 0 := by
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  rw [cohomologyMap_hochschildClass, hochschildClass_eq_zero_iff]
  subst ha
  exact compLeft_theta_zero_mem_hochschildCoboundary M φ.2

end ThetaZero

end Crossing

end Soergel
