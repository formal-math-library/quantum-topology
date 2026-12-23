import Canon.LanglandsStatement.RootSection
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasRetraction
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Lines on a prestack with an affine space as atlas

Let `a₀` be a point of a prestack in groupoids over a polynomial algebra that has with every point
a coproduct over a free extension.  Invertible modules over polynomial algebras over a field are
free and the units of these algebras are constants, so all arrows from `a₀` to a point send a
generator of a line at `a₀` to the same generator.  So every line on the prestack is trivial.

## Main results

* `SatakeTheory.CoarseFunctor.exists_generators_of_atlas`: compatible generators of a line;
* `SatakeTheory.CoarseFunctor.exists_constant_root_of_generators`: a line with compatible generators
  is the square of a constant line.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry LanglandsStatement
open BunUnipotent (IsFreeExtension)

namespace SatakeTheory.CoarseFunctor

section Generators

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The multiples of a generator of an invertible module are the elements, each once. -/
theorem bijective_toSpanSingleton [Module.Invertible R M] {g : M}
    (hg : Submodule.span R {g} = ⊤) : Function.Bijective (LinearMap.toSpanSingleton R M g) :=
  Module.Invertible.bijective_of_surjective
    (LinearMap.range_eq_top.1 ((LinearMap.range_toSpanSingleton g).trans hg))

/-- The product of two generators is a generator. -/
theorem span_tmul_eq_top {N : Type*} [AddCommGroup N] [Module R N] {g : M} {h : N}
    (hg : Submodule.span R {g} = ⊤) (hh : Submodule.span R {h} = ⊤) :
    Submodule.span R {g ⊗ₜ[R] h} = ⊤ := by
  refine top_unique ((TensorProduct.span_tmul_eq_top R M N).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hg.ge (Submodule.mem_top (x := x)))
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (hh.ge (Submodule.mem_top (x := y)))
  exact Submodule.mem_span_singleton.2 ⟨r * s, (TensorProduct.smul_tmul_smul r s g h).symm⟩

end Generators

variable {k : Type u}

section Iso

variable [CommRing k] {Z : ClassicalPrestack k}

/-- Lines with compatible generators are isomorphic. -/
theorem nonempty_iso_of_generators {M M' : StackLine Z} (g : ∀ a, M.module a)
    (g' : ∀ a, M'.module a) (hg : ∀ a, Submodule.span (Z.p.obj a) {g a} = ⊤)
    (hg' : ∀ a, Submodule.span (Z.p.obj a) {g' a} = ⊤)
    (hmap : ∀ {a b : Z.obj} (φ : a ⟶ b), M.map φ (g a) = g b)
    (hmap' : ∀ {a b : Z.obj} (φ : a ⟶ b), M'.map φ (g' a) = g' b) :
    Nonempty (StackLine.Iso M M') := by
  let e : ∀ a, M.module a ≃ₗ[Z.p.obj a] M'.module a := fun a =>
    (LinearEquiv.ofBijective _ (bijective_toSpanSingleton (hg a))).symm ≪≫ₗ
      LinearEquiv.ofBijective _ (bijective_toSpanSingleton (hg' a))
  have he : ∀ a (r : Z.p.obj a), e a (r • g a) = r • g' a := fun a r =>
    congrArg (LinearEquiv.ofBijective _ (bijective_toSpanSingleton (hg' a)))
      ((LinearEquiv.ofBijective _ (bijective_toSpanSingleton (hg a))).symm_apply_apply r)
  refine ⟨⟨e, fun {a b} φ x => ?_⟩⟩
  obtain ⟨r, rfl⟩ := (bijective_toSpanSingleton (hg a)).2 x
  change e b (M.map φ (r • g a)) = M'.map φ (e a (r • g a))
  rw [M.map_smul, hmap, he, he, M'.map_smul, hmap']

/-- The image of a generator is a generator. -/
theorem span_singleton_map_eq_top (L : StackLine Z) {a b : Z.obj} {g : L.module a}
    (hg : Submodule.span (Z.p.obj a) {g} = ⊤) (φ : a ⟶ b) :
    Submodule.span (Z.p.obj b) {L.map φ g} = ⊤ := by
  refine top_unique ((L.span_range_map φ).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hg.ge (Submodule.mem_top (x := x)))
  exact Submodule.mem_span_singleton.2 ⟨_, (L.map_smul φ r g).symm⟩

/-- A line with compatible generators is the square of a constant line. -/
theorem exists_constant_root_of_generators (M : StackLine Z) (g : ∀ a, M.module a)
    (hg : ∀ a, Submodule.span (Z.p.obj a) {g a} = ⊤)
    (hmap : ∀ {a b : Z.obj} (φ : a ⟶ b), M.map φ (g a) = g b) :
    ∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V),
      Nonempty (StackLine.Iso ((StackLine.constant Z V).tensor (StackLine.constant Z V)) M) := by
  have : Module.Invertible k (ModuleCat.of k k) := inferInstanceAs (Module.Invertible k k)
  let t : ∀ a, Z.p.obj a ⊗[k] k := fun a => 1 ⊗ₜ 1
  have ht : ∀ a, Submodule.span (Z.p.obj a) {t a} = ⊤ := fun a =>
    Submodule.eq_top_iff'.2 fun y => by
      induction y with
      | zero => exact zero_mem _
      | add x y hx hy => exact add_mem hx hy
      | tmul r c =>
        have : r ⊗ₜ[k] c = (c • r) • t a := by
          rw [smul_tmul', smul_eq_mul, mul_one, smul_tmul, smul_eq_mul, mul_one]
        exact this ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hmt : ∀ {a b : Z.obj} (φ : a ⟶ b),
      (StackLine.constant Z (ModuleCat.of k k)).map φ (t a) = t b := fun φ =>
    congrArg (· ⊗ₜ[k] (1 : k)) (map_one (Z.p.map φ).hom)
  exact ⟨ModuleCat.of k k, this, nonempty_iso_of_generators (fun a => t a ⊗ₜ[Z.p.obj a] t a) g
    (fun a => span_tmul_eq_top (ht a) (ht a)) hg
    (fun {a b} φ => congrArg₂ (fun x y => x ⊗ₜ[Z.p.obj b] y) (hmt φ) (hmt φ)) hmap⟩

end Iso

section Atlas

variable [Field k] {A : CommAlgCat.{u} k} {n : ℕ}
  (σ : A ≅ CommAlgCat.of k (MvPolynomial (Fin n) k))

include σ

/-- Invertible modules over a polynomial algebra are generated by one element. -/
theorem exists_span_singleton_of_iso (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Invertible A M] : ∃ g : M, Submodule.span A {g} = ⊤ := by
  let e : A ≃* MvPolynomial (Fin n) k := (CommAlgCat.algEquivOfIso σ).toMulEquiv
  have : IsDomain A := e.isDomain _
  have : UniqueFactorizationMonoid A := e.symm.uniqueFactorizationMonoid inferInstance
  obtain ⟨f⟩ := Module.Invertible.free_iff_linearEquiv.1 (inferInstance : Module.Free A M)
  exact ⟨f.symm 1, (LinearMap.range_toSpanSingleton _).symm.trans (LinearMap.range_eq_top.2
    fun x => ⟨f x, by simp [← map_smul]⟩)⟩

/-- The units of a polynomial algebra are constants. -/
theorem exists_eq_algebraMap_of_isUnit {r : A} (hr : IsUnit r) : ∃ c : k, r = algebraMap k A c := by
  obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (hr.map σ.hom.hom)
  exact ⟨c, (CommAlgCat.algEquivOfIso σ).injective (hc.trans (AlgHom.commutes σ.hom.hom c).symm)⟩

end Atlas

section Generators

variable [Field k] {Z : ClassicalPrestack k} {n N : ℕ} {a₀ : Z.obj}
  (σ : Z.p.obj a₀ ≅ CommAlgCat.of k (MvPolynomial (Fin n) k))
  (hpairs : ∀ a, ∃ (b : Z.obj) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b) (x : Fin N → Z.p.obj b),
    IsFreeExtension (Z.p.map m₁) x ∧ ∀ {y : Z.obj} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
      ∃ t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀)

include σ hpairs

/-- All arrows from the atlas to a point send a generator of a line to the same generator. -/
theorem map_eq_map_of_atlas (L : StackLine Z) {g : L.module a₀}
    (hg : Submodule.span (Z.p.obj a₀) {g} = ⊤) {a : Z.obj} (s s' : a₀ ⟶ a) :
    L.map s g = L.map s' g := by
  obtain ⟨b, m₁, m₀, x, hx, hb⟩ := hpairs a₀
  obtain ⟨τ, -⟩ := hx.exists_iso_mvPolynomial_append σ
  obtain ⟨t, rfl, rfl⟩ := hb s s'
  obtain ⟨δ, h₁, h₀⟩ := hb (𝟙 a₀) (𝟙 a₀)
  have hb₁ := bijective_toSpanSingleton (span_singleton_map_eq_top L hg m₁)
  obtain ⟨r, hr : r • L.map m₁ g = L.map m₀ g⟩ := hb₁.2 (L.map m₀ g)
  obtain ⟨r', hr' : r' • L.map m₀ g = L.map m₁ g⟩ :=
    (bijective_toSpanSingleton (span_singleton_map_eq_top L hg m₀)).2 (L.map m₁ g)
  have hu : r' * r = 1 := hb₁.1 <| by
    change (r' * r) • L.map m₁ g = (1 : Z.p.obj b) • L.map m₁ g
    rw [mul_smul, hr, hr', one_smul]
  obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_isUnit τ (IsUnit.of_mul_eq_one_right _ hu)
  have hc : algebraMap k (Z.p.obj a₀) c = 1 := (bijective_toSpanSingleton hg).1 <| by
    have h := congrArg (L.map δ) hr
    rw [L.map_smul, ← L.map_comp, ← L.map_comp, h₁, h₀, L.map_id, AlgHom.commutes] at h
    exact h.trans (one_smul _ g).symm
  have : c = 1 := by
    have : Nontrivial (Z.p.obj a₀) := (CommAlgCat.algEquivOfIso σ).toEquiv.nontrivial
    exact (algebraMap k (Z.p.obj a₀)).injective (hc.trans (map_one _).symm)
  rw [L.map_comp, L.map_comp, ← hr, this, map_one, one_smul]

/-- **Lines on a prestack with an affine space as atlas are trivial.** -/
theorem exists_generators_of_atlas (L : StackLine Z) : ∃ g : ∀ a, L.module a,
    (∀ a, Submodule.span (Z.p.obj a) {g a} = ⊤) ∧
      ∀ {a b : Z.obj} (φ : a ⟶ b), L.map φ (g a) = g b := by
  obtain ⟨g₀, h₀⟩ := exists_span_singleton_of_iso σ (L.module a₀)
  have s : ∀ a, a₀ ⟶ a := fun a => by
    choose b m₁ m₀ x hx using hpairs a
    exact (ClassicalPrestack.nonempty_hom_of_freePairs Z m₁ m₀ hx.1).some
  exact ⟨fun a => L.map (s a) g₀, fun a => span_singleton_map_eq_top L h₀ (s a), fun {a b} φ =>
    (L.map_comp (s a) φ g₀).symm.trans (map_eq_map_of_atlas σ hpairs L h₀ _ _)⟩

end Generators

end SatakeTheory.CoarseFunctor

end
