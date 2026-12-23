import Canon.Lemmas.Lie.Sl2Verma
import Canon.Lie.VermaModule
import Canon.RepresentationTheory.Lie.Localization
import Canon.RepresentationTheory.Lie.ParabolicWeights
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for the Verma modules of a semisimple Lie algebra

* The class of `1` is killed by the root vectors of the positive roots, the Cartan subalgebra
  acts on it by `λ - ρ`, and it generates the module.
* The module is universal: a vector of a module of `U(g)` with these two properties is the image
  of the class of `1` under exactly one homomorphism. This is the property of the induced module
  `U(g) ⊗_{U(b)} K_{λ - ρ}`.
* The left ideal is the one spanned by the elements `x - χ(x)` for `x` in the Borel subalgebra,
  for every character `χ` of the Borel subalgebra that is `λ - ρ` on the Cartan subalgebra: the
  module is `UniversalEnvelopingAlgebra.inducedCharacterModule` of such a character.
* Over the complex numbers every Cartan subalgebra is splitting.
* For `sl₂` with `e` a positive root vector, `ρ(h) = 1`; the module `M(λ)` has the basis
  `fᵏ v`, with `h fᵏ v = (λ(h) - 1 - 2 k) fᵏ v` and `e fᵏ⁺¹ v = (k + 1) (λ(h) - 1 - k) fᵏ v`, so
  it is not zero and not finite dimensional, and the highest weight vector of the module `V(n)`
  of dimension `n + 1` is the image of `v` exactly when `λ(h) = n + 1`, not `n`.
* For `sl₂` with `f` a positive root vector, `ρ(h) = -1` and `f` kills the generator.
-/

noncomputable section

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.IsKilling

namespace ShiftedVermaModuleSanity

open LieModule Module UniversalEnvelopingAlgebra

section general

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base) (l : Dual K H)

/-- The class of `1` in the Verma module: the generator `1 ⊗ 1`. -/
abbrev generator : ShiftedVermaModule H b l := Submodule.Quotient.mk 1

/-- An element of the enveloping algebra applied to the generator is its class. -/
theorem smul_generator (u : UniversalEnvelopingAlgebra K L) :
    u • generator H b l = Submodule.Quotient.mk u := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- The root vectors of the positive roots kill the generator. -/
theorem ι_smul_generator_of_mem_rootSpace {α : H.root} (hα : b.IsPos α) {x : L}
    (hx : x ∈ rootSpace H (α.1 : H → K)) : ι K x • generator H b l = 0 := by
  rw [smul_generator]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.subset_span (Or.inl ⟨α, hα, x, hx, rfl⟩))

/-- The Cartan subalgebra acts on the generator by `λ - ρ`. -/
theorem ι_smul_generator (h : H) :
    ι K (h : L) • generator H b l = (l - halfSumPos H b) h • generator H b l := by
  rw [← algebraMap_smul (UniversalEnvelopingAlgebra K L) ((l - halfSumPos H b) h), smul_generator,
    smul_generator]
  exact (Submodule.Quotient.eq _).2 (Ideal.subset_span (Or.inr ⟨h, rfl⟩))

/-- The generator generates the module. -/
theorem exists_smul_generator (m : ShiftedVermaModule H b l) :
    ∃ u : UniversalEnvelopingAlgebra K L, u • generator H b l = m := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  exact ⟨u, smul_generator H b l u⟩

/-- The universal property of the induced module: a vector of a module of `U(g)` that is killed
by the root vectors of the positive roots and on which the Cartan subalgebra acts by `λ - ρ` is
the image of the generator under exactly one homomorphism. -/
theorem existsUnique_hom {V : Type*} [AddCommGroup V] [Module K V]
    [Module (UniversalEnvelopingAlgebra K L) V] [IsScalarTower K (UniversalEnvelopingAlgebra K L) V]
    (v : V) (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • v = 0)
    (hh : ∀ h : H, ι K (h : L) • v = (l - halfSumPos H b) h • v) :
    ∃! φ : ShiftedVermaModule H b l →ₗ[UniversalEnvelopingAlgebra K L] V,
      φ (generator H b l) = v := by
  have hS : ∀ s ∈ ({u | ∃ α : H.root, b.IsPos α ∧ ∃ x ∈ rootSpace H (α.1 : H → K), u = ι K x} ∪
      {u | ∃ h : H, u = ι K (h : L) - algebraMap K _ ((l - halfSumPos H b) h)} :
        Set (UniversalEnvelopingAlgebra K L)), s • v = 0 := by
    rintro s (⟨α, hα, x, hx, rfl⟩ | ⟨h, rfl⟩)
    · exact hn α hα x hx
    · rw [sub_smul, algebraMap_smul, hh, sub_self]
  refine ⟨Ideal.quotientSpanLift _ v hS, ?_, fun φ hφ => Ideal.quotient_linearMap_ext ?_⟩
  · exact (Ideal.quotientSpanLift_mk _ v hS 1).trans (one_smul _ v)
  · exact hφ.trans ((Ideal.quotientSpanLift_mk _ v hS 1).trans (one_smul _ v)).symm

end general

section complex

/-- Over the complex numbers every Cartan subalgebra of a semisimple Lie algebra is splitting:
the Verma modules are defined for each of them. -/
theorem isTriangularizable_complex {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
    [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    IsTriangularizable ℂ H L :=
  inferInstance

end complex

section borel

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base) (l : Dual K H)

/-- A character of the Borel subalgebra is zero on the root vectors of the positive roots. -/
theorem lieCharacter_apply_of_mem_rootSpace (χ : LieCharacter K (standardParabolic H b ∅))
    {α : H.root} {x : L} (hx : x ∈ rootSpace H (α.1 : H → K))
    (hx' : x ∈ standardParabolic H b ∅) : χ ⟨x, hx'⟩ = 0 := by
  have hnz : α.1.IsNonZero := (Finset.mem_filter.1 α.2).2
  obtain ⟨h, hh⟩ : ∃ h : H, α.1 h ≠ 0 := by
    by_contra hcon
    rw [not_exists] at hcon
    exact hnz (funext fun h => not_not.1 (hcon h))
  have hmem : (h : L) ∈ standardParabolic H b ∅ :=
    LieSubalgebra.subset_lieSpan (Or.inl (Or.inl h.2))
  have h1 : ⁅(⟨h, hmem⟩ : standardParabolic H b ∅), (⟨x, hx'⟩ : standardParabolic H b ∅)⁆ =
      α.1 h • (⟨x, hx'⟩ : standardParabolic H b ∅) :=
    Subtype.ext (lie_eq_smul_of_mem_rootSpace hx h)
  have h2 := lieCharacter_apply_lie χ ⟨h, hmem⟩ ⟨x, hx'⟩
  rw [h1, map_smul, smul_eq_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left hh

/-- The left ideal of the Verma module `M(λ)` is spanned by the elements `x - χ(x)` for `x` in
the Borel subalgebra, for every character `χ` of the Borel subalgebra that is `λ - ρ` on the
Cartan subalgebra. -/
theorem vermaIdeal_eq_span_range (χ : LieCharacter K (standardParabolic H b ∅))
    (hχ : ∀ h : H, χ ⟨h, LieSubalgebra.subset_lieSpan (Or.inl (Or.inl h.2))⟩ =
      (l - halfSumPos H b) h) :
    vermaIdeal H b l = Submodule.span (UniversalEnvelopingAlgebra K L)
      (Set.range fun x : standardParabolic H b ∅ ↦ ι K (x : L) - algebraMap K _ (χ x)) := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro s (⟨α, hα, x, hx, rfl⟩ | ⟨h, rfl⟩)
    · have hx' : x ∈ standardParabolic H b ∅ :=
        LieSubalgebra.subset_lieSpan (Or.inl (Or.inr (Set.mem_biUnion hα hx)))
      refine Submodule.subset_span ⟨⟨x, hx'⟩, ?_⟩
      simp only [lieCharacter_apply_of_mem_rootSpace H b χ hx hx', map_zero, sub_zero]
    · refine Submodule.subset_span ⟨⟨h, LieSubalgebra.subset_lieSpan (Or.inl (Or.inl h.2))⟩, ?_⟩
      simp only [hχ]
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    change ι K x - algebraMap K _ (χ ⟨x, hx⟩) ∈ vermaIdeal H b l
    have hx0 : x ∈ LieSubalgebra.lieSpan K L ((H : Set L) ∪ (⋃ (i : H.root) (_ : b.IsPos i),
        (rootSpace H (i.1 : H → K) : Set L)) ∪
          ⋃ i ∈ (∅ : Set H.root), (rootSpace H (-(i.1 : H → K)) : Set L)) := hx
    revert hx
    induction hx0 using LieSubalgebra.lieSpan_induction with
    | mem x hxs =>
      intro hx
      rcases hxs with (hxs | hxs) | hxs
      · have h1 : ι K x - algebraMap K _ ((l - halfSumPos H b) ⟨x, hxs⟩) ∈ vermaIdeal H b l :=
          Ideal.subset_span (Or.inr ⟨⟨x, hxs⟩, rfl⟩)
        rw [← hχ ⟨x, hxs⟩] at h1
        exact h1
      · obtain ⟨α, hα, hxα⟩ := Set.mem_iUnion₂.1 hxs
        rw [lieCharacter_apply_of_mem_rootSpace H b χ hxα hx, map_zero, sub_zero]
        exact Ideal.subset_span (Or.inl ⟨α, hα, x, hxα, rfl⟩)
      · simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty] at hxs
    | zero =>
      intro hx
      have h0 : χ ⟨0, hx⟩ = 0 := map_zero χ
      rw [h0, map_zero, map_zero, sub_zero]
      exact zero_mem _
    | add x y hx0 hy0 hpx hpy =>
      intro hxy
      have hx : x ∈ standardParabolic H b ∅ := hx0
      have hy : y ∈ standardParabolic H b ∅ := hy0
      have h0 : χ ⟨x + y, hxy⟩ = χ ⟨x, hx⟩ + χ ⟨y, hy⟩ := map_add χ ⟨x, hx⟩ ⟨y, hy⟩
      rw [h0, map_add, map_add, add_sub_add_comm]
      exact add_mem (hpx hx) (hpy hy)
    | smul a x hx0 hpx =>
      intro hax
      have hx : x ∈ standardParabolic H b ∅ := hx0
      have h0 : χ ⟨a • x, hax⟩ = a • χ ⟨x, hx⟩ := map_smul χ a ⟨x, hx⟩
      have h1 : ι K (a • x) - algebraMap K (UniversalEnvelopingAlgebra K L) (a • χ ⟨x, hx⟩) =
          algebraMap K _ a * (ι K x - algebraMap K _ (χ ⟨x, hx⟩)) := by
        rw [map_smul, smul_eq_mul, map_mul, mul_sub, Algebra.smul_def]
      rw [h0, h1]
      exact Ideal.mul_mem_left _ _ (hpx hx)
    | lie x y hx0 hy0 hpx hpy =>
      intro hxy
      have hx : x ∈ standardParabolic H b ∅ := hx0
      have hy : y ∈ standardParabolic H b ∅ := hy0
      have h0 : χ ⟨⁅x, y⁆, hxy⟩ = 0 := lieCharacter_apply_lie χ ⟨x, hx⟩ ⟨y, hy⟩
      have h1 : ι K ⁅x, y⁆ = ι K x * (ι K y - algebraMap K _ (χ ⟨y, hy⟩)) -
          ι K y * (ι K x - algebraMap K _ (χ ⟨x, hx⟩)) +
          (algebraMap K _ (χ ⟨y, hy⟩) * (ι K x - algebraMap K _ (χ ⟨x, hx⟩)) -
            algebraMap K _ (χ ⟨x, hx⟩) * (ι K y - algebraMap K _ (χ ⟨y, hy⟩))) := by
        rw [LieHom.map_lie, Ring.lie_def, mul_sub, mul_sub, mul_sub, mul_sub,
          Algebra.commutes (χ ⟨y, hy⟩) (ι K x), Algebra.commutes (χ ⟨x, hx⟩) (ι K y),
          Algebra.commutes (χ ⟨y, hy⟩) (algebraMap K _ (χ ⟨x, hx⟩))]
        abel
      rw [h0, map_zero, sub_zero, h1]
      exact add_mem (sub_mem (Ideal.mul_mem_left _ _ (hpy hy)) (Ideal.mul_mem_left _ _ (hpx hx)))
        (sub_mem (Ideal.mul_mem_left _ _ (hpx hx)) (Ideal.mul_mem_left _ _ (hpy hy)))

/-- The Verma module `M(λ)` is the module `UniversalEnvelopingAlgebra.inducedCharacterModule` of every
character of the Borel subalgebra that is `λ - ρ` on the Cartan subalgebra. -/
theorem shiftedVermaModule_eq_vermaModule (χ : LieCharacter K (standardParabolic H b ∅))
    (hχ : ∀ h : H, χ ⟨h, LieSubalgebra.subset_lieSpan (Or.inl (Or.inl h.2))⟩ =
      (l - halfSumPos H b) h) :
    ShiftedVermaModule H b l = inducedCharacterModule (standardParabolic H b ∅) χ := by
  unfold ShiftedVermaModule inducedCharacterModule
  rw [vermaIdeal_eq_span_range H b l χ hχ]

end borel

section sl2

open Sl2Chevalley SpecialLinear Polynomial

variable (K : Type*) [Field K] [CharZero K] (b : (rootSystem (cartan K)).Base)
  (l : Dual K (cartan K))

/-- For `sl₂` there is a system of positive roots for which `e` is a positive root vector, and
one for which `f` is: the tests below are about both. -/
theorem exists_base_sl2 :
    (∃ b : (rootSystem (cartan K)).Base, ∀ α : (cartan K).root,
      b.IsPos α ↔ α.1 (hCartan K) = 2) ∧
    ∀ b : (rootSystem (cartan K)).Base,
      (∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) ∨
        (∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = -2) :=
  ⟨exists_base_isPos_iff K, forall_isPos_iff K⟩

/-- For `sl₂` with `e` a positive root vector, `ρ(h) = 1`. -/
theorem halfSumPos_apply_hCartan
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    halfSumPos (cartan K) b (hCartan K) = 1 := by
  classical
  unfold halfSumPos
  rw [LinearMap.smul_apply, sum_root_apply_hCartan K b hb, smul_eq_mul,
    inv_mul_cancel₀ two_ne_zero]

/-- For `sl₂` with `f` a positive root vector, `ρ(h) = -1`. -/
theorem halfSumPos_apply_hCartan_of_neg
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = -2) :
    halfSumPos (cartan K) b (hCartan K) = -1 := by
  classical
  unfold halfSumPos
  rw [LinearMap.smul_apply, sum_root_apply_hCartan_of_neg K b hb, smul_eq_mul, mul_neg,
    inv_mul_cancel₀ two_ne_zero]

/-- For `sl₂` with `e` a positive root vector, `e` kills the generator of `M(λ)`. -/
theorem ι_e_smul_generator (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    ι K (e K) • generator (cartan K) b l = 0 := by
  obtain ⟨α, hα⟩ := exists_root_apply_two K
  exact ι_smul_generator_of_mem_rootSpace (cartan K) b l ((hb α).2 hα)
    (e_mem_rootSpace_of_apply K hα)

/-- For `sl₂` with `e` a positive root vector, `h` acts on the generator of `M(λ)` by
`λ(h) - 1`. -/
theorem ι_h_smul_generator (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    ι K (h K) • generator (cartan K) b l = (l (hCartan K) - 1) • generator (cartan K) b l := by
  have h1 := ι_smul_generator (cartan K) b l (hCartan K)
  rwa [LinearMap.sub_apply, halfSumPos_apply_hCartan K b hb] at h1

/-- For `sl₂` with `f` a positive root vector, `f` kills the generator of `M(λ)` and `h` acts on
it by `λ(h) + 1`. -/
theorem ι_f_smul_generator_of_neg
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = -2) :
    ι K (f K) • generator (cartan K) b l = 0 ∧
      ι K (h K) • generator (cartan K) b l = (l (hCartan K) + 1) • generator (cartan K) b l := by
  obtain ⟨α, hα⟩ := exists_root_apply_neg_two K
  refine ⟨ι_smul_generator_of_mem_rootSpace (cartan K) b l ((hb α).2 hα)
    (f_mem_rootSpace_of_apply K hα), ?_⟩
  have h1 := ι_smul_generator (cartan K) b l (hCartan K)
  rwa [LinearMap.sub_apply, halfSumPos_apply_hCartan_of_neg K b hb, sub_neg_eq_add] at h1

/-- For `sl₂` with `e` a positive root vector, the vectors `fᵏ v` are a basis of `M(λ)`: every
element is `p(f) v` for exactly one polynomial `p`. -/
theorem bijective_aeval_smul_generator
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    Function.Bijective fun p : K[X] => aeval (ι K (f K)) p • generator (cartan K) b l := by
  have hρ := halfSumPos_apply_hCartan K b hb
  have hval : ∀ x : cartan K, (l - halfSumPos (cartan K) b) x =
      x.1.val 0 0 * (l (hCartan K) - 1) := fun x => by
    conv_lhs => rw [eq_smul_hCartan K x]
    rw [map_smul, LinearMap.sub_apply, hρ, smul_eq_mul]
  obtain ⟨α, hα⟩ := exists_root_apply_two K
  refine bijective_aeval_smul_mk (μ := l (hCartan K) - 1) ?_ ?_ ?_
  · rintro s (⟨β, hβ, x, hx, rfl⟩ | ⟨x, rfl⟩)
    · exact vermaRep_ι_apply_one_of_mem_rootSpace K _ ((hb β).1 hβ) hx
    · rw [hval]
      exact vermaRep_ι_sub_apply_one K _ x
  · exact Ideal.subset_span (Or.inl ⟨α, (hb α).2 hα, e K, e_mem_rootSpace_of_apply K hα, rfl⟩)
  · refine Ideal.subset_span (Or.inr ⟨hCartan K, ?_⟩)
    rw [LinearMap.sub_apply, hρ]
    rfl

/-- For `sl₂` with `e` a positive root vector, `h fᵏ v = (λ(h) - 1 - 2 k) fᵏ v` in `M(λ)`. -/
theorem ι_h_smul_pow_smul_generator
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) (k : ℕ) :
    ι K (h K) • ι K (f K) ^ k • generator (cartan K) b l =
      (l (hCartan K) - 1 - 2 * k) • ι K (f K) ^ k • generator (cartan K) b l :=
  Sl2Chevalley.ι_h_smul_pow_smul (ι_e_smul_generator K b l hb) (ι_h_smul_generator K b l hb) k

/-- For `sl₂` with `e` a positive root vector, `e fᵏ⁺¹ v = (k + 1) (λ(h) - 1 - k) fᵏ v` in
`M(λ)`. -/
theorem ι_e_smul_pow_succ_smul_generator
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) (k : ℕ) :
    ι K (e K) • ι K (f K) ^ (k + 1) • generator (cartan K) b l =
      ((k + 1) * (l (hCartan K) - 1 - k)) • ι K (f K) ^ k • generator (cartan K) b l :=
  Sl2Chevalley.ι_e_smul_pow_succ_smul (ι_e_smul_generator K b l hb)
    (ι_h_smul_generator K b l hb) k

/-- The Verma modules of `sl₂` are not zero: the generator is not zero. -/
theorem generator_ne_zero (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    generator (cartan K) b l ≠ 0 := by
  intro h0
  have h1 : (fun p : K[X] => aeval (ι K (f K)) p • generator (cartan K) b l) 1 =
      (fun p : K[X] => aeval (ι K (f K)) p • generator (cartan K) b l) 0 := by
    change aeval (ι K (f K)) 1 • generator (cartan K) b l =
      aeval (ι K (f K)) 0 • generator (cartan K) b l
    rw [h0, smul_zero, smul_zero]
  exact one_ne_zero ((bijective_aeval_smul_generator K b l hb).1 h1)

/-- The Verma modules of `sl₂` are not finite dimensional, so none of them is one of the modules
`V(n)`. -/
theorem not_finite (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    ¬ Module.Finite K (ShiftedVermaModule (cartan K) b l) := by
  intro hfin
  let φ : K[X] →ₗ[K] ShiftedVermaModule (cartan K) b l :=
    ((LinearMap.toSpanSingleton (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) _
      (generator (cartan K) b l)).restrictScalars K).comp
        (aeval (ι K (f K))).toLinearMap
  have hφ : Function.Injective φ := (bijective_aeval_smul_generator K b l hb).1
  exact Polynomial.not_finite (Module.Finite.of_injective φ hφ)

/-- For `sl₂` with `e` a positive root vector, the highest weight vector of the module `V(n)` of
dimension `n + 1` is killed by the left ideal of `M(λ)`, so that it is the image of the generator
under a homomorphism, exactly when `λ(h) = n + 1`: the highest weight of `M(λ)` is `λ - ρ`. -/
theorem forall_mem_vermaIdeal_apply_top_iff
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) (n : ℕ) :
    (∀ u ∈ vermaIdeal (cartan K) b l,
      lift K (toEnd K (sl (Fin 2) K) (Irrep K n)) u Irrep.top = 0) ↔ l (hCartan K) = n + 1 := by
  have hρ := halfSumPos_apply_hCartan K b hb
  have htop : ⁅h K, (Irrep.top : Irrep K n)⁆ = (n : K) • (Irrep.top : Irrep K n) := by
    funext i
    rw [Irrep.h_lie_apply, Irrep.smul_apply, Irrep.top_apply]
    split_ifs with hi
    · rw [hi, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
    · rw [mul_zero, mul_zero]
  have hetop : ⁅e K, (Irrep.top : Irrep K n)⁆ = 0 := by
    funext i
    change (⁅e K, (Irrep.top : Irrep K n)⁆ : Irrep K n) i = 0
    rw [Irrep.e_lie_apply]
    split_ifs with hi
    · rw [Irrep.top_apply, if_neg fun h0 =>
        Nat.succ_ne_zero _ ((congrArg Fin.val h0).trans (Fin.val_zero (n + 1))), mul_zero]
    · rfl
  constructor
  · intro hall
    have h1 := hall _ (Ideal.subset_span (Or.inr ⟨hCartan K, rfl⟩))
    rw [map_sub, LinearMap.sub_apply, lift_ι_apply, toEnd_apply_apply, AlgHom.commutes,
      Module.algebraMap_end_apply, LinearMap.sub_apply, hρ] at h1
    change ⁅h K, (Irrep.top : Irrep K n)⁆ - _ = 0 at h1
    rw [htop, ← sub_smul] at h1
    have h2 := congrFun h1 0
    rw [Irrep.smul_apply, Irrep.top_apply, if_pos rfl, mul_one] at h2
    change (n : K) - (l (hCartan K) - 1) = 0 at h2
    linear_combination -h2
  · intro hl u hu
    refine apply_eq_zero_of_mem_span _ ?_ hu
    rintro s (⟨β, hβ, x, hx, rfl⟩ | ⟨x, rfl⟩)
    · have hx' := (mem_strictUpper_iff K x).1
        (rootSpace_subset_strictUpper K ((hb β).1 hβ) hx)
      have hxe : x = x.val 0 1 • e K := by
        conv_lhs => rw [decomp K x, hx'.1, hx'.2, zero_smul, zero_smul, zero_add, add_zero]
      rw [lift_ι_apply, toEnd_apply_apply, hxe, smul_lie, hetop, smul_zero]
    · have hx : (x : sl (Fin 2) K) = x.1.val 0 0 • h K :=
        congrArg Subtype.val (eq_smul_hCartan K x)
      have hval : (l - halfSumPos (cartan K) b) x = x.1.val 0 0 * n := by
        conv_lhs => rw [eq_smul_hCartan K x]
        rw [map_smul, LinearMap.sub_apply, hρ, hl, smul_eq_mul, add_sub_cancel_right]
      rw [map_sub, LinearMap.sub_apply, lift_ι_apply, toEnd_apply_apply, AlgHom.commutes,
        Module.algebraMap_end_apply, hval]
      generalize x.1.val 0 0 = c at hx
      rw [hx, smul_lie, htop, smul_smul, sub_self]

omit b in
/-- A base with `e` positive exists.  With it every `M(λ)` of `sl₂` has a non-zero generator
killed by `e`, on which `h` acts by `λ(h) - 1`, and is not finite dimensional, so none of the
modules `V(n)` is a Verma module; the top vector of `V(n)` is the image of the generator exactly
when `λ(h) = n + 1`. -/
theorem exists_base_shiftedVermaModule :
    ∃ b : (rootSystem (cartan K)).Base, ∀ l : Dual K (cartan K),
      generator (cartan K) b l ≠ 0 ∧ ι K (e K) • generator (cartan K) b l = 0 ∧
        ι K (h K) • generator (cartan K) b l =
          (l (hCartan K) - 1) • generator (cartan K) b l ∧
        ¬ Module.Finite K (ShiftedVermaModule (cartan K) b l) ∧
        ∀ n : ℕ, (∀ u ∈ vermaIdeal (cartan K) b l,
          lift K (toEnd K (sl (Fin 2) K) (Irrep K n)) u Irrep.top = 0) ↔
            l (hCartan K) = n + 1 :=
  (exists_base_isPos_iff K).elim fun b hb => ⟨b, fun l =>
    ⟨generator_ne_zero K b l hb, ι_e_smul_generator K b l hb, ι_h_smul_generator K b l hb,
      not_finite K b l hb, forall_mem_vermaIdeal_apply_top_iff K b l hb⟩⟩

end sl2

end ShiftedVermaModuleSanity

end LieAlgebra.IsKilling

end
