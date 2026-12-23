import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenSections
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-!
# Derivations on a smooth affine curve

The derivatives of the functions on a smooth affine curve along its vector fields have no common
zero, so finitely many of them have sum one.

* `SatakeTheory.CoarseFunctor.span_derivation_eq_top`: the derivatives generate the unit ideal.
* `SatakeTheory.CoarseFunctor.exists_sum_derivation_eq_one`: vector fields on an affine open of a
  smooth curve, as differential operators.
-/

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals
open KaehlerDifferential RingHom

universe u

namespace SatakeTheory.CoarseFunctor

section

variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O]

/-- Differential forms do not vanish at a point with a neighbourhood where they have a basis. -/
theorem smul_top_ne_top (t : O) (Ot : Type*) [CommRing Ot] [Algebra O Ot] [Algebra k Ot]
    [IsScalarTower k O Ot] [IsLocalization.Away t Ot] {ι : Type*} [Nonempty ι]
    (b : Module.Basis ι Ot Ω[Ot⁄k]) {m : Ideal O} [m.IsMaximal] (ht : t ∉ m) :
    (m • ⊤ : Submodule O Ω[O⁄k]) ≠ ⊤ := by
  intro h
  let i := Classical.arbitrary ι
  let J := m.map (algebraMap O Ot)
  have hJ (x : Ω[O⁄k]) : b.coord i (map k k O Ot x) ∈ J := by
    refine Submodule.smul_induction_on (h.ge (Submodule.mem_top (x := x))) (fun r hr y _ ↦ ?_)
      fun x y hx hy ↦ ?_
    · rw [map_smul, ← algebraMap_smul Ot, map_smul]
      exact J.mul_mem_right _ (Ideal.mem_map_of_mem _ hr)
    · rw [map_add, map_add]
      exact J.add_mem hx hy
  have hT : (⊤ : Submodule Ot Ω[Ot⁄k]) ≤ Submodule.comap (b.coord i) J := by
    rw [← span_range_map_derivation_of_isLocalization k O Ot (.powers t), Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    exact hJ _
  refine (IsLocalization.map_algebraMap_ne_top_iff_disjoint (.powers t) Ot m).2
    ((Ideal.disjoint_powers_iff_notMem _ ‹m.IsMaximal›.isPrime.isRadical).2 ht)
    ((Ideal.eq_top_iff_one _).2 ?_)
  simpa using hT (Submodule.mem_top (x := b i))

end

/-- **The derivatives of functions on a smooth affine scheme** of positive dimension have no common
zero. -/
theorem span_derivation_eq_top {k O : Type u} [CommRing k] [CommRing O] [Algebra k O] {n : ℕ}
    (hn : n ≠ 0) (h : Locally (IsStandardSmoothOfRelativeDimension n) (algebraMap k O)) :
    Ideal.span (Set.range fun x : Derivation k O O × O ↦ x.1 x.2) = ⊤ := by
  have : Algebra.Smooth k O := smooth_algebraMap.1
    (smooth_iff_locally_isStandardSmooth.2 (locally_of_locally (fun h ↦ h.isStandardSmooth) h))
  by_contra hT
  obtain ⟨m, hm, hTm⟩ := Ideal.exists_le_maximal _ hT
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨t, htr, ht⟩ : ∃ t ∈ r, t ∉ m := by
    by_contra! h
    exact hm.ne_top (top_le_iff.1 (hr.ge.trans (Ideal.span_le.2 h)))
  have h' := h t htr
  rw [← IsScalarTower.algebraMap_eq, isStandardSmoothOfRelativeDimension_algebraMap] at h'
  have : Nontrivial (Localization.Away t) := not_subsingleton_iff_nontrivial.1 fun h ↦ by
    obtain ⟨n, hn⟩ := (IsLocalization.subsingleton_iff (M := .powers t)).1 h
    have hn : t ^ n = 0 := hn
    exact ht (hm.isPrime.mem_of_pow_mem n (hn ▸ m.zero_mem))
  have := h'.isStandardSmooth
  have hd := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := k)
    (S := Localization.Away t) n
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  -- The functionals of a dual basis would take values in the maximal ideal.
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := O) (P := Ω[O⁄k])).1 inferInstance
  have hφ (φ : Ω[O⁄k] →ₗ[O] O) : (⊤ : Submodule O Ω[O⁄k]) ≤ Submodule.comap φ m := by
    rw [← span_range_derivation k O, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    exact hTm (Ideal.subset_span ⟨(φ.compDer (D k O), f), rfl⟩)
  refine smul_top_ne_top t (Localization.Away t)
    (Module.finBasisOfFinrankEq _ _ (Module.finrank_eq_of_rank_eq hd)) ht
    (Submodule.eq_top_iff'.2 fun x ↦ ?_)
  have hx := congr($hs x)
  rw [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.linearCombination_apply] at hx
  rw [← hx]
  exact sum_mem fun p _ ↦ Submodule.smul_mem_smul (hφ (Finsupp.lapply p ∘ₗ s) trivial) trivial

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [SmoothOfRelativeDimension 1 X.hom]

/-- **Derivations on an affine open of a smooth curve**: finitely many of them, which are
differential operators, have values with sum one. -/
theorem exists_sum_derivation_eq_one {U : X.left.Opens} (hU : IsAffineOpen U) :
    ∃ (n : ℕ) (θ : Fin n → Derivation k Γ(X.left, U) Γ(X.left, U)) (f : Fin n → Γ(X.left, U))
      (P : Fin n → differentialOperatorsOn X U), ∑ i, θ i (f i) = 1 ∧
        ∀ i r, P i * mulOn X U r = mulOn X U r * P i + mulOn X U (θ i r) := by
  have h : Locally (IsStandardSmoothOfRelativeDimension 1) (algebraMap k Γ(X.left, U)) :=
    (locally_respectsIso isStandardSmoothOfRelativeDimension_respectsIso).2
      (X.hom.appLE ⊤ U (le_top.trans_eq X.hom.preimage_top.symm)).hom
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
      (HasRingHomProperty.appLE (@SmoothOfRelativeDimension 1) X.hom inferInstance
        ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ _)
  obtain ⟨n, a, g, hg⟩ := Submodule.mem_span_set'.1
    ((Ideal.eq_top_iff_one _).1 (span_derivation_eq_top one_ne_zero h))
  choose x hx using fun i ↦ (g i).2
  let θ (i : Fin n) := a i • (x i).1
  refine ⟨n, θ, fun i ↦ (x i).2, fun i ↦ (openOperatorsEquiv hU).symm
    ⟨θ i, 1, Derivation.isDifferentialOperatorLE_one _⟩, ?_, fun i r ↦ ?_⟩
  · rw [← hg]
    exact Finset.sum_congr rfl fun i _ ↦ congr(a i • $(hx i))
  · refine (openOperatorsEquiv hU).injective (Subtype.ext (LinearMap.ext fun s ↦ ?_))
    rw [map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply, openOperatorsEquiv_mulOn,
      openOperatorsEquiv_mulOn]
    exact ((θ i).leibniz r s).trans congr(r * θ i s + $(mul_comm s (θ i r)))

end SatakeTheory.CoarseFunctor
