/-
Diffeomorphisms out of a disjoint union of manifolds, and the cubing map.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.CubicLine
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Diffeomorphisms out of a disjoint union

* `Manifold.exists_diffeomorph_eq_sumElim_iff`: the map `M ⊕ M' → N` induced by `ι : M → N` and
  `ι' : M' → N` is a diffeomorphism exactly when `ι` and `ι'` are injective local diffeomorphisms
  with complementary ranges.
* `Manifold.not_isLocalDiffeomorphAt_cube`: the cubing map `x ↦ x ^ 3` of the real line is not a
  local diffeomorphism at `0`.
* `Manifold.sumEmptyCubing`: the homeomorphism `ℝ ⊕ M' ≃ₜ ℝ`, for an empty space `M'`, which cubes
  the points of the line.
-/

open scoped Manifold Topology ContDiff
open Set

noncomputable section

namespace Manifold

section Sum

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {n : WithTop ℕ∞}

/-- The map `M ⊕ M' → N` which is `ι` on `M` and `ι'` on `M'` is the underlying map of a
diffeomorphism exactly when `ι` and `ι'` are injective local diffeomorphisms whose ranges are
complementary: disjoint, with union `N`. -/
theorem exists_diffeomorph_eq_sumElim_iff {ι : M → N} {ι' : M' → N} :
    (∃ Φ : (M ⊕ M') ≃ₘ^n⟮I, I⟯ N, ⇑Φ = Sum.elim ι ι') ↔
      IsLocalDiffeomorph I I n ι ∧ IsLocalDiffeomorph I I n ι' ∧
        Function.Injective ι ∧ Function.Injective ι' ∧ IsCompl (range ι) (range ι') := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    have hl : IsLocalDiffeomorph I I n (Sum.elim ι ι') := hΦ ▸ Φ.isLocalDiffeomorph
    have hinj : Function.Injective (Sum.elim ι ι') := hΦ ▸ Φ.injective
    have hsurj : Function.Surjective (Sum.elim ι ι') := hΦ ▸ Φ.surjective
    obtain ⟨h1, h2⟩ := isLocalDiffeomorph_sum_iff.1 hl
    refine ⟨h1, h2, hinj.comp Sum.inl_injective, hinj.comp Sum.inr_injective, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      have h : Sum.elim ι ι' (Sum.inr b) = Sum.elim ι ι' (Sum.inl a) := hb
      exact Sum.inr_ne_inl (hinj h)
    · rw [codisjoint_iff]
      change range ι ∪ range ι' = univ
      rw [← Set.Sum.elim_range]
      exact hsurj.range_eq
  · rintro ⟨h1, h2, i1, i2, hc⟩
    have hl : IsLocalDiffeomorph I I n (Sum.elim ι ι') := isLocalDiffeomorph_sum_iff.2 ⟨h1, h2⟩
    have hinj : Function.Injective (Sum.elim ι ι') :=
      i1.sumElim i2 fun a b h => Set.disjoint_left.1 hc.disjoint ⟨a, rfl⟩ ⟨b, h.symm⟩
    have hsurj : Function.Surjective (Sum.elim ι ι') := by
      rw [← Set.range_eq_univ, Set.Sum.elim_range]
      exact codisjoint_iff.1 hc.codisjoint
    exact ⟨hl.diffeomorphOfBijective ⟨hinj, hsurj⟩, rfl⟩

end Sum

/-- The cubing map `x ↦ x ^ 3` of the real line is not a local diffeomorphism at `0`: its
derivative there is zero. -/
theorem not_isLocalDiffeomorphAt_cube :
    ¬ IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : ℝ => x ^ 3) 0 := by
  intro h
  have hf : fderiv ℝ (fun x : ℝ => x ^ 3) 0 = 0 := by
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
      simpa using hasDerivAt_pow 3 (0 : ℝ)
    rw [h3.hasFDerivAt.fderiv]
    ext
    simp
  have hd : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => x ^ 3) 0 = 0 := by
    rw [mfderiv_eq_fderiv]
    exact hf
  have hc := h.mfderivToContinuousLinearEquiv_coe (by simp)
  have h0 : ∀ v, (h.mfderivToContinuousLinearEquiv (by simp)) v = 0 := fun v => by
    rw [← ContinuousLinearEquiv.coe_coe, hc, hd]
    rfl
  have h1 : (1 : ℝ) = (0 : ℝ) :=
    (h.mfderivToContinuousLinearEquiv (by simp)).injective ((h0 _).trans (h0 _).symm)
  exact one_ne_zero h1

/-- For an empty space `M'`, the homeomorphism from the topological sum `ℝ ⊕ M'` onto the line
which cubes the points of the line. -/
def sumEmptyCubing (M' : Type*) [TopologicalSpace M'] [IsEmpty M'] : ℝ ⊕ M' ≃ₜ ℝ :=
  (Homeomorph.sumEmpty ℝ M').trans cubing

/-- The homeomorphism `sumEmptyCubing` is the map induced by the cubing map of the line and any
map `ι'` out of the empty summand. -/
theorem coe_sumEmptyCubing (M' : Type*) [TopologicalSpace M'] [IsEmpty M'] (ι' : M' → ℝ) :
    ⇑(sumEmptyCubing M') = Sum.elim (fun x : ℝ => x ^ 3) ι' := by
  funext p
  rcases p with x | y
  · rfl
  · exact isEmptyElim y

end Manifold
