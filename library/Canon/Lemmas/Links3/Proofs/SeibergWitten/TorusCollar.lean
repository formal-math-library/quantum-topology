import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.Collar
import Canon.Published3.Manifold3.TorusCollar

/-!
# Collars of tori

A collar of a torus in lattice coordinates comes with its group of periods.  It is an official
collar, for any two vectors that generate the periods.

## Main results

* `Published3.Links.TorusCollar.isTorusCollar_iff`.
-/

open Function Set SeibergWitten.Cylinder
open scoped Manifold ContDiff

namespace Published3.Links.TorusCollar

/-- Two horizontal vectors are linearly independent exactly when their determinant is not zero. -/
theorem linearIndependent_iff_det_ne_zero {P : Fin 2 → Fin 3 → ℝ} (hP : ∀ i, P i 2 = 0) :
    LinearIndependent ℝ P ↔ P 0 0 * P 1 1 - P 0 1 * P 1 0 ≠ 0 := by
  rw [Fintype.linearIndependent_iff]
  simp only [Fin.sum_univ_two, Fin.forall_fin_two]
  constructor
  · intro h h0
    have h1 := h ![P 1 1, -P 0 1] (by
      ext k; fin_cases k <;> simp [hP] <;> linarith)
    have h2 := h ![P 1 0, -P 0 0] (by
      ext k; fin_cases k <;> simp [hP] <;> linarith)
    have h3 := h ![1, 0] (by
      ext k; fin_cases k <;> simp_all)
    simp at h3
  · intro h g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    constructor
    · refine (mul_eq_zero.1 (?_ : g 0 * (P 0 0 * P 1 1 - P 0 1 * P 1 0) = 0)).resolve_right h
      linear_combination P 1 1 * h0 - P 1 0 * h1
    · refine (mul_eq_zero.1 (?_ : g 1 * (P 0 0 * P 1 1 - P 0 1 * P 1 0) = 0)).resolve_right h
      linear_combination P 0 0 * h1 - P 0 1 * h0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A collar of positive width in lattice coordinates is an official one, for two vectors that
generate the group of its periods. -/
theorem isTorusCollar_iff {Φ : (Fin 3 → ℝ) → M} {L : AddSubgroup (Fin 3 → ℝ)} {ℓ : ℝ}
    (hℓ : 0 < ℓ) : SeibergWitten.Cylinder.IsTorusCollar I Φ L ℓ ↔
      ∃ P : Fin 2 → Fin 3 → ℝ, (∀ l, l ∈ L ↔ ∃ m : Fin 2 → ℤ, l = ∑ i, m i • P i) ∧
        Published3.IsTorusCollar I P ℓ Φ := by
  constructor
  · intro h
    obtain ⟨P, hdet, hL⟩ := h.exists_basis
    have hL' (l) : l ∈ L ↔ ∃ m : Fin 2 → ℤ, l = ∑ i, m i • P i := by
      simp only [hL, Fin.sum_univ_two, Int.cast_smul_eq_zsmul]
    have hP (i : Fin 2) : P i 2 = 0 :=
      h.horizontal _ ((hL' _).2 ⟨Pi.single i 1, by simp [Pi.single_apply]⟩)
    refine ⟨P, hL', hℓ, ⟨(linearIndependent_iff_det_ne_zero hP).2 hdet, hP⟩,
      fun y => h.isLocalDiffeomorphAt y.2, fun x y hx hy => ?_⟩
    rw [h.eq_iff x hx y hy, hL']
    simp only [sub_eq_iff_eq_add']
  · rintro ⟨P, hL, -, ⟨hi, hP⟩, hd, heq⟩
    refine ⟨fun y hy => (hd ⟨y, hy⟩).contMDiffAt.contMDiffWithinAt, fun y hy => ?_, fun l hl => ?_,
      fun y hy z hz => ?_, P, (linearIndependent_iff_det_ne_zero hP).1 hi, fun l => ?_⟩
    · exact ((hd ⟨y, hy⟩).mfderivToContinuousLinearEquiv (by simp)).bijective
    · obtain ⟨m, rfl⟩ := (hL l).1 hl
      simp [hP]
    · rw [heq y z hy hz, hL]
      simp only [sub_eq_iff_eq_add']
    · simp only [hL, Fin.sum_univ_two, Int.cast_smul_eq_zsmul]

end Published3.Links.TorusCollar
