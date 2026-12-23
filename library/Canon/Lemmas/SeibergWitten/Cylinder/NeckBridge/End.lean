/-
Monopoles on ends and necks of a manifold which are flat up to a rotation of the frame.
-/
import Canon.Lemmas.Manifold.CoordinateMapVolume
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.HalfInfinite
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.RotatedFlat

/-!
# Monopoles on ends and necks of a manifold

Let `Φ` map the half space `0 < y 2`, or a slab, into a region of a framed manifold which is flat
up to rotation, carry the coordinate fields to the turned ones and be injective up to discrete periods
of irrational slope.  A unit box covers no point of the region more than a fixed number of times,
so the curvature of a monopole on boxes is bounded by its energy on the region, or by the square
integral of the distance of the spinor to the constant solution.  Hence the monopole, read in the
turned frame and in the unitary gauge, falls off exponentially along the end, and along a long neck.

## Main results

* `SeibergWitten.Cylinder.IsRotatedFlatRegion.setIntegral_box_le`: integrals over boxes.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.setIntegral_box_curvature_sq_le`: the bound by the
  energy.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.setIntegral_box_curvature_sq_le_of_spinor`: the
  bound by the distance to the constant solution.
* `SeibergWitten.Cylinder.exists_neckEnergy_le_of_end`: the decay along an end, and
  `exists_neckEnergy_le_of_end_of_sliceNets` the same uniformly in the periods.
* `SeibergWitten.Cylinder.exists_neckEnergy_le_of_isRotatedFlatRegion`: the decay along a neck.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

/-- A discrete set of horizontal periods meets no small square but in zero. -/
theorem exists_nat_horizontal {L : Set (Fin 3 → ℝ)} (hL : ∀ l ∈ L, l 2 = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hdisc : ∀ l ∈ L, ‖l‖ < ρ → l = 0) :
    ∃ N : ℕ, ∀ l ∈ L, |l 0| * N ≤ 1 → |l 1| * N ≤ 1 → l = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ρ)
  rw [div_lt_iff₀ hρ] at hN
  refine ⟨N, fun l hl h0 h1 => hdisc l hl ((pi_norm_lt_iff hρ).2 fun i => ?_)⟩
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact lt_of_mul_lt_mul_right (by linarith : |l 0| * N < ρ * N) (Nat.cast_nonneg N)
  · exact lt_of_mul_lt_mul_right (by linarith : |l 1| * N < ρ * N) (Nat.cast_nonneg N)
  · simpa [hL l hl] using hρ

/-- A map which is injective up to periods that meet no square of side `1 / N` but in zero is
injective on the pieces of that side of a horizontally bounded set. -/
theorem exists_injOn_cover {X : Type*} {Φ : (Fin 3 → ℝ) → X} {B : Set (Fin 3 → ℝ)} {N k : ℕ}
    (hinj : ∀ y ∈ B, ∀ z ∈ B, Φ y = Φ z → |(z - y) 0| * N ≤ 1 → |(z - y) 1| * N ≤ 1 → z = y)
    {p q : ℝ} (hB : ∀ y ∈ B, (0 ≤ y 0 - p ∧ (y 0 - p) * N ≤ k) ∧ 0 ≤ y 1 - q ∧ (y 1 - q) * N ≤ k) :
    ∃ P : Fin (k + 1) × Fin (k + 1) → Set (Fin 3 → ℝ),
      (∀ j, MeasurableSet (P j)) ∧ B ⊆ ⋃ j, P j ∧ ∀ j, InjOn Φ (B ∩ P j) := by
  refine ⟨fun j => {y | (y 0 - p) * N ∈ Icc (j.1 : ℝ) (j.1 + 1) ∧
      (y 1 - q) * N ∈ Icc (j.2 : ℝ) (j.2 + 1)},
    fun j => ((isClosed_Icc.preimage (by fun_prop)).inter
      (isClosed_Icc.preimage (by fun_prop))).measurableSet, fun y hy => ?_,
    fun j y hy y' hy' he' => (hinj y hy.1 y' hy'.1 he'
      (by
        rw [Pi.sub_apply, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← abs_mul, abs_le]
        constructor <;> nlinarith [hy.2.1.1, hy.2.1.2, hy'.2.1.1, hy'.2.1.2])
      (by
        rw [Pi.sub_apply, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← abs_mul, abs_le]
        constructor <;> nlinarith [hy.2.2.1, hy.2.2.2, hy'.2.2.1, hy'.2.2.2])).symm⟩
  obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := hB y hy
  have hk : ∀ t : ℝ, 0 ≤ t → t ≤ k → ∃ i : Fin (k + 1), t ∈ Icc (i : ℝ) (i + 1) := fun t ht ht' =>
    ⟨⟨⌊t⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le ht')⟩, Nat.floor_le ht, (Nat.lt_floor_add_one _).le⟩
  obtain ⟨i, hi⟩ := hk _ (mul_nonneg ha (Nat.cast_nonneg N)) ha'
  obtain ⟨j, hj⟩ := hk _ (mul_nonneg hb (Nat.cast_nonneg N)) hb'
  exact mem_iUnion.2 ⟨(i, j), hi, hj⟩

/-- The periods of a collar are discrete. -/
theorem IsTorusCollar.exists_pos_discrete {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Φ : (Fin 3 → ℝ) → M}
    {L : AddSubgroup (Fin 3 → ℝ)} {ℓ : ℝ} (hΦ : IsTorusCollar I Φ L ℓ) :
    ∃ ρ > 0, ∀ l ∈ L, ‖l‖ < ρ → l = 0 := by
  obtain ⟨b, hb, hL⟩ := hΦ.exists_basis
  set D := b 0 0 * b 1 1 - b 0 1 * b 1 0
  set S := |b 0 0| + |b 1 0| + |b 0 1| + |b 1 1| + 1
  have hS : 0 < S := by positivity
  refine ⟨|D| / S, div_pos (abs_pos.2 hb) hS, fun l hl hlt => ?_⟩
  obtain ⟨n, rfl⟩ := (hL l).1 hl
  set l := (n 0 : ℝ) • b 0 + (n 1 : ℝ) • b 1
  have hlt' : ‖l‖ * S < |D| := (lt_div_iff₀ hS).1 hlt
  have h : ∀ (k : ℤ) (x y : ℝ), (k : ℝ) * D = l 0 * x + l 1 * y → |x| + |y| ≤ S → k = 0 :=
    fun k x y hk hxy => Int.abs_lt_one_iff.1 <| by
      have h1 : |(k : ℝ)| * |D| < 1 * |D| := by
        rw [← abs_mul, hk, one_mul]
        refine lt_of_le_of_lt ((abs_add_le _ _).trans ?_) hlt'
        rw [abs_mul, abs_mul]
        refine le_trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg x))
          (mul_le_mul_of_nonneg_right ?_ (abs_nonneg y))) ((mul_add _ _ _).symm.trans_le
            (mul_le_mul_of_nonneg_left hxy (norm_nonneg l)))
        · simpa using norm_le_pi_norm l 0
        · simpa using norm_le_pi_norm l 1
      exact_mod_cast lt_of_mul_lt_mul_right h1 (abs_nonneg D)
  have h0 := h (n 0) (b 1 1) (-b 1 0) (by simp [l, D]; ring)
    (by simp only [abs_neg, S]; linarith [abs_nonneg (b 0 0), abs_nonneg (b 0 1)])
  have h1 := h (n 1) (-b 0 1) (b 0 0) (by simp [l, D]; ring)
    (by simp only [abs_neg, S]; linarith [abs_nonneg (b 1 1), abs_nonneg (b 1 0)])
  simp [l, h0, h1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

omit [FiniteDimensional ℝ E] in
/-- The curvature along the last field of a flat monopole, read in the turned frame. -/
theorem IsRotatedFlatRegion.alphaSq_sub_betaSq_flatReading (h : IsRotatedFlatRegion he u U)
    (w : M → ℍ[ℝ] × (Fin 3 → ℝ)) {x : M} (hx : x ∈ U) :
    alphaSq (flatReading he u w x).1 - betaSq (flatReading he u w x).1 =
      ‖(w x).1‖ ^ 2 - 2 * normalBetaSq (direction he u x) (w x).1 := by
  have h1 := h.norm_sq_flatReading w hx
  rw [← alphaSq_add_betaSq] at h1
  have h2 := betaSq_rotQ_axisTurn (h.direction_two x hx) (h.sum_direction_sq x hx) (w x).1
  simp only [flatReading] at h1 ⊢
  linarith

omit [FiniteDimensional ℝ E] in
/-- Over a region flat up to rotation the turned fields differ from the frame by matrices of
determinant one. -/
theorem IsRotatedFlatRegion.exists_matrix_flatField (h : IsRotatedFlatRegion he u U) :
    ∃ A : M → Matrix (Fin 3) (Fin 3) ℝ, (∀ x, |(A x).det| = 1) ∧
      ∀ x ∈ U, ∀ k, flatField he u k x = ∑ j, A x k j • e j x := by
  classical
  refine ⟨fun x => if x ∈ U then axisTurn (direction he u x) else 1, fun x => ?_, fun x hx k => ?_⟩
  · dsimp only
    split_ifs with hx
    · simp [(axisTurn_orthogonal (h.direction_two x hx) (h.sum_direction_sq x hx)).2]
    · simp
  · simp only [if_pos hx]
    rfl

section Boxes

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  (h : IsRotatedFlatRegion he u U) {Φ : (Fin 3 → ℝ) → M} {O : Set (Fin 3 → ℝ)} (hO : IsOpen O)
  (hΦ : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ O) (hΦU : MapsTo Φ O U)
  (hΦd : ∀ y ∈ O, ∀ k,
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y))
  {N : ℕ} (hinj : ∀ y ∈ O, ∀ z ∈ O, Φ y = Φ z →
    |(z - y) 0| * N ≤ 1 → |(z - y) 1| * N ≤ 1 → z = y)
  {p q z z' : ℝ} (hB : Icc ![p, q, z] ![p + 1, q + 1, z'] ⊆ O)

include h hO hΦ hΦU hΦd hinj hB

/-- **Integrals over unit boxes of the end**: the coordinates cover no point more than
`(N + 1) ^ 2` times, so the integral over a box is at most that many times the one over the
region. -/
theorem IsRotatedFlatRegion.setIntegral_box_le {g : M → ℝ}
    (hg : IntegrableOn g U (frameVolume e)) (hg0 : ∀ x ∈ U, 0 ≤ g x) :
    ∫ y in Icc ![p, q, z] ![p + 1, q + 1, z'], g (Φ y) ≤
      ((N + 1 : ℝ) ^ 2) * ∫ x in U, g x ∂frameVolume e := by
  set B := Icc (![p, q, z] : Fin 3 → ℝ) ![p + 1, q + 1, z']
  obtain ⟨A, hA, hAf⟩ := h.exists_matrix_flatField
  obtain ⟨P, hP, hBP, hPi⟩ := exists_injOn_cover (Φ := Φ) (B := B) (k := N)
    (fun y hy z hz => hinj y (hB hy) z (hB hz)) (p := p) (q := q) fun y hy => by
      obtain ⟨h1, h2⟩ := hy
      exact ⟨⟨sub_nonneg.2 (h1 0), mul_le_of_le_one_left (Nat.cast_nonneg N)
          (sub_le_iff_le_add'.2 (h2 0))⟩, sub_nonneg.2 (h1 1),
        mul_le_of_le_one_left (Nat.cast_nonneg N) (sub_le_iff_le_add'.2 (h2 1))⟩
  obtain ⟨hm, hle⟩ := map_restrict_le_nsmul_frameVolume he hO
    (fun y hy => (hΦ.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)) hA
    (fun y hy i => (hΦd y hy i).trans (hAf _ (hΦU hy) i)) hΦU measurableSet_Icc hB hP hBP hPi
  have hgm : AEStronglyMeasurable g ((volume.restrict B).map Φ) :=
    (hg.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous).mono_measure hle
  rw [← integral_map hm hgm]
  refine (integral_mono_measure hle (Measure.ae_smul_measure
    (ae_restrict_of_forall_mem h.isOpen.measurableSet hg0) _) hg.smul_measure_nnreal).trans ?_
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  simp [pow_two]

/-- **The curvature on boxes is bounded by the energy** on the region. -/
theorem IsRotatedFlatRegion.setIntegral_box_curvature_sq_le (r : ℝ)
    {v : M → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hv : IntegrableOn (fun x => ((‖(v x).1‖ ^ 2
      - 2 * normalBetaSq (direction he u x) (v x).1) / 4 - r) ^ 2) U (frameVolume e)) :
    ∫ y in Icc ![p, q, z] ![p + 1, q + 1, z'],
        ((alphaSq (flatReading he u v (Φ y)).1 - betaSq (flatReading he u v (Φ y)).1) / 4 - r) ^ 2 ≤
      ((N + 1 : ℝ) ^ 2) * ∫ x in U, ((‖(v x).1‖ ^ 2
        - 2 * normalBetaSq (direction he u x) (v x).1) / 4 - r) ^ 2 ∂frameVolume e := by
  refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Icc fun y hy => ?_)
    (h.setIntegral_box_le hO hΦ hΦU hΦd hinj hB hv fun x _ => sq_nonneg _)
  simp only [h.alphaSq_sub_betaSq_flatReading v (hΦU (hB hy))]

/-- **The curvature on boxes is bounded by the distance to the constant solution** where the
spinor is bounded. -/
theorem IsRotatedFlatRegion.setIntegral_box_curvature_sq_le_of_spinor {r m : ℝ} (hr : 0 ≤ r)
    {v : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hm : ∀ y ∈ Icc ![p, q, z] ![p + 1, q + 1, z'],
      ‖(v (Φ y)).1‖ ≤ m)
    (hv : IntegrableOn (fun x => ‖(v x).1 - ((2 * √r : ℝ) : ℍ[ℝ])‖ ^ 2) U (frameVolume e))
    (hvc : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ v U) :
    ∫ y in Icc ![p, q, z] ![p + 1, q + 1, z'],
        ((alphaSq (flatReading he u v (Φ y)).1 - betaSq (flatReading he u v (Φ y)).1) / 4 - r) ^ 2 ≤
      ((m + 2 * √r) ^ 2 * (9 / 16)) * (((N + 1 : ℝ) ^ 2) *
        ∫ x in U, ‖(v x).1 - ((2 * √r : ℝ) : ℍ[ℝ])‖ ^ 2 ∂frameVolume e) := by
  have hc : ContinuousOn (fun y => (v (Φ y)).1) (Icc ![p, q, z] ![p + 1, q + 1, z']) :=
    continuous_fst.comp_continuousOn
      (hvc.continuousOn.comp (hΦ.continuousOn.mono hB) fun y hy => hΦU (hB hy))
  refine le_trans (setIntegral_mono_on_ae ?_ (((hc.sub continuousOn_const).norm.pow 2).const_mul
    ((m + 2 * √r) ^ 2 * (9 / 16)) |>.integrableOn_compact isCompact_Icc) measurableSet_Icc
    (ae_of_all _ fun y hy => ?_)) (le_of_eq_of_le (integral_const_mul _ _)
      (mul_le_mul_of_nonneg_left (h.setIntegral_box_le hO hΦ hΦU hΦd hinj hB hv
        fun x _ => sq_nonneg _) (by positivity)))
  · refine ContinuousOn.integrableOn_compact isCompact_Icc
      (((ContinuousOn.congr ?_ fun y hy => by
        rw [h.alphaSq_sub_betaSq_flatReading v (hΦU (hB hy))]).div_const 4).sub
        continuousOn_const |>.pow 2)
    have hd := h.contMDiffOn_direction.continuousOn.comp (hΦ.continuousOn.mono hB)
      fun y hy => hΦU (hB hy)
    have hn : Continuous fun w : (Fin 3 → ℝ) × ℍ[ℝ] => normalBetaSq w.1 w.2 := by
      have hI : Continuous fun q : ℍ[ℝ] => q.imI := Quaternion.continuous_imI
      have hJ : Continuous fun q : ℍ[ℝ] => q.imJ := Quaternion.continuous_imJ
      have hK : Continuous fun q : ℍ[ℝ] => q.imK := Quaternion.continuous_imK
      simp only [normalBetaSq]
      fun_prop
    have hnb : ContinuousOn (fun y => normalBetaSq (direction he u (Φ y)) (v (Φ y)).1)
        (Icc ![p, q, z] ![p + 1, q + 1, z']) :=
      hn.comp_continuousOn (f := fun y => (direction he u (Φ y), (v (Φ y)).1)) (hd.prodMk hc)
    have hn2 : ContinuousOn (fun y => ‖(v (Φ y)).1‖ ^ 2)
        (Icc ![p, q, z] ![p + 1, q + 1, z']) := hc.norm.pow 2
    exact hn2.sub (hnb.const_mul 2)
  set ψ := (v (Φ y)).1
  set d := ψ - ((2 * √r : ℝ) : ℍ[ℝ])
  rw [h.alphaSq_sub_betaSq_flatReading v (hΦU (hB hy))]
  have hm' := hm y hy
  have hb0 := normalBetaSq_nonneg (n := direction he u (Φ y)) (by
    simpa [Fin.sum_univ_three] using h.sum_direction_sq _ (hΦU (hB hy))) ψ
  have hb1 : normalBetaSq (direction he u (Φ y)) ψ ≤ ‖d‖ ^ 2 := by
    refine le_of_eq_of_le ?_ (normalBetaSq_le (direction he u (Φ y)) d)
    simp [normalBetaSq, d]
  have hc0 : ‖((2 * √r : ℝ) : ℍ[ℝ])‖ = 2 * √r := by
    rw [Quaternion.norm_coe, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : |‖ψ‖ - 2 * √r| ≤ ‖d‖ := by rw [← hc0]; exact abs_norm_sub_norm_le _ _
  have h2 : ‖d‖ ≤ m + 2 * √r := (norm_sub_le _ _).trans (by rw [hc0]; linarith)
  have h3 : |‖ψ‖ ^ 2 - 4 * r| ≤ ‖d‖ * (m + 2 * √r) := by
    rw [show ‖ψ‖ ^ 2 - 4 * r = (‖ψ‖ - 2 * √r) * (‖ψ‖ + 2 * √r) by
      linear_combination (-4 : ℝ) * (Real.mul_self_sqrt hr).symm, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ψ‖ + 2 * √r)]
    exact mul_le_mul h1 (by linarith) (by positivity) (norm_nonneg d)
  have h4 : normalBetaSq (direction he u (Φ y)) ψ ≤ ‖d‖ * (m + 2 * √r) :=
    hb1.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg d))
  have h5 : |(‖ψ‖ ^ 2 - 2 * normalBetaSq (direction he u (Φ y)) ψ) / 4 - r| ≤
      3 / 4 * (‖d‖ * (m + 2 * √r)) := abs_le.2 ⟨by linarith [(abs_le.1 h3).1],
    by linarith [(abs_le.1 h3).2]⟩
  refine le_of_le_of_eq (sq_le_sq' (abs_le.1 h5).1 (abs_le.1 h5).2) ?_
  simp only [Pi.sub_apply, Pi.pow_apply, d, ψ]
  ring

end Boxes

variable [BoundarylessManifold I M]

/-- **Monopoles decay along an end flat up to rotation, uniformly in the periods**: read in the
turned frame along periodic coordinates of the end, with periods of a family with slice nets, a
monopole with bounded curvature on boxes is close to the constant solution at a fixed distance
from the start, and in the unitary gauge its energy on pieces of length two falls off
exponentially; the constants do not depend on the member of the family. -/
theorem exists_neckEnergy_le_of_end_of_sliceNets {r : ℝ} (hr : 0 < r)
    {𝓛 : Set (Set (Fin 3 → ℝ))} (hnets : HasSliceNets 𝓛) :
    ∃ δ θ B : ℝ, 0 < δ ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ E₀ : ℝ, ∃ D : ℝ,
      ∀ A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), (∀ y, A y 2 = y 2) →
      ∀ L ∈ 𝓛, (∀ l ∈ L, l 2 = 0) → (∀ i : Fin 3, i ≠ 2 → A (Pi.single i 1) ∈ L) →
      ∀ (e : Fin 3 → (x : M) → TangentSpace I x) (he : IsLocalFrameOn I E ∞ e univ)
        (u : (x : M) → TangentSpace I x) (U : Set M), IsRotatedFlatRegion he u U →
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) → (∀ x, u x ≠ 0) →
      ∀ Φ : (Fin 3 → ℝ) → M, ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ {y | 0 < y 2} →
      MapsTo Φ {y | 0 < y 2} U →
      (∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ k,
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y)) →
      (∀ l ∈ L, ∀ y : Fin 3 → ℝ, 0 < y 2 → Φ (y + l) = Φ y) →
      ∀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x ∈ U, ∀ k, η x ![flatField he u (k + 1) x, flatField he u (k + 2) x] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ η₀ : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ y k, η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ v : M → ℍ[ℝ] × (Fin 3 → ℝ), ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ v U →
      (∀ x ∈ U, seibergWittenAt he u η x (v x, fun i => frameDeriv e i v x) = 0) →
      ((∀ y : Fin 3 → ℝ, 1 < y 2 → ‖(v (Φ y)).1‖ ^ 2 ≤ 4 * r + 112) →
        ∀ p q z z' : ℝ, 1 < z → z ≤ z' → ∫ y in Icc ![p, q, z] ![p + 1, q + 1, z'],
          ((alphaSq (flatReading he u v (Φ y)).1 - betaSq (flatReading he u v (Φ y)).1) / 4
            - r) ^ 2 ≤ E₀) →
      (∀ y : Fin 3 → ℝ, D ≤ y 2 →
        |alphaSq (flatReading he u v (Φ y)).1 - 4 * r| ≤ ε ∧
        betaSq (flatReading he u v (Φ y)).1 ≤ ε ∧
        (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
          (fun z => (flatReading he u v (Φ z)).2) y).1.imI = 0 ∧
        pairing (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
            (fun z => (flatReading he u v (Φ z)).2) y)
          (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
            (fun z => (flatReading he u v (Φ z)).2) y) ≤ (5 + 12 / r) * ε ∧
        (∑ j, (fderiv ℝ (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
          fun z => (flatReading he u v (Φ z)).2) y (Pi.single j 1)).1.re ^ 2) ≤
            (5 + 12 / r) * ε ∧
        seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₀ y
          ((((2 * √r : ℝ) : ℍ[ℝ]) + (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
                (fun z => (flatReading he u v (Φ z)).2) y).1,
              (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
                (fun z => (flatReading he u v (Φ z)).2) y).2),
            fun i => ((fderiv ℝ (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
                fun z => (flatReading he u v (Φ z)).2) y (Pi.single i 1)).1,
              (fderiv ℝ (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
                fun z => (flatReading he u v (Φ z)).2) y (Pi.single i 1)).2)) = 0) ∧
      ∀ (n : ℕ) (t : ℝ), 1 ≤ n → D + 2 * n ≤ t →
        neckEnergy A (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
          fun z => (flatReading he u v (Φ z)).2) t (t + 2) ≤ B * θ ^ n * ε := by
  obtain ⟨δ, θ, B, hδ, hθ, hθ1, hB, h⟩ :=
    exists_neckEnergy_le_of_halfNeck hr hnets
  refine ⟨δ, θ, B, hδ, hθ, hθ1, hB, fun ε hε hεδ E₀ => ?_⟩
  obtain ⟨D, hD⟩ := h ε hε hεδ E₀
  obtain ⟨R, hR⟩ := hnets.exists_box
  refine ⟨D, fun A hA L hL𝓛 hL hAL e he u U hU hu hu0 Φ hΦ hΦU hΦd hΦL
    η hη η₀ hη₀ v hv hsol hE => ?_⟩
  obtain ⟨hs, heq⟩ := hU.pullback hu hu0 (isOpen_lt continuous_const (continuous_apply 2))
    hΦ hΦU hΦd
    (fun y hy k => (hη₀ y k).trans (hη _ (hΦU hy) k).symm) hv hsol
  have hL' : ∀ l ∈ L, ∀ y : Fin 3 → ℝ, 0 < y 2 →
      flatReading he u v (Φ (y + l)) = flatReading he u v (Φ y) := fun l hl y hy =>
    congrArg (flatReading he u v) (hΦL l hl y hy)
  have hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ L, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R := fun x =>
    let ⟨l, hl, h0, h1, _⟩ := hR L hL𝓛 x
    ⟨l, hl, h0, h1⟩
  exact hD A hA L hL𝓛 hL hAL η₀ hη₀ (fun y => flatReading he u v (Φ y)) hs hL' heq (hE fun y hy =>
    (hU.norm_sq_flatReading v (hΦU (show (0 : ℝ) < y 2 by linarith))).symm.trans_le
      (norm_sq_le_of_halfNeck hr.le hL hbox hη₀ hs hL' heq hy))

/-- **Monopoles decay along an end flat up to rotation**: read in the turned frame along
periodic coordinates of the end a monopole with bounded curvature on boxes is close to the
constant solution at a fixed distance from the start, and in the unitary gauge its energy on
pieces of length two falls off exponentially. -/
theorem exists_neckEnergy_le_of_end {r : ℝ} (hr : 0 < r)
    (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hA : ∀ y, A y 2 = y 2) {R : ℝ}
    {L : Set (Fin 3 → ℝ)} (hL : ∀ l ∈ L, l 2 = 0)
    (hAL : ∀ i : Fin 3, i ≠ 2 → A (Pi.single i 1) ∈ L)
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ L, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R)
    (hdense : Dense ((fun l : Fin 3 → ℝ => l 1) '' L)) :
    ∃ δ θ B : ℝ, 0 < δ ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ E₀ : ℝ, ∃ D : ℝ,
      ∀ (e : Fin 3 → (x : M) → TangentSpace I x) (he : IsLocalFrameOn I E ∞ e univ)
        (u : (x : M) → TangentSpace I x) (U : Set M), IsRotatedFlatRegion he u U →
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) → (∀ x, u x ≠ 0) →
      ∀ Φ : (Fin 3 → ℝ) → M, ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ {y | 0 < y 2} →
      MapsTo Φ {y | 0 < y 2} U →
      (∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ k,
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y)) →
      (∀ l ∈ L, ∀ y : Fin 3 → ℝ, 0 < y 2 → Φ (y + l) = Φ y) →
      ∀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x ∈ U, ∀ k, η x ![flatField he u (k + 1) x, flatField he u (k + 2) x] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ η₀ : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ y k, η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ v : M → ℍ[ℝ] × (Fin 3 → ℝ), ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ v U →
      (∀ x ∈ U, seibergWittenAt he u η x (v x, fun i => frameDeriv e i v x) = 0) →
      ((∀ y : Fin 3 → ℝ, 1 < y 2 → ‖(v (Φ y)).1‖ ^ 2 ≤ 4 * r + 112) →
        ∀ p q z z' : ℝ, 1 < z → z ≤ z' → ∫ y in Icc ![p, q, z] ![p + 1, q + 1, z'],
          ((alphaSq (flatReading he u v (Φ y)).1 - betaSq (flatReading he u v (Φ y)).1) / 4
            - r) ^ 2 ≤ E₀) →
      (∀ y : Fin 3 → ℝ, D ≤ y 2 →
        |alphaSq (flatReading he u v (Φ y)).1 - 4 * r| ≤ ε ∧
        betaSq (flatReading he u v (Φ y)).1 ≤ ε ∧
        (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
          (fun z => (flatReading he u v (Φ z)).2) y).1.imI = 0 ∧
        pairing (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
            (fun z => (flatReading he u v (Φ z)).2) y)
          (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
            (fun z => (flatReading he u v (Φ z)).2) y) ≤ (5 + 12 / r) * ε ∧
        (∑ j, (fderiv ℝ (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
          fun z => (flatReading he u v (Φ z)).2) y (Pi.single j 1)).1.re ^ 2) ≤
            (5 + 12 / r) * ε ∧
        seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₀ y
          ((((2 * √r : ℝ) : ℍ[ℝ]) + (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
                (fun z => (flatReading he u v (Φ z)).2) y).1,
              (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
                (fun z => (flatReading he u v (Φ z)).2) y).2),
            fun i => ((fderiv ℝ (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
                fun z => (flatReading he u v (Φ z)).2) y (Pi.single i 1)).1,
              (fderiv ℝ (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
                fun z => (flatReading he u v (Φ z)).2) y (Pi.single i 1)).2)) = 0) ∧
      ∀ (n : ℕ) (t : ℝ), 1 ≤ n → D + 2 * n ≤ t →
        neckEnergy A (unitaryField r (fun z => (flatReading he u v (Φ z)).1)
          fun z => (flatReading he u v (Φ z)).2) t (t + 2) ≤ B * θ ^ n * ε := by
  obtain ⟨δ, θ, B, hδ, hθ, hθ1, hB, h⟩ :=
    exists_neckEnergy_le_of_end_of_sliceNets (I := I) (M := M) hr (.singleton hL hbox hdense)
  refine ⟨δ, θ, B, hδ, hθ, hθ1, hB, fun ε hε hεδ E₀ => ?_⟩
  obtain ⟨D, hD⟩ := h ε hε hεδ E₀
  exact ⟨D, hD A hA L rfl hL hAL⟩

/-- **Monopoles decay along long necks flat up to rotation**: read in the turned frame along
periodic coordinates of the neck, with constants which depend on the periods and the bound of
the curvature on boxes only. -/
theorem exists_neckEnergy_le_of_isRotatedFlatRegion {r : ℝ} (hr : 0 < r)
    (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hA : ∀ y, A y 2 = y 2) {R : ℝ}
    {L : Set (Fin 3 → ℝ)} (hL : ∀ l ∈ L, l 2 = 0)
    (hAL : ∀ i : Fin 3, i ≠ 2 → A (Pi.single i 1) ∈ L)
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ L, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R)
    (hdense : Dense ((fun l : Fin 3 → ℝ => l 1) '' L)) :
    ∃ δ θ B : ℝ, 0 < δ ∧ 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ E₀ : ℝ, ∃ D : ℝ,
      ∀ (e : Fin 3 → (x : M) → TangentSpace I x) (he : IsLocalFrameOn I E ∞ e univ)
        (u : (x : M) → TangentSpace I x) (U : Set M), IsRotatedFlatRegion he u U →
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) → (∀ x, u x ≠ 0) →
      ∀ (Φ : (Fin 3 → ℝ) → M) (ℓ : ℝ), ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ (slab ℓ) →
      MapsTo Φ (slab ℓ) U →
      (∀ y ∈ slab ℓ, ∀ k,
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y)) →
      (∀ l ∈ L, ∀ y ∈ slab ℓ, Φ (y + l) = Φ y) →
      ∀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x ∈ U, ∀ k, η x ![flatField he u (k + 1) x, flatField he u (k + 2) x] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ η₀ : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ y k, η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k) →
      ∀ v : M → ℍ[ℝ] × (Fin 3 → ℝ), ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ v U →
      (∀ x ∈ U, seibergWittenAt he u η x (v x, fun i => frameDeriv e i v x) = 0) →
      (∀ z z' : ℝ, -ℓ < z → z ≤ z' → z' < ℓ → ∫ y in Icc ![0, 0, z] ![1, 1, z'],
        ((alphaSq (flatReading he u v (Φ y)).1 - betaSq (flatReading he u v (Φ y)).1) / 4 - r) ^ 2
          ≤ E₀) →
      (∀ y : Fin 3 → ℝ, |y 2| ≤ ℓ - D → |alphaSq (flatReading he u v (Φ y)).1 - 4 * r| ≤ ε ∧
        betaSq (flatReading he u v (Φ y)).1 ≤ ε) ∧
      ∀ (c : ℝ) (N : ℕ), |c| + N + 1 ≤ ℓ - D →
        ∃ w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ), ContDiff ℝ 2 w ∧
          (∀ i : Fin 3, i ≠ 2 → ∀ x, w (x + A (Pi.single i 1)) = w x) ∧
          (∀ y : Fin 3 → ℝ, |y 2 - c| < N →
            w =ᶠ[𝓝 (A y)] unitaryField r (fun z => (flatReading he u v (Φ z)).1)
              (fun z => (flatReading he u v (Φ z)).2) ∧
            (w (A y)).1.imI = 0 ∧ pairing (w (A y)) (w (A y)) ≤ (5 + 12 / r) * ε ∧
            (∑ j, (fderiv ℝ w (A y) (Pi.single j 1)).1.re ^ 2) ≤ (5 + 12 / r) * ε ∧
            seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η₀ (A y)
              ((((2 * √r : ℝ) : ℍ[ℝ]) + (w (A y)).1, (w (A y)).2),
                fun i => ((fderiv ℝ w (A y) (Pi.single i 1)).1,
                  (fderiv ℝ w (A y) (Pi.single i 1)).2)) = 0) ∧
          ∀ k : ℕ, 1 ≤ k → 2 * k ≤ N → neckEnergy A w (c - (N - 2 * k)) (c + (N - 2 * k)) ≤
            B * θ ^ k * ε := by
  obtain ⟨δ, θ, B, hδ, hθ, hθ1, hB, h⟩ :=
    exists_neckEnergy_le_of_bounded hr (.singleton hL hbox hdense)
  refine ⟨δ, θ, B, hδ, hθ, hθ1, hB, fun ε hε hεδ E₀ => ?_⟩
  obtain ⟨D, hD⟩ := h ε hε hεδ (4 * r + 112) E₀
  refine ⟨D + 1, fun e he u U hU hu hu0 Φ ℓ hΦ hΦU hΦd hΦL η hη η₀ hη₀ v hv hsol hE => ?_⟩
  obtain ⟨hs, heq⟩ := hU.pullback hu hu0 (isOpen_slab ℓ) hΦ hΦU hΦd
    (fun y hy k => (hη₀ y k).trans (hη _ (hΦU hy) k).symm) hv hsol
  have hsub : slab (ℓ - 1) ⊆ slab ℓ := fun y hy => by
    rw [mem_slab] at hy ⊢
    linarith
  have hper : ∀ l ∈ L, ∀ y ∈ slab ℓ,
      flatReading he u v (Φ (y + l)) = flatReading he u v (Φ y) := fun l hl y hy =>
    congrArg (flatReading he u v) (hΦL l hl y hy)
  obtain ⟨hclose, hdec⟩ := hD A hA L rfl hL hAL η₀ hη₀ (ℓ - 1)
    (fun y => flatReading he u v (Φ y)) (hs.mono hsub)
    (fun l hl y hy => hper l hl y (hsub hy)) (fun y hy => heq y (hsub hy))
    (fun y hy => norm_sq_le_of_slab hr.le hL hbox hη₀ hs hper heq
      (by linarith [mem_slab.1 hy]))
    fun z z' h1 h2 h3 => hE z z' (by linarith) h2 (by linarith)
  exact ⟨fun y hy => hclose y (by linarith), fun c N hN => hdec c N (by linarith)⟩

end SeibergWitten.Cylinder
