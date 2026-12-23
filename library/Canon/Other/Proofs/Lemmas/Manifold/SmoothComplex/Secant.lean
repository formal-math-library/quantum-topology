import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Rounding
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Secant maps

The secant map of a map on the space of a finite complex is the mean of its values at the rounded
points. It is piecewise affine, and for fine lattices it differs from a map which is continuously
differentiable on a face by a map with small values and a small Lipschitz constant there.
-/

open Set MeasureTheory intervalIntegral Geometry Filter
open scoped Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {N : ℕ} {e : Fin N → E} {n : ℕ} {x : E} {t : ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The rounded point of lattice coordinates. -/
noncomputable def roundingLatticePoint (e : Fin N → E) (n : ℕ) (v : Fin (N + 1) → ℤ) : E :=
  ∑ i : Fin N, (((v i.castSucc : ℝ) - v i.succ) / n) • e i

/-- The lattice coordinates of the rounded point. -/
noncomputable def latticeCoords (K : SimplicialComplex ℝ E) (e : Fin N → E) (n : ℕ) (x : E)
    (t : ℝ) (k : Fin (N + 1)) : ℤ :=
  ⌊n * cumulativeBary K e k x + t⌋

/-- The box of the lattice coordinates. -/
noncomputable def latticeBox (N n : ℕ) : Finset (Fin (N + 1) → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc 0 (n : ℤ)

/-- The lower end of the interval of shifts which round to given lattice coordinates. -/
noncomputable def shiftLower (K : SimplicialComplex ℝ E) (e : Fin N → E) (n : ℕ) (x : E)
    (v : Fin (N + 1) → ℤ) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty fun k ↦ (v k : ℝ) - n * cumulativeBary K e k x)

/-- The upper end of the interval of shifts which round to given lattice coordinates. -/
noncomputable def shiftUpper (K : SimplicialComplex ℝ E) (e : Fin N → E) (n : ℕ) (x : E)
    (v : Fin (N + 1) → ℤ) : ℝ :=
  min 1 (Finset.univ.inf' Finset.univ_nonempty fun k ↦ (v k : ℝ) + 1 - n * cumulativeBary K e k x)

/-- The length of the interval of shifts which round to given lattice coordinates. -/
noncomputable def shiftLength (K : SimplicialComplex ℝ E) (e : Fin N → E) (n : ℕ) (x : E)
    (v : Fin (N + 1) → ℤ) : ℝ :=
  max 0 (shiftUpper K e n x v - shiftLower K e n x v)

/-- The secant map: the mean of the values at the rounded points. -/
noncomputable def secantMap (K : SimplicialComplex ℝ E) (e : Fin N → E) (n : ℕ) (u : E → F)
    (x : E) : F :=
  ∫ t in (0 : ℝ)..1, u (roundedPoint K e n x t)

variable (he : IsVertexNumbering K e)

include he in
/-- On the space the lattice coordinates lie in the box. -/
theorem latticeCoords_mem_box (hx : x ∈ K.space) (ht : t ∈ Ico (0 : ℝ) 1) :
    latticeCoords K e n x t ∈ latticeBox N n := by
  refine Fintype.mem_piFinset.2 fun k ↦ Finset.mem_Icc.2 ⟨Int.floor_nonneg.2 ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg n) (cumulativeBary_nonneg hx k)) ht.1
  · refine Int.lt_add_one_iff.1 (Int.floor_lt.2 ?_)
    have := mul_le_mul_of_nonneg_left (cumulativeBary_le_one he hx (k : ℕ))
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    push_cast
    linarith [ht.2]

/-- The shifts in the unit interval which round to given coordinates form an interval. -/
theorem mem_shift_iff (v : Fin (N + 1) → ℤ) :
    t ∈ Ico (0 : ℝ) 1 ∧ latticeCoords K e n x t = v ↔
      t ∈ Ico (shiftLower K e n x v) (shiftUpper K e n x v) := by
  simp only [mem_Ico, shiftLower, shiftUpper, max_le_iff, lt_min_iff, Finset.sup'_le_iff,
    Finset.lt_inf'_iff, Finset.mem_univ, true_imp_iff, funext_iff, latticeCoords,
    Int.floor_eq_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    exact ⟨⟨h0, fun k ↦ by linarith [(h k).1]⟩, h1, fun k ↦ by linarith [(h k).2]⟩
  · rintro ⟨⟨h0, h⟩, h1, h'⟩
    exact ⟨⟨h0, h1⟩, fun k ↦ ⟨by linarith [h k], by linarith [h' k]⟩⟩

omit [NormedSpace ℝ F] in
include he in
/-- The values at the rounded points are a finite sum of constants on intervals. -/
theorem comp_roundedPoint_eq (u : E → F) (hx : x ∈ K.space) (ht : t ∈ Ico (0 : ℝ) 1) :
    u (roundedPoint K e n x t) = ∑ v ∈ latticeBox N n,
      (Ico (shiftLower K e n x v) (shiftUpper K e n x v)).indicator
        (fun _ ↦ u (roundingLatticePoint e n v)) t := by
  classical
  rw [Finset.sum_eq_single (latticeCoords K e n x t) (fun v _ hv ↦ indicator_of_notMem
    (fun h ↦ hv ((mem_shift_iff v).2 h).2.symm) _)
    fun h ↦ absurd (latticeCoords_mem_box he hx ht) h,
    indicator_of_mem ((mem_shift_iff _).1 ⟨ht, rfl⟩)]
  rfl

omit [NormedSpace ℝ F] in
include he in
/-- The values at the rounded points are integrable in the shift. -/
theorem intervalIntegrable_comp_roundedPoint (u : E → F) (hx : x ∈ K.space) :
    IntervalIntegrable (fun t ↦ u (roundedPoint K e n x t)) volume 0 1 := by
  have h : ∀ v ∈ latticeBox N n, IntervalIntegrable
      ((Ico (shiftLower K e n x v) (shiftUpper K e n x v)).indicator
        fun _ ↦ u (roundingLatticePoint e n v)) volume 0 1 := fun v _ ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrableOn_const (by simp) (by simp)).indicator measurableSet_Ico
  refine (IntervalIntegrable.sum (latticeBox N n) h).congr_uIoo ?_
  intro t ht
  rw [uIoo_of_le zero_le_one] at ht
  rw [Finset.sum_apply]
  exact (comp_roundedPoint_eq he u hx (Ioo_subset_Ico_self ht)).symm

include he in
/-- The secant map is the sum of the values at lattice points weighted by the lengths of their
intervals of shifts. -/
theorem secantMap_eq_sum [CompleteSpace F] (u : E → F) (hx : x ∈ K.space) :
    secantMap K e n u x =
      ∑ v ∈ latticeBox N n, shiftLength K e n x v • u (roundingLatticePoint e n v) := by
  have hint : ∀ v ∈ latticeBox N n, IntegrableOn
      ((Ico (shiftLower K e n x v) (shiftUpper K e n x v)).indicator
        fun _ ↦ u (roundingLatticePoint e n v)) (Ioc 0 1) volume := fun v _ ↦
    (integrableOn_const (by simp) (by simp)).indicator measurableSet_Ico
  rw [secantMap, intervalIntegral.integral_congr_uIoo fun t ht ↦ comp_roundedPoint_eq he u hx
    (Ioo_subset_Ico_self (uIoo_of_le (zero_le_one (α := ℝ)) ▸ ht)),
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [MeasureTheory.integral_indicator measurableSet_Ico, setIntegral_const,
    measureReal_restrict_apply measurableSet_Ico]
  congr 1
  have hlo : 0 ≤ shiftLower K e n x v := le_max_left _ _
  have hhi : shiftUpper K e n x v ≤ 1 := min_le_left _ _
  rw [measureReal_congr ((Ioo_ae_eq_Ico (μ := volume)).symm.inter
    (Ioo_ae_eq_Ioc (μ := volume)).symm), Ioo_inter_Ioo, max_eq_left hlo, min_eq_left hhi,
    Real.volume_real_Ioo, shiftLength, max_comm]

/-- A piecewise-affine scalar times a fixed vector is piecewise affine. -/
theorem IsPiecewiseAffineOn.smul_vector {f : E → ℝ} {S : Set E} (hf : IsPiecewiseAffineOn f S)
    (w : F) : IsPiecewiseAffineOn (fun y ↦ f y • w) S :=
  (isPiecewiseAffineOn_continuousAffineMap
    ((ContinuousLinearMap.id ℝ ℝ).smulRight w).toContinuousAffineMap univ).comp hf (mapsTo_univ _ _)

/-- A sum of piecewise-affine maps is piecewise affine. -/
theorem isPiecewiseAffineOn_sum {ι : Type*} {S : Set E} {f : ι → E → F} (s : Finset ι)
    (hf : ∀ i ∈ s, IsPiecewiseAffineOn (f i) S) :
    IsPiecewiseAffineOn (fun y ↦ ∑ i ∈ s, f i y) S := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0 : F)) S).congr
      fun y _ ↦ by simp
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).prodMk
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine ((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F).toContinuousAffineMap
      univ).comp h (mapsTo_univ _ _)).congr fun y _ ↦ by simp [Finset.sum_insert ha]

include he in
/-- The secant map is piecewise affine. -/
theorem isPiecewiseAffineOn_secantMap [FiniteDimensional ℝ E] [CompleteSpace F]
    (hK : K.faces.Finite) (u : E → F) : IsPiecewiseAffineOn (secantMap K e n u) K.space := by
  have hc : ∀ c : ℝ, IsPiecewiseAffineOn (fun _ : E ↦ c) K.space := fun c ↦
    (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ c) _).congr
      fun _ _ ↦ rfl
  have haff : ∀ (k : ℕ) (c : ℝ),
      IsPiecewiseAffineOn (fun y ↦ c - n * cumulativeBary K e k y) K.space := fun k c ↦
    ((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.const ℝ ℝ c -
        (n : ℝ) • (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap) univ).comp
      (isPiecewiseAffineOn_cumulativeBary he hK k) (mapsTo_univ _ _)).congr fun y _ ↦ by simp
  have hlen : ∀ v, IsPiecewiseAffineOn (fun y ↦ shiftLength K e n y v) K.space := fun v ↦ by
    have hlo : IsPiecewiseAffineOn (fun y ↦ shiftLower K e n y v) K.space := by
      refine (hc 0).max ?_
      refine IsPiecewiseAffineOn.congr (Finset.sup'_induction (p := fun f : E → ℝ ↦
        IsPiecewiseAffineOn f K.space) Finset.univ_nonempty
          (fun k : Fin (N + 1) ↦ fun y ↦ (v k : ℝ) - n * cumulativeBary K e k y)
          (fun f hf g hg ↦ hf.max hg) fun k _ ↦ haff k _) fun y _ ↦ ?_
      rw [Finset.sup'_apply]
    have hhi : IsPiecewiseAffineOn (fun y ↦ shiftUpper K e n y v) K.space := by
      refine (hc 1).min ?_
      refine IsPiecewiseAffineOn.congr (Finset.inf'_induction (p := fun f : E → ℝ ↦
        IsPiecewiseAffineOn f K.space) Finset.univ_nonempty
          (fun k : Fin (N + 1) ↦ fun y ↦ (v k : ℝ) + 1 - n * cumulativeBary K e k y)
          (fun f hf g hg ↦ hf.min hg) fun k _ ↦ haff k _) fun y _ ↦ ?_
      rw [Finset.inf'_apply]
    exact (hc 0).max (((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
      univ).comp (hhi.prodMk hlo) (mapsTo_univ _ _)).congr fun y _ ↦ by simp)
  exact (isPiecewiseAffineOn_sum _ fun v _ ↦ (hlen v).smul_vector _).congr fun y hy ↦
    secantMap_eq_sum he u hy

include he in
/-- The mean of the rounded points is the point. -/
theorem integral_roundedPoint [CompleteSpace E] (hn : 0 < n) (hx : x ∈ K.space) :
    ∫ t in (0 : ℝ)..1, roundedPoint K e n x t = x := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  simp only [roundedPoint]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ IntervalIntegrable.smul_continuousOn
    (intervalIntegrable_roundedWeight i) continuousOn_const]
  simp only [intervalIntegral.integral_smul_const, integral_roundedWeight hn]
  exact (sum_bary_smul_eq he hs hxs id).trans (bary_spec hs hxs).2.2.2

include he in
/-- Where a map is continuously differentiable on a face, for fine lattices its secant map differs
from it by a map with small values and small Lipschitz constant. -/
theorem eventually_secantMap_sub_le [FiniteDimensional ℝ E] [CompleteSpace F]
    (hK : K.faces.Finite) {s : Finset E} (hs : s ∈ K.faces) {O : Set E} (hO : IsOpen O)
    {g : E → F} (hg : ContDiffOn ℝ 1 g O) {x₀ : E} (hx₀ : x₀ ∈ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ᶠ n : ℕ in atTop, ∀ u : E → F,
      EqOn u g (convexHull ℝ (s : Set E) ∩ Metric.ball x₀ (2 * r)) →
      ∀ x ∈ convexHull ℝ (s : Set E) ∩ Metric.ball x₀ r,
        ‖secantMap K e n u x - u x‖ ≤ ε ∧
        ∀ y ∈ convexHull ℝ (s : Set E) ∩ Metric.ball x₀ r,
          ‖(secantMap K e n u x - u x) - (secantMap K e n u y - u y)‖ ≤ ε * ‖x - y‖ := by
  obtain ⟨C, hC, hCbd⟩ := exists_integral_norm_roundedPoint_sub_le e hK
  have hstrict : HasStrictFDerivAt g (fderiv ℝ g x₀) x₀ :=
    (hg.contDiffAt (hO.mem_nhds hx₀)).hasStrictFDerivAt one_ne_zero
  set A := fderiv ℝ g x₀
  obtain ⟨η, hη⟩ : ∃ η : NNReal, (η : ℝ) = ε / (C + 1) := ⟨⟨_, by positivity⟩, rfl⟩
  have hη0 : (0 : ℝ) < η := hη ▸ by positivity
  obtain ⟨U, hU, hUA⟩ := hstrict.approximates_deriv_on_nhds (c := η) (Or.inr hη0)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ρ / 2, by positivity, ?_⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, (∑ i, 2 * ‖e i‖) / n < ρ / 2 ∧
      (‖A‖ + η) * ((∑ i, 2 * ‖e i‖) / n) ≤ ε ∧ 0 < n := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (∑ i, 2 * ‖e i‖)
    refine (h.eventually_lt_const (by positivity)).and (Filter.Eventually.and ?_
      (eventually_gt_atTop 0))
    have h' := h.const_mul (‖A‖ + η)
    rw [mul_zero] at h'
    exact (h'.eventually_lt_const hε).mono fun n hn ↦ hn.le
  refine hsmall.mono fun n ⟨hn1, hn2, hn⟩ u hu x hx ↦ ?_
  have hround : ∀ y ∈ convexHull ℝ (s : Set E) ∩ Metric.ball x₀ (ρ / 2),
      ∀ t ∈ Ico (0 : ℝ) 1,
      roundedPoint K e n y t ∈ convexHull ℝ (s : Set E) ∩ Metric.ball x₀ (2 * (ρ / 2)) := by
    refine fun y hy t ht ↦ ⟨roundedPoint_mem he hn hs hy.1 ht, ?_⟩
    have h := norm_roundedPoint_sub_le he (t := t) hn (K.convexHull_subset_space hs hy.1)
    rw [Metric.mem_ball, dist_eq_norm]
    have hy' := hy.2
    rw [Metric.mem_ball, dist_eq_norm] at hy'
    have := norm_sub_le_norm_sub_add_norm_sub (roundedPoint K e n y t) y x₀
    linarith
  have hin : ∀ y ∈ convexHull ℝ (s : Set E) ∩ Metric.ball x₀ (2 * (ρ / 2)), y ∈ U :=
    fun y hy ↦ hball (by rw [show ρ = 2 * (ρ / 2) by ring]; exact hy.2)
  have hnear : ∀ {y}, y ∈ convexHull ℝ (s : Set E) ∩ Metric.ball x₀ (ρ / 2) →
      y ∈ convexHull ℝ (s : Set E) ∩ Metric.ball x₀ (2 * (ρ / 2)) := fun hy ↦
    ⟨hy.1, Metric.ball_subset_ball (by linarith) hy.2⟩
  have hlin : ∀ a ∈ convexHull ℝ (s : Set E) ∩ Metric.ball x₀ (2 * (ρ / 2)),
      ∀ b ∈ convexHull ℝ (s : Set E) ∩ Metric.ball x₀ (2 * (ρ / 2)),
      ‖u a - u b - A (a - b)‖ ≤ η * ‖a - b‖ := fun a ha b hb ↦ by
    rw [hu ha, hu hb]
    exact hUA a (hin a ha) b (hin b hb)
  have hxK := K.convexHull_subset_space hs hx.1
  constructor
  · rw [secantMap]
    calc ‖(∫ t in (0 : ℝ)..1, u (roundedPoint K e n x t)) - u x‖
        = ‖∫ t in (0 : ℝ)..1, (u (roundedPoint K e n x t) - u x)‖ := by
          rw [intervalIntegral.integral_sub (intervalIntegrable_comp_roundedPoint he u hxK)
            intervalIntegrable_const, intervalIntegral.integral_const]
          simp
      _ ≤ ε * |1 - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
          filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := 1))] with t ht1 ht
          rw [uIoc_of_le zero_le_one] at ht
          have ha := hround x hx t ⟨ht.1.le, ht.2.lt_of_ne ht1⟩
          have hd := norm_roundedPoint_sub_le he (t := t) hn hxK
          calc ‖u (roundedPoint K e n x t) - u x‖
              ≤ ‖u (roundedPoint K e n x t) - u x - A (roundedPoint K e n x t - x)‖ +
                  ‖A (roundedPoint K e n x t - x)‖ := norm_le_norm_sub_add _ _
            _ ≤ η * ‖roundedPoint K e n x t - x‖ + ‖A‖ * ‖roundedPoint K e n x t - x‖ :=
                add_le_add (hlin _ ha _ (hnear hx)) (A.le_opNorm _)
            _ ≤ ε := le_trans (by
                  rw [add_comm, ← add_mul]
                  exact mul_le_mul_of_nonneg_left hd (by positivity)) hn2
      _ = ε := by simp
  intro y hy
  have hyK := K.convexHull_subset_space hs hy.1
  let a : ℝ → E := fun t ↦ roundedPoint K e n x t
  let b : ℝ → E := fun t ↦ roundedPoint K e n y t
  have ha : IntervalIntegrable a volume 0 1 := intervalIntegrable_comp_roundedPoint he id hxK
  have hb : IntervalIntegrable b volume 0 1 := intervalIntegrable_comp_roundedPoint he id hyK
  have hua := intervalIntegrable_comp_roundedPoint (n := n) he u hxK
  have hub := intervalIntegrable_comp_roundedPoint (n := n) he u hyK
  have hAab : IntervalIntegrable (fun t ↦ A (a t - b t)) volume 0 1 :=
    ⟨A.integrable_comp (ha.sub hb).1, A.integrable_comp (ha.sub hb).2⟩
  have hmean : ∫ t in (0 : ℝ)..1, A (a t - b t) = A (x - y) := by
    rw [A.intervalIntegral_comp_comm (ha.sub hb), intervalIntegral.integral_sub ha hb,
      integral_roundedPoint he hn hxK, integral_roundedPoint he hn hyK]
  have hkey : (secantMap K e n u x - u x) - (secantMap K e n u y - u y) =
      (∫ t in (0 : ℝ)..1, (u (a t) - u (b t) - A (a t - b t))) -
        (u x - u y - A (x - y)) := by
    rw [intervalIntegral.integral_sub (hua.sub hub) hAab, intervalIntegral.integral_sub hua hub,
      hmean, secantMap, secantMap]
    abel
  rw [hkey]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∫ t in (0 : ℝ)..1, (u (a t) - u (b t) - A (a t - b t))‖ ≤ η * (C * ‖x - y‖) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (g := fun t ↦ η * ‖a t - b t‖) ?_ ((ha.sub hb).norm.const_mul _)).trans ?_
    · filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := 1))] with t ht1 ht
      have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2.lt_of_ne ht1⟩
      exact hlin _ (hround x hx t ht') _ (hround y hy t ht')
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hCbd s hs x hx.1 y hy.1 n hn) η.2
  calc ‖∫ t in (0 : ℝ)..1, (u (a t) - u (b t) - A (a t - b t))‖ + ‖u x - u y - A (x - y)‖
      ≤ η * (C * ‖x - y‖) + η * ‖x - y‖ := add_le_add h1 (hlin _ (hnear hx) _ (hnear hy))
    _ = ε * ‖x - y‖ := by rw [hη]; field_simp

end Canon
