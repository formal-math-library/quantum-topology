/-
A subsolution of the heat equation supported in a moving ball.
-/
import Canon.Lemmas.Riemannian.Coordinate.PartialDeriv
import Canon.Lemmas.Riemannian.Coordinate.TimeFamily
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A subsolution in a moving ball

The strong maximum principle needs one comparison function: `ε e^{-K(t - a)} (ρ² - |y - c(t)|²)²`
in a ball of fixed radius whose centre `c(t)` moves with constant velocity.  For `K` large it is a
subsolution of `∂v = Δv + d·∂v + c v` for a smooth family of metrics and continuous `d`, `c`, it
vanishes on the moving sphere
and it is positive inside.  Moving the centre is what carries positivity from one point to another
in any positive time.

## Main definitions and results

* `Riemannian.Coord.movingCentre`, `Riemannian.Coord.tube`, `Riemannian.Coord.barrier`: the
  centre, the space-time tube and the comparison function.
* `Riemannian.Coord.exists_tube_subset`: a tube joining two points of a convex open set.
* `Riemannian.Coord.exists_barrier_isSubsolution`: the choice of `K`.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Metric

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- The centre at the time `t` of a ball that starts at `p` at the time `a` and moves with
velocity `w`. -/
noncomputable def movingCentre (a : ℝ) (p w : Space n) (t : ℝ) : Space n := p + (t - a) • w

/-- The closed moving ball of radius `ρ` during `[a, b]`, in space and time. -/
def tube (ρ a b : ℝ) (p w : Space n) : Set (ℝ × Space n) :=
  {q | q.1 ∈ Icc a b ∧ ‖q.2 - movingCentre a p w q.1‖ ≤ ρ}

/-- The comparison function `ε e^{-K(t - a)} (ρ² - |y - c(t)|²)²`. -/
noncomputable def barrier (ε K ρ a : ℝ) (p w : Space n) (t : ℝ) (y : Space n) : ℝ :=
  ε * Real.exp (-K * (t - a)) * (ρ ^ 2 - ‖y - movingCentre a p w t‖ ^ 2) ^ 2

variable {ε K ρ a b t : ℝ} {p w y : Space n}

/-- The moving centre starts at `p`. -/
@[simp] theorem movingCentre_self : movingCentre a p w a = p := by simp [movingCentre]

/-- The moving centre depends continuously on the time. -/
@[fun_prop] theorem continuous_movingCentre : Continuous (movingCentre a p w) := by
  unfold movingCentre
  fun_prop

/-- The tube is compact. -/
theorem isCompact_tube : IsCompact (tube ρ a b p w) := by
  have hf : Continuous fun q : ℝ × Space n => (q.1, movingCentre a p w q.1 + q.2) := by fun_prop
  refine (((isCompact_Icc (a := a) (b := b)).prod (isCompact_closedBall (0 : Space n) ρ)).image
    hf).of_isClosed_subset ?_ ?_
  · have h : Continuous fun q : ℝ × Space n => ‖q.2 - movingCentre a p w q.1‖ := by fun_prop
    exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_le h continuous_const)
  · rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact ⟨(t, y - movingCentre a p w t), ⟨ht, mem_closedBall_zero_iff.2 hy⟩,
      Prod.ext rfl (add_sub_cancel _ _)⟩

/-- The comparison function is continuous in space and time. -/
theorem continuous_barrier :
    Continuous fun q : ℝ × Space n => barrier ε K ρ a p w q.1 q.2 := by
  unfold barrier movingCentre
  fun_prop

/-- The comparison function is smooth in space. -/
theorem contDiff_barrier : ContDiff ℝ ∞ (barrier ε K ρ a p w t) := by
  unfold barrier
  exact contDiff_const.mul ((contDiff_const.sub
    ((contDiff_id.sub contDiff_const).norm_sq ℝ)).pow 2)

/-- The comparison function is not negative. -/
theorem barrier_nonneg (hε : 0 ≤ ε) : 0 ≤ barrier ε K ρ a p w t y := by
  unfold barrier
  positivity

/-- The comparison function at the initial time. -/
theorem barrier_initial : barrier ε K ρ a p w a y = ε * (ρ ^ 2 - ‖y - p‖ ^ 2) ^ 2 := by
  simp [barrier]

/-- At the initial time the comparison function is at most `ε ρ⁴` on the ball. -/
theorem barrier_initial_le (hε : 0 ≤ ε) (hy : ‖y - p‖ ≤ ρ) :
    barrier ε K ρ a p w a y ≤ ε * ρ ^ 4 := by
  rw [barrier_initial, show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring]
  gcongr
  · nlinarith [norm_nonneg (y - p)]
  · nlinarith [sq_nonneg ‖y - p‖]

/-- The comparison function vanishes on the moving sphere. -/
theorem barrier_eq_zero (hy : ‖y - movingCentre a p w t‖ = ρ) : barrier ε K ρ a p w t y = 0 := by
  simp [barrier, hy]

/-- The comparison function is positive at the centre. -/
theorem barrier_centre_pos (hε : 0 < ε) (hρ : ρ ≠ 0) :
    0 < barrier ε K ρ a p w t (movingCentre a p w t) := by
  simp only [barrier, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_iff, zero_pow,
    sub_zero]
  positivity

/-- Two points of a convex open set are joined by a tube inside it. -/
theorem exists_tube_subset {U : Set (Space n)} (hU : IsOpen U) (hUc : Convex ℝ U) {q : Space n}
    (hp : p ∈ U) (hq : q ∈ U) (hab : a < b) :
    ∃ δ > 0, ∀ ρ ≤ δ, movingCentre a p ((b - a)⁻¹ • (q - p)) b = q ∧
      ∀ z ∈ tube ρ a b p ((b - a)⁻¹ • (q - p)), z.2 ∈ U := by
  have hseg : IsCompact (segment ℝ p q) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous)
  obtain ⟨δ, hδ, hsub⟩ := hseg.exists_cthickening_subset_open hU (hUc.segment_subset hp hq)
  refine ⟨δ, hδ, fun ρ hρ => ⟨?_, fun ⟨t, y⟩ ⟨ht, hy⟩ => hsub ?_⟩⟩
  · rw [movingCentre, smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 hab.ne'), one_smul,
      add_sub_cancel]
  · refine Metric.mem_cthickening_of_dist_le y (movingCentre a p ((b - a)⁻¹ • (q - p)) t) δ _ ?_
      (by rw [dist_eq_norm]; exact hy.trans hρ)
    rw [segment_eq_image']
    refine ⟨(t - a) * (b - a)⁻¹, ⟨mul_nonneg (sub_nonneg.2 ht.1) (inv_nonneg.2 (by linarith)),
      ?_⟩, by rw [movingCentre, smul_smul]⟩
    rw [← div_eq_mul_inv, div_le_one (sub_pos.2 hab)]
    linarith [ht.2]

/-- The partial derivatives of the squared distance to a point. -/
theorem pd_sub_norm_sq (c : Space n) (i : Fin n) (r : ℝ) (y : Space n) :
    pd i (fun z => r - ‖z - c‖ ^ 2) y = -2 * (y - c) i := by
  have h : HasFDerivAt (fun z : Space n => r - ‖z - c‖ ^ 2) _ y :=
    (((hasFDerivAt_id y).sub_const c).norm_sq).const_sub r
  rw [pd, h.fderiv]
  simp [inner_vec_right]
where
  inner_vec_right {u : Space n} {i : Fin n} : ⟪u, vec i⟫ = u i := by
    simp [EuclideanSpace.inner_single_right]

/-- The first partial derivatives of the comparison function. -/
theorem pd_barrier (i : Fin n) (y : Space n) :
    pd i (barrier ε K ρ a p w t) y = ε * Real.exp (-K * (t - a)) *
      (-4 * ((ρ ^ 2 - ‖y - movingCentre a p w t‖ ^ 2) * (y - movingCentre a p w t) i)) := by
  set c := movingCentre a p w t with hc
  have hd : DifferentiableAt ℝ (fun z : Space n => ρ ^ 2 - ‖z - c‖ ^ 2) y :=
    (differentiableAt_const _).sub ((differentiableAt_id.sub_const c).norm_sq ℝ)
  have e : barrier ε K ρ a p w t = fun z => ε * Real.exp (-K * (t - a)) *
      ((ρ ^ 2 - ‖z - c‖ ^ 2) * (ρ ^ 2 - ‖z - c‖ ^ 2)) := by
    funext z
    simp only [barrier, ← hc]
    ring
  rw [e, pd_const_mul (hd.fun_mul hd), pd_mul hd hd, pd_sub_norm_sq]
  ring

/-- The second partial derivatives of the comparison function. -/
theorem pd_pd_barrier (i j : Fin n) (y : Space n) :
    pd i (pd j (barrier ε K ρ a p w t)) y = ε * Real.exp (-K * (t - a)) *
      (8 * ((y - movingCentre a p w t) i * (y - movingCentre a p w t) j) -
        4 * ((ρ ^ 2 - ‖y - movingCentre a p w t‖ ^ 2) * if i = j then 1 else 0)) := by
  set c := movingCentre a p w t with hc
  have hd : DifferentiableAt ℝ (fun z : Space n => ρ ^ 2 - ‖z - c‖ ^ 2) y :=
    (differentiableAt_const _).sub ((differentiableAt_id.sub_const c).norm_sq ℝ)
  have hl : HasFDerivAt (fun z : Space n => (z - c) j)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j) y :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j).hasFDerivAt.sub_const (c j))
  have e : pd j (barrier ε K ρ a p w t) = fun z => ε * Real.exp (-K * (t - a)) *
      (-4 * ((ρ ^ 2 - ‖z - c‖ ^ 2) * (z - c) j)) := funext fun z => pd_barrier j z
  rw [e, pd_const_mul (((hd.fun_mul hl.differentiableAt)).const_mul _),
    pd_const_mul (hd.fun_mul hl.differentiableAt), pd_mul hd hl.differentiableAt, pd_sub_norm_sq,
    show pd i (fun z : Space n => (z - c) j) y = if i = j then 1 else 0 by
      rw [pd, hl.fderiv]; simp [vec, eq_comm]]
  ring

/-- The time derivative of the comparison function. -/
theorem hasDerivAt_barrier (y : Space n) :
    HasDerivAt (fun s => barrier ε K ρ a p w s y) (ε * Real.exp (-K * (t - a)) *
      (-K * (ρ ^ 2 - ‖y - movingCentre a p w t‖ ^ 2) ^ 2 +
        4 * ((ρ ^ 2 - ‖y - movingCentre a p w t‖ ^ 2) * ⟪y - movingCentre a p w t, w⟫))) t := by
  have hz : HasDerivAt (fun s => y - movingCentre a p w s) (-w) t := by
    simpa [movingCentre] using
      ((((hasDerivAt_id t).sub_const a).smul_const w).const_add p).const_sub y
  have hq : HasDerivAt (fun s => (ρ ^ 2 - ‖y - movingCentre a p w s‖ ^ 2) ^ 2) _ t :=
    ((hz.norm_sq).const_sub (ρ ^ 2)).pow 2
  have he : HasDerivAt (fun s => ε * Real.exp (-K * (s - a))) _ t :=
    ((((hasDerivAt_id t).sub_const a).const_mul (-K)).exp).const_mul ε
  refine (he.mul hq).congr_deriv ?_
  simp only [inner_neg_right, id_eq]
  ring

/-- The algebraic inequality behind the choice of `K`. -/
theorem barrier_quadratic {l C ρ q r A E K : ℝ} (hl : 0 < l) (hρ : 0 < ρ) (hr : r ^ 2 = ρ ^ 2 - q)
    (hq : 0 ≤ q) (hA : l * r ^ 2 ≤ A) (hE : |E| ≤ C)
    (hK : (8 * l + 4 * C) ^ 2 / (32 * l * ρ ^ 2) ≤ K) :
    0 ≤ 8 * A + K * q ^ 2 - 4 * (q * E) := by
  set B := 8 * l + 4 * C
  set P := 8 * l * ρ ^ 2
  have hP : 0 < P := by positivity
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hBK : B ^ 2 ≤ 4 * P * K := by
    rw [div_le_iff₀ (by positivity)] at hK
    linarith [show 4 * P * K = K * (32 * l * ρ ^ 2) by ring]
  have h0 : 0 ≤ P - q * B + K * q ^ 2 := by
    have e : 4 * P * (P - q * B + K * q ^ 2) =
        (2 * P - q * B) ^ 2 + (4 * P * K - B ^ 2) * q ^ 2 := by ring
    nlinarith [sq_nonneg (2 * P - q * B), mul_nonneg (sub_nonneg.2 hBK) (sq_nonneg q)]
  have hA' : l * (ρ ^ 2 - q) ≤ A := hr ▸ hA
  nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 hE).2 hq]

variable {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ} {U : Set (Space n)}

/-- **The moving subsolution.**  For a smooth family of metrics, a continuous drift `d` and a
continuous potential `f`, a large `K` makes the comparison function a subsolution of the heat
equation with drift and potential on the tube. -/
theorem exists_barrier_isSubsolution (hG : IsMetricFamilyOn G I U) (hI : Icc a b ⊆ I) (hρ : 0 < ρ)
    (hU : ∀ z ∈ tube ρ a b p w, z.2 ∈ U) {d : ℝ → Space n → Fin n → ℝ} {f : ℝ → Space n → ℝ}
    (hd : ∀ i, ContinuousOn (fun z : ℝ × Space n => d z.1 z.2 i) (I ×ˢ U))
    (hf : ContinuousOn (fun z : ℝ × Space n => f z.1 z.2) (I ×ˢ U)) :
    ∃ K : ℝ, ∀ ε ≥ 0, ∀ t y, (t, y) ∈ tube ρ a b p w →
      ∃ v', HasDerivAt (fun s => barrier ε K ρ a p w s y) v' t ∧
        v' ≤ lap (G t) (barrier ε K ρ a p w t) y +
          ∑ i, d t y i * pd i (barrier ε K ρ a p w t) y + f t y * barrier ε K ρ a p w t y := by
  set Q := tube ρ a b p w with hQdef
  have hQsub : Q ⊆ I ×ˢ U := fun z hz => ⟨hI hz.1, hU z hz⟩
  have hginv : ∀ i j, ContinuousOn (fun z : ℝ × Space n => ginv (G z.1) i j z.2) Q := fun i j =>
    (hG.contDiffOn_ginv i j).continuousOn.mono hQsub
  have hgam : ∀ k i j, ContinuousOn (fun z : ℝ × Space n => gamma (G z.1) k i j z.2) Q :=
    fun k i j => (hG.contDiffOn_gamma k i j).continuousOn.mono hQsub
  let E : ℝ × Space n → ℝ := fun z => (∑ i, ginv (G z.1) i i z.2)
    - (∑ i, ∑ j, ∑ k, ginv (G z.1) i j z.2 *
      (gamma (G z.1) k i j z.2 * (z.2 - movingCentre a p w z.1) k))
    + ⟪z.2 - movingCentre a p w z.1, w⟫ + ∑ i, d z.1 z.2 i * (z.2 - movingCentre a p w z.1) i
  have hEc : ContinuousOn E Q := by
    refine (((continuousOn_finsetSum _ fun i _ => hginv i i).sub
      (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        continuousOn_finsetSum _ fun k _ => (hginv i j).mul ((hgam k i j).mul ?_))).add ?_).add
      (continuousOn_finsetSum _ fun i _ => ((hd i).mono hQsub).mul ?_)
    all_goals exact Continuous.continuousOn (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_tube (ρ := ρ) (a := a) (b := b) (p := p) (w := w))
    |>.exists_bound_of_continuousOn hEc
  obtain ⟨F, hF⟩ := (isCompact_tube (ρ := ρ) (a := a) (b := b) (p := p) (w := w))
    |>.exists_bound_of_continuousOn (hf.mono hQsub)
  -- ellipticity
  let A : (ℝ × Space n) × Space n → ℝ :=
    fun z => ∑ i, ∑ j, ginv (G z.1.1) i j z.1.2 * (z.2 i * z.2 j)
  have hAc : ContinuousOn A (Q ×ˢ sphere (0 : Space n) 1) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hginv i j).comp continuousOn_fst fun z hz => hz.1).mul
        (Continuous.continuousOn (by fun_prop))
  obtain ⟨l, hl, hlA⟩ : ∃ l > 0, ∀ z ∈ Q ×ˢ sphere (0 : Space n) 1, l ≤ A z := by
    rcases (Q ×ˢ sphere (0 : Space n) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => absurd (h ▸ hz) (notMem_empty z)⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_tube.prod (isCompact_sphere 0 1)).exists_isMinOn h hAc
      refine ⟨A z₀, ?_, fun z hz => hmin hz⟩
      have hpd := (posDef_gram (hG.isMetricOn z₀.1.1 (hI hz₀.1.1)) (hU _ hz₀.1)).inv
      have hne : (z₀.2 : Fin n → ℝ) ≠ 0 := fun h0 =>
        (ne_zero_of_mem_unit_sphere ⟨z₀.2, hz₀.2⟩) (WithLp.ofLp_injective 2 h0)
      have := hpd.dotProduct_mulVec_pos hne
      simp only [A]
      refine this.trans_eq ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [ginv]; ring
  refine ⟨(8 * l + 4 * C) ^ 2 / (32 * l * ρ ^ 2) + F,
    fun ε hε t y hty => ⟨_, hasDerivAt_barrier y, ?_⟩⟩
  set K₀ := (8 * l + 4 * C) ^ 2 / (32 * l * ρ ^ 2) with hK₀
  set K := K₀ + F
  set c := movingCentre a p w t with hc
  set z := y - c
  set q := ρ ^ 2 - ‖z‖ ^ 2 with hq
  have hlap : lap (G t) (barrier ε K ρ a p w t) y = ε * Real.exp (-K * (t - a)) *
      (8 * (∑ i, ∑ j, ginv (G t) i j y * (z i * z j)) -
        4 * (q * (E (t, y) - ⟪z, w⟫ - ∑ i, d t y i * z i))) := by
    have e : ∀ i j : Fin n,
        ginv (G t) i j y * hess (G t) (barrier ε K ρ a p w t) i j y =
          ε * Real.exp (-K * (t - a)) * 8 * (ginv (G t) i j y * (z i * z j)) -
          ε * Real.exp (-K * (t - a)) * 4 * q * (if i = j then ginv (G t) i j y else 0) +
          ε * Real.exp (-K * (t - a)) * 4 * q *
            ∑ k, ginv (G t) i j y * (gamma (G t) k i j y * z k) := fun i j => by
      rw [hess, cov1, pd_pd_barrier, mul_sub, Finset.mul_sum, Finset.mul_sum]
      simp only [pd_barrier, ← hc]
      rw [sub_eq_add_neg _ (∑ _k : Fin n, _), ← Finset.sum_neg_distrib]
      congr 1
      · split_ifs <;> ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    simp only [lap, e, E, ← hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hdr : ∑ i, d t y i * pd i (barrier ε K ρ a p w t) y =
      ε * Real.exp (-K * (t - a)) * (-4 * (q * ∑ i, d t y i * z i)) := by
    simp only [pd_barrier, Finset.mul_sum, ← hc]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hlap, hdr, show barrier ε K ρ a p w t y = ε * Real.exp (-K * (t - a)) * q ^ 2 from rfl,
    mul_left_comm (f t y), ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hε (Real.exp_pos _).le)
  have hA : l * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, ginv (G t) i j y * (z i * z j) := by
    rcases eq_or_ne z 0 with h | h
    · simp [h]
    have hz : 0 < ‖z‖ := norm_pos_iff.2 h
    have := hlA ((t, y), ‖z‖⁻¹ • z) ⟨hty, by simp [norm_smul, hz.ne']⟩
    rw [show A ((t, y), ‖z‖⁻¹ • z) = (‖z‖⁻¹) ^ 2 *
        ∑ i, ∑ j, ginv (G t) i j y * (z i * z j) by
      simp only [A, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring,
      inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at this
    exact this
  have hq0 : 0 ≤ q := by
    have := hty.2
    nlinarith [norm_nonneg z, sub_nonneg.2 this]
  have hf0 : -F ≤ f t y := (abs_le.1 (Real.norm_eq_abs _ ▸ hF (t, y) hty)).1
  nlinarith [mul_le_mul_of_nonneg_right hf0 (sq_nonneg q), barrier_quadratic hl hρ (r := ‖z‖) (sub_sub_cancel _ _).symm hq0 hA
    (Real.norm_eq_abs _ ▸ hC (t, y) hty) (le_refl K₀)]

end Coord

end Riemannian
