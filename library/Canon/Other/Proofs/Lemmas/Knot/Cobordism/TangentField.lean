import Canon.Other.Proofs.Knot.Cobordism.Basic
import Canon.Other.Proofs.Lemmas.Analysis.GlobalIntegralCurve
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.TangentPlanes
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Tangent
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Flow

/-!
# Fields tangent to a cobordism

Off the ends the curves of a time-dependent field tangent to a cobordism that meet it stay on it
for a while, and the integral curves of a field that is tangent to a cobordism and vanishes outside
the open slab stay on the cobordism.

## Main results

* `LinkCobordism.eventually_mem_of_tangent`, `LinkCobordism.mem_carrier_of_integralCurve`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff NNReal

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- Off the ends a curve of a tangent field that meets the cobordism stays on it for a while. -/
theorem eventually_mem_of_tangent {γ : ℝ → SpaceTime} {U : ℝ × SpaceTime → SpaceTime} {s₀ : ℝ}
    (hU : ContDiffAt ℝ 1 U (s₀, γ s₀)) (hint : (γ s₀).2 ∈ Ioo (0 : ℝ) 1) (hp : γ s₀ ∈ T.carrier)
    (hγ : ∀ᶠ s in 𝓝 s₀, HasDerivAt γ (U (s, γ s)) s)
    (htan : ∀ᶠ q in 𝓝 (s₀, γ s₀), q.2 ∈ T.carrier → U q ∈ tangentSpan T.carrier q.2) :
    ∀ᶠ s in 𝓝 s₀, γ s ∈ T.carrier := by
  obtain ⟨φ, hpφ, hs, hs', hslab, hmem⟩ := T.exists_chart _ hp
  set z₀ := φ (γ s₀)
  have hzt : z₀ ∈ φ.target := φ.map_source hpφ
  set J : SpaceTime → SpaceTime →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun x => fderiv ℝ φ x
  have hJ : ∀ x ∈ φ.source, HasFDerivAt φ (J x) x := fun x hx =>
    ((hs.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hx)).hasFDerivAt
  set G : ℝ × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun q => J (φ.symm q.2) (U (q.1, φ.symm q.2))
  have hψ : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 4) => φ.symm q.2) (s₀, z₀) :=
    ContDiffAt.comp (f := Prod.snd) (s₀, z₀)
      ((hs'.contDiffAt (φ.open_target.mem_nhds hzt)).of_le (m := 1) (by simp)) contDiffAt_snd
  have hψ₀ : φ.symm z₀ = γ s₀ := φ.left_inv hpφ
  have hG : ContDiffAt ℝ 1 G (s₀, z₀) := by
    have hJ₁ : ContDiffAt ℝ 1 J (γ s₀) :=
      ((hs.fderiv_of_isOpen φ.open_source (m := ∞) (by simp)).contDiffAt
        (φ.open_source.mem_nhds hpφ)).of_le (by simp)
    refine (ContDiffAt.comp (g := J) (s₀, z₀) (hψ₀.symm ▸ hJ₁) hψ).clm_apply ?_
    exact ContDiffAt.comp (g := U) (s₀, z₀) (by simpa only [hψ₀] using hU)
      (contDiffAt_fst.prodMk hψ)
  obtain ⟨L, N, hN, hLip⟩ := hG.exists_lipschitzOnWith
  -- the equations of the surface in the chart
  have hlim : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin 4) => (q.1, φ.symm q.2)) (𝓝 (s₀, z₀))
      (𝓝 (s₀, γ s₀)) := by
    have h : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 4) => (q.1, φ.symm q.2)) (s₀, z₀) :=
      continuousAt_fst.prodMk hψ.continuousAt
    simpa [ContinuousAt, hψ₀] using h
  have hflat : ∀ᶠ q in 𝓝 (s₀, z₀), q.2 ∈ φ.target ∧ q ∈ N ∧
      (φ.symm q.2).2 ∈ Ioo (0 : ℝ) 1 ∧ (φ.symm q.2 ∈ T.carrier →
        G q 2 = 0 ∧ G q 3 = 0) := by
    filter_upwards [(continuousAt_snd (p := (s₀, z₀))).eventually (φ.open_target.mem_nhds hzt), hN,
      hlim.eventually (continuousAt_snd.snd.eventually (isOpen_Ioo.mem_nhds hint)),
      hlim.eventually htan] with q hq hqN hqt hqtan
    refine ⟨hq, hqN, hqt, fun hqS => ?_⟩
    set x := φ.symm q.2
    have hx : x ∈ φ.source := φ.map_target hq
    exact T.apply_eq_zero_of_mem_tangentSpan hs hmem hqS hx (hqtan hqS)
  set π : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun z =>
    z - z 2 • EuclideanSpace.single 2 1 - z 3 • EuclideanSpace.single 3 1
  obtain ⟨hz0, hz2, hz3⟩ := (hmem _ hpφ).1 hp
  set z := fun s => φ (γ s)
  have hzc : ContinuousAt z s₀ :=
    (φ.continuousAt hpφ).comp hγ.self_of_nhds.continuousAt
  have hπ : Tendsto (fun s => (s, π (z s))) (𝓝 s₀) (𝓝 (s₀, z₀)) := by
    have h : ContinuousAt (fun s => (s, π (z s))) s₀ :=
      continuousAt_id.prodMk ((show Continuous π by fun_prop).continuousAt.comp hzc)
    simpa [ContinuousAt, π, z, z₀, hz2, hz3] using h
  have hid : Tendsto (fun s => (s, z s)) (𝓝 s₀) (𝓝 (s₀, z₀)) :=
    continuousAt_id.prodMk hzc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((hγ.and
    (hγ.self_of_nhds.continuousAt.eventually (φ.open_source.mem_nhds hpφ))).and
    ((hπ.eventually hflat).and (hid.eventually hflat)))
  -- the distance from the surface solves a homogeneous inequality
  set u := fun s => z s 2 ^ 2 + z s 3 ^ 2
  have hz : ∀ s, dist s s₀ < δ → HasDerivAt z (G (s, z s)) s := fun s hs => by
    obtain ⟨⟨hd, hsrc⟩, -⟩ := hball hs
    have h := (hJ _ hsrc).comp_hasDerivAt s hd
    simpa [G, z, φ.left_inv hsrc, comp_def] using h
  have hu : ∀ s, dist s s₀ < δ → HasDerivAt u
      (2 * (z s 2 * G (s, z s) 2 + z s 3 * G (s, z s) 3)) s := fun s hs => by
    have h : ∀ i : Fin 4, HasDerivAt (fun s => z s i) (G (s, z s) i) s := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hz s hs)
    have h' := ((h 2).pow 2).add ((h 3).pow 2)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h'
    exact h'.congr_deriv (by ring)
  have hbound : ∀ s, dist s s₀ < δ →
      |2 * (z s 2 * G (s, z s) 2 + z s 3 * G (s, z s) 3)| ≤ 4 * L * |u s| := fun s hs => by
    obtain ⟨-, ⟨hπt, hπN, hπi, hπz⟩, -, hzN, -⟩ := hball hs
    have hon : φ.symm (π (z s)) ∈ T.carrier := by
      rw [hmem _ (φ.map_target hπt), φ.right_inv hπt]
      refine ⟨?_, by simp [π], by simp [π]⟩
      have := (hslab _ (φ.map_target hπt)).1 (Ioo_subset_Icc_self hπi)
      rwa [φ.right_inv hπt] at this
    obtain ⟨g2, g3⟩ := hπz hon
    have hdist : ‖z s - π (z s)‖ ≤ |z s 2| + |z s 3| := by
      simp only [π, sub_sub, sub_sub_cancel]
      refine (norm_add_le _ _).trans_eq ?_
      simp [norm_smul]
    have hi : ∀ i : Fin 4, G (s, π (z s)) i = 0 →
        |G (s, z s) i| ≤ L * (|z s 2| + |z s 3|) := fun i h0 => by
      have h1 := hLip.norm_sub_le hzN hπN
      have h2 := PiLp.norm_apply_le (G (s, z s) - G (s, π (z s))) i
      simp only [PiLp.sub_apply, h0, sub_zero, Real.norm_eq_abs] at h2
      refine (h2.trans h1).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
      simpa [Prod.norm_def] using hdist
    have h2 := hi 2 g2
    have h3 := hi 3 g3
    rw [abs_mul, abs_two, abs_of_nonneg (show 0 ≤ u s by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) zero_le_two) ?_
    rw [abs_mul, abs_mul, show u s = |z s 2| ^ 2 + |z s 3| ^ 2 by simp [u, sq_abs]]
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (z s 2)),
      mul_le_mul_of_nonneg_left h3 (abs_nonneg (z s 3)),
      mul_nonneg L.coe_nonneg (sq_nonneg (|z s 2| - |z s 3|))]
  have hu0 : u s₀ = 0 := by simp [u, z, hz2, hz3]
  have key : ∀ r ∈ Icc (0 : ℝ) (δ / 2), u (s₀ + r) = 0 ∧ u (s₀ - r) = 0 := fun r hr => by
    have hin : ∀ x ∈ Icc (0 : ℝ) (δ / 2), dist (s₀ + x) s₀ < δ ∧ dist (s₀ - x) s₀ < δ :=
      fun x hx => by
        simp only [Real.dist_eq, add_sub_cancel_left, sub_sub_cancel_left, abs_neg,
          abs_of_nonneg hx.1]
        constructor <;> linarith [hx.2]
    constructor
    · refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 4 * L)
        (f := fun x => u (s₀ + x))
        (fun x hx => ((hu _ (hin x hx).1).comp_const_add s₀ x).continuousAt.continuousWithinAt)
        (fun x hx => ((hu _ (hin x (Ico_subset_Icc_self hx)).1).comp_const_add s₀ x
          ).hasDerivWithinAt) (by simp [hu0])
        (fun x hx => by simpa using hbound _ (hin x (Ico_subset_Icc_self hx)).1) r hr
    · refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 4 * L)
        (f := fun x => u (s₀ - x))
        (fun x hx => ((hu _ (hin x hx).2).comp_const_sub s₀ x).continuousAt.continuousWithinAt)
        (fun x hx => ((hu _ (hin x (Ico_subset_Icc_self hx)).2).comp_const_sub s₀ x
          ).hasDerivWithinAt) (by simp [hu0])
        (fun x hx => by simpa using hbound _ (hin x (Ico_subset_Icc_self hx)).2) r hr
  filter_upwards [Metric.ball_mem_nhds s₀ (half_pos hδ)] with s hs
  have hs' : dist s s₀ < δ := (mem_ball.1 hs).trans (half_lt_self hδ)
  obtain ⟨⟨-, hsrc⟩, -, -, -, hzi, -⟩ := hball hs'
  rw [mem_ball, Real.dist_eq] at hs
  have hus : u s = 0 := by
    rcases le_total s₀ s with h | h
    · have := (key (s - s₀) ⟨by linarith, by linarith [le_abs_self (s - s₀)]⟩).1
      simpa using this
    · have := (key (s₀ - s) ⟨by linarith, by linarith [neg_le_abs (s - s₀)]⟩).2
      simpa using this
  obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (z s 2)) (sq_nonneg (z s 3))).1 hus
  refine (hmem _ hsrc).2 ⟨(hslab _ hsrc).1 (Ioo_subset_Icc_self ?_), by simpa using h2,
    by simpa using h3⟩
  simpa [z, φ.left_inv hsrc] using hzi

/-- An integral curve of a Lipschitz field that is tangent to a cobordism and vanishes outside
the open slab lies on the cobordism as soon as it meets it. -/
theorem mem_carrier_of_integralCurve {V : SpaceTime → SpaceTime} {K : ℝ≥0}
    (hV : ContDiff ℝ ∞ V) (hK : LipschitzWith K V)
    (htan : ∀ p ∈ T.carrier, V p ∈ tangentSpan T.carrier p)
    (hend : ∀ p : SpaceTime, p.2 ∉ Ioo (0 : ℝ) 1 → V p = 0) {γ : ℝ → SpaceTime}
    (hγ : ∀ u, HasDerivAt γ (V (γ u)) u) {a : ℝ} (ha : γ a ∈ T.carrier) (b : ℝ) :
    γ b ∈ T.carrier := by
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun u => (hγ u).continuousAt
  have hclosed : IsClosed (γ ⁻¹' T.carrier) := T.isCompact.isClosed.preimage hc
  have hopen : IsOpen (γ ⁻¹' T.carrier) := isOpen_iff_mem_nhds.2 fun u hu => by
    by_cases hin : (γ u).2 ∈ Ioo (0 : ℝ) 1
    · exact T.eventually_mem_of_tangent (U := fun q => V q.2)
        ((hV.comp contDiff_snd).of_le (by simp)).contDiffAt hin hu
        (Eventually.of_forall hγ) (Eventually.of_forall fun q => htan q.2)
    · have hconst : γ = fun _ => γ u := integralCurve_unique hK hγ
        (fun v => by simpa [hend _ hin] using hasDerivAt_const v (γ u)) (t₀ := u) rfl
      refine Filter.univ_mem' fun v => ?_
      show γ v ∈ T.carrier
      rw [hconst]
      exact hu
  have := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨a, ha⟩
  exact (this ▸ mem_univ b : b ∈ γ ⁻¹' T.carrier)

end Canon.LinkCobordism
