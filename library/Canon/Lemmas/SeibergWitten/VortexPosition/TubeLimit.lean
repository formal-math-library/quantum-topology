/-
Solutions in the tube of an orbit, near the limit of their zeros.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.NearLimit
import Canon.Lemmas.SeibergWitten.MovingPath.SurfaceDistance
import Canon.Lemmas.SeibergWitten.VortexPosition.ChartWinding
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatLine
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetLipschitz
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeDistance
import Canon.Lemmas.SeibergWitten.VortexPosition.TubePoints

/-!
# The limit of solutions in the tube of an orbit

Let the zeros of solutions of the Seiberg-Witten equations converge to a surface. In the tube of an
orbit they converge to the sheets of the surface and to the orbit, and the solutions have the
expected size there.

## Main results

* `SeibergWitten.VortexPosition.exists_isAxisChart_sheet`: the number of zeros near a sheet.
* `SeibergWitten.VortexPosition.exists_hasTubeLimit`: the limit in the tube.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter MeasureTheory Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (HasZeroLimitOver imQ_mul_orbitSpinor norm_orbitSpinor)
open SeibergWitten.VortexSurface (orbitSpinor)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The length and the direction of a field that is `r` times the first unit vector. -/
private theorem eq_of_smul_eq {W : ℝ → Y → Fin 3 → ℝ} {r D : ℝ} {l : ℝ → Y → ℝ}
    {v : ℝ → Y → Fin 3 → ℝ} {t : ℝ} {y : Y} (hr : 0 < r) (hW : W t y = r • ![1, 0, 0])
    (h : W t y = (r * l t y) • v t y) (hv : IsFieldAt e D l v t y) :
    l t y = 1 ∧ v t y = ![1, 0, 0] := by
  have h1 := hv.eventually_dotProduct_self.self_of_nhds
  have h2 := hv.length_bounds.2.1
  have h3 : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by simp
  exact ⟨(fieldLength_eq hr h2.le h1 h).symm.trans
      (fieldLength_eq (l := 1) hr zero_le_one h3 (by rwa [mul_one])),
    (fieldDirection_eq (mul_pos hr h2) h1 h).symm.trans (fieldDirection_eq hr h3 hW)⟩

section Solutions

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {R : ℝ} (hR : R ∈ Ioo 0 T.radius)
  {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  (hW : ∀ n t, ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → W n t (T p) = r n • ![1, 0, 0])
  {d : ℝ → Y → Fin 3 → ℝ} {O' : Set Y} {ι : Type*} {z : ι → ℕ → ℝ → MonopoleFloer.Field Y}
  (hz : HaveBoundsOver he u r W d O' z) (hO' : T.image T.radius ⊆ O')

include hR hr hW hz hO'

/-- The direction of the limit of the fields. -/
private theorem direction_eq_const (t : ℝ) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ R) :
    d t (T p) = ![1, 0, 0] := by
  have hA : IsCompact (T '' {p | ‖p.2‖ ≤ R}) := (T.isClosed_image_le hR.2).isCompact
  have hAO : T '' {p | ‖p.2‖ ≤ R} ⊆ O' := (image_mono fun p hp => hp.trans_lt hR.2).trans hO'
  obtain ⟨K, hK⟩ := hz _ hA hAO
  refine (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (norm_nonneg _)))).symm
  obtain ⟨n, ⟨l, v, hn, -⟩, hn1, hn2⟩ := (hK.and ((hr.eventually_gt_atTop 0).and
    (hr.eventually_ge_atTop (K / ε)))).exists
  obtain ⟨h1, h2, h3⟩ := hn t (T p) ⟨p, hp, rfl⟩
  rw [(eq_of_smul_eq hn1 (hW n t p (hp.trans_lt hR.2)) h1 h2).2] at h3
  rw [div_le_iff₀ hε] at hn2
  rw [zero_add]
  exact le_of_mul_le_mul_left (h3.trans hn2) hn1

/-- The solutions have the expected size in the tube. -/
private theorem exists_isBoundedOnTube {R' : ℝ} (hR' : R' < R) :
    ∃ E', ∀ j, ∀ᶠ n in atTop, IsBoundedOnTube he u T E' R' (r n)
      fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2) := by
  have hA : IsCompact (T '' {p | ‖p.2‖ ≤ R}) := (T.isClosed_image_le hR.2).isCompact
  have hAO : T '' {p | ‖p.2‖ ≤ R} ⊆ O' := (image_mono fun p hp => hp.trans_lt hR.2).trans hO'
  obtain ⟨K, hK⟩ := hz _ hA hAO
  have := isFiniteMeasure_frameVolume he
  refine ⟨K, fun j => ?_⟩
  filter_upwards [hK, hr.eventually_gt_atTop 0] with n hK hr0
  obtain ⟨l, v, h1, h2⟩ := hK
  obtain ⟨h2, h3⟩ := h2 j
  set z' : ℝ → MonopoleFloer.Field Y := fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)
  have h4 (t : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < R) : l t (T p) = 1 ∧ v t (T p) = ![1, 0, 0] := by
    obtain ⟨h4, h5, -⟩ := h1 t (T p) ⟨p, hp.le, rfl⟩
    exact eq_of_smul_eq hr0 (hW n t p (hp.trans hR.2)) h4 h5
  have h5 (t : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < R) :
      ∀ᶠ q : ℝ × Y in 𝓝 (t, T p), l q.1 q.2 = 1 ∧ v q.1 q.2 = ![1, 0, 0] := by
    filter_upwards [continuousAt_snd.eventually ((T.isOpen_image he hR.2.le).mem_nhds ⟨p, hp, rfl⟩)]
      with q hq
    obtain ⟨p', hp', hq⟩ := hq
    rw [← hq]
    exact h4 _ p' hp'
  refine ⟨fun t p hp => (h2 t (T p) ⟨p, (hp.trans hR').le, rfl⟩).congr
    ((h5 t p (hp.trans hR')).mono fun q hq => hq.1)
    ((h5 t p (hp.trans hR')).mono fun q hq => hq.2), fun s => le_trans ?_ (h3 s)⟩
  have h6 := (h1 0 (T (0, 0)) ⟨(0, 0), by simpa using hR.1.le, rfl⟩).2.1.smooth_length
  have h7 := (h2 0 (T (0, 0)) ⟨(0, 0), by simpa using hR.1.le, rfl⟩).smooth
  have h8 : Continuous fun p : ℝ × Y => r n * |defect l z' p.1 p.2| :=
    continuous_const.mul (h6.continuous.sub (h7.2.continuous.norm.pow 2)).abs
  rw [setIntegral_congr_fun (g := fun p => r n * |defect l z' p.1 p.2|)
    (measurableSet_Icc.prod (T.isOpen_image he (hR'.trans hR.2).le).measurableSet) fun p hp => ?_]
  · exact setIntegral_mono_set (h8.continuousOn.integrableOn_compact (isCompact_Icc.prod hA))
      (.of_forall fun p => by positivity)
      (.of_forall (prod_mono subset_rfl (image_mono fun p hp => (lt_trans hp hR').le)))
  · obtain ⟨p', hp', hp⟩ := hp.2
    have h9 := (h4 p.1 p' (lt_trans hp' hR')).1
    rw [hp] at h9
    simp only [defect, h9]

variable {E : ℝ} {σ : ℝ → Y → ℍ[ℝ]} {j : ι} (hj : HasZeroLimitOver he u O' E r W σ (z j))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {N k : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  {Z : Set (ℝ × Y)}
  (hσ : ∀ η > 0, ∃ δ > 0, ∀ t, ∀ p : ℝ × ℂ, ‖p.2‖ < R → ‖σ t (T p)‖ < δ →
    (∃ q ∈ Z, dist (t, κ (T p)) (q.1, κ q.2) ≤ η) ∨ k ≠ 0 ∧ ‖p.2‖ ≤ η)

include hj hn hσ

/-- The points of the tube where the solutions are small are near the surface or the orbit. -/
private theorem eventually_exists_dist_le {R' : ℝ} (hR' : R' < R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ (t : ℝ) (p : ℝ × ℂ), ‖p.2‖ ≤ R' → ‖alphaPath he u (fun _ => ![1, 0, 0])
      (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)) t (T p)‖ ^ 2 < 3 / 4 →
        (∃ q ∈ Z, dist (t, κ (T p)) (q.1, κ q.2) ≤ η) ∨ k ≠ 0 ∧ ‖p.2‖ ≤ η := by
  obtain ⟨δ, hδ, h1⟩ := hσ η hη
  have hA : IsCompact (T '' {p | ‖p.2‖ ≤ R'}) := (T.isClosed_image_le (hR'.trans hR.2)).isCompact
  filter_upwards [hz.eventually_norm_lt hn hr hj hA
    ((image_mono fun p hp => hp.trans_lt (hR'.trans hR.2)).trans hO') hδ,
    hr.eventually_gt_atTop 0] with n h2 hr0 t p hp h3
  have h4 := hW n t p (hp.trans_lt (hR'.trans hR.2))
  have h5 : W n t (T p) ⬝ᵥ W n t (T p) = r n ^ 2 := by
    rw [h4]
    simp [sq]
  refine h1 t p (hp.trans_lt hR') (h2 t (T p) ⟨p, hp, rfl⟩ ?_)
  rw [h5, Real.sqrt_sq hr0.le, alphaField, fieldDirection_eq hr0 (by simp) h4]
  simp only [alphaPath, alphaPart, Pi.smul_apply, mul_smul_comm, smul_mul_assoc] at h3
  rw [← smul_sub, smul_comm, ← alphaPart, norm_smul, mul_pow, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hr0.le,
    inv_mul_lt_iff₀ hr0] at h3
  linarith

variable {ν : ℝ} (hT : T.IsAdapted he u (fun _ => ![1, 0, 0]) 0)
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))

include hT hκ

/-- **Where solutions in a tube are small** the surface or the orbit is near. -/
theorem eventually_exists_flatBox {R' : ℝ} (hR' : R' < R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ c x : ℂ, ‖x‖ ≤ R' → ‖tubeSection he u T ν
      (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)) (c, x)‖ ^ 2 < 3 / 4 →
        (∃ c' x' : ℂ, T.flatBox ν (c', x') ∈ Z ∧ ‖c' - c‖ ≤ η ∧ ‖x' - x‖ ≤ η) ∨
          k ≠ 0 ∧ ‖x‖ ≤ η := by
  obtain ⟨M, hM, h1⟩ := LinearTube.exists_flatBox_eq hκ he T ν (hR'.trans hR.2)
  filter_upwards [eventually_exists_dist_le hR hr hW hz hO' hj hn hσ hR'
    (η := min η (min (1 / M) (η / M))) (by positivity)] with n h2 c x hx h3
  have h4 := LinearTube.norm_exp_mul_snd ν (c, x)
  have h5 : ‖tubeSection he u T ν (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)) (c, x)‖ = _ :=
    norm_lineCoordinate_flatBox hn (fun _ => by simp) hT _ (hx.trans_lt (hR'.trans hR.2))
  rw [h5] at h3
  obtain ⟨q, hq, h6⟩ | ⟨h6, h7⟩ := h2 c.re (c.im, exp (ν * c.im * I) * x) (h4.trans_le hx) h3
  · rw [le_min_iff, le_min_iff] at h6
    obtain ⟨c', x', rfl, h7, h8⟩ := h1 c x q hx h6.2.1
    have h9 := (le_div_iff₀' hM).1 h6.2.2
    exact .inl ⟨c', x', hq, h7.trans h9, h8.trans h9⟩
  · exact .inr ⟨h6, h4.symm.trans_le (h7.trans (min_le_left _ _))⟩

variable {O : Set Y} {d' : ℤˣ → Y → Fin 3 → ℝ} {L : ℤˣ → Set Y} (hS : IsSteadySurface he d Z O d' L)
  (hO : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < T.radius → T p ∈ O)
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {a : ℂ → ℂ} {c : ℂ} (ha : DifferentiableAt ℂ a c)
  (h0 : a c ≠ 0) (hac : ‖a c‖ < R)
  (hZ : ∀ᶠ p : ℂ × ℂ in 𝓝 (c, a c), T.flatBox ν p ∈ Z ↔ p.2 = a p.1)

include hS hO hdir hν ha h0 hac hZ

/-- **The number of zeros near a sheet** of the surface is a winding number in the tube. -/
theorem exists_isAxisChart_sheet : ∃ K Ψ J A, Ψ 0 = T.flatBox ν (c, a c) ∧
    MovingPath.IsAxisChart he d K Z Ψ J ∧ IsCompact A ∧ A ⊆ O ∧ MapsTo Ψ (ball 0 2) (univ ×ˢ A) ∧
    (∀ᶠ n in atTop, IsUnitSection he u (W n) Ψ fun _ => orbitSpinor 1) ∧
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, ∃ m : ℤ,
      discCount he u (r n) (W n) (z j n) Ψ (fun _ => orbitSpinor 1) = m ∧
      HasWinding (fun t => tubeSection he u T ν (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
        (c, a c + s * exp (2 * Real.pi * t * I))) 1 m := by
  obtain ⟨R', h1, h2⟩ := exists_between hac
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between (norm_pos_iff.2 h0)
  have hp : ‖exp (ν * c.im * I) * a c‖ = ‖a c‖ := LinearTube.norm_exp_mul_snd ν (c, a c)
  -- coordinates along the surface in a small part of the tube
  obtain ⟨K, _, -, -, h3⟩ := hS.exists_isAxisChart {T (c.im, exp (ν * c.im * I) * a c)}
    isCompact_singleton (singleton_subset_iff.2 (hO _ (mul_ne_zero (exp_ne_zero _) h0)
      (hp.trans_lt (hac.trans hR.2))))
  obtain ⟨Ψ, J, hΨ0, hΨ, -⟩ := h3 (T.flatBox ν (c, a c)) (hZ.self_of_nhds.2 rfl) rfl
  have hρR : ρ < T.radius := (hρ1.trans hac).trans hR.2
  have hU : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), (Ψ p).2 ∈ T.image R' \ T '' {p | ‖p.2‖ ≤ ρ} := by
    have h4 := (hΨ.contMDiffOn.contMDiffAt (ball_mem_nhds (0 : ℂ × ℂ) two_pos)).continuousAt.snd
    refine h4.eventually (((T.isOpen_image he (h2.trans hR.2).le).sdiff
      (T.isClosed_image_le hρR)).mem_nhds ?_)
    beta_reduce
    rw [hΨ0]
    refine ⟨⟨_, hp.trans_lt h1, rfl⟩, ?_⟩
    rintro ⟨p', hp', h5⟩
    have h6 := ((T.eq_iff _ _ (lt_of_le_of_lt hp' hρR) (hp.trans_lt (hac.trans hR.2))).1 h5).1
    exact (hρ1.trans_eq (hp.symm.trans (congrArg norm h6.symm))).not_ge hp'
  obtain ⟨ε, hε, hU⟩ := Metric.eventually_nhds_iff_ball.1 hU
  obtain ⟨s, hs, hs1, hsε⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 2 ∧ s * 2 ≤ ε :=
    ⟨min (1 / 2) (ε / 2), by positivity, min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) two_pos.le).trans_eq (by ring)⟩
  have hball {p : ℂ × ℂ} (hp : p ∈ ball 0 2) : ‖s • p‖ < s * 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hp) hs
  have hpt (p : ℂ × ℂ) (hp : p ∈ ball 0 2) : ∃ p' : ℝ × ℂ, ρ < ‖p'.2‖ ∧ ‖p'.2‖ < R' ∧
      (Ψ (s • p)).2 = T p' := by
    obtain ⟨⟨p', h5, h6⟩, h7⟩ := hU (s • p) (mem_ball_zero_iff.2 ((hball hp).trans_le hsε))
    exact ⟨p', not_le.1 fun h8 => h7 ⟨p', h8, h6⟩, h5, h6.symm⟩
  have hΨ' := (hΨ.comp_smul_zero hs (hs1.trans one_half_lt_one.le)).1
  have hd : MovingPath.IsAxisChart he (fun _ _ => ![1, 0, 0]) (K / s) Z (fun p => Ψ (s • p))
      fun p => J (s • p) :=
    { hΨ' with
      boxQuaternion_apply := fun p hp x => by
        obtain ⟨p', -, h5, h6⟩ := hpt p hp
        rw [hΨ'.boxQuaternion_apply p hp x, h6,
          direction_eq_const hR hr hW hz hO' _ (h5.trans h2).le] }
  have hq (p : ℂ × ℂ) (hp : p ∈ ball 0 2) : ‖orbitSpinor 1‖ = 1 ∧ imQ ![1, 0, 0] * orbitSpinor 1 =
      orbitSpinor 1 * imQ (direction he u (Ψ (s • p)).2) := by
    obtain ⟨p', -, h5, h6⟩ := hpt p hp
    rw [h6, hT.direction_eq p' ((h5.trans h2).trans hR.2)]
    exact ⟨by simp [norm_orbitSpinor], imQ_mul_orbitSpinor 1⟩
  have hW' (n : ℕ) (p : ℂ × ℂ) (hp : p ∈ ball 0 2) :
      W n (Ψ (s • p)).1 (Ψ (s • p)).2 = r n • ![1, 0, 0] := by
    obtain ⟨p', -, h6, h7⟩ := hpt p hp
    rw [h7]
    exact hW n _ p' ((h6.trans h2).trans hR.2)
  refine ⟨K / s, fun p => Ψ (s • p), _, T '' {p | ‖p.2‖ ≤ R'} \ T.image ρ,
    by simpa using hΨ0, hΨ', ((T.isClosed_image_le (h2.trans hR.2)).sdiff
      (T.isOpen_image he hρR.le)).isCompact, ?_, fun p hp => ⟨mem_univ _, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, hp'⟩
    refine hO p (fun h5 => hp' ⟨p, ?_, rfl⟩) (lt_of_le_of_lt hp (h2.trans hR.2))
    simpa [h5] using hρ
  · obtain ⟨p', h7, h8, h9⟩ := hpt p hp
    rw [h9]
    refine ⟨⟨p', h8.le, rfl⟩, ?_⟩
    rintro ⟨p'', h10, h11⟩
    have h12 := ((T.eq_iff _ _ (lt_trans h10 hρR) ((h8.trans h2).trans hR.2)).1 h11).1
    exact h7.not_gt (h12 ▸ h10)
  · filter_upwards [hr.eventually_gt_atTop 0] with n hr0
    refine ⟨contDiffOn_const, fun p hp => ?_⟩
    rw [fieldDirection_eq hr0 (by simp) (hW' n p hp)]
    exact hq p hp
  have h4 := eventually_exists_hasWinding_of_isAxisChart hdir hn hT hν hd contDiffOn_const hq ha
    (hac.trans hR.2) (by rw [smul_zero, hΨ0]) hZ
    (z := fun n t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)) ?_ fun η hη => ?_
  · filter_upwards [h4] with δ h4
    filter_upwards [h4, hr.eventually_gt_atTop 0] with n ⟨m, h4, h5⟩ hr0
    refine ⟨m, (setIntegral_congr_fun measurableSet_ball fun x hx => ?_).trans h4, h5⟩
    have hx2 : ((0 : ℂ), x) ∈ ball (0 : ℂ × ℂ) 2 := by
      simpa using (mem_ball_zero_iff.1 hx).trans one_lt_two
    refine congrArg (fun f => f ![(0, 1), (0, I)]) (windingForm_congr ?_ .rfl)
    filter_upwards [isOpen_ball.mem_nhds hx2] with p hp
    rw [fieldCoordinate, fieldCoordinate, fieldLength_eq (l := 1) (v := ![1, 0, 0]) hr0 zero_le_one
      (by simp) (by rw [mul_one, hW' n p hp])]
  · obtain ⟨E', h5⟩ := exists_isBoundedOnTube hR hr hW hz hO' h2
    exact (h5 j).mono fun n h5 => (h5.isBoundedAt 0 (0, 0) (by
      simpa using (norm_nonneg _).trans_lt h1)).smooth
  · obtain ⟨C, hC, h5⟩ := exists_norm_snd_le_mul_dist (Y := Y) he hκ.1 hκ.2.1 hκ.2.2 K
    filter_upwards [eventually_exists_dist_le hR hr hW hz hO' hj hn hσ h2
      (η := min (ρ / 2) (η * s / C)) (by positivity)] with n h6 p hp h7
    obtain ⟨p', h8, h9, h10⟩ := hpt p hp
    rw [h10] at h7
    obtain ⟨q, hq, h11⟩ | ⟨-, h11⟩ := h6 _ p' h9.le h7
    · have h12 := h5 d Z Ψ J hΨ (s • p) (mem_ball_zero_iff.2 ((hball hp).trans_le (by linarith)))
        q hq
      rw [h10] at h12
      have h13 := h12.trans ((mul_le_mul_of_nonneg_left (h11.trans (min_le_right _ _))
        hC.le).trans_eq (mul_div_cancel₀ _ hC.ne'))
      rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hs.le, mul_comm] at h13
      exact le_of_mul_le_mul_right h13 hs
    · linarith [min_le_left (ρ / 2) (η * s / C)]

/-- **Solutions turn once** round a sheet of the surface. -/
theorem eventually_hasWinding_sheet (hc : CountsOneOver he u r W d Z O (z j)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, HasWinding (fun t => tubeSection he u T ν
      (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
        (c, a c + s * exp (2 * Real.pi * t * I))) 1 1 := by
  obtain ⟨K, Ψ, J, A, -, hΨ, hA, hAO, hΨA, hq, h1⟩ :=
    exists_isAxisChart_sheet hR hr hW hz hO' hj hn hσ hT hκ hS hO hdir hν ha h0 hac hZ
  filter_upwards [h1] with s h1
  filter_upwards [h1, hq, hc A K hA hAO] with n ⟨m, h2, h3⟩ hq hc
  rw [hc Ψ J _ hΨ hΨA hq] at h2
  obtain rfl : m = 1 := by exact_mod_cast h2.symm
  exact h3

end Solutions

/-- **Near a point of one of several graphs** there is no other one. -/
theorem eventually_iff_eq {m : ℕ} {a : Fin m → ℂ → ℂ} {c : ℂ} (ha : ∀ i, ContinuousAt (a i) c)
    (hc : Function.Injective fun i => a i c) {P : ℂ × ℂ → Prop} {i : Fin m}
    (hP : ∀ᶠ p : ℂ × ℂ in 𝓝 (c, a i c), P p ↔ ∃ j, p.2 = a j p.1) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (c, a i c), P p ↔ p.2 = a i p.1 := by
  have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (c, a i c), ∀ j, p.2 = a j p.1 → j = i := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact .of_forall fun _ _ => hj
    · have h2 : ContinuousAt (fun p : ℂ × ℂ => a j p.1) (c, a i c) :=
        ContinuousAt.comp (f := Prod.fst) (g := a j) (ha j) continuousAt_fst
      exact (continuousAt_snd.ne_iff_eventually_ne h2 |>.1 fun h => hj (hc h.symm)).mono
        fun p hp h => (hp h).elim
  filter_upwards [h1, hP] with p h1 hP
  exact hP.trans ⟨fun ⟨j, hj⟩ => h1 j hj ▸ hj, fun h => ⟨i, h⟩⟩

/-- **Sheets off the orbit** are apart from each other. -/
theorem injective_sheets {τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} (ha : VortexEnd.IsSheets τ φ S a)
    {c : ℂ} (hc : S < c.re) (h0 : ∀ i, a i c ≠ 0) : Function.Injective fun i => a i c := by
  obtain ⟨δ, hδ, h1⟩ := ha.exists_le
  refine fun i j h => by_contra fun hij => ?_
  have h2 := h1 i j hij c hc
  rw [sub_eq_zero.2 h, norm_zero] at h2
  exact (mul_pos hδ (norm_pos_iff.2 (h0 i))).not_ge h2

/-- Near a point of a sheet there is no other one. -/
private theorem eventually_iff_eq_sheet {τ φ S R : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
    (ha : VortexEnd.IsSheets τ φ S a) {P : ℂ × ℂ → Prop}
    (hP : ∀ c x : ℂ, S < c.re → ‖x‖ < R → (P (c, x) ↔ ∃ i, x = a i c)) {c : ℂ} (hc : S < c.re)
    {i : Fin m} (h0 : ∀ i, a i c ≠ 0) (hR : ‖a i c‖ < R) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (c, a i c), P p ↔ p.2 = a i p.1 := by
  have hopen : IsOpen {c : ℂ | S < c.re} := isOpen_lt continuous_const continuous_re
  refine eventually_iff_eq (fun j => ((ha.differentiableOn j).differentiableAt
    (hopen.mem_nhds hc)).continuousAt) (injective_sheets ha hc h0) ?_
  filter_upwards [continuousAt_fst.eventually (hopen.mem_nhds hc),
    continuousAt_snd.norm.eventually_lt_const hR] with p hp hp1
  exact hP p.1 p.2 hp hp1

/-- **In finite time** points near the orbit are not on the surface. -/
theorem exists_forall_notMem_of_notMem_closure [IsManifold (𝓡 3) ∞ Y] {T : LinearTube e} (ν : ℝ)
    {Z : Set (ℝ × Y)} (h0 : ∀ s t, (s, T (t, 0)) ∉ closure Z) (S : ℝ) :
    ∃ ρ > 0, ∀ c x : ℂ, |c.re| ≤ S → ‖x‖ ≤ ρ → T.flatBox ν (c, x) ∉ Z := by
  have h1 : ∀ᶠ w : ℂ in 𝓝 0, ∀ q ∈ Icc (-S) S ×ˢ Icc 0 T.period, (q.1, T (q.2, w)) ∉ Z := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q _ => ?_
    have h2 : ContinuousAt (fun p : ℂ × ℝ × ℝ => (p.2.1, T (p.2.2, p.1))) (0, q) := by
      refine (continuous_fst.comp continuous_snd).continuousAt.prodMk (ContinuousAt.comp
        (f := fun p : ℂ × ℝ × ℝ => (p.2.2, p.1)) (LinearTube.contMDiffAt ?_).continuousAt
          (by fun_prop))
      simpa using T.radius_pos
    exact (h2.eventually (isClosed_closure.isOpen_compl.mem_nhds (h0 q.1 q.2))).mono
      fun p hp h => hp (subset_closure h)
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between (lt_min hε T.radius_pos)
  refine ⟨ρ, hρ, fun c x hc hx => ?_⟩
  obtain ⟨s, hs, h2⟩ := T.exists_mem_Icc_forall_apply_eq c.im
  have h3 : ‖exp (ν * c.im * I) * x‖ ≤ ρ := (LinearTube.norm_exp_mul_snd ν (c, x)).trans_le hx
  have h4 := h1 _ (mem_ball_zero_iff.2 (h3.trans_lt (hρ1.trans_le (min_le_left _ _))))
    (c.re, s) ⟨abs_le.1 hc, hs⟩
  rwa [h2 _ (h3.trans_lt (hρ1.trans_le (min_le_right _ _)))] at h4

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {ν : ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hT : T.IsAdapted he u (fun _ => ![1, 0, 0]) 0) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
  {E R S : ℝ} {k q q' : ℕ} {a : Fin q → ℂ → ℂ} {a' : Fin q' → ℂ → ℂ} {r : ℕ → ℝ}
  (hs : IsStableTube T.period (ν * T.period) S k a a') (hR : R ∈ Ioo 0 T.radius)
  (haR : ∀ c : ℂ, S < c.re → (∀ i, ‖a i c‖ ≤ R / 4) ∧ ∀ i, ‖a' i c‖ ≤ R / 4)
  {W : ℕ → ℝ → Y → Fin 3 → ℝ}
  (hW : ∀ n t, ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → W n t (T p) = r n • ![1, 0, 0])
  {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  {Z : Set (ℝ × Y)} (hZ : ∀ c x : ℂ, S < c.re → ‖x‖ < R →
    (T.flatBox ν (c, x) ∈ Z ↔ ∃ i, x = a i c) ∧ (T.flatBox ν (-c, x) ∈ Z ↔ ∃ i, x = a' i c))

include hdir hn hT hν hs hR haR hW hκ hZ

/-- **Solutions in the tube** converge to the sheets of the surface and to the orbit, if their zeros
do. -/
theorem exists_hasTubeLimit (hr : Tendsto r atTop atTop) {d : ℝ → Y → Fin 3 → ℝ} {O O' : Set Y}
    {d' : ℤˣ → Y → Fin 3 → ℝ} {L : ℤˣ → Set Y} (hS : IsSteadySurface he d Z O d' L)
    (hO : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < T.radius → T p ∈ O)
    (h0 : ∀ s t, (s, T (t, 0)) ∉ closure Z) {ι : Type*} {z : ι → ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : HaveBoundsOver he u r W d O' z) (hO' : T.image T.radius ⊆ O')
    (hc : ∀ j, CountsOneOver he u r W d Z O (z j)) {σ : ℝ → Y → ℍ[ℝ]}
    (hj : ∀ j, HasZeroLimitOver he u O' E r W σ (z j))
    (hσ : ∀ η > 0, ∃ δ > 0, ∀ t, ∀ p : ℝ × ℂ, ‖p.2‖ < R → ‖σ t (T p)‖ < δ →
      (∃ q ∈ Z, dist (t, κ (T p)) (q.1, κ q.2) ≤ η) ∨ k ≠ 0 ∧ ‖p.2‖ ≤ η)
    (hk : ∀ j, k ≠ 0 → ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, HasWinding (fun x => tubeSection he u T ν
      (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)) (0, s * exp (2 * Real.pi * x * I))) 1 k)
    {R' S' : ℝ} (hR' : R' ∈ Ioo 0 R) (hS' : S < S') (hS0 : 0 ≤ S') : ∃ E', ∀ j, HasTubeLimit he u T
      ν E' R' S' k a a' r fun n t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2) := by
  obtain ⟨E', hE'⟩ := exists_isBoundedOnTube hR hr hW hz hO' hR'.2
  refine ⟨E', fun j => ?_⟩
  have key {η : ℝ} (hη : 0 < η) :=
    eventually_exists_flatBox (ν := ν) hR hr hW hz hO' (hj j) hn hσ hT hκ hR'.2 hη
  have hSS : S < (S + S') / 2 := by linarith
  obtain ⟨M, hM⟩ := (exists_norm_sub_le_of_isSheets hs.pos hs.isSheets).1 _ hSS
  obtain ⟨M', hM'⟩ := (exists_norm_sub_le_of_isSheets hs.pos hs.isSheets_neg).1 _ hSS
  have hR0 := hR.1
  have hopen : IsOpen {c : ℂ | S < c.re} := isOpen_lt continuous_const continuous_re
  have hc1 : S < ((S' + 1 : ℝ) : ℂ).re := by
    rw [ofReal_re]
    linarith
  refine ⟨hr, hE' j, fun η hη => ?_, ?_, fun hk0 => ⟨0, ?_, hk j hk0⟩, fun i => ?_, fun i => ?_⟩
  · obtain ⟨ε, hε, hεS, hεR, hε1, hε2⟩ : ∃ ε > 0, ε ≤ (S' - S) / 2 ∧ ε ≤ R - R' ∧
        (1 + |M|) * ε ≤ η ∧ (1 + |M'|) * ε ≤ η := by
      have h3 := sub_pos.2 hS'
      have h4 := sub_pos.2 hR'.2
      refine ⟨min ((S' - S) / 2) (min (R - R') (min (η / (1 + |M|)) (η / (1 + |M'|)))),
        by positivity, by simp, by simp, ?_, ?_⟩
      · rw [← le_div_iff₀' (by positivity)]
        simp
      · rw [← le_div_iff₀' (by positivity)]
        simp
    have hεη : ε ≤ η := by linarith [mul_nonneg (abs_nonneg M) hε.le]
    filter_upwards [key hε] with n hn c x hc hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨c', x', h3, h4, h5⟩ | ⟨h3, h4⟩ := hn c x hx.le h
      · have h6 := (abs_le.1 ((abs_re_le_norm _).trans h4)).1
        rw [sub_re] at h6
        obtain ⟨i, rfl⟩ := (hZ c' x' (by linarith)
          (by linarith [norm_le_norm_add_norm_sub' x' x])).1.1 h3
        refine .inr ⟨i, ?_⟩
        have h7 := hM i c' c (by linarith) (by linarith)
        have h8 := norm_sub_le_norm_sub_add_norm_sub x (a i c') (a i c)
        rw [norm_sub_rev x (a i c')] at h8
        linarith [mul_le_mul (le_abs_self M) h4 (norm_nonneg _) (abs_nonneg M)]
      · exact .inl ⟨h3, h4.trans hεη⟩
    · obtain ⟨c', x', h3, h4, h5⟩ | ⟨h3, h4⟩ := hn (-c) x hx.le h
      · rw [← norm_neg, neg_sub, ← neg_sub_neg, neg_neg] at h4
        have h6 := (abs_le.1 ((abs_re_le_norm _).trans h4)).1
        rw [sub_re] at h6
        obtain ⟨i, rfl⟩ := (hZ (-c') x' (by linarith)
          (by linarith [norm_le_norm_add_norm_sub' x' x])).2.1 (by rwa [neg_neg])
        refine .inr ⟨i, ?_⟩
        have h7 := hM' i (-c') c (by linarith) (by linarith)
        have h8 := norm_sub_le_norm_sub_add_norm_sub x (a' i (-c')) (a' i c)
        rw [norm_sub_rev x (a' i (-c'))] at h8
        linarith [mul_le_mul (le_abs_self M') h4 (norm_nonneg _) (abs_nonneg M')]
      · exact .inl ⟨h3, h4.trans hεη⟩
  · obtain ⟨ρ, hρ, h3⟩ := exists_forall_notMem_of_notMem_closure ν h0 (S' + 2)
    refine ⟨min R' (ρ / 2), lt_min hR'.1 (half_pos hρ), fun η hη => ?_⟩
    filter_upwards [key (η := min η (min 1 (ρ / 2))) (by positivity)] with n hn c x hc hx h
    rw [le_min_iff] at hx
    obtain ⟨c', x', h4, h5, h6⟩ | ⟨h4, h5⟩ := hn c x hx.1 h
    · rw [le_min_iff, le_min_iff] at h5 h6
      have h7 := (abs_re_le_norm _).trans h5.2.1
      rw [sub_re] at h7
      refine (h3 c' x' ?_ ?_ h4).elim
      · linarith [abs_sub_abs_le_abs_sub c'.re c.re]
      · linarith [norm_le_norm_add_norm_sub' x' x]
    · exact ⟨h4, h5.trans (min_le_left _ _)⟩
  · simpa using hS0.trans (lt_add_one S').le
  · have h3 : ‖a i (S' + 1 : ℝ)‖ < R := by linarith [(haR _ hc1).1 i]
    have h4 := (hs.ne_zero _ hc1).1
    exact ⟨(S' + 1 : ℝ), by simp, eventually_hasWinding_sheet hR hr hW hz hO' (hj j) hn hσ hT hκ hS
      hO hdir hν ((hs.isSheets.differentiableOn i).differentiableAt (hopen.mem_nhds hc1)) (h4 i) h3
        (eventually_iff_eq_sheet hs.isSheets (fun c x hc hx => (hZ c x hc hx).1) hc1 h4 h3) (hc j)⟩
  · have h3 : ‖a' i (S' + 1 : ℝ)‖ < R := by linarith [(haR _ hc1).2 i]
    have h4 := (hs.ne_zero _ hc1).2
    have h5 := eventually_iff_eq_sheet (P := fun p => T.flatBox ν (-p.1, p.2) ∈ Z) hs.isSheets_neg
      (fun c x hc hx => (hZ c x hc hx).2) hc1 h4 h3
    have h6 : Tendsto (fun p : ℂ × ℂ => (-p.1, p.2)) (𝓝 (-(S' + 1 : ℝ), a' i (S' + 1 : ℝ)))
        (𝓝 ((S' + 1 : ℝ), a' i (S' + 1 : ℝ))) := by
      simpa using (continuous_fst.neg.prodMk continuous_snd).tendsto
        (-((S' + 1 : ℝ) : ℂ), a' i (S' + 1 : ℝ))
    have h7 := eventually_hasWinding_sheet (a := fun w => a' i (-w)) (c := -(S' + 1 : ℝ)) hR hr hW
      hz hO' (hj j) hn hσ hT hκ hS hO hdir hν
    simp only [neg_neg] at h7
    exact ⟨(S' + 1 : ℝ), by simp, h7 (DifferentiableAt.comp _ (g := a' i) (by
      rw [neg_neg]
      exact (hs.isSheets_neg.differentiableOn i).differentiableAt (hopen.mem_nhds hc1))
        differentiableAt_id.neg) (h4 i) h3 ((h6.eventually h5).mono fun p hp => by
          simpa using hp) (hc j)⟩

end SeibergWitten.VortexPosition
