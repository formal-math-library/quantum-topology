/-
Distances in a neck.
-/
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Pullback
import Canon.Lemmas.Riemannian.Surgery.Necks.Volume

/-!
# Distances in a neck

In a neck of scale `Q` the logarithm of the radius is an axial coordinate: it moves at most `√Q`
times as fast as a point, and two points differ in distance from the difference of their axial
coordinates by a bounded multiple of `1/√Q`.  A minimal segment through the middle of a neck
therefore runs along it from one end to the other.

* `Riemannian.Surgery.IsNeck.contMDiffAt_invFunOn`: the inverse of a neck is smooth.
* `Riemannian.Surgery.IsNeck.dist_le_of_norm_eq`: spheres of a neck have diameter at most `8/√Q`.
* `Riemannian.Surgery.IsNeck.dist_le_abs_log_add`: distances in a neck are at most axial.
* `Riemannian.Surgery.IsNeck.exists_abs_log_le_of_mem_ball`: small balls about a point of a neck
  lie in it, also in a manifold that is not connected.
* `Riemannian.Surgery.IsNeck.exists_eq_of_dist_lt`: points close to a neck lie in it, and their
  axial coordinates differ at most by `√Q` times the distance.
* `Riemannian.Surgery.IsNeck.exists_crossing`: a minimal segment crosses the spheres of a neck.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
open Bundle Set Filter Function MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 6

namespace Riemannian.Surgery

open Coord (Space)

/-- A point of axial coordinate less than `L` lies in the shell of width `L`. -/
theorem mem_shell_of_abs_log_lt {n : ℕ} {L : ℝ} {x : Space n} (hx : x ≠ 0)
    (h : |Real.log ‖x‖| < L) : x ∈ shell n L :=
  ⟨(Real.lt_log_iff_exp_lt (norm_pos_iff.2 hx)).1 (abs_lt.1 h).1,
    (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hx)).1 (abs_lt.1 h).2⟩

/-- The points of a shell have axial coordinate less than its width. -/
theorem abs_log_lt_of_mem_shell {n : ℕ} {L : ℝ} {x : Space n} (hx : x ∈ shell n L) :
    |Real.log ‖x‖| < L :=
  abs_lt.2 ⟨(Real.lt_log_iff_exp_lt (norm_pos_iff.2 (ne_zero_of_mem_shell hx))).2 hx.1,
    (Real.log_lt_iff_lt_exp (norm_pos_iff.2 (ne_zero_of_mem_shell hx))).2 hx.2⟩

section Inverse

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {ε Q : ℝ} {φ : Space n → M}

/-- **The inverse of a neck is smooth.** -/
theorem IsNeck.contMDiffAt_invFunOn (h : IsNeck g ε Q φ) (hε : ε < 2) {x : Space n}
    (hx : x ∈ shell n ε⁻¹) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ (invFunOn φ (shell n ε⁻¹)) (φ x) := by
  obtain ⟨A, hA⟩ := h.exists_hasFDerivAt_equiv hε hx
  set e := chartAt (Space n) (φ x)
  have hxe : φ x ∈ e.source := mem_chart_source _ _
  have ha := (h.pullsBackNear_chart hx (chart_mem_atlas _ (φ x)) hxe).1
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (ha.localInverse hA hn ∘ e) (φ x) :=
    (ha.to_localInverse hA hn).contMDiffAt.comp (φ x)
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (φ x)) hxe)
  refine h1.congr_of_eventuallyEq ?_
  rw [← h.map_nhds hε hx, EventuallyEq, eventually_map]
  filter_upwards [(isOpen_shell n ε⁻¹).mem_nhds hx,
    (ha.hasStrictFDerivAt' hA hn).eventually_left_inverse] with z hz hz'
  rw [h.injOn.leftInvOn_invFunOn hz]
  exact hz'.symm

end Inverse

section Ball

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {ε Q : ℝ} {φ : Space 3 → M}

/-- The ball of radius `L/√Q` about a point of a neck is in it, within axial distance `L`, if the
neck goes that far. -/
theorem IsNeck.exists_abs_log_le_of_mem_ball (h : IsNeck g ε Q φ) (hε : ε ≤ 1) {a : Space 3}
    (ha : a ≠ 0) {L : ℝ} (hL : |Real.log ‖a‖| + L < ε⁻¹) {z : M}
    (hz : z ∈ Riemannian.ball g (φ a) (L / √Q)) :
    ∃ b ∈ shell 3 ε⁻¹, φ b = z ∧ |Real.log ‖b‖ - Real.log ‖a‖| ≤ L := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have hQ := h.scale_pos
  have hL0 : 0 < L := by
    by_contra hL0
    have h0 := ENNReal.ofReal_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hL0) (Real.sqrt_nonneg Q))
    have hz' : Manifold.riemannianEDist (𝓡 3) (φ a) z < 0 := h0 ▸ hz
    exact ENNReal.not_lt_zero hz'
  set U := shell 3 ε⁻¹
  set α := Real.log ‖a‖
  set B : Set (Space 3) := {w | Real.exp (α - L) < ‖w‖ ∧ ‖w‖ < Real.exp (α + L)}
  set C : Set (Space 3) := {w | Real.exp (α - L) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp (α + L)}
  have hlogC : ∀ w ∈ C, |Real.log ‖w‖ - α| ≤ L := fun w hw => by
    have hw0 : 0 < ‖w‖ := (Real.exp_pos _).trans_le hw.1
    exact abs_le.2 ⟨by linarith [(Real.le_log_iff_exp_le hw0).2 hw.1],
      by linarith [(Real.log_le_iff_le_exp hw0).2 hw.2]⟩
  have hCU : C ⊆ U := fun w hw => by
    refine mem_shell_of_abs_log_lt (norm_pos_iff.1 ((Real.exp_pos _).trans_le hw.1)) ?_
    calc |Real.log ‖w‖| ≤ |α| + |Real.log ‖w‖ - α| := by
          simpa using abs_add_le α (Real.log ‖w‖ - α)
      _ ≤ |α| + L := by gcongr; exact hlogC w hw
      _ < ε⁻¹ := hL
  have hBC : B ⊆ C := fun w hw => ⟨hw.1.le, hw.2.le⟩
  have haB : a ∈ B := by
    have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
    exact ⟨(Real.lt_log_iff_exp_lt ha0).1 (by linarith),
      (Real.log_lt_iff_lt_exp ha0).1 (by linarith)⟩
  have hCc : IsCompact C := by
    refine (isCompact_closedBall (0 : Space 3) (Real.exp (α + L))).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun w hw => ?_
    simpa using hw.2
  by_contra hne
  obtain ⟨γ, hγ0, hγ1, hγ, hγL⟩ := Manifold.exists_lt_of_riemannianEDist_lt hz
  have hBo : IsOpen B := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hopen : IsOpen (φ '' B) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [← h.map_nhds (by linarith) (hCU (hBC hw))]
    exact image_mem_map (hBo.mem_nhds hw)
  set bad : Set ℝ := Icc 0 1 ∩ γ ⁻¹' (φ '' B)ᶜ
  have hbadc : IsClosed bad :=
    hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hopen.isClosed_compl
  have hbad1 : (1 : ℝ) ∈ bad := ⟨right_mem_Icc.2 zero_le_one, fun ⟨w, hw, hwe⟩ =>
    hne ⟨w, hCU (hBC hw), hwe.trans hγ1, hlogC w (hBC hw)⟩⟩
  set T := sInf bad
  have hTbad : T ∈ bad := hbadc.csInf_mem ⟨1, hbad1⟩ ⟨0, fun t ht => ht.1.1⟩
  have hgood : ∀ t ∈ Ico 0 T, γ t ∈ φ '' B := fun t ht => by
    by_contra hc
    exact absurd (csInf_le ⟨0, fun t ht => ht.1.1⟩
      (show t ∈ bad from ⟨⟨ht.1, ht.2.le.trans hTbad.1.2⟩, hc⟩)) (not_le.2 ht.2)
  have hT0 : 0 < T := lt_of_le_of_ne hTbad.1.1 fun hT => hTbad.2 ⟨a, haB, by rw [← hγ0, hT]⟩
  have hTim : γ T ∈ φ '' C := by
    have : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ico hT0.ne]; exact right_mem_Icc.2 hT0.le)
    refine (hCc.image_of_continuousOn (h.contMDiffOn.continuousOn.mono hCU)).isClosed.mem_of_tendsto
      (f := γ) (b := 𝓝[Ico 0 T] T) ((hγ.continuousOn T hTbad.1).mono
      fun t ht => ⟨ht.1, ht.2.le.trans hTbad.1.2⟩).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact image_mono hBC (hgood t ht)
  have himg : ∀ t ∈ Icc 0 T, γ t ∈ φ '' C := fun t ht =>
    ht.2.eq_or_lt.elim (fun hc => hc ▸ hTim) fun hc => image_mono hBC (hgood t ⟨ht.1, hc⟩)
  set u : ℝ → Space 3 := fun t => invFunOn φ U (γ t)
  have hu : ∀ t ∈ Icc 0 T, u t ∈ C ∧ φ (u t) = γ t := fun t ht => by
    obtain ⟨w, hw, hwe⟩ := himg t ht
    have : u t = w := by simp only [u]; rw [← hwe]; exact h.injOn.leftInvOn_invFunOn (hCU hw)
    exact ⟨this ▸ hw, this ▸ hwe⟩
  have hus : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 u (Icc 0 T) := fun t ht => by
    have h1 := (h.contMDiffAt_invFunOn (by linarith) (hCU (hu t ht).1)).of_le
      (show (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by simp)
    rw [(hu t ht).2] at h1
    exact h1.comp_contMDiffWithinAt t
      ((hγ t ⟨ht.1, ht.2.trans hTbad.1.2⟩).mono (Icc_subset_Icc le_rfl hTbad.1.2))
  have hud : ContDiffOn ℝ 1 u (Icc 0 T) := contMDiffOn_iff_contDiffOn.1 hus
  set v : ℝ → ℝ := fun t => Real.log ‖u t‖
  have hu0 : ∀ t ∈ Icc 0 T, u t ≠ 0 := fun t ht => ne_zero_of_mem_shell (hCU (hu t ht).1)
  have hvd : ContDiffOn ℝ 1 v (Icc 0 T) :=
    (hud.norm ℝ hu0).log fun t ht => norm_ne_zero_iff.2 (hu0 t ht)
  have hva : v 0 = α := by
    show Real.log ‖invFunOn φ U (γ 0)‖ = α
    rw [hγ0, h.injOn.leftInvOn_invFunOn (hCU (hBC haB))]
  have hvT : L ≤ |v T - v 0| := by
    rw [hva]
    by_contra hc
    obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hc)
    have hp : 0 < ‖u T‖ := norm_pos_iff.2 (hu0 T (right_mem_Icc.2 hT0.le))
    exact hTbad.2 ⟨u T, ⟨(Real.lt_log_iff_exp_lt hp).1 (by simp only [v] at h1; linarith),
      (Real.log_lt_iff_lt_exp hp).1 (by simp only [v] at h2; linarith)⟩,
      (hu T (right_mem_Icc.2 hT0.le)).2⟩
  refine absurd (lt_of_le_of_lt ?_ hγL) (lt_irrefl _)
  calc ENNReal.ofReal (L / √Q) ≤ ENNReal.ofReal (1 / √Q) * ‖v T - v 0‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
        gcongr
    _ ≤ ENNReal.ofReal (1 / √Q) * ∫⁻ t in Icc 0 T, ‖derivWithin v (Icc 0 T) t‖ₑ :=
        mul_le_mul_right (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hvd hT0.le) _
    _ ≤ Manifold.pathELength (𝓡 3) γ 0 T := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have hU' : UniqueDiffWithinAt ℝ (Icc 0 T) t := uniqueDiffOn_Icc hT0 t ht
        set u' := derivWithin u (Icc 0 T) t with hu'def
        have hu' : HasDerivWithinAt u u' (Icc 0 T) t :=
          ((hud t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
        have hut : 0 < ‖u t‖ := norm_pos_iff.2 (hu0 t ht)
        have hv' : |derivWithin v (Icc 0 T) t| ≤ ‖u'‖ / ‖u t‖ := by
          have h1 : HasDerivWithinAt (fun s => Real.log (‖u s‖ ^ 2) / 2)
              (2 * ⟪u t, u'⟫ / ‖u t‖ ^ 2 / 2) (Icc 0 T) t :=
            (hu'.norm_sq.log (pow_pos hut 2).ne').div_const 2
          have h2 : HasDerivWithinAt v (2 * ⟪u t, u'⟫ / ‖u t‖ ^ 2 / 2) (Icc 0 T) t :=
            h1.congr (fun s _ => by simp only [v, Real.log_pow]; push_cast; ring)
              (by simp only [v, Real.log_pow]; push_cast; ring)
          rw [h2.derivWithin hU', show 2 * ⟪u t, u'⟫ / ‖u t‖ ^ 2 / 2 = ⟪u t, u'⟫ / ‖u t‖ ^ 2 by
            ring, abs_div, abs_of_pos (pow_pos hut 2), div_le_div_iff₀ (pow_pos hut 2) hut]
          calc |⟪u t, u'⟫| * ‖u t‖ ≤ ‖u t‖ * ‖u'‖ * ‖u t‖ := by
                gcongr; exact abs_real_inner_le_norm _ _
            _ = ‖u'‖ * ‖u t‖ ^ 2 := by ring
        have hm : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) γ (Icc 0 T) t (1 : ℝ) =
            mfderiv (𝓡 3) (𝓡 3) φ (u t) u' := by
          have hc : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) γ (Icc 0 T) t =
              (mfderiv (𝓡 3) (𝓡 3) φ (u t)).comp
                (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) u (Icc 0 T) t) := by
            rw [← mfderiv_comp_mfderivWithin t ((h.contMDiffOn.contMDiffAt
                ((isOpen_shell 3 _).mem_nhds (hCU (hu t ht).1))).mdifferentiableAt (by simp))
              ((hus t ht).mdifferentiableWithinAt one_ne_zero) hU'.uniqueMDiffWithinAt]
            exact mfderivWithin_congr (fun w hw => (hu w hw).2.symm) (hu t ht).2.symm
          refine (congrArg (fun A : ℝ →L[ℝ] Space 3 => A 1) hc).trans
            (congrArg (mfderiv (𝓡 3) (𝓡 3) φ (u t)) ?_)
          rw [mfderivWithin_eq_fderivWithin, hu'def, ← fderivWithin_derivWithin]
          rfl
        rw [enorm_tangentSpace_eq g, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlow := (h.pullback_bounds hε (hCU (hu t ht).1) u').1
        have heq : g.inner (γ t) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) γ (Icc 0 T) t (1 : ℝ))
            (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) γ (Icc 0 T) t (1 : ℝ)) = pullback g φ (u t) u' u' := by
          have hpt : ∀ p q : M, p = q → ∀ w : Space 3, g.inner p w w = g.inner q w w := by
            rintro p _ rfl w
            rfl
          rw [hm]
          exact hpt _ _ (hu t ht).2.symm _
        refine (mul_le_mul_of_nonneg_left hv' (by positivity)).trans ?_
        refine Real.le_sqrt_of_sq_le ((le_of_eq ?_).trans (hlow.trans_eq heq.symm))
        rw [real_inner_self_eq_norm_sq, mul_pow, div_pow, div_pow, Real.sq_sqrt hQ.le]
        ring
    _ ≤ Manifold.pathELength (𝓡 3) γ 0 1 := Manifold.pathELength_mono le_rfl hTbad.1.2

omit [T2Space M] in
/-- A curve of the shell whose image has speed at most `b` for unit time bounds the distance of
the images of its ends by `b`. -/
theorem IsNeck.riemannianEDist_le_of_speed_le (h : IsNeck g ε Q φ) {η η' : ℝ → Space 3} {b : ℝ}
    (hb : 0 ≤ b)
    (hη : ContDiff ℝ 1 η) (hη' : ∀ t, HasDerivAt η (η' t) t)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ shell 3 ε⁻¹)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, pullback g φ (η t) (η' t) (η' t) ≤ b ^ 2) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 3) (φ (η 0)) (φ (η 1))) ≤ ENNReal.ofReal (b) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt (𝓡 3) (𝓡 3) 1 φ (η t) := fun t ht =>
    (h.contMDiffOn.contMDiffAt ((isOpen_shell 3 _).mem_nhds (hmem t ht))).of_le (by simp)
  have hηm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 η := hη.contMDiff
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 (φ ∘ η) (Icc 0 1) := fun t ht =>
    ((hφ t ht).comp t (hηm t)).contMDiffWithinAt
  refine (Manifold.riemannianEDist_le_pathELength hγ rfl rfl zero_le_one).trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  refine (setLIntegral_mono' measurableSet_Ioo (g := fun _ => ENNReal.ofReal b)
    fun t ht => ?_).trans (by simp)
  have hts := Ioo_subset_Icc_self ht
  have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (φ ∘ η) t (1 : ℝ) = mfderiv (𝓡 3) (𝓡 3) φ (η t) (η' t) := by
    rw [mfderiv_comp t ((hφ t hts).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_iff_differentiableAt.2 (hη' t).differentiableAt)]
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) η t (1 : ℝ) = η' t := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv.trans (hη' t).deriv
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) φ (η t)) h1
  rw [enorm_tangentSpace_eq g]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_iff).2 ⟨hb, ?_⟩)
  exact (congrArg (fun v : TangentSpace (𝓡 3) (φ (η t)) => g.inner _ v v) hm).trans_le
    (hspeed t hts)

omit [T2Space M] in
/-- Orthogonal points of a sphere of a neck have distance at most `4/√Q`. -/
theorem IsNeck.riemannianEDist_le_of_inner_eq_zero (h : IsNeck g ε Q φ) (hε : ε ≤ 1) {a c : Space 3}
    (ha : a ≠ 0) (hac : ‖c‖ = ‖a‖) (h0 : ⟪a, c⟫ = 0) (hL : |Real.log ‖a‖| + 1 < ε⁻¹) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 3) (φ a) (φ c)) ≤ ENNReal.ofReal (4 / √Q) := by
  have hQ := h.scale_pos
  have hr : 0 < ‖a‖ := norm_pos_iff.2 ha
  let η : ℝ → Space 3 := fun t => (1 - t) • a + t • c
  have hη : ∀ t, ‖η t‖ ^ 2 = ((1 - t) ^ 2 + t ^ 2) * ‖a‖ ^ 2 := fun t => by
    simp only [η, norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right, h0,
      hac, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ shell 3 ε⁻¹ := fun t ht => by
    have h2 : ‖η t‖ ≤ ‖a‖ := (sq_le_sq₀ (norm_nonneg _) hr.le).1 (by
      rw [hη]
      nlinarith [mul_nonneg ht.1 (sub_nonneg.2 ht.2), sq_nonneg ‖a‖])
    have h3 : ‖a‖ / 2 ≤ ‖η t‖ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 (by
      rw [hη]
      nlinarith [sq_nonneg (2 * t - 1), sq_nonneg ‖a‖])
    have h4 : 0 < ‖η t‖ := lt_of_lt_of_le (by positivity) h3
    refine mem_shell_of_abs_log_lt (norm_pos_iff.1 h4) ?_
    obtain ⟨h5, h6⟩ := abs_le.1 (le_refl |Real.log ‖a‖|)
    have h7 : Real.log ‖a‖ - 1 ≤ Real.log ‖η t‖ := by
      refine le_trans ?_ (Real.log_le_log (by positivity) h3)
      rw [Real.log_div hr.ne' two_ne_zero]
      linarith [Real.log_two_lt_d9]
    have h8 : Real.log ‖η t‖ ≤ Real.log ‖a‖ := Real.log_le_log h4 h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hηd : ∀ t, HasDerivAt η (c - a) t := fun t => by
    simpa [η, sub_eq_neg_add] using
      (((hasDerivAt_id t).const_sub 1).smul_const a).fun_add ((hasDerivAt_id t).smul_const c)
  have hmain := h.riemannianEDist_le_of_speed_le (b := 4 / √Q) (by positivity)
    (η := η) (η' := fun _ => c - a) (by fun_prop) hηd hmem fun t ht => ?_
  · simpa [η] using hmain
  · refine (h.pullback_bounds hε (hmem t ht) (c - a)).2.trans ?_
    have h1 : ⟪c - a, c - a⟫ = 2 * ‖a‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm, h0, hac]
      ring
    have h2 : ‖a‖ ^ 2 / 2 ≤ ‖η t‖ ^ 2 := by
      rw [hη]
      nlinarith [sq_nonneg (2 * t - 1), sq_nonneg ‖a‖]
    rw [h1, div_pow, Real.sq_sqrt hQ.le, div_mul_eq_mul_div,
      div_le_div_iff₀ (mul_pos hQ (lt_of_lt_of_le (by positivity) h2)) hQ]
    nlinarith [mul_le_mul_of_nonneg_left h2 hQ.le, mul_pos hQ (pow_pos hr 2)]

omit [T2Space M] in
/-- **Spheres of a neck are short**, also in a manifold that is not connected. -/
theorem IsNeck.riemannianEDist_le_of_norm_eq (h : IsNeck g ε Q φ) (hε : ε ≤ 1) {a b : Space 3}
    (ha : a ≠ 0) (hab : ‖b‖ = ‖a‖) (hL : |Real.log ‖a‖| + 1 < ε⁻¹) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 3) (φ a) (φ b)) ≤ ENNReal.ofReal (8 / √Q) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have hne : (Submodule.span ℝ ({a, b} : Set (Space 3)))ᗮ ≠ ⊥ := by
    rw [Ne, Submodule.orthogonal_eq_bot_iff]
    intro htop
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set (Space 3))) ≤ 2 := by
      classical
      refine (finrank_span_le_card _).trans ?_
      rw [toFinset_insert, toFinset_singleton]
      exact Finset.card_le_two
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at h2
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set c := (‖a‖ / ‖v‖) • v
  have hc : ‖c‖ = ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv0)]
  have horth : ∀ w ∈ ({a, b} : Set (Space 3)), ⟪w, c⟫ = 0 := fun w hw => by
    rw [real_inner_smul_right,
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hw) hv,
      mul_zero]
  have hb : b ≠ 0 := norm_pos_iff.1 (by rw [hab]; exact norm_pos_iff.2 ha)
  have h1 := h.riemannianEDist_le_of_inner_eq_zero hε ha hc (horth a (by simp)) hL
  have h2 := h.riemannianEDist_le_of_inner_eq_zero hε hb (hc.trans hab.symm) (horth b (by simp))
    (by rwa [hab])
  rw [Manifold.riemannianEDist_comm] at h2
  refine Manifold.riemannianEDist_triangle.trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

omit [T2Space M] in
/-- Distances in a neck are at most axial, also in a manifold that is not connected. -/
theorem IsNeck.riemannianEDist_le_abs_log_add (h : IsNeck g ε Q φ) (hε : ε ≤ 1) {a b : Space 3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hLa : |Real.log ‖a‖| + 1 < ε⁻¹) (hLb : |Real.log ‖b‖| + 1 < ε⁻¹) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 3) (φ a) (φ b)) ≤
      ENNReal.ofReal ((2 * |Real.log ‖b‖ - Real.log ‖a‖| + 8) / √Q) := by
  have hQ := h.scale_pos
  set k := Real.log ‖b‖ - Real.log ‖a‖ with hk
  let η : ℝ → Space 3 := fun t => Real.exp (t * k) • a
  have hn : ∀ t, ‖η t‖ = Real.exp (t * k) * ‖a‖ := fun t => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hlog : ∀ t, Real.log ‖η t‖ = t * k + Real.log ‖a‖ := fun t => by
    rw [hn, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 ha), Real.log_exp]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ shell 3 ε⁻¹ := fun t ht => by
    refine mem_shell_of_abs_log_lt (smul_ne_zero (Real.exp_pos _).ne' ha) ?_
    rw [hlog, show t * k + Real.log ‖a‖ = (1 - t) * Real.log ‖a‖ + t * Real.log ‖b‖ by
      rw [hk]; ring]
    refine lt_of_le_of_lt ((abs_add_le _ _).trans ?_) (show ε⁻¹ - 1 < ε⁻¹ by linarith)
    rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.2 ht.2)]
    nlinarith [ht.1, ht.2]
  have hηd : ∀ t, HasDerivAt η ((Real.exp (t * k) * k) • a) t := fun t => by
    simpa using (((hasDerivAt_id t).mul_const k).exp).smul_const a
  have hbn : ‖η 1‖ = ‖b‖ := by
    rw [hn, one_mul, hk, Real.exp_sub, Real.exp_log (norm_pos_iff.2 hb),
      Real.exp_log (norm_pos_iff.2 ha), div_mul_cancel₀ _ (norm_ne_zero_iff.2 ha)]
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have h1 : Manifold.riemannianEDist (𝓡 3) (φ a) (φ (η 1)) ≤
      ENNReal.ofReal (2 * |k| / √Q) := by
    have := h.riemannianEDist_le_of_speed_le (b := 2 * |k| / √Q) (η := η) (by positivity) (by fun_prop)
      hηd hmem fun t ht => ?_
    · simpa [η] using this
    · refine (h.pullback_bounds hε (hmem t ht) _).2.trans ?_
      rw [real_inner_self_eq_norm_sq, hn, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _), div_pow, Real.sq_sqrt hQ.le]
      have hp : 0 < Real.exp (t * k) * ‖a‖ := mul_pos (Real.exp_pos _) (norm_pos_iff.2 ha)
      rw [show 3 / (Q * (Real.exp (t * k) * ‖a‖) ^ 2) * (Real.exp (t * k) * |k| * ‖a‖) ^ 2 =
        3 * |k| ^ 2 / Q by field_simp]
      gcongr
      nlinarith [sq_nonneg |k|]
  have h2 := h.riemannianEDist_le_of_norm_eq hε (a := η 1) (b := b)
    (smul_ne_zero (Real.exp_pos _).ne' ha) hbn.symm (by rw [hbn]; exact hLb)
  refine Manifold.riemannianEDist_triangle.trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Ball

variable {M : Type*} [MetricSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {ε Q : ℝ} {φ : Space 3 → M}
  (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))

include hd in
/-- A curve of the shell whose image has speed at most `b` for unit time bounds the distance of
the images of its ends by `b`. -/
theorem IsNeck.dist_le_of_speed_le (h : IsNeck g ε Q φ) {η η' : ℝ → Space 3} {b : ℝ} (hb : 0 ≤ b)
    (hη : ContDiff ℝ 1 η) (hη' : ∀ t, HasDerivAt η (η' t) t)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ shell 3 ε⁻¹)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, pullback g φ (η t) (η' t) (η' t) ≤ b ^ 2) :
    dist (φ (η 0)) (φ (η 1)) ≤ b := by
  rw [← ENNReal.ofReal_le_ofReal_iff hb, ← hd]
  exact h.riemannianEDist_le_of_speed_le hb hη hη' hmem hspeed

include hd in
/-- **Spheres of a neck are short.** Points of the same radius in the shell are at distance at most
`8/√Q`. -/
theorem IsNeck.dist_le_of_norm_eq (h : IsNeck g ε Q φ) (hε : ε ≤ 1) {a b : Space 3}
    (ha : a ≠ 0) (hab : ‖b‖ = ‖a‖) (hL : |Real.log ‖a‖| + 1 < ε⁻¹) :
    dist (φ a) (φ b) ≤ 8 / √Q := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← hd]
  exact h.riemannianEDist_le_of_norm_eq hε ha hab hL

include hd in
/-- **Distances are at most axial.** -/
theorem IsNeck.dist_le_abs_log_add (h : IsNeck g ε Q φ) (hε : ε ≤ 1) {a b : Space 3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hLa : |Real.log ‖a‖| + 1 < ε⁻¹) (hLb : |Real.log ‖b‖| + 1 < ε⁻¹) :
    dist (φ a) (φ b) ≤ (2 * |Real.log ‖b‖ - Real.log ‖a‖| + 8) / √Q := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← hd]
  exact h.riemannianEDist_le_abs_log_add hε ha hb hLa hLb

include hd in
/-- Points at distance less than `L/√Q` from a point of a neck lie in it, within axial distance `L`,
if the neck goes that far. -/
theorem IsNeck.exists_abs_log_le_of_dist_lt (h : IsNeck g ε Q φ) (hε : ε ≤ 1) {a : Space 3}
    (ha : a ≠ 0) {L : ℝ} (hL : |Real.log ‖a‖| + L < ε⁻¹) {z : M} (hz : dist (φ a) z < L / √Q) :
    ∃ b ∈ shell 3 ε⁻¹, φ b = z ∧ |Real.log ‖b‖ - Real.log ‖a‖| ≤ L := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  refine h.exists_abs_log_le_of_mem_ball hε ha hL ?_
  show Manifold.riemannianEDist (𝓡 3) (φ a) z < ENNReal.ofReal (L / √Q)
  rw [hd]
  exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hz)).2 hz

include hd in
/-- **The axial coordinate is Lipschitz.** Points close to a neck lie in it, and their axial
coordinates differ at most by `√Q` times the distance. -/
theorem IsNeck.exists_eq_of_dist_lt (h : IsNeck g ε Q φ) (hε : ε ≤ 1) {a : Space 3} (ha : a ≠ 0)
    {z : M} (hz : |Real.log ‖a‖| + √Q * dist (φ a) z < ε⁻¹) :
    ∃ b ∈ shell 3 ε⁻¹, φ b = z ∧ |Real.log ‖b‖ - Real.log ‖a‖| ≤ √Q * dist (φ a) z := by
  have hQ := Real.sqrt_pos.2 h.scale_pos
  have key : ∀ L, √Q * dist (φ a) z < L → |Real.log ‖a‖| + L < ε⁻¹ →
      ∃ b ∈ shell 3 ε⁻¹, φ b = z ∧ |Real.log ‖b‖ - Real.log ‖a‖| ≤ L := fun L h1 h2 =>
    h.exists_abs_log_le_of_dist_lt hd hε ha h2 (by rwa [lt_div_iff₀' hQ])
  set D := √Q * dist (φ a) z with hD
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, |Real.log ‖a‖| + (D + δ) < ε⁻¹ :=
    ⟨(ε⁻¹ - |Real.log ‖a‖| - D) / 2, by linarith, by linarith⟩
  obtain ⟨b, hb, hbz, -⟩ := key _ (by linarith) hδ'
  refine ⟨b, hb, hbz, le_of_forall_pos_le_add fun r hr => ?_⟩
  obtain ⟨b', hb', hbz', hle⟩ := key (D + min δ r) (by linarith [lt_min hδ hr])
    (by linarith [min_le_left δ r])
  rw [h.injOn hb hb' (hbz.trans hbz'.symm)]
  linarith [min_le_right δ r]

include hd in
/-- A curve that moves at most at unit speed near the middle of a neck has a continuous axial
coordinate, `√Q`-Lipschitz. -/
theorem IsNeck.exists_axial (h : IsNeck g ε Q φ) (hε : ε ≤ 1) {σ : ℝ → M} {s₀ D : ℝ} {a : Space 3}
    (ha : ‖a‖ = 1) (hσ : ∀ s ∈ Icc (s₀ - D / √Q) (s₀ + D / √Q),
      ∀ s' ∈ Icc (s₀ - D / √Q) (s₀ + D / √Q), dist (σ s) (σ s') = |s - s'|)
    (hs₀ : σ s₀ = φ a) (hD : 3 * D + 1 < ε⁻¹) :
    ∃ c : ℝ → Space 3, Real.log ‖c s₀‖ = 0 ∧ ∀ s ∈ Icc (s₀ - D / √Q) (s₀ + D / √Q),
      c s ∈ shell 3 ε⁻¹ ∧ φ (c s) = σ s ∧ |Real.log ‖c s‖| + 1 < ε⁻¹ ∧
      ∀ s' ∈ Icc (s₀ - D / √Q) (s₀ + D / √Q),
        |Real.log ‖c s‖ - Real.log ‖c s'‖| ≤ √Q * |s - s'| := by
  set W := Icc (s₀ - D / √Q) (s₀ + D / √Q)
  have hQ := Real.sqrt_pos.2 h.scale_pos
  have hεi : 0 < ε⁻¹ := inv_pos.2 h.quality_pos
  have hε1 : 1 ≤ ε⁻¹ := (one_le_inv₀ h.quality_pos).2 hε
  have haU : a ∈ shell 3 ε⁻¹ := mem_shell_of_norm_eq_one hεi ha
  have hWD : ∀ s ∈ W, √Q * |s - s₀| ≤ D := fun s hs => by
    rw [← le_div_iff₀' hQ]
    exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have key : ∀ s ∈ W, ∃ b ∈ shell 3 ε⁻¹, φ b = σ s ∧ |Real.log ‖b‖| ≤ D := fun s hs => by
    have hs₀W : s₀ ∈ W := ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
    have hd' : √Q * dist (φ a) (σ s) ≤ D := by
      rw [← hs₀, hσ s₀ hs₀W s hs, abs_sub_comm]
      exact hWD s hs
    obtain ⟨b, hb, hbz, hle⟩ := h.exists_eq_of_dist_lt hd hε
      (norm_pos_iff.1 (ha ▸ one_pos)) (z := σ s) (by
        rw [ha, Real.log_one, abs_zero, zero_add]
        linarith [mul_nonneg hQ.le (dist_nonneg (x := φ a) (y := σ s))])
    rw [ha, Real.log_one, sub_zero] at hle
    exact ⟨b, hb, hbz, hle.trans hd'⟩
  refine ⟨fun s => invFunOn φ (shell 3 ε⁻¹) (σ s), ?_, fun s hs => ?_⟩
  · simp only [hs₀, h.injOn.leftInvOn_invFunOn haU, ha, Real.log_one]
  obtain ⟨b, hb, hbz, hle⟩ := key s hs
  have hbs : invFunOn φ (shell 3 ε⁻¹) (σ s) = b := by
    rw [← hbz]; exact h.injOn.leftInvOn_invFunOn hb
  simp only [hbs]
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hle
  refine ⟨hb, hbz, by linarith, fun s' hs' => ?_⟩
  have h2 : √Q * |s - s'| ≤ 2 * D := by
    have := abs_sub_le s s₀ s'
    have h3 := hWD s' hs'
    rw [abs_sub_comm s' s₀] at h3
    nlinarith [hWD s hs]
  obtain ⟨b', hb', hbz', hle'⟩ := h.exists_eq_of_dist_lt hd hε (ne_zero_of_mem_shell hb)
    (z := σ s') (by rw [hbz, hσ s hs s' hs']; linarith)
  rw [hbz, hσ s hs s' hs'] at hle'
  rw [show invFunOn φ (shell 3 ε⁻¹) (σ s') = b' by
    rw [← hbz']; exact h.injOn.leftInvOn_invFunOn hb', abs_sub_comm]
  exact hle'

include hd in
/-- **Minimal segments cross necks.** A minimal segment through a point of the middle sphere, that
goes on for `D/√Q` in both directions, `D ≥ 18`, meets every sphere of axial coordinate at most
`(D - 8)/2` within that time. -/
theorem IsNeck.exists_crossing (h : IsNeck g ε Q φ) (hε : ε ≤ 1) {σ : ℝ → M} {s₀ D : ℝ}
    {a : Space 3} (ha : ‖a‖ = 1) (hσ : ∀ s ∈ Icc (s₀ - D / √Q) (s₀ + D / √Q),
      ∀ s' ∈ Icc (s₀ - D / √Q) (s₀ + D / √Q), dist (σ s) (σ s') = |s - s'|)
    (hs₀ : σ s₀ = φ a) (hD : 3 * D + 1 < ε⁻¹) (hD18 : 18 ≤ D) {v : ℝ} (hv : 2 * |v| + 8 ≤ D) :
    ∃ s ∈ Icc (s₀ - D / √Q) (s₀ + D / √Q),
      ∃ b ∈ shell 3 ε⁻¹, φ b = σ s ∧ Real.log ‖b‖ = v := by
  obtain ⟨c, hc0, hc⟩ := h.exists_axial hd hε ha hσ hs₀ hD
  set W := Icc (s₀ - D / √Q) (s₀ + D / √Q) with hW
  have hQ := Real.sqrt_pos.2 h.scale_pos
  set p := D / √Q
  have hp : √Q * p = D := mul_div_cancel₀ _ hQ.ne'
  have hp0 : 0 < p := div_pos (by linarith) hQ
  set α : ℝ → ℝ := fun s => Real.log ‖c s‖
  have hlow : ∀ s ∈ W, ∀ s' ∈ W, √Q * |s - s'| ≤ 2 * |α s' - α s| + 8 := fun s hs s' hs' => by
    have := h.dist_le_abs_log_add hd hε (ne_zero_of_mem_shell (hc s hs).1)
      (ne_zero_of_mem_shell (hc s' hs').1) (hc s hs).2.2.1 (hc s' hs').2.2.1
    rw [(hc s hs).2.1, (hc s' hs').2.1, hσ s hs s' hs', le_div_iff₀' hQ] at this
    exact this
  have hcont : ContinuousOn α W := by
    refine (LipschitzOnWith.of_dist_le_mul (K := (√Q).toNNReal) fun s hs s' hs' => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hQ.le]
    exact (hc s hs).2.2.2 s' hs'
  have hlW : s₀ - p ∈ W := ⟨le_rfl, by linarith⟩
  have hrW : s₀ + p ∈ W := ⟨by linarith, le_rfl⟩
  have hmW : s₀ ∈ W := ⟨by linarith, by linarith⟩
  have hbig : ∀ s, s = s₀ - p ∨ s = s₀ + p → (D - 8) / 2 ≤ |α s| := fun s hs => by
    have := hlow s₀ hmW s (by rcases hs with rfl | rfl <;> assumption)
    have habs : |s₀ - s| = p := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos hp0]
    rw [habs, hp, show α s₀ = 0 from hc0, sub_zero] at this
    linarith
  -- the two ends are on opposite sides
  have hsign : α (s₀ - p) * α (s₀ + p) < 0 := by
    by_contra hc'
    obtain ⟨w, hw, hwl, hwr⟩ : ∃ w : ℝ, |w| = 5 ∧
        w ∈ uIcc (α s₀) (α (s₀ - p)) ∧ w ∈ uIcc (α s₀) (α (s₀ + p)) := by
      have hl := hbig _ (.inl rfl)
      have hr := hbig _ (.inr rfl)
      rw [show α s₀ = 0 from hc0]
      rcases le_total 0 (α (s₀ - p)) with h1 | h1
      · have h2 : 0 ≤ α (s₀ + p) := by
          by_contra h2
          rw [abs_of_nonneg h1] at hl
          exact hc' (mul_neg_of_pos_of_neg (by linarith) (not_le.1 h2))
        rw [abs_of_nonneg h1] at hl
        rw [abs_of_nonneg h2] at hr
        exact ⟨5, by norm_num, by rw [uIcc_of_le h1]; exact ⟨by norm_num, by linarith⟩,
          by rw [uIcc_of_le h2]; exact ⟨by norm_num, by linarith⟩⟩
      · have h2 : α (s₀ + p) ≤ 0 := by
          by_contra h2
          rw [abs_of_nonpos h1] at hl
          exact hc' (mul_neg_of_neg_of_pos (by linarith) (not_le.1 h2))
        rw [abs_of_nonpos h1] at hl
        rw [abs_of_nonpos h2] at hr
        exact ⟨-5, by norm_num, by rw [uIcc_of_ge h1]; exact ⟨by linarith, by norm_num⟩,
          by rw [uIcc_of_ge h2]; exact ⟨by linarith, by norm_num⟩⟩
    have hsubl : uIcc s₀ (s₀ - p) ⊆ W := by
      rw [uIcc_of_ge (by linarith), hW]; exact Icc_subset_Icc le_rfl (by linarith)
    have hsubr : uIcc s₀ (s₀ + p) ⊆ W := by
      rw [uIcc_of_le (by linarith), hW]; exact Icc_subset_Icc (by linarith) le_rfl
    obtain ⟨s, hs, hsw⟩ := intermediate_value_uIcc (hcont.mono hsubl) hwl
    obtain ⟨s', hs', hsw'⟩ := intermediate_value_uIcc (hcont.mono hsubr) hwr
    have h1 := (hc s (hsubl hs)).2.2.2 s₀ hmW
    have h2 := (hc s' (hsubr hs')).2.2.2 s₀ hmW
    change |α s - α s₀| ≤ _ at h1
    change |α s' - α s₀| ≤ _ at h2
    rw [show α s₀ = 0 from hc0, sub_zero] at h1 h2
    rw [hsw, hw] at h1
    rw [hsw', hw] at h2
    have h3 := hlow s (hsubl hs) s' (hsubr hs')
    rw [hsw, hsw', sub_self, abs_zero] at h3
    rw [uIcc_of_ge (by linarith), mem_Icc] at hs
    rw [uIcc_of_le (by linarith), mem_Icc] at hs'
    rw [abs_of_nonpos (by linarith : s - s₀ ≤ 0)] at h1
    rw [abs_of_nonneg (by linarith : 0 ≤ s' - s₀)] at h2
    rw [abs_of_nonpos (by linarith : s - s' ≤ 0)] at h3
    linarith
  have hmem : v ∈ uIcc (α (s₀ - p)) (α (s₀ + p)) := by
    have hl := hbig _ (.inl rfl)
    have hr := hbig _ (.inr rfl)
    obtain ⟨h3, h4⟩ := abs_le.1 (show |v| ≤ (D - 8) / 2 by linarith)
    rcases mul_neg_iff.1 hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1] at hl
      rw [abs_of_neg h2] at hr
      rw [uIcc_of_ge (by linarith)]
      exact ⟨by linarith, by linarith⟩
    · rw [abs_of_neg h1] at hl
      rw [abs_of_pos h2] at hr
      rw [uIcc_of_le (by linarith)]
      exact ⟨by linarith, by linarith⟩
  have huIcc : uIcc (s₀ - p) (s₀ + p) = W := uIcc_of_le (by linarith)
  obtain ⟨s, hs, hsv⟩ := intermediate_value_uIcc (by rw [huIcc]; exact hcont) hmem
  rw [huIcc] at hs
  exact ⟨s, hs, c s, (hc s hs).1, (hc s hs).2.1, hsv⟩

include hd in
/-- **The spine of a neck.** A point within `d` of a point of a minimal segment at the middle of a
neck is within `16/√Q` of the point of the segment at the same distance from any point of the
segment before the neck. -/
theorem IsNeck.dist_segment_le (h : IsNeck g ε Q φ) (hε : ε ≤ 1) {σ : ℝ → M} {l r s₀ D : ℝ}
    {a : Space 3} (ha : ‖a‖ = 1) (hσ : ∀ s ∈ Icc l r, ∀ s' ∈ Icc l r, dist (σ s) (σ s') = |s - s'|)
    (hs₀ : σ s₀ = φ a) (hD : 3 * D + 1 < ε⁻¹) (hD18 : 18 ≤ D) (hl : l ≤ s₀ - (D + 8) / √Q)
    (hr : s₀ + (D + 8) / √Q ≤ r) {z : M} (hz : 2 * √Q * dist (σ s₀) z + 8 ≤ D) :
    dist z (σ (l + dist (σ l) z)) ≤ 16 / √Q := by
  have hQ := Real.sqrt_pos.2 h.scale_pos
  have hW : Icc (s₀ - D / √Q) (s₀ + D / √Q) ⊆ Icc l r := by
    have : D / √Q ≤ (D + 8) / √Q := by gcongr; linarith
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hεi : 0 < ε⁻¹ := inv_pos.2 h.quality_pos
  obtain ⟨b, hb, hbz, hbl⟩ := h.exists_eq_of_dist_lt hd hε (norm_pos_iff.1 (ha ▸ one_pos)) (z := z)
    (by
      rw [ha, Real.log_one, abs_zero, zero_add, ← hs₀]
      nlinarith [mul_nonneg hQ.le (dist_nonneg (x := σ s₀) (y := z))])
  rw [ha, Real.log_one, sub_zero, ← hs₀] at hbl
  obtain ⟨s, hs, c, hc, hcs, hcv⟩ := h.exists_crossing hd hε ha
    (fun s hs s' hs' => hσ s (hW hs) s' (hW hs')) hs₀ hD hD18 (v := Real.log ‖b‖) (by linarith)
  have hcb : ‖b‖ = ‖c‖ := by
    rw [← Real.exp_log (norm_pos_iff.2 (ne_zero_of_mem_shell hb)), ← hcv,
      Real.exp_log (norm_pos_iff.2 (ne_zero_of_mem_shell hc))]
  have hzs : dist (σ s) z ≤ 8 / √Q := by
    rw [← hcs, ← hbz]
    exact h.dist_le_of_norm_eq hd hε (ne_zero_of_mem_shell hc) hcb (by rw [hcv]; linarith)
  have hls : dist (σ l) (σ s) = s - l := by
    rw [hσ l ⟨le_rfl, (hW hs).1.trans (hW hs).2⟩ s (hW hs),
      abs_of_nonpos (by linarith [(hW hs).1] : l - s ≤ 0)]
    ring
  have h1 := dist_triangle (σ l) (σ s) z
  have h2 := dist_triangle (σ l) z (σ s)
  rw [dist_comm z (σ s)] at h2
  have hs1 := hs.1
  have hs2 := hs.2
  have h16 : (16 : ℝ) / √Q = 8 / √Q + 8 / √Q := by ring
  have hsr : s + 8 / √Q ≤ r := by
    have : (D + 8) / √Q = D / √Q + 8 / √Q := by ring
    linarith
  have hm : l + dist (σ l) z ∈ Icc l r :=
    ⟨le_add_of_nonneg_right dist_nonneg, by linarith⟩
  have h3 : dist (σ s) (σ (l + dist (σ l) z)) ≤ 8 / √Q := by
    rw [hσ s (hW hs) _ hm]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  calc dist z (σ (l + dist (σ l) z))
      ≤ dist (σ s) z + dist (σ s) (σ (l + dist (σ l) z)) := dist_triangle_left _ _ _
    _ ≤ 16 / √Q := by linarith

end Riemannian.Surgery
