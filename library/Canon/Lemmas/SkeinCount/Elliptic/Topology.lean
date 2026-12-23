/-
The topology of the family of an elliptic crossing.
-/
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SkeinCount.Elliptic.Family
import Canon.Lemmas.SkeinCount.Hyperbolic.Topology

/-!
# The topology of the family of an elliptic crossing

Near the disc with a node at its centre the annuli are close to it off the node: they are graphs
over rings which fill the disc without its centre.

## Main result

* `SkeinsOnBranes.Elliptic.hasCurveTopology_curve`: the statement.
-/

noncomputable section

open Set Filter Topology Module AlgebraicTopology
open Canon.Models.CayleyDisc Canon.Models.Annulus
open BorderedRiemannSurface.Ring
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Elliptic

/-! ### The Euler characteristics -/

theorem eulerCharacteristic_ann : eulerCharacteristic Ann = 0 := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have h : IsHomologyFinite unitInterval 1 := isHomologyFinite_of_contractibleSpace
  exact (eulerCharacteristic_eq_of_homotopyEquiv ((AddCircle.homeomorphCircle one_ne_zero).prodCongr
    (Homeomorph.refl unitInterval)).toHomotopyEquiv).trans
      (Manifold.eulerCharacteristic_circle_prod_eq_zero h).2

theorem smoothedEuler_annulus (r : ℝ) : (annulus r).smoothedEuler = 0 := by
  show eulerCharacteristic Ann - _ = (0 : ℤ)
  rw [eulerCharacteristic_ann]
  rfl

theorem smoothedEuler_smoothed (g : ℝ) : (smoothed g).smoothedEuler = 0 := by
  unfold smoothed
  split_ifs
  · show eulerCharacteristic Surface - ∑ q ∈ {s(Disc.middle, Disc.middle)}, _ = (0 : ℤ)
    rw [Hyperbolic.isHomologyFinite_surface.2, Finset.sum_singleton, if_neg]
    · rfl
    · exact fun h => h.1 rfl
  · exact smoothedEuler_annulus _

/-! ### The discs and the annuli -/

/-- The discs have the curve topology. -/
theorem hasCurveTopology_disc :
    HasCurveTopology fun t => disc t ∅ (isNodeSet_empty _) :=
  hasCurveTopology_withMap (disc 0 ∅ (isNodeSet_empty _))
    (fun t => (disc t ∅ (isNodeSet_empty _)).contMDiff_toFun)
    (continuous_tangentMap_comp contDiff_discMap Disc.contMDiff_val)

theorem contDiffAt_width {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ ∞ width r := by
  have h : 0 < 1 + 16 * r ^ 2 := by positivity
  exact ((contDiffAt_id.div ((contDiffAt_const.add (contDiffAt_const.mul
    (contDiffAt_id.pow 2))).sqrt h.ne') (Real.sqrt_pos.2 h).ne').log (radius_pos hr).ne').neg

/-- The annuli in terms of one map of the annulus to the plane. -/
theorem toPlane_eq (l : ℝ) (p : Ann) :
    toPlane l p = Real.exp ((l - 1) * Real.log ‖toPlane 1 p‖) • toPlane 1 p := by
  rw [norm_toPlane, Real.log_exp, toPlane, toPlane, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

/-- The annuli have the curve topology. -/
theorem hasCurveTopology_annulus {Q : Type*} [TopologicalSpace Q] {r : Q → ℝ} (hr : Continuous r)
    (h0 : ∀ q, 0 < r q) : HasCurveTopology fun q => annulus (r q) := by
  refine hasCurveTopology_withMap (annulus 1) (fun q => (annulus (r q)).contMDiff_toFun) ?_
  let O : Set (ℝ × ℂ) := {q | 0 < q.1 ∧ q.2 ≠ 0}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_ne_fun continuous_snd continuous_const)
  let Φ : ℝ × ℂ → Fin 3 → ℂ := fun q =>
    ringMap q.1 (Real.exp ((width q.1 - 1) * Real.log ‖q.2‖) • q.2)
  have hΦ : ContDiffOn ℝ ∞ Φ O := fun q hq => by
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => Real.exp ((width q.1 - 1) * Real.log ‖q.2‖) • q.2)
        q :=
      ((((contDiffAt_width hq.1).comp q contDiffAt_fst).sub contDiffAt_const).mul
        ((contDiffAt_snd.norm ℝ hq.2).log (norm_ne_zero_iff.2 hq.2))).exp.smul contDiffAt_snd
    exact ((contDiffAt_ringMap (q := (q.1, _)) (smul_ne_zero (Real.exp_pos _).ne' hq.2)).comp q
      (contDiffAt_fst.prodMk h1)).contDiffWithinAt
  have h1 := continuousOn_tangentMap_comp hO hΦ (contMDiff_toPlane 1)
  have h2 : Continuous fun p : Q × TangentBundle (𝓡∂ 2) Ann => (r p.1, p.2) :=
    (hr.comp continuous_fst).prodMk continuous_snd
  refine (h1.comp_continuous h2 fun p => ⟨h0 p.1, toPlane_ne_zero 1 _⟩).congr fun p => ?_
  exact congrArg (fun f : Ann → Fin 3 → ℂ => tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) f p.2)
    (funext fun x => congrArg (ringMap (r p.1)) (toPlane_eq _ x).symm)

/-! ### The limit -/

theorem ringMap_zero {v : ℂ} : ringMap 0 v = discMap 0 v := by
  simp [ringMap, ringFactor, discMap]

/-- Near the centre the annuli are small. -/
theorem norm_ringMap_le (r : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ‖ringMap r (Disc.shrink w)‖ ≤ ‖w‖ + r ^ 2 / ‖w‖ := by
  have hc : 1 ≤ ‖(Real.sqrt (1 - square (ringMap r (Disc.shrink w))))⁻¹‖ := by
    have h1 : square (ringMap r (Disc.shrink w)) < 1 := by
      rw [ringMap, square_graph]
      linarith [Disc.normSq_shrink_lt w]
    have h2 := isSquare_square.nonneg (ringMap r (Disc.shrink w))
    rw [norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (one_le_inv₀ (Real.sqrt_pos.2 (by linarith))).2 (Real.sqrt_le_one.2 (by linarith))
  have hn : ‖(r : ℂ) ^ 2 / w‖ = r ^ 2 / ‖w‖ := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h := expand_ringMap r hw
  have h0 : 0 ≤ ‖w‖ + r ^ 2 / ‖w‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg h0).2 fun k => ?_
  have hk := congrArg norm (congrFun h k)
  fin_cases k
  · refine (le_mul_of_one_le_left (norm_nonneg _) hc).trans ?_
    refine (norm_smul _ _).symm.trans_le (hk.trans_le ((norm_add_le _ _).trans_eq ?_))
    rw [hn]
  · refine (le_mul_of_one_le_left (norm_nonneg _) hc).trans ?_
    refine (norm_smul _ _).symm.trans_le (hk.trans_le ((norm_mul _ _).trans_le ?_))
    rw [norm_neg, Complex.norm_I, one_mul]
    exact (norm_sub_le _ _).trans_eq (by rw [hn])
  · exact hk.trans_le (norm_zero.trans_le h0)

/-- The map from the disc without a neighbourhood of its centre to the annulus preserves the
orientation. -/
theorem preservesAt_ofPlane {l : ℝ} (hl : 0 < l) {φ : Surface → Ann} {p : Surface}
    (hφ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ p) (h : ∀ᶠ q in 𝓝 p, toPlane l (φ q) = val q) :
    Disc.orientation.PreservesAt (SkeinCount.BorderedRiemannSurface.orientation Ann) φ p := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) φ p
  obtain ⟨ε, hε, hT⟩ := mfderiv_toPlane l (φ p)
  have h1 (v : EuclideanSpace ℝ (Fin 2)) :
      (ε : ℂ) * toPlane l (φ p) * (l * D v 0 - 2 * Real.pi * D v 1 * Complex.I) =
        Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v := by
    have e := ((((contMDiff_toPlane l).mdifferentiable (by simp)) (φ p)).hasMFDerivAt.comp p
      hφ.hasMFDerivAt).mfderiv
    rw [← Disc.mfderiv_val, ← hT (D v)]
    have e' := (Filter.EventuallyEq.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℂ)) h)
    exact (DFunLike.congr_fun e v).symm.trans (DFunLike.congr_fun e' v)
  have hs := Disc.scale_ne_zero p
  have hε0 : (ε : ℂ) * toPlane l (φ p) ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (toPlane_ne_zero l _)
    rintro rfl
    norm_num at hε
  let k : ℂ := Disc.scale (Disc.index p) (val p) / (ε * toPlane l (φ p))
  have hk : k ≠ 0 := div_ne_zero hs hε0
  have h2 (v : EuclideanSpace ℝ (Fin 2)) :
      Disc.planeEquiv (D v) = stretch l (k * Disc.planeEquiv v) := by
    have h3 : k * Disc.planeEquiv v = l * D v 0 - 2 * Real.pi * D v 1 * Complex.I := by
      refine mul_left_cancel₀ hε0 (Eq.trans ?_ (h1 v).symm)
      rw [← mul_assoc, mul_div_cancel₀ _ hε0]
    have hpi := Real.pi_ne_zero
    rw [h3, stretch_apply, Disc.planeEquiv_apply, planeCoord_apply]
    apply Complex.ext
    · simp
    · simp
      field_simp
  have hdet : 0 < LinearMap.det D.toLinearMap := by
    rw [← LinearMap.det_conj D.toLinearMap Disc.planeEquiv.toLinearEquiv]
    have h3 : (Disc.planeEquiv.toLinearEquiv.toLinearMap ∘ₗ D.toLinearMap ∘ₗ
        Disc.planeEquiv.toLinearEquiv.symm.toLinearMap : ℂ →ₗ[ℝ] ℂ) =
          (stretch l : ℂ →ₗ[ℝ] ℂ) ∘ₗ
            ((k • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :=
      LinearMap.ext fun z => (h2 _).trans
        (congrArg (fun z => stretch l (k * z)) (Disc.planeEquiv.apply_symm_apply z))
    have h4 : LinearMap.det (stretch l : ℂ →ₗ[ℝ] ℂ) = (2 * Real.pi * l)⁻¹ := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, stretch_apply, Complex.coe_basisOneI_repr]
      ring
    rw [h3, LinearMap.det_comp, h4, Disc.det_mul_complex]
    have := Real.pi_pos
    exact mul_pos (by positivity) (Complex.normSq_pos.2 (by simpa using hk))
  let A := LinearMap.equivOfDetNeZero D.toLinearMap hdet.ne'
  refine ⟨A, fun _ => rfl, ?_⟩
  exact (Manifold.Orientation.reindex_finCongr_self A.finrank_eq _).trans
    ((_root_.Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)).2 hdet)

/-- In the chart the annulus is outside the circle of radius `r`. -/
theorem le_norm_swell {r : ℝ} (hr : 0 < r) {v : ℂ} (hv : v ∈ ring (width r))
    (h : Complex.normSq v < 1 / 16) : r ≤ ‖Disc.swell v‖ := by
  have h1 := hv.1
  rw [exp_neg_width hr, ← sq_le_sq₀ (radius_pos hr).le (norm_nonneg _), radius_sq, Complex.sq_norm,
    div_le_iff₀ (by positivity)] at h1
  rw [← sq_le_sq₀ hr.le (norm_nonneg _), Complex.sq_norm, Disc.normSq_swell h,
    le_div_iff₀ (by linarith)]
  linarith

/-- Off the centre the annuli are close to the disc, with their derivatives. -/
theorem eventually_ring {K : Set (TangentBundle (𝓡∂ 2) Surface)}
    {O : Set (TangentBundle 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ))} (hK : IsCompact K) (hO : IsOpen O)
    (h : tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun p => discMap 0 (val p)) '' K ⊆ O) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ v ∈ K, δ ≤ ‖val v.proj‖ →
      tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun p => ringMap r (val p)) v ∈ O := by
  have hq : Continuous fun v : TangentBundle (𝓡∂ 2) Surface => val v.proj :=
    Disc.contMDiff_val.continuous.comp (FiberBundle.continuous_proj _ _)
  have hK' : IsCompact (K ∩ {v | δ ≤ ‖val v.proj‖}) :=
    hK.inter_right (isClosed_le continuous_const hq.norm)
  refine (hK'.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun r v =>
    tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun p => ringMap r (val p)) v ∈ O) ?_).mono
      fun r hr v hv hv' => hr v ⟨hv, hv'⟩
  rintro v ⟨hv, hv'⟩
  have h1 : IsOpen {q : ℝ × ℂ | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have h2 := (continuousOn_tangentMap_comp h1 (fun q hq => (contDiffAt_ringMap hq).contDiffWithinAt)
    Disc.contMDiff_val).continuousAt (x := ((0 : ℝ), v)) ((h1.preimage
      (continuous_fst.prodMk (hq.comp continuous_snd))).mem_nhds
        (norm_pos_iff.1 (hδ.trans_le hv')))
  refine h2.preimage_mem_nhds (hO.mem_nhds ?_)
  simp only [ringMap_zero]
  exact h ⟨v, hv, rfl⟩

/-- **The annuli are close to the disc with a node at its centre** off the node. -/
theorem eventually_annulus {U : Set (Fin 3 → ℂ)} (hU : IsOpen U) (h0 : 0 ∈ U) {k : ℕ}
    {K : Fin k → Set (TangentBundle (𝓡∂ 2) Surface)}
    {O : Fin k → Set (TangentBundle 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ))}
    (hK : ∀ i, IsCompact (K i) ∧ IsOpen (O i) ∧
      tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun p => discMap 0 (val p)) '' K i ⊆ O i) :
    ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r →
      (disc 0 {s(Disc.middle, Disc.middle)} isNodeSet_middle).IsClose (annulus r) U K O := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU _ h0
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ v : ℂ, ‖v‖ ≤ δ →
      discMap 0 v ∈ U ∧ Complex.normSq v < 1 / 16 ∧ 2 * ‖Disc.swell v‖ < ε := by
    have h2 : ContinuousAt (discMap 0) 0 :=
      (contDiff_discMap.continuous.comp (Continuous.prodMk_right 0)).continuousAt
    have h3 : Complex.normSq 0 < 1 / 16 := by simp
    have h4 : discMap 0 0 ∈ U := by
      rw [← Disc.val_middle, discMap_zero_middle]
      exact h0
    have h5 : ∀ᶠ v in 𝓝 (0 : ℂ),
        discMap 0 v ∈ U ∧ Complex.normSq v < 1 / 16 ∧ 2 * ‖Disc.swell v‖ < ε := by
      refine (h2.eventually (hU.mem_nhds h4)).and
        ((Disc.contDiff_normSq.continuous.continuousAt.eventually_lt_const h3).and
          ((continuousAt_const.mul (Disc.contDiffAt_swell h3).continuousAt.norm).eventually_lt_const
            ?_))
      simpa [Disc.swell] using hε
    obtain ⟨δ, hδ, h6⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h5
    exact ⟨δ, hδ, fun v hv => h6 (mem_closedBall_zero_iff.2 hv)⟩
  filter_upwards [eventually_all.2 fun i => eventually_ring (hK i).1 (hK i).2.1 (hK i).2.2 hδ,
    eventually_lt_nhds hδ] with r hr1 hr2 hr
  have hl := width_pos hr
  have hrδ : Real.exp (-width r) < δ := by
    rw [exp_neg_width hr]
    exact (div_le_self hr.le (Real.one_le_sqrt.2 (by linarith [sq_nonneg r]))).trans_lt hr2
  let ψ : Surface → Ann := fun p => ofPlane (width r) (val p)
  let V : Set Surface := {p | δ < ‖val p‖}
  have hV : IsOpen V := isOpen_lt continuous_const Disc.contMDiff_val.continuous.norm
  have hring {p : Surface} (hp : p ∈ V) : val p ∈ ring (width r) :=
    ⟨(hrδ.trans hp).le, norm_val_le p⟩
  have hψ {p : Surface} (hp : p ∈ V) : toPlane (width r) (ψ p) = val p :=
    toPlane_ofPlane hl (hring hp)
  have hs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ V :=
    (contMDiffOn_ofPlane hl).comp Disc.contMDiff_val.contMDiffOn fun p hp => hring hp
  refine ⟨V, ψ, hV, fun p hp => ?_, hs, fun p hp q hq h => ?_, fun p hp => ⟨?_, ?_⟩,
    fun i v hv hvV => ?_, ?_⟩
  · by_contra hp'
    exact hp (h1 _ (not_lt.1 hp')).1
  · exact val_injective (by rw [← hψ hp, ← hψ hq, h])
  · exact preservesAt_ofPlane hl ((hs.contMDiffAt (hV.mem_nhds hp)).mdifferentiableAt (by simp))
      (by filter_upwards [hV.mem_nhds hp] with q hq using hψ hq)
  · show p ∈ (𝓡∂ 2).boundary Surface ↔ ψ p ∈ (𝓡∂ 2).boundary Ann
    rw [BorderedRiemannSurface.Ring.mem_boundary_iff hl, hψ hp,
      Canon.Models.CayleyDisc.mem_boundary_iff, or_iff_right (hrδ.trans hp).ne']
  · rw [tangentMap_congr (g := fun p => ringMap r (val p))]
    · exact hr1 i v hv (le_of_lt hvV)
    · filter_upwards [hV.mem_nhds hvV] with q hq
      exact congrArg (ringMap r) (hψ hq)
  · rintro _ ⟨p, hp, rfl⟩
    have hp1 := toPlane_mem_ring hl p
    obtain ⟨-, h2, h3⟩ := h1 (toPlane (width r) p) (not_lt.1 fun h =>
      hp ⟨⟨_, mem_closedBall_zero_iff.2 hp1.2⟩, h, ofPlane_toPlane hl p⟩)
    have h4 := le_norm_swell hr hp1 h2
    have h5 := hr.trans_le h4
    have h6 := norm_ringMap_le r (norm_pos_iff.1 h5)
    rw [Disc.shrink_swell h2] at h6
    refine hεU (mem_ball_zero_iff.2 (h6.trans_lt (lt_of_le_of_lt ?_ h3)))
    rw [two_mul, add_le_add_iff_left, div_le_iff₀ h5, ← sq]
    exact pow_le_pow_left₀ hr.le h4 2

/-- The disc with a node at its centre is the limit of the annuli. -/
theorem isLimitCurve_smoothed :
    IsLimitCurve (𝓝 ⟨0, self_mem_Ici⟩) (fun g : Ici (0 : ℝ) => smoothed g) (smoothed 0) := by
  rw [smoothed_zero]
  intro U hU hn k K O hK
  have h0 : 0 ∈ U := discMap_zero_middle ▸ hn _ _ (Finset.mem_singleton_self _)
  have h : Tendsto (fun g : Ici (0 : ℝ) => expNegInvGlue g) (𝓝 ⟨0, self_mem_Ici⟩) (𝓝 0) :=
    ((expNegInvGlue.contDiff (n := 0)).continuous.comp continuous_subtype_val).tendsto' _ _
      (expNegInvGlue.zero_of_nonpos le_rfl)
  filter_upwards [h.eventually (eventually_annulus hU h0 hK)] with g hg
  rcases (mem_Ici.1 g.2).eq_or_lt with hg0 | hg0
  · rw [← hg0, smoothed_zero]
    exact NodalMap.isClose_self _ U fun i => (hK i).2.2
  · have h1 := hg (expNegInvGlue.pos_of_pos hg0)
    have h2 : expNegInvGlue g = Real.exp (-1 / (g : ℝ)) := by
      rw [expNegInvGlue, if_neg hg0.not_ge, neg_div, one_div]
    rw [smoothed_of_pos hg0, ← h2]
    exact h1

theorem hasCurveTopology_smoothed : HasCurveTopology fun g : Ici (0 : ℝ) => smoothed g := by
  refine .of_Ioi (fun g => smoothedEuler_smoothed g) isLimitCurve_smoothed ?_
  simp only [fun g : Ioi (0 : ℝ) => smoothed_of_pos (g := inclusion Ioi_subset_Ici_self g) g.2]
  exact hasCurveTopology_annulus (Real.continuous_exp.comp (continuous_const.div
    continuous_subtype_val fun g : Ioi (0 : ℝ) => (mem_Ioi.1 g.2).ne')) fun g => Real.exp_pos _

/-- **The family has the curve topology.** -/
theorem hasCurveTopology_curve : HasCurveTopology curve :=
  hasCurveTopology_disc.sumElim hasCurveTopology_smoothed

end SkeinsOnBranes.Elliptic
