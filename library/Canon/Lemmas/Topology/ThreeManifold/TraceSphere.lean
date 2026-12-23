import Canon.Lemmas.Brouwer.OnePoint
import Canon.Lemmas.Topology.ThreeManifold.TraceHausdorff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# The trace of surgery on a non-empty framed link is not contractible

Every component of a framed link gives a 2-sphere in the trace of surgery: the core disc of its
handle, capped by a disc in the half-space.  The trace collapses onto the one-point
compactification of `ℂ` by forgetting everything outside the open core discs of one handle, and on
that sphere the collapse is homotopic to the identity.

## Main results

* `FramedLink.not_contractibleSpace_trace`: if the link has a component, its trace is not
  contractible.
-/

open Set Topology Filter unitInterval OnePoint

noncomputable section

namespace FramedLink

/-- The stretch of the disc of radius `τ⁻¹` onto the plane, with `∞` outside the disc. -/
def stretch (τ : ℝ) (z : ℂ) : OnePoint ℂ :=
  if τ * ‖z‖ < 1 then ((1 - τ * ‖z‖)⁻¹ • z : ℂ) else ∞

theorem stretch_of_one_le {τ : ℝ} {z : ℂ} (h : 1 ≤ τ * ‖z‖) : stretch τ z = ∞ :=
  if_neg h.not_gt

/-- The stretches form a homotopy of maps of the sphere `OnePoint ℂ`. -/
def stretchHomotopy : C(I × OnePoint ℂ, OnePoint ℂ) where
  toFun p := p.2.elim ∞ (stretch p.1)
  continuous_toFun := by
    have key : ∀ (s : Set ℂ) (R : ℝ), (∀ z ∈ s, ‖z‖ ≤ R) → ∀ (τ : I) (z : ℂ),
        R < ‖z‖ * (1 + R * τ) → stretch τ z ∈ (↑) '' sᶜ ∪ {∞} := by
      intro s R hR τ z hz
      by_cases h : (τ : ℝ) * ‖z‖ < 1
      · refine Or.inl ⟨(1 - (τ : ℝ) * ‖z‖)⁻¹ • z, fun hs => ?_, (if_pos h).symm⟩
        have h1 := hR _ hs
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith)),
          inv_mul_le_iff₀ (by linarith)] at h1
        nlinarith
      · exact Or.inr (if_neg h)
    refine continuous_iff_continuousAt.2 ?_
    rintro ⟨τ, x⟩
    induction x using OnePoint.rec with
    | infty =>
      refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun s hs => ?_
      obtain ⟨R, hR⟩ := hs.2.isBounded.exists_norm_le
      have hnh : ((↑) '' (Metric.closedBall (0 : ℂ) (max R 0))ᶜ ∪ {∞} : Set (OnePoint ℂ)) ∈
          𝓝 (∞ : OnePoint ℂ) :=
        OnePoint.hasBasis_nhds_infty.mem_of_mem
          ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (show _ ∈ 𝓝 ((τ, (∞ : OnePoint ℂ)).2) from hnh)]
      rintro ⟨t, y⟩ (⟨z, hz, rfl⟩ | rfl)
      · have h1 : max R 0 < ‖z‖ := by simpa using hz
        exact key s (max R 0) (fun w hw => (hR w hw).trans (le_max_left _ _)) t z
          (h1.trans_le (le_mul_of_one_le_right (norm_nonneg z)
            (by nlinarith [t.2.1, le_max_right R 0])))
      · exact Or.inr rfl
    | coe z =>
      have he : IsOpenEmbedding (Prod.map (id : I → I) ((↑) : ℂ → OnePoint ℂ)) :=
        IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      refine (he.continuousAt_iff (x := (τ, z))).1 ?_
      change ContinuousAt (fun p : I × ℂ => stretch p.1 p.2) (τ, z)
      by_cases h : (τ : ℝ) * ‖z‖ < 1
      · have hev : ∀ᶠ p : I × ℂ in 𝓝 (τ, z), (p.1 : ℝ) * ‖p.2‖ < 1 :=
          (isOpen_lt (by fun_prop) continuous_const).mem_nhds h
        have hc : ContinuousAt
            (fun p : I × ℂ => (((1 - (p.1 : ℝ) * ‖p.2‖)⁻¹ • p.2 : ℂ) : OnePoint ℂ)) (τ, z) :=
          OnePoint.continuous_coe.continuousAt.comp
            ((ContinuousAt.inv₀ (f := fun p : I × ℂ => 1 - (p.1 : ℝ) * ‖p.2‖) (by fun_prop)
              (sub_ne_zero.2 h.ne')).smul continuousAt_snd)
        exact hc.congr (hev.mono fun p hp => (if_pos hp).symm)
      · have h0 : stretch τ z = ∞ := if_neg h
        rw [ContinuousAt, h0]
        refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun s hs => ?_
        obtain ⟨R, hR⟩ := hs.2.isBounded.exists_norm_le
        have hz : 0 < ‖z‖ := by
          rcases (norm_nonneg z).eq_or_lt with e | e
          · exact absurd (by rw [← e]; simp) h
          · exact e
        have h1 : max R 0 < ‖z‖ * (1 + max R 0 * (τ : ℝ)) := by
          nlinarith [not_lt.1 h, le_max_right R 0]
        have hev : ∀ᶠ p : I × ℂ in 𝓝 (τ, z), max R 0 < ‖p.2‖ * (1 + max R 0 * (p.1 : ℝ)) :=
          (isOpen_lt continuous_const (by fun_prop)).mem_nhds h1
        exact hev.mono fun p hp =>
          key s (max R 0) (fun w hw => (hR w hw).trans (le_max_left _ _)) p.1 p.2 hp

/-- The stretch by `τ = 1`, as a map of the sphere. -/
def stretchOne : C(OnePoint ℂ, OnePoint ℂ) :=
  stretchHomotopy.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))

/-- The stretch by `τ = 1` is homotopic to the identity. -/
theorem homotopic_stretchOne : (ContinuousMap.id (OnePoint ℂ)).Homotopic stretchOne :=
  ⟨{ toContinuousMap := stretchHomotopy
     map_zero_left := fun x => by
       induction x using OnePoint.rec with
       | infty => rfl
       | coe z => simp [stretchHomotopy, stretch]
     map_one_left := fun x => rfl }⟩

variable (L : FramedLink (ℝ × ℝ × ℝ))

open Classical in
/-- The collapse of the pieces of the trace onto the sphere of the `k`-th handle. -/
def pieceCollapse (k : L.ι) : L.TracePieces → OnePoint ℂ
  | .inl _ => ∞
  | .inr ⟨j, w, _⟩ => if j = k then stretch 1 w else ∞

theorem continuous_pieceCollapse (k : L.ι) : Continuous (L.pieceCollapse k) := by
  refine continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun j => ?_⟩
  by_cases h : j = k
  · exact ((map_continuous stretchOne).comp (OnePoint.continuous_coe.comp
      (continuous_subtype_val.comp continuous_fst))).congr fun y => (if_pos h).symm
  · exact continuous_const.congr fun y => (if_neg h).symm

/-- The collapse of the glued pieces onto the sphere of the `k`-th handle. -/
def quotCollapse (k : L.ι) : C(Quot L.TraceGlue, OnePoint ℂ) where
  toFun := Quot.lift (L.pieceCollapse k) (by
    rintro a b ⟨j, ζ, q, rfl, rfl⟩
    simp only [pieceCollapse]
    split_ifs
    · exact stretch_of_one_le (by simp [Circle.norm_coe])
    · rfl)
  continuous_toFun := continuous_quot_lift _ (L.continuous_pieceCollapse k)

/-- The collapse of the trace onto the sphere of the `k`-th handle. -/
def traceCollapse (k : L.ι) : C(L.Trace, OnePoint ℂ) :=
  OnePoint.continuousMapMk (L.quotCollapse k) ∞ <| by
    have := L.t2Space_trace
    have : T2Space (Quot L.TraceGlue) :=
      (OnePoint.isOpenEmbedding_coe (X := Quot L.TraceGlue)).isEmbedding.t2Space
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hK : IsCompact (range fun y : Metric.closedBall (0 : ℂ) 1 × I × I =>
        Quot.mk L.TraceGlue (.inr ⟨k, y⟩)) :=
      isCompact_range (continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk))
    refine tendsto_const_nhds.congr' (eventuallyEq_of_mem
      (hasBasis_coclosedCompact.mem_of_mem ⟨hK.isClosed, hK⟩) fun z hz => ?_)
    induction z using Quot.ind with
    | mk a =>
      rcases a with p | ⟨j, w, q⟩
      · rfl
      · exact (if_neg fun e => hz ⟨(w, q), by subst e; rfl⟩).symm

/-- A point of the plane moved into the unit disc along its ray. -/
def discClamp (n : ℕ) (z : ℂ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨((max 1 ‖z‖) ^ (n + 1))⁻¹ • z, by
    have h1 : (1 : ℝ) ≤ max 1 ‖z‖ := le_max_left _ _
    rw [mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (by positivity)), inv_mul_le_iff₀ (by positivity), mul_one]
    exact (le_max_right 1 ‖z‖).trans (le_self_pow₀ h1 n.succ_ne_zero)⟩

theorem continuous_discClamp (n : ℕ) : Continuous (discClamp n) := by
  refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ ((continuous_const.max continuous_norm).pow (n + 1)) fun z => ?_)
    continuous_id) _
  exact pow_ne_zero _ (lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖)).ne'

theorem coe_discClamp_of_norm_le {n : ℕ} {z : ℂ} (h : ‖z‖ ≤ 1) :
    (discClamp n z : ℂ) = z := by
  simp [discClamp, max_eq_left h]

/-- The middle of the square `I × I`. -/
def squareMid : I × I :=
  (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)

/-- The finite part of the sphere of the `k`-th component: the core disc of the handle inside
the unit circle, the disc in the level `0` spanned by the core outside it. -/
def spherePlane (k : L.ι) (z : ℂ) : L.Trace :=
  if ‖z‖ ≤ 1 then OnePoint.some (Quot.mk _ (.inr ⟨k, discClamp 0 z, squareMid⟩))
  else L.toTrace (L.traceHandleMap k (discClamp 1 z, squareMid))

theorem continuous_toTrace : Continuous L.toTrace :=
  OnePoint.continuous_coe.comp (continuous_quot_mk.comp (continuous_inl.comp (by fun_prop)))

theorem continuous_spherePlane (k : L.ι) : Continuous (L.spherePlane k) := by
  refine continuous_if_le continuous_norm continuous_const
    (Continuous.continuousOn ?_) (Continuous.continuousOn ?_) fun z hz => ?_
  · exact OnePoint.continuous_coe.comp (continuous_quot_mk.comp (continuous_inr.comp
      (continuous_sigmaMk.comp ((continuous_discClamp 0).prodMk continuous_const))))
  · exact L.continuous_toTrace.comp ((map_continuous (L.traceHandleMap k)).comp
      ((continuous_discClamp 1).prodMk continuous_const))
  · have e : discClamp 1 z = discClamp 0 z := Subtype.ext
      ((coe_discClamp_of_norm_le hz.le).trans (coe_discClamp_of_norm_le hz.le).symm)
    rw [e]
    exact congrArg OnePoint.some (L.quot_inr_eq_of_norm_eq_one k (discClamp 0 z) squareMid
      ((congrArg norm (coe_discClamp_of_norm_le hz.le)).trans hz))

/-- The sphere of the `k`-th component in the trace. -/
def traceSphere (k : L.ι) : C(OnePoint ℂ, L.Trace) :=
  OnePoint.continuousMapMk ⟨L.spherePlane k, L.continuous_spherePlane k⟩
    (L.toTrace (L.traceHandleMap k (⟨0, by simp⟩, squareMid))) <| by
    rw [coclosedCompact_eq_cocompact]
    have hn : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
    have hd : Tendsto (fun z : ℂ => discClamp 1 z) (cocompact ℂ) (𝓝 ⟨0, by simp⟩) := by
      rw [tendsto_subtype_rng]
      refine squeeze_zero_norm' ?_ (hn.inv_tendsto_atTop)
      filter_upwards [hn.eventually_ge_atTop 1] with z hz
      simp only [discClamp, max_eq_right hz, norm_smul, norm_inv, norm_pow, norm_norm,
        Pi.inv_apply]
      field_simp
      rfl
    have hc : Tendsto (fun z : ℂ => L.toTrace (L.traceHandleMap k (discClamp 1 z, squareMid)))
        (cocompact ℂ) (𝓝 (L.toTrace (L.traceHandleMap k (⟨0, by simp⟩, squareMid)))) :=
      (L.continuous_toTrace.comp ((map_continuous (L.traceHandleMap k)).comp
        (continuous_id.prodMk continuous_const))).continuousAt.tendsto.comp hd
    exact hc.congr' ((hn.eventually_gt_atTop 1).mono fun z hz => (if_neg hz.not_ge).symm)

/-- On the sphere of the `k`-th component the collapse is the stretch. -/
theorem traceCollapse_comp_traceSphere (k : L.ι) :
    (L.traceCollapse k).comp (L.traceSphere k) = stretchOne := by
  refine ContinuousMap.ext fun x => ?_
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change L.traceCollapse k (L.spherePlane k z) = stretch 1 z
    unfold spherePlane
    split_ifs with h
    · change L.pieceCollapse k (.inr ⟨k, discClamp 0 z, squareMid⟩) = _
      simp [pieceCollapse, coe_discClamp_of_norm_le h]
    · exact (stretch_of_one_le (by simpa using (not_le.1 h).le)).symm

/-- The trace of surgery on a link with at least one component is not contractible. -/
theorem not_contractibleSpace_trace (k : L.ι) : ¬ ContractibleSpace L.Trace := by
  intro h
  have h1 : ((L.traceCollapse k).comp (L.traceSphere k)).Nullhomotopic :=
    (((contractible_iff_id_nullhomotopic L.Trace).1 h).comp_right (L.traceCollapse k)).comp_left
      (L.traceSphere k)
  rw [traceCollapse_comp_traceSphere] at h1
  obtain ⟨c, hc⟩ := h1
  exact Brouwer.not_nullhomotopic_id_onePoint ℂ ⟨c, homotopic_stretchOne.trans hc⟩

end FramedLink
