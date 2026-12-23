import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.Skeleton
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Regions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Bending a flow with linear zeros

A homeomorphism that fixes the zeros, is a diffeomorphism away from them and commutes with the
flow for small times near each of them conjugates a flow with linear zeros to another one with the
same zeros, linear in the same charts near them.

## Main definitions

* `velocity`: the field of a smooth one-parameter group;
* `IsBend`, `IsBend.conj`: such a homeomorphism and the bent flow.

## Main results

* `isFlowOf_velocity`: a smooth one-parameter group is the flow of its velocity;
* `IsBend.lowGraph_conj`, `IsBend.highGraph_conj`, `IsBend.hasBranchesToExtrema_conj`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.GraphSplitting

section Velocity

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {Φ : ℝ → N → N}

/-- The velocity at time zero of a family of maps. -/
def velocity (Φ : ℝ → N → N) (x : N) : EuclideanSpace ℝ (Fin n) :=
  differential (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) (fun q : ℝ × N => Φ q.1 q.2) (0, x) (1, 0)

/-- The velocities of a smooth family form a smooth field. -/
theorem contMDiff_velocity (h : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun q : ℝ × N => Φ q.1 q.2)
    (h0 : ∀ x, Φ 0 x = x) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, velocity Φ x⟩ : TangentBundle (𝓡 n) N) := by
  have h1 : ContMDiff (𝓡 n) (𝓘(ℝ).tangent.prod (𝓡 n).tangent) ∞ fun x : N =>
      ((⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ), (⟨x, 0⟩ : TangentBundle (𝓡 n) N)) :=
    contMDiff_const.prodMk (Bundle.contMDiff_zeroSection ℝ _)
  have h2 := (h.contMDiff_tangentMap (m := ∞) le_rfl).comp
    ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (M := ℝ) (I' := 𝓡 n) (M' := N)
      (n := ∞)).comp h1)
  refine h2.congr fun x => ?_
  show (⟨x, velocity Φ x⟩ : TangentBundle (𝓡 n) N) = ⟨Φ 0 x, velocity Φ x⟩
  rw [h0]

/-- A smooth one-parameter group is the flow of its velocity. -/
theorem isFlowOf_velocity (h : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun q : ℝ × N => Φ q.1 q.2)
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) :
    IsFlowOf (n := n) Φ (velocity (n := n) Φ) := by
  refine ⟨h, h0, hadd, fun x t => ?_⟩
  set y := Φ t x
  have hJ := (h.mdifferentiable (by simp) (0, y)).hasMFDerivAt
  have hp : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod (𝓡 n)) (fun s : ℝ => (s - t, y)) t
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n))) :=
    (((hasFDerivAt_id t).sub_const t).hasMFDerivAt).prodMk (hasMFDerivAt_const y t)
  have hz : ((0 : ℝ), y) = (fun s : ℝ => (s - t, y)) t := by simp
  rw [hz] at hJ
  refine ((hJ.comp t hp).congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_mfderiv ?_
  · show Φ s x = Φ (s - t) (Φ t x)
    rw [← hadd, sub_add_cancel]
  · refine ContinuousLinearMap.ext fun c : ℝ => ?_
    show mfderiv (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) (fun q : ℝ × N => Φ q.1 q.2) (t - t, y)
        (c, (0 : EuclideanSpace ℝ (Fin n))) = c • velocity Φ y
    rw [sub_self, velocity, ← map_smul]
    congr 1
    exact Prod.ext (by simp) (by simp)

/-- Two flows that agree near a point for small times have the same field there. -/
theorem field_eq_of_eventuallyEq {Ψ : ℝ → N → N} {X Y : N → EuclideanSpace ℝ (Fin n)}
    (hΦ : IsFlowOf Φ X) (hΨ : IsFlowOf Ψ Y) {x : N}
    (h : ∀ᶠ t in 𝓝 0, Φ t x = Ψ t x) : X x = Y x := by
  have h1 := hasMFDerivAt_unique (hΦ.isIntegralCurve x 0)
    ((hΨ.isIntegralCurve x 0).congr_of_eventuallyEq h)
  have e : (1 : ℝ) • X (Φ 0 x) = (1 : ℝ) • Y (Ψ 0 x) := DFunLike.congr_fun h1 (1 : ℝ)
  simpa [hΦ.map_zero, hΨ.map_zero] using e

end Velocity

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}

/-- A homeomorphism fixing the zeros, smooth both ways off them and commuting with the flow for
small times near them. -/
structure IsBend (H : LinearZeroFlow M) (b : M.carrier ≃ₜ M.carrier) : Prop where
  fix : ∀ x, H.field x = 0 → b x = x
  commute : ∀ p, H.field p = 0 →
    ∀ᶠ q in 𝓝 ((0 : ℝ), p), b (H.flow q.1 (b.symm q.2)) = H.flow q.1 q.2
  contMDiffAt : ∀ x, H.field x ≠ 0 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ b x
  contMDiffAt_symm : ∀ x, H.field x ≠ 0 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ b.symm x

/-- A point of vanishing field stays. -/
theorem flow_eq_self {x : M.carrier} (hx : H.field x = 0) (t : ℝ) : H.flow t x = x := by
  obtain ⟨i, hi⟩ := H.exists_mem_zeros x hx
  exact H.flow_zero_eq hi t

/-- A fixed point has vanishing field. -/
theorem field_eq_zero_of_flow {x : M.carrier} (hx : ∀ t, H.flow t x = x) : H.field x = 0 := by
  have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun t => H.flow t x) 0 0 :=
    (hasMFDerivAt_const x 0).congr_of_eventuallyEq (.of_forall hx)
  have e : (1 : ℝ) • H.field (H.flow 0 x) = 0 :=
    DFunLike.congr_fun (hasMFDerivAt_unique (H.isFlow.isIntegralCurve x 0) h1) (1 : ℝ)
  simpa [H.isFlow.map_zero] using e

namespace IsBend

variable {b : M.carrier ≃ₜ M.carrier}

/-- The inverse fixes the zeros too. -/
theorem fix_symm (hb : IsBend H b) {x : M.carrier} (hx : H.field x = 0) : b.symm x = x :=
  b.symm_apply_eq.2 (hb.fix x hx).symm

/-- The preimage of a non-zero is none. -/
theorem symm_ne_zero (hb : IsBend H b) {x : M.carrier} (hx : H.field x ≠ 0) :
    H.field (b.symm x) ≠ 0 := fun h => hx <| by
  have := hb.fix _ h
  rw [b.apply_symm_apply] at this
  rwa [← this] at h

/-- The conjugated family is smooth. -/
theorem contMDiff_conj (hb : IsBend H b) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × M.carrier => b (H.flow q.1 (b.symm q.2)) := by
  set Φ : ℝ × M.carrier → M.carrier := fun q => b (H.flow q.1 (b.symm q.2)) with hΦ
  rintro ⟨t₀, x⟩
  by_cases hx : H.field x = 0
  · obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hb.commute x hx)
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
    have hsmall : ∀ t, |t| < δ → ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ Φ (t, x) := fun t ht => by
      refine H.isFlow.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds ((Metric.isOpen_ball (x := (0 : ℝ)) (ε := δ)).mem_nhds
        (by simpa [Metric.mem_ball] using ht)) hV] with q hq
      exact hUV (mk_mem_prod (hδU hq.1) hq.2)
    have hfix : ∀ t, Φ (t, x) = x := fun t => by
      simp only [hΦ]
      rw [hb.fix_symm hx, flow_eq_self hx, hb.fix x hx]
    have hslice : ∀ t, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => Φ (t, z)) x := by
      intro t
      obtain ⟨k, hk⟩ := exists_nat_gt (|t| / δ)
      have hk0 : (0 : ℝ) < k := (div_nonneg (abs_nonneg t) hδ.le).trans_lt hk
      have hsl : |t / k| < δ := by
        rw [abs_div, abs_of_pos hk0, div_lt_iff₀ hk0]
        rw [div_lt_iff₀ hδ] at hk
        linarith
      have hiter : ∀ j : ℕ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => Φ (j * (t / k), z)) x := by
        intro j
        induction j with
        | zero =>
          refine contMDiffAt_id.congr_of_eventuallyEq (.of_forall fun z => ?_)
          simp [hΦ, H.isFlow.map_zero]
        | succ j ih =>
          have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => Φ (t / k, z)) x :=
            (hsmall _ hsl).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
          have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => Φ (t / k, z)) (Φ (j * (t / k), x)) := by
            rwa [hfix]
          refine (h2.comp x ih).congr_of_eventuallyEq (.of_forall fun z => ?_)
          simp only [hΦ, comp_apply, Nat.cast_succ, b.symm_apply_apply]
          rw [← H.isFlow.map_add]
          ring_nf
      simpa [mul_div_cancel₀ t hk0.ne'] using hiter k
    have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : ℝ × M.carrier => Φ (q.1 - t₀, q.2)) (t₀, x) :=
      ContMDiffAt.comp (x := (t₀, x)) (g := Φ)
        (f := fun q : ℝ × M.carrier => (q.1 - t₀, q.2))
        (by simpa using hsmall 0 (by simpa using hδ))
        ((((contDiff_id.sub contDiff_const).contMDiff).comp contMDiff_fst).prodMk
          contMDiff_snd).contMDiffAt
    have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z => Φ (t₀, z)) (Φ (t₀ - t₀, x)) := by
      rw [hfix]; exact hslice t₀
    refine (ContMDiffAt.comp (x := (t₀, x)) (g := fun z => Φ (t₀, z))
      (f := fun q : ℝ × M.carrier => Φ (q.1 - t₀, q.2)) h2 h1).congr_of_eventuallyEq
      (.of_forall fun q => ?_)
    simp only [hΦ, comp_apply, b.symm_apply_apply]
    rw [← H.isFlow.map_add, add_sub_cancel]
  · have hx' := hb.symm_ne_zero hx
    have hne : H.field (H.flow t₀ (b.symm x)) ≠ 0 := fun h => hx' <| by
      have e := flow_eq_self h (-t₀)
      rw [H.isFlow.neg_apply] at e
      rwa [← e] at h
    exact (hb.contMDiffAt _ hne).comp (t₀, x) ((H.isFlow.contMDiff.contMDiffAt).comp (t₀, x)
      (contMDiffAt_fst.prodMk ((hb.contMDiffAt_symm x hx).comp (t₀, x) contMDiffAt_snd)))

/-- The bent family is the flow of its velocity. -/
theorem isFlowOf_conj (hb : IsBend H b) :
    IsFlowOf (n := 3) (fun t x => b (H.flow t (b.symm x)))
      (velocity (n := 3) fun t x => b (H.flow t (b.symm x))) :=
  isFlowOf_velocity hb.contMDiff_conj (fun x => by simp [H.isFlow.map_zero])
    fun s t x => by simp [H.isFlow.map_add]

/-- Near a zero the bent field is the old one. -/
theorem eventually_velocity_eq (hb : IsBend H b) {p : M.carrier} (hp : H.field p = 0) :
    ∀ᶠ x in 𝓝 p, velocity (fun t x => b (H.flow t (b.symm x))) x = H.field x := by
  filter_upwards [((continuous_swap.tendsto (p, (0 : ℝ))).eventually
    (hb.commute p hp)).curry_nhds] with x hx
  exact field_eq_of_eventuallyEq hb.isFlowOf_conj H.isFlow hx

/-- The bent flow. -/
def conj (hb : IsBend H b) : LinearZeroFlow M where
  field := velocity fun t x => b (H.flow t (b.symm x))
  flow t x := b (H.flow t (b.symm x))
  zeros := H.zeros
  isFlow := hb.isFlowOf_conj
  contMDiff_field := contMDiff_velocity hb.contMDiff_conj fun x => by simp [H.isFlow.map_zero]
  isLinearZero i p hp := by
    obtain ⟨hi, φ, hat, hsrc, h0, hX⟩ := H.isLinearZero i p hp
    obtain ⟨V, hV, hVo, hpV⟩ :=
      eventually_nhds_iff.1 (hb.eventually_velocity_eq (LinearZeroFlow.field_eq_zero hp))
    refine ⟨hi, φ.restr V, restr_mem_maximalAtlas _ hat hVo,
      ⟨hsrc, hVo.interior_eq.symm ▸ hpV⟩, h0, fun x hx l => ?_⟩
    obtain ⟨hx1, hx2⟩ := hx
    have e : differential (𝓡 3) (𝓡 3) (φ.restr V) x = differential (𝓡 3) (𝓡 3) φ x := rfl
    rw [e, hV x (interior_subset hx2)]
    exact hX x hx1 l
  exists_mem_zeros x hx := by
    have hfl : ∀ t, b (H.flow t (b.symm x)) = x := fun t =>
      hb.isFlowOf_conj.eq_self_of_field_eq_zero
        (contMDiff_velocity hb.contMDiff_conj fun x => by simp [H.isFlow.map_zero]) hx t
    have hz : H.field (b.symm x) = 0 :=
      field_eq_zero_of_flow fun t => by rw [b.eq_symm_apply]; exact hfl t
    have := hb.fix _ hz
    rw [b.apply_symm_apply] at this
    exact H.exists_mem_zeros x (by rwa [← this] at hz)
  exists_tendsto_atBot x := by
    obtain ⟨p, hp, hlim⟩ := H.exists_tendsto_atBot (b.symm x)
    refine ⟨p, (hb.eventually_velocity_eq hp).self_of_nhds.trans hp, ?_⟩
    simpa [hb.fix p hp, comp_def] using (b.continuous.tendsto p).comp hlim
  exists_tendsto_atTop x := by
    obtain ⟨p, hp, hlim⟩ := H.exists_tendsto_atTop (b.symm x)
    refine ⟨p, (hb.eventually_velocity_eq hp).self_of_nhds.trans hp, ?_⟩
    simpa [hb.fix p hp, comp_def] using (b.continuous.tendsto p).comp hlim

/-- The zeros are kept. -/
@[simp]
theorem zeros_conj (hb : IsBend H b) (i : ℕ) : hb.conj.zeros i = H.zeros i := rfl

/-- The bent flow at a time. -/
theorem flow_conj (hb : IsBend H b) (t : ℝ) (x : M.carrier) :
    hb.conj.flow t x = b (H.flow t (b.symm x)) := rfl

/-- Near a zero the bent field is the old one. -/
theorem eventually_field_conj (hb : IsBend H b) {p : M.carrier} (hp : H.field p = 0) :
    ∀ᶠ x in 𝓝 p, hb.conj.field x = H.field x :=
  hb.eventually_velocity_eq hp

/-- The bent field vanishes where the old one does. -/
theorem field_conj_eq_zero_iff (hb : IsBend H b) {x : M.carrier} :
    hb.conj.field x = 0 ↔ H.field x = 0 :=
  ⟨fun h => by
      obtain ⟨i, hi⟩ := hb.conj.exists_mem_zeros x h
      exact LinearZeroFlow.field_eq_zero hi,
    fun h => (hb.eventually_field_conj h).self_of_nhds.trans h⟩

/-- Limits at a zero are carried along. -/
theorem tendsto_conj_iff (hb : IsBend H b) {l : Filter ℝ} {i : ℕ} {x p : M.carrier}
    (hp : p ∈ H.zeros i) :
    Tendsto (fun t => hb.conj.flow t x) l (𝓝 p) ↔
      Tendsto (fun t => H.flow t (b.symm x)) l (𝓝 p) := by
  constructor
  · intro h
    have := (b.symm.continuous.tendsto p).comp h
    simpa [hb.fix_symm (LinearZeroFlow.field_eq_zero hp), comp_def, flow_conj] using this
  · intro h
    simpa [hb.fix p (LinearZeroFlow.field_eq_zero hp), comp_def, flow_conj] using
      (b.continuous.tendsto p).comp h

/-- The lower graph is bent along. -/
theorem lowGraph_conj (hb : IsBend H b) : hb.conj.lowGraph = b '' H.lowGraph := by
  ext x
  rw [b.image_eq_preimage_symm]
  simp only [LinearZeroFlow.lowGraph, mem_union, mem_preimage, Finset.mem_coe, zeros_conj,
    mem_ofPred_eq]
  refine or_congr ⟨fun h => ?_, fun h => ?_⟩
    (exists_congr fun q => and_congr_right fun hq => hb.tendsto_conj_iff hq)
  · rwa [hb.fix_symm (LinearZeroFlow.field_eq_zero h)]
  · have := hb.fix _ (LinearZeroFlow.field_eq_zero h)
    rw [b.apply_symm_apply] at this
    rwa [this]

/-- The upper graph is bent along. -/
theorem highGraph_conj (hb : IsBend H b) : hb.conj.highGraph = b '' H.highGraph := by
  ext x
  rw [b.image_eq_preimage_symm]
  simp only [LinearZeroFlow.highGraph, mem_union, mem_preimage, Finset.mem_coe, zeros_conj,
    mem_ofPred_eq]
  refine or_congr ⟨fun h => ?_, fun h => ?_⟩
    (exists_congr fun q => and_congr_right fun hq => hb.tendsto_conj_iff hq)
  · rwa [hb.fix_symm (LinearZeroFlow.field_eq_zero h)]
  · have := hb.fix _ (LinearZeroFlow.field_eq_zero h)
    rw [b.apply_symm_apply] at this
    rwa [this]

/-- Branches still end at extrema. -/
theorem hasBranchesToExtrema_conj (hb : IsBend H b) (hH : H.HasBranchesToExtrema) :
    hb.conj.HasBranchesToExtrema := by
  refine ⟨fun x q hq hx h => ?_, fun x q hq hx h => ?_⟩ <;>
  · rw [hb.tendsto_conj_iff hq] at h
    have hne : b.symm x ≠ q := fun e => hx (by
      rw [← b.apply_symm_apply x, e, hb.fix q (LinearZeroFlow.field_eq_zero hq)])
    first
    | obtain ⟨p, hp, hp'⟩ := hH.1 _ q hq hne h; exact ⟨p, hp, (hb.tendsto_conj_iff hp).2 hp'⟩
    | obtain ⟨p, hp, hp'⟩ := hH.2 _ q hq hne h; exact ⟨p, hp, (hb.tendsto_conj_iff hp).2 hp'⟩

/-- Two bends one after the other make one. -/
theorem trans {c : M.carrier ≃ₜ M.carrier} (hb : IsBend H b) (hc : IsBend hb.conj c) :
    IsBend H (b.trans c) where
  fix x hx := by
    show c (b x) = x
    rw [hb.fix x hx, hc.fix x (hb.field_conj_eq_zero_iff.2 hx)]
  commute p hp := by
    filter_upwards [hb.commute p hp, hc.commute p (hb.field_conj_eq_zero_iff.2 hp)] with q h1 h2
    show c (b (H.flow q.1 (b.symm (c.symm q.2)))) = _
    rw [← h1]
    exact h2
  contMDiffAt x hx := by
    refine (hc.contMDiffAt (b x) fun h => hx ?_).comp x (hb.contMDiffAt x hx)
    have h' := hb.field_conj_eq_zero_iff.1 h
    have e := hb.fix_symm h'
    rw [b.symm_apply_apply] at e
    rwa [← e] at h'
  contMDiffAt_symm x hx := by
    have hx' : hb.conj.field x ≠ 0 := fun h => hx (hb.field_conj_eq_zero_iff.1 h)
    exact (hb.contMDiffAt_symm _ fun h =>
      hc.symm_ne_zero hx' (hb.field_conj_eq_zero_iff.2 h)).comp x (hc.contMDiffAt_symm x hx')

end IsBend

/-- Doing nothing is a bend. -/
theorem isBend_refl (H : LinearZeroFlow M) : IsBend H (Homeomorph.refl M.carrier) where
  fix _ _ := rfl
  commute _ _ := .of_forall fun _ => rfl
  contMDiffAt _ _ := contMDiffAt_id
  contMDiffAt_symm _ _ := contMDiffAt_id

end Canon.GraphSplitting
