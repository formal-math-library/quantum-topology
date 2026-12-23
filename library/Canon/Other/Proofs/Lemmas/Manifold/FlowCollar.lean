import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.RisingField
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Collars of a regular level by a flow

Near a compact part of a regular level of a smooth function `H` a field with `dH X = 1` has a flow
raising `H` at unit speed; following it back to the level is a smooth projection, which together
with `H` gives coordinates.

## Main results

* `IsFlowCollar`: the flow, the band on which it raises `H` at unit speed, and its height;
* `IsFlowCollar.mfderiv_projection_eq_zero`: the projection kills only multiples of the field;
* `exists_local_field_mfderiv_eq`: local fields carried to a given vector;
* `exists_field_mfderiv_eq`: fields carried to a given vector near a compact set;
* `exists_field_mfderiv_eq_one`: fields raising a function at unit speed;
* `exists_isFlowCollar`: existence.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {H : M → ℝ} {Φ : ℝ → M → M} {X : M → E} {δ : ℝ} {Ω : Set M}

/-- A flow along `X` which on the open band `Ω` of height `δ` raises `H` at unit speed and keeps to
the band while `H` keeps to its height. -/
structure IsFlowCollar (H : M → ℝ) (Φ : ℝ → M → M) (X : M → E) (δ : ℝ) (Ω : Set M) : Prop where
  isOpen : IsOpen Ω
  smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H Ω
  contMDiff_flow : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => Φ p.1 p.2
  contMDiff_field : CMDiff ∞ (fun x ↦
    (⟨x, (show TangentSpace 𝓘(ℝ, E) x from X x)⟩ : TangentBundle 𝓘(ℝ, E) M))
  zero : ∀ x, Φ 0 x = x
  add : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)
  integralCurve : ∀ x, IsMIntegralCurve (fun t => Φ t x)
    (fun y => (show TangentSpace 𝓘(ℝ, E) y from X y))
  abs_lt : ∀ x ∈ Ω, |H x| < δ
  move : ∀ x ∈ Ω, ∀ t, |H x + t| < δ → Φ t x ∈ Ω ∧ H (Φ t x) = H x + t

/-- Following the flow back to level zero. -/
def collarProjection (H : M → ℝ) (Φ : ℝ → M → M) (x : M) : M := Φ (-H x) x

namespace IsFlowCollar

variable (hc : IsFlowCollar H Φ X δ Ω)
include hc

/-- The height of the band is positive where it is non-empty. -/
theorem pos {x : M} (hx : x ∈ Ω) : 0 < δ := (abs_nonneg _).trans_lt (hc.abs_lt x hx)

/-- The flow is continuous in time and point together. -/
theorem continuous_flow : Continuous fun p : ℝ × M => Φ p.1 p.2 := hc.contMDiff_flow.continuous

/-- The time maps are smooth. -/
theorem contMDiff_time (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Φ t) :=
  hc.contMDiff_flow.comp (contMDiff_const.prodMk contMDiff_id)

/-- The projection lies in the band on level zero. -/
theorem projection_mem {x : M} (hx : x ∈ Ω) :
    collarProjection H Φ x ∈ Ω ∧ H (collarProjection H Φ x) = 0 := by
  have := hc.move x hx (-H x) (by simpa using hc.pos hx)
  simpa [collarProjection] using this

/-- The projection is constant on flow lines in the band. -/
theorem projection_flow {x : M} (hx : x ∈ Ω) {t : ℝ} (ht : |H x + t| < δ) :
    collarProjection H Φ (Φ t x) = collarProjection H Φ x := by
  simp only [collarProjection]
  rw [(hc.move x hx t ht).2, ← hc.add]
  congr 1
  ring

/-- A point of level zero is its own projection. -/
theorem projection_self {x : M} (h : H x = 0) : collarProjection H Φ x = x := by
  simp [collarProjection, h, hc.zero]

/-- A point is the flow of its projection. -/
theorem flow_projection (x : M) : Φ (H x) (collarProjection H Φ x) = x := by
  rw [collarProjection, ← hc.add, add_neg_cancel, hc.zero]

/-- The projection is smooth on the band. -/
theorem contMDiffOn_projection : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (collarProjection H Φ) Ω :=
  hc.contMDiff_flow.comp_contMDiffOn ((hc.smooth.neg).prodMk contMDiffOn_id)

/-- The band restricted to the flow lines over an open set and to a smaller height. -/
theorem restrict {V : Set M} (hV : IsOpen V) {δ' : ℝ} (hδ : δ' ≤ δ) :
    IsFlowCollar H Φ X δ' ({x ∈ Ω | |H x| < δ'} ∩ collarProjection H Φ ⁻¹' V) := by
  have hopen : IsOpen (Ω ∩ collarProjection H Φ ⁻¹' V) :=
    hc.contMDiffOn_projection.continuousOn.isOpen_inter_preimage hc.isOpen hV
  have hopen' : IsOpen {x ∈ Ω | |H x| < δ'} :=
    hc.smooth.continuousOn.abs.isOpen_inter_preimage hc.isOpen isOpen_Iio
  refine ⟨?_, hc.smooth.mono fun x hx => hx.1.1, hc.contMDiff_flow, hc.contMDiff_field, hc.zero,
    hc.add, hc.integralCurve, fun x hx => hx.1.2, fun x hx t ht => ?_⟩
  · convert hopen.inter hopen' using 1
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
    tauto
  · obtain ⟨h1, h2⟩ := hc.move x hx.1.1 t (ht.trans_le hδ)
    exact ⟨⟨⟨h1, by rwa [h2]⟩, by
      rw [mem_preimage, hc.projection_flow hx.1.1 (ht.trans_le hδ)]; exact hx.2⟩, h2⟩

/-- Every flow line over level zero in the band runs through all heights. -/
theorem flow_mem {z : M} (hz : z ∈ Ω) (h0 : H z = 0) {t : ℝ} (ht : |t| < δ) :
    Φ t z ∈ Ω ∧ H (Φ t z) = t ∧ collarProjection H Φ (Φ t z) = z := by
  have ht' : |H z + t| < δ := by rwa [h0, zero_add]
  obtain ⟨h1, h2⟩ := hc.move z hz t ht'
  exact ⟨h1, by rw [h2, h0, zero_add],
    by rw [hc.projection_flow hz ht', hc.projection_self h0]⟩

/-- On the band the derivative of `H` along the field is one. -/
theorem mfderiv_field {x : M} (hx : x ∈ Ω) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x (X x) = (1 : ℝ) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H (Φ 0 x) := by
    rw [hc.zero]; exact (hc.smooth.contMDiffAt (hc.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 := h1.hasMFDerivAt.comp 0 (hc.integralCurve x 0)
  have h3 : HasDerivAt (fun t => H (Φ t x)) 1 0 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |H x + t| < δ :=
      ((continuous_const.add continuous_id).abs).tendsto 0 |>.eventually_lt_const
        (by simpa using hc.abs_lt x hx)
    refine ((hasDerivAt_id' (0 : ℝ)).const_add (H x)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht using (hc.move x hx t ht).2
  have key : ∀ y, y = x → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H y (X x) = (1 : ℝ) →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x (X x) = (1 : ℝ) := fun y hy h => by subst hy; exact h
  refine key _ (hc.zero x) ?_
  have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h3.hasFDerivAt.hasMFDerivAt) (1 : ℝ)
  simp only [hc.zero] at h4
  refine Eq.trans ?_ (h4.trans (one_smul ℝ (1 : ℝ)))
  exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H (Φ 0 x)) (one_smul ℝ (X x)).symm

/-- A tangent vector killed by the differential of the projection is a multiple of the field. -/
theorem mfderiv_projection_eq_zero {x : M} (hx : x ∈ Ω) {u : E}
    (hu : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (collarProjection H Φ) x u = (0 : E)) :
    u = (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x u) • X x := by
  have hH : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x :=
    (hc.smooth.contMDiffAt (hc.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (collarProjection H Φ) x :=
    (hc.contMDiffOn_projection.contMDiffAt (hc.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  set p : ℝ × M := (H x, collarProjection H Φ x)
  have hΦ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun q : ℝ × M => Φ q.1 q.2) p :=
    (hc.contMDiff_flow p).mdifferentiableAt (by simp)
  have hid : ((fun q : ℝ × M => Φ q.1 q.2) ∘ fun y => (H y, collarProjection H Φ y)) = id :=
    funext hc.flow_projection
  have h1 := (hΦ.hasMFDerivAt.comp x (hH.hasMFDerivAt.prodMk hr.hasMFDerivAt))
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) id x (ContinuousLinearMap.id ℝ E) := hasMFDerivAt_id x
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique (hid ▸ h1) h2) u
  set a : ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x u
  have hline : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, E))
      (fun s => (s, collarProjection H Φ x)) (H x)
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) :=
    (hasMFDerivAt_id (H x)).prodMk (hasMFDerivAt_const _ _)
  have h4 := DFunLike.congr_fun
    (hasMFDerivAt_unique (hc.integralCurve (collarProjection H Φ x) (H x))
      (hΦ.hasMFDerivAt.comp (H x) hline)) a
  simp only [hc.flow_projection] at h4
  refine (h3.symm.trans ?_).trans h4.symm
  exact congrArg (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun q : ℝ × M => Φ q.1 q.2) p)
    (Prod.ext rfl hu)

/-- A vector at one point of a flow line lifts to every other one tangent to the level of `H`. -/
theorem exists_level_lift {p x : M} (hp : p ∈ Ω) (hx : x ∈ Ω)
    (heq : collarProjection H Φ p = collarProjection H Φ x) (v : E) :
    ∃ w : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (collarProjection H Φ) x w =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (collarProjection H Φ) p v ∧
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x w = (0 : ℝ) := by
  set r := collarProjection H Φ
  set s := H x
  have hs : |s| < δ := hc.abs_lt x hx
  have hψx : Φ s (r p) = x := by rw [heq]; exact hc.flow_projection x
  have hr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) r p :=
    (hc.contMDiffOn_projection.contMDiffAt (hc.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => Φ s (r y)) p :=
    ((hc.contMDiff_time s).mdifferentiableAt (by simp)).comp p hr
  refine ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => Φ s (r y)) p v, ?_, ?_⟩
  all_goals
    have hH : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H (Φ s (r p)) := by
      rw [hψx]; exact (hc.smooth.contMDiffAt (hc.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    have hr' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) r (Φ s (r p)) := by
      rw [hψx]
      exact (hc.contMDiffOn_projection.contMDiffAt (hc.isOpen.mem_nhds hx)).mdifferentiableAt
        (by simp)
    have hev : ∀ᶠ y in 𝓝 p, H (Φ s (r y)) = s ∧ r (Φ s (r y)) = r y := by
      filter_upwards [hc.isOpen.mem_nhds hp] with y hy
      obtain ⟨h1, h2⟩ := hc.projection_mem hy
      obtain ⟨-, h4, h5⟩ := hc.flow_mem h1 h2 hs
      exact ⟨h4, h5⟩
  · have h1 := ((hr'.hasMFDerivAt.comp p hψ.hasMFDerivAt).congr_of_eventuallyEq
      (hev.mono fun y hy => hy.2.symm)).mfderiv
    conv_lhs => rw [← hψx]
    rw [h1]
    rfl
  · have h1 := ((hH.hasMFDerivAt.comp p hψ.hasMFDerivAt).congr_of_eventuallyEq
      (hev.mono fun y hy => hy.1.symm)).mfderiv
    rw [mfderiv_const] at h1
    conv_lhs => rw [← hψx]
    exact (DFunLike.congr_fun h1 v).symm

end IsFlowCollar

variable [FiniteDimensional ℝ E] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Around a point where the derivative of a smooth map is onto there is a field which it carries
to a given vector. -/
theorem exists_local_field_mfderiv_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {G : M → V} {W : Set M} (hW : IsOpen W)
    (hG : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ G W) {x : M} (hxW : x ∈ W)
    (hreg : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x)) (v : V) :
    ∃ (U : Set M) (Y : (y : M) → TangentSpace 𝓘(ℝ, E) y), IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧
      CMDiff[U] ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      ∀ y ∈ U, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G y (Y y) = v := by
  set φ := extChartAt 𝓘(ℝ, E) x
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  set T := φ.target ∩ φ.symm ⁻¹' W
  have hT : IsOpen T :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hW
  have hpT : φ x ∈ T := ⟨φ.map_source hxs, by rw [mem_preimage, φ.left_inv hxs]; exact hxW⟩
  set h := G ∘ φ.symm
  have hh : ContDiffOn ℝ ∞ h T :=
    ((hG.comp ((contMDiffOn_extChartAt_symm x).mono inter_subset_left)
      fun p hp => hp.2)).contDiffOn
  set d₀ := fderiv ℝ h (φ x)
  have hd₀ : Function.Surjective d₀ := fun w => by
    obtain ⟨u, hu⟩ := hreg w
    exact ⟨_, (mfderiv_eq_fderiv_chart hxs
      ((hG.contMDiffAt (hW.mem_nhds hxW)).mdifferentiableAt (by simp)) u).symm.trans hu⟩
  -- a right inverse at the point stays one near it after a correction
  obtain ⟨R, hR⟩ :=
    d₀.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hd₀)
  let R' : V →L[ℝ] E := R.toContinuousLinearMap
  set B : E → V →L[ℝ] V := fun p => (fderiv ℝ h p).comp R'
  have hB : ContDiffOn ℝ ∞ B T := (hh.fderiv_of_isOpen hT (by simp)).clm_comp contDiffOn_const
  have hB0 : B (φ x) = (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) :=
    ContinuousLinearMap.ext fun w => DFunLike.congr_fun hR w
  set T' := T ∩ B ⁻¹' range ((↑) : (V ≃L[ℝ] V) → V →L[ℝ] V)
  have hT' : IsOpen T' := hB.continuousOn.isOpen_inter_preimage hT ContinuousLinearEquiv.isOpen
  have hinv : ∀ p ∈ T', (B p).IsInvertible := fun p hp => by
    obtain ⟨e, he⟩ := hp.2; exact ⟨e, he⟩
  set a : E → E := fun p => R' ((B p).inverse v)
  have ha : ContDiffOn ℝ ∞ a T' := fun p hp =>
    (R'.contDiff.contDiffAt.comp p ((((hinv p hp).contDiffAt_map_inverse).comp p
      (hB.contDiffAt (hT.mem_nhds hp.1))).clm_apply contDiffAt_const)).contDiffWithinAt
  set U := φ.source ∩ φ ⁻¹' T'
  have hU : IsOpen U := isOpen_extChartAt_preimage' x hT'
  let Y : (y : M) → TangentSpace 𝓘(ℝ, E) y := fun y =>
    (tangentCoordChange 𝓘(ℝ, E) x y) y (a (φ y))
  have hcoord : ∀ y ∈ U, (tangentCoordChange 𝓘(ℝ, E) y x) y (Y y) = a (φ y) := fun y hy => by
    rw [tangentCoordChange_comp ⟨⟨hy.1, mem_extChartAt_source y⟩, hy.1⟩,
      tangentCoordChange_self hy.1]
  have hUW : U ⊆ W := fun y hy => by simpa [φ.left_inv hy.1] using hy.2.1.2
  refine ⟨U, Y, hU, ⟨hxs, hpT, ⟨_, hB0.symm⟩⟩, hUW, ?_, fun y hy => ?_⟩
  · rw [Bundle.Trivialization.contMDiffOn_section_iff (e := trivializationAt E
      (TangentSpace 𝓘(ℝ, E)) x) hU (by intro y hy; simpa [φ] using hy.1)]
    refine (ha.contMDiffOn.comp (contMDiffOn_extChartAt.mono ?_) fun y hy => hy.2).congr
      fun y hy => hcoord y hy
    intro y hy; simpa [φ] using hy.1
  · refine (mfderiv_eq_fderiv_chart hy.1
      ((hG.contMDiffAt (hW.mem_nhds (hUW hy))).mdifferentiableAt (by simp)) (Y y)).trans ?_
    rw [hcoord y hy]
    exact (hinv (φ y) hy.2).self_apply_inverse v

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Around a regular point a smooth function has a field along which it increases at unit
speed. -/
theorem exists_local_field_mfderiv_eq_one {W : Set M} (hW : IsOpen W)
    (hH : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H W) {x : M} (hxW : x ∈ W)
    (hreg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x ≠ 0) :
    ∃ (U : Set M) (Y : (y : M) → TangentSpace 𝓘(ℝ, E) y), IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧
      CMDiff[U] ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      ∀ y ∈ U, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H y (Y y) = (1 : ℝ) :=
  exists_local_field_mfderiv_eq hW hH hxW
    (LinearMap.surjective (f := (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x).toLinearMap)
      fun h => hreg (ContinuousLinearMap.coe_injective h)) (1 : ℝ)

/-- Near a compact set where the differential of a smooth map is onto there is a compactly
supported field which it carries to a given vector. -/
theorem exists_field_mfderiv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : M → F} {W : Set M} (hW : IsOpen W)
    (hG : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G W) {C : Set M} (hC : IsCompact C) (hCW : C ⊆ W)
    (hreg : ∀ x ∈ C, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) G x)) (v : F) :
    ∃ (X : (y : M) → TangentSpace 𝓘(ℝ, E) y) (K V : Set M),
      CMDiff ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧ IsCompact K ∧
      (∀ y ∉ K, X y = 0) ∧ IsOpen V ∧ C ⊆ V ∧ V ⊆ W ∧
      ∀ y ∈ V, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) G y (X y) = v := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  choose! U Y hU hxU hUW hY hYH using fun x (hx : x ∈ C) =>
    exists_local_field_mfderiv_eq hW hG (hCW hx) (hreg x hx) v
  have hb : ∀ x ∈ C, ∃ χ : SmoothBumpFunction 𝓘(ℝ, E) x, tsupport χ ⊆ U x := fun x hx => by
    obtain ⟨χ, hχ⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E))
      ((hU x hx).mem_nhds (hxU x hx))).ex_mem
    exact ⟨χ, hχ⟩
  choose! χ hχ using hb
  obtain ⟨s, hs⟩ := hC.elim_nhds_subcover' (fun x _ => {y | (1 : ℝ) / 2 < χ x y}) fun x hx => by
    have : (1 : ℝ) / 2 < χ x x := by rw [SmoothBumpFunction.eq_one]; norm_num
    exact (χ x).continuous.continuousAt.eventually_const_lt this |> id
  let f : M → ℝ := fun y => ∑ x ∈ s, χ x.1 y
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := contMDiff_finsetSum fun x _ => (χ x.1).contMDiff
  let ψ : ℝ → ℝ := fun t => (t + Real.smoothTransition (2 - 4 * t))⁻¹
  let X : (y : M) → TangentSpace 𝓘(ℝ, E) y := fun y => ψ (f y) • ∑ x ∈ s, χ x.1 y • Y x.1 y
  have hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun y => ψ (f y) := by
    refine fun y => ContMDiffAt.comp y (g := ψ) (f := f) (ContDiffAt.contMDiffAt ?_) (hf y)
    have hne : f y + Real.smoothTransition (2 - 4 * f y) ≠ 0 := by
      have hnn : 0 ≤ f y := Finset.sum_nonneg fun x _ => (χ x.1).nonneg
      refine ne_of_gt ?_
      rcases le_or_gt (1 / 4) (f y) with h | h
      · linarith [Real.smoothTransition.nonneg (2 - 4 * f y)]
      · rw [Real.smoothTransition.one_of_one_le (by linarith)]
        linarith
    exact (contDiffAt_id.add (Real.smoothTransition.contDiff.contDiffAt.comp _
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)))).inv hne
  have hXs : CMDiff ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    hψ.smul_section (ContMDiff.sum_section fun x _ =>
      ContMDiffOn.smul_section_of_tsupport (χ x.1).contMDiff.contMDiffOn (hU x.1 x.2)
        (hχ x.1 x.2) (hY x.1 x.2))
  set K := ⋃ x ∈ s, tsupport (χ x.1)
  have hK : IsCompact K := s.isCompact_biUnion fun x _ => (χ x.1).hasCompactSupport
  have hzero : ∀ y ∉ K, X y = 0 := fun y hy => by
    have h1 : (∑ x ∈ s, χ x.1 y • Y x.1 y : TangentSpace 𝓘(ℝ, E) y) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hy (mem_biUnion hx h)]
        exact zero_smul ℝ _
    show ψ (f y) • (∑ x ∈ s, χ x.1 y • Y x.1 y : TangentSpace 𝓘(ℝ, E) y) = 0
    rw [h1]
    exact smul_zero (A := TangentSpace 𝓘(ℝ, E) y) (ψ (f y))
  set V₁ := W ∩ f ⁻¹' Ioi (1 / 2)
  have hV₁ : IsOpen V₁ := hW.inter (isOpen_Ioi.preimage hf.continuous)
  have hXH : ∀ y ∈ V₁, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) G y (X y) = v := fun y hy => by
    have hterm : ∀ x ∈ s,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) G y (χ x.1 y • Y x.1 y) = χ x.1 y • v := by
      intro x hx
      refine (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) G y) _ _).trans ?_
      by_cases hχy : y ∈ tsupport (χ x.1)
      · rw [hYH x.1 x.2 y (hχ x.1 x.2 hχy)]
        rfl
      · rw [image_eq_zero_of_notMem_tsupport hχy]
        exact (zero_smul ℝ _).trans (zero_smul ℝ v).symm
    refine (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) G y) _ _).trans ?_
    rw [map_sum, Finset.sum_congr rfl hterm]
    show ψ (f y) • (∑ x ∈ s, χ x.1 y • v) = v
    have hfy : 1 / 2 < f y := hy.2
    rw [← Finset.sum_smul, smul_smul]
    show (ψ (f y) * f y) • v = v
    simp only [ψ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 4 * f y ≤ 0), add_zero]
    rw [inv_mul_cancel₀ (by linarith), one_smul]
  have hCV : C ⊆ V₁ := fun x hx => by
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.1 (hs hx)
    exact ⟨hCW hx, lt_of_lt_of_le hzx
      (Finset.single_le_sum (f := fun i : ↥C => χ i.1 x) (fun i _ => (χ i.1).nonneg) hz)⟩
  exact ⟨X, K, V₁, hXs, hK, hzero, hV₁, hCV, inter_subset_left, hXH⟩

/-- Near a compact set of regular points a smooth function has a compactly supported field along
which it increases at unit speed. -/
theorem exists_field_mfderiv_eq_one {W : Set M} (hW : IsOpen W)
    (hH : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H W) {C : Set M} (hC : IsCompact C) (hCW : C ⊆ W)
    (hreg : ∀ x ∈ C, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x ≠ 0) :
    ∃ (X : (y : M) → TangentSpace 𝓘(ℝ, E) y) (K V : Set M),
      CMDiff ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧ IsCompact K ∧
      (∀ y ∉ K, X y = 0) ∧ IsOpen V ∧ C ⊆ V ∧ V ⊆ W ∧
      ∀ y ∈ V, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H y (X y) = (1 : ℝ) :=
  exists_field_mfderiv_eq hW hH hC hCW (fun x hx =>
    LinearMap.surjective (f := (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x).toLinearMap)
      fun h => hreg x hx (ContinuousLinearMap.coe_injective h)) (1 : ℝ)

/-- Near a compact part of a regular zero level there is a collar by a flow. -/
theorem exists_isFlowCollar {W : Set M} (hW : IsOpen W)
    (hH : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H W) {C : Set M} (hC : IsCompact C) (hCW : C ⊆ W)
    (hreg : ∀ x ∈ C, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x ≠ 0) (h0 : ∀ x ∈ C, H x = 0) :
    ∃ (Φ : ℝ → M → M) (X : M → E) (δ : ℝ) (Ω : Set M),
      IsFlowCollar H Φ X δ Ω ∧ C ⊆ Ω ∧ Ω ⊆ W ∧ 0 < δ := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨X, K, V₁, hXs, hK, hzero, hV₁, hCV, hV₁W, hXH⟩ :=
    exists_field_mfderiv_eq_one hW hH hC hCW hreg
  obtain ⟨Φ, hΦ0, hadd, hint, -⟩ := exists_flow_of_eq_zero hXs hK hzero
  have hΦ := contMDiff_flow_of_eq_zero hXs hΦ0 hint hK hzero
  have hΦc : Continuous fun p : ℝ × M => Φ p.1 p.2 := hΦ.continuous
  obtain ⟨ε, hε, hεC⟩ := Metric.eventually_nhds_iff.1
    (hC.eventually_forall_of_forall_eventually (P := fun t x => Φ t x ∈ V₁) (x₀ := (0 : ℝ))
      fun x hx => (hΦc.tendsto (0, x)).eventually_mem (hV₁.mem_nhds (by rw [hΦ0]; exact hCV hx)))
  set τ := ε / 4
  have hτ : 0 < τ := by positivity
  have hbox : ∀ c : ℝ, IsOpen {x | ∀ t ∈ Icc (-c) c, Φ t x ∈ V₁} := fun c =>
    isOpen_iff_mem_nhds.2 fun x hx => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t ht =>
        ((hΦc.comp continuous_swap).tendsto (x, t)).eventually_mem (hV₁.mem_nhds (hx t ht))
  set V₂ := {x | ∀ t ∈ Icc (-(3 * τ)) (3 * τ), Φ t x ∈ V₁}
  set V₃ := {x | ∀ t ∈ Icc (-(2 * τ)) (2 * τ), Φ t x ∈ V₁}
  have hspeed : ∀ c : ℝ, ∀ x, (∀ t ∈ Icc (-c) c, Φ t x ∈ V₁) →
      ∀ t ∈ Icc (-c) c, H (Φ t x) = H x + t := by
    intro c x hx t ht
    have hd : ∀ t ∈ Icc (-c) c,
        HasDerivWithinAt (fun t => H (Φ t x) - t) 0 (Icc (-c) c) t := fun t ht => by
      have h1 := (((hH.contMDiffAt (hW.mem_nhds (hV₁W (hx t ht)))).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp t (hint x t)).hasFDerivAt
      have h2 : HasDerivAt (fun t => H (Φ t x)) 1 t := by
        let L : ℝ →L[ℝ] ℝ := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H (Φ t x)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ t x)))
        have h3 : L 1 = 1 :=
          (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H (Φ t x)) (one_smul ℝ (X (Φ t x)))).trans
            (hXH _ (hx t ht))
        have h4 : HasFDerivAt (fun t => H (Φ t x)) L t := h1
        simpa [h3] using h4.hasDerivAt
      simpa using (h2.fun_sub (hasDerivAt_id' t)).hasDerivWithinAt
    have hc0 : (0 : ℝ) ∈ Icc (-c) c := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    have := (convex_Icc (-c) c).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun t _ => by simp) hc0 ht
    simp only [zero_mul, norm_le_zero_iff, hΦ0, sub_zero, sub_eq_zero] at this
    linarith
  have hV₃W : V₃ ⊆ W := fun x hx => by
    simpa [hΦ0] using hV₁W (hx 0 ⟨by linarith, by linarith⟩)
  refine ⟨Φ, X, τ, {x | x ∈ V₃ ∧ |H x| < τ} ∩ collarProjection H Φ ⁻¹' V₂,
    ⟨?_, hH.mono fun x hx => hV₃W hx.1.1, hΦ, hXs, hΦ0, hadd, hint, fun x hx => hx.1.2,
      fun x hx t ht => ?_⟩, fun x hx => ?_, fun x hx => hV₃W hx.1.1, hτ⟩
  · have h1 : IsOpen {x | x ∈ V₃ ∧ |H x| < τ} :=
      (hH.continuousOn.mono hV₃W).abs.isOpen_inter_preimage (hbox _) isOpen_Iio
    refine ContinuousOn.isOpen_inter_preimage ?_ h1 (hbox _)
    exact hΦc.comp_continuousOn
      (((hH.continuousOn.mono fun x hx => hV₃W hx.1).neg).prodMk continuousOn_id)
  · obtain ⟨⟨hx3, hxτ⟩, hxr⟩ := hx
    replace hxr : ∀ u ∈ Icc (-(3 * τ)) (3 * τ), Φ u (collarProjection H Φ x) ∈ V₁ := hxr
    have hr0 : H (collarProjection H Φ x) = 0 := by
      rw [collarProjection, hspeed _ x hx3 _ ⟨by linarith [(abs_lt.1 hxτ).1, (abs_lt.1 hxτ).2],
        by linarith [(abs_lt.1 hxτ).1, (abs_lt.1 hxτ).2]⟩, add_neg_cancel]
    obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
    have hy : Φ t x = Φ (H x + t) (collarProjection H Φ x) := by
      rw [collarProjection, ← hadd]; congr 1; ring
    have hHy : H (Φ t x) = H x + t := by
      rw [hy, hspeed _ _ hxr _ ⟨by linarith, by linarith⟩, hr0, zero_add]
    refine ⟨⟨⟨fun u hu => ?_, by rwa [hHy]⟩, ?_⟩, hHy⟩
    · rw [hy, ← hadd]
      exact hxr _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · show collarProjection H Φ (Φ t x) ∈ V₂
      rw [collarProjection, hHy, ← hadd, show -(H x + t) + t = -H x by ring]
      exact hxr
  · have hV : ∀ c ≤ 3 * τ, ∀ t ∈ Icc (-c) c, Φ t x ∈ V₁ := fun c hc t ht =>
      hεC (y := t) (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;>
        simp only [τ] at hc ⊢ <;> linarith [ht.1, ht.2]) x hx
    refine ⟨⟨hV _ (by linarith), by rw [h0 x hx, abs_zero]; exact hτ⟩, ?_⟩
    show collarProjection H Φ x ∈ V₂
    rw [collarProjection, h0 x hx, neg_zero, hΦ0]
    exact hV _ le_rfl

end Canon
