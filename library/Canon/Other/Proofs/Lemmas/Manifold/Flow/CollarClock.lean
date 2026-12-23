import Canon.Other.Proofs.Lemmas.Manifold.Flow.Clock
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The clock of a flow collar

On the band of a flow collar the flow can be slowed down so that it runs for all times and never
leaves the band: the tangent of the height is then a clock. So the level zero in the band is a
smooth hypersurface and flowing it out is a diffeomorphism of its product with the line onto the
band.

## Main definitions

* `IsFlowCollar.clock`: the slowed flow and its clock;
* `IsFlowCollar.collar`: the level zero flowed out.

## Main results

* `IsFlowCollar.isLocalDiffeomorph_collar`, `IsFlowCollar.range_collar`;
* `IsFlowCollar.height_collar`, `IsFlowCollar.collar_zero`, `IsFlowCollar.range_levelPoint`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- The height reached at a time by the slowed flow of a collar. -/
def collarHeight (δ s : ℝ) : ℝ := δ * (2 / Real.pi * Real.arctan s)

/-- The time at which the slowed flow of a collar reaches a height. -/
def collarTime (δ h : ℝ) : ℝ := Real.tan (Real.pi / 2 * (h / δ))

theorem abs_collarHeight_lt {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : |collarHeight δ s| < δ := by
  rw [collarHeight, abs_mul, abs_of_pos hδ, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
  have : |Real.arctan s| < Real.pi / 2 :=
    abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s⟩
  calc δ * (2 / Real.pi * |Real.arctan s|) < δ * (2 / Real.pi * (Real.pi / 2)) := by gcongr
    _ = δ := by field_simp

theorem collarHeight_zero (δ : ℝ) : collarHeight δ 0 = 0 := by simp [collarHeight]

theorem contDiff_collarHeight (δ : ℝ) : ContDiff ℝ ∞ (collarHeight δ) :=
  contDiff_const.mul (contDiff_const.mul Real.contDiff_arctan)

theorem collarTime_mem {δ h : ℝ} (hh : |h| < δ) :
    Real.pi / 2 * (h / δ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hδ : 0 < δ := (abs_nonneg h).trans_lt hh
  have h1 : |h / δ| < 1 := by rwa [abs_div, abs_of_pos hδ, div_lt_one hδ]
  constructor <;> nlinarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2, Real.pi_pos]

theorem collarTime_collarHeight {δ : ℝ} (hδ : δ ≠ 0) (s : ℝ) :
    collarTime δ (collarHeight δ s) = s := by
  rw [collarTime, collarHeight, mul_div_cancel_left₀ _ hδ]
  convert Real.tan_arctan s using 2
  field_simp

theorem collarHeight_collarTime {δ h : ℝ} (hh : |h| < δ) :
    collarHeight δ (collarTime δ h) = h := by
  have hδ : δ ≠ 0 := ((abs_nonneg h).trans_lt hh).ne'
  rw [collarHeight, collarTime, Real.arctan_tan (collarTime_mem hh).1 (collarTime_mem hh).2]
  field_simp

theorem contDiffAt_collarTime {δ h : ℝ} (hh : |h| < δ) : ContDiffAt ℝ ∞ (collarTime δ) h :=
  ContDiffAt.comp h (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (collarTime_mem hh)).ne')
    (contDiffAt_const.mul (contDiffAt_id.div_const δ))

namespace IsFlowCollar

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] {H : M → ℝ}
  {Φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} {Ω : Set M}
  (hc : IsFlowCollar H Φ X δ Ω)

/-- The band of a collar as an open submanifold. -/
def band : TopologicalSpace.Opens M := ⟨Ω, hc.isOpen⟩

/-- The flow of a collar slowed down so as to stay in the band. -/
def bandFlow (s : ℝ) (x : hc.band) : hc.band :=
  ⟨Φ (collarHeight δ (s + collarTime δ (H x)) - H x) x,
    (hc.move x x.2 _ (by simpa using abs_collarHeight_lt (hc.pos x.2) _)).1⟩

theorem height_bandFlow (s : ℝ) (x : hc.band) :
    H (hc.bandFlow s x) = collarHeight δ (s + collarTime δ (H x)) :=
  ((hc.move x x.2 _ (by simpa using abs_collarHeight_lt (hc.pos x.2) _)).2).trans (by ring)

theorem time_bandFlow (s : ℝ) (x : hc.band) :
    collarTime δ (H (hc.bandFlow s x)) = s + collarTime δ (H x) := by
  rw [hc.height_bandFlow, collarTime_collarHeight (hc.pos x.2).ne']

theorem bandFlow_zero (x : hc.band) : hc.bandFlow 0 x = x := by
  refine Subtype.ext ?_
  show Φ (collarHeight δ (0 + collarTime δ (H x)) - H x) x = x
  rw [zero_add, collarHeight_collarTime (hc.abs_lt x x.2), sub_self, hc.zero]

theorem bandFlow_add (s t : ℝ) (x : hc.band) :
    hc.bandFlow (s + t) x = hc.bandFlow s (hc.bandFlow t x) := by
  refine Subtype.ext ?_
  show Φ _ (x : M) = Φ (collarHeight δ (s + collarTime δ (H (hc.bandFlow t x))) -
    H (hc.bandFlow t x)) (Φ _ (x : M))
  rw [← hc.add, hc.time_bandFlow, hc.height_bandFlow, ← add_assoc]
  congr 1
  ring

theorem contMDiff_bandFlow :
    ContMDiff (𝓘(ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
      fun p : ℝ × hc.band => hc.bandFlow p.1 p.2 := by
  intro p
  have hH : ContMDiffAt (𝓘(ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × hc.band => H q.2) p :=
    (hc.smooth.contMDiffAt (hc.isOpen.mem_nhds p.2.2)).comp p
      (contMDiff_subtype_val.comp contMDiff_snd).contMDiffAt
  have hT : ContMDiffAt (𝓘(ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × hc.band => collarTime δ (H q.2)) p :=
    ContMDiffAt.comp (g := collarTime δ) p
      (contDiffAt_collarTime (hc.abs_lt p.2 p.2.2)).contMDiffAt hH
  have hA : ContMDiffAt (𝓘(ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × hc.band => collarHeight δ (q.1 + collarTime δ (H q.2)) - H q.2) p :=
    ((contDiff_collarHeight δ).contMDiff.contMDiffAt.comp p
      (contMDiffAt_fst.add hT)).sub hH
  have hv : ContMDiffAt (𝓘(ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
      (Subtype.val ∘ fun q : ℝ × hc.band => hc.bandFlow q.1 q.2) p :=
    hc.contMDiff_flow.contMDiffAt.comp p
      (hA.prodMk (contMDiff_subtype_val.comp contMDiff_snd).contMDiffAt)
  exact (hc.band.isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
    (Topology.IsInducing.subtypeVal.continuousAt_iff.2 hv.continuousAt) hv

/-- The field of the slowed flow. -/
def bandField (x : hc.band) : EuclideanSpace ℝ (Fin (n + 1)) :=
  differential 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun s => hc.bandFlow s x) 0 (1 : ℝ)

theorem isFlowOf_bandFlow : IsFlowOf hc.bandFlow hc.bandField where
  contMDiff := hc.contMDiff_bandFlow
  map_zero := hc.bandFlow_zero
  map_add := hc.bandFlow_add
  isIntegralCurve x t := by
    set y := hc.bandFlow t x
    have hy : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun s => hc.bandFlow s y) (t - t) :=
      ((hc.contMDiff_bandFlow.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
        (by simp))
    have hd := hy.hasMFDerivAt.comp t (f := fun u : ℝ => u - t)
      ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
    have he : (fun u => hc.bandFlow u x) = (fun s => hc.bandFlow s y) ∘ fun u => u - t := by
      funext u
      show _ = hc.bandFlow (u - t) (hc.bandFlow t x)
      rw [← hc.bandFlow_add, sub_add_cancel]
    refine (hd.congr_of_eventuallyEq (.of_forall (congrFun he))).congr_mfderiv ?_
    rw [sub_self]
    refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
    let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      differential 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun s => hc.bandFlow s y) 0
    show D r = (r : ℝ) • D 1
    rw [← map_smul, smul_eq_mul, mul_one]

/-- The tangent of the height is a clock of the slowed flow. -/
def clock : FlowClock hc.bandFlow hc.bandField where
  domain := univ
  time x := collarTime δ (H x)
  isFlow := hc.isFlowOf_bandFlow
  isOpen_domain := isOpen_univ
  mapsTo _ _ _ := mem_univ _
  contMDiffOn_time x _ := ((contDiffAt_collarTime (hc.abs_lt x x.2)).contMDiffAt.comp x
    ((hc.smooth.contMDiffAt (hc.isOpen.mem_nhds x.2)).comp x
      contMDiff_subtype_val.contMDiffAt)).contMDiffWithinAt
  time_flow x _ t := by rw [hc.time_bandFlow, add_comm]

/-- The level zero of a collar flowed out over the band. -/
def collar (q : hc.clock.Section × ℝ) : M := (hc.clock.flowOut q : hc.band)

/-- A point of the level zero in the manifold. -/
def levelPoint (y : hc.clock.Section) : M := (FlowClock.incl y : hc.band)

theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) ∞ hc.collar := fun q =>
  (FlowClock.isLocalDiffeomorph_flowOut q).comp (g := Subtype.val)
    (hg := hc.band.isLocalDiffeomorph_val _)

theorem injective_collar : Injective hc.collar := fun _ _ h =>
  FlowClock.injective_flowOut (Subtype.ext h)

theorem range_collar : range hc.collar = Ω := by
  show range (Subtype.val ∘ hc.clock.flowOut) = Ω
  rw [range_comp, FlowClock.range_flowOut]
  show Subtype.val '' (univ : Set hc.band) = Ω
  rw [image_univ, Subtype.range_coe]
  rfl

theorem height_levelPoint (y : hc.clock.Section) :
    H (hc.levelPoint y) = 0 := by
  have h : collarTime δ (H (hc.levelPoint y)) = 0 := y.2.2
  exact (collarHeight_collarTime (hc.abs_lt (hc.levelPoint y) (FlowClock.incl y).2)).symm.trans
    ((congrArg (collarHeight δ) h).trans (collarHeight_zero δ))

theorem height_collar (q : hc.clock.Section × ℝ) : H (hc.collar q) = collarHeight δ q.2 := by
  show H (hc.bandFlow q.2 (FlowClock.incl q.1)) = _
  rw [hc.height_bandFlow]
  show collarHeight δ (q.2 + collarTime δ (H (hc.levelPoint q.1))) = _
  rw [hc.height_levelPoint, show collarTime δ 0 = 0 by simp [collarTime], add_zero]

theorem collar_zero (y : hc.clock.Section) : hc.collar (y, 0) = hc.levelPoint y :=
  congrArg Subtype.val (hc.clock.isFlow.map_zero (FlowClock.incl y))

theorem range_levelPoint : range hc.levelPoint = {x ∈ Ω | H x = 0} := by
  refine subset_antisymm
    (range_subset_iff.2 fun y => ⟨(FlowClock.incl y).2, hc.height_levelPoint y⟩) ?_
  rintro x ⟨hx, h0⟩
  let y : {z : hc.band // z ∈ (univ : Set hc.band) ∧ collarTime δ (H z) = 0} :=
    ⟨⟨x, hx⟩, mem_univ _, show collarTime δ (H x) = 0 by simp [collarTime, h0]⟩
  exact ⟨y, rfl⟩

theorem isEmbedding_levelPoint : Topology.IsEmbedding hc.levelPoint :=
  Topology.IsEmbedding.subtypeVal.comp FlowClock.isEmbedding_incl

theorem contMDiff_levelPoint : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ hc.levelPoint :=
  contMDiff_subtype_val.comp FlowClock.contMDiff_incl

/-- A map into the level zero is smooth where it is smooth in the manifold. -/
theorem contMDiffAt_of_levelPoint {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] {g : P → hc.clock.Section} {a : P}
    (hg : ContMDiffAt J (𝓡 (n + 1)) ∞ (hc.levelPoint ∘ g) a) :
    ContMDiffAt J (𝓡 n) ∞ g a :=
  FlowClock.contMDiffAt_of_incl ((hc.band.isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
    (Topology.IsInducing.subtypeVal.continuousAt_iff.2 hg.continuousAt) hg)

end IsFlowCollar

end Canon
