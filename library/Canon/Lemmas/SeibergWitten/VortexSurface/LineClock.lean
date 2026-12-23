/-
The clock on a cylinder whose metric does not move.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FlowLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Curvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Means
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# The clock on a cylinder

A path of data whose frames do not change gives an ordinary cylinder, but the equations on it may
move. Gauge transformations and smooth fields are those of the cylinder, and the mean of the
curvature, which serves as a clock, is a condition.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.cylinderNeck`: the cylinder as a neck.

## Main results

* `FurtherProofs.MonopoleKnot.isCondition_pi`: finitely many conditions.
* `FurtherProofs.MonopoleKnot.SliceDatum.isCondition_curvatureMean`: the means of the curvature on
  a cylinder are conditions.
* `FurtherProofs.MonopoleKnot.SliceDatum.isField_pathEquiv`: paths that converge at both ends.
* `FurtherProofs.MonopoleKnot.DataPath.gauge_line`: gauge transformations.
* `FurtherProofs.MonopoleKnot.DataPath.isSmooth_line`: smooth fields.
* `FurtherProofs.MonopoleKnot.DataPath.isCondition_clock`: the clocks are a condition.
-/

open Filter Manifold MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Finitely many conditions at once. -/
theorem isCondition_pi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ X H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {m : ℕ} {C : Fin m → Λ → (M → V) → ℝ} (hC : ∀ i, 𝒯.IsCondition (C i)) :
    𝒯.IsCondition fun l A i => C i l A where
  eq_of_isGaugeEquivalent l hA h := funext fun i => (hC i).eq_of_isGaugeEquivalent l hA h
  exists_contDiff hA := by
    choose c hc h using fun i => (hC i).exists_contDiff hA
    exact ⟨fun y i => c i y, contDiff_pi.2 hc, fun l J w hJ => funext fun i => h i l J w hJ⟩
  exists_isCompact := by
    choose K hK h using fun i => (hC i).exists_isCompact
    refine ⟨⋃ i, K i, isCompact_iUnion hK, fun l A hA ε hε => ?_⟩
    choose δ hδ h using fun i => h i l A hA ε hε
    obtain ⟨r, hr, hrδ⟩ := Pi.exists_forall_pos_add_lt (x := 0) hδ
    have hrδ (i : Fin m) : r < δ i := by simpa using hrδ i
    exact ⟨r, hr, fun l' A' hA' hl hx => (pi_norm_lt_iff hε).2 fun i => h i l' A' hA'
      (hl.trans (hrδ i)) fun x hxi => (hx x (mem_iUnion_of_mem i hxi)).trans (hrδ i)⟩

/-- **The means of the curvature** on a cylinder are conditions. -/
theorem SliceDatum.isCondition_curvatureMean (D : SliceDatum) {b : ℝ → ℝ} (hb : Continuous b)
    (hb' : HasCompactSupport b) {η : D.Slice → Fin 3 → ℝ}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) :
    D.spinc.theory.IsCondition fun (_ : Unit) v =>
      curvatureMean D.isLocalFrameOn D.field b η (D.pathEquiv.symm v).2 :=
  SpincBundle.Neck.isCondition_mean (N := D.neck) (D.isInvariantFunction_curvature hη) hb hb'
    (subset_univ _)

/-- **Paths that converge at both ends** are bounded fields on the cylinder. -/
theorem SliceDatum.isField_pathEquiv (D : SliceDatum) {x y : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)
    (hx : TendsToField D.frame atBot z x) (hy : TendsToField D.frame atTop z y) :
    D.spinc.theory.IsField (D.pathEquiv (0, z)) := by
  have hs := isSmoothField_slice hz
  have hx0 := hx.isSmoothField D.isLocalFrameOn hs
  have hy0 := hy.isSmoothField D.isLocalFrameOn hs
  obtain ⟨C, hC⟩ := exists_norm_le_of_eventually hz.1.continuous hx0.1.continuous
    hy0.1.continuous (hx.1 [] 1 one_pos) (hy.1 [] 1 one_pos)
  obtain ⟨K, hK⟩ := exists_norm_le_of_eventually hz.2.continuous hx0.2.continuous
    hy0.2.continuous (hx.2 [] 1 one_pos) (hy.2 [] 1 one_pos)
  exact ⟨isSmooth_pathEquiv.2 (contMDiff_const.prodMk_space (hz.1.prodMk_space hz.2)), C + K,
    fun p => (D.norm_pathEquiv_le z p).trans (add_le_add (hC _ _) (hK _ _))⟩

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  (hP : ∀ t, P.frame t = P.frame 0) {s s' : ℝ} {L : TimeLine s s'}
include hP

/-- **Gauge transformations** on a cylinder whose metric does not move. -/
theorem gauge_line (g : ℝ × Y → ℂ) (v : ℝ × Y → PairSpace) :
    gauge (P.lineFrame L) g v = gauge (P.datum 0).metric.cylinder g v := by
  have h (i : Fin 4) (p : ℝ × Y) :
      (P.lineFrame L).frame i p = (P.datum 0).metric.cylinder.frame i p :=
    ((P.comp L.contDiff).frame_stretchAt 0 i p).trans
      (congrArg (fun e => cylinderFrame e i p) (hP _))
  funext x
  refine WithLp.ofLp_injective 2 (Prod.ext (congrArg ((v x).fst - ·) (PiLp.ext fun i => ?_)) rfl)
  exact congrArg (fun z : ℂ => ((g x)⁻¹ * z).im) (congrArg (mfderiv _ 𝓘(ℝ, ℂ) g x) (h i x))

variable (L) in
/-- The cylinder as a neck. -/
def cylinderNeck : (P.line L).Neck where
  datum := P.datum 0
  times := univ
  map := .ofSet univ isOpen_univ
  source_map := univ_prod_univ.symm
  isIdentification_plus := ((P.comp L.contDiff).isIdentification_lineSpinors (Q := P) rfl
    isOpen_univ (s := 0) fun _ _ => hP _).1
  isIdentification_minus := ((P.comp L.contDiff).isIdentification_lineSpinors (Q := P) rfl
    isOpen_univ (s := 0) fun _ _ => hP _).2

/-- **Smooth fields** on a cylinder whose metric does not move. -/
theorem isSmooth_line {v : ℝ × Y → PairSpace} :
    (P.line L).pairs.IsSmooth v ↔ (P.datum 0).spinc.pairs.IsSmooth v := by
  have h := (cylinderNeck hP L).isIdentification_pairs
  exact MetricBundle.isSmooth_iff.trans ((forall_congr' fun x =>
    (h.isSmoothAt_comp_iff (f := v) (mem_univ x)).symm).trans MetricBundle.isSmooth_iff.symm)

/-- **Paths that converge at both ends** are bounded fields. -/
theorem isField_pathEquiv {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) (hx : TendsToField (P.frame 0) atBot z x)
    (hy : TendsToField (P.frame 0) atTop z y) :
    (P.line L).theory.IsField ((P.datum 0).pathEquiv (0, z)) :=
  have h := (P.datum 0).isField_pathEquiv hz hx hy
  ⟨(isSmooth_line hP).2 h.1, h.2⟩

variable {m : ℕ} {b : Fin m → ℝ → ℝ} (hb : ∀ i, Continuous (b i))
  (hb' : ∀ i, HasCompactSupport (b i)) {η : Fin m → Y → Fin 3 → ℝ}
  (hη : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i)) (z : ℝ → MonopoleFloer.Field Y)
include hb hb' hη

/-- **The clocks are a condition.** -/
theorem isCondition_clock : (P.line L).theory.IsCondition fun _ : Unit => P.clock b η z := by
  refine isCondition_pi fun i => ?_
  have h := SpincBundle.Neck.isCondition_mean (N := cylinderNeck hP L)
    ((P.datum 0).isInvariantFunction_curvature (hη i)) (hb i) (hb' i) (subset_univ _)
  exact h.comp (f := fun q => q.2 - _) (by fun_prop)

end DataPath

end FurtherProofs.MonopoleKnot
