/-
The solution near a rigid one that follows a curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurvatureMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLineEquations
import Canon.Lemmas.SeibergWitten.VortexSurface.CylinderClocks
import Canon.Lemmas.SeibergWitten.VortexSurface.OfficialNumber

/-!
# The solution for a line

A rigid solution for moving one-forms follows a curve.  It is the only one with its clock in a
region that is given by the clocks and by the flux.  So the equations for data for monopole Floer
homology near these one-forms have exactly one solution there.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.fluxRegion L`: the region of the line `L`.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.isOnlyIn_jointRegion`: the exact solution is the only one.
* `FurtherProofs.MonopoleKnot.DataPath.CurveEquations.eventually_exists_isOnlySolution`: **the
  solution** for data near the one-forms.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot FurtherProofs.AdmissibleFloer SpincBundle

/-- A rigid solution for a datum is one for the data on a path of exact one-forms. -/
theorem exists_isRigidLine_exactPath {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] {P : DataPath Y} {s : ℝ} {w : ℝ → Y → Fin 3 → ℝ} {S : ℝ} {m : ℕ}
    {b : Fin m → ℝ → ℝ} {η : Fin m → Y → Fin 3 → ℝ} {x y : MonopoleFloer.Field Y}
    {z : ℝ → MonopoleFloer.Field Y} (h : (P.datum s).IsRigidLine w S b η x y z)
    {l : ℝ → Y → Fin 3 → ℝ} (hl : IsSmoothFunctionFamily l) (u : ℝ) :
    ∃ h' : ((P.exactPath s hl).datum u).IsRigidLine w S b η x y z, ∀ {H : Type}
      [NormedAddCommGroup H] [NormedSpace ℝ H]
      (Q : TameFamily (P.datum s).isLocalFrameOn (P.datum s).field H) {B},
        h.IsOnlyIn Q B → h'.IsOnlyIn Q B :=
  ⟨⟨h.neg_half_le, h.contMDiff_form, h.isTame, h.eq_left, h.eq_right, h.isNondegenerate_left,
    h.isNondegenerate_right, h.contDiff_weight, h.hasCompactSupport_weight, h.contMDiff_test,
    h.isMovingLine, h.tendsto_atTop, h.flow_eq, h.isRigidWith⟩,
    fun _ _ hB v hv hvc hBv hd ⟨e, θ, x', y', z', hz, hg⟩ => hB v hv hvc hBv hd ⟨e, θ, x', y', z',
      ⟨hz.tendsto_term, hz.contMDiff_form, hz.form_eq_zero, hz.tendsToPath_form, hz.isStationary,
        hz.isNearPair, hz.isPerturbedLine, hz.tendsToField, hz.exists_hasDegree⟩, hg⟩⟩

section Line

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s : ℝ} {Λ κ Q : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Fin 2 → GradedLabel A}
  {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ} {r R E₀ h a ε E C v α v' : ℝ}
  {ξ₁ : Y → Fin 3 → ℝ} {k : κ} {q : Q}
  (L : (P.datum s).CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q)

/-- This is negative for paths whose flux through the velocity of the one-forms is near that of the
exact solution. -/
def fluxRegion (z : ℝ → MonopoleFloer.Field Y) : ℝ :=
  ((P.datum s).velocityFlux L.primitive z - (P.datum s).velocityFlux L.primitive L.path) ^ 2 - R ^ 2

/-- The exact solution `L.path` as a solution on the moving cylinder. -/
theorem exists_isRigidLine_curvePath : ∃ h : (P.datum s).IsRigidLine
      (fun t => (curvePath L).form ((curveTime L).toFun t)) ((curveTime L).bound + 21)
        (fun _ : Fin 1 => (ρ k).1) (fun _ => η k) L.left L.right L.path,
    ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
      (Q : TameFamily (P.datum s).isLocalFrameOn (P.datum s).field H) {B},
        L.isRigidLine.IsOnlyIn Q B → h.IsOnlyIn Q B := by
  rw [form_curveTime, bound_curveTime]
  exact ⟨L.isRigidLine, fun _ _ h => h⟩

/-- The velocity of the one-forms has bounded support. -/
private theorem velocity_eq_zero (t : ℝ) (ht : L.time + 1 ≤ |t|) :
    (fun y => deriv (fun t => L.primitive t y) t) = 0 := by
  rcases le_abs.1 ht with ht | ht
  · have h1 : L.primitive =ᶠ[𝓝 t] fun _ => ξ₁ :=
      (eventually_gt_nhds (show L.time < t by linarith)).mono fun s hs => L.eq_right hs.le
    exact funext fun y => (h1.fun_comp (· y)).deriv_eq.trans (deriv_const t _)
  · have h1 : L.primitive =ᶠ[𝓝 t] fun _ => L.primitive (-L.time) :=
      (eventually_lt_nhds (show t < -L.time by linarith)).mono fun s hs => L.eq_left hs.le
    exact funext fun y => (h1.fun_comp (· y)).deriv_eq.trans (deriv_const t _)

/-- The region of a line is given by a condition. -/
theorem isCondition_fluxRegion :
    ((curvePath L).line (curveTime L)).theory.IsCondition fun (_ : Unit) v =>
      fluxRegion L (((curvePath L).datum 0).pathEquiv.symm v).2 :=
  (isCondition_curvatureFlux (P := curvePath L) (fun _ => rfl) (L := curveTime L) (Λ := Unit)
    (α := fun _ t y => deriv (fun t => L.primitive t y) t)
    (L.isSmooth.deriv.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    fun _ => velocity_eq_zero L).comp
      (f := fun y => (y.2 - (P.datum s).velocityFlux L.primitive L.path) ^ 2 - R ^ 2) (by fun_prop)

section Region

variable (hη : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η j))
include hη

/-- The region which is given by the clocks and by the flux is given by a condition. -/
theorem isCondition_jointRegion :
    ((curvePath L).line (curveTime L)).theory.IsCondition fun (_ : Unit) v =>
      jointRegion (∑ j ∈ J, ((P.datum s).curvatureMeans ρ η
        (((curvePath L).datum 0).pathEquiv.symm v).2 j - c q 0 j) ^ 2 - r)
          (fluxRegion L (((curvePath L).datum 0).pathEquiv.symm v).2) := by
  have h1 (j : κ) : ((curvePath L).line (curveTime L)).theory.IsCondition fun (_ : Unit) v =>
      (P.datum s).curvatureMeans ρ η (((curvePath L).datum 0).pathEquiv.symm v).2 j := by
    have h1 := isCondition_curvatureMeans (P := curvePath L) (fun _ => rfl) (L := curveTime L)
      (w := ρ) (φ := fun _ : Unit => 0) (hη j) contDiff_const (by simp)
    simp only [add_zero] at h1
    exact h1
  have h2 : ((curvePath L).line (curveTime L)).theory.IsCondition fun (_ : Unit) v =>
      ∑ j ∈ J, ((P.datum s).curvatureMeans ρ η
        (((curvePath L).datum 0).pathEquiv.symm v).2 j - c q 0 j) ^ 2 - r := by
    simp only [← Finset.sum_coe_sort J]
    exact (Theory.IsCondition.sum fun j : J => (h1 j).comp
      (f := fun y => (y.2 - c q 0 j) ^ 2) (by fun_prop)).comp (f := fun y => y.2 - r)
        (by fun_prop)
  exact (h2.prodMk (isCondition_fluxRegion L)).comp (f := fun y => jointRegion y.2.1 y.2.2)
    (contDiff_jointRegion.comp contDiff_snd)

/-- The region which is given by the clocks and by the flux, for paths. -/
theorem isPathCondition_jointRegion : (P.datum s).IsPathCondition fun z =>
    jointRegion (∑ j ∈ J, ((P.datum s).curvatureMeans ρ η z j - c q 0 j) ^ 2 - r)
      (fluxRegion L z) := by
  intro y y₀ g h1 h2 h3
  have h4 (j : κ) := SliceDatum.isPathCondition_curvatureMeans (D := P.datum s) (ρ := ρ) (hη j) y
    y₀ g h1 h2 h3
  have h5 := SliceDatum.isPathCondition_curvatureFlux (D := P.datum s) L.isSmooth.deriv
    (velocity_eq_zero L) y y₀ g h1 h2 h3
  exact (contDiff_jointRegion.continuous.tendsto _).comp
    (((tendsto_finsetSum J fun j _ => ((h4 j).sub_const (c q 0 j)).pow 2).sub_const r).prodMk_nhds
      (((h5.sub_const ((P.datum s).velocityFlux L.primitive L.path)).pow 2).sub_const (R ^ 2)))

end Region

/-- **The exact solution is the only one** in this region. -/
theorem isOnlyIn_jointRegion {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : TameFamily (P.datum s).isLocalFrameOn (P.datum s).field H) :
    L.isRigidLine.IsOnlyIn Q fun z =>
      jointRegion (∑ j ∈ J, ((P.datum s).curvatureMeans ρ η z j - c q 0 j) ^ 2 - r)
        (fluxRegion L z) :=
  fun v hv hvc hB => L.isOnlyIn Q v hv hvc (max_le_iff.2 (nonpos_of_jointRegion_nonpos hB))

variable (hR : 0 < R) (hJ : ∑ j ∈ J, ((P.datum s).curvatureMeans ρ η L.path j - c q 0 j) ^ 2 < r)
include hR hJ

/-- The exact solution lies in this region. -/
theorem jointRegion_path_neg :
    jointRegion (∑ j ∈ J, ((P.datum s).curvatureMeans ρ η L.path j - c q 0 j) ^ 2 - r)
      (fluxRegion L L.path) < 0 :=
  jointRegion_neg_iff.2 ⟨sub_neg.2 hJ, by simpa [fluxRegion] using pow_pos hR 2⟩

variable {L} (hη : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η j))
  {X : ℕ → (P.datum s).LabelledDatum lab a} (S : CurveEquations L X)
  {τ : ∀ n, (X n).toChange.datum.CriticalClass}
  (hτ : ∀ r > 0, ∀ᶠ n in atTop, ∃ y, (τ n).IsRepresentedBy y ∧
    IsNearPair (P.datum s).isLocalFrameOn (P.datum s).field 0 r y L.right)
include hη hτ

/-- **The solution for a line.** All solutions in its region with its clock are regular, and
equivalent to one of them. -/
theorem CurveEquations.eventually_exists_isOnlySolution : ∀ᶠ n in atTop,
    let V := curveEnds L (S.early n) (X n)
    let T (v : ℝ × Y → PairSpace) :=
      (P.datum s).curvatureMeans ρ η (((curvePath L).datum 0).pathEquiv.symm v).2
    let C v := T v k - (P.datum s).curvatureMeans ρ η L.path k
    let b v := jointRegion (∑ j ∈ J, (T v j - c q 0 j) ^ 2 - r)
      (fluxRegion L (((curvePath L).datum 0).pathEquiv.symm v).2)
    (∀ v, ((), v) ∈ ((S.family n).problem fun _ => C).solutions (Ends.ofDimension V
      ((S.family n).problem fun _ => C) (Continuation.limits (S.generator n) (τ n)) 0) → b v < 0 →
        ((S.family n).problem fun _ => C).IsRegular ((), v)) ∧
    ∃ u, (S.family n).IsOnlySolution (withLimits (Ends.toEnd V)
      (Continuation.limits (S.generator n) (τ n))) C b u := by
  obtain ⟨hL, hL'⟩ := exists_isRigidLine_curvePath L
  obtain ⟨hL₁, hL₁'⟩ := exists_isRigidLine_exactPath hL L.isSmooth 0
  obtain ⟨H, _, _, _, Q', e, θ, he, -, hθ, hθ0, hF⟩ := S.exists_isSmallChange
  obtain ⟨z, -, h1⟩ := DataPath.exists_eventually_isOnlySolution (P := curvePath L)
    (L := curveTime L) (fun _ => rfl) Q' hL₁ (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ) he
    (hr := fun n => (S.early n).isRegular) (d := fun n => (S.early n).orientation)
    (hr' := fun n => (X n).isRegular) (d' := fun n => (X n).orientation)
    (fun n => (S.isRegularOver n).hasRegularEnds.toIsCylindrical) hF
    (fun n t ht => (hθ n).2 t ((bound_curveTime L).symm.trans_le ht)) (a := S.generator) (a' := τ)
    (fun r hr => (S.eventually_isNearPair r hr).and (hτ r hr)) (fun n => (hθ n).1) hθ0
    (isCondition_jointRegion L hη) (isPathCondition_jointRegion L hη)
    (hL₁' Q' (hL' Q' (isOnlyIn_jointRegion L Q'))) (jointRegion_path_neg L hR hJ)
    (β := fun _ => 0) tendsto_const_nhds
  simp only [sub_zero] at h1
  exact h1.mono fun n hn => ⟨hn.2.1, _, hn.2.2⟩

end Line

end FurtherProofs.MonopoleKnot.DataPath
