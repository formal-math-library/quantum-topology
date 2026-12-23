/-
Changes of data at near times of a path whose perturbations are near the one-forms of the path.
-/
import Canon.Lemmas.MonopoleFloer.Limits.HillFamily
import Canon.Lemmas.MonopoleFloer.Lines.HillData
import Canon.Lemmas.MonopoleFloer.Lines.Moving
import Canon.Lemmas.MonopoleFloer.Push.Perturbation

/-!
# Near changes

A datum of a path of data has the one-form of the path as its perturbation.  Another perturbation is
near it if its values are.  Data with hills near the changed datum are near, too.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.Change.comp c c'`: one change after the other.
* `FurtherProofs.MonopoleKnot.SliceDatum.Change.enlarge c X`: more allowed pairs.
* `FurtherProofs.MonopoleKnot.DataPath.IsNearChange P ρ c`: near changes.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsNearChange.eventually_comp`: data with hills.
-/

open Filter Manifold MonopoleFloer Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- One change after the other.  Only the last one counts. -/
def SliceDatum.Change.comp {D : SliceDatum} (c : D.Change) (c' : c.datum.Change) : D.Change where
  perturbation := c'.perturbation
  isTame := c'.isTame
  allowed := c'.allowed
  gaugeField_mem := c'.gaugeField_mem

/-- The same perturbation with more allowed pairs. -/
def SliceDatum.Change.enlarge {D : SliceDatum} (c : D.Change) {hr : c.datum.IsRegular} {d}
    (X : (hr.counted d).Enlargement) : D.Change where
  perturbation := c.perturbation
  isTame := c.isTame
  allowed := X.allowed
  gaugeField_mem := X.gaugeField_mem

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- The perturbation of the changed datum is near the one-form of the path, up to `ρ`. -/
def IsNearChange (ρ : ℝ) {s : V} (c : (P.datum s).Change) : Prop :=
  ∀ x : MonopoleFloer.Field Y, IsSmoothField x → P.IsNearForm s ρ x (c.perturbation x)

variable {P} {s : V}

theorem IsNearChange.mono {ρ ρ' : ℝ} {c : (P.datum s).Change} (h : P.IsNearChange ρ c)
    (hρ : ρ ≤ ρ') : P.IsNearChange ρ' c := fun x hx =>
  (h x hx).trans (mul_le_mul_of_nonneg_right hρ (by positivity))

/-- **Data with hills** near a near change are near. -/
theorem IsNearChange.eventually_comp {ρ ρ' : ℝ} {c : (P.datum s).Change}
    (h : P.IsNearChange ρ c) (hρ : ρ < ρ') {k : ℝ → ℝ} {K K' : ℝ} (hk : IsHillProfile k K K')
    {p : Y} {σ : BlownUp Y → ℂ} (Q : c.datum.Push p σ k) :
    ∀ᶠ n in atTop, ∀ A, P.IsNearChange ρ' (c.comp (Q.change n A)) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have he := P.isLocalFrameOn s
  have hQ := Q.tendsToPerturbation hk
  obtain ⟨C, hC⟩ := Q.family.exists_fieldNorm_le
  obtain ⟨B, hB⟩ := hQ.exists_fieldNorm_radialTerm_le
  have h1 : Tendsto (fun n => C * ‖Q.small n‖ + B * Q.radius n) atTop (𝓝 0) := by
    simpa using (hQ.tendsto_parameter.norm.const_mul C).add (hQ.tendsto_radius.const_mul B)
  filter_upwards [h1.eventually_le_const (sub_pos.2 hρ)] with n hn A x hx
  let w : MonopoleFloer.Field Y := c.perturbation x
  let w₁ : MonopoleFloer.Field Y := Q.family.map (Q.small n) x
  let w₂ : MonopoleFloer.Field Y := radialTerm (P.frame s) (fun x => k (x / Q.radius n ^ 2)) x
  let f : MonopoleFloer.Field Y := (P.form s, 0)
  have hf : IsSmoothField f := P.isSmoothField_form s
  have h2 : IsSmoothField w := isSmoothField_apply c.isTame.smooth hx
  have h3 : IsSmoothField w₁ := isSmoothField_apply (Q.family.isTame (Q.small n)).smooth hx
  have h4 : IsSmoothField w₂ := isSmoothField_apply (isSmoothMap_radialTerm he
    (κ := fun x => k (x / Q.radius n ^ 2)) (hQ.contDiff.comp (contDiff_id.div_const _))) hx
  have h5 : w + w₁ + w₂ - f = w - f + w₁ + w₂ := by abel
  have h6 : IsSmoothField (w - f) := ⟨h2.1.sub hf.1, h2.2.sub hf.2⟩
  refine (congrArg (fun w => fieldNorm (P.frame s) 0 (w - f))
    (congrFun (hQ.eq_add n) x)).trans_le ?_
  refine (congrArg (fieldNorm (P.frame s) 0) h5).trans_le ?_
  refine (fieldNorm_add_le he 0 ⟨h6.1.add h3.1, h6.2.add h3.2⟩ h4).trans ((add_le_add
    ((fieldNorm_add_le he 0 h6 h3).trans (add_le_add (h x hx) (hC _ x hx))) (hB n x)).trans ?_)
  have h7 : 0 ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame s)) := Real.sqrt_nonneg _
  have h8 : 0 ≤ B * Q.radius n := (Real.sqrt_nonneg _).trans (hB n x)
  change ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame s)) + 1) +
    C * ‖Q.small n‖ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame s)) + 1) + B * Q.radius n ≤
      ρ' * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame s)) + 1)
  nlinarith

end DataPath

end FurtherProofs.MonopoleKnot
