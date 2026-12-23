/-
Short steps along a path of data keep the monopoles of small values.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearEquations
import Canon.Lemmas.MonopoleFloer.Levels.ReducibleDegree
import Canon.Lemmas.MonopoleFloer.Lines.LowChange
import Canon.Lemmas.MonopoleFloer.Lines.ShortSteps

/-!
# Short steps and data of small values

On a short step along a path of data the value hardly rises from one limit of a solution to the
other one. So solutions lead from monopoles of small values to monopoles of small values, if the
bound grows by any positive number.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_keepsNear`
-/

open Manifold MonopoleFloer SeibergWitten
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- In torsion classes, gauge transformations do not change the values. -/
private theorem SliceDatum.value_gaugeField {D : SliceDatum}
    (hf : HasFlatConnection D.isLocalFrameOn D.field) {g : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (k : ℤ) :
    D.value (gaugeField D.isLocalFrameOn D.field g x) k = D.value x k := by
  have h : D.functional (gaugeField D.isLocalFrameOn D.field g x) = D.functional x := by
    rw [functional, functional, D.isTame.exists_gradient.choose_spec.1 g hg x hx,
      chernSimonsDirac_gaugeField_of_hasFlatConnection D.contMDiff_field D.field_ne_zero hf hg hx]
  rw [value, value, h]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Torsion classes at different points of a family. -/
theorem DataPath.hasFlatConnection {P : DataPath Y V} {s t : V}
    (h : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field) :
    HasFlatConnection (P.datum t).isLocalFrameOn (P.datum t).field := by
  have hL : ContDiff ℝ ∞ fun τ : ℝ => s + τ • (t - s) := by fun_prop
  have h1 := hasFlatConnection_of_eq (P := P.comp hL) (P' := P.comp hL) (s := 0) (t := 1) rfl
  change HasFlatConnection (P.datum (s + (0 : ℝ) • (t - s))).isLocalFrameOn
    (P.datum (s + (0 : ℝ) • (t - s))).field → HasFlatConnection
      (P.datum (s + (1 : ℝ) • (t - s))).isLocalFrameOn (P.datum (s + (1 : ℝ) • (t - s))).field at h1
  rw [zero_smul, add_zero, one_smul, add_sub_cancel] at h1
  exact h1 h

/-- **Short steps keep data of small values**, if the bound grows by `ε`. -/
theorem DataPath.exists_forall_keepsNear (P : DataPath Y V) (t : V) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ {s s'} {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
      (hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q)
      (hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q') {α α' : ℝ}, α + ε ≤ α' →
        P.KeepsNear t ρ n ((P.datum s).lowChange hq α) ((P.datum s').lowChange hq' α') := by
  obtain ⟨ρ, hρ, h⟩ := P.exists_forall_value_le_add t n hε
  refine ⟨ρ, hρ, fun {s s' q q'} hq hq' {α α'} hα {L} hL {Q} hQ hT => ?_⟩
  intro u v x hv hvx hx hax
  rintro (⟨⟩ | ⟨⟩)
  · exact hax (.inl ()) (by norm_num)
  · intro hf
    have hf' := hasFlatConnection (t := s) hf
    obtain ⟨g, hg, hlt⟩ := hax (.inl ()) (by norm_num) hf'
    have h1 := h L hL (SpincBundle.Ends.isShift_late _ _) hT hv.isField
      (fun z => hQ ▸ congrFun hv.equation_eq_zero z) hvx fun k => (hx k).smooth
    have h2 := SliceDatum.value_gaugeField (D := (P.datum s).perturb hq) hf' hg
      (hx (.inl ())).smooth 0
    have h3 := SliceDatum.value_gaugeField (D := (P.datum s').perturb hq') hf
      (const_mem_gaugeGroup norm_one) (hx (.inr ())).smooth 0
    exact ⟨_, const_mem_gaugeGroup norm_one,
      (h3.trans_le h1).trans_lt ((add_lt_add_left (h2.symm.trans_lt hlt) ε).trans_le hα)⟩

end FurtherProofs.MonopoleKnot
