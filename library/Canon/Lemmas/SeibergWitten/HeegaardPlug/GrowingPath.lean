/-
Monopole data for paths of exact fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ZeroDilation
import Canon.Lemmas.SeibergWitten.LargeField.ZerosIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFramePath

/-!
# The data of a growing path

The fields of a growing path are perturbations of the monopole equations, as they are the curls of
the one-forms. Their zeros are a null set, so the curvature of the vacua, and the energy of the
connection zero, are determined by the field.

## Main results

* `SeibergWitten.HeegaardPlug.IsGrowing.exists_dataPath`: the path of data, in the opposite frames.
* `SeibergWitten.HeegaardPlug.ExactField.IsZeroEnergy.eq`: the energy of the connection zero is
  unique.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Smooth

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {F : ℝ → ExactField o} {m : ℝ → ℝ}

/-- An exact field is the curl of its one-form. -/
theorem ExactField.exactForm_eq (F : ExactField o) :
    exactForm F.isFrame (fun x k => F.form x fun _ => F.frame k x) = F.field :=
  funext fun x => funext fun k =>
    frameCurl_eq_of_extDeriv_apply F.isSmoothForm F.extDeriv_apply k x

/-- The components of the one-forms of a growing path are smooth. -/
theorem IsGrowing.isSmoothFunctionFamily_form (hF : IsGrowing F m) :
    IsSmoothFunctionFamily fun t x k => (F t).form x fun _ => (F t).frame k x :=
  contMDiff_pi_space.2 fun k => (ContMDiff.sum fun j _ =>
    (hF.contMDiff_frame k j).mul (hF.contMDiff_form j)).congr fun _ =>
      apply_eq_sum_frameMatrix_mul (F 0).isFrame _ _ k

/-- The components of the fields of a growing path are smooth. -/
theorem IsGrowing.isSmoothFunctionFamily_field (hF : IsGrowing F m) :
    IsSmoothFunctionFamily fun t => (F t).field := by
  have hE : IsFrameFamily fun t => (F t).frame := ⟨_, (F 0).isFrame, hF.contMDiff_frame⟩
  have h := hE.frameCurl (he := fun t => (F t).isFrame) hF.isSmoothFunctionFamily_form
  exact h.congr fun p => (congrFun (F p.1).exactForm_eq p.2).symm

end Smooth

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {F : ℝ → ExactField o} {m : ℝ → ℝ}

/-- **The data of a growing path.** -/
theorem IsGrowing.exists_dataPath (hF : IsGrowing F m) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ x, n x ≠ 0) :
    ∃ Q : DataPath M, Q.direction = n ∧ (∀ t, Q.form t = (F t).field) ∧
      ∀ t k x, Q.frame t k x = -(F t).frame k x := by
  let P : DataPath M :=
    { frame := fun t => (F t).frame
      isLocalFrameOn := fun t => (F t).isFrame
      contMDiff_frame := hF.contMDiff_frame
      direction := n
      contMDiff_direction := hn
      direction_ne_zero := hn0
      form := fun t => (F t).field
      contMDiff_form := hF.isSmoothFunctionFamily_field
      isTame := fun t => by
        borelize M
        have h1 : exactPerturbation (F t).isFrame (fun x k => (F t).form x fun _ =>
            (F t).frame k x) = fun _ => ((F t).field, 0) :=
          funext fun _ => Prod.ext (F t).exactForm_eq rfl
        exact h1 ▸ isTame_exactPerturbation (hF.isSmoothFunctionFamily_form.contMDiff t) }
  exact ⟨P.opposite, rfl, fun _ => rfl, fun _ _ _ => rfl⟩

omit [T2Space M] in
/-- Mild zeros are a null set. -/
theorem ExactField.HasMildZeros.ae_ne_zero [MeasurableSpace M] [BorelSpace M] {F : ExactField o}
    (hF : F.HasMildZeros) : ∀ᵐ x ∂frameVolume F.frame, F.field x ≠ 0 := by
  borelize M
  have := isFiniteMeasure_frameVolume F.isFrame
  obtain ⟨C, p, hp, hC⟩ := hF.exists_volume_le
  exact (ae_pos_of_rpow (by linarith) hC).mono fun x hx h => by simp [h] at hx

/-- **The energy of the connection zero** is determined by the field. -/
theorem ExactField.IsZeroEnergy.eq {F : ExactField o} (hF : F.HasMildZeros) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ x, n x ≠ 0) {c c' : ℝ}
    (hc : F.IsZeroEnergy n c) (hc' : F.IsZeroEnergy n c') : c = c' := by
  borelize M
  obtain ⟨A, τ, hA, -, hc⟩ := hc
  obtain ⟨A', τ', hA', -, hc'⟩ := hc'
  obtain ⟨_, _, -, h1⟩ := F.exists_isVacuumData
    (LargeField.isSmoothFunctionFamily_const hn) fun _ => hn0
  rw [← hc, ← hc', VortexLine.energy, VortexLine.energy]
  congr 1
  refine integral_congr_ae (hF.ae_ne_zero.mono fun x hx => ?_)
  obtain ⟨y, hy⟩ := (h1 0 x hx).1
  simp only [← hA.starCurvature_eq hx hy, hA'.starCurvature_eq hx hy]

end SeibergWitten.HeegaardPlug
