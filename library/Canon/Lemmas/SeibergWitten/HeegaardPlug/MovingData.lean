/-
Data for the monopole equations of a stopped field.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DataPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedField

/-!
# Data for a stopped field

The multiples of the one-forms of a moving field, stopped at late times, are paths of data for the
monopole equations on a three-manifold, as those that count solutions of moving equations.

## Main result

* `SeibergWitten.HeegaardPlug.IsMovingField.exists_dataPath`: these data.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [T2Space M] [CompactSpace M]

variable {F : ℝ → ExactField o} {A : Set M} {G G' : ExactField o}

/-- **Data for a stopped field**: the frame does not move, and the one-form is a multiple. -/
theorem IsMovingField.exists_dataPath (hF : IsMovingField F A G G') {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ y, n y ≠ 0) (r R : ℝ) :
    ∃ P : DataPath M, (∀ t, P.frame t = G.frame) ∧ P.direction = n ∧
      ∀ t, P.form t = r • stoppedField F G G' R t := by
  borelize M
  have he := G.isFrame
  have hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, ∑ k, n y k • G.frame k y⟩ : TangentBundle (𝓡 3) M)) :=
    .sum_section fun k _ => (contMDiff_pi_space.1 hn k).smul_section
      (contMDiffOn_univ.1 (he.contMDiffOn k))
  have hu0 (y : M) : ∑ k, n y k • G.frame k y ≠ 0 := fun h => hn0 y <| funext <|
    Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ y)) _ h
  have hs := hF.isSteady.1.contMDiff
  have hc (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
    fun p : ℝ × M => Real.smoothTransition (f p.1) :=
      (Real.smoothTransition.contDiff.comp hf).contMDiff.comp contMDiff_fst
  refine ⟨{
    frame := fun _ => G.frame
    isLocalFrameOn := fun _ => he
    contMDiff_frame := fun i j => contMDiff_const.congr fun p => he.coeff_self (mem_univ p.2) j i
    direction := n
    contMDiff_direction := hn
    direction_ne_zero := hn0
    form := fun t => r • stoppedField F G G' R t
    contMDiff_form := ?_
    isTame := fun t => ?_ }, fun _ => rfl, rfl, fun _ => rfl⟩
  · have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × M =>
        Real.smoothTransition (-p.1 - R) • (G.field p.2 - (F p.1).field p.2) :=
      (hc (fun t => -t - R) (by fun_prop)).smul ((G.contMDiff.comp contMDiff_snd).sub hs)
    have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × M =>
        Real.smoothTransition (p.1 - R) • (G'.field p.2 - (F p.1).field p.2) :=
      (hc (fun t => t - R) (by fun_prop)).smul ((G'.contMDiff.comp contMDiff_snd).sub hs)
    have h3 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun _ : ℝ × M => r := contMDiff_const
    exact h3.smul ((hs.add h1).add h2)
  · let a := Real.smoothTransition (-t - R)
    let b := Real.smoothTransition (t - R)
    have h1 := isTame_add hu hu0 (isTame_add hu hu0
      (isTame_smul (hF.frame_eq t) (fun y => ∑ k, n y k • G.frame k y) (r * (1 - a - b)))
      (isTame_smul (E := G) rfl _ (r * a))) (isTame_smul hF.frame_end_eq _ (r * b))
    convert h1 using 1
    refine funext fun _ => Prod.ext (funext fun x => ?_) ?_
    · simp [stoppedField, a, b]
      module
    · simp

end SeibergWitten.HeegaardPlug
