/-
The linearised monopole equations after two turns of the one-forms, for families of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FormParts
import Canon.Lemmas.MonopoleFloer.Levels.TurnedFamilies

/-!
# Two turns for families of data

The one-forms over the slices of a family of data are turned from the direction `k` to `f`, and from
`f` to `n`. All three directions move. The part of order zero of the turned equations depends
continuously on the data and the turns.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_formPart_turnPath`: **both turns.**
-/

open Manifold Set
open SeibergWitten SeibergWitten.VortexSurface
open scoped ContDiff Quaternion
open private exists_turnPath_eq contDiffOn_affine continuous_turned continuous_comp_family from
  Canon.Lemmas.MonopoleFloer.Levels.TurnedFamilies
open private contMDiff_sliceTerm_datum from Canon.Lemmas.MonopoleFloer.Levels.CarriedFamilies
open private exists_formMul_eq from Canon.Lemmas.SeibergWitten.VortexSurface.FormTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- **The part of order zero** after two turns of the one-forms, from `k` to `f` and from `f` to
`n`, depends continuously on the data and the turns. All directions may move. -/
theorem exists_formPart_turnPath {X : Type*} [TopologicalSpace X] {γ : X → V} (hγ : Continuous γ)
    {k f n : V → Y → Fin 3 → ℝ}
    (hk : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => k p.1 p.2)
    (hf : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => f p.1 p.2)
    (hn : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => n p.1 p.2)
    {c : ℝ} (hc : 0 < c) (h : ∀ x y, c ≤ 1 + f (γ x) y ⬝ᵥ k (γ x) y)
    (h' : ∀ x y, c ≤ 1 + n (γ x) y ⬝ᵥ f (γ x) y) (T : C(X, C(Y, SpinorPair →L[ℝ] SpinorPair))) :
    ∃ T' : C(X × unitInterval, C(Y, SpinorPair →L[ℝ] SpinorPair)), ∀ x r y,
      T' (x, r) y = (P.datum (γ x)).formPart (fun y =>
        VortexSurface.turnPath (f (γ x) y) (n (γ x) y) r *
          VortexSurface.turnPath (k (γ x) y) (f (γ x) y) r) (T x) y := by
  obtain ⟨Φ, O, hO, hΦ, h1, h2⟩ := exists_turnPath_eq
  obtain ⟨M, hM⟩ := exists_formMul_eq
  let q (s : V) (y : Y) : ℍ[ℝ] × ℍ[ℝ] := (imQ (f s y) * imQ (k s y), imQ (n s y) * imQ (f s y))
  have hq : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] × ℍ[ℝ]) ∞ fun p : V × Y => q p.1 p.2 :=
    (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (imQCLM.contMDiff.comp hf)
      (imQCLM.contMDiff.comp hk)).prodMk_space (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (imQCLM.contMDiff.comp hn) (imQCLM.contMDiff.comp hf))
  let O' : Set (ℝ × ℍ[ℝ] × ℍ[ℝ]) := {p | (p.1, p.2.1) ∈ O ∧ (p.1, p.2.2) ∈ O}
  have hO' : IsOpen O' := (hO.preimage (by fun_prop)).inter (hO.preimage (by fun_prop))
  have hΨ : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] × ℍ[ℝ] => Φ (p.1, p.2.2) * Φ (p.1, p.2.1)) O' :=
    (hΦ.comp (g := Φ) (f := fun p : ℝ × ℍ[ℝ] × ℍ[ℝ] => (p.1, p.2.2)) (by fun_prop) fun p hp =>
      hp.2).mul (hΦ.comp (g := Φ) (f := fun p : ℝ × ℍ[ℝ] × ℍ[ℝ] => (p.1, p.2.1)) (by fun_prop)
        fun p hp => hp.1)
  have h3 (x : X) (y : Y) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : (r, q (γ x) y) ∈ O' :=
    ⟨h2 _ _ (hc.trans_le (h x y)) r hr, h2 _ _ (hc.trans_le (h' x y)) r hr⟩
  obtain ⟨h4, h5⟩ := continuous_comp_family P hγ hO' (contDiffOn_affine hΨ hM) hq h3
  obtain ⟨h6, -⟩ := continuous_comp_family P hγ hO' (contDiffOn_affine hΨ
    (M := M ∘L starQuaternionCLM) (A := fun q => formMul (star q)) fun q => hM (star q)) hq h3
  have h7 : Continuous fun p : (X × unitInterval) × Y => (γ p.1.1, p.2) := by fun_prop
  have h8 : Continuous fun p : (X × unitInterval) × Y => T p.1.1 p.2 := by fun_prop
  refine ⟨ContinuousMap.curry ⟨fun p : (X × unitInterval) × Y => (P.datum (γ p.1.1)).formPart
    (fun y => VortexSurface.turnPath (f (γ p.1.1) y) (n (γ p.1.1) y) p.1.2 *
      VortexSurface.turnPath (k (γ p.1.1) y) (f (γ p.1.1) y) p.1.2) (T p.1.1) p.2, ?_⟩,
        fun _ _ _ => rfl⟩
  refine (continuous_turned h4 h6 h8 ((contMDiff_sliceTerm_datum P).continuous.comp h7) h5
    fun k => symbolBilin 1 (VortexSurface.unit k)).congr fun p => ?_
  simp only [h1]
  rfl

end FurtherProofs.MonopoleKnot.DataPath
