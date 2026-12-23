/-
Paths of data whose perturbations are the multiples of a curl.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DataPath
import Canon.Lemmas.MonopoleFloer.TameMultiple
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactPerturbation

/-!
# Multiples of a curl

The perturbation of the monopole equations by a one-form is the gradient of a function if the
one-form is a curl.  So the multiples of a curl are a path of data, for each spin-c structure.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_form_eq_smul`
-/

open Manifold MonopoleFloer Set
open scoped ContDiff Manifold

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **The multiples of a curl** are perturbations.  The frame and the field of the spin-c structure
are given. -/
theorem exists_form_eq_smul (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {a n : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ y, n y ≠ 0) :
    ∃ P : DataPath Y, (∀ t, P.frame t = e) ∧ P.direction = n ∧
      ∀ t y, P.form t y = t • exactForm he a y := by
  borelize Y
  exact ⟨{
    frame := fun _ => e
    isLocalFrameOn := fun _ => he
    contMDiff_frame := fun i j => contMDiff_const.congr fun p => he.coeff_self (mem_univ p.2) j i
    direction := n
    contMDiff_direction := hn
    direction_ne_zero := hn0
    form := fun t y => t • exactForm he a y
    contMDiff_form := contMDiff_fst.smul ((contMDiff_exactForm ha).comp contMDiff_snd)
    isTame := fun t => by
      have h1 : t • exactPerturbation he a = fun _ => (fun y => t • exactForm he a y, 0) :=
        funext fun _ => Prod.ext rfl (smul_zero t)
      exact h1 ▸ (isTame_exactPerturbation ha).smul t }, fun _ => rfl, rfl, fun _ _ => rfl⟩

end FurtherProofs.MonopoleKnot.DataPath
