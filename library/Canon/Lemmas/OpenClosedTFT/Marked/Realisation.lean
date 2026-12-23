/-
Every datum is that of a marked surface.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.Rename
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators
import Canon.Lemmas.OpenClosedTFT.Transformation.Generation

/-!
# Realisation of surface data

Every combinatorial datum of an open-closed surface is that of a marked surface, which is glued
from the generators of the category of words.

## Main result

* `OpenClosedTFT.MarkedSurface.exists_of_datum`: every datum is that of a marked surface.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace OpenClosedTFT.MarkedSurface

variable {γ α : Type}

/-- **Every datum of an open-closed surface is that of a marked surface.** -/
theorem exists_of_datum [Finite γ] [Finite α] (d : SurfaceDatum.{0, 0, 0} γ α) :
    ∃ M : MarkedSurface γ α, M.HasDatum d := by
  have htop : OpenClosedWord.IsTensorClosed ⊤ :=
    { toIsMultiplicative := inferInstance
      tensor := fun _ _ _ _ _ _ _ _ => trivial
      eqToHom := fun _ _ _ => trivial
      braiding := fun _ _ => trivial }
  obtain ⟨m, ⟨ec⟩, ⟨ea⟩⟩ := OpenClosedWord.exists_word γ α
  obtain ⟨f, -, V, -, hV⟩ := (OpenClosedWord.planarGenerators.isGluingClosed_hasStates htop
    fun _ _ _ _ => trivial).of_finite d m ec ea
  let σ := OpenClosedWord.stateCircles ec
  let τ := OpenClosedWord.stateIntervals ea
  have hτ : Finite (OpenClosedWord.HomIntervals (𝟙_ OpenClosedWord) m) := .of_equiv _ τ
  have h := hV.map (M' := (OpenClosedWord.wordSurface V).rename σ τ)
    (Homeomorph.refl _) σ.symm τ.symm (fun _ => Iff.rfl)
    (fun c => by
      refine (image_id _).trans (congrArg range (funext fun z => ?_))
      show _ = (OpenClosedWord.wordSurface V).circleEnd (σ (σ.symm c)) z
      rw [σ.apply_symm_apply])
    (fun a s => by
      show _ = (OpenClosedWord.wordSurface V).intervalEnd (τ (τ.symm a)) s
      rw [τ.apply_symm_apply]
      rfl)
  refine ⟨_, h.of_iso ((SurfaceDatum.relabelTransIso d _ _ _ _).trans ?_)⟩
  rw [Equiv.self_trans_symm, Equiv.self_trans_symm]
  exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, Equiv.ext fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

end OpenClosedTFT.MarkedSurface
