import Canon.Lemmas.MainEquivalence.Families.LabelActions
import Canon.Lemmas.MainEquivalence.Families.StagedActions

/-!
# Identified labels of a colour that acts

The labels of a Hecke colour and of the module beside it are identified along a map, and then the
colour acts on the module.  The permutations of labels that are identified act on the source of this
pair of arrows.

## Main definitions and results

* `SatakeTheory.MainEquivalence.identifyBeside`: labels of a colour beside a module are identified.
* `SatakeTheory.MainEquivalence.identifyAction`: the action of the permutations.
* `SatakeTheory.MainEquivalence.positionMap_identifyAction`: all positions go to the module.
-/

universe w

open CategoryTheory Limits InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {n r : ℕ} {l : Fin (n + 1) → Fin (r + 1)} (hl : Function.Surjective l)

/-- The labels of a colour and of the module beside it are identified. -/
def identifyBeside : ModuleFibre.withModule (heckeObject.{w} n).points (n + 1) ⟶
    ModuleFibre.withModule (heckeObject.{w} r).points (r + 1) :=
  ofPoints (Hom.points (colourDiagonal l hl)) l

/-- Permutations of labels that are identified are not seen. -/
theorem permuteBeside_comp_identifyBeside {σ : Equiv.Perm (Fin (n + 1))} (hσ : ∀ i, l (σ i) = l i) :
    permuteBeside.{w} σ ≫ identifyBeside hl = identifyBeside hl := by
  symm
  exact action_hom_ext (heckePoints_hom_ext (funext fun _ =>
      congrArg some (Subsingleton.elim (α := Fin 1) _ _)) fun _ _ _ _ i => (hσ i).symm)
    (funext fun i => Fin.elim0 i) (fun _ => rfl) (funext fun i => (hσ i).symm)
      fun _ _ _ _ h => h.elim

/-- The labels of the module are identified before or after the action. -/
theorem colourAction_comp_moduleDiagonal :
    colourAction.{w} n id ≫ moduleDiagonal l = identifyBeside hl ≫ colourAction r id :=
  LanglandsTheory.hom_moduleObject_ext rfl (fun (a : Fin 1) =>
    (compAct_of_none (colourAction n id) (moduleDiagonal l) (a := a) rfl).trans
      (compAct_of_index (identifyBeside hl) (colourAction r id) (a := a) (b := (0 : Fin 1))
        rfl).symm) rfl fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'

variable {G : Subgroup (Equiv.Perm (Fin (n + 1)))} (hG : ∀ σ ∈ G, ∀ i, l (σ i) = l i)

/-- **The permutations of labels that are identified** act before the colour. -/
def identifyAction : Deck.Action G (Stages.arrows (identifyBeside.{w} hl) (colourAction r id)) :=
  Stages.action _ (α := fun σ => permuteBeside σ.1⁻¹)
    (fun σ => permuteBeside_comp_identifyBeside hl (hG _ (G.inv_mem σ.2)))
    ((congrArg _ inv_one).trans permuteBeside_one)
    fun σ τ => (congrArg _ (mul_inv_rev σ.1 τ.1)).trans (permuteBeside_mul _ _)

/-- Where a colour acts, its position and that of the module go to the module. -/
theorem positionMap_comp_colourAction {s : ℕ}
    {f : ModuleFibre.withModule (heckeObject.{w} n).points s ⟶
      ModuleFibre.withModule (heckeObject r).points (r + 1)}
    (hf : ∀ a, (Hom.points f).index a = some (0 : Fin 1))
    (a : Fin (toFinPtd.obj (ModuleFibre.withModule (heckeObject.{w} n).points s)).card) :
    positionMap toFinPtd (f ≫ colourAction r id) a =
      some (ModuleOperation.modulePosition (moduleObject.{w} (r + 1))) := by
  change positionsMap (f ≫ colourAction r id) a = _
  induction a using Fin.addCases with
  | left a => exact (Fin.addCases_left _).trans (if_pos
      ((isSome_compAct f (colourAction r id) a).2 (Or.inr ⟨(0 : Fin 1), hf a, rfl⟩)))
  | right b =>
    obtain rfl : b = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
    exact ModuleOperation.positionsMap_modulePosition _

/-- All positions go to the module. -/
theorem positionMap_identifyAction (σ : G) (e : Stages.{w})
    (a : Fin (toFinPtd.obj ((Stages.arrows (identifyBeside.{w} hl)
      (colourAction r id)).obj e)).card) :
    positionMap toFinPtd (((identifyAction hl hG).act σ).app e ≫
      (Stages.arrows (identifyBeside hl) (colourAction r id)).map (Stages.isTerminal.from e)) a =
        some (ModuleOperation.modulePosition (moduleObject.{w} (r + 1))) := by
  obtain ⟨i⟩ := e
  match i with
  | 0 =>
    refine (congrArg (positionMap toFinPtd · a) (Category.assoc (permuteBeside σ.1⁻¹)
      (identifyBeside hl) (colourAction r id)).symm).trans ?_
    exact positionMap_comp_colourAction (fun _ => rfl) a
  | 1 =>
    exact positionMap_comp_colourAction
      (f := 𝟙 (ModuleFibre.withModule (heckeObject.{w} r).points (r + 1)))
      (fun a => congrArg some (Subsingleton.elim (α := Fin 1) _ _)) a
  | 2 =>
    obtain rfl : a = ModuleOperation.modulePosition (moduleObject.{w} (r + 1)) :=
      Subsingleton.elim (α := Fin 1) _ _
    exact ModuleOperation.positionsMap_modulePosition (𝟙 (moduleObject.{w} (r + 1)) ≫
      (Stages.arrows (identifyBeside hl) (colourAction r id)).map (Stages.isTerminal.from ⟨2⟩))

end SatakeTheory.MainEquivalence

end
