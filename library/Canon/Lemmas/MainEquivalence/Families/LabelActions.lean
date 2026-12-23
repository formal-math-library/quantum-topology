import Canon.LanglandsStatement.GlobalNode
import Canon.Lemmas.MainEquivalence.Families.ArrowActions
import Canon.Lemmas.SatakeTheory.ModuleFibre.ColourActions
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleColour

/-!
# Permuted labels of a colour that acts

The permutations of the labels of a Hecke colour act on the colour beside a module with these labels
and on the module, and this commutes with the action of the colour on the module.

## Main definitions and results

* `SatakeTheory.MainEquivalence.permuteColour`, `SatakeTheory.MainEquivalence.permuteBeside`,
  `SatakeTheory.MainEquivalence.permuteModule`: the permutations.
* `SatakeTheory.MainEquivalence.labelsAction`: they act on the action of the colour.
* `SatakeTheory.MainEquivalence.positionMap_labelsAction`: all positions go to the module.
-/

universe w

open CategoryTheory Limits InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 1)))

/-- Maps from one colour are determined by where it goes and by its labels. -/
theorem heckePoints_hom_ext {Y : FactorisationOperad.{w}} {f g : (heckeObject.{w} n).points ⟶ Y}
    (hi : FactorisationOperad.Hom.index f = FactorisationOperad.Hom.index g)
    (hl : ∀ a b h h' i, FactorisationOperad.Hom.label f a b h i =
      FactorisationOperad.Hom.label g a b h' i) : f = g :=
  factorisation_hom_ext hi hl fun b j a a' _ _ hb => by
    obtain rfl : a = a' := Subsingleton.elim (α := Fin 1) a a'
    exact (FactorisationOperad.Hom.acyclic f a (.single ⟨b, j, hb⟩)).elim

/-- The labels of a colour, permuted. -/
abbrev permuteColour : (heckeObject.{w} n).points ⟶ (heckeObject n).points :=
  Hom.points (colourDiagonal σ σ.surjective)

/-- The trivial permutation. -/
theorem permuteColour_one : permuteColour.{w} (1 : Equiv.Perm (Fin (n + 1))) = 𝟙 _ :=
  heckePoints_hom_ext (funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    fun _ _ _ _ _ => rfl

/-- Products of permutations. -/
theorem permuteColour_mul : permuteColour.{w} (σ * τ) = permuteColour τ ≫ permuteColour σ :=
  heckePoints_hom_ext (funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    fun _ _ _ _ _ => rfl

/-- The labels of a colour and of the module beside it, permuted. -/
def permuteBeside : ModuleFibre.withModule (heckeObject.{w} n).points (n + 1) ⟶
    ModuleFibre.withModule (heckeObject.{w} n).points (n + 1) :=
  ofPoints (permuteColour σ) σ

/-- The labels of a module, permuted. -/
def permuteModule : moduleObject.{w} (n + 1) ⟶ moduleObject (n + 1) :=
  moduleDiagonal σ

theorem permuteBeside_one : permuteBeside.{w} (1 : Equiv.Perm (Fin (n + 1))) = 𝟙 _ :=
  action_hom_ext permuteColour_one (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl
    fun _ _ _ _ h => h.elim

theorem permuteBeside_mul : permuteBeside.{w} (σ * τ) = permuteBeside τ ≫ permuteBeside σ :=
  action_hom_ext (permuteColour_mul σ τ) (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl
    fun _ _ _ _ h => h.elim

theorem permuteModule_one : permuteModule.{w} (1 : Equiv.Perm (Fin (n + 1))) = 𝟙 _ :=
  LanglandsTheory.hom_moduleObject_ext rfl (fun a => Fin.elim0 a) rfl fun a => Fin.elim0 a

theorem permuteModule_mul : permuteModule.{w} (σ * τ) = permuteModule τ ≫ permuteModule σ :=
  LanglandsTheory.hom_moduleObject_ext rfl (fun a => Fin.elim0 a) rfl fun a => Fin.elim0 a

/-- **The permutations commute with the action of the colour.** -/
theorem colourAction_comp_permuteModule :
    colourAction.{w} n id ≫ permuteModule σ = permuteBeside σ ≫ colourAction n id :=
  LanglandsTheory.hom_moduleObject_ext rfl (fun (a : Fin 1) =>
    (compAct_of_none (colourAction n id) (permuteModule σ) (a := a) rfl).trans
      (compAct_of_index (permuteBeside σ) (colourAction n id) (a := a) (b := a) (by
        exact congrArg some (Subsingleton.elim (α := Fin 1) _ _))).symm)
    rfl fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'


variable (n) in
/-- **The permutations of the labels act on the action of a colour.** -/
def labelsAction : Deck.Action (Equiv.Perm (Fin (n + 1))) (Ends.arrow (colourAction.{w} n id)) :=
  Ends.action (α := fun σ => permuteBeside σ⁻¹) (β := fun σ => permuteModule σ⁻¹)
    (fun σ => colourAction_comp_permuteModule σ⁻¹) ((congrArg _ inv_one).trans permuteBeside_one)
    ((congrArg _ inv_one).trans permuteModule_one)
    (fun σ τ => (congrArg _ (mul_inv_rev σ τ)).trans (permuteBeside_mul _ _))
    fun σ τ => (congrArg _ (mul_inv_rev σ τ)).trans (permuteModule_mul _ _)

/-- All positions go to the module. -/
theorem positionMap_labelsAction (σ : Equiv.Perm (Fin (n + 1))) (e : Ends.{w})
    (r : Fin (toFinPtd.obj ((Ends.arrow (colourAction.{w} n id)).obj e)).card) :
    positionMap toFinPtd (((labelsAction n).act σ).app e ≫
      (Ends.arrow (colourAction n id)).map (Ends.isTerminal.from e)) r =
        some (ModuleOperation.modulePosition (moduleObject.{w} (n + 1))) := by
  obtain ⟨i⟩ := e
  match i with
  | 0 =>
    change positionsMap (permuteBeside σ⁻¹ ≫ colourAction n id) r = _
    induction r using Fin.addCases with
    | left a =>
      have h : (Hom.act (permuteBeside.{w} σ⁻¹ ≫ colourAction n id) a).isSome = true :=
        (isSome_compAct (permuteBeside.{w} σ⁻¹) (colourAction n id) a).2 (Or.inr ⟨a,
          congrArg some (Subsingleton.elim (α := Fin 1) _ _), rfl⟩)
      exact (Fin.addCases_left _).trans (if_pos h)
    | right b =>
      obtain rfl : b = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
      exact ModuleOperation.positionsMap_modulePosition _
  | 1 =>
    obtain rfl : r = ModuleOperation.modulePosition (moduleObject.{w} (n + 1)) :=
      Subsingleton.elim (α := Fin 1) _ _
    exact ModuleOperation.positionsMap_modulePosition (permuteModule.{w} σ⁻¹ ≫
      (Ends.arrow (colourAction n id)).map (Ends.isTerminal.from ⟨1⟩))

end SatakeTheory.MainEquivalence

end
