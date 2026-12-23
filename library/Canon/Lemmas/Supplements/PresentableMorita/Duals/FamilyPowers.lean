import Canon.Lemmas.InfinityCat.UniversalArrowFamilies
import Canon.Lemmas.Supplements.PresentableMorita.Duals.FamilyPseudofunctor
import Canon.Lemmas.StatementNotions.HomotopyBicategory.DiagramMap
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Families of arrows over a simplicial set

The families over a simplicial set `K` of arrows of a simplicial infinity-category with the Segal
condition are composed as the arrows are.  They form a bicategory with the same objects, and the
constant families a pseudofunctor from the homotopy bicategory.

## Main definitions

* `Supplements.PowerBicat hΦ K`: the bicategory of families over `K`.
* `Supplements.constants hΦ K`: the pseudofunctor of constant families.
-/

universe v u w v' u' w'

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open CobordismLurie LabelledSimplex StatementNotions InfinityCat

noncomputable section

namespace Supplements

variable (Φ : SimplicialObject SSet.{u}) (K : SSet.{u})

/-- The diagram of the homotopy categories of families of simplices with given vertices. -/
def powerDiagram : (LabelledSimplex (Φ _⦋0⦌ _⦋0⦌))ᵒᵖ ⥤ Cat.{u, u} :=
  simplicesFunctor Φ ⋙ ihom K ⋙ SSet.hoFunctor

variable {Φ}

/-- The spine functors of the diagram of families are equivalences. -/
theorem IsSegalFamily.isSegalDiagram_power (hΦ : IsSegalFamily Φ) :
    IsSegalDiagram (powerDiagram Φ K) := by
  intro s
  let Y (j : Fin s.len) : SSet.{u} := simplicesWith Φ 1 ![s.vert j.castSucc, s.vert j.succ]
  let q (j : Fin s.len) : (ihom K).obj (simplicesWith Φ s.len s.vert : SSet.{u}) ⟶
      (ihom K).obj (Y j) := (ihom K).map (simplicesWithMap (s.spineEdge j))
  have h₁ := HigherFusion.Pants.isEquivalence_hoFunctor_map (rlp_pi_lift q fun i _ u v h => by
    have : Mono (K ◁ i) := ⟨fun a b hab => CartesianMonoidalCategory.hom_ext _ _
      (by simpa using congrArg (· ≫ fst _ _) hab) ((cancel_mono i).1 (by
        simpa using congrArg (· ≫ snd _ _) hab))⟩
    obtain ⟨w, hw, hw'⟩ := hΦ.exists_lift_over s (K ◁ i) (MonoidalClosed.uncurry u)
      (fun j => MonoidalClosed.uncurry (v j)) fun j => by
        rw [← MonoidalClosed.uncurry_natural_left, h j, MonoidalClosed.uncurry_natural_right]
    refine ⟨MonoidalClosed.curry w, ?_, fun j => ?_⟩
    · rw [← MonoidalClosed.curry_natural_left, hw, MonoidalClosed.curry_uncurry]
    · rw [← MonoidalClosed.curry_natural_right, hw', MonoidalClosed.curry_uncurry])
  have h₂ := HigherFusion.Pants.isEquivalence_pi'_hoFunctor fun j => (ihom K).obj (Y j)
  have h : (SSet.hoFunctor.map (Pi.lift q)).toFunctor ⋙
      Functor.pi' (fun i => (SSet.hoFunctor.map (Pi.π (fun j => (ihom K).obj (Y j)) i)).toFunctor) =
        spine (powerDiagram Φ K) s := Functor.pi_ext _ _ fun i =>
    (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp (Pi.lift q)
      (Pi.π (fun j => (ihom K).obj (Y j)) i))).symm.trans
      (congrArg (fun f => (SSet.hoFunctor.map f).toFunctor) (Pi.lift_π q i))
  exact h ▸ @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂

/-- An object of level `0`, as an object of the bicategory of families. -/
def PowerBicat (_ : IsSegalFamily Φ) (_ : SSet.{u}) : Type u :=
  Φ _⦋0⦌ _⦋0⦌

variable {K}

/-- An object, as the constant family of simplices over it. -/
def PowerBicat.base (K : SSet.{u}) (a : Φ _⦋0⦌ _⦋0⦌) : level (powerDiagram Φ K) (point a) :=
  (SSet.hoFunctor.map (constantMap K (simplicesWith Φ 0 ![a] : SSet.{u}))).toFunctor.obj
    (FamilyBicat.base a)

/-- The bicategory of families: the categories of morphisms are the homotopy categories of the
infinity-categories of families of arrows. -/
instance {hΦ : IsSegalFamily Φ} : Bicategory.{u, u} (PowerBicat hΦ K) :=
  (hΦ.isSegalDiagram_power K).toBicategory (PowerBicat.base K)

/-- Simplices with given vertices do not depend on the way the vertices are given. -/
def simplicesWithCongr {N : ℕ} {x y : Fin (N + 1) → Φ _⦋0⦌ _⦋0⦌} (h : ∀ i, x i = y i) :
    (simplicesWith Φ N x : SSet.{u}) ⟶ simplicesWith Φ N y :=
  SSet.Subcomplex.homOfLE (funext h ▸ le_rfl)

/-- The map of diagrams of constant families. -/
def constantDiagramMap (K : SSet.{u}) : DiagramMap (familyDiagram Φ) (powerDiagram Φ K) id :=
  ⟨fun h => (SSet.hoFunctor.map (simplicesWithCongr h ≫ constantMap K _)).toFunctor,
    fun h h' f g e => by
      have k : simplicesWithMap f ≫ simplicesWithCongr h ≫ constantMap K _ =
          (simplicesWithCongr h' ≫ constantMap K _) ≫ (ihom K).map (simplicesWithMap g) := by
        rw [Category.assoc, constantMap_naturality, ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ constantMap K _) ((cancel_mono (simplicesWith Φ _ _).ι).1 ?_)
        exact congrArg (fun t => (simplicesWith Φ _ _).ι ≫ Φ.map t.op) e
      exact congrArg Cat.Hom.toFunctor ((SSet.hoFunctor.map_comp _ _).symm.trans
        ((congrArg SSet.hoFunctor.map k).trans (SSet.hoFunctor.map_comp _ _)))⟩

/-- The pseudofunctor of constant families. -/
def constants (hΦ : IsSegalFamily Φ) (K : SSet.{u}) : Pseudofunctor (FamilyBicat hΦ)
    (PowerBicat hΦ K) :=
  (constantDiagramMap K).toPseudofunctor hΦ.isSegalDiagram (hΦ.isSegalDiagram_power K) fun _ => rfl

end Supplements

end
