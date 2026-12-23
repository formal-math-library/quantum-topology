import Canon.InfinityCat.CommutativeModule
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.Conservative
import Canon.InfinityCat.NDelta
import Canon.InfinityCat.OperadFibration
import Canon.InfinityCat.PresentableFibration
import Canon.Lemmas.AdditionalLemmas.SegalCompletion.Completion
import Canon.HigherCat.Adjoints
import Canon.Lemmas.HigherCat.AdjunctionNamed
import Canon.Lemmas.HigherCat.DiscreteSegal

/-!
# Simplicial infinity-categories with the Segal condition

In a simplicial infinity-category with the Segal condition the objects of level `0` are joined by
arrows, the objects of level `1`, which are composed by triangles, the objects of level `2`.  With
the morphisms of level `1` over identities as 2-morphisms this is an (∞,2)-category, so an arrow can
have a right adjoint.

## Main definitions

* `Supplements.IsSegalFamily Φ`: the Segal condition.
* `Supplements.arrowsBetween Φ a b`: the infinity-category of arrows from `a` to `b`.
* `Supplements.composeAfter Φ f b`, `Supplements.composeBefore Φ a g`: composition with an
  arrow.
* `Supplements.HasRealisations Φ`: the arrows have geometric realisations, and composition keeps
  them.
* `Supplements.HasRightAdjointArrow f`: the arrow `f` has a right adjoint.
* `Supplements.lastFamily Y`: the simplicial infinity-category of the last two directions of an
  uple simplicial space.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat InfinityCat
open AdditionalLemmas.SegalCompletion (classifyingFunctor constantFamily constantFamily_mem_core)

noncomputable section

namespace Supplements

variable (Φ : SimplicialObject SSet.{u})

/-- The two ends of an arrow. -/
abbrev segalFamilyEnds : Φ _⦋1⦌ ⟶ Φ _⦋0⦌ ⊗ Φ _⦋0⦌ :=
  lift (Φ.δ 1) (Φ.δ 0)

/-- A simplicial infinity-category *satisfies the Segal condition* if its simplices are given by a
first and a last face that meet in a vertex, and its arrows move along equivalences of their
ends. -/
structure IsSegalFamily : Prop where
  isIsofibration_ends : IsIsofibration (segalFamilyEnds Φ)
  rlp_faces (i j : ℕ) : (MorphismProperty.monomorphisms SSet.{u}).rlp
    (pullback.lift _ _ (map_subinterval_comp_map_const Φ i j))

variable {Φ} in
/-- The Segal condition for faces given by any maps. -/
theorem IsSegalFamily.rlp_lift_of_eq (hΦ : IsSegalFamily Φ) {n i j : ℕ} (hn : n = i + j)
    {a : ⦋i⦌ ⟶ ⦋n⦌} {b : ⦋j⦌ ⟶ ⦋n⦌} {c : ⦋0⦌ ⟶ ⦋i⦌} {d : ⦋0⦌ ⟶ ⦋j⦌}
    (ha : ∀ k, (a k : ℕ) = k) (hb : ∀ k, (b k : ℕ) = k + i) (hc : (c 0 : ℕ) = i)
    (hd : (d 0 : ℕ) = 0) (w : Φ.map a.op ≫ Φ.map c.op = Φ.map b.op ≫ Φ.map d.op) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.lift _ _ w) := by
  subst hn
  obtain rfl : a = SimplexCategory.subinterval 0 i (by omega) := by
    ext k : 3
    exact Fin.ext (ha k)
  obtain rfl : b = SimplexCategory.subinterval i j le_rfl := by
    ext k : 3
    exact Fin.ext (hb k)
  obtain rfl : c = SimplexCategory.const ⦋0⦌ ⦋i⦌ (Fin.last i) := by
    ext k : 3
    exact Fin.ext ((congrArg (fun k => (c k : ℕ)) (Subsingleton.elim (α := Fin 1) k 0)).trans hc)
  obtain rfl : d = SimplexCategory.const ⦋0⦌ ⦋j⦌ 0 := by
    ext k : 3
    exact Fin.ext ((congrArg (fun k => (d k : ℕ)) (Subsingleton.elim (α := Fin 1) k 0)).trans hd)
  exact hΦ.rlp_faces i j

/-- The first edge of a simplex ends where its last face begins. -/
theorem firstEdge_lastFace (k : ℕ) :
    Φ.map (SimplexCategory.mkOfLe (n := k + 2) 0 1 (Fin.zero_le _)).op ≫ Φ.δ (0 : Fin 2) =
      Φ.δ (0 : Fin (k + 3)) ≫ Φ.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op := by
  refine (Φ.map_comp _ _).symm.trans (Eq.trans (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_)
    (Φ.map_comp _ _))
  ext i : 3
  fin_cases i
  rfl

variable {Φ} in
/-- A simplex is given by its first edge and its last face. -/
theorem IsSegalFamily.rlp_lift (hΦ : IsSegalFamily Φ) (k : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.lift _ _ (firstEdge_lastFace Φ k)) :=
  hΦ.rlp_lift_of_eq (by omega) (fun i => by fin_cases i <;> rfl) (fun i => rfl) rfl rfl
    (firstEdge_lastFace Φ k)

/-- The infinity-category of arrows from `a` to `b`. -/
abbrev arrowsBetween (a b : Φ _⦋0⦌ _⦋0⦌) : (Φ _⦋1⦌).Subcomplex :=
  fibre (segalFamilyEnds Φ) ((a, b) : (Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}) _⦋0⦌)

/-- The triangles with first edge `f` and last vertex `b`. -/
abbrev trianglesAfter (f : Φ _⦋1⦌ _⦋0⦌) (b : Φ _⦋0⦌ _⦋0⦌) : (Φ _⦋2⦌).Subcomplex :=
  fibre (lift (Φ.δ 2) (Φ.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))
    ((f, b) : (Φ _⦋1⦌ ⊗ Φ _⦋0⦌ : SSet.{u}) _⦋0⦌)

/-- The triangles with first vertex `a` and last edge `g`. -/
abbrev trianglesBefore (a : Φ _⦋0⦌ _⦋0⦌) (g : Φ _⦋1⦌ _⦋0⦌) : (Φ _⦋2⦌).Subcomplex :=
  fibre (lift (Φ.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op) (Φ.δ 0))
    ((a, g) : (Φ _⦋0⦌ ⊗ Φ _⦋1⦌ : SSet.{u}) _⦋0⦌)

/-- Composition with `f` of the arrows that follow it: the long edge of a triangle. -/
def composeAfter (f : Φ _⦋1⦌ _⦋0⦌) (b : Φ _⦋0⦌ _⦋0⦌) :
    (trianglesAfter Φ f b : SSet.{u}) ⟶ (arrowsBetween Φ ((Φ.δ 1).app _ f) b : SSet.{u}) :=
  fibreMapOver (Φ.δ 1 ▷ Φ _⦋0⦌) (Φ.δ 1) (by
    rw [comp_lift, lift_whiskerRight]
    refine congrArg₂ lift ((Φ.map_comp _ _).symm.trans (Eq.trans
      (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_) (Φ.map_comp _ _)))
      ((Φ.map_comp _ _).symm.trans (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_))
    · ext i : 3
      fin_cases i
      rfl
    · ext i : 3
      fin_cases i
      rfl) (f, b)

/-- Composition with `g` of the arrows before it: the long edge of a triangle. -/
def composeBefore (a : Φ _⦋0⦌ _⦋0⦌) (g : Φ _⦋1⦌ _⦋0⦌) :
    (trianglesBefore Φ a g : SSet.{u}) ⟶ (arrowsBetween Φ a ((Φ.δ 0).app _ g) : SSet.{u}) :=
  fibreMapOver (Φ _⦋0⦌ ◁ Φ.δ 0) (Φ.δ 1) (by
    rw [comp_lift, lift_whiskerLeft]
    refine congrArg₂ lift ((Φ.map_comp _ _).symm.trans
      (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_)) ((Φ.map_comp _ _).symm.trans (Eq.trans
      (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_) (Φ.map_comp _ _)))
    · ext i : 3
      fin_cases i
      rfl
    · ext i : 3
      fin_cases i
      rfl) (a, g)

/-- The categories of arrows have geometric realisations, and composition keeps them. -/
structure HasRealisations : Prop where
  hasColimitsOfShape (a b : Φ _⦋0⦌ _⦋0⦌) :
    HasColimitsOfShape (NDelta.{u} 1) (arrowsBetween Φ a b : SSet.{u})
  preservesColimitsOfShape_after (f : Φ _⦋1⦌ _⦋0⦌) (b : Φ _⦋0⦌ _⦋0⦌) :
    PreservesColimitsOfShape (NDelta.{u} 1) (composeAfter Φ f b)
  preservesColimitsOfShape_before (a : Φ _⦋0⦌ _⦋0⦌) (g : Φ _⦋1⦌ _⦋0⦌) :
    PreservesColimitsOfShape (NDelta.{u} 1) (composeBefore Φ a g)

/-- The spaces of chains of 2-morphisms. -/
abbrev chains : SimplicialObject (SimplicialObject SSet.{u}) :=
  Φ ⋙ classifyingFunctor

variable {Φ}

/-- A simplex, as a point of the spaces of chains. -/
def chainPoint {k : ℕ} (x : Φ _⦋k⦌ _⦋0⦌) : ((chains Φ _⦋k⦌) _⦋0⦌) _⦋0⦌ :=
  ⟨constantFamily x (op ⦋0⦌), constantFamily_mem_core x _⟩

/-- A morphism of arrows is a 2-morphism if it is invertible at both ends. -/
def IsTwoMorphism (η : HoArrow (chains Φ _⦋1⦌)) : Prop :=
  (η.map ((chains Φ).δ 1)).IsIso ∧ (η.map ((chains Φ).δ 0)).IsIso

/-- The arrow `f` *has a right adjoint*: some 4-simplex presents an adjunction with left adjoint
`f`, up to equivalence, whose unit and counit are 2-morphisms. -/
def HasRightAdjointArrow (f : Φ _⦋1⦌ _⦋0⦌) : Prop :=
  ∃ (ω : ((chains Φ _⦋4⦌) _⦋0⦌) _⦋0⦌) (η ε : HoArrow (chains Φ _⦋1⦌)),
    UnitCounitCellOf (chains Φ) ω η ε ∧ IsTwoMorphism η ∧ IsTwoMorphism ε ∧
      SSet.π₀.mk (edgeOf (chains Φ) ω 1 2) = SSet.π₀.mk (chainPoint f)

variable {n : ℕ}

/-- The simplicial infinity-category of the `n`-morphisms of an `(n + 1)`-uple simplicial space,
with the simplices of the last direction as morphisms. -/
abbrev lastFamily (Y : NUpleSimplicialSpace.{u} (n + 1)) : SimplicialObject SSet.{u} :=
  Y.cells n ⋙ (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj (op ⦋0⦌))

end Supplements

end
