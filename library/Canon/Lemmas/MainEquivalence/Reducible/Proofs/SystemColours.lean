import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SplitSpaces
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SystemWords

/-!
# Colours of words on local systems with points

The colour of a word, restricted to the local systems with the tuples of points that begin with `x`,
is the product of the values of its labels there.

## Main definitions and results

* `MainEquivalence.LabelWord.atSystems`: local systems with the tuples that begin with `x`.
* `MainEquivalence.LabelWord.systemColour`: the colour of a word on local systems.
* `MainEquivalence.LabelWord.Hom.map_systemColour`: it is natural in the words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryPoint entryValue restrictToTuple_entryValue)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {x : point k ⟶ schemeDeRham X}

variable (B x) in
/-- Local systems with the tuples of points that begin with `x`. -/
theorem atPoint_splitSystems (n : ℕ) :
    (splitSystems X B).atPoint x n = prod.map (𝟙 (localSystems X B)) (prependPoint x n) :=
  prod.hom_ext (((splitSystems X B).atPoint_base x n).trans
    ((prod.map_fst _ _).trans (Category.comp_id _)).symm)
    (((splitSystems X B).atPoint_tuple x n).trans (prod.map_snd _ _).symm)

/-- Points of the tuples that begin with `x`, at the first label. -/
theorem atPoint_comp_relabel {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
    (hz : ∀ j, z ≫ entryPoint X j = x)
    {s : localSystems X B ⟶ localSystemsWithTuples X B (Labels.{u} 0)}
    (hs : s ≫ forgetTuple X B _ = 𝟙 _) (hs' : s ≫ prod.snd _ _ = toPoint _ ≫ z) (n : ℕ) :
    (splitSystems X B).atPoint x n ≫
        (systemSpaces X B).relabel (fun _ : Fin 1 => (0 : Fin (n + 1))) = prod.fst _ _ ≫ s := by
  refine (congrArg₂ (· ≫ ·) (atPoint_splitSystems B x n) (Tori.tupleChange_eq_map X B _)).trans ?_
  refine (prod.map_map _ _ _ _).trans (prod.hom_ext ?_ (hom_ext_entryPoint fun j => ?_))
  · exact (prod.map_fst _ _).trans ((congrArg (prod.fst _ _ ≫ ·)
      ((Category.comp_id _).trans hs.symm)).trans (Category.assoc _ _ _).symm)
  · have h₁ : (prependPoint x n ≫ tuplesDiagonal X fun _ : ULift.{u} (Fin 1) =>
        (⟨0⟩ : ULift.{u} (Fin (n + 1)))) ≫ entryPoint X ⟨j⟩ = toPoint _ ≫ x := by
      rw [Category.assoc, tuplesDiagonal_comp_entryPoint, prependPoint_zero]
    have h₂ : (prod.fst _ _ ≫ s ≫ prod.snd _ _) ≫ entryPoint X ⟨j⟩ =
        prod.fst (localSystems X B) (pointTuples X n) ≫ toPoint _ ≫ x := by
      rw [hs', Category.assoc, Category.assoc, hz]
    refine (congrArg (· ≫ _) (prod.map_snd _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₁).trans (Eq.trans ?_ (h₂.symm.trans
        (congrArg (· ≫ _) (Category.assoc _ _ _).symm)))))
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ x) (toPoint_ext _ _)

end SatakeTheory.MainEquivalence

namespace MainEquivalence.LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x : point k ⟶ schemeDeRham X) (B : Prestack k)

/-- The local systems with the tuples of points that begin with `x`, at the neighbourhoods of the
points. -/
def atSystems (n : ℕ) :
    prod (localSystems X B) (pointTuples X n) ⟶ spreadPrestack X B (Labels.{u} n) :=
  (splitSystems X B).atPoint x n ≫ restrictToTuple X B (Labels.{u} n)

omit [CharZero k] in
theorem atSystems_entryValue (n : ℕ) (j : Fin (n + 1)) :
    atSystems x B n ≫ entryValue X B ⟨j⟩ = labelPoints x B n j := by
  refine (Category.assoc _ _ _).trans ((congrArg₂ (· ≫ ·) (atPoint_splitSystems B x n)
    (restrictToTuple_entryValue X B _)).trans ?_)
  cases j using Fin.cases with
  | zero => exact prodMap_universalValue_of_point (prependPoint_zero x n)
  | succ j => exact prodMap_universalValue (prependPoint_succ x j)

variable {x B} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]

theorem Hom.tuples_atSystems {a b : LabelWord x 𝒱} (i : a.Hom b) :
    prod.map (𝟙 (localSystems X B)) i.tuples ≫ atSystems x B b.length =
      atSystems x B a.length ≫ i.spread B :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((splitSystems X B).tuples_atPoint i)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (restrictToTuple_spreadDiagonal X B _).symm).trans
        (Category.assoc _ _ _).symm)))

variable (V : 𝒱ᵒᵖ ⥤ sheafColours B)

/-- **The colour of a word on local systems** is the product of the values of its labels. -/
def systemColour (a : LabelWord x 𝒱) :
    (colourPullback (atSystems x B a.length)).obj (a.colour V) ≅ a.dualValues V :=
  (asIso (pullProduct (atSystems_entryValue x B a.length 0)
    (fun j => atSystems_entryValue x B a.length j.succ) _ _)).symm

variable [V.Monoidal]

/-- **The colours of words on local systems** are natural in the words. -/
theorem Hom.map_systemColour {a b : LabelWord x 𝒱} (i : a.Hom b) :
    (colourPullback (prod.map (𝟙 (localSystems X B)) i.tuples)).map (b.systemColour V).hom ≫
        i.pullValues i.tuples_labelPoints =
      eqToHom (colourPullback_obj_comm i.tuples_atSystems _) ≫
        (colourPullback (atSystems x B a.length)).map i.colourMap ≫ (a.systemColour V).hom := by
  have h := i.pullValues_comp_pullProduct (V := V) i.tuples_atSystems.symm i.spread_entryValue
    i.tuples_labelPoints (atSystems_entryValue x B a.length) (atSystems_entryValue x B b.length)
  have key {𝒞 𝒟 : Type (u + 1)} [Category.{u + 1} 𝒞] [Category.{u + 1} 𝒟] (G : 𝒟 ⥤ 𝒞) {c d : 𝒟}
      {P : c ⟶ d} [IsIso P] {y z : 𝒞} {v : G.obj c ⟶ y} {Q : y ⟶ z} [IsIso Q] {r : G.obj d ⟶ z}
      (h : v ≫ Q = G.map P ≫ r) : G.map (inv P) ≫ v = r ≫ inv Q := by
    rw [IsIso.eq_comp_inv, Category.assoc, h, ← G.map_comp_assoc, IsIso.inv_hom_id, G.map_id,
      Category.id_comp]
  exact (key _ h).trans (Category.assoc _ _ _)

end MainEquivalence.LabelWord

end
