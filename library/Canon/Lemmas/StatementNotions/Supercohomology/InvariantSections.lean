import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag
import Canon.Lemmas.StatementNotions.Supercohomology.CellInvariants

/-!
# Complete invariants of cells

An invariant of cells is a weak equivalence if on every level there are objects with cells of every
value, to which all objects with cells of this value are joined by natural transformations.

## Main definitions

* `HigherFusion.discreteLevels S`: a simplicial set as a simplicial category.

## Main results

* `HigherFusion.SimplicialCells.Invariant.isWeakEquivalence_map`: the criterion.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open FurtherProofs.MultifusionClassification (InvolutiveCat trivialInvolution
  isWeakEquivalence_nerveMap_of_zigzag)

namespace HigherFusion

/-- Functors to a discrete category are determined by their values. -/
theorem functor_ext_discrete {J : Type*} [Category J] {α : Type*} {F G : J ⥤ Discrete α}
    (h : ∀ j, (F.obj j).as = (G.obj j).as) : F = G :=
  CategoryTheory.Functor.ext (fun j => Discrete.ext (h j)) fun _ _ _ => Subsingleton.elim _ _

/-- The levels of a simplicial set as discrete categories. -/
def discreteLevels (S : SSet.{u}) : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u} where
  obj n := { carrier := Discrete (S.obj n), involution := trivialInvolution _ }
  map φ := ⟨Discrete.functor fun x => ⟨S.map φ x⟩, fun _ => rfl⟩
  map_id n := Subtype.ext (functor_ext_discrete fun x => (Functor.map_id_apply S n x.as :))
  map_comp φ ψ := Subtype.ext (functor_ext_discrete fun x =>
    (Functor.map_comp_apply S φ ψ x.as :))

namespace SimplicialCells.Invariant

variable {V : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}} {C : SimplicialCells V} {S : SSet.{u}}
  (v : C.Invariant S)

/-- An invariant as a functor to discrete categories. -/
def toDiscrete : C.total ⟶ discreteLevels S where
  app n := ⟨({ obj := fun X => ⟨v.app X.cells⟩
               map := fun {X _} f => Discrete.eqToHom ((v.push f.1 X.cells).symm.trans
                 (congrArg v.app f.2))
               map_id := fun _ => Subsingleton.elim _ _
               map_comp := fun _ _ => Subsingleton.elim _ _ } : C.Total n ⥤ Discrete (S.obj n)),
    fun _ => Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _⟩
  naturality _ _ φ := Subtype.ext (functor_ext_discrete fun X => v.pull φ X.cells)

/-- The diagonal of the nerves of discrete categories. -/
noncomputable def discreteValue (S : SSet.{u}) :
    (Superspace.diagonal.obj (discreteLevels S ⋙ InvolutiveCat.superspace)).X ⟶ S where
  app n := ↾fun x => (ComposableArrows.left (C := Discrete (S.obj n)) x).as
  naturality m n φ := by
    ext x
    let x' : ComposableArrows (Discrete (S.obj m)) m.unop.len := x
    exact congrArg (S.map φ)
      (Discrete.eq_of_hom (x'.map (homOfLE (Fin.zero_le (φ.unop.toOrderHom 0))))).symm

theorem isIso_discreteValue (S : SSet.{u}) : IsIso (discreteValue S) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((discreteValue S).app n) := by
    refine (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun s => ⟨(Functor.const _).obj ⟨s⟩, rfl⟩⟩
    let x' : ComposableArrows (Discrete (S.obj n)) n.unop.len := x
    let y' : ComposableArrows (Discrete (S.obj n)) n.unop.len := y
    exact functor_ext_discrete (F := x') (G := y') fun j =>
      (Discrete.eq_of_hom (x'.map (homOfLE (Fin.zero_le j)))).symm.trans
        (Eq.trans h (Discrete.eq_of_hom (y'.map (homOfLE (Fin.zero_le j)))))
  exact NatIso.isIso_of_isIso_app _

/-- **Complete invariants are weak equivalences.** -/
theorem isWeakEquivalence_map (h : ∀ n, ∃ s : S.obj n → C.Total n, (∀ x, v.app (s x).cells = x) ∧
    Zigzag ((v.toDiscrete.app n).1 ⋙ Discrete.functor s) (𝟭 (C.Total n))) :
    IsWeakEquivalence v.map := by
  have e : spaceMap v.toDiscrete ≫ discreteValue S = v.map := by
    ext n x
    rfl
  have := isIso_discreteValue S
  rw [← e]
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_of_isIso _)
  refine Superspace.isEquivariantWeakEquivalence_diagonal_map _ fun n => ?_
  obtain ⟨s, hs, hz⟩ := h n
  refine isWeakEquivalence_nerveMap_of_zigzag (v.toDiscrete.app n).1 (Discrete.functor s) hz ?_
  have h₁ : Discrete.functor s ⋙ (v.toDiscrete.app n).1 = 𝟭 (Discrete (S.obj n)) :=
    functor_ext_discrete fun x => hs x.as
  exact h₁ ▸ Zigzag.refl _

end SimplicialCells.Invariant

end HigherFusion
