import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows

/-!
# Restriction of arrows between inverse images

An arrow from an inverse image of a sheaf to an inverse image of another restricts along maps to its
prestack.

## Main definition

* `MainEquivalence.restrictArrow c wa wb η`: the restriction of `η` along `c`.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral SatakeTheory SatakeTheory.MainEquivalence

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {P Q B S : Prestack k} {c : Q ⟶ P} {a : P ⟶ B}
  {b : P ⟶ S} {a' : Q ⟶ B} {b' : Q ⟶ S} {N : sheafColours B} {C : sheafColours S}

variable (c) in
/-- **Restriction of arrows** between inverse images. -/
def restrictArrow (wa : c ≫ a = a') (wb : c ≫ b = b')
    (η : (colourPullback a).obj N ⟶ (colourPullback b).obj C) :
    (colourPullback a').obj N ⟶ (colourPullback b').obj C :=
  eqToHom (colourPullback_obj_of_comp wa N) ≫ (colourPullback c).map η ≫
    eqToHom (colourPullback_obj_of_comp wb C).symm

theorem restrictArrow_heq (wa : c ≫ a = a') (wb : c ≫ b = b')
    (η : (colourPullback a).obj N ⟶ (colourPullback b).obj C) :
    HEq (restrictArrow c wa wb η) ((colourPullback c).map η) :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Restriction in two steps. -/
theorem restrictArrow_restrictArrow {R : Prestack k} {d : R ⟶ Q} {e : R ⟶ P} (h : d ≫ c = e)
    {a'' : R ⟶ B} {b'' : R ⟶ S} (wa : c ≫ a = a') (wb : c ≫ b = b') (wa' : d ≫ a' = a'')
    (wb' : d ≫ b' = b'') (η : (colourPullback a).obj N ⟶ (colourPullback b).obj C) :
    restrictArrow d wa' wb' (restrictArrow c wa wb η) =
      restrictArrow e (by rw [← h, Category.assoc, wa, wa'])
        (by rw [← h, Category.assoc, wb, wb']) η := by
  subst wa wb
  refine eq_of_heq ((restrictArrow_heq _ _ _).trans (HEq.trans ?_ (restrictArrow_heq _ _ _).symm))
  refine HEq.trans ?_ (colourPullback_map_heq h η)
  exact map_heq (colourPullback d) (colourPullback_obj_of_comp rfl N)
    (colourPullback_obj_of_comp rfl C) (restrictArrow_heq _ _ _)

end MainEquivalence

end
