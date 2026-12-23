/-
The lineators of a bimodule functor into an extension compare the unit laws with its product.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Based

/-!
# Comparisons of the unit laws

* `TensorCat.GradedExtension.leftUnitorComparison`: for `b : N → E`, the left unit law of `N`
  compares with the identification of `C` and `b`.
* `TensorCat.GradedExtension.rightUnitorComparison`: the same on the right.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w t

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E : GradedExtension C G} {N : FinBimodCat k C C}

/-- The left lineator of `b` compares the left unit law with the tensor product. -/
def leftUnitorComparison (b : N ⟶ E.toBimod) :
    Comparison (FinBimodCat.Composite.leftUnit N) E.unitMap b b where
  iso (u : C.carrier) v := @asIso _ _ _ _ (leftLineator b u v)
    (inferInstanceAs (IsIso (leftLineator b (u : C.carrier) v)))
  naturality_left {u u' : C.carrier} f v := 
    δₗ_naturality_left (C := C.carrier) b.toFunctor f v
  naturality_right (u : C.carrier) {_ _} f := leftLineator_naturality b u f
  balancing (u : C.carrier) β v := by
    erw [rightLineator_unitMap]
    exact (δₗ_associativity b.toFunctor u β v).symm
  left d (u : C.carrier) v := by
    erw [leftLineator_unitMap]
    exact (δₗ_associativity b.toFunctor d u v).symm
  right (u : C.carrier) v d := by
    have h := b.middle u v d
    change (intoTotal b).map (BimoduleCategory.middleAssocIso u v d).inv ≫
        rightLineator b (u ⊙ₗ v) d ≫ leftLineator b u v ▷ (E.ι.obj d).obj =
      leftLineator b u (v ⊙ᵣ d) ≫ (E.incl.obj u) ◁ rightLineator b v d ≫ (α_ _ _ _).inv
    rw [← Functor.mapIso_inv, Iso.inv_comp_eq]
    simp only [← Category.assoc]
    rw [Iso.eq_comp_inv]
    simp only [Category.assoc]
    exact h.symm

/-- The right lineator of `a` compares the right unit law with the tensor product. -/
def rightUnitorComparison (a : N ⟶ E.toBimod) :
    Comparison (FinBimodCat.Composite.rightUnit N) a E.unitMap a where
  iso u (v : C.carrier) := @asIso _ _ _ _ (rightLineator a u v)
    (inferInstanceAs (IsIso (rightLineator a u (v : C.carrier))))
  naturality_left f (v : C.carrier) := rightLineator_naturality a f v
  naturality_right u {v v' : C.carrier} f := 
    δᵣ_naturality_right (C := C.carrier) a.toFunctor u f
  balancing u β (v : C.carrier) := by
    erw [leftLineator_unitMap]
    have h := δᵣ_associativity a.toFunctor u β v
    change (intoTotal a).map (αᵣ u β v).inv ≫ rightLineator a u (β ⊗ v) ≫
        (intoTotal a).obj u ◁ δ E.incl β v =
      rightLineator a (u ⊙ᵣ β) v ≫ rightLineator a u β ▷ E.incl.obj v ≫ (α_ _ _ _).hom
    rw [← Functor.mapIso_inv, Iso.inv_comp_eq, ← cancel_mono (α_ _ _ _).inv]
    simp only [Category.assoc]
    erw [Iso.hom_inv_id, Category.comp_id]
    exact h
  left d u (v : C.carrier) := by
    have h := a.middle d u v
    exact h
  right u (v : C.carrier) d := by
    erw [rightLineator_unitMap]
    have h := δᵣ_associativity a.toFunctor u v d
    exact h.symm

end GradedExtension

end TensorCat

end
