/-
Double loops compared with composition along the object in either order of the factors.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.GridComparisons
import Canon.Lemmas.Supplements.DoubleLoops.ReversedProduct
import Canon.Lemmas.FurtherNotions.LoopBraiding.Conjugate
import Canon.Lemmas.FurtherNotions.LoopUnits.Interchange

/-!
# The two orders along the object

The tensor product of a braided category is compared with composition of double loops along the
object with the later cell first in `LoopComparisons` and with the earlier one first in
`GridComparisons`. The braiding turns the one into the other.

* `Supplements.alongIsoAt_exchangeIso`, `Supplements.interchange_rows_iff`: the comparisons in
  both orders, and the interchange law.
* `Supplements.horizontalIso`, `Supplements.toGridComparisons`: comparisons with the earlier
  cell first.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion
open SimplexCategory (δ σ)
open FurtherNotions.LoopBraiding

noncomputable section

namespace Supplements

variable {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- An interchange law holds for products exactly when it holds after they are moved. -/
theorem conjugate_interchange_iff {a b c d p q t m n a' b' c' d' p' q' t' m' n' : B}
    (ia : a ≅ a') (ib : b ≅ b') (ic : c ≅ c') (id : d ≅ d') (ip : p ≅ p') (iq : q ≅ q')
    (it : t ≅ t') (im : m ≅ m') (in' : n ≅ n') (h₁ : a ⊗ b ≅ p) (h₂ : c ⊗ d ≅ q) (V : p ⊗ q ≅ t)
    (V₁ : a ⊗ c ≅ m) (V₂ : b ⊗ d ≅ n) (W : m ⊗ n ≅ t) :
    ((conjugate ia ib ip h₁).hom ⊗ₘ (conjugate ic id iq h₂).hom) ≫ (conjugate ip iq it V).hom =
        tensorμ a' b' c' d' ≫ ((conjugate ia ic im V₁).hom ⊗ₘ (conjugate ib id in' V₂).hom) ≫
          (conjugate im in' it W).hom ↔
      (h₁.hom ⊗ₘ h₂.hom) ≫ V.hom = tensorμ a b c d ≫ (V₁.hom ⊗ₘ V₂.hom) ≫ W.hom := by
  refine ⟨fun h => ?_, conjugate_interchange ia ib ic id ip iq it im in'⟩
  have e {a b r a' b' r' : B} (i : a ≅ a') (j : b ≅ b') (k : r ≅ r') (m : a ⊗ b ≅ r) :
      conjugate i.symm j.symm k.symm (conjugate i j k m) = m := by
    ext
    simp [conjugate]
  simpa only [e] using conjugate_interchange ia.symm ib.symm ic.symm id.symm ip.symm iq.symm
    it.symm im.symm in'.symm h

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}

section At

variable (G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B)
  (η : (cellFunctor X x G (δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
      (cellFunctor X x G (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
    cellFunctor X x G (δ (1 : Fin 3)) (𝟙 ⦋1⦌))

/-- At a triangle the comparison with exchanged factors is the other one after the braiding. -/
theorem alongIsoAt_exchangeIso {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a}
    (hp : δ (0 : Fin 3) ≫ φ = p) (hq : δ (2 : Fin 3) ≫ φ = q) (hr : δ (1 : Fin 3) ≫ φ = r)
    (T : hoCat (gridSpace X x a ⦋1⦌)) :
    (alongIsoAt G (exchangeIso _ _ ≪≫ η) φ hp hq hr T).hom =
      (β_ _ _).hom ≫ (horizontalIsoAt X x G η φ (𝟙 ⦋1⦌) hq hp hr T).hom := by
  simp [alongIsoAt, horizontalIsoAt, exchangeIso]

end At

section Rows

variable (c : EndComparisons (X.homSpace x x) (X.idHom x) B)
  (η : (c.rowValue (δ 2)).prod' (c.rowValue (δ 0)) ⋙ tensor B ≅ c.rowValue (δ 1))

/-- The interchange law of a grid, stated for its rows and for its cells. -/
theorem interchange_rows_iff (T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)) :
    ((η.app ((gridRow 0).obj T)).hom ⊗ₘ (η.app ((gridRow 2).obj T)).hom) ≫
        (c.rowIso (δ 1) T).hom =
      tensorμ _ _ _ _ ≫ ((c.rowIso (δ 2) T).hom ⊗ₘ (c.rowIso (δ 0) T).hom) ≫
        (η.app ((gridRow 1).obj T)).hom ↔
    ((horizontalIsoAt X x c.realize η (𝟙 ⦋2⦌) (δ (0 : Fin 3))
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom ⊗ₘ
        (horizontalIsoAt X x c.realize η (𝟙 ⦋2⦌) (δ (2 : Fin 3))
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom) ≫
      c.tensorIso.hom.app ((hoCat.map (gridColumn X x (δ (1 : Fin 3)))).obj T) =
    tensorμ ((cellFunctor X x c.realize (δ (2 : Fin 3)) (δ (0 : Fin 3))).obj T)
        ((cellFunctor X x c.realize (δ (0 : Fin 3)) (δ (0 : Fin 3))).obj T)
        ((cellFunctor X x c.realize (δ (2 : Fin 3)) (δ (2 : Fin 3))).obj T)
        ((cellFunctor X x c.realize (δ (0 : Fin 3)) (δ (2 : Fin 3))).obj T) ≫
      (c.tensorIso.hom.app ((hoCat.map (gridColumn X x (δ (2 : Fin 3)))).obj T) ⊗ₘ
        c.tensorIso.hom.app ((hoCat.map (gridColumn X x (δ (0 : Fin 3)))).obj T)) ≫
        (horizontalIsoAt X x c.realize η (𝟙 ⦋2⦌) (δ (1 : Fin 3))
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom := by
  let e (q : ⦋1⦌ ⟶ ⦋2⦌) (i : Fin 3) := cellCompIso X x c.realize (𝟙 ⦋2⦌) (δ i) (Category.comp_id q)
    (Category.id_comp _) T
  have h (i : Fin 3) : conjugate (e (δ 2) i) (e (δ 0) i) (e (δ 1) i)
      (horizontalIsoAt X x c.realize η (𝟙 ⦋2⦌) (δ i) (Category.comp_id _)
        (Category.comp_id _) (Category.comp_id _) T) = η.app ((gridRow i).obj T) :=
    conjugate_symm_comp _ _ _ _
  rw [← h 0, ← h 1, ← h 2]
  exact conjugate_interchange_iff (e (δ 2) 0) (e (δ 0) 0) (e (δ 2) 2) (e (δ 0) 2) (e (δ 1) 0)
    (e (δ 1) 2) (e (δ 1) 1) (e (δ 2) 1) (e (δ 0) 1) _ _ (c.tensorIso.app _)
    (c.tensorIso.app _) (c.tensorIso.app _) _

end Rows

variable (c : LoopComparisons X x B)

/-- The tensor product as composition along the object, with the earlier cell first. -/
def horizontalIso :
    (c.rowValue (δ 2)).prod' (c.rowValue (δ 0)) ⋙ tensor B ≅ c.rowValue (δ 1) :=
  (exchangeIso (c.rowValue (δ 0)) (c.rowValue (δ 2))).symm ≪≫ c.alongIso

/-- The comparison with the later cell first is the other one after the braiding. -/
theorem exchangeIso_trans_horizontalIso : exchangeIso _ _ ≪≫ horizontalIso c = c.alongIso :=
  Iso.self_symm_id_assoc _ _

/-- Composing a grid by rows and by columns differs by the exchange of the inner two cells. -/
theorem horizontalIso_interchange (T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)) :
    (((horizontalIso c).app ((gridRow 0).obj T)).hom ⊗ₘ
          ((horizontalIso c).app ((gridRow 2).obj T)).hom) ≫ (c.rowIso (δ 1) T).hom =
      tensorμ _ _ _ _ ≫ ((c.rowIso (δ 2) T).hom ⊗ₘ (c.rowIso (δ 0) T).hom) ≫
        ((horizontalIso c).app ((gridRow 1).obj T)).hom :=
  interchange_iff.1 (by
    have h := c.interchange_eq T
    rw [← exchangeIso_trans_horizontalIso] at h
    exact h)

/-- Comparisons with the later cell first give comparisons with the earlier cell first. -/
def toGridComparisons : GridComparisons X x B :=
  FurtherNotions.LoopUnits.ofInterchange c.toEndComparisons (horizontalIso c) c.alongUnitIso
    (horizontalLeftUnitor_eq := fun T => leftUnitor_iff.1 (by
      rw [← alongIsoAt_exchangeIso, exchangeIso_trans_horizontalIso]
      exact c.alongRightUnitor_eq T))
    (horizontalRightUnitor_eq := fun T => rightUnitor_iff.1 (by
      rw [← alongIsoAt_exchangeIso, exchangeIso_trans_horizontalIso]
      exact c.alongLeftUnitor_eq T))
    (horizontalAssociator_eq := fun T => associator_iff.1 (by
      rw [← alongIsoAt_exchangeIso, ← alongIsoAt_exchangeIso, ← alongIsoAt_exchangeIso,
        ← alongIsoAt_exchangeIso, exchangeIso_trans_horizontalIso]
      exact c.alongAssociator_eq T))
    (interchange_eq := fun T =>
      (interchange_rows_iff c.toEndComparisons _ T).1 (horizontalIso_interchange c T))

end Supplements
