import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Transport
import Canon.CobordismLurie.DualizablePart.Proofs
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.Recursive
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable

/-!
# Fully dualizable objects and duals in the recursive sense

Full dualizability is defined through symmetric monoidal n-fold Segal spaces, complete or not,
with adjoints in their bar constructions. In a symmetric monoidal `(∞, n)`-category, `n ≥ 1`, an
object is fully dualizable exactly when it comes from a symmetric monoidal `(∞, n)`-category that
has duals in the recursive sense: duals in the homotopy category and adjoints in homotopy
2-categories. So all objects of such a category are fully dualizable, and for `n = 1` no other
category has this property.

## Main results

* `SharedLemmasB.FullyDualizableParts.isFullyDualizable_iff_exists_hasDualsRec`
* `SharedLemmasB.FullyDualizableParts.isFullyDualizable_of_hasDualsRec`
* `SharedLemmasB.FullyDualizableParts.hasDualsRec_iff_forall_isFullyDualizable`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie CobordismLurie.AnyUniverse

namespace SharedLemmasB.FullyDualizableParts

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- An object is fully dualizable exactly when it is equivalent to the image of an object of a
symmetric monoidal `(∞, n)`-category with duals in the recursive sense. -/
theorem isFullyDualizable_iff_exists_hasDualsRec (hn : 1 ≤ n)
    (hC : IsSymmetricMonoidalComplete C) (x : (C.obj (1 : ℕ)).Obj) :
    IsFullyDualizable C x ↔
      ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (hD : IsSymmetricMonoidalComplete D)
        (F : D ⟶ C) (d : (D.obj (1 : ℕ)).Obj), HasDualsRec D hD ∧
          IsEquivalentObj (C.obj (1 : ℕ))
            (((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d) x := by
  refine ⟨fun hx => ?_, fun ⟨D, hD, F, d, h, he⟩ =>
    ⟨D, F, d, hD.1, (hasDuals_iff_hasDualsRec hn hD).2 h, he⟩⟩
  obtain ⟨T, hT, hfd⟩ := exists_fullyDualizable_piece hn hC hx
  obtain ⟨T₀, hT₀, hxT₀⟩ := exists_small_subDiagram_mem (X := Functor.uncurry.obj C)
    (fun _ : Unit => objIndex n 0) fun _ => x
  obtain ⟨Y, hTY, hY, hret⟩ := exists_small_retractsCountable_gamma (T ⊔ T₀) (hT.sup hT₀)
  obtain ⟨Z, ⟨e⟩, hZ, -⟩ := exists_target_iso_liftGamma Y.curried hY.small_curried
    (hret.isSymmetricMonoidalComplete_curried hC)
  let y : NUpleSimplicialSpace.Obj (Y.curried.obj (1 : ℕ)) :=
    ⟨x, (le_sup_right.trans hTY) _ (hxT₀ ())⟩
  let z : (Z.obj (1 : ℕ)).Obj := (gammaObjMap e.inv y).down
  have hz : gammaObjMap (e.hom ≫ Y.curriedIncl) (ULift.up z) = x :=
    congrArg (fun t => gammaObjMap (t ≫ Y.curriedIncl) y) e.inv_hom_id
  obtain ⟨Q, i, hQ, hQd, -, -, hobj⟩ := exists_universal_part_with_duals_proved n hn Z hZ
  obtain ⟨d, hd⟩ := (hobj z).2 (hfd Y (le_sup_left.trans hTY) hret Z e hZ z hz)
  have hQ' := isSymmetricMonoidalComplete_liftGamma_iff.{u}.2 hQ
  refine ⟨liftGamma.{u} Q, hQ', Functor.whiskerRight i _ ≫ e.hom ≫ Y.curriedIncl, ULift.up d,
    (hasDuals_iff_hasDualsRec hn hQ').1 (hasDuals_liftGamma_iff.2 hQd), ?_⟩
  have h := IsEquivalentObj.map ((e.hom ≫ Y.curriedIncl).app (1 : ℕ))
    ((isEquivalentObj_liftGamma_iff.{u} (hZ.2 _) _ _).2 hd)
  exact hz ▸ h

/-- All objects of a symmetric monoidal `(∞, n)`-category with duals in the recursive sense are
fully dualizable. -/
theorem isFullyDualizable_of_hasDualsRec (hn : 1 ≤ n) (hC : IsSymmetricMonoidalComplete C)
    (h : HasDualsRec C hC) (x : (C.obj (1 : ℕ)).Obj) : IsFullyDualizable C x :=
  (isFullyDualizable_iff_exists_hasDualsRec hn hC x).2
    ⟨C, hC, 𝟙 C, x, h, isEquivalentObj_of_nonempty_edge _ ⟨SSet.Edge.id _⟩⟩

/-- A symmetric monoidal `(∞, 1)`-category has duals in the recursive sense exactly when all its
objects are fully dualizable. -/
theorem hasDualsRec_iff_forall_isFullyDualizable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (hC : IsSymmetricMonoidalComplete C) :
    HasDualsRec C hC ↔ ∀ x, IsFullyDualizable C x :=
  (hasDuals_iff_hasDualsRec le_rfl hC).symm.trans
    ((CobordismLow.DualLink.hasDuals_iff_forall_isDualizable hC.1).trans
      (forall_congr' (CobordismLow.DualLink.isDualizable_iff_isFullyDualizable hC.1)))

end SharedLemmasB.FullyDualizableParts
