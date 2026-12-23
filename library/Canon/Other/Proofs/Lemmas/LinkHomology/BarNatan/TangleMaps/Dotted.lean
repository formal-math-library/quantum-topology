import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ChangeRingDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.GradedMovieMaps
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleCobordismMaps

/-!
# Integral maps of tangle diagrams among dotted cobordisms

A chain map over the integers homogeneous of degree `d`, the writhes counted, is read among
dotted cobordisms over any ring as a map of graded brackets of degree `d`, and maps homotopic up
to sign are read as maps homotopic up to sign.

## Main results

* `Canon.DrawnTangle.isOfDegree_of_isHomogeneousMap`;
* `Canon.DrawnTangle.isDottedEqual_of_homotopic`.
-/

noncomputable section

open CategoryTheory

namespace Canon.DrawnTangle

open BarNatan VirtualTangleDiagram

variable {b : ℕ} {W W' : DrawnTangle b} (k : Type*) [CommRing k]

/-- Maps homotopic up to sign are equal among dotted cobordisms up to homotopy and sign. -/
theorem isDottedEqual_of_homotopic {f g : W.MapTo W'}
    (h : Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g))) : IsDottedEqual k f g := by
  have hmap : ∀ {f g : W.MapTo W'}, Homotopy f g →
      Homotopy (dottedMap k f) (dottedMap k g) := fun H =>
    (UndottedCob.toDotted k b).mapMat_.mapHomotopy (changeRingHomotopy (Int.castRingHom k) H)
  refine h.imp (fun ⟨H⟩ => ⟨hmap H⟩) fun ⟨H⟩ => ⟨(hmap H).trans (Homotopy.ofEq ?_)⟩
  simp [dottedMap, changeRingHom_neg]

/-- A homogeneous map has the degree of its entries less the difference of the writhes. -/
theorem isOfDegree_of_isHomogeneousMap {f : W.MapTo W'} {d : ℤ}
    (hf : IsHomogeneousMap (W.code.signSum - W'.code.signSum + d) f) : IsOfDegree k f d := by
  let g := (forgetGradedBracketIso k W.code W.isPlanar).hom ≫ dottedMap k f ≫
    (W'.code.forgetShiftIso (k := k) W'.isPlanar (-d)).hom
  have hg : ∀ r, g.f r = (dottedMap k f).f r := fun r =>
    (Category.id_comp _).trans (Category.comp_id _)
  have hom : GradedDottedCob.IsShiftHomogeneous g := fun r B B' => by
    rw [hg r]
    have e : r + (W.code.numPositive : ℤ) - W.code.numNegative -
        (r + (W'.code.numPositive : ℤ) - W'.code.numNegative + -d) =
        W.code.signSum - W'.code.signSum + d := by
      simp only [VirtualTangleDiagram.signSum]
      ring
    refine (congrArg (fun z => _ ∈ DottedCob.homogeneous k z _ _) e).mpr ?_
    have hentry : (changeRingHom (Int.castRingHom k) f).f r B B' ∈
        UndottedCob.homDegree k (W.code.signSum - W'.code.signSum + d) _ _ := by
      refine (congrArg (· ∈ _) (changeRingHom_apply (Int.castRingHom k) f r B B')).mpr ?_
      exact UndottedCob.changeRing_map_mem_homDegree _ (hf r B B')
    exact UndottedCob.toDotted_mem_homogeneous hentry
  exact ⟨GradedDottedCob.liftHom g, fun r B B' => congrFun (congrFun
    ((congrArg (fun x => x.f r) (GradedDottedCob.map_liftHom hom)).trans (hg r)) B) B'⟩

end Canon.DrawnTangle

end
