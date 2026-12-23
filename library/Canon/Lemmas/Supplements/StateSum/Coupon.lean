/-
The factors of the state sum of a ribbon diagram are the entries of its coupons.
-/
import Canon.Lemmas.Supplements.StateSum.Value

/-!
# The coupons of a state sum

In the state sum of a closed ribbon diagram in the category of finite matrices the factor of a
coupon is the entry of its colour at the indices of the ribbons below and above it.

## Main results

* `Supplements.StateSum.entryAt_plug`.
-/

open CategoryTheory MonoidalCategory Autonomous SLnSkein RibbonGraphB.Diagram
open DefectTQFT.RelationModel TangleB.RibbonCat RibbonGraphB FurtherNotions.KirbyPair

noncomputable section

namespace Supplements.StateSum

attribute [local instance] braided rightRigid

/-- The labels that an index of the product of a list of colours consists of. -/
def tensorLabels : (L : List HMat) → (tensorList L).ι → List Label
  | [], _ => []
  | [X], i => [⟨X, i⟩]
  | X :: Y :: L, i => ⟨X, i.1⟩ :: tensorLabels (Y :: L) i.2

theorem letterLabel_eq (x : HMat × Bool) (i : (signedObj x).ι) :
    letterLabel x i = ⟨signedObj x, i⟩ := by
  obtain ⟨X, _ | _⟩ := x <;> rfl

theorem exists_tensorListCons_eq (X : HMat) : ∀ L : List HMat,
    ∃ e, (tensorListCons X L).hom = RMat.perm e ∧
      ∀ i, tensorLabels (X :: L) i = ⟨X, (e i).1⟩ :: tensorLabels L (e i).2
  | [] => ⟨fun i => (i, PUnit.unit), rfl, fun _ => rfl⟩
  | _ :: _ => ⟨id, (RMat.perm_id _).symm, fun _ => rfl⟩

theorem exists_tensorListIso_eq : ∀ w : List (HMat × Bool),
    ∃ e, (tensorListIso signedObj w).hom = RMat.perm e ∧
      ∀ i, labels w (e i) = tensorLabels (w.map signedObj) i
  | [] => ⟨id, (RMat.perm_id _).symm, fun _ => rfl⟩
  | x :: w => by
    obtain ⟨e, he, hl⟩ := exists_tensorListCons_eq (signedObj x) (w.map signedObj)
    obtain ⟨e', he', hl'⟩ := exists_tensorListIso_eq w
    refine ⟨fun i => ((e i).1, e' (e i).2), ?_, fun i => ?_⟩
    · rw [tensorListIso_cons_hom, he, he', RMat.whiskerLeft_def, ← RMat.perm_id, RMat.kron_perm,
        RMat.perm_comp]
      rfl
    · refine Eq.trans ?_ (hl i).symm
      rw [← hl', ← letterLabel_eq]
      rfl

/-- The comparison of the product of a word with that of the colours at a base of a coupon. -/
theorem exists_baseIso_eq {w : List (HMat × Bool)} {L : List HMat} (h : L = w.map signedObj) :
    ∃ e, (eqToHom (congrArg tensorList h) ≫ (tensorListIso signedObj w).hom) = RMat.perm e ∧
      ∀ i, labels w (e i) = tensorLabels L i := by
  subst h
  obtain ⟨e, he, hl⟩ := exists_tensorListIso_eq w
  exact ⟨e, (Category.id_comp _).trans he, hl⟩

/-- The entries of a morphism between two comparisons. -/
theorem inv_comp_hom_apply {X Y X' Y' : HMat} (φ : X ≅ X') (φ' : Y ≅ Y') {e : X.ι → X'.ι}
    {e' : Y.ι → Y'.ι} (he : φ.hom = RMat.perm e) (he' : φ'.hom = RMat.perm e') (g : X ⟶ Y)
    (i : X.ι) (j : Y.ι) : (φ.inv ≫ g ≫ φ'.hom) (e i) (e' j) = g i j := by
  have h : (φ.hom ≫ φ.inv ≫ g ≫ φ'.hom) ≫ φ'.inv = g := by simp
  conv_rhs => rw [← h]
  rw [comp_inv_apply φ' he', he, RMat.perm_comp_apply]

variable {A B : Boundary HMat} (D : Diagram A B)

/-- The colour of a coupon between the products of its words has the entries of the colour. -/
theorem couponHom_apply (c : Fin D.graph.coupons)
    {i : (tensorList ((D.graph.legs c false).map
      (D.graph.legColour D.colouring.ribbon true))).ι}
    {j : (tensorList ((D.graph.legs c true).map (D.graph.legColour D.colouring.ribbon false))).ι}
    {i' : (listObj signedObj (flipWord (D.baseWord c false))).ι}
    {j' : (listObj signedObj (D.baseWord c true)).ι} (hi : labels _ i' = tensorLabels _ i)
    (hj : labels _ j' = tensorLabels _ j) : D.couponHom c i' j' = D.colouring.coupon c i j := by
  obtain ⟨e, he, hl⟩ := exists_baseIso_eq (D.map_signedObj_flipWord_baseWord c).symm
  obtain ⟨e', he', hl'⟩ := exists_baseIso_eq (D.map_signedObj_baseWord_true c).symm
  obtain rfl : e i = i' := labels_injective _ ((hl i).trans hi.symm)
  obtain rfl : e' j = j' := labels_injective _ ((hl' j).trans hj.symm)
  refine Eq.trans ?_ (inv_comp_hom_apply (eqToIso (congrArg tensorList
    (D.map_signedObj_flipWord_baseWord c).symm) ≪≫ tensorListIso signedObj _)
      (eqToIso (congrArg tensorList (D.map_signedObj_baseWord_true c).symm) ≪≫
        tensorListIso signedObj _) he he' (D.colouring.coupon c) i j)
  exact congrFun (congrFun (Category.assoc _ _ _).symm _) _

/-- **The factor of a coupon** in a state sum is an entry of its colour. -/
theorem entryAt_plug (c : Fin D.graph.coupons) (l : ∀ r, (D.colouring.ribbon r).ι)
    {i : (tensorList ((D.graph.legs c false).map
      (D.graph.legColour D.colouring.ribbon true))).ι}
    {j : (tensorList ((D.graph.legs c true).map (D.graph.legColour D.colouring.ribbon false))).ι}
    (hi : tensorLabels _ i = (D.graph.legs c false).map (ribbonLabel D l))
    (hj : tensorLabels _ j = (D.graph.legs c true).map (ribbonLabel D l)) :
    entryAt (D.plug (Iso.refl (𝟭 HMat)) c) ((feet D.graph c).map (ribbonLabel D l)) =
      D.colouring.coupon c i j := by
  classical
  obtain ⟨i', hi'⟩ := exists_labels_eq (flipWord (D.baseWord c false)) (α := tensorLabels _ i) (by
    rw [hi, flipWord, baseWord, List.map_map, List.map_map, List.map_map]
    rfl)
  obtain ⟨k, hk⟩ := exists_labels_eq (D.footWord c)
    (α := (feet D.graph c).map (ribbonLabel D l)) (by
      rw [feet, footWord, List.map_append, List.map_append, List.map_append, List.map_reverse,
        List.map_reverse, List.map_reverse, baseWord, baseWord, List.map_map, List.map_map,
        List.map_map, List.map_map]
      rfl)
  rw [← hk, entryAt_labels]
  have hk' := (labels_append (D.baseWord c false).reverse (D.baseWord c true) k).symm.trans hk
  rw [feet, List.map_append] at hk'
  obtain ⟨h1, h2⟩ := List.append_inj hk' (by
    rw [length_labels, List.length_reverse, List.length_map, List.length_reverse, baseWord,
      List.length_map])
  rw [← couponHom_apply D c hi' (h2.trans hj.symm)]
  have e : D.plug (Iso.refl (𝟭 HMat)) c = ((wordPairing (Iso.refl (𝟭 HMat))
      (D.baseWord c false)).coevaluation' ≫ listObj signedObj (D.baseWord c false).reverse ◁
        D.couponHom c) ≫ (appIso signedObj (D.baseWord c false).reverse (D.baseWord c true)).inv :=
    (Category.assoc _ _ _).symm
  rw [e]
  refine (comp_inv_apply _ (appIso_hom_eq _ _) _ _ _).trans ?_
  rw [RMat.comp_whiskerLeft_apply, Finset.sum_eq_single i' (fun x _ hx => ?_)
    fun hi => absurd (Finset.mem_univ _) hi]
  · refine (congrArg (· * _) (wordPairing_coevaluation_apply (D.baseWord c false) PUnit.unit
      ((split _ _ k).1, i'))).trans ?_
    rw [if_pos, one_mul]
    rw [h1, hi', hi, List.map_reverse]
  · refine (congrArg (· * _) (wordPairing_coevaluation_apply (D.baseWord c false) PUnit.unit
      ((split _ _ k).1, x))).trans ?_
    rw [if_neg, zero_mul]
    intro h
    rw [h1, List.map_reverse, List.reverse_inj, ← hi, ← hi'] at h
    exact hx (labels_injective _ h.symm)

end Supplements.StateSum

end
