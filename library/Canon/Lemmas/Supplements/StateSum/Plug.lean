/-
The plugs of the coupons of a ribbon diagram in the category of finite matrices.
-/
import Canon.Lemmas.Supplements.StateSum.Tangle
import Canon.Lemmas.RibbonGraph.EvalLaws.Plug

/-!
# Plugs in the category of finite matrices

The coevaluation that bends the lower legs of a coupon down pairs equal indices, in the category of
finite matrices.

## Main results

* `Supplements.StateSum.wordPairing_coevaluation_apply`: its entries.
-/

open CategoryTheory MonoidalCategory Autonomous SLnSkein
open DefectTQFT.RelationModel TangleB.RibbonCat RibbonGraphB

noncomputable section

namespace Supplements.StateSum

attribute [local instance] braided rightRigid

/-- The coevaluation of a tensor product of two pairings. -/
theorem tensor_coevaluation_apply {X X' Y Y' : HMat} [ExactPairing X Y] [ExactPairing X' Y']
    (i : (𝟙_ HMat).ι) (q : ((X ⊗ X') ⊗ (Y' ⊗ Y)).ι) :
    (η_ (X ⊗ X') (Y' ⊗ Y)) i q =
      (η_ X Y) i (q.1.1, q.2.2) * (η_ X' Y') i (q.1.2, q.2.1) := by
  have h : η_ (X ⊗ X') (Y' ⊗ Y) = η_ X Y ≫ ((ρ_ X).inv ≫ X ◁ η_ X' Y') ▷ Y ≫
      (α_ X (X' ⊗ Y') Y).hom ≫ X ◁ (α_ X' Y' Y).hom ≫ (α_ X X' (Y' ⊗ Y)).inv := by
    rw [ExactPairing.tensor_coevaluation]
    monoidal
  obtain ⟨⟨a, b⟩, b', a'⟩ := q
  have h1 : ∀ c, ((ρ_ X).inv ≫ X ◁ η_ X' Y') c (a, b, b') =
      if c = a then (η_ X' Y') i (b, b') else 0 := fun c => by
    rw [RMat.comp_whiskerLeft_apply]
    refine (RMat.sum_unitObj _).trans ?_
    rw [RMat.rightUnitor_inv_apply, ite_mul, one_mul, zero_mul]
    rfl
  have h2 : X ◁ (α_ X' Y' Y).hom =
      RMat.perm fun p : X.ι × (X'.ι × Y'.ι) × Y.ι => (p.1, RMat.assocFun X' Y' Y p.2) := by
    rw [RMat.whiskerLeft_def, RMat.associator_hom, ← RMat.perm_id, RMat.kron_perm]
    rfl
  rw [h, ← Category.assoc, ← Category.assoc, ← Category.assoc, RMat.comp_associator_inv_apply, h2]
  refine (RMat.comp_perm_apply _ _ (fun p : X.ι × X'.ι × Y'.ι × Y.ι =>
    (p.1, RMat.assocInvFun X' Y' Y p.2)) (fun _ => rfl) (fun _ => rfl) _ _).trans ?_
  rw [RMat.comp_associator_apply, RMat.comp_whiskerRight_apply]
  simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The coevaluation of a letter. -/
theorem letterPairing_coevaluation_apply (x : HMat × Bool) (i : (𝟙_ HMat).ι)
    (q : (signedObj x ⊗ signedObj (x.1, !x.2)).ι) [Decidable (letterLabel x q.1 =
      letterLabel (x.1, !x.2) q.2)] :
    (letterPairing (Iso.refl (𝟭 HMat)) x).coevaluation' i q =
      if letterLabel x q.1 = letterLabel (x.1, !x.2) q.2 then 1 else 0 := by
  obtain ⟨X, _ | _⟩ := x
  · refine (congrFun (congrFun (twistedPairing_coevaluation X) i) q).trans ?_
    exact if_congr (letter_eq_iff X false q).symm rfl rfl
  · exact if_congr (letter_eq_iff X true q).symm rfl rfl

/-- The transport along an equality of words. -/
theorem exists_castIso_eq {v w : List (HMat × Bool)} (h : v = w) :
    ∃ e, (castIso signedObj h).hom = RMat.perm e ∧ ∀ i, labels w (e i) = labels v i := by
  subst h
  exact ⟨id, (RMat.perm_id _).symm, fun _ => rfl⟩

/-- The comparison of a reversed word with a first letter. -/
theorem exists_listObjReverseCons_eq (x : HMat × Bool) (w : List (HMat × Bool)) :
    ∃ e, (listObjReverseCons x w).hom = RMat.perm e ∧
      ∀ i, labels (x :: w).reverse i = labels w.reverse (e i).1 ++ [letterLabel x (e i).2] := by
  obtain ⟨e, he, hl⟩ := exists_castIso_eq (List.reverse_cons (a := x) (as := w))
  refine ⟨fun i => ((split w.reverse [x] (e i)).1, (split w.reverse [x] (e i)).2.1), ?_,
    fun i => ?_⟩
  · change (castIso signedObj List.reverse_cons).hom ≫ (appIso signedObj w.reverse [x]).hom ≫
      listObj signedObj w.reverse ◁ (ρ_ (signedObj x)).hom = _
    rw [he, appIso_hom_eq, RMat.whiskerLeft_def, RMat.rightUnitor_hom, ← RMat.perm_id,
      RMat.kron_perm, RMat.perm_comp, RMat.perm_comp]
    rfl
  · rw [← hl, labels_append]
    rfl

theorem append_eq_reverse_iff {α : Type*} {l l' : List α} {a b : α} :
    l ++ [a] = (b :: l').reverse ↔ l = l'.reverse ∧ a = b := by
  rw [List.reverse_cons]
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h' := List.append_inj' h rfl
  exact ⟨h'.1, (List.cons.inj h'.2).1⟩

open Classical in
/-- The coevaluation of a word. -/
theorem wordPairing_coevaluation_apply : ∀ (w : List (HMat × Bool)) (i : (𝟙_ HMat).ι)
    (q : (listObj signedObj w.reverse ⊗ listObj signedObj (flipWord w)).ι),
    (wordPairing (Iso.refl (𝟭 HMat)) w).coevaluation' i q =
      if labels w.reverse q.1 = (labels (flipWord w) q.2).reverse then 1 else 0
  | [], i, q => (if_pos rfl).symm
  | x :: w, i, q => by
    obtain ⟨e, he, hl⟩ := exists_listObjReverseCons_eq x w
    let _ := wordPairing (Iso.refl (𝟭 HMat)) w
    let _ := letterPairing (Iso.refl (𝟭 HMat)) x
    have h : (wordPairing (Iso.refl (𝟭 HMat)) (x :: w)).coevaluation' i q =
        (η_ (listObj signedObj w.reverse ⊗ signedObj x)
          (signedObj (x.1, !x.2) ⊗ listObj signedObj (flipWord w))) i (e q.1, q.2) := by
      refine comp_inv_apply (whiskerRightIso (listObjReverseCons x w) _) (e := Prod.map e id) ?_
        _ _ _
      rw [whiskerRightIso_hom, he, RMat.whiskerRight_def, ← RMat.perm_id, RMat.kron_perm]
    rw [h, tensor_coevaluation_apply]
    refine (congrArg₂ (· * ·) (wordPairing_coevaluation_apply w i _)
      (letterPairing_coevaluation_apply x i _)).trans ?_
    rw [ite_zero_mul_ite_zero, mul_one, hl]
    exact if_congr append_eq_reverse_iff.symm rfl rfl

end Supplements.StateSum

end
