import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListedMove
import Canon.Other.Proofs.Lemmas.Category.Braided.PassToFront

/-!
# Two jumps in either order

Two indices jump from keys in either order to the same keys; the results agree when the two jumps
commute on a pair of objects, the transitions being the braidings which the comparisons prescribe.

## Main definitions

* `Canon.ListedMove.JumpsCommute`: the law for a pair of objects.

## Main results

* `Canon.ListedMove.JumpsCommute.past`: the law with further factors on the right.
* `Canon.ListedMove.step_comm`: two jumps in either order.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.ListedMove

universe v u t

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] {a : Mon A}
  {r : ℕ}

/-- Two jumps commute on every pair of objects, the places at the beginning, after the first jump,
after the second and after both comparing as `s₀`, `s₁`, `s₂` and `s₃`. -/
def JumpsCommute (Φ Ψ : freeModule a ≅ freeModule a) (s₀ s₁ s₂ s₃ : Prop) [Decidable s₀]
    [Decidable s₁] [Decidable s₂] [Decidable s₃] : Prop :=
  ∀ x y : A,
    freeModuleTensorMap a (Φ.hom.app x) y ≫ (freeModule a).map (passToFront s₁ x y).hom ≫
        freeModuleTensorMap a (Ψ.hom.app y) x =
      (freeModule a).map (passToFront s₀ x y).hom ≫ freeModuleTensorMap a (Ψ.hom.app y) x ≫
        (freeModule a).map (passToFront s₂ x y).inv ≫ freeModuleTensorMap a (Φ.hom.app x) y ≫
          (freeModule a).map (passToFront s₃ x y).hom

/-- The exchange of the first two of three factors. -/
def exchangePast (s : Prop) [Decidable s] (x y z : A) : x ⊗ (y ⊗ z) ≅ y ⊗ (x ⊗ z) :=
  (α_ x y z).symm ≪≫ whiskerRightIso (passToFront s x y) z ≪≫ α_ y x z

/-- The law keeps holding with further factors on the right. -/
theorem JumpsCommute.past {Φ Ψ : freeModule a ≅ freeModule a} {s₀ s₁ s₂ s₃ : Prop}
    [Decidable s₀] [Decidable s₁] [Decidable s₂] [Decidable s₃]
    (hc : JumpsCommute Φ Ψ s₀ s₁ s₂ s₃) (x y z : A) :
    freeModuleTensorMap a (Φ.hom.app x) (y ⊗ z) ≫
      (freeModule a).map (exchangePast s₁ x y z).hom ≫
        freeModuleTensorMap a (Ψ.hom.app y) (x ⊗ z) ≫
          (freeModule a).map (exchangePast s₃ x y z).inv =
      (freeModule a).map (exchangePast s₀ x y z).hom ≫
        freeModuleTensorMap a (Ψ.hom.app y) (x ⊗ z) ≫
        (freeModule a).map (exchangePast s₂ x y z).inv ≫
          freeModuleTensorMap a (Φ.hom.app x) (y ⊗ z) := by
  have hT : ∀ {x : A} (φ : (freeModule a).obj x ⟶ (freeModule a).obj x) (w w' : A),
      freeModuleTensorMap a φ (w ⊗ w') = (freeModule a).map (α_ x w w').inv ≫
        freeModuleTensorMap a (freeModuleTensorMap a φ w) w' ≫
          (freeModule a).map (α_ x w w').hom := fun φ w w' => by
    rw [freeModuleTensorMap_tensor, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      (freeModule a).map_id, Category.id_comp]
  have law := congrArg (fun q => freeModuleTensorMap a q z) (hc x y)
  simp only [freeModuleTensorMap_comp, freeModuleTensorMap_map] at law
  have hz : (freeModule a).map ((passToFront s₃ x y).hom ▷ z) ≫
      (freeModule a).map ((passToFront s₃ x y).inv ▷ z) = 𝟙 _ :=
    ((freeModule a).mapIso (whiskerRightIso (passToFront s₃ x y) z)).hom_inv_id
  rw [hT, hT]
  simp only [exchangePast, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Functor.map_comp, Category.assoc,
    Iso.map_hom_inv_id_assoc]
  rw [reassoc_of% law, reassoc_of% hz]

variable {K : Type t} [LinearOrder K] {k k' : Fin r → K}

omit [MonoidalCategory A] [BraidedCategory A] [Category.{v} A] in
/-- Where an entry stands in a list after a common head. -/
theorem idxOf_cons_lt {j x y : Fin r} {L : List (Fin r)} :
    (j :: L).idxOf x < (j :: L).idxOf y ↔
      x = j ∧ y ≠ j ∨ x ≠ j ∧ y ≠ j ∧ L.idxOf x < L.idxOf y := by
  by_cases hx : x = j <;> by_cases hy : y = j
  · simp [hx, hy]
  · subst hx
    simp [List.idxOf_cons_ne _ (Ne.symm hy), hy]
  · subst hy
    simp [List.idxOf_cons_ne _ (Ne.symm hx), hx]
  · simp [List.idxOf_cons_ne _ (Ne.symm hx), List.idxOf_cons_ne _ (Ne.symm hy), hx, hy]

/-- A jump read in any list of the other indices whose inversions both keys keep. -/
theorem step_eq (Φ : freeModule a ≅ freeModule a) (hk : Function.Injective k)
    (hk' : Function.Injective k') {j : Fin r} {L : List (Fin r)}
    (hL : L.Perm (restList k j)) (h : ∀ x y, x ≠ j → y ≠ j → k x < k y → k' x < k' y) :
    step Φ k k' j =
      (listMap a ((hL.cons j).trans (cons_restList_perm k j))).symm ≪≫ jumpHead Φ j L ≪≫
        listMap a (((hL.cons j).trans (cons_restList_perm k j)).trans (keyList_perm k k')) := by
  have hn : (j :: L).Nodup := (hL.cons j).nodup_iff.2 (nodup_cons_restList k j)
  have key : ∀ {k₁ : Fin r → K} (_ : Function.Injective k₁)
      (_ : ∀ x y, x ≠ j → y ≠ j → k x < k y → k₁ x < k₁ y),
      listMap a (hL.cons j) ≪≫ unfront a k k₁ j =
        listMap a (((hL.cons j).trans (cons_restList_perm k j)).trans (keyList_perm k k₁)) := by
    intro k₁ hk₁ h₁
    refine listMap_trans _ _ hn fun x y hxy hyx => ?_
    rw [idxOf_cons_restList_lt hk] at hyx
    rw [idxOf_cons_lt] at hxy
    rw [idxOf_lt_idxOf_iff hk₁]
    rcases hyx with ⟨rfl, -⟩ | ⟨hy, hx, hlt⟩
    · rcases hxy with ⟨rfl, e⟩ | ⟨-, e, -⟩ <;> exact absurd rfl e
    · exact h₁ y x hy hx hlt
  have e := key hk fun _ _ _ _ h => h
  have e' := key hk' h
  have comm : listMap a (hL.cons j) ≪≫ jumpHead Φ j (restList k j) =
      jumpHead Φ j L ≪≫ listMap a (hL.cons j) := by
    ext X : 3
    have hp : (positiveBraid X (hL.cons j)).hom = X j ◁ (positiveBraid X hL).hom :=
      positiveBraid_cons j hn hL
    exact (congrArg (fun q => (freeModule a).map q ≫ _) hp).trans
      ((freeModuleTensorMap_naturality a _ _).symm.trans
        (congrArg (fun q => _ ≫ (freeModule a).map q) hp).symm)
  rw [step, ← e', ← Iso.trans_assoc (jumpHead Φ j L), ← comm, Iso.trans_assoc, ← Iso.trans_assoc _
    (listMap a (hL.cons j))]
  congr 1
  rw [show listMap a ((hL.cons j).trans (cons_restList_perm k j)) =
    listMap a (hL.cons j) ≪≫ unfront a k k j from e.symm]
  ext1
  simp

/-- Through the keys from one index at the front to another: their exchange. -/
theorem listMap_exchange (hk : Function.Injective k) {i j : Fin r} (hij : i ≠ j)
    {R : List (Fin r)} (h : (i :: j :: R).Perm (keyList k))
    (h' : (j :: i :: R).Perm (keyList k)) (X : Fin r → A) :
    (listMap a h).hom.app X ≫ (listMap a h').inv.app X =
      (freeModule a).map (exchangePast (k i < k j) (X i) (X j) (tensorList X R)).hom := by
  have hn : (i :: j :: R).Nodup := h.nodup_iff.2 (nodup_keyList k)
  have hn' : (j :: i :: R).Nodup := h'.nodup_iff.2 (nodup_keyList k)
  have key : ∀ {i j : Fin r} (h : (i :: j :: R).Perm (keyList k))
      (h' : (j :: i :: R).Perm (keyList k)), i ≠ j → k i < k j →
      (freeModule a).map (braidingFront (X j) (X i) (tensorList X R)).hom ≫
        (listMap a h).hom.app X = (listMap a h').hom.app X := by
    intro i j h h' hij hlt
    have hn' : (j :: i :: R).Nodup := h'.nodup_iff.2 (nodup_keyList k)
    have := listMap_trans (a := a) (List.Perm.swap i j R) h hn' fun x y hxy hyx => by
      rw [idxOf_cons_lt, idxOf_cons_lt] at hxy hyx
      rw [idxOf_lt_idxOf_iff hk]
      rcases hxy with ⟨rfl, e₁⟩ | ⟨e₁, e₂, ⟨rfl, e₃⟩ | ⟨e₃, e₄, hlt'⟩⟩ <;>
        rcases hyx with ⟨rfl, e₅⟩ | ⟨e₅, e₆, ⟨rfl, e₇⟩ | ⟨e₇, e₈, hlt''⟩⟩ <;>
          first
            | exact hlt
            | exact absurd hlt' hlt''.not_gt
            | simp_all
    exact (congrArg (fun q => (freeModule a).map q ≫ _)
      (positiveBraid_swap_front (f := X) j i R hn' _).symm).trans
        (congrArg (fun e => e.hom.app X) this)
  refine (Iso.comp_inv_eq ((listMap a h').app X)).2 ?_
  rcases lt_or_gt_of_ne (fun e => hij (hk e)) with hlt | hlt
  · exact (((freeModule a).mapIso (braidingFront (X j) (X i) (tensorList X R))).eq_inv_comp.2
      (key h h' hij hlt)).trans (congrArg (fun q => (freeModule a).map q ≫ _)
        (by simp [exchangePast, passToFront_pos hlt, braidingFront]))
  · exact (key h' h (Ne.symm hij) hlt).symm.trans (congrArg (fun q => (freeModule a).map q ≫ _)
      (by simp [exchangePast, passToFront_neg hlt.not_gt, braidingFront]))

variable {k₀ k₁ k₂ k₃ : Fin r → K}

/-- Two jumps made in either order agree. -/
theorem step_comm (Φ Ψ : freeModule a ≅ freeModule a) (h₀ : Function.Injective k₀)
    (h₁ : Function.Injective k₁) (h₂ : Function.Injective k₂) (h₃ : Function.Injective k₃)
    {i j : Fin r} (hij : i ≠ j)
    (h₀₁ : ∀ x y, x ≠ i → y ≠ i → k₀ x < k₀ y → k₁ x < k₁ y)
    (h₁₃ : ∀ x y, x ≠ j → y ≠ j → k₁ x < k₁ y → k₃ x < k₃ y)
    (h₀₂ : ∀ x y, x ≠ j → y ≠ j → k₀ x < k₀ y → k₂ x < k₂ y)
    (h₂₃ : ∀ x y, x ≠ i → y ≠ i → k₂ x < k₂ y → k₃ x < k₃ y)
    (hc : JumpsCommute Φ Ψ (k₀ i < k₀ j) (k₁ i < k₁ j) (k₂ i < k₂ j) (k₃ i < k₃ j)) :
    step Φ k₀ k₁ i ≪≫ step Ψ k₁ k₃ j = step Ψ k₀ k₂ j ≪≫ step Φ k₂ k₃ i := by
  let R := (keyList k₀).filter fun x => decide (x ≠ i ∧ x ≠ j)
  have hR : ∀ {x}, x ∈ R ↔ x ≠ i ∧ x ≠ j := by simp [R, mem_keyList]
  have hRn : R.Nodup := (nodup_keyList k₀).filter _
  have pi : ∀ k : Fin r → K, (j :: R).Perm (restList k i) := fun k =>
    (List.perm_ext_iff_of_nodup (List.nodup_cons.2 ⟨fun h => (hR.1 h).2 rfl, hRn⟩)
      ((nodup_keyList k).filter _)).2 fun x => by
      simp only [List.mem_cons, hR, List.mem_filter, mem_keyList, decide_eq_true_eq, true_and]
      by_cases h : x = j
      · subst h; simp [Ne.symm hij]
      · simp [h]
  have pj : ∀ k : Fin r → K, (i :: R).Perm (restList k j) := fun k =>
    (List.perm_ext_iff_of_nodup (List.nodup_cons.2 ⟨fun h => (hR.1 h).1 rfl, hRn⟩)
      ((nodup_keyList k).filter _)).2 fun x => by
      simp only [List.mem_cons, hR, List.mem_filter, mem_keyList, decide_eq_true_eq, true_and]
      by_cases h : x = i
      · subst h; simp [hij]
      · simp [h]
  rw [step_eq Φ h₀ h₁ (pi k₀) h₀₁, step_eq Ψ h₁ h₃ (pj k₁) h₁₃, step_eq Ψ h₀ h₂ (pj k₀) h₀₂,
    step_eq Φ h₂ h₃ (pi k₂) h₂₃]
  ext X : 3
  have E : ∀ {k : Fin r → K} (hk : Function.Injective k) (h : (i :: j :: R).Perm (keyList k))
      (h' : (j :: i :: R).Perm (keyList k)), _ := fun {k} hk h h' =>
    listMap_exchange (a := a) hk hij h h' X
  let Z := tensorList X R
  have main := hc.past (X i) (X j) Z
  have inv_eq : ∀ {k : Fin r → K} (hk : Function.Injective k) (h : (i :: j :: R).Perm (keyList k))
      (h' : (j :: i :: R).Perm (keyList k)), (listMap a h').hom.app X ≫ (listMap a h).inv.app X =
      (freeModule a).map (exchangePast (k i < k j) (X i) (X j) Z).inv :=
    fun {k} hk h h' => congrArg Iso.inv
      (show (listMap a h).app X ≪≫ ((listMap a h').app X).symm =
        (freeModule a).mapIso (exchangePast (k i < k j) (X i) (X j) Z) from
        Iso.ext (E hk h h'))
  let p : ∀ k : Fin r → K, (i :: j :: R).Perm (keyList k) := fun k =>
    ((pi k).cons i).trans (cons_restList_perm k i)
  let p' : ∀ k : Fin r → K, (j :: i :: R).Perm (keyList k) := fun k =>
    ((pj k).cons j).trans (cons_restList_perm k j)
  rw [← cancel_epi ((listMap a (p k₀)).hom.app X), ← cancel_mono ((listMap a (p k₃)).inv.app X)]
  show ((listMap a (p k₀)).hom.app X ≫ ((listMap a (p k₀)).inv.app X ≫
      (jumpHead Φ i (j :: R)).hom.app X ≫ (listMap a (p k₁)).hom.app X) ≫
      (listMap a (p' k₁)).inv.app X ≫ (jumpHead Ψ j (i :: R)).hom.app X ≫
        (listMap a (p' k₃)).hom.app X) ≫ (listMap a (p k₃)).inv.app X =
    ((listMap a (p k₀)).hom.app X ≫ ((listMap a (p' k₀)).inv.app X ≫
      (jumpHead Ψ j (i :: R)).hom.app X ≫ (listMap a (p' k₂)).hom.app X) ≫
      (listMap a (p k₂)).inv.app X ≫ (jumpHead Φ i (j :: R)).hom.app X ≫
        (listMap a (p k₃)).hom.app X) ≫ (listMap a (p k₃)).inv.app X
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% (E h₁ (p k₁) (p' k₁)), inv_eq h₃, reassoc_of% (E h₀ (p k₀) (p' k₀)),
    reassoc_of% (inv_eq h₂ (p k₂) (p' k₂))]
  exact main

end Canon.ListedMove

end
