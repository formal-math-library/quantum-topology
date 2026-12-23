import Canon.Lyubashenko.Proofs.Contraction.LinkValue

/-!
# One closed word above another

The contraction of a word that closes up with a closed word after it is that of the word followed
by that of the closed word.

## Main results

* `Lyubashenko.Contraction.mate_append`, `Lyubashenko.Contraction.zv_append`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

/-- What comes after a word that closes up does not see its arcs. -/
theorem mate_append : ∀ {A : List Ev} {D : List Bool}, Valid A D → ∀ B : List Ev, ∀ n < D.length,
    mate (A ++ B) n = mate A n
  | [], _, h, _, n, hn => by obtain rfl := h; simp at hn
  | .cross i o :: A, D, ⟨hi, hA⟩, B, n, hn => by
    simp only [List.cons_append, mate]
    rw [mate_append hA B _ (by
      rw [Canon.SlicedTangle.length_swapAt, Equiv.swap_apply_def]; split_ifs <;> omega)]
  | .cap i :: A, D, ⟨hi, _, hA⟩, B, n, hn => by
    simp only [List.cons_append, mate]
    split_ifs with h₁ h₂
    · rfl
    · rfl
    · rw [mate_append hA B _ (by rw [length_erase2 hi, del2]; split_ifs <;> omega)]
  | .cup i d :: A, D, ⟨hi, hA⟩, B, n, hn => by
    have hlen := length_insert2 hi d (!d)
    simp only [List.cons_append, mate]
    rw [mate_append hA B (ins2 i n) (by unfold ins2; split_ifs <;> omega),
      mate_append hA B i (by omega), mate_append hA B (i + 1) (by omega)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A family followed by a morphism, pulled back, is the pullback followed by it. -/
theorem pullW_postcomp : ∀ (w : List (Sl C)) (K : Val C) (z : 𝟙_ C ⟶ 𝟙_ C)
    (L : List (TangleEnd C)),
    pullW w (fun M => K M ≫ z) L = pullW w K L ≫ z
  | [], _, _, _ => rfl
  | x :: w, K, z, L => by
    simp only [pullW_cons, pre]
    split_ifs with h
    · rw [pullW_postcomp w K z x.tgt]
      simp
    · simp

/-- A closed word above a word that closes up multiplies. -/
theorem zv_append (hj : IsRightDualCoend F j) {B : List Ev} :
    ∀ {A : List Ev} {D : List Bool}, Valid A D → ∀ L : List (TangleEnd C), L.map Prod.snd = D →
      zv j α (A ++ B) L = zv j α A L ≫ zv j α B []
  | [], _, h, L, hL => by
    obtain rfl := h
    obtain rfl : L = [] := by simpa using hL
    show zv j α B [] = zv j α [] [] ≫ zv j α B []
    exact (Category.id_comp (zv j α B ([] : List (TangleEnd C)))).symm.trans
      (congrArg (fun f : 𝟙_ C ⟶ 𝟙_ C => f ≫ zv j α B []) (single_self _ _).symm)
  | .cross i o :: A, D, ⟨hi, hA⟩, L, hL => by
    have hi' : i + 1 < L.length := by simpa [← hL] using hi
    simp only [List.cons_append, zv]
    refine Eq.trans (pre_congr _ ?_) (pullW_postcomp [crossS L i o] (zv j α A) _ L)
    rw [tgt_crossS o hi']
    exact zv_append hj hA _ (by rw [map_swapAt, hL])
  | .cap i :: A, D, ⟨hi, _, hA⟩, L, hL => by
    have hi' : i + 1 < L.length := by simpa [← hL] using hi
    simp only [List.cons_append, zv]
    refine Eq.trans (pre_congr _ ?_) (pullW_postcomp [capS L i] (zv j α A) _ L)
    rw [tgt_capS]
    exact zv_append hj hA _ (by simp [Contraction.erase2, ← hL, List.map_take, List.map_drop])
  | .cup i d :: A, D, ⟨hi, hA⟩, L, hL => by
    subst hL
    have hi' : i ≤ L.length := by simpa using hi
    have hlen := length_insert2 hi d (!d)
    have hmi : mate (A ++ B) i = mate A i := mate_append hA B i (by omega)
    simp only [List.cons_append, zv, hmi]
    split_ifs with hc
    · obtain ⟨l, r, rfl, rfl⟩ : ∃ l r, L = l ++ r ∧ l.length = i :=
        ⟨L.take i, L.drop i, (List.take_append_drop i L).symm, by simp [hi']⟩
      obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (w := A) (l := l) (r := r) (d := d)
        (by rwa [List.map_append, show l.length = (l.map Prod.snd).length by simp,
          insert2_append] at hA) hc
      have hH' : IsLift j l r d (zv j α (A ++ B)) (fun M => H M ≫ zv j α B []) := fun X =>
        (pullW_postcomp [legS j l r d X] H _ _).trans ((congrArg (· ≫ _) (hH X)).trans
          (zv_append hj hA _ (by
            rw [pairLine_self, List.map_append, List.map_append,
              show l.length = (l.map Prod.snd).length by simp, List.map_append, insert2_append]
            simp)).symm)
      rw [closeV_eq hj hH', closeV_eq hj hH]
      exact pullW_postcomp [pointS l r α] H _ _
    · rw [show joinColour (A ++ B) L i = joinColour A L i by simp [joinColour, hmi]]
      refine Eq.trans (pre_congr _ ?_) (pullW_postcomp [cupS L i _] (zv j α A) _ L)
      rw [tgt_cupS]
      exact zv_append hj hA _ (by simp [Contraction.insert2, List.map_take, List.map_drop,
        TangleEnd.flip])

end Lyubashenko.Contraction
