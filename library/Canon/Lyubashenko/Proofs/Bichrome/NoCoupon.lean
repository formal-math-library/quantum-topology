/-
Words without coupons: their generators and the ends of one colour.
-/
import Canon.Lyubashenko.Proofs.Bichrome.NormalForm

/-!
# Words without coupons: their generators and the ends of one colour
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Generator

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Lists

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Two adjacent ends of a colour that no other end of the line has are paired. -/
theorem mate_eq_succ_of_fit {g : List Ev} {A B : List (TangleEnd κ)} {x y : TangleEnd κ}
    (hv : Valid g ((A ++ x :: y :: B).map Prod.snd)) (hf : Fit (mate g) (A ++ x :: y :: B))
    (h : ∀ b ∈ A ++ B, b.1 ≠ x.1) : mate g A.length = A.length + 1 := by
  have hlt : mate g A.length < (A ++ x :: y :: B).length := by
    simpa using hv.mate.lt A.length (by simp)
  have hne : mate g A.length ≠ A.length := hv.mate.ne (by simp)
  have e := hf A.length (by simp)
  rw [List.getElem?_eq_getElem hlt, List.getElem?_append_right le_rfl, Nat.sub_self] at e
  simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at e
  by_contra hne'
  refine h _ ?_ e
  generalize hm : mate g A.length = m at hlt hne hne' ⊢
  rcases lt_or_ge m A.length with hl | hl
  · rw [List.getElem_append_left hl]
    exact List.mem_append_left _ (List.getElem_mem _)
  · obtain ⟨q, rfl⟩ : ∃ q, m = A.length + (q + 2) := ⟨m - A.length - 2, by omega⟩
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem_cons_succ]
    exact List.mem_append_right _ (List.getElem_mem _)

/-- The lowered generators of a word without coupons have blue ends. -/
theorem isSeparated_map_liftNoCoupon (red : κ → Prop) (G : List (Slice κ (NoCoupon κ))) :
    IsSeparated red (G.map (Slice.liftNoCoupon (Coupon := Coupon))) := by
  intro x hx hk
  obtain ⟨⟨l, g, r⟩, -, rfl⟩ := List.mem_map.1 hx
  cases g with
  | coupon box => exact nomatch box
  | crossing a b o => simp [Generator.liftNoCoupon, keep] at hk
  | cap a => simp [Generator.liftNoCoupon, keep] at hk
  | cup a =>
    simp only [Generator.liftNoCoupon, keep, ite_eq_right_iff, reduceCtorEq, imp_false] at hk
    simp [Generator.liftNoCoupon, block, Generator.src, Generator.tgt,
      dualEnds, TangleEnd.flip, hk]

/-- A word of crossings and extrema has no coupons. -/
theorem gen_ne_coupon_of_mem_map_liftNoCoupon {W : List (Slice κ (NoCoupon κ))}
    {y : Slice κ Coupon} (hy : y ∈ W.map Slice.liftNoCoupon) {l r : List (TangleEnd κ)}
    (box : Coupon l r) : y.gen ≠ .coupon box := by
  obtain ⟨⟨a, q, b⟩, -, rfl⟩ := List.mem_map.1 hy
  cases q with
  | coupon e => exact nomatch e
  | _ => simp [Generator.liftNoCoupon]

end Lists

end Lyubashenko.Bichrome
