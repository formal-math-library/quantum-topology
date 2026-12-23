/-
The order of the coupons of a cutting: reduction of the independence of the value of a cutting
to cuttings with the coupons in the same order and to exchanges of two neighbours.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue

/-!
# The order of the coupons of a cutting

The list of the coupons of a cutting of a ribbon diagram has no repetition, and the lists of two
cuttings are permutations of each other (`RibbonGraphB.Diagram.Cutting.order_perm`). So if every
exchange of two neighbours in the list of a cutting is realised by a cutting with the same
value, every permutation of the list is
(`RibbonGraphB.Diagram.Cutting.exists_order_eq_of_perm`), and if moreover two cuttings with the
coupons in the same order have the same value, then all cuttings have the same value
(`RibbonGraphB.Diagram.Cutting.val_eq_of_forall_swap`).
-/

open CategoryTheory MonoidalCategory Set Autonomous

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A list of the coupons in the order of the feet of a system of tails has no repetition. -/
theorem TailSystem.IsFootOrder.nodup {τ : D.TailSystem} {σ : List (Fin D.graph.coupons)}
    (h : τ.IsFootOrder σ) : σ.Nodup := by
  refine h.2.imp ?_
  rintro c c' hlt rfl
  rw [TailSystem.footRight, TailSystem.footLeft] at hlt
  have := (τ c).halfWidth_pos
  linarith

namespace Cutting

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The list of the coupons of a cutting has no repetition. -/
theorem order_nodup (X : D.Cutting) : X.order.Nodup :=
  X.isFootOrder.nodup

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The lists of the coupons of two cuttings of a diagram are permutations of each other. -/
theorem order_perm (X X' : D.Cutting) : X.order.Perm X'.order :=
  (List.perm_ext_iff_of_nodup X.order_nodup X'.order_nodup).2 fun c =>
    iff_of_true (X.isFootOrder.1 c) (X'.isFootOrder.1 c)

variable {θ : 𝟭 V ≅ 𝟭 V} {hθ : TensorCat.IsRibbon θ}
  {p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)} {hA : A.IsCentred} {hB : B.IsCentred}

/-- **Reordering the coupons of a cutting.** If every exchange of two neighbours in the list of
the coupons of a cutting is realised by a cutting with the same value, then so is every
permutation of the list. -/
theorem exists_order_eq_of_perm
    (hswap : ∀ (X : D.Cutting) (l₁ l₂ : List (Fin D.graph.coupons)) (c c' : Fin D.graph.coupons),
      X.order = l₁ ++ c :: c' :: l₂ →
        ∃ X' : D.Cutting, X'.order = l₁ ++ c' :: c :: l₂ ∧ X'.val hθ p hA hB = X.val hθ p hA hB)
    (X : D.Cutting) {σ : List (Fin D.graph.coupons)} (hσ : X.order.Perm σ) :
    ∃ X' : D.Cutting, X'.order = σ ∧ X'.val hθ p hA hB = X.val hθ p hA hB := by
  have key : ∀ {σ₁ σ₂ : List (Fin D.graph.coupons)}, σ₁.Perm σ₂ →
      ∀ (l : List (Fin D.graph.coupons)) (X : D.Cutting), X.order = l ++ σ₁ →
        ∃ X' : D.Cutting, X'.order = l ++ σ₂ ∧ X'.val hθ p hA hB = X.val hθ p hA hB := by
    intro σ₁ σ₂ h
    induction h with
    | nil => exact fun l X hX => ⟨X, hX, rfl⟩
    | cons x _ ih =>
      intro l X hX
      obtain ⟨X', hX', hval⟩ := ih (l ++ [x]) X (by rw [hX, List.append_assoc]; rfl)
      exact ⟨X', by rw [hX', List.append_assoc]; rfl, hval⟩
    | swap x y l' => exact fun l X hX => hswap X l l' y x hX
    | trans _ _ ih₁ ih₂ =>
      intro l X hX
      obtain ⟨X', hX', hval⟩ := ih₁ l X hX
      obtain ⟨X'', hX'', hval'⟩ := ih₂ l X' hX'
      exact ⟨X'', hX'', hval'.trans hval⟩
  exact key hσ [] X rfl

/-- **Independence of the cutting, from the two moves.** If two cuttings with the coupons in
the same order have the same value, and every exchange of two neighbours in the list of the
coupons of a cutting is realised by a cutting with the same value, then all cuttings of the
diagram have the same value. -/
theorem val_eq_of_forall_swap
    (hsame : ∀ X X' : D.Cutting, X.order = X'.order → X.val hθ p hA hB = X'.val hθ p hA hB)
    (hswap : ∀ (X : D.Cutting) (l₁ l₂ : List (Fin D.graph.coupons)) (c c' : Fin D.graph.coupons),
      X.order = l₁ ++ c :: c' :: l₂ →
        ∃ X' : D.Cutting, X'.order = l₁ ++ c' :: c :: l₂ ∧ X'.val hθ p hA hB = X.val hθ p hA hB)
    (X X' : D.Cutting) : X.val hθ p hA hB = X'.val hθ p hA hB := by
  obtain ⟨X'', hX'', hval⟩ := exists_order_eq_of_perm hswap X (X.order_perm X')
  exact hval.symm.trans (hsame X'' X' hX'')

end Cutting

end Diagram

end RibbonGraphB
