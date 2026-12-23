/-
Closed walks up to moves, acting on themselves.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.WalkShortcuts
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Opposite

/-!
# Closed walks up to moves

The closed walks at a vertex up to moves are permuted by appending loops through the edges.  So
there is a group with a value for every pair of vertices, multiplicative on faces, in which a
closed walk at the vertex has trivial product only if it moves to the constant walk.

## Main results

* `LowDimensionalTopology.Tower.walkProd_of_move`: moves keep values that are multiplicative on faces.
* `LowDimensionalTopology.Tower.exists_faceValues`.
-/

namespace LowDimensionalTopology.Tower

variable {V : Type*} {F : V → V → V → Prop}

/-- The product of the values of the steps of a walk. -/
def walkProd {G : Type*} [Monoid G] (σ : V → V → G) (w : List V) : G :=
  ((w.zip w.tail).map fun p => σ p.1 p.2).prod

/-- A walk of one vertex has trivial product. -/
theorem walkProd_singleton {G : Type*} [Monoid G] (σ : V → V → G) (a : V) :
    walkProd σ [a] = 1 :=
  rfl

/-- The product of a longer walk. -/
theorem walkProd_cons_cons {G : Type*} [Monoid G] (σ : V → V → G) (a b : V) (w : List V) :
    walkProd σ (a :: b :: w) = σ a b * walkProd σ (b :: w) :=
  List.prod_cons

/-- A move in either direction keeps walks and their values. -/
theorem walkProd_of_move {G : Type*} [Group G] {σ : V → V → G}
    (hF : IsFaceRel F) (hσ : ∀ x y z, F x y z → σ x y * σ y z = σ x z)
    (hσ₁ : ∀ x, F x x x → σ x x = 1) {w w' : List V} (h : PathMove F w w') :
    ((∀ x ∈ w, F x x x) ∧ w.IsChain (fun x y => F x x y) ↔
      (∀ x ∈ w', F x x x) ∧ w'.IsChain (fun x y => F x x y)) ∧
      ((∀ x ∈ w', F x x x) → walkProd σ w = walkProd σ w') := by
  have happ : ∀ (u : List V) (a : V) (v : List V),
      walkProd σ (u ++ a :: v) = walkProd σ (u ++ [a]) * walkProd σ (a :: v) := by
    intro u a v
    induction u with
    | nil => simp [walkProd_singleton]
    | cons x u ih =>
      cases u with
      | nil =>
        simp only [List.cons_append, List.nil_append, walkProd_cons_cons, walkProd_singleton,
          mul_one]
      | cons y u =>
        simp only [List.cons_append, walkProd_cons_cons] at ih ⊢
        rw [ih, mul_assoc]
  cases h with
  | repeated u v a =>
    refine ⟨?_, fun hall => ?_⟩
    · rw [List.isChain_split, List.isChain_split (l₁ := u) (c := a) (l₂ := v)]
      simp only [List.mem_append, List.mem_cons, List.isChain_cons_cons]
      exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨fun x hx => h₁ x (by tauto), h₂, h₄⟩,
        fun ⟨h₁, h₂, h₃⟩ => ⟨fun x hx => h₁ x (by tauto), h₂, h₁ a (by simp), h₃⟩⟩
    · rw [happ, happ u a v, walkProd_cons_cons, hσ₁ a (hall a (by simp)), one_mul]
  | face u v a b e hF' =>
    have hbb : F b b b := hF.dup (hF.dup (hF.swap hF'))
    refine ⟨?_, fun _ => ?_⟩
    · rw [List.isChain_split, List.isChain_split (l₁ := u) (c := a) (l₂ := e :: v)]
      simp only [List.mem_append, List.mem_cons, List.isChain_cons_cons]
      exact ⟨fun ⟨h₁, h₂, _, _, h₄⟩ => ⟨fun x hx => h₁ x (by tauto), h₂, hF.dup (hF.rot hF'), h₄⟩,
        fun ⟨h₁, h₂, _, h₄⟩ => ⟨fun x hx => by
          rcases hx with hx | hx | hx | hx | hx
          exacts [h₁ x (Or.inl hx), h₁ x (by tauto), hx ▸ hbb, h₁ x (by tauto), h₁ x (by tauto)],
          h₂, hF.dup hF', hF.dup (hF.rot (hF.swap hF')), h₄⟩⟩
    · rw [happ, happ u a (e :: v), walkProd_cons_cons, walkProd_cons_cons, walkProd_cons_cons,
        ← mul_assoc (σ a b), hσ a b e hF']

/-- Moves go along a map of faces. -/
theorem MovesWithin.map {α β : Type*} {F : α → α → α → Prop} {F' : β → β → β → Prop} {g : α → β}
    (hg : ∀ a b c, F a b c → F' (g a) (g b) (g c)) {n : ℕ} {w w' : List α}
    (h : MovesWithin F n w w') : MovesWithin F' n (w.map g) (w'.map g) := by
  have key : ∀ {u u' : List α}, PathMove F u u' → PathMove F' (u.map g) (u'.map g) := by
    rintro u u' (⟨p, v, a, b, c, habc⟩ | ⟨p, v, a⟩)
    · simpa using PathMove.face (p.map g) (v.map g) _ _ _ (hg a b c habc)
    · simpa using PathMove.repeated (F := F') (p.map g) (v.map g) (g a)
  induction h with
  | refl => exact .refl _ _
  | head h _ ih => exact .head (h.imp key key) ih

/-- Walks joined by moves to one walk are joined. -/
theorem MovesWithin.exists_trans {w w' w'' : List V} (h : ∃ n, MovesWithin F n w w')
    (h' : ∃ n, MovesWithin F n w' w'') : ∃ n, MovesWithin F n w w'' :=
  let ⟨_, h⟩ := h
  let ⟨_, h'⟩ := h'
  ⟨_, h.trans h'⟩

open Classical in
/-- **Values on the pairs of vertices** that detect the closed walks at a vertex that move to the
constant one. -/
theorem exists_faceValues {U : Type} {F : U → U → U → Prop} (hF : IsFaceRel F) (a : U) :
    ∃ (G : Type) (_ : Group G) (σ : U → U → G),
      (∀ x y z, F x y z → σ x y * σ y z = σ x z) ∧ (∀ x, F x x x → σ x x = 1) ∧
      ∀ w : List U, w.head? = some a → w.getLast? = some a → w.IsChain (fun x y => F x x y) →
        walkProd σ w = 1 → ∃ n, MovesWithin F n w [a] := by
  let edge : U → U → Prop := fun x y => F x x y
  have esymm : ∀ {x y}, edge x y → edge y x := fun h => hF.dup (hF.swap (hF.rot h))
  let Reach : U → Prop := fun v => ∃ w : List U, w.head? = some a ∧ w.getLast? = some v ∧
    w.IsChain edge
  have hreach : ∀ {x y}, edge x y → Reach x → Reach y := fun {x y} h ⟨w, h₀, h₁, hc⟩ =>
    ⟨w ++ [y], by rw [List.head?_append, h₀]; rfl, by simp, hc.append (List.isChain_singleton y)
      fun u hu v hv => by
        rw [h₁, Option.mem_def, Option.some.injEq] at hu
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
        exact hu ▸ hv ▸ h⟩
  have ha : Reach a := ⟨[a], rfl, rfl, List.isChain_singleton a⟩
  let P : U → List U := fun v => if v = a then [a] else if h : Reach v then h.choose else [a]
  have hP : ∀ {v}, Reach v → IsTrack F (P v).length (P v) a v := fun {v} hv => by
    by_cases e : v = a
    · subst e
      simp only [P, if_true]
      exact IsTrack.refl _
    · simp only [P, e, if_false, dif_pos hv]
      obtain ⟨h₀, h₁, hc⟩ := hv.choose_spec
      exact ⟨h₀, h₁, hc.imp fun x y h => IsWalkMap.track_step hF h, le_rfl⟩
  let loop : U → U → List U := fun x y =>
    if Reach x ∧ edge x y then P x ++ (P y).reverse else [a]
  have hends : ∀ x y, (loop x y).head? = some a ∧ (loop x y).getLast? = some a := fun x y => by
    by_cases h : Reach x ∧ edge x y
    · simp only [loop, if_pos h]
      rw [List.head?_append, (hP h.1).head, List.getLast?_append, List.getLast?_reverse,
        (hP (hreach h.2 h.1)).head]
      exact ⟨rfl, rfl⟩
    · simp only [loop, if_neg h]
      exact ⟨rfl, rfl⟩
  let S : Setoid {w : List U // w.head? = some a ∧ w.getLast? = some a} :=
    ⟨fun u v => ∃ n, MovesWithin F n u.1 v.1, fun u => ⟨0, .refl _ _⟩,
      fun ⟨n, h⟩ => ⟨n, h.symm⟩, fun h h' => MovesWithin.exists_trans h h'⟩
  let app : U → U → Quotient S → Quotient S := fun x y => Quotient.map
    (fun u => ⟨u.1 ++ loop x y, by rw [List.head?_append, u.2.1]; rfl,
      by rw [List.getLast?_append, (hends x y).2]; rfl⟩)
    fun u v ⟨n, h⟩ => ⟨n, h.append_right _⟩
  -- a loop out and back
  have hmid : ∀ {v} (u w : List U), Reach v →
      ∃ n, MovesWithin F n (u ++ ((P v).reverse ++ (P v ++ w))) (u ++ ([v] ++ w)) := fun u w hv =>
    ⟨_, by simpa [List.append_assoc] using (hP hv).moves_reverse_append.congr u w⟩
  have htriv : ∀ u : List U, u.getLast? = some a → MovesWithin F 1 (u ++ [a]) u := fun u hu =>
    (MovesWithin.repeat_last hu).symm
  have hinv : ∀ x y q, app y x (app x y q) = q := fun x y q => Quotient.inductionOn q fun u => by
    refine Quotient.sound (?_ : ∃ n, MovesWithin F n (u.1 ++ loop x y ++ loop y x) u.1)
    by_cases h : Reach x ∧ edge x y
    · have hy := hreach h.2 h.1
      simp only [loop, if_pos h, if_pos (show Reach y ∧ edge y x from ⟨hy, esymm h.2⟩)]
      obtain ⟨n, hn⟩ := hmid (u.1 ++ P x) (P x).reverse hy
      obtain ⟨p, hp⟩ := exists_eq_concat (hP h.1).last
      have h₂ : MovesWithin F 2 [x, y, x] [x] :=
        (MovesWithin.of_move (PathMove.face [] [] x y x (hF.rot h.2))).trans
          (MovesWithin.of_move (PathMove.repeated [] [] x))
      have h₃ : MovesWithin F 3 (u.1 ++ P x ++ ([y] ++ (P x).reverse))
          (u.1 ++ (P x ++ (P x).reverse)) := by
        have e₀ : MovesWithin F 2 (u.1 ++ p ++ x :: y :: x :: p.reverse)
            (u.1 ++ p ++ x :: p.reverse) := by simpa using h₂.congr (u.1 ++ p) p.reverse
        have e := e₀.trans
          (MovesWithin.of_move (show PathMove F (u.1 ++ p ++ x :: x :: p.reverse)
            (u.1 ++ p ++ x :: p.reverse) from .repeated _ _ x)).symm
        simpa [hp, List.append_assoc] using e
      have h₄ := ((hP h.1).moves_append_reverse.append_left u.1).trans (htriv u.1 u.2.2)
      simp only [List.append_assoc] at hn h₃ h₄ ⊢
      exact ⟨_, (hn.trans h₃).trans h₄⟩
    · simp only [loop, if_neg h,
        if_neg (show ¬ (Reach y ∧ edge y x) from fun e => h ⟨hreach e.2 e.1, esymm e.2⟩)]
      exact ⟨_, (htriv (u.1 ++ [a]) (by simp)).trans (htriv u.1 u.2.2)⟩
  refine ⟨(Equiv.Perm (Quotient S))ᵐᵒᵖ, inferInstance,
    fun x y => MulOpposite.op ⟨app x y, app y x, hinv x y, hinv y x⟩, fun x y z h => ?_,
    fun x h => ?_, fun w h₀ h₁ hc hw => ?_⟩
  · refine MulOpposite.unop_injective (Equiv.ext fun q => ?_)
    show app y z (app x y q) = app x z q
    refine Quotient.inductionOn q fun u => Quotient.sound
      (?_ : ∃ n, MovesWithin F n (u.1 ++ loop x y ++ loop y z) (u.1 ++ loop x z))
    have hxy : edge x y := hF.dup h
    have hyz : edge y z := hF.dup (hF.rot (hF.swap h))
    have hxz : edge x z := hF.dup (hF.rot h)
    by_cases hx : Reach x
    · have hy := hreach hxy hx
      simp only [loop, if_pos (And.intro hx hxy), if_pos (And.intro hy hyz),
        if_pos (And.intro hx hxz)]
      obtain ⟨n, hn⟩ := hmid (u.1 ++ P x) (P z).reverse hy
      obtain ⟨p, hp⟩ := exists_eq_concat (hP hx).last
      obtain ⟨q, hq⟩ := exists_eq_concat (hP (hreach hxz hx)).last
      have hface : MovesWithin F 1 (u.1 ++ P x ++ ([y] ++ (P z).reverse))
          (u.1 ++ (P x ++ (P z).reverse)) := by
        rw [hp, hq]
        exact .of_move (by
          simpa [List.append_assoc] using PathMove.face (u.1 ++ p) q.reverse x y z h)
      simp only [List.append_assoc] at hn hface ⊢
      exact ⟨_, hn.trans hface⟩
    · have hy : ¬ Reach y := fun e => hx (hreach (esymm hxy) e)
      simp only [loop, hx, hy, false_and, if_false]
      exact ⟨_, htriv (u.1 ++ [a]) (by simp)⟩
  · refine MulOpposite.unop_injective (Equiv.ext fun q => ?_)
    show app x x q = q
    refine Quotient.inductionOn q fun u => Quotient.sound
      (?_ : ∃ n, MovesWithin F n (u.1 ++ loop x x) u.1)
    by_cases hx : Reach x
    · simp only [loop, if_pos (show Reach x ∧ edge x x from ⟨hx, h⟩)]
      exact ⟨_, ((hP hx).moves_append_reverse.append_left u.1).trans (htriv u.1 u.2.2)⟩
    · simp only [loop, hx, false_and, if_false]
      exact ⟨_, htriv u.1 u.2.2⟩
  · -- the action of a walk appends it, closed up along the paths from the base
    have key : ∀ (w : List U) (x y : U), w.head? = some x → w.getLast? = some y →
        w.IsChain edge → Reach x → ∀ u : {w : List U // w.head? = some a ∧ w.getLast? = some a},
        ∃ v : {w : List U // w.head? = some a ∧ w.getLast? = some a},
          (∃ n, MovesWithin F n v.1 (u.1 ++ (P x ++ (w ++ (P y).reverse)))) ∧
          (MulOpposite.unop (walkProd (fun x y => MulOpposite.op
            (⟨app x y, app y x, hinv x y, hinv y x⟩ : Equiv.Perm (Quotient S))) w))
            (Quotient.mk S u) = Quotient.mk S v := by
      intro w
      induction w with
      | nil => simp
      | cons z w ih =>
        intro x y hx hy hc hR u
        obtain rfl : z = x := by simpa using hx
        cases w with
        | nil =>
          obtain rfl : z = y := by simpa using hy
          refine ⟨u, ?_, rfl⟩
          have h₁ := (MovesWithin.repeat_join (F := F) (hP hR).last (P z).reverse).symm
          have h₂ := (((hP hR).moves_append_reverse).append_left u.1).trans (htriv u.1 u.2.2)
          exact ⟨_, ((h₁.append_left u.1).trans h₂).symm⟩
        | cons z' w =>
          obtain ⟨hzz, hc'⟩ := List.isChain_cons_cons.1 hc
          have hz' := hreach hzz hR
          obtain ⟨v, ⟨n, hv⟩, hve⟩ := ih z' y rfl (by simpa [List.getLast?_cons_cons] using hy)
            hc' hz' ⟨u.1 ++ loop z z', by rw [List.head?_append, u.2.1]; rfl,
              by rw [List.getLast?_append, (hends z z').2]; rfl⟩
          refine ⟨v, ?_, ?_⟩
          · simp only [loop, if_pos (And.intro hR hzz)] at hv
            obtain ⟨m, hm⟩ := hmid (u.1 ++ P z) (z' :: w ++ (P y).reverse) hz'
            have h₁ : MovesWithin F 1 (u.1 ++ P z ++ ([z'] ++ (z' :: w ++ (P y).reverse)))
                (u.1 ++ P z ++ (z' :: w ++ (P y).reverse)) :=
              .of_move (PathMove.repeated _ _ z')
            have h₂ := (MovesWithin.repeat_join (F := F) (hP hR).last
              (z' :: w ++ (P y).reverse)).append_left u.1
            simp only [List.append_assoc, List.cons_append] at hv hm h₁ h₂ ⊢
            exact ⟨_, ((hv.trans hm).trans h₁).trans h₂⟩
          · rw [walkProd_cons_cons, MulOpposite.unop_mul, Equiv.Perm.mul_apply]
            exact hve
    obtain ⟨v, ⟨n, hv⟩, hve⟩ := key w a a h₀ h₁ hc ha ⟨[a], rfl, rfl⟩
    rw [hw, MulOpposite.unop_one, Equiv.Perm.one_apply] at hve
    obtain ⟨m, hm⟩ := Quotient.exact hve
    obtain ⟨t, ht⟩ := exists_eq_cons h₀
    simp only [P, if_true, List.reverse_singleton, List.singleton_append] at hv
    have h₂ : MovesWithin F 3 ([a] ++ (a :: (w ++ [a]))) w := by
      have e₁ : MovesWithin F 2 (a :: a :: (w ++ [a])) (w ++ [a]) := by
        rw [ht]
        exact (MovesWithin.of_move (show PathMove F (a :: a :: a :: (t ++ [a]))
          (a :: a :: (t ++ [a])) from .repeated [] _ a)).trans
          (MovesWithin.of_move (show PathMove F (a :: a :: (t ++ [a])) (a :: (t ++ [a])) from
            .repeated [] _ a))
      exact e₁.trans (htriv w h₁)
    simp only [List.singleton_append] at h₂
    exact ⟨_, ((hm.trans hv).trans h₂).symm⟩

end LowDimensionalTopology.Tower
