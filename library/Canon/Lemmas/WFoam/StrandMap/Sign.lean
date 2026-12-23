import Canon.Lemmas.WFoam.StrandMap.Reword
import Mathlib.Algebra.Ring.Parity

/-!
# Signs by tails, and reversed strands

Two operations on `𝒜ˢʷ(↑ₙ)` attached to a set `S` of strands.

* `WFoamB.ArrowAlgebra.tailSign S` multiplies a diagram by `-1` for every arrow tail on a strand
  of `S`: passing a wen along these strands (the flip relation). It is an algebra map and an
  involution.
* `WFoamB.ArrowAlgebra.switchStrands S` reverses the strands of `S` and multiplies a diagram by
  `-1` for every arrow end on them: the orientation switch.
-/

namespace WFoamB

variable {n : ℕ}

namespace ArrowWord

/-- Moving a head does not change the number of tails of a word. -/
theorem countP_isLeft_move (a : ℕ) (y : ℕ ⊕ ℕ) (below : Bool) (w : List (ℕ ⊕ ℕ)) :
    (w.flatMap (move (Sum.inr a) y below)).countP Sum.isLeft = w.countP Sum.isLeft := by
  induction w with
  | nil => rfl
  | cons e t ih =>
    rw [List.flatMap_cons, List.countP_append, ih]
    unfold move
    by_cases h1 : e = Sum.inr a
    · subst h1; simp
    · rw [if_neg h1]
      by_cases h2 : e = y
      · subst h2
        cases below <;> simp [List.countP_cons, Nat.add_comm]
      · rw [if_neg h2]
        simp [List.countP_cons, Nat.add_comm]

/-- The two sides of a move are permutations of each other on every word. -/
theorem flatMap_move_perm_sides (x y : ℕ ⊕ ℕ) (w : List (ℕ ⊕ ℕ)) :
    (w.flatMap (move x y true)).Perm (w.flatMap (move x y false)) := by
  refine List.Perm.flatMap_left _ fun e _ => ?_
  unfold move
  split_ifs <;> first | rfl | exact List.Perm.swap _ _ _

/-- Reversing a word exchanges the two sides of a move. -/
theorem reverse_flatMap_move (x y : ℕ ⊕ ℕ) (below : Bool) (w : List (ℕ ⊕ ℕ)) :
    (w.flatMap (move x y below)).reverse = w.reverse.flatMap (move x y !below) := by
  induction w with
  | nil => rfl
  | cons e t ih =>
    rw [List.flatMap_cons, List.reverse_append, ih, List.reverse_cons, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    unfold move
    cases below <;> split_ifs <;> simp_all

/-- A word without the target of a move does not see the side of the move. -/
theorem flatMap_move_congr_side {x y : ℕ ⊕ ℕ} {w : List (ℕ ⊕ ℕ)} (hy : y ∉ w)
    (below below' : Bool) : w.flatMap (move x y below) = w.flatMap (move x y below') := by
  refine List.flatMap_congr fun e he => ?_
  unfold move
  split_ifs with h1 h2 <;> first | rfl | exact absurd (h2 ▸ he) hy

/-- Moving a letter next to another one keeps the length of a word up to these two. -/
theorem length_flatMap_move_add {x y : ℕ ⊕ ℕ} (hxy : x ≠ y) (below : Bool)
    (w : List (ℕ ⊕ ℕ)) :
    (w.flatMap (move x y below)).length + w.countP (· = x) = w.length + w.countP (· = y) := by
  induction w with
  | nil => rfl
  | cons e t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    by_cases h1 : e = x
    · subst h1
      rw [show move e y below e = [] from if_pos rfl]
      simp [hxy, -List.length_flatMap]
      omega
    · by_cases h2 : e = y
      · subst h2
        rw [show move x e below e = if below then [x, e] else [e, x] by
          rw [move, if_neg h1, if_pos rfl]]
        cases below <;> simp [h1, -List.length_flatMap] <;> omega
      · rw [show move x y below e = [e] by rw [move, if_neg h1, if_neg h2]]
        simp [h1, h2, -List.length_flatMap]
        omega

/-- A letter occurs at most once in a word without repetitions. -/
theorem countP_eq_of_nodup {α : Type*} [DecidableEq α] {l : List α} (h : l.Nodup) (z : α) :
    l.countP (· = z) = if z ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.countP_cons, ih h.2]
    by_cases ha : a = z
    · subst ha; simp [h.1]
    · simp [ha, Ne.symm ha]

end ArrowWord

namespace StrandDiagram

/-- The number of tails on the strands of `S`. -/
def tailsOn (S : Fin n → Bool) (D : StrandDiagram n) : ℕ :=
  (((List.finRange n).filter S).flatMap D.1).countP Sum.isLeft

/-- The number of ends on the strands of `S`. -/
def endsOn (S : Fin n → Bool) (D : StrandDiagram n) : ℕ :=
  (((List.finRange n).filter S).flatMap D.1).length

theorem tailsOn_rename (S : Fin n → Bool) {D D' : StrandDiagram n} (σ : ℕ → ℕ)
    (h : D'.1 = ArrowWord.rename σ D.1) : tailsOn S D' = tailsOn S D := by
  unfold tailsOn
  rw [h]
  induction (List.finRange n).filter S with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.countP_append, List.countP_append, ih]
    unfold ArrowWord.rename
    rw [List.countP_map]
    congr 1
    refine List.countP_congr fun e _ => ?_
    cases e <;> simp

theorem tailsOn_reattach_head (S : Fin n → Bool) (D : StrandDiagram n) {a : ℕ} {y : ℕ ⊕ ℕ}
    (ha : a < D.degree) (hy : y ∈ ArrowWord.ends D.1) (hne : Sum.inr a ≠ y) (below : Bool) :
    tailsOn S (D.reattach (Sum.inr a) y below) = tailsOn S D := by
  unfold tailsOn
  rw [reattach_val D ((ArrowWord.IsValid.mem_ends D.2 (Sum.inr a)).2 ha) hy hne]
  induction (List.finRange n).filter S with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.countP_append, List.countP_append, ih,
      ArrowWord.countP_isLeft_move]

theorem tailsOn_reattach_sides (S : Fin n → Bool) (D : StrandDiagram n) {x y : ℕ ⊕ ℕ}
    (hx : x ∈ ArrowWord.ends D.1) (hy : y ∈ ArrowWord.ends D.1) (hne : x ≠ y) :
    tailsOn S (D.reattach x y true) = tailsOn S (D.reattach x y false) := by
  unfold tailsOn
  rw [reattach_val D hx hy hne, reattach_val D hx hy hne]
  exact (List.Perm.flatMap_left _ fun i _ =>
    ArrowWord.flatMap_move_perm_sides x y (D.1 i)).countP_eq _

theorem tailsOn_stack (S : Fin n → Bool) (D E : StrandDiagram n) :
    tailsOn S (stack D E) = tailsOn S D + tailsOn S E := by
  unfold tailsOn
  rw [stack_val]
  induction (List.finRange n).filter S with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons, List.countP_append, List.countP_map] at ih ⊢
    rw [ih]
    have h : (E.1 i).countP (Sum.isLeft ∘ Sum.map (· + D.degree) (· + D.degree)) =
        (E.1 i).countP Sum.isLeft := List.countP_congr fun e _ => by cases e <;> simp
    rw [h]
    omega

/-- The diagram with the strands of `S` read downwards. -/
def reverseOn (S : Fin n → Bool) (D : StrandDiagram n) : StrandDiagram n :=
  ofWord fun i => if S i then (D.1 i).reverse else D.1 i

theorem ends_reverseOn_perm (S : Fin n → Bool) (w : Fin n → List (ℕ ⊕ ℕ)) :
    (ArrowWord.ends fun i => if S i then (w i).reverse else w i).Perm (ArrowWord.ends w) := by
  refine List.Perm.flatMap_left _ fun i _ => ?_
  split_ifs
  · exact List.reverse_perm _
  · rfl

theorem reverseOn_val (S : Fin n → Bool) (D : StrandDiagram n) :
    (D.reverseOn S).1 = fun i => if S i then (D.1 i).reverse else D.1 i :=
  ofWord_val ((ArrowWord.isValid_iff_of_perm (ends_reverseOn_perm S D.1)).2 D.2)

theorem degree_reverseOn (S : Fin n → Bool) (D : StrandDiagram n) :
    (D.reverseOn S).degree = D.degree := by
  unfold degree
  rw [reverseOn_val]
  exact ArrowWord.degree_eq_of_perm (ends_reverseOn_perm S D.1)

theorem reverseOn_rename (S : Fin n → Bool) {D D' : StrandDiagram n} (σ : ℕ → ℕ)
    (h : D'.1 = ArrowWord.rename σ D.1) :
    (D'.reverseOn S).1 = ArrowWord.rename σ (D.reverseOn S).1 ∧ endsOn S D' = endsOn S D := by
  refine ⟨?_, ?_⟩
  · rw [reverseOn_val, reverseOn_val, h]
    funext i
    unfold ArrowWord.rename
    cases hS : S i <;> simp [hS]
  · unfold endsOn
    rw [h]
    simp [ArrowWord.rename, List.length_flatMap]

/-- A strand of a valid diagram holding a given end is unique. -/
theorem eq_of_mem_of_mem (D : StrandDiagram n) {x : ℕ ⊕ ℕ} {i j : Fin n} (hi : x ∈ D.1 i)
    (hj : x ∈ D.1 j) : i = j := by
  have h := ArrowWord.IsValid.nodup D.2
  unfold ArrowWord.ends at h
  rw [List.nodup_flatMap] at h
  by_contra hij
  have : Std.Symm (Function.onFun List.Disjoint D.1) := ⟨fun _ _ h => List.disjoint_symm h⟩
  exact h.2.forall (List.mem_finRange i) (List.mem_finRange j) hij hi hj

/-- Reversing strands turns a move into a move, on the other side when the target is reversed. -/
theorem reverseOn_reattach (S : Fin n → Bool) (D : StrandDiagram n) {x y : ℕ ⊕ ℕ}
    (hx : x ∈ ArrowWord.ends D.1) {j : Fin n} (hy : y ∈ D.1 j) (hne : x ≠ y) (below : Bool) :
    (D.reattach x y below).reverseOn S =
      (D.reverseOn S).reattach x y (if S j then !below else below) := by
  have hy' : y ∈ ArrowWord.ends D.1 := List.mem_flatMap.2 ⟨j, List.mem_finRange j, hy⟩
  have h : ∀ z ∈ ArrowWord.ends D.1, z ∈ ArrowWord.ends (D.reverseOn S).1 := fun z hz => by
    rw [reverseOn_val]
    exact (ends_reverseOn_perm S D.1).mem_iff.2 hz
  apply Subtype.ext
  rw [reverseOn_val, reattach_val D hx hy' hne, reattach_val _ (h x hx) (h y hy') hne,
    reverseOn_val]
  funext i
  by_cases hij : i = j
  · subst hij
    cases hS : S i <;> simp [hS, ArrowWord.reverse_flatMap_move]
  · have hni : y ∉ D.1 i := fun h' => hij (eq_of_mem_of_mem D h' hy)
    cases hS : S i
    · simp only [hS, Bool.false_eq_true, if_false]
      exact ArrowWord.flatMap_move_congr_side hni _ _
    · simp only [hS, if_true, ArrowWord.reverse_flatMap_move]
      exact ArrowWord.flatMap_move_congr_side (by simpa using hni) _ _

/-- The ends on `S` after a move. -/
theorem endsOn_reattach (S : Fin n → Bool) (D : StrandDiagram n) {x y : ℕ ⊕ ℕ} {k j : Fin n}
    (hx : x ∈ D.1 k) (hy : y ∈ D.1 j) (hne : x ≠ y) (below : Bool) :
    endsOn S (D.reattach x y below) + (if S k then 1 else 0) =
      endsOn S D + (if S j then 1 else 0) := by
  have hmx : x ∈ ArrowWord.ends D.1 := List.mem_flatMap.2 ⟨k, List.mem_finRange k, hx⟩
  have hmy : y ∈ ArrowWord.ends D.1 := List.mem_flatMap.2 ⟨j, List.mem_finRange j, hy⟩
  unfold endsOn
  rw [reattach_val D hmx hmy hne, ← List.flatMap_assoc]
  have key := ArrowWord.length_flatMap_move_add hne below
    (((List.finRange n).filter S).flatMap D.1)
  have hnd : (((List.finRange n).filter S).flatMap D.1).Nodup := by
    have h := ArrowWord.IsValid.nodup D.2
    exact (List.Sublist.flatMap List.filter_sublist D.1).nodup h
  have hc : ∀ {z : ℕ ⊕ ℕ} {i : Fin n}, z ∈ D.1 i →
      (((List.finRange n).filter S).flatMap D.1).countP (· = z) = if S i then 1 else 0 := by
    intro z i hz
    rw [ArrowWord.countP_eq_of_nodup hnd]
    have : z ∈ ((List.finRange n).filter S).flatMap D.1 ↔ S i = true := by
      rw [List.mem_flatMap]
      refine ⟨fun ⟨l, hl, hzl⟩ => ?_, fun h => ⟨i, by simp [h], hz⟩⟩
      rw [eq_of_mem_of_mem D hz hzl]
      exact (List.mem_filter.1 hl).2
    simp [this]
  rw [hc hx, hc hy] at key
  exact key

end StrandDiagram

namespace ArrowAlgebra

variable {K : Type*} [Field K]

theorem exists_strand {D : StrandDiagram n} {x : ℕ ⊕ ℕ} (h : Sum.elim id id x < D.degree) :
    ∃ i, x ∈ D.1 i := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 ((ArrowWord.IsValid.mem_ends D.2 x).2 h)
  exact ⟨i, hi⟩

theorem respects_tailSign (S : Fin n → Bool) :
    Respects K fun D : StrandDiagram n => (-1 : K) ^ D.tailsOn S • of K D := by
  have hm : ∀ (D : StrandDiagram n) (x : ℕ ⊕ ℕ), Sum.elim id id x < D.degree →
      x ∈ ArrowWord.ends D.1 := fun D x h => (ArrowWord.IsValid.mem_ends D.2 x).2 h
  refine ⟨fun D D' σ h => ?_, fun D a b ha hb hab => ?_, fun D a b ha hb hab => ?_,
    fun D a ha => ?_⟩
  · rw [StrandDiagram.tailsOn_rename S σ h, of_eq_of_rename' σ h]
  · have h := congrArg ((-1 : K) ^ (D.reattach (Sum.inl a) (Sum.inl b) false).tailsOn S • ·)
      ((respects_of (K := K)).tc D a b ha hb hab)
    simp only [smul_zero] at h
    simp only [sumTerms, StrandDiagram.tcTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, smul_add] at h ⊢
    rw [StrandDiagram.tailsOn_reattach_sides S D (hm D (Sum.inl a) ha) (hm D (Sum.inl b) hb)
      fun e => hab (Sum.inl.inj e)]
    rwa [smul_comm, smul_comm ((-1 : ℤ) : K)]
  · have h := congrArg ((-1 : K) ^ D.tailsOn S • ·)
      ((respects_of (K := K)).fourT D a b ha hb hab)
    simp only [smul_zero] at h
    have e1 := fun β => StrandDiagram.tailsOn_reattach_head S D (y := Sum.inl b) ha
      (hm D (Sum.inl b) hb) Sum.inr_ne_inl β
    have e2 := fun β => StrandDiagram.tailsOn_reattach_head S D (y := Sum.inr b) ha
      (hm D (Sum.inr b) hb) (fun e => hab (Sum.inr.inj e)) β
    simp only [sumTerms, StrandDiagram.fourTTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, smul_add, e1, e2] at h ⊢
    simp only [smul_comm ((-1 : K) ^ D.tailsOn S)] at h
    exact h
  · have h := congrArg ((-1 : K) ^ D.tailsOn S • ·) ((respects_of (K := K)).ri D a ha)
    simp only [smul_zero] at h
    have e1 := fun β => StrandDiagram.tailsOn_reattach_head S D (y := Sum.inl a) ha
      (hm D (Sum.inl a) ha) Sum.inr_ne_inl β
    simp only [sumTerms, StrandDiagram.riTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, smul_add, e1] at h ⊢
    simp only [smul_comm ((-1 : K) ^ D.tailsOn S)] at h
    exact h

variable (K) in
/-- The sign `-1` for every tail on a strand of `S`. -/
noncomputable def tailSignLin (S : Fin n → Bool) : ArrowAlgebra K n →ₗ[K] ArrowAlgebra K n :=
  lift _ (respects_tailSign S)

theorem tailSignLin_of (S : Fin n → Bool) (D : StrandDiagram n) :
    tailSignLin K S (of K D) = (-1 : K) ^ D.tailsOn S • of K D :=
  lift_of _ _ D

variable (K) in
/-- The sign `-1` for every tail on a strand of `S`, as an algebra map. -/
noncomputable def tailSign (S : Fin n → Bool) : ArrowAlgebra K n →ₐ[K] ArrowAlgebra K n :=
  AlgHom.ofLinearMap (tailSignLin K S)
    (by
      have h1 : (1 : ArrowAlgebra K n) = of K (1 : StrandDiagram n) := by
        rw [of, ← MonoidAlgebra.one_def, map_one]
      rw [h1, tailSignLin_of]
      have h : StrandDiagram.tailsOn S (1 : StrandDiagram n) = 0 := by
        change (((List.finRange n).filter S).flatMap fun _ => ([] : List (ℕ ⊕ ℕ))).countP _ = 0
        simp
      rw [h, pow_zero, one_smul])
    (by
      intro x y
      induction x using induction_of with
      | h0 => simp
      | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
      | hof c D =>
        induction y using induction_of with
        | h0 => simp
        | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
        | hof e E =>
          simp only [smul_mul_smul_comm, map_smul, ← of_mul, tailSignLin_of]
          rw [show StrandDiagram.tailsOn S (D * E) = _ from StrandDiagram.tailsOn_stack S D E,
            pow_add])

theorem tailSign_of (S : Fin n → Bool) (D : StrandDiagram n) :
    tailSign K S (of K D) = (-1 : K) ^ D.tailsOn S • of K D :=
  tailSignLin_of S D

theorem tailSign_tailSign (S : Fin n → Bool) (x : ArrowAlgebra K n) :
    tailSign K S (tailSign K S x) = x := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    rw [map_smul, map_smul, tailSign_of, map_smul, tailSign_of, smul_smul ((-1 : K) ^ _), ← pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, one_smul]

theorem respects_switchStrands (S : Fin n → Bool) :
    Respects K fun D : StrandDiagram n => (-1 : K) ^ D.endsOn S • of K (D.reverseOn S) := by
  -- one pair of a move: the sign that the reversal of the target brings cancels the exchange
  have pair : ∀ (D : StrandDiagram n) {x y : ℕ ⊕ ℕ} {k j : Fin n}, x ∈ D.1 k → y ∈ D.1 j →
      x ≠ y →
      (((1 : ℤ) : K) • ((-1 : K) ^ (D.reattach x y true).endsOn S •
          of K ((D.reattach x y true).reverseOn S)) +
        (((-1 : ℤ)) : K) • ((-1 : K) ^ (D.reattach x y false).endsOn S •
          of K ((D.reattach x y false).reverseOn S))) =
        ((-1 : K) ^ (D.endsOn S + if S k then 1 else 0)) •
          (((1 : ℤ) : K) • of K ((D.reverseOn S).reattach x y true) +
            (((-1 : ℤ)) : K) • of K ((D.reverseOn S).reattach x y false)) := by
    intro D x y k j hx hy hne
    have hmx : x ∈ ArrowWord.ends D.1 := List.mem_flatMap.2 ⟨k, List.mem_finRange k, hx⟩
    have e := fun β => StrandDiagram.endsOn_reattach S D hx hy hne β
    have e' : ∀ β, (-1 : K) ^ (D.reattach x y β).endsOn S =
        (-1 : K) ^ (D.endsOn S + if S k then 1 else 0) * (-1 : K) ^ (if S j then 1 else 0) := by
      intro β
      have h := e β
      rw [← pow_add]
      rw [show D.endsOn S + (if S k then 1 else 0) + (if S j then 1 else 0) =
        (D.reattach x y β).endsOn S + 2 * (if S k then 1 else 0) by omega]
      rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [StrandDiagram.reverseOn_reattach S D hmx hy hne,
      StrandDiagram.reverseOn_reattach S D hmx hy hne, e', e']
    cases S j <;> simp [smul_add, add_comm]
  refine ⟨fun D D' σ h => ?_, fun D a b ha hb hab => ?_, fun D a b ha hb hab => ?_,
    fun D a ha => ?_⟩
  · obtain ⟨h1, h2⟩ := StrandDiagram.reverseOn_rename S σ h
    rw [h2, of_eq_of_rename' σ h1]
  all_goals have hd : (D.reverseOn S).degree = D.degree := StrandDiagram.degree_reverseOn S D
  · obtain ⟨k, hk⟩ := exists_strand (x := Sum.inl a) ha
    obtain ⟨j, hj⟩ := exists_strand (x := Sum.inl b) hb
    have h := (respects_of (K := K)).tc (D.reverseOn S) a b (by rwa [hd]) (by rwa [hd]) hab
    simp only [sumTerms, StrandDiagram.tcTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at h ⊢
    rw [pair D hk hj fun e => hab (Sum.inl.inj e), h, smul_zero]
  · obtain ⟨k, hk⟩ := exists_strand (x := Sum.inr a) ha
    obtain ⟨j, hj⟩ := exists_strand (x := Sum.inl b) hb
    obtain ⟨i, hi⟩ := exists_strand (x := Sum.inr b) hb
    have h := (respects_of (K := K)).fourT (D.reverseOn S) a b (by rwa [hd]) (by rwa [hd]) hab
    simp only [sumTerms, StrandDiagram.fourTTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at h ⊢
    rw [← add_assoc, pair D hk hj Sum.inr_ne_inl, pair D hk hi fun e => hab (Sum.inr.inj e),
      ← smul_add, add_assoc, h, smul_zero]
  · obtain ⟨k, hk⟩ := exists_strand (x := Sum.inr a) ha
    obtain ⟨j, hj⟩ := exists_strand (x := Sum.inl a) ha
    have h := (respects_of (K := K)).ri (D.reverseOn S) a (by rwa [hd])
    simp only [sumTerms, StrandDiagram.riTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at h ⊢
    rw [pair D hk hj Sum.inr_ne_inl, h, smul_zero]

variable (K) in
/-- The orientation switch of the strands of `S`. -/
noncomputable def switchStrands (S : Fin n → Bool) : ArrowAlgebra K n →ₗ[K] ArrowAlgebra K n :=
  lift _ (respects_switchStrands S)

theorem switchStrands_of (S : Fin n → Bool) (D : StrandDiagram n) :
    switchStrands K S (of K D) = (-1 : K) ^ D.endsOn S • of K (D.reverseOn S) :=
  lift_of _ _ D

end ArrowAlgebra

end WFoamB
