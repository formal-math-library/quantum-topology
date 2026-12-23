import Canon.Other.Proofs.FiniteType.Goussarov.ShortCircuit
import Canon.Other.Proofs.Knot.Virtual.Basic
import Canon.Other.Proofs.Lemmas.Combinatorics.FormPerm
import Canon.Other.Proofs.Lemmas.Knot.GaussCodeIso
import Canon.Other.Proofs.Lemmas.Knot.GaussMoves
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# The short-circuit closure does not depend on the word

Two words for one braid are joined by cancellations of a letter with its inverse, exchanges of
distant positive letters and positive braid relations. Under the short-circuit closure these give
second virtual moves, renumberings and third virtual moves of Gauss diagrams. Passages are
compared as lists with crossings counted in `ℕ`, so that no index has to be transported.
-/

namespace List

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private lemma formPerm_apply_of_infix {l : List α} (hl : l.Nodup) {x y : α}
    (h : [x, y] <:+: l) : l.formPerm x = y := by
  obtain ⟨s, t, rfl⟩ := h
  simpa [formPerm_apply_lt_getElem _ hl s.length (by simp)] using
    formPerm_apply_lt_getElem _ hl s.length (by simp : s.length + 1 < (s ++ [x, y] ++ t).length)

omit [DecidableEq α] [DecidableEq β] in
private lemma infix_of_infix_map {f : α → β} (hf : Function.Injective f) {l : List α} {x y : α}
    (h : [f x, f y] <:+: l.map f) : [x, y] <:+: l := by
  obtain ⟨s, t, hst⟩ := h
  obtain ⟨l₁₂, l₃, rfl, h₁₂, -⟩ := map_eq_append_iff.1 hst.symm
  obtain ⟨l₁, l₂, rfl, -, h₂⟩ := map_eq_append_iff.1 h₁₂
  have : l₂ = [x, y] := List.map_injective_iff.2 hf (by simpa using h₂)
  exact ⟨l₁, l₃, by rw [this]⟩

private lemma exists_iterate_filter {l : List α} (hl : l.Nodup) (P : α → Bool) {x : α}
    (hx : x ∈ l.filter P) :
    ∃ k, 0 < k ∧ l.formPerm^[k] x = (l.filter P).formPerm x ∧
      ∀ j, 0 < j → j < k → P (l.formPerm^[j] x) = false := by
  obtain ⟨hxl, hxP⟩ := mem_filter.1 hx
  obtain ⟨A, B, rfl⟩ := append_of_mem hxl
  have hrot : A ++ x :: B ~r x :: (B ++ A) := by
    simpa using (isRotated_append : A ++ x :: B ~r (x :: B) ++ A)
  have hrot' : (A ++ x :: B).filter P ~r (x :: (B ++ A)).filter P := by
    simpa [hxP] using (isRotated_append : A.filter P ++ (x :: B.filter P) ~r _)
  rw [formPerm_eq_of_isRotated (hl.filter P) hrot', formPerm_eq_of_isRotated hl hrot]
  replace hl : (x :: (B ++ A)).Nodup := hrot.nodup_iff.1 hl
  generalize B ++ A = R at hl ⊢
  have hiter : ∀ j : ℕ, (hj : j < (x :: R).length) →
      (x :: R).formPerm^[j] x = (x :: R)[j] := by
    intro j hj
    have := formPerm_pow_apply_getElem (x :: R) hl j 0 (by simp)
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hj, getElem_cons_zero] at this
    rw [← Equiv.Perm.coe_pow, this]
  rcases h : R.filter P with _ | ⟨y, rest⟩
  · refine ⟨(x :: R).length, by simp, ?_, fun j h0 hj => ?_⟩
    · rw [← Equiv.Perm.coe_pow, formPerm_pow_length_eq_one_of_nodup _ hl, filter_cons_of_pos hxP, h,
        formPerm_singleton]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hiter _ hj, getElem_cons_succ]
      simpa using (filter_eq_nil_iff.1 h) _ (getElem_mem (by simpa using hj))
  · obtain ⟨l₁, l₂, rfl, h₁, hy, -⟩ := filter_eq_cons_iff.1 h
    refine ⟨l₁.length + 1, by omega, ?_, fun j h0 hj => ?_⟩
    · have hnd := hl.filter P
      rw [filter_cons_of_pos hxP, h] at hnd
      rw [hiter _ (by simp), filter_cons_of_pos hxP, h, formPerm_apply_head _ _ _ hnd]
      simp
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hiter _ (by simp; omega), getElem_cons_succ, getElem_append_left (by omega)]
      simpa using h₁ _ (getElem_mem (by omega))

end List

namespace Canon

namespace BraidGroup

variable {n : ℕ}

/-- The passages of a strand, with the crossings counted in `ℕ`. -/
def indexedPassages (w : BraidWord n) (p : Fin n) : List (ℕ × Bool) :=
  (strandPassages w p).map (Prod.map Fin.val id)

theorem toPerm_ofWord_cons (l : Fin (n - 1) × Bool) (w : BraidWord n) :
    toPerm (ofWord (l :: w)) = Equiv.swap (left l.1) (right l.1) * toPerm (ofWord w) := by
  cases l with | mk i s => cases s <;> simp [Equiv.swap_inv]

theorem indexedPassages_nil (p : Fin n) : indexedPassages ([] : BraidWord n) p = [] := rfl

theorem indexedPassages_cons (l : Fin (n - 1) × Bool) (w : BraidWord n) (p : Fin n) :
    indexedPassages (l :: w) p =
      (if p = left l.1 then [(0, !l.2)] else if p = right l.1 then [(0, l.2)] else []) ++
        (indexedPassages w (Equiv.swap (left l.1) (right l.1) p)).map (Prod.map (· + 1) id) := by
  simp only [indexedPassages, strandPassages, List.map_append, List.map_map]
  congr 1
  split_ifs <;> rfl

theorem indexedPassages_append (u v : BraidWord n) (p : Fin n) :
    indexedPassages (u ++ v) p = indexedPassages u p ++
      (indexedPassages v ((toPerm (ofWord u)).symm p)).map (Prod.map (u.length + ·) id) := by
  induction u generalizing p with
  | nil =>
    have hid : Prod.map (fun x : ℕ => x) (id : Bool → Bool) = id := rfl
    simp [indexedPassages_nil, hid, List.map_id, Equiv.Perm.one_def]
  | cons l u ih =>
    rw [List.cons_append, indexedPassages_cons, ih, indexedPassages_cons, toPerm_ofWord_cons,
      List.map_append, List.map_map, List.append_assoc]
    congr 3
    funext x
    simp [Prod.map, add_comm, add_left_comm]

/-- The strand that makes a given passage. -/
def passageStrand (w : BraidWord n) (x : Fin w.length × Bool) : Fin n :=
  toPerm (ofWord (w.take x.1))
    (if x.2 = (w.get x.1).2 then right (w.get x.1).1 else left (w.get x.1).1)

theorem mem_strandPassages_iff (w : BraidWord n) (x : Fin w.length × Bool) (p : Fin n) :
    x ∈ strandPassages w p ↔ p = passageStrand w x := by
  induction w generalizing p with
  | nil => exact x.1.elim0
  | cons l w ih =>
    obtain ⟨c, b⟩ := x
    obtain ⟨i, s⟩ := l
    have hne : left i ≠ right i := by simp [left, right, Fin.ext_iff]
    induction c using Fin.cases with
    | zero =>
      simp only [strandPassages, List.mem_append, List.mem_map, passageStrand]
      by_cases h₁ : p = left i
      · subst h₁; cases b <;> cases s <;> simp [hne, Fin.succ_ne_zero]
      · by_cases h₂ : p = right i
        · subst h₂; cases b <;> cases s <;> simp [hne.symm, Fin.succ_ne_zero]
        · cases b <;> cases s <;> simp [h₁, h₂, Fin.succ_ne_zero]
    | succ c =>
      have key : ((c.succ, b) : Fin (w.length + 1) × Bool) ∈ (strandPassages w
          (Equiv.swap (left i) (right i) p)).map (Prod.map Fin.succ id) ↔
          Equiv.swap (left i) (right i) p = passageStrand w (c, b) := by
        rw [← ih (c, b), show ((c.succ, b) : Fin (w.length + 1) × Bool) =
          Prod.map Fin.succ id (c, b) from rfl,
          List.mem_map_of_injective ((Fin.succ_injective _).prodMap Function.injective_id)]
      have hhead : ∀ q : Bool, ((c.succ, b) : Fin (w.length + 1) × Bool) ≠ (0, q) := fun q h =>
        Fin.succ_ne_zero c (congrArg Prod.fst h)
      simp only [strandPassages, List.mem_append]
      rw [key]
      have : passageStrand ((i, s) :: w) (c.succ, b) =
          Equiv.swap (left i) (right i) (passageStrand w (c, b)) := by
        simp only [passageStrand, List.get_eq_getElem, Fin.val_succ, List.take_succ_cons,
          List.getElem_cons_succ, toPerm_ofWord_cons, Equiv.Perm.mul_apply]
      rw [this, Equiv.swap_apply_eq_iff]
      split_ifs <;> simp [hhead]

theorem nodup_strandPassages (w : BraidWord n) (p : Fin n) : (strandPassages w p).Nodup := by
  induction w generalizing p with
  | nil => exact List.nodup_nil
  | cons l w ih =>
    have h0 : ∀ (b : Bool) (L : List (Fin w.length × Bool)),
        ((0, b) : Fin (w.length + 1) × Bool) ∉ L.map (Prod.map Fin.succ id) := fun b L h => by
      obtain ⟨y, -, hy⟩ := List.mem_map.1 h
      exact Fin.succ_ne_zero _ (congrArg Prod.fst hy)
    have hm := (ih (Equiv.swap (left l.1) (right l.1) p)).map
      ((Fin.succ_injective w.length).prodMap Function.injective_id)
    rw [strandPassages]
    split_ifs <;> first | exact hm | exact List.nodup_cons.2 ⟨h0 _ _, hm⟩

theorem mem_closurePassages (w : BraidWord n) (x : Fin w.length × Bool) :
    x ∈ closurePassages w := by
  simp only [closurePassages, List.mem_flatten, List.mem_map]
  refine ⟨_, ⟨passageStrand w x, List.mem_finRange _, rfl⟩, ?_⟩
  split_ifs <;> simp [mem_strandPassages_iff]

theorem nodup_closurePassages (w : BraidWord n) : (closurePassages w).Nodup := by
  refine List.nodup_flatten.2 ⟨?_, List.pairwise_map.2 ?_⟩
  · intro L hL
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hL
    split_ifs <;> simp [nodup_strandPassages]
  · refine List.Pairwise.imp (fun hab => ?_) (List.nodup_finRange n)
    intro x hx hy
    refine hab ?_
    have mem : ∀ j : Fin n, x ∈ (if Even (j : ℕ) then strandPassages w j
        else (strandPassages w j).reverse) → j = passageStrand w x := fun j h => by
      split_ifs at h <;> simpa [mem_strandPassages_iff] using h
    rw [mem _ hx, mem _ hy]

theorem mem_indexedPassages_iff (w : BraidWord n) (c : Fin w.length) (b : Bool) (p : Fin n) :
    ((c : ℕ), b) ∈ indexedPassages w p ↔ p = passageStrand w (c, b) := by
  rw [indexedPassages, show ((c : ℕ), b) = Prod.map Fin.val id (c, b) from rfl,
    List.mem_map_of_injective (Fin.val_injective.prodMap Function.injective_id),
    mem_strandPassages_iff]

theorem fst_lt_of_mem_indexedPassages {w : BraidWord n} {p : Fin n} {x : ℕ × Bool}
    (h : x ∈ indexedPassages w p) : x.1 < w.length := by
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 h
  exact y.1.isLt

theorem closureSign_eq (w : BraidWord n) (c : Fin w.length) :
    closureSign w c = ((w.get c).2 ==
      decide (Even ((passageStrand w (c, true) : ℕ) + (passageStrand w (c, false) : ℕ)))) := by
  unfold closureSign passageStrand
  cases (w.get c).2 <;> simp [add_comm]

/-- The Gauss diagram of the short-circuit closure. -/
def closureGauss (w : BraidWord n) : GaussDiagram where
  numArrows := w.length
  numEmptyCircles := if w.length = 0 then 1 else 0
  next := (closurePassages w).formPerm
  isPositive := closureSign w

theorem numCircles_closureGauss (w : BraidWord n) : (closureGauss w).numCircles = 1 := by
  rw [GaussDiagram.numCircles_eq_card_quotient]
  rcases Nat.eq_zero_or_pos w.length with h | h
  · have : IsEmpty (Fin (closureGauss w).numArrows × Bool) :=
      ⟨fun x => absurd x.1.isLt (by simp [closureGauss, h])⟩
    have : IsEmpty (Quotient (closureGauss w).circleSetoid) :=
      ⟨Quotient.ind fun x => isEmptyElim x⟩
    rw [Nat.card_of_isEmpty, zero_add]
    simp [closureGauss, h]
  · have hm := mem_closurePassages w
    have hnd := nodup_closurePassages w
    obtain ⟨i₀, hi₀, hx₀⟩ := List.getElem_of_mem (hm (⟨0, h⟩, true))
    have hpos : 0 < (closurePassages w).length := by omega
    have key : ∀ x, (closureGauss w).circleSetoid ((closurePassages w)[0]'hpos) x := by
      intro x
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hm x)
      refine GaussDiagram.circleSetoid_iff.2 ⟨i, ?_⟩
      rw [← Equiv.Perm.coe_pow]
      refine (List.formPerm_pow_apply_getElem _ hnd i 0 hpos).trans ?_
      congr 1
      rw [Nat.zero_add, Nat.mod_eq_of_lt hi]
    have : Subsingleton (Quotient (closureGauss w).circleSetoid) :=
      ⟨Quotient.ind₂ fun a b => Quotient.sound (.trans _ _ _ (.symm _ _ (key a)) (key b))⟩
    have : Nonempty (Quotient (closureGauss w).circleSetoid) :=
      ⟨Quotient.mk _ ((closurePassages w)[0]'hpos)⟩
    rw [Nat.card_unique]
    simp [closureGauss, Nat.pos_iff_ne_zero.1 h]

/-- The closure passages, with the crossings counted in `ℕ`. -/
theorem map_closurePassages (w : BraidWord n) :
    (closurePassages w).map (Prod.map Fin.val id) = ((List.finRange n).map fun j : Fin n =>
      if Even (j : ℕ) then indexedPassages w j else (indexedPassages w j).reverse).flatten := by
  simp only [closurePassages, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  by_cases h : Even (j : ℕ) <;> simp [Function.comp, indexedPassages, h]

/-- One change of a word that keeps its braid. -/
def IsWordMove (w w' : BraidWord n) : Prop :=
  (∃ u v i s, w = u ++ ([(i, s), (i, !s)] ++ v) ∧ w' = u ++ v) ∨
    (∃ u v, ∃ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∧
      w = u ++ ([(i, true), (j, true)] ++ v) ∧ w' = u ++ ([(j, true), (i, true)] ++ v)) ∨
    ∃ u v, ∃ i j : Fin (n - 1), (i : ℕ) + 1 = j ∧
      w = u ++ ([(i, true), (j, true), (i, true)] ++ v) ∧
      w' = u ++ ([(j, true), (i, true), (j, true)] ++ v)

theorem IsWordMove.cons {w w' : BraidWord n} (h : IsWordMove w w') (l : Fin (n - 1) × Bool) :
    IsWordMove (l :: w) (l :: w') := by
  rcases h with ⟨u, v, i, s, rfl, rfl⟩ | ⟨u, v, i, j, h, rfl, rfl⟩ | ⟨u, v, i, j, h, rfl, rfl⟩
  · exact Or.inl ⟨l :: u, v, i, s, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨l :: u, v, i, j, h, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨l :: u, v, i, j, h, rfl, rfl⟩)

/-- Putting a generator in front of a word, as a permutation of the words up to moves. -/
def prependGenerator (i : Fin (n - 1)) : Equiv.Perm (Quot (IsWordMove (n := n))) where
  toFun := Quot.map ((i, true) :: ·) fun _ _ h => h.cons _
  invFun := Quot.map ((i, false) :: ·) fun _ _ h => h.cons _
  left_inv := Quot.ind fun w => Quot.sound (Or.inl ⟨[], w, i, false, rfl, rfl⟩)
  right_inv := Quot.ind fun w => Quot.sound (Or.inl ⟨[], w, i, true, rfl, rfl⟩)

/-- Two words for one braid are joined by moves. -/
theorem eqvGen_isWordMove {w w' : BraidWord n} (h : ofWord w = ofWord w') :
    Relation.EqvGen IsWordMove w w' := by
  let φ : BraidGroup n →* Equiv.Perm (Quot (IsWordMove (n := n))) :=
    lift prependGenerator
      (fun i j h => Equiv.ext <| Quot.ind fun v =>
        Quot.sound (Or.inr (Or.inl ⟨[], v, i, j, h, rfl, rfl⟩)))
      (fun i j h => Equiv.ext <| Quot.ind fun v =>
        Quot.sound (Or.inr (Or.inr ⟨[], v, i, j, h, rfl, rfl⟩)))
  have hφ : ∀ w, φ (ofWord w) (Quot.mk _ []) = Quot.mk _ w := by
    intro w
    induction w with
    | nil => simp
    | cons l w ih =>
      obtain ⟨i, s⟩ := l
      rw [ofWord_cons, map_mul, Equiv.Perm.mul_apply, ih]
      cases s
      · simp [φ, lift_σ, Equiv.Perm.inv_def]; rfl
      · simp [φ, lift_σ]; rfl
  exact Quot.eqvGen_exact ((hφ w).symm.trans ((congrArg (fun β => φ β _) h).trans (hφ w')))

variable {u v W W' w w' : BraidWord n}

theorem indexedPassages_window (u W v : BraidWord n) (p : Fin n) :
    indexedPassages (u ++ (W ++ v)) p = indexedPassages u p ++
      ((indexedPassages W ((toPerm (ofWord u)).symm p)).map (Prod.map (u.length + ·) id) ++
        (indexedPassages v ((toPerm (ofWord W)).symm ((toPerm (ofWord u)).symm p))).map
          (Prod.map (u.length + W.length + ·) id)) := by
  rw [indexedPassages_append, indexedPassages_append, List.map_append, List.map_map]
  congr 3
  funext x
  simp [Prod.map, add_assoc]

/-- A map of passages that is concentrated in a window passes from the window to the words. -/
theorem indexedPassages_window_map (F : ℕ × Bool → ℕ × Bool) (hW : ofWord W = ofWord W')
    (hlen : W.length = W'.length)
    (hF : ∀ x, x.1 < u.length ∨ u.length + W.length ≤ x.1 → F x = x)
    (hmap : ∀ q, (indexedPassages W' q).map (Prod.map (u.length + ·) id) =
      ((indexedPassages W q).map (Prod.map (u.length + ·) id)).map F) (p : Fin n) :
    indexedPassages (u ++ (W' ++ v)) p = (indexedPassages (u ++ (W ++ v)) p).map F := by
  rw [indexedPassages_window, indexedPassages_window, List.map_append, List.map_append, ← hW,
    hlen, hmap]
  refine congrArg₂ _ ?_ (congrArg₂ _ rfl ?_)
  · exact (List.map_id' _).symm.trans (List.map_congr_left fun x hx =>
      (hF x (Or.inl (fst_lt_of_mem_indexedPassages hx))).symm)
  · rw [List.map_map]
    refine List.map_congr_left fun x _ => (hF _ (Or.inr ?_)).symm
    simp [hlen]

theorem passageStrand_window {q : Fin n} {j : ℕ} {b : Bool}
    (hj : (j, b) ∈ indexedPassages W q) (c : Fin (u ++ (W ++ v)).length)
    (hc : (c : ℕ) = u.length + j) :
    passageStrand (u ++ (W ++ v)) (c, b) = toPerm (ofWord u) q := by
  refine ((mem_indexedPassages_iff _ c b _).1 ?_).symm
  rw [indexedPassages_window, Equiv.symm_apply_apply, hc]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨_, hj, rfl⟩))

/-- Neighbours on a strand are neighbours on the closure, in the direction of the strand. -/
theorem formPerm_closurePassages_of_infix {w : BraidWord n} {p : Fin n}
    {x y : Fin w.length × Bool}
    (h : [Prod.map Fin.val id x, Prod.map Fin.val id y] <:+: indexedPassages w p) :
    if Even (p : ℕ) then (closurePassages w).formPerm x = y
      else (closurePassages w).formPerm y = x := by
  have h' := List.infix_of_infix_map (Fin.val_injective.prodMap Function.injective_id) h
  have hmem : (if Even (p : ℕ) then strandPassages w p else (strandPassages w p).reverse) ∈
      (List.finRange n).map fun j : Fin n =>
        if Even (j : ℕ) then strandPassages w j else (strandPassages w j).reverse :=
    List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩
  have hsub := List.infix_of_mem_flatten hmem
  split_ifs at hsub ⊢ with hp
  · exact List.formPerm_apply_of_infix (nodup_closurePassages w) (h'.trans hsub)
  · exact List.formPerm_apply_of_infix (nodup_closurePassages w)
      ((List.reverse_infix.2 h' : [y, x] <:+: _).trans hsub)

/-- Words whose passages agree after changing places of neighbours and renumbering. -/
theorem closureGauss_isIso (e : Fin w.length ≃ Fin w'.length)
    (T : Equiv.Perm (Fin w.length × Bool)) (hT : Function.Involutive T)
    (F : ℕ × Bool → ℕ × Bool)
    (hF : ∀ x, Prod.map Fin.val id (Prod.map e id (T x)) = F (Prod.map Fin.val id x))
    (hmap : ∀ p, indexedPassages w' p = (indexedPassages w p).map F)
    (hstrand : ∀ x, passageStrand w (T x) = passageStrand w x)
    (hexp : ∀ c, (w'.get (e c)).2 = (w.get c).2) :
    GaussDiagram.IsIso
      { closureGauss w with
        next := (T * (closurePassages w).formPerm * T : Equiv.Perm (Fin w.length × Bool)) }
      (closureGauss w') := by
  have hinj : Function.Injective (Prod.map e (id : Bool → Bool) ∘ T) :=
    (e.injective.prodMap Function.injective_id).comp T.injective
  have hs : ∀ p, strandPassages w' p = (strandPassages w p).map (Prod.map e id ∘ T) := fun p => by
    refine List.map_injective_iff.2 (Fin.val_injective.prodMap Function.injective_id) ?_
    show indexedPassages w' p = _
    rw [hmap, indexedPassages, List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => (hF x).symm
  have hL : closurePassages w' = (closurePassages w).map (Prod.map e id ∘ T) := by
    simp only [closurePassages, List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    by_cases h : Even (j : ℕ) <;> simp [h, hs]
  have hp : ∀ c b, passageStrand w' (e c, b) = passageStrand w (c, b) := fun c b => by
    rw [← hstrand (c, b)]
    refine ((mem_strandPassages_iff _ _ _).1 ?_).symm
    rw [hs, List.mem_map]
    exact ⟨T (c, b), (mem_strandPassages_iff _ _ _).2 rfl, by simp [hT (c, b)]⟩
  refine ⟨?_, e, fun c => ?_, fun x => ?_⟩
  · have : w.length = w'.length := by simpa using Fintype.card_congr e
    simp [closureGauss, this]
  · have hsign : ∀ c, closureSign w' (e c) = closureSign w c := fun c => by
      rw [closureSign_eq, closureSign_eq, hexp, hp, hp]
    exact hsign c
  · show (closurePassages w').formPerm (Prod.map e id x) =
      Prod.map e id (T ((closurePassages w).formPerm (T x)))
    have := List.formPerm_map_apply_o hinj (nodup_closurePassages w)
      (mem_closurePassages w (T x))
    rw [hL]
    simpa [hT x] using this

/-- Positive windows have positive letters, and nothing else changes. -/
theorem exponent_window (hlen : W.length = W'.length) (hW : ∀ l ∈ W, l.2 = true)
    (hW' : ∀ l ∈ W', l.2 = true) (c : Fin (u ++ (W ++ v)).length)
    (c' : Fin (u ++ (W' ++ v)).length)
    (hout : (c : ℕ) < u.length ∨ u.length + W.length ≤ c → (c' : ℕ) = c)
    (hin : u.length ≤ (c : ℕ) → (c : ℕ) < u.length + W.length →
      u.length ≤ (c' : ℕ) ∧ (c' : ℕ) < u.length + W.length) :
    ((u ++ (W' ++ v)).get c').2 = ((u ++ (W ++ v)).get c).2 := by
  obtain ⟨c, hc⟩ := c
  obtain ⟨c', hc'⟩ := c'
  simp only at hout hin ⊢
  simp only [List.get_eq_getElem]
  rcases lt_or_ge c u.length with h | h
  · obtain rfl := hout (Or.inl h)
    simp [h]
  rcases lt_or_ge c (u.length + W.length) with h' | h'
  · obtain ⟨g, g'⟩ := hin h h'
    rw [List.getElem_append_right g, List.getElem_append_left (by omega),
      List.getElem_append_right h, List.getElem_append_left (by omega),
      hW' _ (List.getElem_mem _), hW _ (List.getElem_mem _)]
  · obtain rfl := hout (Or.inr h')
    rw [List.getElem_append_right h, List.getElem_append_right (by omega),
      List.getElem_append_right h, List.getElem_append_right (by omega)]
    simp [hlen]

/-- Distant positive letters change places by a renumbering. -/
theorem closureGauss_comm (u v : BraidWord n) {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    (closureGauss (u ++ ([(i, true), (j, true)] ++ v))).IsIso
      (closureGauss (u ++ ([(j, true), (i, true)] ++ v))) := by
  set F : ℕ × Bool → ℕ × Bool := Prod.map (Equiv.swap u.length (u.length + 1)) id with hF
  have hlen : ∀ a b : Fin (n - 1) × Bool, (u ++ ([a, b] ++ v)).length = u.length + v.length + 2 :=
    fun a b => by simp; omega
  let e : Fin (u ++ ([(i, true), (j, true)] ++ v)).length ≃
      Fin (u ++ ([(j, true), (i, true)] ++ v)).length :=
    (finCongr ((hlen _ _).trans (hlen _ _).symm)).trans
      (Equiv.swap ⟨u.length, by simp⟩ ⟨u.length + 1, by simp⟩)
  have he : ∀ c, (e c : ℕ) = Equiv.swap u.length (u.length + 1) (c : ℕ) := fun c => by
    simp only [e, Equiv.trans_apply, finCongr_apply, Equiv.swap_apply_def, Fin.ext_iff,
        Fin.val_cast]
    split_ifs <;> rfl
  have key := closureGauss_isIso e 1 (fun _ => rfl) F
    (fun x => by simp [hF, Prod.map, he]) (fun p => indexedPassages_window_map (u := u) (v := v)
      (W := [(i, true), (j, true)]) (W' := [(j, true), (i, true)]) F (by simp [σ_comm h]) rfl
          (fun x hx => by
        obtain ⟨c, b⟩ := x
        simp only [hF, Prod.map, id, Prod.mk.injEq, and_true, Equiv.swap_apply_def]
        simp only [List.length_cons, List.length_nil] at hx
        split_ifs <;> omega) (fun q => ?_) p) (fun _ => rfl)
    (fun c => exponent_window (u := u) (v := v) (W := [(i, true), (j, true)])
      (W' := [(j, true), (i, true)]) rfl (by simp) (by simp) c (e c)
      (fun hc => by
        simp only [List.length_cons, List.length_nil] at hc
        rw [he, Equiv.swap_apply_def]; split_ifs <;> omega)
      (fun h₁ h₂ => by
        simp only [List.length_cons, List.length_nil] at h₂ ⊢
        rw [he, Equiv.swap_apply_def]; split_ifs <;> omega))
  · simpa [closureGauss] using key
  have : left i ≠ left j ∧ left i ≠ right j ∧ right i ≠ left j ∧ right i ≠ right j ∧
      left i ≠ right i ∧ left j ≠ right j := by
    simp [left, right, Fin.ext_iff]; omega
  simp only [indexedPassages_cons, indexedPassages_nil, List.map_nil, List.append_nil, hF]
  by_cases h₁ : q = left i
  · simp [h₁, this,
      Equiv.swap_apply_of_ne_of_ne]
  by_cases h₂ : q = right i
  · simp [h₂, this,
      this.2.2.2.2.1.symm, Equiv.swap_apply_of_ne_of_ne]
  by_cases h₃ : q = left j
  · simp [h₃, this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.1.symm,
      Equiv.swap_apply_of_ne_of_ne]
  by_cases h₄ : q = right j
  · simp [h₄, this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.1.symm,
      this.2.2.2.2.2.symm, Equiv.swap_apply_of_ne_of_ne]
  simp [h₁, h₂, h₃, h₄, Equiv.swap_apply_of_ne_of_ne]

/-- The passages of the three strands of a braid relation, before and after. -/
theorem indexedPassages_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) (q : Fin n) :
    let W := [(i, true), (j, true), (i, true)]
    let W' := [(j, true), (i, true), (j, true)]
    (q = left i ∧ indexedPassages W q = [(0, false), (1, false)] ∧
      indexedPassages W' q = [(1, false), (2, false)]) ∨
    (q = right i ∧ indexedPassages W q = [(0, true), (2, false)] ∧
      indexedPassages W' q = [(0, false), (2, true)]) ∨
    (q = right j ∧ indexedPassages W q = [(1, true), (2, true)] ∧
      indexedPassages W' q = [(0, true), (1, true)]) ∨
    indexedPassages W q = [] ∧ indexedPassages W' q = [] := by
  intro W W'
  have hj : left j = right i := by simp [left, right, h]
  have hab : left i ≠ right i := by simp [left, right, Fin.ext_iff]
  have hac : left i ≠ right j := by simp [left, right, Fin.ext_iff]; omega
  have hbc : right i ≠ right j := by simp [right, Fin.ext_iff]; omega
  by_cases h₁ : q = left i
  · subst h₁
    simp [W, W', indexedPassages_cons, indexedPassages_nil, hj, hab, hac, hac.symm,
      hbc.symm, Equiv.swap_apply_of_ne_of_ne]
  by_cases h₂ : q = right i
  · subst h₂
    simp [W, W', indexedPassages_cons, indexedPassages_nil, hj, hab, hab.symm, hac, hac.symm, hbc,
      hbc.symm, Equiv.swap_apply_of_ne_of_ne]
  by_cases h₃ : q = right j
  · subst h₃
    simp [W, W', indexedPassages_cons, indexedPassages_nil, hj, hab, hab.symm, hac, hac.symm,
      hbc.symm, Equiv.swap_apply_of_ne_of_ne]
  simp [W, W', indexedPassages_cons, indexedPassages_nil, hj, h₁, h₂, h₃,
    Equiv.swap_apply_of_ne_of_ne]

/-- Where the six passages of a triangle at the crossings `m`, `m + 1`, `m + 2` go in the third
move: neighbours change places and the outer crossings exchange their numbers. -/
def triangleRenumber (m : ℕ) (x : ℕ × Bool) : ℕ × Bool :=
  if x.1 = m then (if x.2 then (m, false) else (m + 1, false))
  else if x.1 = m + 1 then (if x.2 then (m, true) else (m + 2, false))
  else if x.1 = m + 2 then (if x.2 then (m + 1, true) else (m + 2, true))
  else x

theorem triangleRenumber_spec {N : ℕ} {m : ℕ} (tm tb mb : Fin N) (htm : (tm : ℕ) = m + 2)
    (htb : (tb : ℕ) = m + 1) (hmb : (mb : ℕ) = m) (c : Fin N) (b : Bool) :
    let y := (Equiv.swap (tm, true) (tb, true) * Equiv.swap (tm, false) (mb, true) *
      Equiv.swap (tb, false) (mb, false) : Equiv.Perm (Fin N × Bool)) (c, b)
    (Equiv.swap m (m + 2) (y.1 : ℕ), y.2) = triangleRenumber m ((c : ℕ), b) := by
  intro y
  have h₁ : tm ≠ tb := by simp [Fin.ext_iff, htm, htb]
  have h₂ : tb ≠ mb := by simp [Fin.ext_iff, htb, hmb]
  have h₃ : tm ≠ mb := by simp [Fin.ext_iff, htm, hmb]
  by_cases ha : c = tm
  · subst ha
    cases b <;> simp [y, triangleRenumber, h₁, h₂.symm, h₃, h₃.symm, htm, htb, hmb,
      Equiv.swap_apply_of_ne_of_ne]
  by_cases hb : c = tb
  · subst hb
    cases b <;> simp [y, triangleRenumber, h₁.symm, h₂, h₂.symm, h₃.symm, htm, htb, hmb,
      Equiv.swap_apply_of_ne_of_ne]
  by_cases hc : c = mb
  · subst hc
    cases b <;> simp [y, triangleRenumber, h₁, h₁.symm, h₂, h₂.symm, htm, htb, hmb,
      Equiv.swap_apply_of_ne_of_ne]
  have ha' : (c : ℕ) ≠ m + 2 := fun h => ha (Fin.ext (h.trans htm.symm))
  have hb' : (c : ℕ) ≠ m + 1 := fun h => hb (Fin.ext (h.trans htb.symm))
  have hc' : (c : ℕ) ≠ m := fun h => hc (Fin.ext (h.trans hmb.symm))
  simp [y, triangleRenumber, ha, hb, hc, ha', hb', hc', Equiv.swap_apply_of_ne_of_ne]

/-- The positive braid relation is a third move. -/
theorem closureGauss_braid (u v : BraidWord n) {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    (closureGauss (u ++ ([(i, true), (j, true), (i, true)] ++ v))).IsThirdMove
      (closureGauss (u ++ ([(j, true), (i, true), (j, true)] ++ v))) := by
  set W : BraidWord n := [(i, true), (j, true), (i, true)] with hW
  set W' : BraidWord n := [(j, true), (i, true), (j, true)] with hW'
  have hwl : (u ++ (W ++ v)).length = u.length + v.length + 3 := by simp [hW]; omega
  have hwl' : (u ++ (W' ++ v)).length = u.length + v.length + 3 := by simp [hW']; omega
  obtain ⟨tm, htm⟩ : ∃ c : Fin (u ++ (W ++ v)).length, (c : ℕ) = u.length + 2 :=
    ⟨⟨_, by omega⟩, rfl⟩
  obtain ⟨tb, htb⟩ : ∃ c : Fin (u ++ (W ++ v)).length, (c : ℕ) = u.length + 1 :=
    ⟨⟨_, by omega⟩, rfl⟩
  obtain ⟨mb, hmb⟩ : ∃ c : Fin (u ++ (W ++ v)).length, (c : ℕ) = u.length + 0 :=
    ⟨⟨_, by omega⟩, rfl⟩
  set T : Equiv.Perm (Fin (u ++ (W ++ v)).length × Bool) := Equiv.swap (tm, true) (tb, true) *
    Equiv.swap (tm, false) (mb, true) * Equiv.swap (tb, false) (mb, false) with hTdef
  have hne : tm ≠ tb ∧ tb ≠ mb ∧ tm ≠ mb := by simp [Fin.ext_iff, htm, htb, hmb]
  have hT : Function.Involutive T :=
    (closureGauss (u ++ (W ++ v))).triangleSwap_involutive hne.1 hne.2.1 hne.2.2
  let e : Fin (u ++ (W ++ v)).length ≃ Fin (u ++ (W' ++ v)).length :=
    (finCongr (hwl.trans hwl'.symm)).trans
      (Equiv.swap ⟨u.length, by omega⟩ ⟨u.length + 2, by omega⟩)
  have he : ∀ c, (e c : ℕ) = Equiv.swap u.length (u.length + 2) (c : ℕ) := fun c => by
    simp only [e, Equiv.trans_apply, finCongr_apply, Equiv.swap_apply_def, Fin.ext_iff,
      Fin.val_cast]
    split_ifs <;> rfl
  have hmap : ∀ p, indexedPassages (u ++ (W' ++ v)) p =
      (indexedPassages (u ++ (W ++ v)) p).map (triangleRenumber u.length) := fun p => by
    refine indexedPassages_window_map (u := u) (v := v) (W := W) (W' := W') _
      (by simpa [hW, hW', mul_assoc] using σ_braid h) rfl
      (fun x hx => ?_) (fun q => ?_) p
    · simp only [hW, List.length_cons, List.length_nil] at hx
      unfold triangleRenumber
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · rcases indexedPassages_braid h q with ⟨-, e₁, e₂⟩ | ⟨-, e₁, e₂⟩ | ⟨-, e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
        simp [W, W', e₁, e₂, triangleRenumber]
  have mem : ∀ {q : Fin n} {k : ℕ} {b : Bool} {c : Fin (u ++ (W ++ v)).length},
      (c : ℕ) = u.length + k → (k, b) ∈ indexedPassages W q →
      passageStrand (u ++ (W ++ v)) (c, b) = toPerm (ofWord u) q :=
    fun hc hk => passageStrand_window hk _ hc
  have hval : indexedPassages W (left i) = [(0, false), (1, false)] ∧
      indexedPassages W (right i) = [(0, true), (2, false)] ∧
      indexedPassages W (right j) = [(1, true), (2, true)] := by
    have hab : left i ≠ right i := by simp [left, right, Fin.ext_iff]
    have hac : left i ≠ right j := by simp [left, right, Fin.ext_iff]; omega
    have hbc : right i ≠ right j := by simp [right, Fin.ext_iff]; omega
    have hl : left j = right i := by simp [left, right, h]
    simp [hW, indexedPassages_cons, indexedPassages_nil, hl, hab, hab.symm, hac, hac.symm,
      hbc.symm, Equiv.swap_apply_of_ne_of_ne]
  obtain ⟨ha, hb, hc⟩ := hval
  have s₁ := mem (b := true) htm (q := right j) (by simp [hc])
  have s₂ := mem (b := true) htb (q := right j) (by simp [hc])
  have s₃ := mem (b := false) htm (q := right i) (by simp [hb])
  have s₄ := mem (b := true) hmb (q := right i) (by simp [hb])
  have s₅ := mem (b := false) htb (q := left i) (by simp [ha])
  have s₆ := mem (b := false) hmb (q := left i) (by simp [ha])
  have adj : ∀ (q : Fin n) (x y : Fin (u ++ (W ++ v)).length × Bool) (a b : ℕ × Bool),
      Prod.map Fin.val id x = Prod.map (u.length + ·) id a →
      Prod.map Fin.val id y = Prod.map (u.length + ·) id b → indexedPassages W q = [a, b] →
      if Even (toPerm (ofWord u) q : ℕ) then (closurePassages (u ++ (W ++ v))).formPerm x = y
        else (closurePassages (u ++ (W ++ v))).formPerm y = x := fun q x y a b hx hy hq => by
    refine formPerm_closurePassages_of_infix ?_
    rw [hx, hy, indexedPassages_window, Equiv.symm_apply_apply, hq, ← List.append_assoc]
    exact ⟨_, _, rfl⟩
  have aT := adj (right j) (tb, true) (tm, true) _ _ (by simp [htb]) (by simp [htm]) hc
  have aM := adj (right i) (mb, true) (tm, false) _ _ (by simp [hmb]) (by simp [htm]) hb
  have aB := adj (left i) (mb, false) (tb, false) _ _ (by simp [hmb]) (by simp [htb]) ha
  have sign : ∀ c : Fin (u ++ (W ++ v)).length, u.length ≤ c → (c : ℕ) < u.length + 3 →
      closureSign (u ++ (W ++ v)) c = decide (Even ((passageStrand (u ++ (W ++ v)) (c, true) : ℕ) +
        (passageStrand (u ++ (W ++ v)) (c, false) : ℕ))) := by
    intro c h₁ h₂
    have : ((u ++ (W ++ v)).get c).2 = true := by
      rw [List.get_eq_getElem, List.getElem_append_right h₁,
        List.getElem_append_left (by simp [hW]; omega)]
      exact (by simp [hW] : ∀ l ∈ W, l.2 = true) _ (List.getElem_mem _)
    rw [closureSign_eq, this]
    simp
  have st : ∀ c : Fin (u ++ (W ++ v)).length, c = tm ∨ c = tb ∨ c = mb →
      u.length ≤ (c : ℕ) ∧ (c : ℕ) < u.length + 3 := by
    rintro c (rfl | rfl | rfl) <;> omega
  refine ⟨tm, tb, mb, hne.1, hne.2.1, hne.2.2, !decide (Even (toPerm (ofWord u) (right j) : ℕ)),
    !decide (Even (toPerm (ofWord u) (right i) : ℕ)),
    !decide (Even (toPerm (ofWord u) (left i) : ℕ)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show if _ then (closurePassages (u ++ (W ++ v))).formPerm _ = _
      else (closurePassages (u ++ (W ++ v))).formPerm _ = _
    by_cases hh : Even (toPerm (ofWord u) (right j) : ℕ) <;> simp [hh] at aT ⊢ <;> exact aT
  · show if _ then (closurePassages (u ++ (W ++ v))).formPerm _ = _
      else (closurePassages (u ++ (W ++ v))).formPerm _ = _
    by_cases hh : Even (toPerm (ofWord u) (right i) : ℕ) <;> simp [hh] at aM ⊢ <;> exact aM
  · show if _ then (closurePassages (u ++ (W ++ v))).formPerm _ = _
      else (closurePassages (u ++ (W ++ v))).formPerm _ = _
    by_cases hh : Even (toPerm (ofWord u) (left i) : ℕ) <;> simp [hh] at aB ⊢ <;> exact aB
  · show _ ↔ closureSign _ tm = closureSign _ tb
    rw [sign tm (st _ (.inl rfl)).1 (st _ (.inl rfl)).2,
      sign tb (st _ (.inr (.inl rfl))).1 (st _ (.inr (.inl rfl))).2, s₁, s₂, s₃, s₅]
    simp only [Nat.even_add]
    by_cases h₁ : Even (toPerm (ofWord u) (right j) : ℕ) <;>
      by_cases h₂ : Even (toPerm (ofWord u) (right i) : ℕ) <;>
      by_cases h₃ : Even (toPerm (ofWord u) (left i) : ℕ) <;> simp [h₁, h₂, h₃]
  · show _ ↔ closureSign _ tb = closureSign _ mb
    rw [sign tb (st _ (.inr (.inl rfl))).1 (st _ (.inr (.inl rfl))).2,
      sign mb (st _ (.inr (.inr rfl))).1 (st _ (.inr (.inr rfl))).2, s₂, s₄, s₅, s₆]
    simp only [Nat.even_add]
    by_cases h₁ : Even (toPerm (ofWord u) (right j) : ℕ) <;>
      by_cases h₂ : Even (toPerm (ofWord u) (right i) : ℕ) <;>
      by_cases h₃ : Even (toPerm (ofWord u) (left i) : ℕ) <;> simp [h₁, h₂, h₃]
  · refine closureGauss_isIso e T hT _ (fun x => ?_) hmap (fun x => ?_) (fun c => ?_)
    · obtain ⟨c, b⟩ := x
      show (((e (T (c, b)).1 : Fin _) : ℕ), (T (c, b)).2) = _
      rw [he]
      exact triangleRenumber_spec tm tb mb htm htb (by simpa using hmb) c b
    · have hswap : ∀ {a a' : Fin (u ++ (W ++ v)).length × Bool},
          passageStrand (u ++ (W ++ v)) a = passageStrand (u ++ (W ++ v)) a' → ∀ y,
          passageStrand (u ++ (W ++ v)) (Equiv.swap a a' y) = passageStrand (u ++ (W ++ v)) y :=
        fun ha y => by
          rw [Equiv.swap_apply_def]
          split_ifs with h₁ h₂ <;> simp [*]
      rw [hTdef, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hswap (s₁.trans s₂.symm),
        hswap (s₃.trans s₄.symm), hswap (s₅.trans s₆.symm)]
    · exact exponent_window (u := u) (v := v) (W := W) (W' := W') rfl (by simp [hW]) (by simp [hW'])
        c (e c)
        (fun hc => by
          simp only [hW, List.length_cons, List.length_nil] at hc
          rw [he, Equiv.swap_apply_def]; split_ifs <;> omega)
        (fun h₁ h₂ => by
          simp only [hW, List.length_cons, List.length_nil] at h₂ ⊢
          rw [he, Equiv.swap_apply_def]; split_ifs <;> omega)

/-- A letter followed by its inverse is a second move. -/
theorem closureGauss_cancel (u v : BraidWord n) (i : Fin (n - 1)) (s : Bool) :
    (closureGauss (u ++ ([(i, s), (i, !s)] ++ v))).IsSecondMove (closureGauss (u ++ v)) := by
  set W : BraidWord n := [(i, s), (i, !s)] with hW
  have hne : left i ≠ right i := by simp [left, right, Fin.ext_iff]
  have hlen : (u ++ (W ++ v)).length = u.length + v.length + 2 := by simp [hW]; omega
  have hlen' : (u ++ v).length = u.length + v.length := by simp
  have hπ : toPerm (ofWord W) = 1 := by cases s <;> simp [hW]
  let ι : ℕ → ℕ := fun a => if a < u.length then a else a + 2
  let keep : ℕ × Bool → Bool := fun x => decide (x.1 < u.length ∨ u.length + 2 ≤ x.1)
  have hι : ∀ a, a < (u ++ v).length → ι a < (u ++ (W ++ v)).length := fun a ha => by
    simp only [ι]; split_ifs <;> omega
  let e : Fin (u ++ v).length ↪ Fin (u ++ (W ++ v)).length :=
    ⟨fun a => ⟨ι a, hι a a.isLt⟩, fun a a' h => Fin.ext <| by
      simp only [Fin.ext_iff, ι] at h; split_ifs at h <;> omega⟩
  have he : ∀ a, (e a : ℕ) = ι a := fun _ => rfl
  have hwin : ∀ q, indexedPassages W q =
      if q = left i then [(0, !s), (1, !s)] else if q = right i then [(0, s), (1, s)] else [] := by
    intro q
    by_cases h₁ : q = left i
    · simp [hW, h₁, indexedPassages_cons, indexedPassages_nil, hne.symm]
    by_cases h₂ : q = right i
    · simp [hW, h₂, indexedPassages_cons, indexedPassages_nil, hne.symm]
    simp [hW, h₁, h₂, indexedPassages_cons, indexedPassages_nil, Equiv.swap_apply_of_ne_of_ne]
  have hfilt : ∀ p, (indexedPassages (u ++ (W ++ v)) p).filter keep =
      (indexedPassages (u ++ v) p).map (Prod.map ι id) := fun p => by
    rw [indexedPassages_window, indexedPassages_append, List.map_append, List.filter_append,
      List.filter_append, hπ]
    refine congrArg₂ _ ?_ ?_
    · rw [List.filter_eq_self.2 fun x hx => by
        simp [keep, fst_lt_of_mem_indexedPassages hx]]
      exact (List.map_id' _).symm.trans (List.map_congr_left fun x hx => by
        simp [ι, Prod.map, fst_lt_of_mem_indexedPassages hx])
    · rw [List.filter_eq_nil_iff.2 fun x hx => ?_, List.nil_append,
        List.filter_eq_self.2 fun x hx => ?_, List.map_map]
      · simp only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply]
        refine List.map_congr_left fun x _ => ?_
        simp [ι, Prod.map, hW]
        omega
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        simp [keep, hW]
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := fst_lt_of_mem_indexedPassages hy
        simp [keep, hW] at this ⊢
        omega
  set K : Fin (u ++ (W ++ v)).length × Bool → Bool := fun x => keep (Prod.map Fin.val id x)
    with hK
  have hstr : ∀ p, (strandPassages (u ++ (W ++ v)) p).filter K =
      (strandPassages (u ++ v) p).map (Prod.map e id) := fun p => by
    refine List.map_injective_iff.2 (Fin.val_injective.prodMap Function.injective_id) ?_
    show ((strandPassages _ p).filter (keep ∘ Prod.map Fin.val id)).map _ = _
    rw [← List.filter_map]
    refine (hfilt p).trans ?_
    rw [indexedPassages, List.map_map, List.map_map]
    rfl
  have hclosure : (closurePassages (u ++ (W ++ v))).filter K =
      (closurePassages (u ++ v)).map (Prod.map e id) := by
    simp only [closurePassages, List.filter_flatten, List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    by_cases h : Even (j : ℕ) <;> simp [h, List.filter_reverse, hstr]
  have hp : ∀ a b, passageStrand (u ++ (W ++ v)) (e a, b) = passageStrand (u ++ v) (a, b) := by
    intro a b
    refine ((mem_strandPassages_iff _ _ _).1 (List.mem_of_mem_filter (p := K) ?_)).symm
    rw [hstr, List.mem_map]
    exact ⟨(a, b), (mem_strandPassages_iff _ _ _).2 rfl, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin (u ++ (W ++ v)).length, (c : ℕ) = u.length + 0 :=
    ⟨⟨_, by omega⟩, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : Fin (u ++ (W ++ v)).length, (c' : ℕ) = u.length + 1 :=
    ⟨⟨_, by omega⟩, rfl⟩
  have adj : ∀ b, (closureGauss (u ++ (W ++ v))).AreAdjacent (c, b) (c', b) ∧
      passageStrand (u ++ (W ++ v)) (c, b) = passageStrand (u ++ (W ++ v)) (c', b) := by
    intro b
    obtain ⟨q, hq⟩ : ∃ q, indexedPassages W q = [(0, b), (1, b)] := by
      by_cases hb : b = !s
      · exact ⟨left i, by simp [hwin, hb]⟩
      · exact ⟨right i, by
          obtain rfl : b = s := by revert hb; cases b <;> cases s <;> simp
          simp [hwin, hne.symm]⟩
    refine ⟨?_, (passageStrand_window (q := q) (by simp [hq]) c hc).trans
      (passageStrand_window (q := q) (by simp [hq]) c' hc').symm⟩
    have hinf : [Prod.map Fin.val id (c, b), Prod.map Fin.val id (c', b)] <:+:
        indexedPassages (u ++ (W ++ v)) (toPerm (ofWord u) q) := by
      rw [show Prod.map Fin.val id (c, b) = (u.length + 0, b) from Prod.ext hc rfl,
        show Prod.map Fin.val id (c', b) = (u.length + 1, b) from Prod.ext hc' rfl,
        indexedPassages_window, Equiv.symm_apply_apply, hq]
      exact ⟨indexedPassages u _, _, List.append_assoc _ _ _⟩
    have := formPerm_closurePassages_of_infix hinf
    split_ifs at this
    · exact Or.inl this
    · exact Or.inr this
  have hcc : c ≠ c' := by simp [Fin.ext_iff, hc, hc']
  have hget : ∀ (d : Fin (u ++ (W ++ v)).length) (k : ℕ) (hk : k < W.length),
      (d : ℕ) = u.length + k → ((u ++ (W ++ v)).get d).2 = W[k].2 := fun d k hk hd => by
    rw [List.get_eq_getElem, List.getElem_append_right (by omega),
      List.getElem_append_left (by omega)]
    simp [hd]
  have hsign : closureSign (u ++ (W ++ v)) c ≠ closureSign (u ++ (W ++ v)) c' := by
    rw [closureSign_eq, closureSign_eq, hget c 0 (by simp [hW]) hc, hget c' 1 (by simp [hW]) hc',
      (adj true).2, (adj false).2]
    cases s <;> simp [hW]
  have hrange : ∀ a : Fin (u ++ (W ++ v)).length,
      a ∈ Set.range e ↔ a ∉ ({c, c'} : Finset _) := fun a => by
    simp only [Set.mem_range, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hc, hc']
    constructor
    · rintro ⟨b, hb⟩
      rw [he] at hb
      simp only [ι] at hb
      split_ifs at hb <;> omega
    · intro h
      refine ⟨⟨if (a : ℕ) < u.length then a else a - 2, by
        have := a.isLt; split_ifs <;> omega⟩, ?_⟩
      rw [he]
      simp only [ι]
      split_ifs <;> omega
  have hexp : ∀ a, closureSign (u ++ v) a = closureSign (u ++ (W ++ v)) (e a) := fun a => by
    have h₁ : ((u ++ (W ++ v)).get (e a)).2 = ((u ++ v).get a).2 := by
      obtain ⟨a, ha⟩ := a
      simp only [List.get_eq_getElem, he, ι]
      by_cases h : a < u.length
      · simp only [if_pos h]
        rw [List.getElem_append_left h, List.getElem_append_left h]
      · simp only [if_neg h]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [hW]; omega),
          List.getElem_append_right (by omega)]
        congr 2
        simp [hW]
        omega
    rw [closureSign_eq, closureSign_eq, h₁, hp, hp]
  have hnext : ∀ x : Fin (u ++ v).length × Bool, ∃ k : ℕ, 0 < k ∧
      (closurePassages (u ++ (W ++ v))).formPerm^[k] (Prod.map e id x) =
        Prod.map e id ((closurePassages (u ++ v)).formPerm x) ∧
      ∀ j : ℕ, 0 < j → j < k →
        ((closurePassages (u ++ (W ++ v))).formPerm^[j] (Prod.map e id x)).1 ∈
          ({c, c'} : Finset _) := fun x => by
    have hmem : Prod.map e id x ∈ (closurePassages (u ++ (W ++ v))).filter K :=
      hclosure ▸ List.mem_map.2 ⟨x, mem_closurePassages _ _, rfl⟩
    obtain ⟨k, hk, hnext, hbetween⟩ :=
      List.exists_iterate_filter (nodup_closurePassages (u ++ (W ++ v))) K hmem
    refine ⟨k, hk, hnext.trans ?_, fun j h₁ h₂ => ?_⟩
    · rw [hclosure]
      exact List.formPerm_map_apply_o (e.injective.prodMap Function.injective_id)
        (nodup_closurePassages _) (mem_closurePassages _ x)
    · have := hbetween j h₁ h₂
      simp only [hK, keep, decide_eq_false_iff_not, Prod.map_fst] at this
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hc, hc']
      omega
  exact ⟨c, c', hcc, hsign, (adj true).1, (adj false).1,
    (numCircles_closureGauss _).trans (numCircles_closureGauss _).symm, e, hrange, hexp, hnext⟩

/-- Words for one braid have closures with virtually equivalent Gauss diagrams. -/
theorem isVirtuallyEquivalent_closureGauss {w w' : BraidWord n} (h : ofWord w = ofWord w') :
    (closureGauss w).IsVirtuallyEquivalent (closureGauss w') := by
  have key := eqvGen_isWordMove h
  clear h
  induction key with
  | rel a b hab =>
    refine .rel _ _ ?_
    rcases hab with ⟨u, v, i, s, rfl, rfl⟩ | ⟨u, v, i, j, h, rfl, rfl⟩ | ⟨u, v, i, j, h, rfl, rfl⟩
    · exact .inr (.inr (.inl (closureGauss_cancel u v i s)))
    · exact .inl (closureGauss_comm u v h)
    · exact .inr (.inr (.inr (closureGauss_braid u v h)))
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The passages of a word are not changed by straight strands added on the right. -/
theorem indexedPassages_castLE {m n : ℕ} (hmn : m ≤ n) (w : BraidWord m) (p : Fin n) :
    indexedPassages (w.map (Prod.map (Fin.castLE (Nat.sub_le_sub_right hmn 1)) id)) p =
      if hp : (p : ℕ) < m then indexedPassages w ⟨p, hp⟩ else [] := by
  induction w generalizing p with
  | nil => simp [indexedPassages_nil]
  | cons l w ih =>
    obtain ⟨⟨i, hi⟩, b⟩ := l
    rw [List.map_cons, indexedPassages_cons, ih]
    simp only [Prod.map_apply, id, Fin.castLE_mk]
    by_cases hp : (p : ℕ) < m
    · rw [dif_pos hp, indexedPassages_cons]
      have hs : ((Equiv.swap (left (n := n) ⟨i, by omega⟩) (right ⟨i, by omega⟩) p : Fin n) : ℕ) =
          (Equiv.swap (left (n := m) ⟨i, hi⟩) (right ⟨i, hi⟩) ⟨p, hp⟩ : Fin m) := by
        simp only [Equiv.swap_apply_def, left, right, Fin.ext_iff]
        split_ifs <;> rfl
      rw [dif_pos (by rw [hs]; exact Fin.isLt _)]
      simp only [left, right, Fin.ext_iff]
      congr 3
      exact Fin.ext hs
    · have h₁ : p ≠ left (n := n) ⟨i, by omega⟩ := by simp [left, Fin.ext_iff]; omega
      have h₂ : p ≠ right (n := n) ⟨i, by omega⟩ := by simp [right, Fin.ext_iff]; omega
      simp only [if_neg h₁, if_neg h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂, dif_neg hp]
      rfl

/-- Straight strands added on the right do not change the closure. -/
theorem closureGauss_castLE {m n : ℕ} (hmn : m ≤ n) (w : BraidWord m) :
    (closureGauss (w.map (Prod.map (Fin.castLE (Nat.sub_le_sub_right hmn 1)) id))).IsIso
      (closureGauss w) := by
  set w' : BraidWord n := w.map (Prod.map (Fin.castLE (Nat.sub_le_sub_right hmn 1)) id) with hw'
  have hlen : w'.length = w.length := by simp [hw']
  let e := finCongr hlen
  have hval : ∀ (p : Fin n), (strandPassages w' p).map (Prod.map Fin.val id) =
      if hp : (p : ℕ) < m then (strandPassages w ⟨p, hp⟩).map (Prod.map Fin.val id) else [] :=
    fun p => indexedPassages_castLE hmn w p
  have hL : (closurePassages w').map (Prod.map e id) = closurePassages w := by
    refine List.map_injective_iff.2 (Fin.val_injective.prodMap Function.injective_id) ?_
    rw [List.map_map]
    let f : ℕ → List (ℕ × Bool) := fun j => if hj : j < m then
      (if Even j then indexedPassages w ⟨j, hj⟩ else (indexedPassages w ⟨j, hj⟩).reverse) else []
    have h₁ : ∀ j : Fin n, (if Even (j : ℕ) then indexedPassages w' j
        else (indexedPassages w' j).reverse) = f j := fun j => by
      rw [indexedPassages_castLE hmn w j]
      simp only [f]
      split_ifs <;> simp
    have h₂ : ∀ j : Fin m, (if Even (j : ℕ) then indexedPassages w j
        else (indexedPassages w j).reverse) = f j := fun j => by
      simp only [f]
      rw [dif_pos j.isLt]
    show (closurePassages w').map (Prod.map Fin.val id) = _
    have hr : ∀ N, (List.finRange N).map (fun j : Fin N => f j) =
        (List.range N).map f := fun N => by
      rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl
    rw [map_closurePassages, map_closurePassages, funext h₁, funext h₂, hr, hr]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have h0 : ((List.range d).map (f ∘ fun x => m + x)).flatten = [] :=
      List.flatten_eq_nil_iff.2 (by simp [f])
    rw [List.range_add, List.map_append, List.flatten_append, List.map_map, h0, List.append_nil]
  have hp : ∀ c b, (passageStrand w (e c, b) : ℕ) = passageStrand w' (c, b) := fun c b => by
    have h := (mem_indexedPassages_iff w' c b _).2 rfl
    rw [indexedPassages_castLE hmn w] at h
    split_ifs at h with hq
    · exact congrArg Fin.val ((mem_indexedPassages_iff w (e c) b _).1 h).symm
    · simp at h
  refine ⟨?_, e, fun c => ?_, fun x => ?_⟩
  · simp [closureGauss, hlen]
  · have hsign : ∀ c, closureSign w (e c) = closureSign w' c := fun c => by
      have hexp : (w.get (e c)).2 = (w'.get c).2 := by simp [hw', e]
      rw [closureSign_eq, closureSign_eq, hp, hp, hexp]
    exact hsign c
  · show (closurePassages w).formPerm (Prod.map e id x) =
      Prod.map e id ((closurePassages w').formPerm x)
    rw [← hL]
    exact List.formPerm_map_apply_o (e.injective.prodMap Function.injective_id)
      (nodup_closurePassages _) (mem_closurePassages _ x)

end BraidGroup

end Canon
