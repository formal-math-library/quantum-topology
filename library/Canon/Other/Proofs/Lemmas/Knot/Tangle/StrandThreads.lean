import Canon.Other.Proofs.Lemmas.Knot.Tangle.PartialCodeJoins

/-!
# Strands of a partial code as lists of passages

A strand of the code below a line is followed from one place to another by the list of its
passages through crossings. A crossing on top puts a passage at one end of such a list, a maximum
puts two lists one after the other, and a maximum over the two ends of one strand closes the list
up to a cyclic one.

## Main definitions

* `Canon.SlicedTangle.PartialCode.Thread`: the strand from one place to another makes the
  passages of a list.

## Main results

* `Canon.SlicedTangle.PartialCode.Thread.addCrossing_start`,
  `Canon.SlicedTangle.PartialCode.Thread.addCrossing_end`: a crossing lengthens a strand.
* `Canon.SlicedTangle.PartialCode.Thread.addCap`: a maximum puts two strands together.
* `Canon.SlicedTangle.PartialCode.Thread.closeUp`: a maximum closes a strand up.
-/

namespace Canon.SlicedTangle

universe u

variable {κ : Type u}

/-- The slot by which a passage enters a crossing of the given sign; `true` is the upper one. -/
def entrySlot (pos upper : Bool) : Fin 4 := if upper then (if pos then 3 else 1) else 0

/-- The slot by which a passage leaves a crossing of the given sign; `true` is the upper one. -/
def exitSlot (pos upper : Bool) : Fin 4 := if upper then (if pos then 1 else 3) else 2

/-- The slots of the two strands of a crossing: `b` comes from the lower right, `a` from the lower
left. -/
theorem slots_crossing (a b : TangleEnd κ) (o : Bool) :
    (b.2 = false →
      2 - firstSlot a b o = entrySlot (crossingIsPositive a b o) (!o) ∧
        0 - firstSlot a b o = exitSlot (crossingIsPositive a b o) (!o)) ∧
      (b.2 = true →
        2 - firstSlot a b o = exitSlot (crossingIsPositive a b o) (!o) ∧
          0 - firstSlot a b o = entrySlot (crossingIsPositive a b o) (!o)) ∧
      (a.2 = false →
        1 - firstSlot a b o = entrySlot (crossingIsPositive a b o) o ∧
          3 - firstSlot a b o = exitSlot (crossingIsPositive a b o) o) ∧
      (a.2 = true →
        1 - firstSlot a b o = exitSlot (crossingIsPositive a b o) o ∧
          3 - firstSlot a b o = entrySlot (crossingIsPositive a b o) o) := by
  obtain ⟨_, x⟩ := a
  obtain ⟨_, y⟩ := b
  cases x <;> cases y <;> cases o <;>
    simp [crossingIsPositive, firstSlot, entrySlot, exitSlot] <;> decide

namespace PartialCode

variable {t t' : List (TangleEnd κ)} (sg : ℕ → Bool)

/-- The place where a passage begins. -/
def entryPlace (x : ℕ × Bool) : Place := .inl (x.1, entrySlot (sg x.1) x.2)

/-- The place where a passage ends. -/
def exitPlace (x : ℕ × Bool) : Place := .inl (x.1, exitSlot (sg x.1) x.2)

/-- The strand of the code that leads from `x` to `y` makes the passages in the list, with the
signs of the crossings given by `sg`. -/
def Thread (p : PartialCode ([] : List (TangleEnd κ)) t) :
    Place → List (ℕ × Bool) → Place → Prop
  | x, [], y => p.Joins x y
  | x, v :: L, y => p.Joins x (entryPlace sg v) ∧ Thread p (exitPlace sg v) L y

/-- What is passed at the crossing number `c` on the points `l` and `l + 1` by the strand from the
point `j` below it. -/
def crossingPassages (l c : ℕ) (o : Bool) (j : ℕ) : List (ℕ × Bool) :=
  if j = l then [(c, o)] else if j = l + 1 then [(c, !o)] else []

variable {sg} {p : PartialCode ([] : List (TangleEnd κ)) t}
  {p' : PartialCode ([] : List (TangleEnd κ)) t'}

/-- A strand after its places have got new numbers. -/
theorem Thread.map (f : Place → Place) (P : Place → Prop) (hP : ∀ z, P (.inl z))
    (hf : ∀ z, f (.inl z) = .inl z)
    (h : ∀ x y, p.Joins x y → P x → P y → p'.Joins (f x) (f y)) :
    ∀ {x L y}, p.Thread sg x L y → P x → P y → p'.Thread sg (f x) L (f y)
  | _, [], _, hxy, hx, hy => h _ _ hxy hx hy
  | _, v :: _, _, ⟨h₁, h₂⟩, hx, hy => by
    refine ⟨?_, ?_⟩
    · simpa only [entryPlace, hf] using h _ _ h₁ hx (hP _)
    · have := h₂.map f P hP hf h (hP _) hy
      rwa [exitPlace, hf] at this

/-- A passage put at the end of a strand. -/
theorem Thread.concat {x y : Place} {v : ℕ × Bool} :
    ∀ {L : List (ℕ × Bool)}, p.Thread sg x L (entryPlace sg v) → p.Joins (exitPlace sg v) y →
      p.Thread sg x (L ++ [v]) y
  | [], h, h' => ⟨h, h'⟩
  | _ :: _, ⟨h₁, h₂⟩, h' => ⟨h₁, h₂.concat h'⟩

/-- The last step of a strand. -/
theorem Thread.exists_last : ∀ {x L y}, p.Thread sg x L y →
    ∃ z, p.Joins z y ∧ (z = x ∨ ∃ s, z = .inl s)
  | x, [], _, h => ⟨x, h, .inl rfl⟩
  | _, _ :: _, _, ⟨_, h⟩ => by
    obtain ⟨z, hz, rfl | ⟨s, hs⟩⟩ := h.exists_last
    exacts [⟨_, hz, .inr ⟨_, rfl⟩⟩, ⟨z, hz, .inr ⟨s, hs⟩⟩]

/-- Neighbours in the list are joined. -/
theorem Thread.joins_getElem : ∀ {x L y}, p.Thread sg x L y → ∀ i (h : i + 1 < L.length),
    p.Joins (exitPlace sg (L[i]'(by omega))) (entryPlace sg (L[i + 1]'h))
  | _, _ :: _ :: _, _, ⟨_, h⟩, 0, _ => h.1
  | _, _ :: _, _, ⟨_, h⟩, i + 1, hi => h.joins_getElem i (by simpa using hi)
  | _, [_], _, _, 0, hi => by simp at hi
  | _, [], _, _, _, hi => by simp at hi

/-- The last passage is joined to the end of the strand. -/
theorem Thread.joins_getLast : ∀ {x L y}, p.Thread sg x L y → ∀ hL : L ≠ [],
    p.Joins (exitPlace sg (L.getLast hL)) y
  | _, [_], _, ⟨_, h⟩, _ => h
  | _, _ :: v :: L, _, ⟨_, h⟩, _ => by
    simpa using h.joins_getLast (List.cons_ne_nil v L)
  | _, [], _, _, hL => absurd rfl hL

variable {l r : List (TangleEnd κ)} {a b : TangleEnd κ} {o : Bool}

/-- A strand below a crossing that is put on top. -/
theorem Thread.addCrossing {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, b] ++ r))}
    {x y : Place} {L : List (ℕ × Bool)} (h : p.Thread sg x L y) :
    (p.addCrossing l r a b o).Thread sg (crossingShift l.length p.1 (firstSlot a b o) x) L
      (crossingShift l.length p.1 (firstSlot a b o) y) :=
  h.map _ (fun _ => True) (fun _ => trivial) (fun _ => rfl)
    (fun _ _ hxy _ _ => joins_addCrossing l r a b o hxy) trivial trivial

/-- A crossing on top lengthens a strand that runs down from the line at its start. -/
theorem Thread.addCrossing_start
    {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, b] ++ r))}
    (hsg : sg p.1 = crossingIsPositive a b o) {j : ℕ} {e : TangleEnd κ}
    (hj : (l ++ ([a, b] ++ r))[j]? = some e) (he : e.2 = false) {y : Place}
    {L : List (ℕ × Bool)}
    (h : (p.addCrossing l r a b o).Thread sg
      (crossingShift l.length p.1 (firstSlot a b o) (.inr j)) L y) :
    (p.addCrossing l r a b o).Thread sg (.inr (Equiv.swap l.length (l.length + 1) j))
      (crossingPassages l.length p.1 o j ++ L) y := by
  obtain ⟨hl₂, hl₁⟩ := joins_addCrossing_left l r a b o p
  obtain ⟨sb, -, sa, -⟩ := slots_crossing a b o
  by_cases h₁ : j = l.length
  · subst h₁
    obtain rfl : a = e := by simpa using hj
    obtain ⟨se, sx⟩ := sa he
    simp only [crossingShift, if_true] at h
    rw [crossingPassages, if_pos rfl, Equiv.swap_apply_left]
    exact ⟨by simpa [entryPlace, hsg, ← se] using hl₁, by simpa [exitPlace, hsg, ← sx] using h⟩
  by_cases h₂ : j = l.length + 1
  · subst h₂
    obtain rfl : b = e := by simpa [List.getElem?_append_right] using hj
    obtain ⟨se, sx⟩ := sb he
    simp only [crossingShift, if_neg h₁, if_true] at h
    rw [crossingPassages, if_neg h₁, if_pos rfl, Equiv.swap_apply_right]
    exact ⟨by simpa [entryPlace, hsg, ← se] using hl₂, by simpa [exitPlace, hsg, ← sx] using h⟩
  rw [crossingPassages, if_neg h₁, if_neg h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  simpa [crossingShift, h₁, h₂] using h

/-- A crossing on top lengthens a strand that runs up to the line at its end. -/
theorem Thread.addCrossing_end
    {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, b] ++ r))}
    (hsg : sg p.1 = crossingIsPositive a b o) {j : ℕ} {e : TangleEnd κ}
    (hj : (l ++ ([a, b] ++ r))[j]? = some e) (he : e.2 = true) {x : Place}
    {L : List (ℕ × Bool)}
    (h : (p.addCrossing l r a b o).Thread sg x L
      (crossingShift l.length p.1 (firstSlot a b o) (.inr j))) :
    (p.addCrossing l r a b o).Thread sg x (L ++ (crossingPassages l.length p.1 o j).reverse)
      (.inr (Equiv.swap l.length (l.length + 1) j)) := by
  obtain ⟨hl₂, hl₁⟩ := joins_addCrossing_left l r a b o p
  obtain ⟨-, sb, -, sa⟩ := slots_crossing a b o
  by_cases h₁ : j = l.length
  · subst h₁
    obtain rfl : a = e := by simpa using hj
    obtain ⟨sx, se⟩ := sa he
    simp only [crossingShift, if_true] at h
    rw [crossingPassages, if_pos rfl, Equiv.swap_apply_left, List.reverse_singleton]
    refine Thread.concat ?_ (by simpa [exitPlace, hsg, ← sx] using hl₁.symm)
    simpa [entryPlace, hsg, ← se] using h
  by_cases h₂ : j = l.length + 1
  · subst h₂
    obtain rfl : b = e := by simpa [List.getElem?_append_right] using hj
    obtain ⟨sx, se⟩ := sb he
    simp only [crossingShift, if_neg h₁, if_true] at h
    rw [crossingPassages, if_neg h₁, if_pos rfl, Equiv.swap_apply_right, List.reverse_singleton]
    refine Thread.concat ?_ (by simpa [exitPlace, hsg, ← sx] using hl₂.symm)
    simpa [entryPlace, hsg, ← se] using h
  rw [crossingPassages, if_neg h₁, if_neg h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  simpa [crossingShift, h₁, h₂] using h

/-- A strand that avoids the ends of a maximum put on top. -/
theorem Thread.addCap_of_kept {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, a.flip] ++ r))}
    {x y : Place} {L : List (ℕ × Bool)} (h : p.Thread sg x L y)
    (hx : x ≠ .inr l.length ∧ x ≠ .inr (l.length + 1))
    (hy : y ≠ .inr l.length ∧ y ≠ .inr (l.length + 1)) :
    (p.addCap l r a).Thread sg (capShift l.length x) L (capShift l.length y) :=
  h.map _ (fun z => z ≠ .inr l.length ∧ z ≠ .inr (l.length + 1)) (fun _ => by simp) (fun _ => rfl)
    (fun _ _ hxy hx hy => joins_addCap_of_kept l r a hxy hx.1 hx.2 hy.1 hy.2) hx hy

/-- A maximum that follows one strand by another. -/
theorem Thread.addCap {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, a.flip] ++ r))}
    {y : Place} {L' : List (ℕ × Bool)} (h' : p.Thread sg (.inr (l.length + 1)) L' y)
    (hy : y ≠ .inr l.length ∧ y ≠ .inr (l.length + 1)) :
    ∀ {x L}, p.Thread sg x L (.inr l.length) →
      x ≠ .inr l.length ∧ x ≠ .inr (l.length + 1) →
      (p.addCap l r a).Thread sg (capShift l.length x) (L ++ L') (capShift l.length y)
  | x, [], h, hx => by
    cases L' with
    | nil => exact joins_addCap_of_bridge l r a h h' hx.1 hx.2 hy.1 hy.2
    | cons v L' =>
      exact ⟨joins_addCap_of_bridge l r a h h'.1 hx.1 hx.2 (by simp [entryPlace])
        (by simp [entryPlace]), Thread.addCap_of_kept h'.2 (by simp [exitPlace]) hy⟩
  | x, v :: L, h, hx =>
    ⟨joins_addCap_of_kept l r a h.1 hx.1 hx.2 (by simp [entryPlace]) (by simp [entryPlace]),
      Thread.addCap h' hy h.2 (by simp [exitPlace])⟩

/-- A maximum over the two ends of one strand closes its list up. -/
theorem Thread.closeUp {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, a.flip] ++ r))}
    {L : List (ℕ × Bool)} (h : p.Thread sg (.inr (l.length + 1)) L (.inr l.length)) :
    (p.addCap l r a).numFree = p.numFree + (if L = [] then 1 else 0) ∧
      ∀ i (hi : i < L.length), (p.addCap l r a).Joins (exitPlace sg L[i])
        (entryPlace sg (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))) := by
  rcases L with _ | ⟨v, L⟩
  · exact ⟨(numFree_addCap_of_joins l r a h.symm).trans (by simp), fun i hi => by simp at hi⟩
  have hend := h.joins_getLast (List.cons_ne_nil v L)
  refine ⟨(numFree_addCap_of_joins_ne l r a hend.symm (by simp [exitPlace])
    (by simp [exitPlace])).trans (by simp), fun i hi => ?_⟩
  by_cases hlast : i + 1 < (v :: L).length
  · simp only [Nat.mod_eq_of_lt hlast]
    exact joins_addCap_of_kept l r a (h.joins_getElem i hlast) (by simp [exitPlace])
      (by simp [exitPlace]) (by simp [entryPlace]) (by simp [entryPlace])
  · simp only [show i + 1 = (v :: L).length by omega, Nat.mod_self]
    have := joins_addCap_of_bridge l r a hend h.1 (by simp [exitPlace]) (by simp [exitPlace])
      (by simp [entryPlace]) (by simp [entryPlace])
    simp only [List.getLast_eq_getElem] at this
    simp only [List.length_cons] at hlast hi
    simpa [exitPlace, entryPlace, capShift, show i = L.length by omega] using this

end PartialCode

end Canon.SlicedTangle
