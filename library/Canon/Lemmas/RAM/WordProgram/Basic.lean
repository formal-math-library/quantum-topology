import Canon.Lemmas.RAM.WordProgram

/-!
# Vocabulary for the verification of the word problem program

The predicates in which the pieces of the program of `Canon.Lemmas.RAM.WordProgram` are
specified: capacities that suffice for its arrays, an array that holds a list from some place
on, two states that differ only in given variables and arrays, and a statement that runs within
a given time to a state with a given property, with the rules for sequences and loops in this
form.
-/

namespace RAM.WordProgram

open RAM

/-- The capacities `cap` of the arrays suffice for `n` strands and a word of length `L`: `L`
letters in the array `0`, `L` tables of `n` entries in the array `1`, and `n` entries in each
of the arrays `2` to `7`. -/
structure Fits (n L : ℕ) (cap : ℕ → ℕ) : Prop where
  letters : L ≤ cap 0
  factors : L * n ≤ cap 1
  keys : ∀ r, 2 ≤ r → r < 8 → n ≤ cap r

/-- The array `r` of the state `s` holds the list `l` from the place `o` on. -/
def Holds (s : Store) (r o : ℕ) (l : List ℤ) : Prop :=
  ∀ i, i < l.length → s.arr r (o + i) = l.getD i 0

/-- The states `s` and `s'` have the same values of the variables outside the list `vs` and
the same contents of the arrays outside the list `rs`. -/
structure Frame (vs rs : List ℕ) (s s' : Store) : Prop where
  var : ∀ v, v ∉ vs → s'.var v = s.var v
  arr : ∀ r, r ∉ rs → s'.arr r = s.arr r

/-- A state differs from itself in nothing. -/
theorem Frame.refl (vs rs : List ℕ) (s : Store) : Frame vs rs s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Two changes within a frame, one after the other, stay within the frame. -/
theorem Frame.trans {vs rs : List ℕ} {s s' s'' : Store} (h : Frame vs rs s s')
    (h' : Frame vs rs s' s'') : Frame vs rs s s'' :=
  ⟨fun v hv => (h'.1 v hv).trans (h.1 v hv), fun r hr => (h'.2 r hr).trans (h.2 r hr)⟩

/-- A frame may be enlarged by further variables and arrays. -/
theorem Frame.mono {vs vs' rs rs' : List ℕ} {s s' : Store} (h : Frame vs rs s s')
    (hv : ∀ v, v ∈ vs → v ∈ vs') (hr : ∀ r, r ∈ rs → r ∈ rs') : Frame vs' rs' s s' :=
  ⟨fun v hv' => h.1 v fun h' => hv' (hv v h'), fun r hr' => h.2 r fun h' => hr' (hr r h')⟩

/-- An assignment to a listed variable stays within the frame. -/
theorem Frame.setVar {vs rs : List ℕ} {s s' : Store} (h : Frame vs rs s s') {x : ℕ}
    (hx : x ∈ vs) (v : ℤ) : Frame vs rs s (s'.setVar x v) := by
  refine ⟨fun y hy => ?_, fun r hr => ?_⟩
  · have : y ≠ x := fun e => hy (e ▸ hx)
    rw [Store.setVar_var_ne _ _ this, h.1 y hy]
  · rw [Store.setVar_arr, h.2 r hr]

/-- A write to a listed array stays within the frame. -/
theorem Frame.setArr {vs rs : List ℕ} {s s' : Store} (h : Frame vs rs s s') {r : ℕ}
    (hr : r ∈ rs) (i : ℕ) (v : ℤ) : Frame vs rs s (s'.setArr r i v) := by
  refine ⟨fun y hy => ?_, fun r' hr' => ?_⟩
  · rw [Store.setArr_var, h.1 y hy]
  · have : r' ≠ r := fun e => hr' (e ▸ hr)
    funext i'
    rw [Store.setArr_arr_ne_arr _ _ _ _ this, h.2 r' hr']

/-- An array holds a list as soon as it agrees, at the places of the list, with an array that
holds it. -/
theorem Holds.congr {s s' : Store} {r o : ℕ} {l : List ℤ} (h : Holds s r o l)
    (h' : ∀ i, i < l.length → s'.arr r (o + i) = s.arr r (o + i)) : Holds s' r o l :=
  fun i hi => (h' i hi).trans (h i hi)

/-- An array outside a frame holds the same lists before and after. -/
theorem Holds.of_frame {vs rs : List ℕ} {s s' : Store} {r o : ℕ} {l : List ℤ}
    (h : Holds s r o l) (hf : Frame vs rs s s') (hr : r ∉ rs) : Holds s' r o l :=
  h.congr fun i _ => by rw [hf.2 r hr]

/-- The array `1` of the state `s` holds the tables `fs`, of `n` entries each, one after the
other. -/
def HoldsFactors (s : Store) (n : ℕ) (fs : List (List ℤ)) : Prop :=
  ∀ q (hq : q < fs.length), Holds s 1 (q * n) fs[q]

/-- The entries of an array that holds a list of bounded numbers are bounded. -/
theorem Holds.natAbs_le {s : Store} {r o : ℕ} {l : List ℤ} {B : ℕ} (h : Holds s r o l)
    (hB : ∀ v ∈ l, v.natAbs ≤ B) {i : ℕ} (hi : i < l.length) : (s.arr r (o + i)).natAbs ≤ B := by
  rw [h i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact hB _ (List.getElem_mem hi)

end RAM.WordProgram

namespace RAM

/-- The entries of the arrays after a write. -/
theorem Store.setArr_arr_ite (s : Store) (r i r' i' : ℕ) (v : ℤ) :
    (s.setArr r i v).arr r' i' = if r' = r ∧ i' = i then v else s.arr r' i' := rfl

/-- The values of the variables after an assignment. -/
theorem Store.setVar_var_ite (s : Store) (x y : ℕ) (v : ℤ) :
    (s.setVar x v).var y = if y = x then v else s.var y := rfl

/-- The statement `c` runs from the state `s` within `T` instructions to a state that
satisfies `Q`. -/
def Runs (B : ℕ) (cap : ℕ → ℕ) (c : Stmt) (s : Store) (T : ℕ) (Q : Store → Prop) : Prop :=
  ∃ s' t, Run B cap c s t s' ∧ t ≤ T ∧ Q s'

variable {B : ℕ} {cap : ℕ → ℕ}

/-- The time bound of a run may be raised and the property of its final state weakened. -/
theorem Runs.weaken {c : Stmt} {s : Store} {T T' : ℕ} {Q Q' : Store → Prop}
    (h : Runs B cap c s T Q) (hT : T ≤ T') (hQ : ∀ s', Q s' → Q' s') : Runs B cap c s T' Q' := by
  obtain ⟨s', t, h1, h2, h3⟩ := h
  exact ⟨s', t, h1, h2.trans hT, hQ s' h3⟩

/-- The rule for a sequence: the times add up. -/
theorem Runs.seq {c₁ c₂ : Stmt} {s : Store} {T₁ T₂ : ℕ} {Q R : Store → Prop}
    (h : Runs B cap c₁ s T₁ Q) (h' : ∀ s', Q s' → Runs B cap c₂ s' T₂ R) :
    Runs B cap (Stmt.seq c₁ c₂) s (T₁ + T₂) R := by
  obtain ⟨s₁, t₁, h1, h2, h3⟩ := h
  obtain ⟨s₂, t₂, h1', h2', h3'⟩ := h' s₁ h3
  exact ⟨s₂, t₁ + t₂, Run.seq h1 h1', Nat.add_le_add h2 h2', h3'⟩

/-- The empty statement runs in no time. -/
theorem Runs.skip {s : Store} {Q : Store → Prop} (h : Q s) : Runs B cap Stmt.skip s 0 Q :=
  ⟨s, 0, Run.skip, le_rfl, h⟩

/-- A statement without loops runs to its final state as soon as its side conditions hold. -/
theorem Runs.of_ok (c : Stmt) {s : Store} {Q : Store → Prop} (hok : c.ok B cap s)
    (hQ : Q (c.post s)) : Runs B cap c s c.maxCost Q := by
  obtain ⟨t, h1, h2⟩ := c.exists_runs_of_ok s hok
  exact ⟨c.post s, t, h1, h2, hQ⟩

/-- The rule for a loop that makes `N` rounds of at most `T` instructions each, with an
invariant indexed by the number of rounds made. -/
theorem Runs.loop {c : Cmp} {a b : Atom} {body : Stmt} (Inv : ℕ → Store → Prop) (N T : ℕ)
    (hbody : ∀ i, i < N → ∀ s, Inv i s →
      c.eval (a.eval s) (b.eval s) = true ∧ Runs B cap body s T (Inv (i + 1)))
    (hexit : ∀ s, Inv N s → c.eval (a.eval s) (b.eval s) = false) {s : Store} (h0 : Inv 0 s) :
    Runs B cap (Stmt.loop c a b body) s (N * (T + 2) + 1) (Inv N) :=
  Run.loop_count_le Inv N T hbody hexit s h0

/-- The rule for a loop that makes `N` rounds, the round `i` of at most `cost i`
instructions. -/
theorem Runs.loop_sum {c : Cmp} {a b : Atom} {body : Stmt} (Inv : ℕ → Store → Prop) (N : ℕ)
    (cost : ℕ → ℕ)
    (hbody : ∀ i, i < N → ∀ s, Inv i s →
      c.eval (a.eval s) (b.eval s) = true ∧ Runs B cap body s (cost i) (Inv (i + 1)))
    (hexit : ∀ s, Inv N s → c.eval (a.eval s) (b.eval s) = false) {s : Store} (h0 : Inv 0 s) :
    Runs B cap (Stmt.loop c a b body) s ((∑ i ∈ Finset.range N, (cost i + 2)) + 1) (Inv N) :=
  Run.loop_count Inv N cost hbody hexit s h0

end RAM
