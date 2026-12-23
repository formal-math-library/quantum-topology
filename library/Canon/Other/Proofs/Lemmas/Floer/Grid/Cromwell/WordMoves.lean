import Canon.Other.Proofs.Braid.Markov
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Commute
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.MoveSteps
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Realisation

/-!
# Markov equivalent words give diagrams connected by grid moves

A word of jumps followed by a padding is always realised, so leading between such words is
symmetric. Trivial jumps may be inserted anywhere and split, so each jump becomes its letters, the
relations of the braid group and the rotation of the word lead to connected diagrams, and so does
a stabilisation.
-/

namespace Canon

open GridDiagram BraidGroup

/-- All positions of the jumps are among the first `b`. -/
def JumpsValid (b : ℕ) (l : List (ℕ × ℕ)) : Prop := ∀ p ∈ l, p.1 < b ∧ p.2 < b

namespace JumpsValid

variable {b : ℕ} {u v : List (ℕ × ℕ)}

theorem append (hu : JumpsValid b u) (hv : JumpsValid b v) : JumpsValid b (u ++ v) :=
  fun p hp => (List.mem_append.1 hp).elim (hu p) (hv p)

theorem cons {i j : ℕ} (hi : i < b) (hj : j < b) (hv : JumpsValid b v) :
    JumpsValid b ((i, j) :: v) :=
  fun _ hp => (List.mem_cons.1 hp).elim (fun h => h ▸ ⟨hi, hj⟩) (hv _)

theorem nil : JumpsValid b [] := fun _ hp => absurd hp List.not_mem_nil

theorem padJumps (b : ℕ) : JumpsValid b (padJumps b) := by
  intro p hp
  simp only [Canon.padJumps, List.mem_map, List.mem_append, List.mem_reverse, List.mem_range,
    or_self] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  exact ⟨hk, hk⟩

end JumpsValid

namespace JumpsLead

theorem refl (p : ℕ × List (ℕ × ℕ)) : JumpsLead p p := fun n G h => ⟨n, G, h, .refl⟩

theorem trans {p q r : ℕ × List (ℕ × ℕ)} (h : JumpsLead p q) (h' : JumpsLead q r) :
    JumpsLead p r := fun n G hG => by
  obtain ⟨m, H, hH, e⟩ := h n G hG
  obtain ⟨m', K, hK, e'⟩ := h' m H hH
  exact ⟨m', K, hK, e.trans e'⟩

/-- Leading to another word may be reversed when the first word is realised. -/
theorem reverse {p q : ℕ × List (ℕ × ℕ)} (h : JumpsLead p q)
    (hp : ∃ (n : ℕ) (G : GridDiagram n), G.Realizes p.1 p.2) : JumpsLead q p := fun _ H hH => by
  obtain ⟨n, G, hG⟩ := hp
  obtain ⟨_, K, hK, e⟩ := h n G hG
  exact ⟨n, G, hG, (hH.moveReachable hK).trans (moveReachable_symm e)⟩

variable {b : ℕ}

/-- Leading between padded words is symmetric. -/
theorem symm_padded {l l' : List (ℕ × ℕ)} (hb : 0 < b) (hl : JumpsValid b l)
    (h : JumpsLead (b, l ++ padJumps b) (b, l' ++ padJumps b)) :
    JumpsLead (b, l' ++ padJumps b) (b, l ++ padJumps b) :=
  h.reverse (exists_realizes hb hl)

/-- Trivial jumps may be inserted anywhere. -/
theorem insert_list {ks : List ℕ} (hks : ∀ k ∈ ks, k < b) (u v : List (ℕ × ℕ)) :
    JumpsLead (b, u ++ v) (b, u ++ ks.map (fun k => (k, k)) ++ v) := by
  induction ks generalizing u with
  | nil => simpa using refl _
  | cons k ks ih =>
    refine (insert (hks k List.mem_cons_self) u v).trans ?_
    simpa [List.append_assoc] using
      ih (fun m hm => hks m (List.mem_cons_of_mem _ hm)) (u ++ [(k, k)])

theorem insert_pad (u v : List (ℕ × ℕ)) :
    JumpsLead (b, u ++ v) (b, u ++ padJumps b ++ v) :=
  insert_list (fun k hk => by simpa using hk) u v

theorem rotate_list (u v : List (ℕ × ℕ)) : JumpsLead (b, u ++ v) (b, v ++ u) := by
  induction u generalizing v with
  | nil => simpa using refl _
  | cons p u ih =>
    refine (rotate p (u ++ v) b).trans ?_
    simpa [List.append_assoc] using ih (v ++ [p])

end JumpsLead

/-- The jump of one letter. -/
def letterJump {b : ℕ} (a : Fin (b - 1) × Bool) : ℕ × ℕ :=
  cond a.2 ((a.1 : ℕ) + 1, (a.1 : ℕ)) ((a.1 : ℕ), (a.1 : ℕ) + 1)

theorem jumpsValid_map_letterJump {b : ℕ} (w : BraidWord b) :
    JumpsValid b (w.map letterJump) := by
  intro p hp
  obtain ⟨⟨k, o⟩, -, rfl⟩ := List.mem_map.1 hp
  have := k.isLt
  cases o <;> simp [letterJump] <;> omega

namespace BraidWord

variable {b : ℕ}

/-- Diagrams with the two padded words are connected, also after letters are put in front. -/
def IsMoveRelated (w w' : BraidWord b) : Prop :=
  ∀ x : BraidWord b, JumpsLead (b, (x ++ w).map letterJump ++ padJumps b)
    (b, (x ++ w').map letterJump ++ padJumps b)

theorem jumpWord_self (i : ℕ) : jumpWord b i i = [] := by simp [jumpWord]

theorem jumpWord_of_lt {i j : ℕ} (hij : i < j) (hj : j < b) :
    jumpWord b i j = (⟨i, by omega⟩, false) :: jumpWord b (i + 1) j := by
  rw [jumpWord, jumpWord, if_pos hij.le, if_pos (show i + 1 ≤ j by omega),
    show j - i = (j - (i + 1)) + 1 by omega, List.range'_succ, List.filterMap_cons]
  simp only [letterAt_of_lt (show i < b - 1 by omega) false]

theorem jumpWord_of_gt {i j : ℕ} (hij : j ≤ i) (hi : i + 1 < b) :
    jumpWord b (i + 1) j = (⟨i, by omega⟩, true) :: jumpWord b i j := by
  have e : List.range' j (i + 1 - j) = List.range' j (i - j) ++ [i] := by
    rw [show i + 1 - j = (i - j) + 1 by omega, List.range'_concat]
    congr 2
    omega
  rw [jumpWord, jumpWord, if_neg (show ¬i + 1 ≤ j by omega), e]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.filterMap_cons, letterAt_of_lt (show i < b - 1 by omega) true]
  split_ifs with h
  · obtain rfl : i = j := le_antisymm h hij
    simp
  · rfl

end BraidWord

namespace JumpsLead

variable {b : ℕ}

/-- A jump followed by a padding may be replaced by its letters. -/
theorem expand_jump (hb : 0 < b) {i j : ℕ} (hi : i < b) (hj : j < b) {u v : List (ℕ × ℕ)}
    (hu : JumpsValid b u) (hv : JumpsValid b v) :
    JumpsLead (b, u ++ (i, j) :: v ++ padJumps b)
      (b, u ++ (BraidWord.jumpWord b i j).map letterJump ++ v ++ padJumps b) := by
  induction hd : (i - j) + (j - i) generalizing i u with
  | zero =>
    obtain rfl : i = j := by omega
    rw [BraidWord.jumpWord_self, List.map_nil, List.append_nil]
    exact symm_padded hb (hu.append hv) (by simpa using insert hi u (v ++ padJumps b))
  | succ d ih =>
    rcases lt_or_gt_of_ne (show i ≠ j by omega) with h | h
    · rw [BraidWord.jumpWord_of_lt h hj]
      refine (by simpa using split (show i + 1 < b by omega) u (v ++ padJumps b) :
        JumpsLead _ (b, u ++ (i, i + 1) :: (i + 1, j) :: v ++ padJumps b)).trans ?_
      simpa [letterJump] using
        ih (i := i + 1) (by omega) (hu.append (.cons hi (by omega) .nil)) (by omega)
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [BraidWord.jumpWord_of_gt (show j ≤ i by omega) hi]
      refine (by simpa using split (show i < b by omega) u (v ++ padJumps b) :
        JumpsLead _ (b, u ++ (i + 1, i) :: (i, j) :: v ++ padJumps b)).trans ?_
      simpa [letterJump] using
        ih (i := i) (by omega) (hu.append (.cons hi (by omega) .nil)) (by omega)

theorem expand_jumps (hb : 0 < b) {u l : List (ℕ × ℕ)} (hu : JumpsValid b u)
    (hl : JumpsValid b l) :
    JumpsLead (b, u ++ l ++ padJumps b)
      (b, u ++ (BraidWord.ofJumps b l).map letterJump ++ padJumps b) := by
  induction l generalizing u with
  | nil => simpa [BraidWord.ofJumps] using refl _
  | cons p l ih =>
    obtain ⟨i, j⟩ := p
    have hl' : JumpsValid b l := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    refine (expand_jump hb (hl _ List.mem_cons_self).1 (hl _ List.mem_cons_self).2 hu hl').trans ?_
    simpa [BraidWord.ofJumps, List.append_assoc] using
      ih (hu.append (jumpsValid_map_letterJump (BraidWord.jumpWord b i j))) hl'

end JumpsLead

namespace BraidWord

variable {b : ℕ} (hb : 0 < b)

theorem IsMoveRelated.refl (w : BraidWord b) : IsMoveRelated w w := fun _ => JumpsLead.refl _

include hb in
theorem IsMoveRelated.symm {w w' : BraidWord b} (h : IsMoveRelated w w') : IsMoveRelated w' w :=
  fun x => JumpsLead.symm_padded hb (jumpsValid_map_letterJump _) (h x)

theorem IsMoveRelated.trans {w w' w'' : BraidWord b} (h : IsMoveRelated w w')
    (h' : IsMoveRelated w' w'') : IsMoveRelated w w'' := fun x => (h x).trans (h' x)

theorem IsMoveRelated.cons {w w' : BraidWord b} (h : IsMoveRelated w w')
    (a : Fin (b - 1) × Bool) : IsMoveRelated (a :: w) (a :: w') := fun x => by
  simpa using h (x ++ [a])

/-- Related words that are to be compared in every context. -/
theorem isMoveRelated_of_context {s t : BraidWord b}
    (h : ∀ u v, JumpsValid b u → JumpsValid b v →
      JumpsLead (b, u ++ s.map letterJump ++ v) (b, u ++ t.map letterJump ++ v))
    (w : BraidWord b) : IsMoveRelated (s ++ w) (t ++ w) := fun x => by
  simpa [List.append_assoc] using h (x.map letterJump) (w.map letterJump ++ padJumps b)
    (jumpsValid_map_letterJump x) ((jumpsValid_map_letterJump w).append (.padJumps b))

include hb in
theorem isMoveRelated_cancel (i : Fin (b - 1)) (o : Bool) (w : BraidWord b) :
    IsMoveRelated ((i, o) :: (i, !o) :: w) w := by
  refine IsMoveRelated.symm hb ?_
  refine isMoveRelated_of_context (s := []) (t := [(i, o), (i, !o)]) (fun u v _ _ => ?_) w
  have hi := i.isLt
  cases o
  · refine (by simpa using JumpsLead.insert (show (i : ℕ) < b by omega) u v :
      JumpsLead _ (b, u ++ ((i : ℕ), (i : ℕ)) :: v)).trans ?_
    simpa [letterJump] using JumpsLead.split (show (i : ℕ) + 1 < b by omega) u v
  · refine (by simpa using JumpsLead.insert (show (i : ℕ) + 1 < b by omega) u v :
      JumpsLead _ (b, u ++ ((i : ℕ) + 1, (i : ℕ) + 1) :: v)).trans ?_
    simpa [letterJump] using JumpsLead.split (show (i : ℕ) < b by omega) u v

theorem isMoveRelated_far {i j : Fin (b - 1)} (h : (i : ℕ) + 2 ≤ j) (w : BraidWord b) :
    IsMoveRelated ((i, false) :: (j, false) :: w) ((j, false) :: (i, false) :: w) := by
  refine isMoveRelated_of_context (s := [(i, false), (j, false)]) (t := [(j, false), (i, false)])
    (fun u v _ _ => ?_) w
  simpa [letterJump] using JumpsLead.far h u v

include hb in
theorem isMoveRelated_braid {i j : Fin (b - 1)} (h : (i : ℕ) + 1 = j) (w : BraidWord b) :
    IsMoveRelated ((i, false) :: (j, false) :: (i, false) :: w)
      ((j, false) :: (i, false) :: (j, false) :: w) := by
  intro x
  have hj := j.isLt
  have hx := jumpsValid_map_letterJump x
  have hw := jumpsValid_map_letterJump w
  set u := x.map letterJump
  set v := w.map letterJump
  set k := (i : ℕ)
  have h₁ : JumpsLead (b, u ++ (k, k + 1) :: (k + 1, k + 2) :: (k, k + 1) :: v ++ padJumps b)
      (b, u ++ (k, k + 2) :: (k, k + 1) :: v ++ padJumps b) := by
    refine JumpsLead.symm_padded hb (hx.append
      (.cons (by omega) (by omega) (.cons (by omega) (by omega) hw))) ?_
    simpa [List.append_assoc] using JumpsLead.split (show k + 1 < b by omega) u
      ((k, k + 1) :: v ++ padJumps b)
  have h₂ : JumpsLead (b, u ++ (k, k + 2) :: (k, k + 1) :: v ++ padJumps b)
      (b, u ++ (k + 1, k + 2) :: (k, k + 2) :: v ++ padJumps b) := by
    simpa [List.append_assoc] using JumpsLead.braid u (v ++ padJumps b)
  have h₃ : JumpsLead (b, u ++ (k + 1, k + 2) :: (k, k + 2) :: v ++ padJumps b)
      (b, u ++ (k + 1, k + 2) :: (k, k + 1) :: (k + 1, k + 2) :: v ++ padJumps b) := by
    simpa [List.append_assoc] using JumpsLead.split (show k + 1 < b by omega)
      (u ++ [(k + 1, k + 2)]) (v ++ padJumps b)
  simpa [letterJump, ← h, u, v, k, List.append_assoc, add_assoc] using (h₁.trans h₂).trans h₃

/-- The words up to `IsMoveRelated`. -/
def moveSetoid : Setoid (BraidWord b) :=
  ⟨IsMoveRelated, ⟨IsMoveRelated.refl, IsMoveRelated.symm hb, IsMoveRelated.trans⟩⟩

/-- Putting a letter in front, on words up to `IsMoveRelated`. -/
def consClass (a : Fin (b - 1) × Bool) :
    Quotient (moveSetoid hb) → Quotient (moveSetoid hb) :=
  Quotient.map (fun w => a :: w) fun _ _ h => h.cons a

/-- The generator `i` acting on words up to `IsMoveRelated`. -/
def genAction (i : Fin (b - 1)) : Equiv.Perm (Quotient (moveSetoid hb)) where
  toFun := consClass hb (i, true)
  invFun := consClass hb (i, false)
  left_inv q := Quotient.inductionOn q fun w => Quotient.sound (isMoveRelated_cancel hb i false w)
  right_inv q := Quotient.inductionOn q fun w => Quotient.sound (isMoveRelated_cancel hb i true w)

/-- The action of the braid group on words up to `IsMoveRelated`. -/
def wordAction : BraidGroup b →* Equiv.Perm (Quotient (moveSetoid hb)) :=
  lift (genAction hb)
    (fun i j h => inv_injective <| by
      rw [mul_inv_rev, mul_inv_rev]
      exact Equiv.ext fun q => Quotient.inductionOn q fun w =>
        Quotient.sound (IsMoveRelated.symm hb (isMoveRelated_far h w)))
    (fun i j h => inv_injective <| by
      simp only [mul_inv_rev, ← mul_assoc]
      exact Equiv.ext fun q => Quotient.inductionOn q fun w =>
        Quotient.sound (isMoveRelated_braid hb h w))

theorem wordAction_ofWord (w : BraidWord b) :
    wordAction hb (ofWord w) (Quotient.mk _ []) = Quotient.mk _ w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨i, o⟩ := a
    rw [ofWord_cons, map_mul, Equiv.Perm.mul_apply, ih]
    cases o <;> simp [wordAction, genAction, consClass] <;> rfl

include hb in
/-- Words of one braid are related. -/
theorem isMoveRelated_of_ofWord_eq {w w' : BraidWord b} (h : ofWord w = ofWord w') :
    IsMoveRelated w w' :=
  Quotient.exact (s := moveSetoid hb) <| by
    rw [← wordAction_ofWord hb w, ← wordAction_ofWord hb w', h]

end BraidWord

namespace JumpsLead

variable {b : ℕ}

theorem of_ofWord_eq (hb : 0 < b) {w w' : BraidWord b} (h : ofWord w = ofWord w') :
    JumpsLead (b, w.map letterJump ++ padJumps b) (b, w'.map letterJump ++ padJumps b) :=
  BraidWord.isMoveRelated_of_ofWord_eq hb h []

/-- The letters of a word may be rotated. -/
theorem rotate_word (hb : 0 < b) (w w' : BraidWord b) :
    JumpsLead (b, (w ++ w').map letterJump ++ padJumps b)
      (b, (w' ++ w).map letterJump ++ padJumps b) := by
  set u := w.map letterJump
  set v := w'.map letterJump
  have h₁ : JumpsLead (b, u ++ v ++ padJumps b)
      (b, (v ++ padJumps b) ++ (u ++ padJumps b)) := by
    refine JumpsLead.trans ?_ (rotate_list (u ++ padJumps b) (v ++ padJumps b))
    simpa [List.append_assoc] using insert_pad (b := b) u (v ++ padJumps b)
  have h₂ : JumpsLead (b, (v ++ padJumps b) ++ (u ++ padJumps b)) (b, v ++ u ++ padJumps b) := by
    refine reverse ?_ (exists_realizes hb
      ((jumpsValid_map_letterJump w').append (jumpsValid_map_letterJump w)))
    simpa [List.append_assoc] using insert_pad (b := b) v (u ++ padJumps b)
  simpa [u, v] using h₁.trans h₂

/-- The word of a stabilisation of the braid of `w`. -/
theorem stabilize_word (hb : 0 < b) (w : BraidWord b) (o : Bool) :
    JumpsLead (b, w.map letterJump ++ padJumps b)
      (b + 1, w.map letterJump ++ cond o (b, b - 1) (b - 1, b) :: padJumps (b + 1)) := by
  set u := w.map letterJump
  have hu : JumpsValid b u := jumpsValid_map_letterJump w
  have hle : ∀ {l}, JumpsValid b l → JumpsValid (b + 1) l := fun hl p hp =>
    ⟨(hl p hp).1.trans (Nat.lt_succ_self b), (hl p hp).2.trans (Nat.lt_succ_self b)⟩
  refine (insert (show b - 1 < b by omega) u (padJumps b)).trans ?_
  cases o
  · refine (stabilize_neg u (padJumps b)).trans ?_
    have h := insert_pad (b := b + 1)
      (u ++ (b, b) :: (b - 1, b) :: (b - 1, b - 1) :: padJumps b) []
    rw [List.append_nil, List.append_nil] at h
    refine h.trans (reverse ?_ ?_)
    · have h₁ : JumpsLead (b + 1, u ++ (b - 1, b) :: padJumps (b + 1))
          (b + 1, u ++ (b - 1, b) :: (b - 1, b - 1) :: padJumps b ++ padJumps (b + 1)) := by
        simpa [List.append_assoc, padJumps] using
          insert_list (b := b + 1) (ks := (b - 1) :: ((List.range b).reverse ++ List.range b))
            (fun k hk => by simp at hk; omega) (u ++ [(b - 1, b)]) (padJumps (b + 1))
      refine h₁.trans ?_
      simpa [List.append_assoc] using insert (Nat.lt_succ_self b) u
        ((b - 1, b) :: (b - 1, b - 1) :: padJumps b ++ padJumps (b + 1))
    · simpa [List.append_assoc] using
        exists_realizes (Nat.succ_pos b) ((hle hu).append (.cons (by omega) (by omega) .nil))
  · refine (stabilize_pos u (padJumps b)).trans ?_
    have h := insert_pad (b := b + 1)
      (u ++ (b, b - 1) :: (b, b) :: (b - 1, b - 1) :: padJumps b) []
    rw [List.append_nil, List.append_nil] at h
    refine h.trans (reverse ?_ ?_)
    · simpa [List.append_assoc, padJumps] using
        insert_list (b := b + 1) (ks := b :: (b - 1) :: ((List.range b).reverse ++ List.range b))
          (fun k hk => by simp at hk; omega) (u ++ [(b, b - 1)]) (padJumps (b + 1))
    · simpa [List.append_assoc] using
        exists_realizes (Nat.succ_pos b) ((hle hu).append (.cons (by omega) (by omega) .nil))

end JumpsLead

/-- The braids are equal, or the padded words of any two of their words lead to one another. -/
def BraidsMoveRelated (p q : Σ n, BraidGroup n) : Prop :=
  (p = q) ∨ 0 < p.1 ∧ 0 < q.1 ∧ ∀ (w : BraidWord p.1) (w' : BraidWord q.1),
    ofWord w = p.2 → ofWord w' = q.2 →
      JumpsLead (p.1, w.map letterJump ++ padJumps p.1)
        (q.1, w'.map letterJump ++ padJumps q.1)

theorem map_letterJump_castLE {b : ℕ} (w : BraidWord b) :
    (w.map fun a => ((Fin.castLE (by omega) a.1 : Fin (b + 1 - 1)), a.2)).map letterJump =
      w.map letterJump := by
  simp [letterJump, Function.comp_def]

theorem ofWord_castLE {b : ℕ} (w : BraidWord b) :
    ofWord (w.map fun a => ((Fin.castLE (by omega) a.1 : Fin (b + 1 - 1)), a.2)) =
      inclusion b.le_succ (ofWord w) := by
  induction w with
  | nil => rw [List.map_nil, ofWord_nil (n := b + 1), ofWord_nil, map_one]
  | cons a w ih =>
    obtain ⟨i, o⟩ := a
    rw [List.map_cons, ofWord_cons (n := b + 1), ofWord_cons, map_mul, ih]
    cases o <;> simp [Fin.castLE]

theorem braidsMoveRelated_of_markovMove {p q : Σ n, BraidGroup n} (h : MarkovMove p q)
    (hp : 0 < p.1) : BraidsMoveRelated p q ∧ BraidsMoveRelated q p := by
  wlog hle : p.1 ≤ q.1 generalizing p q
  · cases h with
    | conjugation α β => exact absurd le_rfl hle
    | stabilization hn β o => exact absurd (Nat.le_succ _) hle
    | destabilization hn β o =>
      exact (this (.stabilization hn β o) hn (Nat.le_succ _)).symm
  have key : 0 < q.1 ∧ ∀ (w : BraidWord p.1) (w' : BraidWord q.1),
      ofWord w = p.2 → ofWord w' = q.2 →
        JumpsLead (p.1, w.map letterJump ++ padJumps p.1)
          (q.1, w'.map letterJump ++ padJumps q.1) := by
    cases h with
    | conjugation α β =>
      refine ⟨hp, fun w w' hw hw' => ?_⟩
      obtain ⟨x, hx⟩ := ofWord_surjective α
      obtain ⟨y, hy⟩ := ofWord_surjective α⁻¹
      refine (JumpsLead.of_ofWord_eq hp (w' := (w ++ x) ++ y) ?_).trans
        ((JumpsLead.rotate_word hp (w ++ x) y).trans (JumpsLead.of_ofWord_eq hp ?_))
      · simp [hx, hy]
      · simp [hx, hy, hw, hw', mul_assoc]
    | @stabilization n hn β o =>
      refine ⟨n.succ_pos, fun w w' hw hw' => ?_⟩
      refine (JumpsLead.stabilize_word hn w o).trans ?_
      have hjump : cond o (n, n - 1) (n - 1, n) =
          letterJump ((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), o) := by
        cases o <;> simp [letterJump] <;> omega
      rw [hjump, ← map_letterJump_castLE w]
      refine Eq.subst (motive := fun l => JumpsLead (n + 1, l) _) ?_
        (JumpsLead.of_ofWord_eq n.succ_pos
          (w := (w.map fun a =>
              ((Fin.castLE (by omega : n - 1 ≤ n + 1 - 1) a.1 : Fin (n + 1 - 1)), a.2)) ++
            [((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), o)]) (w' := w') ?_)
      · simp
      · rw [hw', ofWord_append, ofWord_castLE, hw, ofWord_cons (n := n + 1),
          ofWord_nil (n := n + 1), mul_one]
        simp [BraidGroup.stabilization]
    | @destabilization n hn β o => exact absurd hle (Nat.not_succ_le_self n)
  refine ⟨.inr ⟨hp, key⟩, .inr ⟨key.1, hp, fun w w' hw hw' => ?_⟩⟩
  exact (key.2 w' w hw' hw).reverse (exists_realizes hp (jumpsValid_map_letterJump w'))

namespace GridDiagram

/-- Grid diagrams whose closed braids are Markov equivalent are connected by grid moves. -/
theorem moveReachable_of_markovEquivalent {n n' : ℕ} {G : GridDiagram n} {G' : GridDiagram n'}
    (h : MarkovEquivalent (ofWord G.closureWord) (ofWord G'.closureWord)) :
    G.MoveReachable G' := by
  have hrel : ∀ p q : Σ n, BraidGroup n, Relation.EqvGen MarkovMove p q →
      0 < p.1 ∨ 0 < q.1 → 0 < p.1 ∧ 0 < q.1 ∧
        BraidsMoveRelated p q ∧ BraidsMoveRelated q p := by
    intro p q hpq
    induction hpq with
    | rel p q h =>
      intro h0
      have hp : 0 < p.1 := by
        cases h with
        | conjugation α β => simpa using h0
        | stabilization hn β o => exact hn
        | destabilization hn β o => exact Nat.succ_pos _
      have hq : 0 < q.1 := by
        cases h with
        | conjugation α β => exact hp
        | stabilization hn β o => exact Nat.succ_pos _
        | destabilization hn β o => exact hn
      exact ⟨hp, hq, braidsMoveRelated_of_markovMove h hp⟩
    | refl p => exact fun h0 => ⟨h0.elim id id, h0.elim id id, .inl rfl, .inl rfl⟩
    | symm p q _ ih =>
      exact fun h0 => ⟨(ih h0.symm).2.1, (ih h0.symm).1, (ih h0.symm).2.2.2, (ih h0.symm).2.2.1⟩
    | @trans p q r _ _ ih ih' =>
      intro h0
      have hq : 0 < q.1 := h0.elim (fun h => (ih (.inl h)).2.1) fun h => (ih' (.inr h)).1
      obtain ⟨hp, -, a, a'⟩ := ih (.inr hq)
      obtain ⟨-, hr, c, c'⟩ := ih' (.inl hq)
      have comb : ∀ {p q r : Σ n, BraidGroup n}, BraidsMoveRelated p q → BraidsMoveRelated q r →
          BraidsMoveRelated p r := by
        intro p q r a c
        rcases a with rfl | ⟨hp, hq, a⟩
        · exact c
        rcases c with rfl | ⟨-, hr, c⟩
        · exact .inr ⟨hp, hq, a⟩
        refine .inr ⟨hp, hr, fun w w' hw hw' => ?_⟩
        obtain ⟨v, hv⟩ := ofWord_surjective q.2
        exact (a w v hw hv).trans (c v w' hv hw')
      exact ⟨hp, hr, comb a c, comb c' a'⟩
  obtain ⟨hp, hq, hrel, -⟩ := hrel _ _ h (.inl G.numStrands_pos)
  have lead : JumpsLead (G.numStrands, G.closureWord.map letterJump ++ padJumps G.numStrands)
      (G'.numStrands, G'.closureWord.map letterJump ++ padJumps G'.numStrands) := by
    rcases hrel with e | ⟨-, -, hrel⟩
    · have same : ∀ {b b' : ℕ} (w : BraidWord b) (w' : BraidWord b'),
          (⟨b, ofWord w⟩ : Σ n, BraidGroup n) = ⟨b', ofWord w'⟩ → 0 < b →
            JumpsLead (b, w.map letterJump ++ padJumps b)
              (b', w'.map letterJump ++ padJumps b') := fun w w' e hb => by
        obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
        exact JumpsLead.of_ofWord_eq hb (eq_of_heq e)
      exact same _ _ e hp
    · exact hrel _ _ rfl rfl
  have normal : ∀ {m : ℕ} (K : GridDiagram m), ∃ (r : ℕ) (K' : GridDiagram r),
      K'.Realizes K.numStrands (K.closureWord.map letterJump ++ padJumps K.numStrands) ∧
        K.MoveReachable K' := fun {m} K =>
    (((JumpsLead.insert_pad (b := K.numStrands) K.jumps []).trans (by
      simpa [closureWord] using JumpsLead.expand_jumps K.numStrands_pos (u := [])
        JumpsValid.nil (fun p hp => K.mem_jumps_lt hp))) :
      JumpsLead (K.numStrands, K.jumps ++ [])
        (K.numStrands, K.closureWord.map letterJump ++ padJumps K.numStrands))
      m K ⟨rfl, by simp⟩
  obtain ⟨_, K, hK, e⟩ := normal G
  obtain ⟨_, K', hK', e'⟩ := normal G'
  obtain ⟨_, M, hM, f⟩ := lead _ K hK
  exact (e.trans f).trans ((hM.moveReachable hK').trans (moveReachable_symm e'))

end GridDiagram

end Canon
