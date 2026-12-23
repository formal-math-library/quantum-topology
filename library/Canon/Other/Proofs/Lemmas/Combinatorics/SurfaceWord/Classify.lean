import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Moves

/-!
# Squares and commutators

A word with one vertex in which every generator occurs twice is carried by an automorphism of the
free group to a product of squares and commutators of distinct generators. When every generator
occurs with both exponents there are no squares; when there is a square, three squares replace a
square and a commutator.

## Main definitions

* `Canon.SurfaceWord.squareWord`, `Canon.SurfaceWord.commutatorWord`: products of squares and of
  commutators.

## Main results

* `Canon.SurfaceWord.exists_related_standard`: the reduction.
* `Canon.SurfaceWord.related_squareWord_commutatorWord`: commutators next to a square are squares.
-/

namespace Canon.SurfaceWord

open FreeGroup

variable {α : Type*}

/-- The product of the squares of the listed generators, as a word. -/
def squareWord (S : List α) : List (α × Bool) :=
  S.flatMap fun a => [(a, true), (a, true)]

/-- The product of the commutators of the listed pairs of generators, as a word. -/
def commutatorWord (C : List (α × α)) : List (α × Bool) :=
  C.flatMap fun c => [(c.1, true), (c.2, true), (c.1, false), (c.2, false)]

/-- A list with a repeated entry splits at two occurrences of it. -/
theorem exists_eq_append_of_not_nodup {β : Type*} {R : List β} (h : ¬R.Nodup) :
    ∃ U l X Y, R = U ++ l :: (X ++ l :: Y) := by
  induction R with
  | nil => exact absurd List.nodup_nil h
  | cons a R ih =>
    by_cases ha : a ∈ R
    · obtain ⟨X, Y, rfl⟩ := List.append_of_mem ha
      exact ⟨[], a, X, Y, rfl⟩
    · obtain ⟨U, l, X, Y, rfl⟩ := ih fun hR => h (List.nodup_cons.2 ⟨ha, hR⟩)
      exact ⟨a :: U, l, X, Y, rfl⟩

/-- A word closed under reversing letters, without repeated letters and without a letter next to
its inverse, contains two interleaved pairs. -/
theorem exists_interleaved {R : List (α × Bool)} (hnd : R.Nodup) (hR : ∀ l ∈ R, (l.1, !l.2) ∈ R)
    (hne : R ≠ []) (hadj : ∀ U l V, R ≠ U ++ l :: (l.1, !l.2) :: V) :
    ∃ U X Y Z T x s y t, x ≠ y ∧
      R = U ++ (x, s) :: (X ++ (y, t) :: (Y ++ (x, !s) :: (Z ++ (y, !t) :: T))) := by
  suffices key : ∀ n U (l : α × Bool) X V, X.length ≤ n → R = U ++ l :: (X ++ (l.1, !l.2) :: V) →
      ∃ U X Y Z T x s y t, x ≠ y ∧
        R = U ++ (x, s) :: (X ++ (y, t) :: (Y ++ (x, !s) :: (Z ++ (y, !t) :: T))) by
    obtain ⟨l, L, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hl : (l.1, !l.2) ∈ L := (List.mem_cons.1 (hR l List.mem_cons_self)).resolve_left
      fun h => by simpa using congrArg Prod.snd h
    obtain ⟨X, V, rfl⟩ := List.append_of_mem hl
    exact key X.length [] l X V le_rfl rfl
  intro n
  induction n with
  | zero =>
    intro U l X V hX hd
    have := hadj U l V
    simp [List.eq_nil_iff_length_eq_zero.2 (Nat.le_zero.1 hX)] at hd
    exact absurd hd this
  | succ n ih =>
    intro U l X V hX hd
    obtain ⟨x, s⟩ := l
    cases X with
    | nil => exact absurd hd (by simpa using hadj U (x, s) V)
    | cons m X =>
      obtain ⟨y, t⟩ := m
      have hd' := hd
      rw [List.cons_append] at hd'
      have hnd' := hd' ▸ hnd
      have hxy : x ≠ y := by
        rintro rfl
        cases s <;> cases t <;> simp [List.nodup_append] at hnd'
      have hm : (y, !t) ∈ R := hR (y, t) (by simp [hd])
      rw [hd] at hm
      simp only [List.cons_append, List.mem_append, List.mem_cons, Prod.mk.injEq, hxy.symm,
        false_and, Bool.not_eq_self, and_false, false_or] at hm
      rcases hm with hU | hX' | hV
      · obtain ⟨U₁, U₂, rfl⟩ := List.append_of_mem hU
        refine ⟨U₁, U₂, [], X, V, y, !t, x, s, hxy.symm, ?_⟩
        simp [hd]
      · obtain ⟨X₁, X₂, rfl⟩ := List.append_of_mem hX'
        refine ih (U ++ [(x, s)]) (y, t) X₁ (X₂ ++ (x, !s) :: V) ?_ ?_
        · simp at hX; omega
        · simp [hd]
      · obtain ⟨Y, T, rfl⟩ := List.append_of_mem hV
        refine ⟨U, [], X, Y, T, x, s, y, t, hxy, ?_⟩
        simp [hd]

variable [DecidableEq α]

/-- Each listed generator occurs twice in a product of squares. -/
theorem countP_squareWord (S : List α) (x : α) :
    (squareWord S).countP (fun l => l.1 = x) = 2 * S.count x := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [squareWord, List.flatMap_cons, List.countP_append] at ih ⊢
    rw [ih, List.count_cons]
    by_cases ha : a = x <;> simp [ha, mul_add, add_comm]

/-- Each listed generator occurs twice in a product of commutators. -/
theorem countP_commutatorWord (C : List (α × α)) (x : α) :
    (commutatorWord C).countP (fun l => l.1 = x) =
      2 * (C.flatMap fun p => [p.1, p.2]).count x := by
  induction C with
  | nil => rfl
  | cons p C ih =>
    simp only [commutatorWord, List.flatMap_cons, List.countP_append, List.count_append] at ih ⊢
    rw [ih]
    by_cases h₁ : p.1 = x <;> by_cases h₂ : p.2 = x <;> simp [h₁, h₂, mul_add]

/-- A generator of a product of squares and commutators is one of those listed. -/
theorem fst_mem_of_mem {S : List α} {C : List (α × α)} {l : α × Bool}
    (h : l ∈ squareWord S ++ commutatorWord C) : l.1 ∈ S ++ C.flatMap fun p => [p.1, p.2] := by
  have := List.countP_pos_iff (p := fun m : α × Bool => decide (m.1 = l.1)).2 ⟨l, h, by simp⟩
  rw [List.countP_append, countP_squareWord, countP_commutatorWord] at this
  rw [← List.count_pos_iff, List.count_append]
  omega

/-- Squares move to the front until no letter is repeated behind them. -/
theorem exists_related_squares (P R : List (α × Bool)) (S : List α) (hP : P = squareWord S)
    (hc : ∀ a, (P ++ R).countP (fun l => l.1 = a) = 2) (hv : OneVertex fun _ : Unit => P ++ R) :
    ∃ S' R', Related (P ++ R) (squareWord S' ++ R') ∧ R'.Nodup ∧
      (∀ a, (squareWord S' ++ R').countP (fun l => l.1 = a) = 2) ∧
      OneVertex (fun _ : Unit => squareWord S' ++ R') ∧ (R.Nodup → S' = S ∧ R' = R) := by
  induction hn : R.length using Nat.strong_induction_on generalizing P R S with
  | _ n ih =>
    subst hP hn
    by_cases hnd : R.Nodup
    · exact ⟨S, R, Related.refl _, hnd, hc, hv, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨U, ⟨x, s⟩, X, Y, rfl⟩ := exists_eq_append_of_not_nodup hnd
    have havoid : ∀ l ∈ squareWord S ++ U ++ X ++ Y, l.1 ≠ x := by
      intro l hl
      have h2 := hc x
      simp only [List.countP_append, List.countP_cons, decide_true, if_true] at h2
      have : (squareWord S ++ U ++ X ++ Y).countP (fun l => l.1 = x) = 0 := by
        simp only [List.countP_append]; omega
      simpa using List.countP_eq_zero.1 this l hl
    have hrel := related_square (x := x) s havoid
    have hv' := oneVertex_square (x := x) s havoid (by simpa [List.append_assoc] using hv)
    have hsq : squareWord (S ++ [x]) = squareWord S ++ [(x, true), (x, true)] := by
      simp [squareWord]
    have hnew : squareWord (S ++ [x]) ++ (U ++ FreeGroup.invRev X ++ Y) = squareWord S ++
        (x, true) :: (x, true) :: (U ++ FreeGroup.invRev X ++ Y) := by simp [hsq]
    obtain ⟨S', R', hr, h1, h2, h3, -⟩ := ih (U ++ FreeGroup.invRev X ++ Y).length
      (by simp [FreeGroup.invRev]; omega) _ (U ++ FreeGroup.invRev X ++ Y) (S ++ [x]) rfl
      (fun a => by
        rw [hnew, ← hc a]
        simp [List.countP_cons, FreeGroup.invRev, List.countP_map, Function.comp_def]
        omega)
      (hnew ▸ hv') rfl
    refine ⟨S', R', ?_, h1, h2, h3, fun h => absurd h hnd⟩
    exact (List.append_assoc .. ▸ hrel).trans (hnew ▸ hr)

/-- Commutators move to the front until nothing is left. -/
theorem exists_related_commutators (P R : List (α × Bool)) (hnd : R.Nodup)
    (hR : ∀ l ∈ R, (l.1, !l.2) ∈ R) (hc : ∀ a, (P ++ R).countP (fun l => l.1 = a) = 2)
    (hv : OneVertex fun _ : Unit => P ++ R) :
    ∃ C : List (α × α), Related (P ++ R) (P ++ commutatorWord C) ∧
      ∀ a, (P ++ commutatorWord C).countP (fun l => l.1 = a) = 2 := by
  induction hn : R.length using Nat.strong_induction_on generalizing P R with
  | _ n ih =>
    subst hn
    by_cases hne : R = []
    · subst hne
      exact ⟨[], Related.refl _, hc⟩
    have hadj : ∀ U l V, R ≠ U ++ l :: (l.1, !l.2) :: V := by
      rintro U ⟨x, s⟩ V rfl
      have hoff : ∀ l ∈ P ++ U ++ V, l.1 ≠ x := by
        intro l hl
        have h2 := hc x
        simp only [List.countP_append, List.countP_cons, decide_true, if_true] at h2
        have : (P ++ U ++ V).countP (fun l => l.1 = x) = 0 := by
          simp only [List.countP_append]; omega
        simpa using List.countP_eq_zero.1 this l hl
      let φ : α × Bool → Bool := fun z => decide (z = (x, s))
      have hw : ∀ L : List (α × Bool), (∀ l ∈ L, l ∈ P ++ U ++ V) → IsWalk φ false L false :=
        fun L hL => isWalk_of_forall_eq fun l hl b => by simp [φ, hoff l (hL l hl)]
      have := hv φ (fun _ => ⟨false, ((hw P (by simp +contextual)).append
        (IsWalk.append (hw U (by simp +contextual)) ⟨by simp [φ], by simp [φ], ?_⟩))⟩)
        (x, s) (x, !s)
      · simp [φ] at this
      · simpa [φ] using hw V (by simp +contextual)
    obtain ⟨U, X, Y, Z, T, x, s, y, t, hxy, hdec⟩ := exists_interleaved hnd hR hne hadj
    subst hdec
    have havoid : ∀ l ∈ P ++ U ++ X ++ Y ++ Z ++ T, l.1 ≠ x ∧ l.1 ≠ y := by
      intro l hl
      have hx2 := hc x
      have hy2 := hc y
      simp [hxy, Ne.symm hxy] at hx2 hy2
      have h₁ : (P ++ U ++ X ++ Y ++ Z ++ T).countP (fun l => l.1 = x) = 0 := by
        simp only [List.countP_append]; omega
      have h₂ : (P ++ U ++ X ++ Y ++ Z ++ T).countP (fun l => l.1 = y) = 0 := by
        simp only [List.countP_append]; omega
      exact ⟨by simpa using List.countP_eq_zero.1 h₁ l hl,
        by simpa using List.countP_eq_zero.1 h₂ l hl⟩
    have hrel := related_commutator (x := x) (y := y) s t hxy havoid
    have hv' := oneVertex_commutator (x := x) (y := y) s t hxy havoid
      (by simpa [List.append_assoc] using hv)
    set R' := U ++ Z ++ Y ++ X ++ T
    have hnew : P ++ commutatorWord [(x, y)] ++ R' =
        P ++ (x, true) :: (y, true) :: (x, false) :: (y, false) :: R' := by
      simp [commutatorWord]
    have hperm : (U ++ (x, s) :: (X ++ (y, t) :: (Y ++ (x, !s) :: (Z ++ (y, !t) :: T)))).Perm
        ((x, s) :: (y, t) :: (x, !s) :: (y, !t) :: R') := by
      rw [List.perm_iff_count]
      intro a
      simp [R', List.count_cons]
      omega
    have hnd' : R'.Nodup := (hperm.nodup_iff.1 hnd).of_cons.of_cons.of_cons.of_cons
    have hR' : ∀ l ∈ R', (l.1, !l.2) ∈ R' := by
      intro l hl
      have hl' : l ∈ P ++ U ++ X ++ Y ++ Z ++ T := by simp [R'] at hl ⊢; tauto
      have := hperm.mem_iff.1 (hR l (hperm.mem_iff.2 (by simp [hl])))
      simpa [havoid l hl'] using this
    obtain ⟨C, hC, hc'⟩ := ih R'.length (by simp [R']; omega) (P ++ commutatorWord [(x, y)]) R'
      hnd' hR' (fun a => by
        rw [hnew, ← hc a]
        simp [R', List.countP_cons]
        omega)
      (hnew ▸ hv') rfl
    have hsplit : P ++ commutatorWord [(x, y)] ++ commutatorWord C =
        P ++ commutatorWord ((x, y) :: C) := by simp [commutatorWord]
    exact ⟨(x, y) :: C, (List.append_assoc .. ▸ hrel).trans (hsplit ▸ hnew ▸ hC), hsplit ▸ hc'⟩

/-- A word with one vertex in which every generator occurs twice becomes a product of squares and
commutators, without squares if every generator occurs with both exponents. -/
theorem exists_related_standard {L : List (α × Bool)}
    (hc : ∀ a, L.countP (fun l => l.1 = a) = 2) (hv : OneVertex fun _ : Unit => L) :
    ∃ (S : List α) (C : List (α × α)), Related L (squareWord S ++ commutatorWord C) ∧
      (∀ a, (squareWord S ++ commutatorWord C).countP (fun l => l.1 = a) = 2) ∧
      ((∀ a s, (a, s) ∈ L) → S = []) := by
  obtain ⟨S, R, hr, hnd, hc', hv', hkeep⟩ :=
    exists_related_squares [] L [] rfl (by simpa using hc) (by simpa using hv)
  have hR : ∀ l ∈ R, (l.1, !l.2) ∈ R := by
    rintro ⟨x, s⟩ hl
    by_contra hne
    have h2 := hc' x
    obtain ⟨R₁, R₂, rfl⟩ := List.append_of_mem hl
    have h0 := countP_squareWord S x
    have hone : ∀ K : List (α × Bool), (∀ b, (x, b) ∉ K) → K.countP (fun l => l.1 = x) = 0 :=
      fun K hK => List.countP_eq_zero.2 fun l hl => by
        simpa using fun h : l.1 = x => hK l.2 (by rwa [← h])
    have hno : ∀ b, (x, b) ∉ R₁ ∧ (x, b) ∉ R₂ := by
      intro b
      have hnd' := List.nodup_append.1 hnd
      rcases Bool.eq_or_eq_not b s with rfl | rfl
      · exact ⟨fun h => hnd'.2.2 _ h _ List.mem_cons_self rfl,
          (List.nodup_cons.1 hnd'.2.1).1⟩
      · simp at hne
        exact ⟨hne.1, hne.2⟩
    simp [h0, hone R₁ fun b => (hno b).1, hone R₂ fun b => (hno b).2] at h2
  obtain ⟨C, hC, hc''⟩ := exists_related_commutators (squareWord S) R hnd hR hc' hv'
  refine ⟨S, C, (List.nil_append L ▸ hr).trans hC, hc'', fun hboth => (hkeep ?_).1⟩
  by_contra hnd'
  obtain ⟨U, ⟨x, s⟩, X, Y, rfl⟩ := exists_eq_append_of_not_nodup hnd'
  have h2 := hc x
  simp at h2
  have := hboth x !s
  simp at this
  rcases this with h | h | h <;>
  · have := List.countP_pos_iff (p := fun l : α × Bool => decide (l.1 = x)).2 ⟨_, h, by simp⟩
    omega

/-- A square and a commutator are three squares, in the presence of further squares and
commutators of other generators. -/
theorem related_squareWord_commutatorWord (S : List α) (C : List (α × α)) (c : α)
    (hc : ∀ a, (squareWord (S ++ [c]) ++ commutatorWord C).countP (fun l => l.1 = a) ≤ 2) :
    ∃ S' c', (S' ++ [c']).Perm (S ++ [c] ++ C.flatMap fun p => [p.1, p.2]) ∧
      Related (squareWord (S ++ [c]) ++ commutatorWord C) (squareWord (S' ++ [c'])) := by
  induction C generalizing S c with
  | nil => exact ⟨S, c, by simp, by simpa [commutatorWord] using Related.refl _⟩
  | cons p C ih =>
    obtain ⟨a, b⟩ := p
    have hnames : (S ++ c :: a :: b :: C.flatMap fun p => [p.1, p.2]).Nodup := by
      refine List.nodup_iff_count_le_one.2 fun z => ?_
      have := hc z
      rw [List.countP_append, countP_squareWord, countP_commutatorWord] at this
      simp [List.count_cons] at this ⊢
      omega
    have hab : a ≠ b := fun h => by simp [List.nodup_append, h] at hnames
    have hac : c ≠ a := fun h => by simp [List.nodup_append, h] at hnames
    have hbc : c ≠ b := fun h => by simp [List.nodup_append, h] at hnames
    have hout : ∀ z ∈ [a, b, c], ∀ l, l ∈ squareWord S ∨ l ∈ commutatorWord C → l.1 ≠ z := by
      intro z hz l hl hlz
      have hmem := hlz ▸ fst_mem_of_mem (List.mem_append.2 hl)
      have hone := List.nodup_iff_count_le_one.1 hnames z
      have := List.count_pos_iff.2 hmem
      rw [List.count_append] at this
      simp [List.count_cons] at hone
      simp at hz
      rcases hz with rfl | rfl | rfl <;> simp at hone <;> omega
    -- From `c² [a, b]` to `a b c b a c`, to `b² a c⁻¹ a c`, to `b² a² c²`.
    have h₁ := related_square (P := squareWord S) (U := [(a, true), (b, true)])
      (X := [(b, true), (a, true)]) (Y := commutatorWord C) (x := c) true (fun l hl => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with ((h | rfl | rfl) | rfl | rfl) | h <;>
          first
          | exact hout c (by simp) l (by simp [h])
          | exact hac.symm
          | exact hbc.symm)
    have h₂ := related_square (P := squareWord S) (U := [(a, true)]) (X := [(c, true)])
      (Y := (a, true) :: (c, true) :: commutatorWord C) (x := b) true (fun l hl => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with ((h | rfl) | rfl) | rfl | rfl | h <;>
          first
          | exact hout b (by simp) l (by simp [h])
          | exact hab
          | exact hbc)
    have h₃ := related_square (P := squareWord (S ++ [b])) (U := []) (X := [(c, false)])
      (Y := (c, true) :: commutatorWord C) (x := a) true (fun l hl => by
        simp only [squareWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
        rcases hl with ((h | rfl) | rfl) | rfl | h <;>
          first
          | exact hout a (by simp) l (by simp [squareWord, h])
          | exact hab.symm
          | exact hac)
    have hstep : Related (squareWord (S ++ [c]) ++ commutatorWord ((a, b) :: C))
        (squareWord (S ++ [b, a] ++ [c]) ++ commutatorWord C) := by
      simp [squareWord, commutatorWord, FreeGroup.invRev] at h₁ h₂ h₃ ⊢
      exact h₁.symm.trans (h₂.trans h₃)
    have hperm : (S ++ [b, a] ++ [c]).Perm (S ++ [c] ++ [a, b]) := by
      rw [List.perm_iff_count]; intro z; simp [List.count_cons]; omega
    obtain ⟨S', c', hp, hr⟩ := ih (S ++ [b, a]) c fun z => by
      refine le_trans (le_of_eq ?_) (hc z)
      simp [squareWord, commutatorWord, List.countP_cons]
      omega
    refine ⟨S', c', hp.trans ?_, hstep.trans hr⟩
    have := hperm.append_right (C.flatMap fun p => [p.1, p.2])
    simpa using this

end Canon.SurfaceWord
