/-
A weight on chord diagrams on strands that counts colourings, and the double commutators of two
chords on three strands.
-/
import Canon.Lemmas.StrandChord.RawFourTerm
import Canon.Lemmas.StrandChord.Chords

/-!
# The colour weight of chord diagrams on strands

The end points of the chords cut the strands of a diagram into arcs.  The colour weight of a
diagram counts the colourings of these arcs with two colours, with given colours at the start
and at the end of every strand, such that at each chord the arc that arrives at either end
point has the colour of the arc that leaves the other end point.  It is computed as a state sum
(`Raw.colourSum`): every chord is summed over the pairs of colours at its two end points, and a
labelling of the end points has the value `1` or `0` according to whether the walks up the
strands (`Raw.colourWalk`) arrive with the right colours.

The weight does not depend on the heights of the end points but only on their order along the
strands (`Diagram.colourWeight_ofRaw`), and two labels next to each other on a strand merge
(`Raw.colourSum_merge`).  Hence the weights of the first and the last diagram of a four-term
quadruple agree, and so do those of the two diagrams in the middle
(`Diagram.colourWeight_fourTerm`), and the weight gives a linear map on the algebra of chord
diagrams (`ChordAlgebra.colourFunctional`).

On three strands, with the colours `false`, `false`, `true`, this map takes the value `-2` on
`[a, [a, b]] + [b, [a, b]]` for the chords `a = {0, 1}` and `b = {1, 2}`, which is therefore not
zero (`ChordAlgebra.chord_add_chord_bracket_ne_zero`).
-/

namespace StrandChord

namespace Raw

variable {ι : Type*}

/-- One step of a walk along a strand: the label `none` keeps the colour, the label
`some (a, b)` turns the colour `a` into `b` and stops every other colour. -/
def colourStep (s : Option Bool) (l : Option (Bool × Bool)) : Option Bool :=
  s.bind fun x => match l with
    | none => some x
    | some (a, b) => if x = a then some b else none

/-- A stopped walk stays stopped. -/
@[simp] theorem colourStep_none (l : Option (Bool × Bool)) : colourStep none l = none := rfl

/-- The label `none` keeps the colour. -/
@[simp] theorem colourStep_none_right (s : Option Bool) : colourStep s none = s := by
  cases s <;> rfl

/-- Two labels in a row act as one label if the colours in the middle agree, and stop the walk
otherwise. -/
theorem colourStep_colourStep (s : Option Bool) (a b c d : Bool) :
    colourStep (colourStep s (some (a, b))) (some (c, d)) =
      if b = c then colourStep s (some (a, d)) else none := by
  rcases s with _ | x
  · split_ifs <;> rfl
  · cases x <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The colour at the height `H` of the walk that starts on the strand `i` with the colour `r i`
and meets the labels `m (i, 0)`, …, `m (i, H - 1)`. -/
def colourWalk (r : ι → Bool) (H : ℕ) (m : ι × ℕ → Option (Bool × Bool)) (i : ι) : Option Bool :=
  (List.range H).foldl (fun s h => colourStep s (m (i, h))) (some (r i))

/-- The walk up to the height `H + 1` is the walk up to the height `H` and one more step. -/
theorem colourWalk_succ (r : ι → Bool) (H : ℕ) (m : ι × ℕ → Option (Bool × Bool)) (i : ι) :
    colourWalk r (H + 1) m i = colourStep (colourWalk r H m i) (m (i, H)) := by
  unfold colourWalk
  rw [List.range_succ, List.foldl_append]
  rfl

/-- Walks along a strand with the same labels below the height `H` agree at the height `H`. -/
theorem colourWalk_congr (r : ι → Bool) {H : ℕ} {m m' : ι × ℕ → Option (Bool × Bool)} {i : ι}
    (h : ∀ k < H, m (i, k) = m' (i, k)) : colourWalk r H m i = colourWalk r H m' i := by
  induction H with
  | zero => rfl
  | succ H ih =>
    rw [colourWalk_succ, colourWalk_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h H (Nat.lt_succ_self H)]

/-- If two labellings agree on a strand except at two heights in a row, where their labels act
in the same way, then the walks agree above these heights. -/
theorem colourWalk_eq_of_pair (r : ι → Bool) {m m' : ι × ℕ → Option (Bool × Bool)} {i : ι}
    {y : ℕ} (hoff : ∀ k, k ≠ y → k ≠ y + 1 → m (i, k) = m' (i, k))
    (hpair : ∀ s, colourStep (colourStep s (m (i, y))) (m (i, y + 1)) =
      colourStep (colourStep s (m' (i, y))) (m' (i, y + 1)))
    {H : ℕ} (hH : y + 1 < H) : colourWalk r H m i = colourWalk r H m' i := by
  induction H with
  | zero => omega
  | succ H ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hH with h | h
    · rw [colourWalk_succ, colourWalk_succ, ih h, hoff H (by omega) (by omega)]
    · subst h
      rw [colourWalk_succ, colourWalk_succ, colourWalk_succ, colourWalk_succ, hpair,
        colourWalk_congr r (fun k hk => hoff k (by omega) (by omega))]

/-- If the labels at two heights in a row stop every colour, then the walk is stopped above
these heights. -/
theorem colourWalk_eq_none (r : ι → Bool) {m : ι × ℕ → Option (Bool × Bool)} {i : ι} {y : ℕ}
    (hpair : ∀ s, colourStep (colourStep s (m (i, y))) (m (i, y + 1)) = none)
    {H : ℕ} (hH : y + 1 < H) : colourWalk r H m i = none := by
  induction H with
  | zero => omega
  | succ H ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hH with h | h
    · rw [colourWalk_succ, ih h, colourStep_none]
    · subst h
      rw [colourWalk_succ, colourWalk_succ, hpair]

section Value

variable [Fintype ι]

/-- The value of a labelling: `1` if on every strand `i` the walk from the colour `r i` arrives
at the height `H` with the colour `c i`, and `0` otherwise. -/
def colourValue (r c : ι → Bool) (H : ℕ) (m : ι × ℕ → Option (Bool × Bool)) : ℤ :=
  if ∀ i, colourWalk r H m i = some (c i) then 1 else 0

/-- Labellings with the same walks have the same value. -/
theorem colourValue_congr (r c : ι → Bool) {H H' : ℕ} {m m' : ι × ℕ → Option (Bool × Bool)}
    (h : ∀ i, colourWalk r H m i = colourWalk r H' m' i) :
    colourValue r c H m = colourValue r c H' m' := by
  unfold colourValue
  simp only [h]

/-- A labelling with a stopped walk has the value `0`. -/
theorem colourValue_eq_zero (r c : ι → Bool) {H : ℕ} {m : ι × ℕ → Option (Bool × Bool)} {i : ι}
    (h : colourWalk r H m i = none) : colourValue r c H m = 0 := by
  unfold colourValue
  rw [if_neg]
  intro h'
  rw [h' i] at h
  exact Option.some_ne_none _ h

end Value

section Chord

variable [DecidableEq ι]

/-- The sum over the colours of a chord: the chord `{u, v}` puts the labels `(a, b)` at `u` and
`(b, a)` at `v`, for all colours `a` and `b`. -/
def colourChord (e : Sym2 (ι × ℕ)) (F : (ι × ℕ → Option (Bool × Bool)) → ℤ) :
    (ι × ℕ → Option (Bool × Bool)) → ℤ := fun m =>
  Sym2.lift ⟨fun u v => ∑ p : Bool × Bool,
      F (Function.update (Function.update m u (some (p.1, p.2))) v (some (p.2, p.1))), by
    intro u v
    by_cases huv : u = v
    · subst huv
      rfl
    · show (∑ p : Bool × Bool,
          F (Function.update (Function.update m u (some (p.1, p.2))) v (some (p.2, p.1)))) =
        ∑ p : Bool × Bool,
          F (Function.update (Function.update m v (some (p.1, p.2))) u (some (p.2, p.1)))
      rw [← Equiv.sum_comp (Equiv.prodComm Bool Bool)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Function.update_comm huv]
      rfl⟩ e

/-- The sum over the colours of the chord with the end points `u` and `v`. -/
theorem colourChord_mk (u v : ι × ℕ) (F : (ι × ℕ → Option (Bool × Bool)) → ℤ)
    (m : ι × ℕ → Option (Bool × Bool)) :
    colourChord s(u, v) F m = ∑ p : Bool × Bool,
      F (Function.update (Function.update m u (some (p.1, p.2))) v (some (p.2, p.1))) :=
  rfl

/-- The sums over the colours of two chords without common end point can be taken in either
order. -/
theorem colourChord_comm {e e' : Sym2 (ι × ℕ)} (h : Disjoint e.toFinset e'.toFinset)
    (F : (ι × ℕ → Option (Bool × Bool)) → ℤ) :
    colourChord e (colourChord e' F) = colourChord e' (colourChord e F) := by
  induction e using Sym2.ind with
  | _ u v =>
    induction e' using Sym2.ind with
    | _ u' v' =>
      rw [Finset.disjoint_left] at h
      have h1 : u ≠ u' := fun e => h (a := u) (by simp) (by simp [e])
      have h2 : u ≠ v' := fun e => h (a := u) (by simp) (by simp [e])
      have h3 : v ≠ u' := fun e => h (a := v) (by simp) (by simp [e])
      have h4 : v ≠ v' := fun e => h (a := v) (by simp) (by simp [e])
      funext m
      rw [colourChord_mk, colourChord_mk]
      simp only [colourChord_mk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      congr 1
      funext z
      simp only [Function.update_apply]
      split_ifs <;> simp_all

end Chord

variable [DecidableEq ι] [Fintype ι]

/-- The state sum of a list of chords: the sum, over all colours of the chords, of the values of
the labellings they give, starting from the labelling `m`. -/
def colourSum (r c : ι → Bool) (H : ℕ) (L : List (Sym2 (ι × ℕ))) :
    (ι × ℕ → Option (Bool × Bool)) → ℤ :=
  L.foldr colourChord (colourValue r c H)

/-- The state sum of a list with one more chord. -/
theorem colourSum_cons (r c : ι → Bool) (H : ℕ) (u v : ι × ℕ) (L : List (Sym2 (ι × ℕ)))
    (m : ι × ℕ → Option (Bool × Bool)) :
    colourSum r c H (s(u, v) :: L) m = ∑ p : Bool × Bool, colourSum r c H L
      (Function.update (Function.update m u (some (p.1, p.2))) v (some (p.2, p.1))) :=
  rfl

/-- The state sum of a list of chords without common end points does not depend on the order of
the list. -/
theorem colourSum_perm (r c : ι → Bool) (H : ℕ) {L L' : List (Sym2 (ι × ℕ))} (h : L.Perm L')
    (hL : ∀ e ∈ L, ∀ e' ∈ L, e ≠ e' → Disjoint e.toFinset e'.toFinset) :
    colourSum r c H L = colourSum r c H L' := by
  refine h.foldr_eq' (fun e he e' he' F => ?_) _
  by_cases hee : e = e'
  · rw [hee]
  · exact colourChord_comm (hL e' he' e he (Ne.symm hee)) F

/-- If the values of two labellings that differ only on a set `A` of points are proportional,
whatever the labels outside `A`, then so are their state sums over chords that avoid `A`. -/
theorem colourSum_eq_mul (r c : ι → Bool) (H : ℕ) (A : Finset (ι × ℕ)) (κ : ℤ)
    {m₁ m₂ : ι × ℕ → Option (Bool × Bool)}
    (hZ : ∀ n₁ n₂ : ι × ℕ → Option (Bool × Bool), (∀ z, z ∉ A → n₁ z = n₂ z) →
      (∀ z ∈ A, n₁ z = m₁ z) → (∀ z ∈ A, n₂ z = m₂ z) →
      colourValue r c H n₁ = κ * colourValue r c H n₂)
    (L : List (Sym2 (ι × ℕ))) (hL : ∀ e ∈ L, ∀ z ∈ e, z ∉ A) :
    ∀ n₁ n₂ : ι × ℕ → Option (Bool × Bool), (∀ z, z ∉ A → n₁ z = n₂ z) →
      (∀ z ∈ A, n₁ z = m₁ z) → (∀ z ∈ A, n₂ z = m₂ z) →
      colourSum r c H L n₁ = κ * colourSum r c H L n₂ := by
  induction L with
  | nil => exact hZ
  | cons e L ih =>
    intro n₁ n₂ hoff h1 h2
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ∉ A := hL _ List.mem_cons_self u (Sym2.mem_mk_left u v)
      have hv : v ∉ A := hL _ List.mem_cons_self v (Sym2.mem_mk_right u v)
      rw [colourSum_cons, colourSum_cons, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine ih (fun e he => hL e (List.mem_cons_of_mem _ he)) _ _ ?_ ?_ ?_
      · intro z hz
        simp only [Function.update_apply]
        rw [hoff z hz]
      · intro z hz
        have hzu : z ≠ u := fun e => hu (e ▸ hz)
        have hzv : z ≠ v := fun e => hv (e ▸ hz)
        simp only [Function.update_apply, if_neg hzu, if_neg hzv]
        exact h1 z hz
      · intro z hz
        have hzu : z ≠ u := fun e => hu (e ▸ hz)
        have hzv : z ≠ v := fun e => hv (e ▸ hz)
        simp only [Function.update_apply, if_neg hzu, if_neg hzv]
        exact h2 z hz

/-- Two labels at heights in a row on a strand, away from the chords, can be replaced by labels
that act as their composite if the colours in the middle agree; otherwise the state sum
vanishes. -/
theorem colourSum_merge (r c : ι → Bool) {H : ℕ} {i : ι} {y : ℕ} (hy : y + 1 < H)
    (L : List (Sym2 (ι × ℕ))) (hL : ∀ e ∈ L, ∀ z ∈ e, z ≠ (i, y) ∧ z ≠ (i, y + 1))
    {n₁ n₂ : ι × ℕ → Option (Bool × Bool)} {a b c' d : Bool}
    (hoff : ∀ z, z ≠ (i, y) → z ≠ (i, y + 1) → n₁ z = n₂ z)
    (h1 : n₁ (i, y) = some (a, b)) (h1' : n₁ (i, y + 1) = some (c', d))
    (h2 : ∀ s, colourStep (colourStep s (n₂ (i, y))) (n₂ (i, y + 1)) =
      colourStep s (some (a, d))) :
    colourSum r c H L n₁ = if b = c' then colourSum r c H L n₂ else 0 := by
  have key := colourSum_eq_mul r c H {(i, y), (i, y + 1)} (if b = c' then 1 else 0)
    (m₁ := n₁) (m₂ := n₂) ?_ L ?_ n₁ n₂ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · rw [key]
    split_ifs <;> simp
  · intro k₁ k₂ hoff' hk₁ hk₂
    have e1 : k₁ (i, y) = some (a, b) := (hk₁ _ (by simp)).trans h1
    have e1' : k₁ (i, y + 1) = some (c', d) := (hk₁ _ (by simp)).trans h1'
    have e2 : k₂ (i, y) = n₂ (i, y) := hk₂ _ (by simp)
    have e2' : k₂ (i, y + 1) = n₂ (i, y + 1) := hk₂ _ (by simp)
    by_cases hbc : b = c'
    · rw [if_pos hbc, one_mul]
      refine colourValue_congr r c fun j => ?_
      by_cases hj : j = i
      · subst hj
        refine colourWalk_eq_of_pair r (fun k hk hk' => hoff' _ ?_) (fun s => ?_) hy
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
          omega
        · rw [e1, e1', e2, e2', h2, colourStep_colourStep, if_pos hbc]
      · refine colourWalk_congr r fun k _ => hoff' _ ?_
        simp [hj]
    · rw [if_neg hbc, zero_mul]
      refine colourValue_eq_zero r c (i := i) (colourWalk_eq_none r (fun s => ?_) hy)
      rw [e1, e1', colourStep_colourStep, if_neg hbc]
  · intro e he z hz
    have := hL e he z hz
    simp [this.1, this.2]
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact hoff z hz.1 hz.2

/-- The moving end just below a labelled point: the two labels merge at that point. -/
theorem colourSum_merge_below (r c : ι → Bool) {H : ℕ} (L : List (Sym2 (ι × ℕ)))
    {X Y P Q : ι × ℕ} (h1 : Y.1 = P.1) (h2 : Y.2 + 1 = P.2) (hH : P.2 < H)
    (hL : ∀ e ∈ L, ∀ z ∈ e, z ≠ Y ∧ z ≠ P) (hXY : X ≠ Y) (hYQ : Y ≠ Q) (hPQ : P ≠ Q)
    (α β γ δ : Bool × Bool) :
    colourSum r c H L (Function.update (Function.update (Function.update (Function.update
      (fun _ => none) X (some α)) Y (some β)) P (some γ)) Q (some δ)) =
    if β.2 = γ.1 then colourSum r c H L (Function.update (Function.update (Function.update
      (fun _ => none) X (some α)) P (some (β.1, γ.2))) Q (some δ)) else 0 := by
  obtain ⟨i, y⟩ := Y
  obtain ⟨i', y'⟩ := P
  simp only at h1 h2
  subst h1 h2
  have hYP : ((i, y) : ι × ℕ) ≠ (i, y + 1) := by
    intro e
    have := congrArg Prod.snd e
    simp at this
  refine colourSum_merge r c (i := i) (y := y) hH L hL (a := β.1) (b := β.2) (c' := γ.1)
    (d := γ.2) ?_ ?_ ?_ ?_
  · intro z hz1 hz2
    simp only [Function.update_apply, if_neg hz1, if_neg hz2]
  · simp [hYP, hYQ]
  · simp [hPQ]
  · intro s
    simp [hYP, hYQ, hPQ, hXY.symm]

/-- The moving end just above a labelled point: the two labels merge at that point. -/
theorem colourSum_merge_above (r c : ι → Bool) {H : ℕ} (L : List (Sym2 (ι × ℕ)))
    {X Y P Q : ι × ℕ} (h1 : Y.1 = P.1) (h2 : P.2 + 1 = Y.2) (hH : Y.2 < H)
    (hL : ∀ e ∈ L, ∀ z ∈ e, z ≠ Y ∧ z ≠ P) (hXY : X ≠ Y) (hYQ : Y ≠ Q) (hPQ : P ≠ Q)
    (α β γ δ : Bool × Bool) :
    colourSum r c H L (Function.update (Function.update (Function.update (Function.update
      (fun _ => none) X (some α)) Y (some β)) P (some γ)) Q (some δ)) =
    if γ.2 = β.1 then colourSum r c H L (Function.update (Function.update (Function.update
      (fun _ => none) X (some α)) P (some (γ.1, β.2))) Q (some δ)) else 0 := by
  obtain ⟨i, y⟩ := P
  obtain ⟨i', y'⟩ := Y
  simp only at h1 h2
  subst h1 h2
  have hYP : ((i', y + 1) : ι × ℕ) ≠ (i', y) := by
    intro e
    have := congrArg Prod.snd e
    simp at this
  refine colourSum_merge r c (i := i') (y := y) hH L (fun e he z hz => (hL e he z hz).symm)
    (a := γ.1) (b := γ.2) (c' := β.1) (d := β.2) ?_ ?_ ?_ ?_
  · intro z hz1 hz2
    simp only [Function.update_apply, if_neg hz1, if_neg hz2]
  · simp [hPQ]
  · simp [hYP, hYQ]
  · intro s
    simp [hYP, hYQ, hPQ, hXY.symm]


/-- The moving end just below the second labelled point: the two labels merge at that
point. -/
theorem colourSum_merge_below_snd (r c : ι → Bool) {H : ℕ} (L : List (Sym2 (ι × ℕ)))
    {X Y P Q : ι × ℕ} (h1 : Y.1 = Q.1) (h2 : Y.2 + 1 = Q.2) (hH : Q.2 < H)
    (hL : ∀ e ∈ L, ∀ z ∈ e, z ≠ Y ∧ z ≠ Q) (hXY : X ≠ Y) (hYP : Y ≠ P) (hPQ : P ≠ Q)
    (α β γ δ : Bool × Bool) :
    colourSum r c H L (Function.update (Function.update (Function.update (Function.update
      (fun _ => none) X (some α)) Y (some β)) P (some γ)) Q (some δ)) =
    if β.2 = δ.1 then colourSum r c H L (Function.update (Function.update (Function.update
      (fun _ => none) X (some α)) P (some γ)) Q (some (β.1, δ.2))) else 0 := by
  rw [Function.update_comm hPQ, Function.update_comm hPQ]
  exact colourSum_merge_below r c L h1 h2 hH hL hXY hYP hPQ.symm α β δ γ

/-- The moving end just above the second labelled point: the two labels merge at that
point. -/
theorem colourSum_merge_above_snd (r c : ι → Bool) {H : ℕ} (L : List (Sym2 (ι × ℕ)))
    {X Y P Q : ι × ℕ} (h1 : Y.1 = Q.1) (h2 : Q.2 + 1 = Y.2) (hH : Y.2 < H)
    (hL : ∀ e ∈ L, ∀ z ∈ e, z ≠ Y ∧ z ≠ Q) (hXY : X ≠ Y) (hYP : Y ≠ P) (hPQ : P ≠ Q)
    (α β γ δ : Bool × Bool) :
    colourSum r c H L (Function.update (Function.update (Function.update (Function.update
      (fun _ => none) X (some α)) Y (some β)) P (some γ)) Q (some δ)) =
    if δ.2 = β.1 then colourSum r c H L (Function.update (Function.update (Function.update
      (fun _ => none) X (some α)) P (some γ)) Q (some (δ.1, β.2))) else 0 := by
  rw [Function.update_comm hPQ, Function.update_comm hPQ]
  exact colourSum_merge_above r c L h1 h2 hH hL hXY hYP hPQ.symm α β δ γ

omit [Fintype ι] in
/-- The rank of the point at the height `h + 1` of a strand: one more than the rank of the point
at the height `h` if that is a point of `P`, and the same otherwise. -/
theorem rank_succ (P : Finset (ι × ℕ)) (i : ι) (h : ℕ) :
    (rank P (i, h + 1)).2 = (rank P (i, h)).2 + if (i, h) ∈ P then 1 else 0 := by
  unfold rank
  simp only
  have hset : P.filter (fun y => y.1 = i ∧ y.2 < h + 1) =
      P.filter (fun y => y.1 = i ∧ y.2 < h) ∪ P.filter (fun y => y = (i, h)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hy, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
      · exact Or.inl ⟨hy, h1, h3⟩
      · exact Or.inr ⟨hy, Prod.ext h1 h3⟩
    · rintro (⟨hy, h1, h2⟩ | ⟨hy, rfl⟩)
      · exact ⟨hy, h1, Nat.lt_succ_of_lt h2⟩
      · exact ⟨hy, rfl, Nat.lt_succ_self h⟩
  have hdisj : Disjoint (P.filter (fun y => y.1 = i ∧ y.2 < h))
      (P.filter (fun y => y = (i, h))) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    have h1 := (Finset.mem_filter.mp hy).2.2
    have h2 := (Finset.mem_filter.mp hy').2
    rw [h2] at h1
    exact lt_irrefl _ h1
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.filter_eq']
  split_ifs <;> simp

omit [Fintype ι] in
/-- A walk meets the same labels as the walk along the renumbered points, when the points
without label are left out. -/
theorem colourWalk_rank (r : ι → Bool) (P : Finset (ι × ℕ))
    {m m' : ι × ℕ → Option (Bool × Bool)} (h1 : ∀ z ∈ P, m' (rank P z) = m z)
    (h2 : ∀ z, z ∉ P → m z = none) (i : ι) (h : ℕ) :
    colourWalk r h m i = colourWalk r (rank P (i, h)).2 m' i := by
  induction h with
  | zero =>
    have h0 : (rank P (i, 0)).2 = 0 := by
      unfold rank
      simp
    rw [h0]
    rfl
  | succ h ih =>
    rw [colourWalk_succ, rank_succ, ih]
    by_cases hz : (i, h) ∈ P
    · rw [if_pos hz, colourWalk_succ, ← h1 _ hz]
      rfl
    · rw [if_neg hz, h2 _ hz, colourStep_none_right, Nat.add_zero]

omit [DecidableEq ι] [Fintype ι] in
/-- Labels `none` at the top of a walk can be left out. -/
theorem colourWalk_eq_of_none (r : ι → Bool) {m : ι × ℕ → Option (Bool × Bool)} {i : ι}
    {n H : ℕ} (hn : n ≤ H) (h : ∀ k, n ≤ k → k < H → m (i, k) = none) :
    colourWalk r H m i = colourWalk r n m i := by
  induction H, hn using Nat.le_induction with
  | base => rfl
  | succ H hH ih =>
    rw [colourWalk_succ, h H hH (Nat.lt_succ_self H), colourStep_none_right,
      ih (fun k h1 h2 => h k h1 (Nat.lt_succ_of_lt h2))]

/-- The value of a labelling supported on the points of `P` is the value of the labelling of
the renumbered points. -/
theorem colourValue_rank (r c : ι → Bool) (P : Finset (ι × ℕ))
    {m m' : ι × ℕ → Option (Bool × Bool)} {H H' : ℕ} (h1 : ∀ z ∈ P, m' (rank P z) = m z)
    (h2 : ∀ z, z ∉ P → m z = none) (h3 : ∀ z, z ∉ P.image (rank P) → m' z = none)
    (hH : ∀ z ∈ P, z.2 < H) (hH' : ∀ z ∈ P, (rank P z).2 < H') :
    colourValue r c H m = colourValue r c H' m' := by
  refine colourValue_congr r c fun i => ?_
  rw [colourWalk_rank r P h1 h2 i H]
  symm
  refine colourWalk_eq_of_none r ?_ ?_
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨y, hy, hyr⟩ := exists_rank_eq (P := P) (i, H) hlt
    have := hH' y hy
    rw [hyr] at this
    exact lt_irrefl _ this
  · intro k hk _
    refine h3 _ fun hmem => ?_
    obtain ⟨z, hz, hzr⟩ := Finset.mem_image.mp hmem
    have hz1 : z.1 = i := congrArg Prod.fst hzr
    have hz2 : (rank P z).2 = k := congrArg Prod.snd hzr
    have := rank_lt_rank (y := (i, H)) hz hz1 (hH z hz)
    omega

/-- The state sum of a list of chords is the state sum of the chords with renumbered end
points. -/
theorem colourSum_map_rank (r c : ι → Bool) (P : Finset (ι × ℕ)) {H H' : ℕ}
    (hH : ∀ z ∈ P, z.2 < H) (hH' : ∀ z ∈ P, (rank P z).2 < H')
    (L : List (Sym2 (ι × ℕ))) (hL : ∀ e ∈ L, ∀ z ∈ e, z ∈ P) :
    ∀ m m' : ι × ℕ → Option (Bool × Bool), (∀ z ∈ P, m' (rank P z) = m z) →
      (∀ z, z ∉ P → m z = none) → (∀ z, z ∉ P.image (rank P) → m' z = none) →
      colourSum r c H L m = colourSum r c H' (L.map (Sym2.map (rank P))) m' := by
  induction L with
  | nil =>
    intro m m' h1 h2 h3
    exact colourValue_rank r c P h1 h2 h3 hH hH'
  | cons e L ih =>
    intro m m' h1 h2 h3
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ∈ P := hL _ List.mem_cons_self u (Sym2.mem_mk_left u v)
      have hv : v ∈ P := hL _ List.mem_cons_self v (Sym2.mem_mk_right u v)
      rw [List.map_cons, Sym2.map_mk, colourSum_cons, colourSum_cons]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine ih (fun e he => hL e (List.mem_cons_of_mem _ he)) _ _ ?_ ?_ ?_
      · intro z hz
        simp only [Function.update_apply, (rank_injOn P).eq_iff hz hv,
          (rank_injOn P).eq_iff hz hu]
        rw [h1 z hz]
      · intro z hz
        have hzu : z ≠ u := fun e => hz (e ▸ hu)
        have hzv : z ≠ v := fun e => hz (e ▸ hv)
        simp only [Function.update_apply, if_neg hzu, if_neg hzv]
        exact h2 z hz
      · intro z hz
        have hzu : z ≠ rank P u := fun e => hz (e ▸ Finset.mem_image_of_mem _ hu)
        have hzv : z ≠ rank P v := fun e => hz (e ▸ Finset.mem_image_of_mem _ hv)
        simp only [Function.update_apply, if_neg hzu, if_neg hzv]
        exact h3 z hz


/-- The sum over the colours of two chords, after the moving end is merged into the first end
of the fixed chord from below, or into its second end from above. -/
theorem sum_merge_below_eq_above (G : Bool × Bool → Bool × Bool → Bool × Bool → ℤ) :
    (∑ p : Bool × Bool, ∑ q : Bool × Bool,
      if p.1 = q.1 then G (p.1, p.2) (p.2, q.2) (q.2, q.1) else 0) =
    ∑ p : Bool × Bool, ∑ q : Bool × Bool,
      if q.1 = p.2 then G (p.1, p.2) (q.1, q.2) (q.2, p.1) else 0 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp

/-- The sum over the colours of two chords, after the moving end is merged into the first end
of the fixed chord from above, or into its second end from below. -/
theorem sum_merge_above_eq_below (G : Bool × Bool → Bool × Bool → Bool × Bool → ℤ) :
    (∑ p : Bool × Bool, ∑ q : Bool × Bool,
      if q.2 = p.2 then G (p.1, p.2) (q.1, p.1) (q.2, q.1) else 0) =
    ∑ p : Bool × Bool, ∑ q : Bool × Bool,
      if p.1 = q.2 then G (p.1, p.2) (q.1, q.2) (p.2, q.1) else 0 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp

end Raw

namespace Diagram

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The colour weight of a diagram, for colours `r i` at the bottom and `c i` at the top of the
strands: the number of ways to colour the arcs of the strands with two colours such that the
two arcs that end at one end point of a chord have the colours of the two arcs that start at its
other end point, crosswise. -/
noncomputable def colourWeight (r c : ι → Bool) (D : Diagram ι) : ℤ :=
  Raw.colourSum r c (2 * D.degree) D.chords.toList (fun _ => none)

/-- The colour weight of a diagram is the state sum of any list of its chords. -/
theorem colourWeight_eq_of_toFinset (r c : ι → Bool) (D : Diagram ι)
    (L : List (Sym2 (ι × ℕ))) (hnd : L.Nodup) (hL : L.toFinset = D.chords) :
    colourWeight r c D = Raw.colourSum r c (2 * D.degree) L (fun _ => none) := by
  unfold colourWeight
  have hperm : D.chords.toList.Perm L :=
    List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _) hnd
      (by rw [Finset.toList_toFinset, hL])
  rw [Raw.colourSum_perm r c _ hperm (fun e he e' he' hne =>
    D.disjoint e (Finset.mem_toList.mp he) e' (Finset.mem_toList.mp he') hne)]

/-- The colour weight of the diagram of a valid raw chord set is the state sum of any list of
its chords, with any bound for the heights. -/
theorem colourWeight_ofRaw (r c : ι → Bool) {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S)
    (L : List (Sym2 (ι × ℕ))) (hnd : L.Nodup) (hL : L.toFinset = S) {H : ℕ}
    (hH : ∀ z ∈ Raw.points S, z.2 < H) :
    colourWeight r c (ofRaw S) = Raw.colourSum r c H L (fun _ => none) := by
  have hmem : ∀ e, e ∈ L ↔ e ∈ S := fun e => by rw [← hL, List.mem_toFinset]
  have hinj := Raw.map_injOn (Raw.rank_injOn (Raw.points S))
  rw [colourWeight_eq_of_toFinset r c (ofRaw S) (L.map (Sym2.map (Raw.rank (Raw.points S))))
    (List.Nodup.map_on (fun x hx y hy hxy => hinj ((hmem x).mp hx) ((hmem y).mp hy) hxy) hnd)
    (by
      rw [chords_ofRaw_of_isValid hS, Raw.normalize, ← hL]
      ext e
      simp)]
  symm
  refine Raw.colourSum_map_rank r c (Raw.points S) hH ?_ L ?_ _ _ (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  · intro z hz
    apply snd_lt_two_mul_degree
    rw [chords_ofRaw_of_isValid hS, Raw.normalize, Raw.points_image]
    exact Finset.mem_image_of_mem _ hz
  · intro e he z hz
    exact Raw.mem_points.mpr ⟨e, (hmem e).mp he, hz⟩

/-- The colour weights of the four diagrams of a four-term quadruple satisfy the four-term
relation: the weights of the first and the last diagram agree, and so do those of the two
diagrams in the middle. -/
theorem colourWeight_fourTerm (r c : ι → Bool) {T : Fin 4 → Diagram ι} (hT : IsFourTermQuad T) :
    colourWeight r c (T 0) + colourWeight r c (T 2) =
      colourWeight r c (T 1) + colourWeight r c (T 3) := by
  obtain ⟨S, P, Q, X, hS, hmod, hPQ, hX, rfl⟩ := hT
  have hP : P ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : Q ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPm := hmod P hP
  have hQm := hmod Q hQ
  have hPQne : P ≠ Q := fun h => hS.1 _ hPQ (Sym2.mk_isDiag_iff.mpr h)
  have hPle := snd_le_sup hP
  have hQle := snd_le_sup hQ
  have hXP : X ≠ P := by
    rintro rfl
    omega
  have hXQ : X ≠ Q := by
    rintro rfl
    omega
  set L := (S.erase s(P, Q)).toList with hLdef
  set H := (Raw.points S).sup Prod.snd + X.2 + 2 with hH
  have hLS : ∀ e ∈ L, e ∈ S ∧ e ≠ s(P, Q) := by
    intro e he
    have := Finset.mem_erase.mp (Finset.mem_toList.mp he)
    exact ⟨this.2, this.1⟩
  have hLmod : ∀ e ∈ L, ∀ z ∈ e, z.2 % 4 = 2 := fun e he z hz =>
    hmod z (Raw.mem_points.mpr ⟨e, (hLS e he).1, hz⟩)
  have hLP : ∀ e ∈ L, ∀ z ∈ e, z ≠ P := by
    intro e he z hz hzP
    subst hzP
    exact (hLS e he).2 (hS.eq_of_mem (hLS e he).1 hPQ hz (Sym2.mem_mk_left _ _))
  have hLQ : ∀ e ∈ L, ∀ z ∈ e, z ≠ Q := by
    intro e he z hz hzQ
    subst hzQ
    exact (hLS e he).2 (hS.eq_of_mem (hLS e he).1 hPQ hz (Sym2.mem_mk_right _ _))
  have key : ∀ Y : ι × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) →
      Y.2 ≤ (Raw.points S).sup Prod.snd + 1 →
      colourWeight r c (ofRaw (insert s(X, Y) S)) =
        ∑ p : Bool × Bool, ∑ q : Bool × Bool, Raw.colourSum r c H L
          (Function.update (Function.update (Function.update (Function.update
            (fun _ => none) X (some (p.1, p.2))) Y (some (p.2, p.1))) P (some (q.1, q.2)))
            Q (some (q.2, q.1))) := by
    intro Y hY hYle
    have hXY : s(X, Y) ≠ s(P, Q) := by
      intro e
      have hXmem : X ∈ s(P, Q) := e ▸ Sym2.mem_mk_left X Y
      rcases Sym2.mem_iff.mp hXmem with h | h
      · exact hXP h
      · exact hXQ h
    have hXYL : s(X, Y) ∉ L := by
      intro he
      have := hLmod _ he X (Sym2.mem_mk_left X Y)
      omega
    have hPQL : s(P, Q) ∉ L := fun he => (hLS _ he).2 rfl
    rw [colourWeight_ofRaw r c (isValid_insert_of_mod hS hmod hX hY) (s(X, Y) :: s(P, Q) :: L)
      ?_ ?_ (H := H) ?_]
    · rfl
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, hPQL, Finset.nodup_toList _⟩
      rw [List.mem_cons, not_or]
      exact ⟨hXY, hXYL⟩
    · rw [List.toFinset_cons, List.toFinset_cons, hLdef, Finset.toList_toFinset,
        Finset.insert_erase hPQ]
    · intro z hz
      rw [Raw.points_insert, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff] at hz
      rcases hz with (rfl | rfl) | hz
      · omega
      · omega
      · have := snd_le_sup hz
        omega
  have hL' : ∀ Y : ι × ℕ, Y.2 % 4 ≠ 2 → ∀ e ∈ L, ∀ z ∈ e, z ≠ Y := by
    intro Y hY e he z hz hzY
    have := hLmod e he z hz
    rw [hzY] at this
    exact hY this
  have h0 := key (P.1, P.2 - 1) (by simp only; omega) (by simp only; omega)
  have h1 := key (P.1, P.2 + 1) (by simp only; omega) (by simp only; omega)
  have h2 := key (Q.1, Q.2 - 1) (by simp only; omega) (by simp only; omega)
  have h3 := key (Q.1, Q.2 + 1) (by simp only; omega) (by simp only; omega)
  have hne : ∀ (U : ι × ℕ) (k : ℕ), U.2 % 4 ≠ k % 4 → ∀ V : ι × ℕ, V.2 = k → U ≠ V := by
    intro U k hk V hV e
    rw [e, hV] at hk
    exact hk rfl
  have e03 : colourWeight r c (ofRaw (insert s(X, (P.1, P.2 - 1)) S)) =
      colourWeight r c (ofRaw (insert s(X, (Q.1, Q.2 + 1)) S)) := by
    rw [h0, h3]
    refine (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Raw.colourSum_merge_below r c (H := H) L (X := X) (Y := (P.1, P.2 - 1)) (P := P) (Q := Q)
        rfl (by simp only; omega) (by omega)
        (fun e he z hz => ⟨hL' _ (by simp only; omega) e he z hz, hLP e he z hz⟩)
        (hne X (P.2 - 1) (by omega) _ rfl) (hne _ Q.2 (by simp only; omega) Q rfl) hPQne
        (p.1, p.2) (p.2, p.1) (q.1, q.2) (q.2, q.1)).trans ?_
    refine Eq.trans ?_ (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Raw.colourSum_merge_above_snd r c (H := H) L (X := X) (Y := (Q.1, Q.2 + 1)) (P := P)
        (Q := Q) rfl (by simp only) (by simp only; omega)
        (fun e he z hz => ⟨hL' _ (by simp only; omega) e he z hz, hLQ e he z hz⟩)
        (hne X (Q.2 + 1) (by omega) _ rfl) (hne _ P.2 (by simp only; omega) P rfl) hPQne
        (p.1, p.2) (p.2, p.1) (q.1, q.2) (q.2, q.1)).symm
    exact Raw.sum_merge_below_eq_above (fun α γ δ => Raw.colourSum r c H L
      (Function.update (Function.update (Function.update (fun _ => none) X (some α))
        P (some γ)) Q (some δ)))
  have e12 : colourWeight r c (ofRaw (insert s(X, (P.1, P.2 + 1)) S)) =
      colourWeight r c (ofRaw (insert s(X, (Q.1, Q.2 - 1)) S)) := by
    rw [h1, h2]
    refine (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Raw.colourSum_merge_above r c (H := H) L (X := X) (Y := (P.1, P.2 + 1)) (P := P) (Q := Q)
        rfl (by simp only) (by simp only; omega)
        (fun e he z hz => ⟨hL' _ (by simp only; omega) e he z hz, hLP e he z hz⟩)
        (hne X (P.2 + 1) (by omega) _ rfl) (hne _ Q.2 (by simp only; omega) Q rfl) hPQne
        (p.1, p.2) (p.2, p.1) (q.1, q.2) (q.2, q.1)).trans ?_
    refine Eq.trans ?_ (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Raw.colourSum_merge_below_snd r c (H := H) L (X := X) (Y := (Q.1, Q.2 - 1)) (P := P)
        (Q := Q) rfl (by simp only; omega) (by omega)
        (fun e he z hz => ⟨hL' _ (by simp only; omega) e he z hz, hLQ e he z hz⟩)
        (hne X (Q.2 - 1) (by omega) _ rfl) (hne _ P.2 (by simp only; omega) P rfl) hPQne
        (p.1, p.2) (p.2, p.1) (q.1, q.2) (q.2, q.1)).symm
    exact Raw.sum_merge_above_eq_below (fun α γ δ => Raw.colourSum r c H L
      (Function.update (Function.update (Function.update (fun _ => none) X (some α))
        P (some γ)) Q (some δ)))
  show colourWeight r c (ofRaw (insert s(X, (P.1, P.2 - 1)) S)) +
      colourWeight r c (ofRaw (insert s(X, (Q.1, Q.2 - 1)) S)) =
    colourWeight r c (ofRaw (insert s(X, (P.1, P.2 + 1)) S)) +
      colourWeight r c (ofRaw (insert s(X, (Q.1, Q.2 + 1)) S))
  rw [e03, e12, add_comm]

/-- The colour weight, for the colours `false`, `false`, `true` at both ends of three strands,
of the six diagrams of three chords that occur in the double commutators of the chords `{0, 1}`
and `{1, 2}`. -/
theorem colourWeight_chord_mul_chord_mul_chord :
    colourWeight ![false, false, true] ![false, false, true]
        (chord (0 : Fin 3) 1 * chord 0 1 * chord 1 2) = 0 ∧
      colourWeight ![false, false, true] ![false, false, true]
        (chord (0 : Fin 3) 1 * chord 1 2 * chord 0 1) = 0 ∧
      colourWeight ![false, false, true] ![false, false, true]
        (chord (1 : Fin 3) 2 * chord 0 1 * chord 0 1) = 0 ∧
      colourWeight ![false, false, true] ![false, false, true]
        (chord (1 : Fin 3) 2 * chord 0 1 * chord 1 2) = 0 ∧
      colourWeight ![false, false, true] ![false, false, true]
        (chord (1 : Fin 3) 2 * chord 1 2 * chord 0 1) = 1 ∧
      colourWeight ![false, false, true] ![false, false, true]
        (chord (0 : Fin 3) 1 * chord 1 2 * chord 1 2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [colourWeight_eq_of_toFinset _ _ _
      [s((1, 0), (2, 0)), s((0, 0), (1, 1)), s((0, 1), (1, 2))] (by decide) (by decide)]
    decide
  · rw [colourWeight_eq_of_toFinset _ _ _
      [s((0, 0), (1, 0)), s((1, 1), (2, 0)), s((0, 1), (1, 2))] (by decide) (by decide)]
    decide
  · rw [colourWeight_eq_of_toFinset _ _ _
      [s((0, 0), (1, 0)), s((0, 1), (1, 1)), s((1, 2), (2, 0))] (by decide) (by decide)]
    decide
  · rw [colourWeight_eq_of_toFinset _ _ _
      [s((1, 0), (2, 0)), s((0, 0), (1, 1)), s((1, 2), (2, 1))] (by decide) (by decide)]
    decide
  · rw [colourWeight_eq_of_toFinset _ _ _
      [s((0, 0), (1, 0)), s((1, 1), (2, 0)), s((1, 2), (2, 1))] (by decide) (by decide)]
    decide
  · rw [colourWeight_eq_of_toFinset _ _ _
      [s((1, 0), (2, 0)), s((1, 1), (2, 1)), s((0, 0), (1, 2))] (by decide) (by decide)]
    decide

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The linear map on the algebra of chord diagrams that takes the class of a diagram to its
colour weight. -/
noncomputable def colourFunctional (r c : ι → Bool) : ChordAlgebra R ι →ₗ[R] R :=
  liftLinear R (fun D => ((colourWeight r c D : ℤ) : R)) fun T hT => by
    exact_mod_cast congrArg (Int.cast : ℤ → R) (colourWeight_fourTerm r c hT)

/-- The value of the colour functional on the class of a diagram is its colour weight. -/
theorem colourFunctional_of (r c : ι → Bool) (D : Diagram ι) :
    colourFunctional R r c (of R ι D) = ((colourWeight r c D : ℤ) : R) :=
  liftLinear_of R _ _ D

/-- On three strands, the sum of the double commutators `[a, [a, b]] + [b, [a, b]]` of the
chord `a` joining the first two strands and the chord `b` joining the last two strands is not
zero, if `2` is not zero in the ring of coefficients. -/
theorem chord_add_chord_bracket_ne_zero (h2 : (2 : R) ≠ 0) :
    (of R (Fin 3) (chord 0 1) + of R (Fin 3) (chord 1 2)) *
        (of R (Fin 3) (chord 0 1) * of R (Fin 3) (chord 1 2) -
          of R (Fin 3) (chord 1 2) * of R (Fin 3) (chord 0 1)) -
      (of R (Fin 3) (chord 0 1) * of R (Fin 3) (chord 1 2) -
          of R (Fin 3) (chord 1 2) * of R (Fin 3) (chord 0 1)) *
        (of R (Fin 3) (chord 0 1) + of R (Fin 3) (chord 1 2)) ≠ 0 := by
  intro h
  have h1 := congrArg (colourFunctional R ![false, false, true] ![false, false, true]) h
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := colourWeight_chord_mul_chord_mul_chord
  simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, ← map_mul, map_sub, map_add,
    map_zero, colourFunctional_of, v1, v2, v3, v4, v5, v6] at h1
  norm_num at h1
  exact h2 h1

end ChordAlgebra

end StrandChord
