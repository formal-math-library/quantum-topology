import Canon.Lemmas.StateCircles.CableCut
import Canon.Lemmas.TemperleyLieb.CapAt

/-!
# The cable with two neighbouring copies left out

In the setting of `Canon.Lemmas.StateCircles.CableCut`, the `k`-th cable of an oriented knot
diagram sits inside the `(k + 2)`-th cable as the part that does not meet the copies `j` and
`j + 1` of the strand.  On the grid at a dart `d` these two copies are two neighbouring rows;
`StateCircles.Cable.railPos` is the position of the lower one.

* `StateCircles.Cable.embed`: the embedding of the darts.
* `StateCircles.Cable.OnRail`: the crossings of the larger cable on the two copies.
* `StateCircles.Cable.mem_range_embed`: the image of the embedding consists of the darts at the
  crossings that are not on the two copies.
-/

namespace StateCircles

namespace Cable

open TemperleyLiebB

variable {H : Type*}

section Defs

variable (a : H → H) (t out : H → Bool) (k j : ℕ)

/-- The position, counted in the direction of `d`, of the lower of the two neighbouring rows of
the grid at `d` on which the copies `j` and `j + 1` of the strand through `d` lie, among the
`k + 2` rows. -/
def railPos (d : H) : ℕ := if xor (out d) (t d) then j else k - j

/-- The darts of the `k`-th cable as darts of the `(k + 2)`-th cable: the rows and columns of
every grid are the rows and columns other than those of the copies `j` and `j + 1`. -/
def embed (x : H × Fin k × Fin k) : H × Fin (k + 2) × Fin (k + 2) :=
  (x.1, skipTwo (railPos t out k j x.1) x.2.1, skipTwo (railPos t out k j (a x.1)) x.2.2)

/-- The dart lies on the row of one of the copies `j`, `j + 1` of the strand. -/
def RailRow (x : H × Fin (k + 2) × Fin (k + 2)) : Prop :=
  (x.2.1 : ℕ) = railPos t out k j x.1 ∨ (x.2.1 : ℕ) = railPos t out k j x.1 + 1

/-- The crossing of the dart lies on one of the copies `j`, `j + 1` of the strand. -/
def OnRail (x : H × Fin (k + 2) × Fin (k + 2)) : Prop :=
  RailRow t out k j x ∨ RailRow t out k j (pairA a (k + 2) x)

end Defs

variable {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) {out : H → Bool}
  (ho_α : ∀ d, out (α d) = !out d) (ho_ab : ∀ d, out (a (b d)) = !out d) {k j : ℕ} (hj : j ≤ k)

include hj in
theorem railPos_le (d : H) : railPos t out k j d ≤ k := by
  unfold railPos
  split_ifs <;> omega

include h ho_ab hj in
theorem railPos_ab (d : H) : railPos t out k j (a (b d)) = k - railPos t out k j d := by
  unfold railPos
  rw [ho_ab, t_ab h]
  cases out d <;> cases t d <;> simp <;> omega

include h ho_ab hj in
theorem railPos_b (d : H) : railPos t out k j (b d) = k - railPos t out k j (a d) := by
  have e : b d = a (b (a d)) := by rw [h.a_b, h.a_a]
  rw [e, railPos_ab h ho_ab hj]

include ho_α hj in
theorem railPos_α (d : H) :
    railPos t out k j (α d) = if t d = t (α d) then k - railPos t out k j d
      else railPos t out k j d := by
  unfold railPos
  rw [ho_α]
  cases out d <;> cases t d <;> cases t (α d) <;> simp <;> omega

/-- Reversing the order of the rows turns leaving out two rows into leaving out the reversed
rows. -/
theorem skipTwo_rev {p : ℕ} (hp : p ≤ k) (r : Fin k) :
    (skipTwo p r).rev = skipTwo (k - p) r.rev := by
  apply Fin.ext
  have hr := r.isLt
  rw [Fin.val_rev, skipTwo_val, skipTwo_val, Fin.val_rev]
  split_ifs <;> omega

include h in
theorem embed_pairA (x : H × Fin k × Fin k) :
    embed a t out k j (pairA a k x) = pairA a (k + 2) (embed a t out k j x) := by
  obtain ⟨d, r, s⟩ := x
  show (a d, skipTwo (railPos t out k j (a d)) s, skipTwo (railPos t out k j (a (a d))) r) =
    (a d, skipTwo (railPos t out k j (a d)) s, skipTwo (railPos t out k j d) r)
  rw [h.a_a]

include h ho_ab hj in
theorem embed_pairB (x : H × Fin k × Fin k) :
    embed a t out k j (pairB b k x) = pairB b (k + 2) (embed a t out k j x) := by
  obtain ⟨d, r, s⟩ := x
  show (b d, skipTwo (railPos t out k j (b d)) s.rev,
      skipTwo (railPos t out k j (a (b d))) r.rev) =
    (b d, (skipTwo (railPos t out k j (a d)) s).rev, (skipTwo (railPos t out k j d) r).rev)
  rw [skipTwo_rev (railPos_le hj _), skipTwo_rev (railPos_le hj _), railPos_ab h ho_ab hj,
    railPos_b h ho_ab hj]

theorem embed_injective : Function.Injective (embed a t out k j) := by
  rintro ⟨d, r, s⟩ ⟨d', r', s'⟩ e
  have e1 : d = d' := congrArg Prod.fst e
  subst e1
  have e2 : skipTwo (railPos t out k j d) r = skipTwo (railPos t out k j d) r' :=
    congrArg (fun x => x.2.1) e
  have e3 : skipTwo (railPos t out k j (a d)) s = skipTwo (railPos t out k j (a d)) s' :=
    congrArg (fun x => x.2.2) e
  rw [skipTwo_injective _ e2, skipTwo_injective _ e3]

include hj in
/-- The rows of the copies `j` and `j + 1`, in terms of the numbering of the copies. -/
theorem railRow_iff (x : H × Fin (k + 2) × Fin (k + 2)) :
    RailRow t out k j x ↔ (strandIdx t out (k + 2) x.1 x.2.1 : ℕ) = j ∨
      (strandIdx t out (k + 2) x.1 x.2.1 : ℕ) = j + 1 := by
  obtain ⟨d, r, s⟩ := x
  have hr := r.isLt
  unfold RailRow railPos strandIdx
  by_cases hx : xor (out d) (t d) = true
  · simp only [if_pos hx]
  · simp only [if_neg hx, Fin.val_rev]
    omega

include h ho_ab hj in
theorem railRow_pairA_pairB (x : H × Fin (k + 2) × Fin (k + 2)) :
    RailRow t out k j (pairA a (k + 2) (pairB b (k + 2) x)) ↔ RailRow t out k j x := by
  rw [railRow_iff hj, railRow_iff hj]
  obtain ⟨d, r, s⟩ := x
  show (strandIdx t out (k + 2) (a (b d)) r.rev : ℕ) = j ∨
    (strandIdx t out (k + 2) (a (b d)) r.rev : ℕ) = j + 1 ↔ _
  rw [strandIdx_ab_rev h (k + 2) ho_ab]

include h ho_ab hj in
theorem railRow_pairB (x : H × Fin (k + 2) × Fin (k + 2)) :
    RailRow t out k j (pairB b (k + 2) x) ↔ RailRow t out k j (pairA a (k + 2) x) := by
  have e := railRow_pairA_pairB h ho_ab hj (pairA a (k + 2) x)
  rw [pairA_pairB h, pairA_pairA h] at e
  exact e

include h in
theorem onRail_pairA (x : H × Fin (k + 2) × Fin (k + 2)) :
    OnRail a t out k j (pairA a (k + 2) x) ↔ OnRail a t out k j x := by
  unfold OnRail
  rw [pairA_pairA h]
  exact Or.comm

include h ho_ab hj in
theorem onRail_pairB (x : H × Fin (k + 2) × Fin (k + 2)) :
    OnRail a t out k j (pairB b (k + 2) x) ↔ OnRail a t out k j x := by
  unfold OnRail
  rw [railRow_pairA_pairB h ho_ab hj, railRow_pairB h ho_ab hj]
  exact Or.comm

include hj in
/-- The smaller cable consists of the darts at the crossings that are not on the two copies. -/
theorem mem_range_embed (x : H × Fin (k + 2) × Fin (k + 2)) :
    x ∈ Set.range (embed a t out k j) ↔ ¬ OnRail a t out k j x := by
  obtain ⟨d, R, S⟩ := x
  unfold OnRail RailRow
  constructor
  · rintro ⟨⟨d', r, s⟩, e⟩
    have e1 : d' = d := congrArg Prod.fst e
    subst e1
    have e2 : skipTwo (railPos t out k j d') r = R := congrArg (fun x => x.2.1) e
    have e3 : skipTwo (railPos t out k j (a d')) s = S := congrArg (fun x => x.2.2) e
    have h1 := skipTwo_ne_left (railPos t out k j d') r
    have h2 := skipTwo_ne_right (railPos t out k j d') r
    have h3 := skipTwo_ne_left (railPos t out k j (a d')) s
    have h4 := skipTwo_ne_right (railPos t out k j (a d')) s
    rw [e2] at h1 h2
    rw [e3] at h3 h4
    rintro ((h5 | h5) | (h5 | h5))
    · exact h1 h5
    · exact h2 h5
    · exact h3 h5
    · exact h4 h5
  · intro hx
    have h1 : (R : ℕ) ≠ railPos t out k j d := fun e => hx (Or.inl (Or.inl e))
    have h2 : (R : ℕ) ≠ railPos t out k j d + 1 := fun e => hx (Or.inl (Or.inr e))
    have h3 : (S : ℕ) ≠ railPos t out k j (a d) := fun e => hx (Or.inr (Or.inl e))
    have h4 : (S : ℕ) ≠ railPos t out k j (a d) + 1 := fun e => hx (Or.inr (Or.inr e))
    obtain ⟨r, hr⟩ := exists_skipTwo_eq (railPos_le hj d) h1 h2
    obtain ⟨s, hs⟩ := exists_skipTwo_eq (railPos_le hj (a d)) h3 h4
    exact ⟨(d, r, s), Prod.ext rfl (Prod.ext hr hs)⟩

include hj in
/-- The row of the `i`-th copy in the smaller cable is the row of the copy `up i` in the larger
one. -/
theorem skipTwo_railPos_strandIdx {up : Fin k → Fin (k + 2)}
    (hup : ∀ i, (up i : ℕ) = if (i : ℕ) < j then (i : ℕ) else i + 2) (d : H) (i : Fin k) :
    skipTwo (railPos t out k j d) (strandIdx t out k d i) = strandIdx t out (k + 2) d (up i) := by
  apply Fin.ext
  have hi := i.isLt
  unfold railPos strandIdx
  by_cases hx : xor (out d) (t d) = true
  · simp only [if_pos hx]
    rw [skipTwo_val, hup]
  · simp only [if_neg hx]
    rw [skipTwo_val, Fin.val_rev, Fin.val_rev, hup]
    split_ifs <;> omega

include ho_α hj in
/-- The rows of the smaller cable at the two ends of an arc correspond. -/
theorem flip_skipTwo (d : H) (r : Fin k) :
    flip α t (k + 2) d (skipTwo (railPos t out k j d) r) =
      skipTwo (railPos t out k j (α d)) (flip α t k d r) := by
  unfold flip
  rw [railPos_α ho_α hj]
  split_ifs
  · exact skipTwo_rev (railPos_le hj d) r
  · rfl

include hj in
/-- The ends of the copies of the cut arc in the smaller cable are the ends of the
corresponding copies in the larger one. -/
theorem cutDart_map {up : Fin k → Fin (k + 2)}
    (hup : ∀ i, (up i : ℕ) = if (i : ℕ) < j then (i : ℕ) else i + 2) (d₀ : H)
    (p : Fin k ⊕ Fin k) :
    cutDart α t out (k + 2) d₀ (Sum.map up up p) = ((cutDart α t out k d₀ p).1,
      skipTwo (railPos t out k j (cutDart α t out k d₀ p).1) (cutDart α t out k d₀ p).2.1,
      ⟨0, Nat.succ_pos _⟩) := by
  rcases p with i | i
  · show (d₀, strandIdx t out (k + 2) d₀ (up i), (⟨0, _⟩ : Fin (k + 2))) =
      (d₀, skipTwo (railPos t out k j d₀) (strandIdx t out k d₀ i), ⟨0, _⟩)
    rw [skipTwo_railPos_strandIdx hj hup]
  · show (α d₀, strandIdx t out (k + 2) (α d₀) (up i), (⟨0, _⟩ : Fin (k + 2))) =
      (α d₀, skipTwo (railPos t out k j (α d₀)) (strandIdx t out k (α d₀) i), ⟨0, _⟩)
    rw [skipTwo_railPos_strandIdx hj hup]

omit h in
theorem cutDart_snd_snd (m : ℕ) (d₀ : H) (p : Fin m ⊕ Fin m) :
    ((cutDart α t out m d₀ p).2.2 : ℕ) = 0 := by
  rcases p with i | i <;> rfl

end Cable

end StateCircles
