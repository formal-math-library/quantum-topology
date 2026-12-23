/-
A sliced link diagram is laid down as a plat.
-/
import Canon.Lemmas.StrandChord.SlicedPlat.Pair

/-!
# From the events of a sliced diagram to a plat

A sliced link diagram with `n` maxima is read from the top down as a list of events: crossings of
neighbours, maxima and minima.  Its `2 n` edges between critical points are the strands of a plat:
at every level the edges whose minimum has been passed stand first, in pairs, then the `m` edges
that meet the level, then, in pairs, the edges whose maximum is still to come.  A maximum is a
pair carried from the right of the live edges to its place by a braid, a minimum a pair carried
to the left of the live edges.

The value of the diagram on these strands, `eventsValue`, is made of the factors of a diagram with
left-normed brackets on every level: crossings between two associators, and one associator at
each maximum and at each minimum, none of them seeing the edges that have ended.  Under any map
that closes the plat it agrees with the image of the braid `eventsBraid` in the braid group
representation of the associator (`StrandChord.SlicedPlat.map_eventsBraid`): the associator
turns a slide of a pair into one doubled crossing (hexagon) and caps and cups erase doubled
strands.

* `StrandChord.SlicedPlat.Event`, `Valid`, `eventsBraid`, `eventsValue`.
* `StrandChord.SlicedPlat.map_eventsBraid`.
-/

namespace StrandChord

open CompletedChordAlgebra SemidirectProduct Braid BraidGroup

namespace SlicedPlat

/-- What happens at one level of a sliced diagram, the places of the live edges numbered from
`0`: the edges at the places `i`, `i + 1` cross, in the positive way of two downward strands if
the flag is true; a maximum is born at the places `i`, `i + 1`, its left edge going up if the
flag is false; a minimum ends the edges at the places `i`, `i + 1`, the flag saying whether the
two are exchanged before they stand as the places `2 j`, `2 j + 1` of a plat. -/
inductive Event
  | cross (i : ℕ) (pos : Bool)
  | cap (i : ℕ) (flip : Bool)
  | cup (i : ℕ) (flip : Bool)

/-- A list of events fits on `2 n` edges, from a level with `d` ended pairs and `m` live edges
down to the empty level in which all pairs have ended. -/
def Valid (n : ℕ) : List Event → ℕ → ℕ → Prop
  | [], d, m => d = n ∧ m = 0
  | .cross i _ :: l, d, m => i + 2 ≤ m ∧ 2 * d + m ≤ 2 * n ∧ Valid n l d m
  | .cap i _ :: l, d, m => i ≤ m ∧ 2 * d + m + 2 ≤ 2 * n ∧ Valid n l d (m + 2)
  | .cup i _ :: l, d, m => i + 2 ≤ m ∧ 2 * d + m ≤ 2 * n ∧ Valid n l (d + 1) (m - 2)

/-- The number of live edges above the events of a valid list is even, and the edges fit. -/
theorem Valid.facts {n : ℕ} {l : List Event} {d m : ℕ} (hl : Valid n l d m) :
    m % 2 = 0 ∧ 2 * d + m ≤ 2 * n := by
  induction l generalizing d m with
  | nil => obtain ⟨rfl, rfl⟩ := hl; simp
  | cons e l ih =>
    cases e with
    | cross i b => exact ⟨(ih hl.2.2).1, hl.2.1⟩
    | cap i b => have := ih hl.2.2; exact ⟨by omega, by omega⟩
    | cup i b => have := (ih hl.2.2).1; have := hl.1; exact ⟨by omega, hl.2.1⟩

section Defs

variable (N : ℕ)

/-- The exchange in front of or behind a slide. -/
noncomputable def flipBraid (M : ℕ) (flip : Bool) : BraidGroup N :=
  if flip then letterBraid N M else 1

/-- The permutation of `flipBraid`. -/
noncomputable def flipPerm (M : ℕ) (flip : Bool) : Equiv.Perm (Fin N) :=
  if flip then sw N M else 1

/-- The braid of one event below `d` ended pairs and `m` live edges. -/
noncomputable def eventBraid : Event → ℕ → ℕ → BraidGroup N
  | .cross i b, d, _ => if b then letterBraid N (2 * d + i) else (letterBraid N (2 * d + i))⁻¹
  | .cap i fl, d, m => flipBraid N (2 * d + m) fl * slideBraid N (2 * d + i) (m - i)
  | .cup i fl, d, _ => slideBraid N (2 * d) i * flipBraid N (2 * d) fl

/-- The numbers of ended pairs and live edges after an event. -/
def Event.next : Event → ℕ → ℕ → ℕ × ℕ
  | .cross _ _, d, m => (d, m)
  | .cap _ _, d, m => (d, m + 2)
  | .cup _ _, d, m => (d + 1, m - 2)

/-- The braid of a list of events. -/
noncomputable def eventsBraid : List Event → ℕ → ℕ → BraidGroup N
  | [], _, _ => 1
  | e :: l, d, m => eventBraid N e d m * eventsBraid l (e.next d m).1 (e.next d m).2

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (h : IsAssociator R Φ)

/-- The value of one event on the edges: a crossing between its two associators, one associator
below a maximum and one above a minimum, all without end points on the edges that have ended. -/
noncomputable def eventValue : Event → ℕ → ℕ → Strands R N
  | .cross i b, d, m =>
      inl (pullU R (keepAbove N (2 * d)) (braidRep h N (eventBraid N (.cross i b) d m)).left) *
        inr (braidRep h N (eventBraid N (.cross i b) d m)).right
  | .cap i fl, d, m =>
      inr (flipPerm N (2 * d + m) fl * slidePerm N (2 * d + i) (m - i)) *
        inl (pullU R (keepAbove N (2 * d)) (assoc h N (2 * d + i)))
  | .cup i fl, d, _ =>
      inl (pullU R (keepAbove N (2 * d)) (assoc h N (2 * d + i))⁻¹) *
        inr (slidePerm N (2 * d) i * flipPerm N (2 * d) fl)

/-- The value of a list of events. -/
noncomputable def eventsValue : List Event → ℕ → ℕ → Strands R N
  | [], _, _ => 1
  | e :: l, d, m => eventValue N h e d m * eventsValue l (e.next d m).1 (e.next d m).2

end Defs

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (h : IsAssociator R Φ) {N : ℕ}

omit [Algebra ℚ R] in
/-- Diagrams pushed to the places from `M` on are in `above M`. -/
theorem inl_keepAbove_mem_above {M : ℕ} (x : (CompletedChordAlgebra R (Fin N))ˣ) :
    (inl (pullU R (keepAbove N M) x) : Strands R N) ∈ above R M := by
  refine ⟨fun _ _ => rfl, ?_⟩
  rw [left_inl, pullU_pullU]
  refine congrArg (fun f => pullU R f x) (funext fun c => ?_)
  by_cases hc : c.val < M
  · simp only [keepAbove, if_pos hc, Option.bind_none]
  · simp only [keepAbove, if_neg hc, Option.bind_some]

/-- The associator of the place `i` sees the places below `M ≤ i` as one strand. -/
theorem inl_assoc_mem_high {i M : ℕ} (hM : M ≤ i) :
    (inl (assoc h N i) : Strands R N) ∈ high R M :=
  inl_pullU_mem_high _ (some 0) (fun c hc => if_pos (show c.val < i by omega)) _

/-- The associator of the place `i` lives below `i + 2`. -/
theorem inl_assoc_mem_low {i M : ℕ} (hM : i + 2 ≤ M) :
    (inl (assoc h N i) : Strands R N) ∈ low R M :=
  inl_pullU_mem_low _ (fun c hc => by
    unfold BraidRep.cab
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]) _

/-- A letter lives above every place that is not above it. -/
theorem braidRep_letterBraid_mem_high {i M : ℕ} (hM : M ≤ i) :
    braidRep h N (letterBraid N i) ∈ high R M := by
  by_cases hi : i + 1 < N
  · rw [braidRep_letterBraid' h hi, map_inv]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (inl_assoc_mem_high h hM))
      (Subgroup.mul_mem _ ?_ ?_)) (inl_assoc_mem_high h hM)
    · refine inl_pullU_mem_high _ none (fun c hc => ?_) _
      unfold BraidRep.pair
      rw [if_neg (by omega), if_neg (by omega)]
    · exact above_le_high M (inr_mem_above fun c hc => sw_fix i (by omega) (by omega))
  · unfold letterBraid
    rw [dif_neg (by omega), map_one]
    exact Subgroup.one_mem _

/-- A letter lives below every place above its two strands. -/
theorem braidRep_letterBraid_mem_low {i M : ℕ} (hM : i + 2 ≤ M) :
    braidRep h N (letterBraid N i) ∈ low R M := by
  by_cases hi : i + 1 < N
  · rw [braidRep_letterBraid' h hi, map_inv]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (inl_assoc_mem_low h hM))
      (Subgroup.mul_mem _ ?_ ?_)) (inl_assoc_mem_low h hM)
    · refine inl_pullU_mem_low _ (fun c hc => ?_) _
      unfold BraidRep.pair
      rw [if_neg (by omega), if_neg (by omega)]
    · exact inr_mem_low fun c hc => sw_fix i (by omega) (by omega)
  · unfold letterBraid
    rw [dif_neg (by omega), map_one]
    exact Subgroup.one_mem _

/-- A slide lives above every place that is not above it. -/
theorem braidRep_slideBraid_mem_high {i k M : ℕ} (hM : M ≤ i) :
    braidRep h N (slideBraid N i k) ∈ high R M := by
  induction k generalizing i with
  | zero => simp [slideBraid]
  | succ k ih =>
    show braidRep h N (slideBraid N (i + 1) k * _ * _) ∈ _
    rw [map_mul, map_mul]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (ih (by omega))
      (braidRep_letterBraid_mem_high h hM)) (braidRep_letterBraid_mem_high h (by omega))

/-- The exchange of a pair lives above every place that is not above it. -/
theorem braidRep_flipBraid_mem_high {i M : ℕ} (fl : Bool) (hM : M ≤ i) :
    braidRep h N (flipBraid N i fl) ∈ high R M := by
  cases fl
  · simp [flipBraid]
  · exact braidRep_letterBraid_mem_high h hM

/-- The braid of events lives above the ended pairs. -/
theorem eventsBraid_mem_high (l : List Event) (d m : ℕ) :
    braidRep h N (eventsBraid N l d m) ∈ high R (2 * d) := by
  induction l generalizing d m with
  | nil => simp [eventsBraid]
  | cons e l ih =>
    show braidRep h N (eventBraid N e d m * _) ∈ _
    rw [map_mul]
    refine Subgroup.mul_mem _ ?_ ?_
    · cases e with
      | cross i b =>
        cases b
        · simp only [eventBraid, Bool.false_eq_true, if_false, map_inv]
          exact Subgroup.inv_mem _ (braidRep_letterBraid_mem_high h (by omega))
        · exact braidRep_letterBraid_mem_high h (by omega)
      | cap i fl =>
        show braidRep h N (_ * _) ∈ _
        rw [map_mul]
        exact Subgroup.mul_mem _ (braidRep_flipBraid_mem_high h fl (by omega))
          (braidRep_slideBraid_mem_high h (by omega))
      | cup i fl =>
        show braidRep h N (_ * _) ∈ _
        rw [map_mul]
        exact Subgroup.mul_mem _ (braidRep_slideBraid_mem_high h le_rfl)
          (braidRep_flipBraid_mem_high h fl le_rfl)
    · have hle : 2 * d ≤ 2 * (e.next d m).1 := by cases e <;> simp [Event.next]
      have hmem := ih (e.next d m).1 (e.next d m).2
      refine ⟨fun c hc => hmem.1 c (by omega), ?_⟩
      obtain ⟨y, hy⟩ := hmem.2
      refine ⟨pullU R (fun o : Option (Fin N) =>
        o.elim (some none) (collapse N (2 * (e.next d m).1))) y, ?_⟩
      rw [← hy, pullU_pullU]
      refine congrArg (fun f => pullU R f y) (funext fun c => ?_)
      by_cases hc : c.val < 2 * d
      · simp only [collapse, if_pos hc, Option.bind_some, Option.elim_none,
          if_pos (show c.val < 2 * (e.next d m).1 by omega)]
      · simp only [collapse, if_neg hc, Option.bind_some, Option.elim_some]

/-- The permutation of the image of a letter. -/
theorem right_braidRep_letterBraid (i : ℕ) : (braidRep h N (letterBraid N i)).right = sw N i := by
  by_cases hi : i + 1 < N
  · rw [braidRep_letterBraid' h hi]
    simp
  · unfold letterBraid sw
    rw [dif_neg (by omega), dif_neg (by omega), map_one]
    rfl

/-- The permutation of the image of a slide. -/
theorem right_braidRep_slideBraid (i k : ℕ) :
    (braidRep h N (slideBraid N i k)).right = slidePerm N i k := by
  induction k generalizing i with
  | zero => simp [slideBraid, slidePerm]
  | succ k ih =>
    simp only [slideBraid, slidePerm, map_mul, mul_right, ih, right_braidRep_letterBraid,
      mul_assoc]

/-- The permutation of the image of an exchange. -/
theorem right_braidRep_flipBraid (i : ℕ) (fl : Bool) :
    (braidRep h N (flipBraid N i fl)).right = flipPerm N i fl := by
  cases fl
  · simp [flipBraid, flipPerm]
  · exact right_braidRep_letterBraid h i

/-- An event and its braid have the same permutation. -/
theorem right_eventValue (e : Event) (d m : ℕ) :
    (eventValue N h e d m).right = (braidRep h N (eventBraid N e d m)).right := by
  cases e <;>
    simp only [eventValue, eventBraid, mul_right, right_inl, right_inr, one_mul, mul_one, map_mul,
      right_braidRep_slideBraid, right_braidRep_flipBraid]

/-- Events and their braid have the same permutation. -/
theorem right_eventsValue (l : List Event) (d m : ℕ) :
    (eventsValue N h l d m).right = (braidRep h N (eventsBraid N l d m)).right := by
  induction l generalizing d m with
  | nil => simp [eventsValue, eventsBraid]
  | cons e l ih =>
    simp only [eventsValue, eventsBraid, mul_right, map_mul, ih, right_eventValue]

/-- The value of events lives above the ended pairs. -/
theorem eventsValue_mem_above (l : List Event) (d m : ℕ) :
    eventsValue N h l d m ∈ above R (2 * d) := by
  induction l generalizing d m with
  | nil => exact Subgroup.one_mem _
  | cons e l ih =>
    show eventValue N h e d m * _ ∈ _
    refine Subgroup.mul_mem _ ?_ (above_anti ?_ (ih _ _))
    · cases e with
      | cross i b =>
        refine Subgroup.mul_mem _ (inl_keepAbove_mem_above _) (inr_mem_above ?_)
        cases b
        · simp only [eventBraid, Bool.false_eq_true, if_false, map_inv, inv_right,
            right_braidRep_letterBraid]
          exact fun c hc => symm_eq_of_fix (sw_fix _ (by omega) (by omega))
        · simp only [eventBraid, if_true, right_braidRep_letterBraid]
          exact fun c hc => sw_fix _ (by omega) (by omega)
      | cap i fl =>
        refine Subgroup.mul_mem _ (inr_mem_above fun c hc => ?_) (inl_keepAbove_mem_above _)
        show flipPerm N _ fl (slidePerm N _ _ c) = c
        rw [slidePerm_fix _ _ (Or.inl (by omega))]
        cases fl
        · rfl
        · exact sw_fix _ (by omega) (by omega)
      | cup i fl =>
        refine Subgroup.mul_mem _ (inl_keepAbove_mem_above _) (inr_mem_above fun c hc => ?_)
        show slidePerm N _ _ (flipPerm N _ fl c) = c
        have : flipPerm N (2 * d) fl c = c := by
          cases fl
          · rfl
          · exact sw_fix _ (by omega) (by omega)
        rw [this, slidePerm_fix _ _ (Or.inl hc)]
    · cases e <;> simp [Event.next]

section Main

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module R V]
  {K : CompletedChordAlgebra R (Fin (2 * n)) →ₗ[R] V} {τ : Equiv.Perm (Fin (2 * n))}

/-- Under a closing map an associator on top whose first strand covers whole caps is `1`. -/
theorem IsClosing.map_assoc_mul (hK : IsClosing K τ) {p : ℕ} (hp : p ≤ n)
    (X : Strands R (2 * n)) :
    K (inl (assoc h (2 * n) (2 * p)) * X).left.val = K X.left.val := by
  rw [mul_left, left_inl, right_inl, map_one, MulAut.one_apply, Units.val_mul, assoc,
    hK.map_of_fibres_top p hp _ (fun j hj => ?_)]
  · rw [val_pullU, IsAssociator.val_unit, h.pull_eq_one _ 0 fun c => ?_, one_mul]
    unfold BraidRep.cab
    split_ifs <;> simp
  · unfold BraidRep.cab
    rw [Plat.val_even, Plat.val_odd, if_pos (by omega), if_pos (by omega)]

/-- Under a closing map an associator at the bottom whose first strand covers whole cups is
`1`. -/
theorem IsClosing.map_mul_assoc_inv (hK : IsClosing K τ) {p : ℕ} (hp : p ≤ n)
    {X : Strands R (2 * n)} (hX : X.right = τ) :
    K (X * (inl (assoc h (2 * n) (2 * p)))⁻¹).left.val = K X.left.val := by
  rw [← map_inv, mul_left, left_inl, hX, assoc, ← map_inv, permAut_pullU R, Units.val_mul,
    hK.map_of_fibres_bot p hp _ (fun j hj => ?_)]
  · rw [map_inv]
    have : ∀ f : Fin (2 * n) → Option (Fin 3), (∀ c, f c ≠ some 0) → pullU R f h.unit = 1 :=
      fun f hf => Units.ext (h.pull_eq_one f 0 hf)
    rw [this _ fun c => ?_, inv_one, Units.val_one, mul_one]
    unfold BraidRep.cab
    split_ifs <;> simp
  · unfold BraidRep.cab
    simp only [Equiv.symm_apply_apply, Plat.val_even, Plat.val_odd]
    rw [if_pos (by omega), if_pos (by omega)]

/-- The factor `R` of two neighbours is the exponential of half their chord. -/
theorem rPair_eq {j : Fin n} {i : ℕ} (hi : i = 2 * j.val) :
    rPair (R := R) (2 * n) i = rMatrix R (Plat.even j) (Plat.odd j) := by
  refine pullU_rMatrix_of_filter R _ (by decide) ?_ ?_ <;>
  · refine Finset.ext fun c => ?_
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
    simp only [BraidRep.pair, Plat.val_even, Plat.val_odd, Finset.mem_univ, true_and]
    split_ifs <;> simp <;> omega

/-- Under a closing map, the exchange of a new pair under the caps is its transposition. -/
theorem IsClosing.map_flip_top (hK : IsClosing K τ) {p : ℕ} (hp : p + 1 ≤ n)
    {G : Strands R (2 * n)} (hG : G ∈ low R (2 * p)) (fl : Bool) (X : Strands R (2 * n)) :
    K (G * braidRep h (2 * n) (flipBraid (2 * n) (2 * p) fl) * X).left.val =
      K (G * inr (flipPerm (2 * n) (2 * p) fl) * (inl (assoc h (2 * n) (2 * p)) * X)).left.val := by
  have hA : ∀ Y, K (G * Y).left.val =
      K (G * (inl (assoc h (2 * n) (2 * p)) * Y)).left.val := by
    intro Y
    have hc : Commute (inl (assoc h (2 * n) (2 * p)) : Strands R (2 * n)) G :=
      commute_inl_pullU_of_mem_low hG _ (some 0) (fun c hc => if_pos hc) _
    rw [← hK.map_assoc_mul h (show p ≤ n by omega) (G * Y), ← mul_assoc, hc.eq, mul_assoc]
  cases fl
  · simp only [flipBraid, flipPerm, Bool.false_eq_true, if_false, map_one, mul_one]
    exact hA X
  · simp only [flipBraid, flipPerm, if_true]
    rw [mul_assoc, hA, braidRep_letterBraid' h (by omega), map_inv]
    simp only [mul_assoc, mul_inv_cancel_left]
    have hc : Commute (inl (rPair (R := R) (2 * n) (2 * p)) : Strands R (2 * n)) G :=
      commute_inl_pullU_of_mem_low hG _ none (fun c hc => by
        unfold BraidRep.pair
        rw [if_neg (by omega), if_neg (by omega)]) _
    rw [← mul_assoc G, ← hc.eq, mul_assoc, mul_left, left_inl, right_inl, map_one,
      MulAut.one_apply, Units.val_mul, rPair_eq (j := (⟨p, hp⟩ : Fin n)) rfl, hK.capChord]

/-- Under a closing map, the exchange of an ended pair over the cups is its transposition. -/
theorem IsClosing.map_flip_bot (hK : IsClosing K τ) {p : ℕ} (hp : p + 1 ≤ n)
    {X W : Strands R (2 * n)} (hW : W ∈ high R (2 * p + 2)) (fl : Bool)
    (hτ : (X * (braidRep h (2 * n) (flipBraid (2 * n) (2 * p) fl) * W)).right = τ) :
    K (X * (braidRep h (2 * n) (flipBraid (2 * n) (2 * p) fl) * W)).left.val =
      K (X * (inl (assoc h (2 * n) (2 * p)))⁻¹ *
        (inr (flipPerm (2 * n) (2 * p) fl) * W)).left.val := by
  have hA : ∀ Y : Strands R (2 * n), (Y * W).right = τ →
      K (Y * W).left.val = K (Y * ((inl (assoc h (2 * n) (2 * p)))⁻¹ * W)).left.val := by
    intro Y hY
    have hc : Commute (inl (assoc h (2 * n) (2 * p)) : Strands R (2 * n)) W :=
      commute_inl_pullU_of_mem_high hW _ (fun c hc => by
        unfold BraidRep.cab
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]) _
    rw [← hK.map_mul_assoc_inv h (show p ≤ n by omega) hY, mul_assoc, ← hc.inv_left.eq]
  cases fl
  · simp only [flipBraid, flipPerm, Bool.false_eq_true, if_false, map_one, one_mul] at hτ ⊢
    rw [hA X hτ, mul_assoc]
  · simp only [flipBraid, flipPerm, if_true] at hτ ⊢
    rw [← mul_assoc, hA _ (by rwa [mul_assoc]), braidRep_letterBraid' h (by omega), map_inv]
    simp only [mul_assoc, mul_inv_cancel_left]
    have hfix : permAut R (Fin (2 * n)) (sw (2 * n) (2 * p)) (rPair (2 * n) (2 * p)) =
        rPair (R := R) (2 * n) (2 * p) := by
      unfold rPair
      conv_rhs => rw [← h.isBraidingPair.symm]
      rw [permAut_pullU R, pullU_pullU]
      refine congrArg (fun f => pullU R f (rMatrix R (0 : Fin 2) 1)) (funext fun c => ?_)
      rw [sw_symm]
      unfold BraidRep.pair
      rw [sw_apply (by omega)]
      split_ifs <;> first | omega | rfl
    have hs : (inl (rPair (R := R) (2 * n) (2 * p)) : Strands R (2 * n)) *
        inr (sw (2 * n) (2 * p)) = inr (sw (2 * n) (2 * p)) * inl (rPair (2 * n) (2 * p)) := by
      rw [inr_mul_inl, hfix]
    have hc : Commute (inl (rPair (R := R) (2 * n) (2 * p)) : Strands R (2 * n)) W :=
      commute_inl_pullU_of_mem_high hW _ (fun c hc => by
        unfold BraidRep.pair
        rw [if_neg (by omega), if_neg (by omega)]) _
    rw [← mul_assoc (inl (rPair _ _)), hs, mul_assoc, hc.eq, ← mul_assoc (inr _), ← mul_assoc,
      ← mul_assoc, mul_left (b := inl _), left_inl]
    have e : (X * (inl (assoc h (2 * n) (2 * p)))⁻¹ * (inr (sw (2 * n) (2 * p)) * W)).right
        = τ := by
      rw [← hτ]
      simp only [mul_right, inv_right, right_inl, inv_one, mul_one, right_inr,
        right_braidRep_letterBraid]
    rw [e, rPair_eq (j := (⟨p, hp⟩ : Fin n)) rfl]
    have hr : permAut R (Fin (2 * n)) τ (rMatrix R (Plat.even (⟨p, hp⟩ : Fin n))
        (Plat.odd ⟨p, hp⟩)) = rMatrix R (τ (Plat.even ⟨p, hp⟩)) (τ (Plat.odd ⟨p, hp⟩)) := by
      rw [permAut_apply]
      refine pullU_rMatrix_of_filter R _ (Plat.even_ne_odd _ _) ?_ ?_ <;>
      · ext c
        simp [Equiv.symm_apply_eq]
    rw [Units.val_mul, hr, hK.cupChord]
    simp only [mul_assoc]

/-- One crossing, above events that are already laid down. -/
theorem IsClosing.map_cross (hK : IsClosing K τ) {i d m : ℕ} (b : Bool) (hi : i + 2 ≤ m)
    (hfit : 2 * d + m ≤ 2 * n) {G W E : Strands R (2 * n)} (hG : G ∈ low R (2 * d + m))
    (hE : E ∈ above R (2 * d)) (hEW : E.right = W.right)
    (hτ : (G * (braidRep h (2 * n) (eventBraid (2 * n) (.cross i b) d m) * W)).right = τ)
    (hrest : ∀ G' ∈ low R (2 * d + m), (G' * W).right = τ →
      K (G' * W).left.val = K (G' * E).left.val) :
    K (G * (braidRep h (2 * n) (eventBraid (2 * n) (.cross i b) d m) * W)).left.val =
      K (G * (eventValue (2 * n) h (.cross i b) d m * E)).left.val := by
  set g := braidRep h (2 * n) (eventBraid (2 * n) (Event.cross i b) d m) with hg
  have hlow : g ∈ low R (2 * d + m) := by
    rw [hg]
    cases b
    · simp only [eventBraid, Bool.false_eq_true, if_false, map_inv]
      exact Subgroup.inv_mem _ (braidRep_letterBraid_mem_low h (by omega))
    · exact braidRep_letterBraid_mem_low h (by omega)
  have hhigh : g ∈ high R (2 * d) := by
    rw [hg]
    cases b
    · simp only [eventBraid, Bool.false_eq_true, if_false, map_inv]
      exact Subgroup.inv_mem _ (braidRep_letterBraid_mem_high h (by omega))
    · exact braidRep_letterBraid_mem_high h (by omega)
  have hstep : K (G * g * W).left.val = K (G * g * E).left.val :=
    hrest (G * g) (Subgroup.mul_mem _ hG hlow)
      (by rw [← hτ, mul_assoc])
  rw [← mul_assoc G g, hstep]
  show K (G * g * E).left.val = K (G * (inl _ * inr g.right * E)).left.val
  have hsplit : G * g * E = G * inl g.left * (inr g.right * E) := by
    conv_lhs => rw [← inl_left_mul_inr_right g]
    simp only [mul_assoc]
  rw [hsplit, mul_assoc (inl _) (inr g.right), ← mul_assoc G (inl _)]
  refine hK.map_drop_dead d (by omega)
    (Subgroup.mul_mem _ (inr_mem_above hhigh.1) hE) ?_ hhigh.2
  rw [← hτ]
  simp only [mul_right, right_inr]
  exact congrArg (fun z => G.right * (g.right * z)) hEW

/-- One maximum, above events that are already laid down. -/
theorem IsClosing.map_cap_event (hK : IsClosing K τ) {i d m : ℕ} (fl : Bool) (hi : i ≤ m)
    (hm : m % 2 = 0) (hroom : 2 * d + m + 2 ≤ 2 * n) {G W E : Strands R (2 * n)}
    (hG : G ∈ low R (2 * d + m)) (hE : E ∈ above R (2 * d)) (hEW : E.right = W.right)
    (hτ : (G * (braidRep h (2 * n) (eventBraid (2 * n) (.cap i fl) d m) * W)).right = τ)
    (hrest : ∀ G' ∈ low R (2 * d + (m + 2)), (G' * W).right = τ →
      K (G' * W).left.val = K (G' * E).left.val) :
    K (G * (braidRep h (2 * n) (eventBraid (2 * n) (.cap i fl) d m) * W)).left.val =
      K (G * (eventValue (2 * n) h (.cap i fl) d m * E)).left.val := by
  set p := d + m / 2 with hp
  have hM : 2 * d + m = 2 * p := by omega
  set P := flipPerm (2 * n) (2 * d + m) fl with hP
  set j := 2 * d + i with hj
  have hjk : j + (m - i) = 2 * p := by omega
  have hslide := inl_assoc_mul_slideBraid (N := 2 * n) h j (m - i) (by omega)
  set C := slideFactor h (2 * n) j (m - i) with hC
  set S := slidePerm (2 * n) j (m - i) with hS
  have hflip : ∀ c : Fin (2 * n), 2 * d + m + 2 ≤ c.val → P c = c := by
    intro c hc
    rw [hP]
    cases fl
    · rfl
    · exact sw_fix _ (by omega) (by omega)
  show K (G * (braidRep h (2 * n) (flipBraid _ (2 * d + m) fl * slideBraid _ j (m - i)) *
    W)).left.val = _
  rw [map_mul, mul_assoc (braidRep h _ _), ← mul_assoc G, hM,
    hK.map_flip_top h (show p + 1 ≤ n by omega) (hM ▸ hG) fl]
  rw [← mul_assoc (inl (assoc h (2 * n) (2 * p))), ← hjk, hslide, hjk]
  -- the doubled crossings vanish under the new cap
  set a := Plat.even (⟨p, by omega⟩ : Fin n)
  set b := Plat.odd (⟨p, by omega⟩ : Fin n)
  obtain ⟨⟨y, hy⟩, hy1⟩ := slideFactor_pair h j (m - i) a b
    (by show 2 * p = _; omega) (by show 2 * p + 1 = _; omega)
  set P' := flipPerm (2 * n) (2 * p) fl with hP'
  have hP'ab : (P'.symm a = a ∧ P'.symm b = b) ∨ (P'.symm a = b ∧ P'.symm b = a) := by
    rw [hP']
    cases fl
    · exact Or.inl ⟨rfl, rfl⟩
    · simp only [flipPerm, if_true, sw_symm]
      refine Or.inr ⟨Fin.ext ?_, Fin.ext ?_⟩ <;>
        simp [sw_apply (show 2 * p + 1 < 2 * n by omega), a, b]
  have hmove : (inr P' : Strands R (2 * n)) * inl C =
      inl (pullU R (fun c => some (if P'.symm c = b then a else P'.symm c)) y) * inr P' := by
    rw [inr_mul_inl, hC, ← hy, permAut_pullU R]
  have hone : pullU R (dropPair a b fun c => some (if P'.symm c = b then a else P'.symm c))
      y = 1 := by
    have : permAut R (Fin (2 * n)) P' (pullU R (dropPair a b some) C) = 1 := by
      rw [hy1, map_one]
    rw [← this, hC, ← hy, pullU_pullU, permAut_pullU R]
    refine congrArg (fun f => pullU R f y) (funext fun c => ?_)
    unfold dropPair
    rcases hP'ab with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;>
    · by_cases hc : c = a ∨ c = b
      · rw [if_pos hc, if_pos]
        · rfl
        · rcases hc with rfl | rfl <;> simp [ea, eb]
      · rw [if_neg hc, if_neg]
        · rfl
        · rintro (e | e)
          · first
            | exact hc (Or.inl (P'.symm.injective (e.trans ea.symm)))
            | exact hc (Or.inr (P'.symm.injective (e.trans eb.symm)))
          · first
            | exact hc (Or.inr (P'.symm.injective (e.trans eb.symm)))
            | exact hc (Or.inl (P'.symm.injective (e.trans ea.symm)))
  have hshape : G * inr P' * (inl C * inr S * inl (assoc h (2 * n) j) * W) =
      G * inl (pullU R (fun c => some (if P'.symm c = b then a else P'.symm c)) y) *
        (inr P' * inr S * inl (assoc h (2 * n) j) * W) := by
    simp only [mul_assoc]
    rw [← mul_assoc (inr P') (inl C), hmove]
    simp only [mul_assoc]
  rw [hshape]
  rw [hK.map_birth ⟨p, by omega⟩ (hM ▸ hG)
    (fun c => some (if P'.symm c = b then a else P'.symm c))
    (by rcases hP'ab with ⟨ea, eb⟩ | ⟨ea, eb⟩ <;> simp [a, b] at ea eb ⊢ <;> simp [ea, eb])
    y hone]
  have hlow' : G * (inr P' * inr S * inl (assoc h (2 * n) j)) ∈ low R (2 * d + (m + 2)) := by
    refine Subgroup.mul_mem _ (low_mono (by omega) hG) (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (inr_mem_low fun c hc => ?_) (inr_mem_low fun c hc => ?_))
      (inl_assoc_mem_low h (by omega)))
    · rw [hP']
      cases fl
      · rfl
      · exact sw_fix _ (by omega) (by omega)
    · exact slidePerm_fix _ _ (Or.inr (by omega))
  have hτ' : (G * (inr P' * inr S * inl (assoc h (2 * n) j)) * W).right = τ := by
    rw [← hτ]
    simp only [eventBraid, mul_right, right_inr, right_inl, map_mul, one_mul,
      right_braidRep_flipBraid, right_braidRep_slideBraid, hP', hS, hj, hM, mul_assoc]
  have hstep : K (G * (inr P' * inr S * inl (assoc h (2 * n) j)) * W).left.val =
      K (G * (inr P' * inr S * inl (assoc h (2 * n) j)) * E).left.val :=
    hrest _ hlow' hτ'
  rw [← mul_assoc G, hstep]
  show K _ = K (G * (inr (P * S) * inl _ * E)).left.val
  rw [hP, hM, ← hP', map_mul]
  have hs2 : G * (inr P' * inr S * inl (assoc h (2 * n) j)) * E =
      G * (inr P' * inr S) * inl (assoc h (2 * n) j) * E := by simp only [mul_assoc]
  rw [hs2, ← mul_assoc G, ← mul_assoc G]
  simp only [← mul_assoc]
  refine hK.map_drop_dead d (by omega) (x := assoc h (2 * n) j) hE ?_
    ((inl_assoc_mem_high h (i := j) (show 2 * d ≤ j by omega)).2)
  rw [← hτ']
  simp only [mul_right, right_inr, right_inl, one_mul, hEW, mul_assoc]

/-- One minimum, above events that are already laid down. -/
theorem IsClosing.map_cup_event (hK : IsClosing K τ) {i d m : ℕ} (fl : Bool) (hi : i + 2 ≤ m)
    (hfit : 2 * d + m ≤ 2 * n) {G W E : Strands R (2 * n)}
    (hG : G ∈ low R (2 * d + m)) (hW : W ∈ high R (2 * (d + 1)))
    (hE : E ∈ above R (2 * (d + 1))) (hEW : E.right = W.right)
    (hτ : (G * (braidRep h (2 * n) (eventBraid (2 * n) (.cup i fl) d m) * W)).right = τ)
    (hrest : ∀ G' ∈ low R (2 * (d + 1) + (m - 2)), (G' * W).right = τ →
      K (G' * W).left.val = K (G' * E).left.val) :
    K (G * (braidRep h (2 * n) (eventBraid (2 * n) (.cup i fl) d m) * W)).left.val =
      K (G * (eventValue (2 * n) h (.cup i fl) d m * E)).left.val := by
  set j := 2 * d + i with hj
  set S := slidePerm (2 * n) (2 * d) i with hS
  set C := slideFactor h (2 * n) (2 * d) i with hC
  set P' := flipPerm (2 * n) (2 * d) fl with hP'
  have hslide := inl_assoc_mul_slideBraid (N := 2 * n) h (2 * d) i (by omega)
  show K (G * (braidRep h (2 * n) (slideBraid _ (2 * d) i * flipBraid _ (2 * d) fl) *
    W)).left.val = _
  rw [map_mul, mul_assoc (braidRep h _ _), ← mul_assoc G,
    hK.map_flip_bot h (show d + 1 ≤ n by omega)
      (show W ∈ high R (2 * d + 2) from hW) fl ?_]
  swap
  · rw [← hτ]
    simp only [eventBraid, map_mul, mul_assoc]
  have hrep : braidRep h (2 * n) (slideBraid (2 * n) (2 * d) i) *
      (inl (assoc h (2 * n) (2 * d)))⁻¹ =
      (inl (assoc h (2 * n) j))⁻¹ * inl C * inr S := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, hslide]
    simp only [mul_assoc]
    rfl
  have hshape : G * braidRep h (2 * n) (slideBraid (2 * n) (2 * d) i) *
      (inl (assoc h (2 * n) (2 * d)))⁻¹ * (inr P' * W) =
      G * (inl (assoc h (2 * n) j))⁻¹ * inl C * inr S * inr P' * W := by
    rw [mul_assoc G, hrep]
    simp only [mul_assoc]
  rw [hshape]
  have hlow' : G * (inl (assoc h (2 * n) j))⁻¹ * inl C * inr S * inr P' ∈
      low R (2 * (d + 1) + (m - 2)) := by
    rw [show 2 * (d + 1) + (m - 2) = 2 * d + m by omega]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hG
      (Subgroup.inv_mem _ (inl_assoc_mem_low h (by omega))))
      (low_mono (by omega) (inl_slideFactor_mem_low h (2 * d) i)))
      (inr_mem_low fun c hc => slidePerm_fix _ _ (Or.inr (by omega))))
      (inr_mem_low fun c hc => ?_)
    rw [hP']
    cases fl
    · rfl
    · exact sw_fix _ (by omega) (by omega)
  have hτ' : (G * (inl (assoc h (2 * n) j))⁻¹ * inl C * inr S * inr P' * W).right = τ := by
    rw [← hτ]
    simp only [eventBraid, mul_right, right_inr, right_inl, inv_right, inv_one, one_mul,
      map_mul, right_braidRep_flipBraid, right_braidRep_slideBraid, hP', hS, mul_assoc]
  rw [hrest _ hlow' hτ']
  -- the doubled crossings vanish over the last cup
  set a : Fin (2 * n) := ⟨j, by omega⟩
  set b : Fin (2 * n) := ⟨j + 1, by omega⟩
  obtain ⟨⟨y, hy⟩, hy1⟩ := slideFactor_pair h (2 * d) i a b rfl rfl
  set Q := S * P' with hQ
  have hmove : inl C * (inr Q : Strands R (2 * n)) =
      inr Q * inl (pullU R (fun c => some (if Q c = b then a else Q c)) y) := by
    rw [inr_mul_inl, permAut_pullU R, hC, ← hy]
    simp only [Equiv.apply_symm_apply]
  set ea := Plat.even (⟨d, by omega⟩ : Fin n)
  set eb := Plat.odd (⟨d, by omega⟩ : Fin n)
  have hQab : (Q ea = a ∧ Q eb = b) ∨ (Q ea = b ∧ Q eb = a) := by
    have h1 := (slidePerm_apply (N := 2 * n) (2 * d) i (by omega) (c := ea)).1 rfl
    have h2 := (slidePerm_apply (N := 2 * n) (2 * d) i (by omega) (c := eb)).2 rfl
    show (S (P' ea) = a ∧ S (P' eb) = b) ∨ (S (P' ea) = b ∧ S (P' eb) = a)
    rw [hP']
    cases fl
    · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
    · have e1 : sw (2 * n) (2 * d) ea = eb := Fin.ext (by
        simp [sw_apply (show 2 * d + 1 < 2 * n by omega), ea, eb])
      have e2 : sw (2 * n) (2 * d) eb = ea := Fin.ext (by
        simp [sw_apply (show 2 * d + 1 < 2 * n by omega), ea, eb])
      simp only [flipPerm, if_true, e1, e2]
      exact Or.inr ⟨Fin.ext h2, Fin.ext h1⟩
  have hone : pullU R (dropPair ea eb fun c => some (if Q c = b then a else Q c)) y = 1 := by
    have : permAut R (Fin (2 * n)) Q⁻¹ (pullU R (dropPair a b some) C) = 1 := by
      rw [hy1, map_one]
    rw [← this, hC, ← hy, pullU_pullU, permAut_pullU R]
    refine congrArg (fun f => pullU R f y) (funext fun c => ?_)
    show _ = (dropPair a b some (Q c)).bind _
    unfold dropPair
    by_cases hc : c = ea ∨ c = eb
    · rw [if_pos hc, if_pos]
      · rfl
      · rcases hQab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc with rfl | rfl <;> simp [h1, h2]
    · rw [if_neg hc, if_neg]
      · rfl
      · rintro (e | e) <;> rcases hQab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hc (Or.inl (Q.injective (e.trans h1.symm)))
        · exact hc (Or.inr (Q.injective (e.trans h2.symm)))
        · exact hc (Or.inr (Q.injective (e.trans h2.symm)))
        · exact hc (Or.inl (Q.injective (e.trans h1.symm)))
  have hτE : (G * (inl (assoc h (2 * n) j))⁻¹ * inr Q * E).right = τ := by
    rw [← hτ']
    simp only [mul_right, right_inr, right_inl, inv_right, inv_one, one_mul, hQ, hEW,
      mul_assoc]
  have hQ2 : (inr S * inr P' : Strands R (2 * n)) = inr Q := (map_mul inr S P').symm
  rw [mul_assoc _ (inr S) (inr P'), hQ2, mul_assoc (G * _) (inl C), hmove,
    ← mul_assoc (G * _) (inr Q)]
  rw [hK.map_death ⟨d, by omega⟩ hE hτE (fun c => some (if Q c = b then a else Q c))
    (by rcases hQab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [ea, eb] at h1 h2 ⊢ <;> simp [h1, h2])
    y hone]
  show K _ = K (G * (inl _ * inr Q * E)).left.val
  rw [mul_assoc (inl _) (inr Q), ← mul_assoc G (inl _), mul_assoc (G * _) (inr Q), ← map_inv]
  refine hK.map_drop_dead d (by omega) ?_ ?_ ?_
  · refine Subgroup.mul_mem _ (inr_mem_above fun c hc => ?_) (above_anti ?_ hE)
    · show S (P' c) = c
      have : P' c = c := by
        rw [hP']
        cases fl
        · rfl
        · exact sw_fix _ (by omega) (by omega)
      rw [this]
      exact slidePerm_fix _ _ (Or.inl hc)
    · show 2 * d ≤ 2 * (d + 1)
      omega
  · rw [← hτE]
    simp only [mul_right, right_inr, right_inl, inv_right, inv_one, one_mul, mul_assoc]
  · exact Subgroup.inv_mem _ ((inl_assoc_mem_high h (i := j) (show 2 * d ≤ j by omega)).2)

/-- **A sliced diagram is a plat.**  Under a map that closes the plat, the image of the braid of
a valid list of events agrees with the value of the events. -/
theorem map_eventsBraid (hK : IsClosing K τ) (l : List Event) :
    ∀ (d m : ℕ), Valid n l d m → ∀ G : Strands R (2 * n), G ∈ low R (2 * d + m) →
      (G * braidRep h (2 * n) (eventsBraid (2 * n) l d m)).right = τ →
      K (G * braidRep h (2 * n) (eventsBraid (2 * n) l d m)).left.val =
        K (G * eventsValue (2 * n) h l d m).left.val := by
  induction l with
  | nil => intro d m _ G _ _; simp [eventsBraid, eventsValue]
  | cons e l ih =>
    intro d m hl G hG hτ
    obtain ⟨hm, hfit⟩ := hl.facts
    simp only [eventsBraid, eventsValue, map_mul] at hτ ⊢
    cases e with
    | cross i b =>
      exact hK.map_cross h b hl.1 hfit hG (eventsValue_mem_above h l _ _)
        (right_eventsValue h l _ _) hτ (ih d m hl.2.2)
    | cap i fl =>
      exact hK.map_cap_event h fl hl.1 hm hl.2.1 hG (eventsValue_mem_above h l _ _)
        (right_eventsValue h l _ _) hτ (ih d (m + 2) hl.2.2)
    | cup i fl =>
      exact hK.map_cup_event h fl hl.1 hfit hG (eventsBraid_mem_high h l _ _)
        (eventsValue_mem_above h l _ _) (right_eventsValue h l _ _) hτ
        (ih (d + 1) (m - 2) hl.2.2)

end Main

end SlicedPlat

end StrandChord
