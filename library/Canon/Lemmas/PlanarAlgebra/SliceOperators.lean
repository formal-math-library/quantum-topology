import Canon.Lemmas.PlanarAlgebra.FullTurn
import Canon.Lemmas.PlanarAlgebra.AddStrand

/-!
# Operators of the slices of a tangle

A tangle in generic position is a list of slices, each a cup, a cap or a labelled box at a
horizontal position; here a slice is the raw pair of its position and its kind.  Once every
label of a `k`-box is given a matrix indexed by the colourings of `k` points, each slice acts
on the free module of words, and a list of slices acts by the composite, the top slice last.
This file shows that the operator of a list is unchanged by the three isotopy moves: the
removal of a zigzag, the exchange of heights of two distant slices, and the full turn of a box.
-/

namespace PlanarAlgebraB.WordCalc

universe u

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ → Type u}

/-- The number of end points on the upper side of a slice of the given kind: two for a cup
(`Sum.inl false`), none for a cap (`Sum.inl true`), `k` for a `k`-box. -/
def kindTop : Bool ⊕ Sigma L → ℕ
  | Sum.inl false => 2
  | Sum.inl true => 0
  | Sum.inr x => x.1

/-- The number of end points on the lower side of a slice of the given kind. -/
def kindBot : Bool ⊕ Sigma L → ℕ
  | Sum.inl false => 0
  | Sum.inl true => 2
  | Sum.inr x => x.1

/-- The operator of a kind of slice, from words on its lower end points to words on its upper
end points: a cup inserts a pair of equal letters, a cap contracts two letters, and a box
applies the matrix of its label. -/
noncomputable def kindOp (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) :
    Bool ⊕ Sigma L → (W K I →ₗ[K] W K I)
  | Sum.inl false => cupOp
  | Sum.inl true => capOp
  | Sum.inr x => matOp (τ x.1 x.2)

/-- The operator of a kind of slice sends words on its lower end points to combinations of words
on its upper end points. -/
theorem mapsDeg_kindOp (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) (t : Bool ⊕ Sigma L) :
    MapsDeg (kindOp τ t) (kindBot t) (kindTop t) := by
  rcases t with (_ | _) | x
  · exact mapsDeg_cupOp
  · exact mapsDeg_capOp
  · exact mapsDeg_matOp _

/-- The operator of a slice: that of its kind, applied after the letters on its left. -/
noncomputable def sliceOp (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)
    (g : ℕ × (Bool ⊕ Sigma L)) : W K I →ₗ[K] W K I :=
  locAt g.1 (kindBot g.2) (kindOp τ g.2)

/-- The operator of a list of slices read from the top: the composite of the operators of its
slices, the last slice acting first. -/
noncomputable def wordOp (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) :
    List (ℕ × (Bool ⊕ Sigma L)) → (W K I →ₗ[K] W K I)
  | [] => LinearMap.id
  | g :: w => sliceOp τ g ∘ₗ wordOp τ w

section

variable (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)

/-- The operator of a cup with `i` strings on its left inserts a pair of equal letters after the
first `i` letters. -/
theorem sliceOp_cup (i : ℕ) : sliceOp τ (i, Sum.inl false) = locAt i 0 cupOp := rfl

/-- The operator of a cap with `i` strings on its left contracts the two letters that follow the
first `i` letters. -/
theorem sliceOp_cap (i : ℕ) : sliceOp τ (i, Sum.inl true) = locAt i 2 capOp := rfl

/-- The operator of a box with `i` strings on its left applies the matrix of its label to the
`k` letters that follow the first `i` letters. -/
theorem sliceOp_box (i : ℕ) {k : ℕ} (x : L k) :
    sliceOp τ (i, Sum.inr ⟨k, x⟩) = locAt i k (matOp (τ k x)) := rfl

/-- The operator of the empty list of slices is the identity. -/
theorem wordOp_nil : wordOp τ [] = LinearMap.id := rfl

/-- The operator of a list of slices is the operator of its first slice after the operator of
the remaining slices. -/
theorem wordOp_cons (g : ℕ × (Bool ⊕ Sigma L)) (w : List (ℕ × (Bool ⊕ Sigma L))) :
    wordOp τ (g :: w) = sliceOp τ g ∘ₗ wordOp τ w := rfl

/-- The operator of a concatenation of two lists of slices is the composite of their operators,
the second list acting first. -/
theorem wordOp_append (u v : List (ℕ × (Bool ⊕ Sigma L))) :
    wordOp τ (u ++ v) = wordOp τ u ∘ₗ wordOp τ v := by
  induction u with
  | nil => rfl
  | cons g u ih => rw [List.cons_append, wordOp_cons, wordOp_cons, ih, LinearMap.comp_assoc]

/-- `Wf a w b`: read from the top, each slice of `w` has its upper end points among the
current ones, starting from `a` end points and ending with `b`.  Shadings play no part. -/
def Wf : ℕ → List (ℕ × (Bool ⊕ Sigma L)) → ℕ → Prop
  | a, [], b => a = b
  | a, g :: w, b => g.1 + kindTop g.2 ≤ a ∧ Wf (a - kindTop g.2 + kindBot g.2) w b

/-- A concatenation `u ++ v` that fits from `a` end points to `b` splits: `u` fits from `a` to
some `c` and `v` from `c` to `b`. -/
theorem Wf.split {a b : ℕ} {u v : List (ℕ × (Bool ⊕ Sigma L))} (h : Wf a (u ++ v) b) :
    ∃ c, Wf a u c ∧ Wf c v b := by
  induction u generalizing a with
  | nil => exact ⟨a, rfl, h⟩
  | cons g u ih =>
    obtain ⟨c, hc, hv⟩ := ih h.2
    exact ⟨c, ⟨h.1, hc⟩, hv⟩

/-- The operator of a slice whose upper end points are among `a` points sends the words on the
points below the slice to combinations of words of length `a`. -/
theorem mapsDeg_sliceOp (g : ℕ × (Bool ⊕ Sigma L)) {a : ℕ} (h : g.1 + kindTop g.2 ≤ a) :
    MapsDeg (sliceOp τ g) (a - kindTop g.2 + kindBot g.2) a := by
  obtain ⟨r, rfl⟩ : ∃ r, a = g.1 + kindTop g.2 + r := ⟨a - (g.1 + kindTop g.2), by omega⟩
  have e : g.1 + kindTop g.2 + r - kindTop g.2 + kindBot g.2 = g.1 + kindBot g.2 + r := by
    omega
  rw [e]
  exact (mapsDeg_kindOp τ g.2).locAt g.1 r

/-- The operator of a well-formed list sends words on the bottom end points to combinations of
words on the top end points. -/
theorem Wf.mapsDeg {a b : ℕ} {w : List (ℕ × (Bool ⊕ Sigma L))} (h : Wf a w b) :
    MapsDeg (wordOp τ w) b a := by
  induction w generalizing a with
  | nil => cases h; exact MapsDeg.id _
  | cons g w ih => exact (mapsDeg_sliceOp τ g h.1).comp (ih h.2)

/-- The first zigzag does nothing, on words that reach past its position. -/
theorem wordOp_snake_left (i : ℕ) {e : ℕ} (he : i + 1 ≤ e) {x : W K I} (hx : x ∈ Deg K I e) :
    wordOp τ [(i, Sum.inl true), (i + 1, Sum.inl false)] x = x := by
  rw [wordOp_cons, wordOp_cons, wordOp_nil, LinearMap.comp_id, LinearMap.comp_apply, sliceOp_cap,
    sliceOp_cup]
  exact snake_left i he hx

/-- The second zigzag does nothing, on words that reach past its position. -/
theorem wordOp_snake_right (i : ℕ) {e : ℕ} (he : i + 1 ≤ e) {x : W K I} (hx : x ∈ Deg K I e) :
    wordOp τ [(i + 1, Sum.inl true), (i, Sum.inl false)] x = x := by
  rw [wordOp_cons, wordOp_cons, wordOp_nil, LinearMap.comp_id, LinearMap.comp_apply, sliceOp_cap,
    sliceOp_cup]
  exact snake_right i he hx

/-- Height exchange: a slice and a slice to the right of it act in either order. -/
theorem wordOp_exchange (g : ℕ × (Bool ⊕ Sigma L)) (t : Bool ⊕ Sigma L) (d : ℕ) :
    wordOp τ [g, (g.1 + kindBot g.2 + d, t)] = wordOp τ [(g.1 + kindTop g.2 + d, t), g] := by
  simp only [wordOp_cons, wordOp_nil, LinearMap.comp_id]
  exact locAt_interchange (mapsDeg_kindOp τ g.2) (kindOp τ t) (kindBot t) g.1 d

/-- Removing the first zigzag inside a well-formed list does not change its operator on the
words on the bottom end points. -/
theorem wordOp_snake_left_mid {a b : ℕ} (u v : List (ℕ × (Bool ⊕ Sigma L))) (i : ℕ)
    (h : Wf a (u ++ [(i, Sum.inl true), (i + 1, Sum.inl false)] ++ v) b) {x : W K I}
    (hx : x ∈ Deg K I b) :
    wordOp τ (u ++ [(i, Sum.inl true), (i + 1, Sum.inl false)] ++ v) x =
      wordOp τ (u ++ [] ++ v) x := by
  obtain ⟨d, h1, hv⟩ := h.split
  obtain ⟨c, -, hl⟩ := h1.split
  have hd : i + 1 ≤ d := by
    obtain ⟨h2, h3, h4⟩ := hl
    simp only [kindTop, kindBot] at h2 h3 h4
    change _ = d at h4
    omega
  rw [wordOp_append, wordOp_append, wordOp_append, wordOp_append, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    wordOp_snake_left τ i hd ((hv.mapsDeg τ).map_mem hx), wordOp_nil, LinearMap.id_apply]

/-- Removing the second zigzag inside a well-formed list does not change its operator on the
words on the bottom end points. -/
theorem wordOp_snake_right_mid {a b : ℕ} (u v : List (ℕ × (Bool ⊕ Sigma L))) (i : ℕ)
    (h : Wf a (u ++ [(i + 1, Sum.inl true), (i, Sum.inl false)] ++ v) b) {x : W K I}
    (hx : x ∈ Deg K I b) :
    wordOp τ (u ++ [(i + 1, Sum.inl true), (i, Sum.inl false)] ++ v) x =
      wordOp τ (u ++ [] ++ v) x := by
  obtain ⟨d, h1, hv⟩ := h.split
  obtain ⟨c, -, hl⟩ := h1.split
  have hd : i + 1 ≤ d := by
    obtain ⟨h2, h3, h4⟩ := hl
    simp only [kindTop, kindBot] at h2 h3 h4
    change _ = d at h4
    omega
  rw [wordOp_append, wordOp_append, wordOp_append, wordOp_append, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    wordOp_snake_right τ i hd ((hv.mapsDeg τ).map_mem hx), wordOp_nil, LinearMap.id_apply]

/-- A height exchange inside a list does not change its operator. -/
theorem wordOp_exchange_mid (u v : List (ℕ × (Bool ⊕ Sigma L))) (g : ℕ × (Bool ⊕ Sigma L))
    (t : Bool ⊕ Sigma L) (d : ℕ) :
    wordOp τ (u ++ [g, (g.1 + kindBot g.2 + d, t)] ++ v) =
      wordOp τ (u ++ [(g.1 + kindTop g.2 + d, t), g] ++ v) := by
  rw [wordOp_append, wordOp_append, wordOp_append, wordOp_append, wordOp_exchange]

/-- Caps at the positions `i`, `i + 1`, …, read from the top, are nested caps. -/
theorem wordOp_caps (i m : ℕ) :
    wordOp τ ((List.range m).map fun t => ((i + t, Sum.inl true) : ℕ × (Bool ⊕ Sigma L))) =
      caps i m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, wordOp_append, ih, List.map_singleton, wordOp_cons,
      wordOp_nil, LinearMap.comp_id, sliceOp_cap]
    rfl

/-- Cups at the positions …, `j + 1`, `j`, read from the top, are nested cups. -/
theorem wordOp_cups (j m : ℕ) :
    wordOp τ ((List.range m).reverse.map fun t =>
      ((j + t, Sum.inl false) : ℕ × (Bool ⊕ Sigma L))) = cups j m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, wordOp_cons, ih, sliceOp_cup]
    rfl

/-- The full turn of a box: the box alone and the box with all its strings led once around it
have the same operator. -/
theorem wordOp_rotation (i : ℕ) {k : ℕ} (x : L k) :
    wordOp τ [(i, Sum.inr ⟨k, x⟩)] =
      wordOp τ ((List.range (k + k)).map (fun t => (i + t, Sum.inl true)) ++
        (i + (k + k), Sum.inr ⟨k, x⟩) ::
          (List.range (k + k)).reverse.map fun t => (i + k + t, Sum.inl false)) := by
  conv_rhs => rw [wordOp_append, wordOp_cons, wordOp_caps, wordOp_cups]
  rw [wordOp_cons, wordOp_nil, LinearMap.comp_id, sliceOp_box, sliceOp_box,
    fullTurn i k (mapsDeg_matOp _)]

/-- A full turn of a box inside a list does not change its operator. -/
theorem wordOp_rotation_mid (u v : List (ℕ × (Bool ⊕ Sigma L))) (i : ℕ) {k : ℕ} (x : L k) :
    wordOp τ (u ++ [(i, Sum.inr ⟨k, x⟩)] ++ v) =
      wordOp τ (u ++ ((List.range (k + k)).map (fun t => (i + t, Sum.inl true)) ++
        (i + (k + k), Sum.inr ⟨k, x⟩) ::
          (List.range (k + k)).reverse.map fun t => (i + k + t, Sum.inl false)) ++ v) := by
  rw [wordOp_append, wordOp_append, wordOp_append τ (u ++ _), wordOp_append τ u,
    ← wordOp_rotation]

/-- The full turn of a box in the other direction: on the words that reach past the box, the
box alone and the box with all its strings led once around it the other way have the same
operator. -/
theorem wordOp_rotation' (i : ℕ) {k : ℕ} (x : L k) {e : ℕ} (he : i + k ≤ e) {y : W K I}
    (hy : y ∈ Deg K I e) :
    wordOp τ [(i, Sum.inr ⟨k, x⟩)] y =
      wordOp τ ((List.range (k + k)).map (fun t => (i + k + t, Sum.inl true)) ++
        (i + (k + k), Sum.inr ⟨k, x⟩) ::
          (List.range (k + k)).reverse.map fun t => (i + t, Sum.inl false)) y := by
  conv_rhs => rw [wordOp_append, wordOp_cons, wordOp_caps, wordOp_cups]
  rw [wordOp_cons, wordOp_nil, LinearMap.comp_id, sliceOp_box, sliceOp_box,
    LinearMap.comp_apply, LinearMap.comp_apply, fullTurn' i k (mapsDeg_matOp _) he hy]

/-- A full turn of a box in the other direction inside a well-formed list does not change its
operator on the words on the bottom end points. -/
theorem wordOp_rotation'_mid {a b : ℕ} (u v : List (ℕ × (Bool ⊕ Sigma L))) (i : ℕ) {k : ℕ}
    (x : L k) (h : Wf a (u ++ [(i, Sum.inr ⟨k, x⟩)] ++ v) b) {y : W K I}
    (hy : y ∈ Deg K I b) :
    wordOp τ (u ++ [(i, Sum.inr ⟨k, x⟩)] ++ v) y =
      wordOp τ (u ++ ((List.range (k + k)).map (fun t => (i + k + t, Sum.inl true)) ++
        (i + (k + k), Sum.inr ⟨k, x⟩) ::
          (List.range (k + k)).reverse.map fun t => (i + t, Sum.inl false)) ++ v) y := by
  obtain ⟨d, h1, hv⟩ := h.split
  obtain ⟨c, -, hl⟩ := h1.split
  have hd : i + k ≤ d := by
    obtain ⟨h2, h3⟩ := hl
    simp only [kindTop, kindBot] at h2 h3
    change _ = d at h3
    omega
  rw [wordOp_append, wordOp_append, wordOp_append τ (u ++ _), wordOp_append τ u,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    wordOp_rotation' τ i x hd ((hv.mapsDeg τ).map_mem hy)]

/-- A cap contracts the two letters that follow the first `i`: equal letters disappear, unequal
letters give zero. -/
theorem sliceOp_cap_wd {i : ℕ} {u : List I} (hu : u.length = i) (c d : I) (t : List I) :
    sliceOp τ (i, Sum.inl true) (wd (u ++ [c, d] ++ t)) = if c = d then wd (u ++ t) else 0 := by
  rw [sliceOp_cap, wd_append, wd_append, locAt_wd_mul i 2 capOp u [c, d] t hu rfl,
    capOp_wd_pair]
  split_ifs <;> simp [wd_append]

/-- A cup inserts a pair of equal letters after the first `i`, summed over the letter. -/
theorem sliceOp_cup_wd {i : ℕ} {u : List I} (hu : u.length = i) (t : List I) :
    sliceOp τ (i, Sum.inl false) (wd (u ++ t)) = ∑ e : I, wd (u ++ [e, e] ++ t) := by
  have h : (wd (u ++ t) : W K I) = wd u * wd [] * wd t := by simp [wd_append, wd_nil]
  rw [sliceOp_cup, h, locAt_wd_mul i 0 cupOp u [] t hu rfl, wd_nil, cupOp_one, pairElt,
    Finset.mul_sum, Finset.sum_mul]
  simp only [wd_append]

/-- A box applies the matrix of its label to the `k` letters that follow the first `i`. -/
theorem sliceOp_box_wd {i : ℕ} {u : List I} (hu : u.length = i) {k : ℕ} (x : L k)
    (β : Fin k → I) (t : List I) :
    sliceOp τ (i, Sum.inr ⟨k, x⟩) (wd (u ++ List.ofFn β ++ t)) =
      ∑ α : Fin k → I, τ k x α β • wd (u ++ List.ofFn α ++ t) := by
  rw [sliceOp_box, wd_append, wd_append, locAt_wd_mul i k _ u (List.ofFn β) t hu (by simp),
    matOp_wd_ofFn, Finset.mul_sum, Finset.sum_mul]
  simp only [wd_append, mul_smul_comm, smul_mul_assoc]

/-- A closed loop multiplies by the number of colours. -/
theorem wordOp_loop (i : ℕ) {e : ℕ} (he : i ≤ e) {x : W K I} (hx : x ∈ Deg K I e) :
    wordOp τ [(i, Sum.inl true), (i, Sum.inl false)] x = (Fintype.card I : K) • x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨u, v, t, hu, hv, rfl⟩ := exists_split i 0 w (by omega)
    obtain rfl : v = [] := List.length_eq_zero_iff.mp hv
    rw [List.append_nil, wordOp_cons, wordOp_cons, wordOp_nil, LinearMap.comp_id,
      LinearMap.comp_apply, sliceOp_cup_wd τ hu, map_sum]
    simp only [sliceOp_cap_wd τ hu, if_true, Finset.sum_const, Finset.card_univ]
    rw [Nat.cast_smul_eq_nsmul]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, smul_add]
  | smul c y _ hy => rw [map_smul, hy, smul_comm]

/-- The operator of a well-formed list acts on the first letters only: a factor on the right of
a word on the bottom end points passes through. -/
theorem wordOp_mul_right {a b : ℕ} {w : List (ℕ × (Bool ⊕ Sigma L))} (h : Wf a w b) {x : W K I}
    (hx : x ∈ Deg K I b) (T : W K I) : wordOp τ w (x * T) = wordOp τ w x * T := by
  induction w generalizing a with
  | nil => rfl
  | cons g w ih =>
    rw [wordOp_cons, LinearMap.comp_apply, LinearMap.comp_apply, ih h.2]
    exact locAt_mul_right g.1 (kindBot g.2) (kindOp τ g.2) (by have := h.1; omega)
      ((h.2.mapsDeg τ).map_mem hx) T

/-- Moving every slice of a list to the right by the length of a word makes its operator act
after that word. -/
theorem wordOp_map_shift (u : List I) (w : List (ℕ × (Bool ⊕ Sigma L))) (x : W K I) :
    wordOp τ (w.map fun g => (u.length + g.1, g.2)) (wd u * x) = wd u * wordOp τ w x := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons, wordOp_cons, wordOp_cons, LinearMap.comp_apply, LinearMap.comp_apply, ih]
    exact locAt_wd_mul_left g.1 (kindBot g.2) (kindOp τ g.2) u _

/-- The operator of a well-formed list moved `i` strings to the right is that of the list,
applied after the first `i` letters. -/
theorem wordOp_map_shift_mul {j j' : ℕ} {w : List (ℕ × (Bool ⊕ Sigma L))} (h : Wf j' w j)
    {u : List I} {i : ℕ} (hu : u.length = i) {x : W K I} (hx : x ∈ Deg K I j) (T : W K I) :
    wordOp τ (w.map fun g => (i + g.1, g.2)) (wd u * x * T) = wd u * wordOp τ w x * T := by
  subst hu
  rw [mul_assoc, wordOp_map_shift, wordOp_mul_right τ h hx, mul_assoc]

/-- The operator of a well-formed list moved `i` strings to the right is the operator of the
list, applied locally after the first `i` letters. -/
theorem wordOp_map_shift_eq_locAt {j j' : ℕ} {w : List (ℕ × (Bool ⊕ Sigma L))} (h : Wf j' w j)
    (i : ℕ) {e : ℕ} (he : i + j ≤ e) {y : W K I} (hy : y ∈ Deg K I e) :
    wordOp τ (w.map fun g => (i + g.1, g.2)) y = locAt i j (wordOp τ w) y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨u, v, t, hu, hv, rfl⟩ := exists_split i j z (by omega)
    rw [wd_append, wd_append, wordOp_map_shift_mul τ h hu (wd_mem_Deg' hv),
      locAt_wd_mul i j _ u v t hu hv]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul c y _ hy => rw [map_smul, map_smul, hy]

/-- A box whose matrix is the matrix of the operator of a well-formed list acts as that list
moved to the place of the box. -/
theorem locAt_matOp_toMat_wordOp {j : ℕ} {w : List (ℕ × (Bool ⊕ Sigma L))} (h : Wf j w j)
    (i : ℕ) : locAt i j (matOp (toMat j j (wordOp τ w))) = locAt i j (wordOp τ w) :=
  locAt_congr i j fun _ hv => matOp_toMat (h.mapsDeg τ) (wd_mem_Deg' hv)

/-- The matrix of the operator of a list, between colourings of the bottom and of the top end
points, is multiplicative for concatenation. -/
theorem toMat_wordOp_append (a : ℕ) {b c : ℕ} (u : List (ℕ × (Bool ⊕ Sigma L)))
    {v : List (ℕ × (Bool ⊕ Sigma L))} (hv : Wf b v c) :
    toMat a c (wordOp τ (u ++ v)) = toMat a b (wordOp τ u) * toMat b c (wordOp τ v) := by
  rw [wordOp_append, toMat_comp a (wordOp τ u) (hv.mapsDeg τ)]

/-- The matrix of the operator of a well-formed list, read with one more end point on the
right of both edges, is its matrix extended by a string. -/
theorem toMat_wordOp_succ {a b : ℕ} {w : List (ℕ × (Bool ⊕ Sigma L))} (h : Wf a w b) :
    toMat (a + 1) (b + 1) (wordOp τ w) = addStrandMat (toMat a b (wordOp τ w)) :=
  toMat_succ (h.mapsDeg τ) fun _ hx _ => wordOp_mul_right τ h hx _

end

end PlanarAlgebraB.WordCalc
