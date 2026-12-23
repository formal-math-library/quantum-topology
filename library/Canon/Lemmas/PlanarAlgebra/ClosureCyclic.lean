/-
The closure of tangles is cyclic.
-/
import Canon.PlanarAlgebra.Star
import Canon.Lemmas.PlanarAlgebra.Moves
import Canon.Lemmas.PlanarAlgebra.WordMoves
import Canon.Lemmas.PlanarAlgebra.AnnularOps
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom

/-!
# The closure of tangles is cyclic

Closing all the strings of a product of two tangles around the right does not depend on the
order of the factors: `TangleB.closure a (X.comp Y) = TangleB.closure b (Y.comp X)`.  One slice
after the other is led around the closing strings: a cap or a cup by zigzag moves and height
exchanges, a box by one full turn.
-/

universe u v w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-- Nested caps at the far left, the outermost first: the caps that close `n` strings. -/
def nestCaps (n : ℕ) : List (Slice L) :=
  (List.range n).map Slice.cap

/-- Nested cups at the far left, the innermost first: the cups that close `n` strings. -/
def nestCups (n : ℕ) : List (Slice L) :=
  (List.range n).reverse.map Slice.cup

/-- One more nested cap is innermost and comes last. -/
theorem nestCaps_succ (n : ℕ) :
    (nestCaps (n + 1) : List (Slice L)) = nestCaps n ++ [Slice.cap n] := by
  simp [nestCaps, List.range_succ]

/-- One more nested cup is innermost and comes first. -/
theorem nestCups_succ (n : ℕ) :
    (nestCups (n + 1) : List (Slice L)) = Slice.cup n :: nestCups n := by
  simp [nestCups, List.range_succ]

/-- Moving a list of slices twice is moving it once. -/
theorem map_shift_map_shift (i j : ℕ) (w : List (Slice L)) :
    (w.map (Slice.shift i)).map (Slice.shift j) = w.map (Slice.shift (j + i)) := by
  rw [List.map_map]
  exact List.map_congr_left fun g _ => Slice.shift_shift j i g

/-- Nested caps: the outer ones, then the inner ones between their legs. -/
theorem nestCaps_add (m n : ℕ) :
    (nestCaps (m + n) : List (Slice L)) = nestCaps m ++ (nestCaps n).map (Slice.shift m) := by
  induction n with
  | zero => simp [nestCaps]
  | succ n ih =>
    rw [← Nat.add_assoc, nestCaps_succ, ih, nestCaps_succ, List.map_append, List.append_assoc]
    rfl

/-- Nested cups: the inner ones, then the outer ones. -/
theorem nestCups_add (m n : ℕ) :
    (nestCups (m + n) : List (Slice L)) = (nestCups n).map (Slice.shift m) ++ nestCups m := by
  induction n with
  | zero => simp [nestCups]
  | succ n ih =>
    rw [← Nat.add_assoc, nestCups_succ, ih, nestCups_succ, List.map_cons, List.cons_append]
    rfl

/-- One more nested cap is outermost and comes first. -/
theorem nestCaps_succ' (n : ℕ) :
    (nestCaps (n + 1) : List (Slice L)) = Slice.cap 0 :: (nestCaps n).map (Slice.shift 1) := by
  rw [Nat.add_comm, nestCaps_add]
  rfl

/-- Nested caps fit below any row. -/
theorem valid_nestCaps (s : Bool) (c n : ℕ) : Valid (L := L) s c (nestCaps n) (c + (n + n)) :=
  valid_caps s c n

/-- Nested cups fit below a row with enough end points. -/
theorem valid_nestCups (s : Bool) (c n : ℕ) : Valid (L := L) s (c + (n + n)) (nestCups n) c :=
  valid_cups s c n

/-- A list of slices that fits between `a` and `b` end points fits between equal numbers. -/
theorem Valid.cast {s : Bool} {a b a' b' : ℕ} {w : List (Slice L)} (h : Valid s a w b)
    (ea : a = a') (eb : b = b') : Valid s a' w b' :=
  ea ▸ eb ▸ h

/-- A block of slices and a list of slices on its right exchange heights: the block moves below
the list. -/
theorem IsotopicB.interchange {s s' : Bool} {a b a' b' : ℕ} (t : List (Slice L))
    (ht : Valid s' a' t b') (r : List (Slice L)) (i j j' : ℕ) (hj : j = i + b')
    (hj' : j' = i + a') (u v : List (Slice L))
    (hw : Valid s a (u ++ (t.map (Slice.shift i) ++ r.map (Slice.shift j)) ++ v) b) :
    IsotopicB s a b (u ++ (t.map (Slice.shift i) ++ r.map (Slice.shift j)) ++ v)
      (u ++ (r.map (Slice.shift j') ++ t.map (Slice.shift i)) ++ v) := by
  subst hj hj'
  induction r generalizing u with
  | nil =>
    simp only [List.map_nil, List.append_nil, List.nil_append]
    exact IsotopicB.refl _ _ _ _
  | cons ρ r ih =>
    rcases ρ with ⟨q, κ⟩
    have e₁ : u ++ (t.map (Slice.shift i) ++ ((q, κ) :: r).map (Slice.shift (i + b'))) ++ v
        = u ++ (t.map (Slice.shift i) ++ [(i + b' + q, κ)]) ++
          (r.map (Slice.shift (i + b')) ++ v) := by
      simp [Slice.shift]
    rw [e₁] at hw ⊢
    have h₁ := IsotopicB.block_up t i q κ ht u (r.map (Slice.shift (i + b')) ++ v) hw
    have hw₁ := (IsotopicB.valid_iff h₁).1 hw
    have e₂ : u ++ ((i + a' + q, κ) :: t.map (Slice.shift i)) ++
        (r.map (Slice.shift (i + b')) ++ v)
        = (u ++ [(i + a' + q, κ)]) ++ (t.map (Slice.shift i) ++ r.map (Slice.shift (i + b'))) ++
          v := by
      simp
    rw [e₂] at h₁ hw₁
    have h₂ := ih (u ++ [(i + a' + q, κ)]) hw₁
    have e₃ : (u ++ [(i + a' + q, κ)]) ++ (r.map (Slice.shift (i + a')) ++ t.map (Slice.shift i))
        ++ v = u ++ (((q, κ) :: r).map (Slice.shift (i + a')) ++ t.map (Slice.shift i)) ++ v := by
      simp [Slice.shift]
    rw [e₃] at h₂
    exact h₁.trans h₂

/-- Shifted nested caps, the outermost split off. -/
theorem map_shift_nestCaps_succ (i m : ℕ) :
    ((nestCaps (m + 1)).map (Slice.shift i) : List (Slice L)) =
      Slice.cap i :: (nestCaps m).map (Slice.shift (i + 1)) := by
  rw [nestCaps_succ', List.map_cons, map_shift_map_shift]
  rfl

/-- Shifted nested cups, the innermost split off. -/
theorem map_shift_nestCups_succ (j m : ℕ) :
    ((nestCups (m + 1)).map (Slice.shift j) : List (Slice L)) =
      Slice.cup (j + m) :: (nestCups m).map (Slice.shift j) := by
  rw [nestCups_succ, List.map_cons]
  rfl

/-- The zigzag of `m` parallel strings: nested caps whose right legs are joined by nested cups
to the strings on their right may be removed. -/
theorem IsotopicB.zigzag {s : Bool} {a b : ℕ} (m i j : ℕ) (hj : j = i + m) (u v : List (Slice L))
    (hw : Valid s a (u ++ ((nestCaps m).map (Slice.shift i) ++
      (nestCups m).map (Slice.shift j)) ++ v) b) :
    IsotopicB s a b (u ++ ((nestCaps m).map (Slice.shift i) ++
      (nestCups m).map (Slice.shift j)) ++ v) (u ++ v) := by
  subst hj
  induction m generalizing i with
  | zero =>
    have e : u ++ ((nestCaps 0).map (Slice.shift i) ++
        (nestCups 0).map (Slice.shift (i + 0))) ++ v = u ++ v := by
      simp [nestCaps, nestCups]
    rw [e]
    exact IsotopicB.refl _ _ _ _
  | succ m ih =>
    have e₁ : u ++ ((nestCaps (m + 1)).map (Slice.shift i) ++
        (nestCups (m + 1)).map (Slice.shift (i + (m + 1)))) ++ v =
        (u ++ [Slice.cap i]) ++ ((nestCaps m).map (Slice.shift (i + 1)) ++
          [(i + 1 + (0 + (m + m)) + 0, Sum.inl false)]) ++
          ((nestCups m).map (Slice.shift (i + 1 + m)) ++ v) := by
      rw [map_shift_nestCaps_succ, map_shift_nestCups_succ]
      have e' : i + (m + 1) = i + 1 + m := by omega
      rw [e']
      simp [Slice.cup]
      omega
    rw [e₁] at hw ⊢
    have h₁ := IsotopicB.block_up (nestCaps m) (i + 1) 0 (Sum.inl false)
      (valid_nestCaps (shade s (i + 1)) 0 m) (u ++ [Slice.cap i])
      ((nestCups m).map (Slice.shift (i + 1 + m)) ++ v) hw
    have hw₁ := (IsotopicB.valid_iff h₁).1 hw
    have e₂ : (u ++ [Slice.cap i]) ++ ((i + 1 + 0 + 0, Sum.inl false) ::
        (nestCaps m).map (Slice.shift (i + 1))) ++
          ((nestCups m).map (Slice.shift (i + 1 + m)) ++ v) =
        u ++ [Slice.cap i, Slice.cup (i + 1)] ++ ((nestCaps m).map (Slice.shift (i + 1)) ++
          (nestCups m).map (Slice.shift (i + 1 + m)) ++ v) := by
      simp [Slice.cup]
    rw [e₂] at h₁ hw₁
    have h₂ := IsotopicB.of_snake ⟨i, Or.inl rfl⟩ hw₁
    have hw₂ := (IsotopicB.valid_iff h₂).1 hw₁
    have e₃ : u ++ ((nestCaps m).map (Slice.shift (i + 1)) ++
        (nestCups m).map (Slice.shift (i + 1 + m)) ++ v) =
        u ++ ((nestCaps m).map (Slice.shift (i + 1)) ++
          (nestCups m).map (Slice.shift (i + 1 + m))) ++ v := by
      simp
    rw [e₃] at h₂ hw₂
    exact h₁.trans (h₂.trans (ih (i + 1) hw₂))

/-- The shading is the same two blocks of `k` strings further. -/
theorem shade_add_double (s : Bool) (n k : ℕ) : shade s (n + (k + k)) = shade s n := by
  rw [← Nat.add_assoc, shade_add, shade_add, shade_shade]

/-- A box that has made a full turn fits where the box fits. -/
theorem valid_fullTurn {s : Bool} {c c' k : ℕ} (x : L k) (i : ℕ)
    (hl : Valid s c [Slice.box i x] c') :
    Valid s c ((nestCaps (k + k)).map (Slice.shift (i + k)) ++
      Slice.box (i + (k + k)) x :: (nestCups (k + k)).map (Slice.shift i)) c' := by
  have h' : (i + k ≤ c ∧ shade s i = false) ∧ c - k + k = c' := hl
  obtain ⟨⟨hik, hs⟩, rfl⟩ := h'
  obtain ⟨r, rfl⟩ : ∃ r, c = i + k + r := ⟨c - (i + k), by omega⟩
  have h₁ : Valid (L := L) s (i + k + 0 + r) ((nestCaps (k + k)).map (Slice.shift (i + k)))
      (i + k + (0 + (k + k + (k + k))) + r) :=
    (valid_nestCaps (shade s (i + k)) 0 (k + k)).shift r
  have h₂ : Valid (L := L) s (i + (0 + (k + k + (k + k))) + (k + r))
      ((nestCups (k + k)).map (Slice.shift i)) (i + 0 + (k + r)) :=
    (valid_nestCups (shade s i) 0 (k + k)).shift (k + r)
  have e₁ : i + k + 0 + r = i + k + r := by omega
  have e₂ : i + k + r - k + k = i + 0 + (k + r) := by omega
  rw [e₁] at h₁
  rw [e₂]
  refine h₁.append ⟨⟨?_, (shade_add_double s i k).trans hs⟩, ?_⟩
  · show i + (k + k) + k ≤ i + k + (0 + (k + k + (k + k))) + r
    omega
  · have e₃ : i + k + (0 + (k + k + (k + k))) + r - k + k =
        i + (0 + (k + k + (k + k))) + (k + r) := by omega
    show Valid s (i + k + (0 + (k + k + (k + k))) + r - k + k) _ _
    rw [e₃]
    exact h₂

/-- A box makes a full turn: its strings are led once around it. -/
theorem IsotopicB.fullTurn {s : Bool} {a b k : ℕ} (x : L k) (i : ℕ) (u v : List (Slice L))
    (hw : Valid s a (u ++ [Slice.box i x] ++ v) b) :
    IsotopicB s a b (u ++ [Slice.box i x] ++ v)
      (u ++ ((nestCaps (k + k)).map (Slice.shift (i + k)) ++
        Slice.box (i + (k + k)) x :: (nestCups (k + k)).map (Slice.shift i)) ++ v) := by
  refine IsotopicB.of_step hw (hw.context fun c c' hl => valid_fullTurn x i hl)
    ⟨u, v, _, _, rfl, rfl, Or.inr (Or.inr ⟨i, k, x, trivial, rfl, Or.inr ?_⟩)⟩
  simp [nestCaps, nestCups, Slice.shift, Slice.cap, Slice.cup, Function.comp_def]

/-- A box turned half-way: its upper strings are led over it to the right and its lower strings
come from the left, so that it acts on `k` strings from below. -/
def halfTurn {k : ℕ} (x : L k) : List (Slice L) :=
  (nestCaps k).map (Slice.shift k) ++ Slice.box k x :: nestCups k

/-- The half-turned box fits on `k` strings whose right side is unshaded. -/
theorem valid_halfTurn {k : ℕ} (x : L k) {s : Bool} (hs : shade s k = false) (r : ℕ) :
    Valid s (k + r) (halfTurn x) (k + r) := by
  have h₁ : Valid (L := L) s (k + 0 + r) ((nestCaps k).map (Slice.shift k))
      (k + (0 + (k + k)) + r) := (valid_nestCaps (shade s k) 0 k).shift r
  refine (h₁.cast (by omega) rfl).append ⟨⟨?_, hs⟩, ?_⟩
  · show k + k ≤ k + (0 + (k + k)) + r
    omega
  · show Valid s (k + (0 + (k + k)) + r - k + k) (nestCups k) (k + r)
    exact (valid_nestCups s (k + r) k).cast (by omega) rfl

/-- Under the caps that close `k` strings, a half-turned box on the closing strings is the box
on the closed strings. -/
theorem IsotopicB.nestCaps_halfTurn {s : Bool} {a b k : ℕ} (x : L k) (i j : ℕ) (hj : j = i + k)
    (u v : List (Slice L))
    (hw : Valid s a (u ++ ((nestCaps k).map (Slice.shift i) ++
      (halfTurn x).map (Slice.shift j)) ++ v) b) :
    IsotopicB s a b (u ++ ((nestCaps k).map (Slice.shift i) ++
      (halfTurn x).map (Slice.shift j)) ++ v)
      (u ++ ((nestCaps k).map (Slice.shift i) ++ [Slice.box i x]) ++ v) := by
  subst hj
  have e₁ : u ++ ((nestCaps k).map (Slice.shift i) ++ (halfTurn x).map (Slice.shift (i + k))) ++ v
      = u ++ ((nestCaps k).map (Slice.shift i) ++
        (nestCaps k ++ [Slice.box 0 x]).map (Slice.shift (i + k + k))) ++
        ((nestCups k).map (Slice.shift (i + k)) ++ v) := by
    simp only [halfTurn, List.map_append, List.map_cons, List.map_nil, map_shift_map_shift,
      List.append_assoc, List.cons_append, List.nil_append]
    rfl
  rw [e₁] at hw ⊢
  have h₁ := IsotopicB.interchange (nestCaps k) (valid_nestCaps (shade s i) 0 k)
    (nestCaps k ++ [Slice.box 0 x]) i (i + k + k) i (by omega) rfl u
    ((nestCups k).map (Slice.shift (i + k)) ++ v) hw
  have hw₁ := (IsotopicB.valid_iff h₁).1 hw
  have e₂ : u ++ ((nestCaps k ++ [Slice.box 0 x]).map (Slice.shift i) ++
      (nestCaps k).map (Slice.shift i)) ++ ((nestCups k).map (Slice.shift (i + k)) ++ v)
      = (u ++ ((nestCaps k).map (Slice.shift i) ++ [Slice.box i x])) ++
        ((nestCaps k).map (Slice.shift i) ++ (nestCups k).map (Slice.shift (i + k))) ++ v := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    rfl
  rw [e₂] at h₁ hw₁
  exact h₁.trans (IsotopicB.zigzag k i (i + k) rfl _ v hw₁)

/-- Above the cups that close `k` strings, the box on the closed strings is a half-turned box
on the closing strings. -/
theorem IsotopicB.box_nestCups {s : Bool} {a b k : ℕ} (x : L k) (i j : ℕ) (hj : j = i + k)
    (u v : List (Slice L))
    (hw : Valid s a (u ++ (Slice.box i x :: (nestCups k).map (Slice.shift i)) ++ v) b) :
    IsotopicB s a b (u ++ (Slice.box i x :: (nestCups k).map (Slice.shift i)) ++ v)
      (u ++ ((halfTurn x).map (Slice.shift j) ++ (nestCups k).map (Slice.shift i)) ++ v) := by
  subst hj
  have hs : shade s i = false := by
    obtain ⟨c', huv, -⟩ := hw.of_append
    obtain ⟨c, -, hl⟩ := huv.of_append
    exact hl.1.2
  have e₁ : u ++ (Slice.box i x :: (nestCups k).map (Slice.shift i)) ++ v
      = u ++ [Slice.box i x] ++ ((nestCups k).map (Slice.shift i) ++ v) := by
    simp
  rw [e₁] at hw ⊢
  have h₁ := IsotopicB.fullTurn x i u ((nestCups k).map (Slice.shift i) ++ v) hw
  have hw₁ := (IsotopicB.valid_iff h₁).1 hw
  have e₂ : u ++ ((nestCaps (k + k)).map (Slice.shift (i + k)) ++
      Slice.box (i + (k + k)) x :: (nestCups (k + k)).map (Slice.shift i)) ++
        ((nestCups k).map (Slice.shift i) ++ v)
      = (u ++ (nestCaps k).map (Slice.shift (i + k))) ++
        (((halfTurn x).map (Slice.shift k) ++ nestCups k).map (Slice.shift i) ++
          (nestCups k).map (Slice.shift i)) ++ v := by
    simp only [halfTurn, nestCaps_add, nestCups_add, List.map_append, List.map_cons,
      map_shift_map_shift, List.append_assoc, List.cons_append, Slice.shift_box, Nat.add_assoc]
  rw [e₂] at h₁ hw₁
  have ht : Valid (L := L) (shade s i) (k + k) ((halfTurn x).map (Slice.shift k) ++ nestCups k)
      0 := by
    have h := (valid_halfTurn x (s := shade (shade s i) k)
      ((shade_shade (shade s i) k).trans hs) 0).shift 0
    exact (h.cast (by omega) (by omega)).append (valid_nestCups (shade s i) 0 k)
  have h₂ := IsotopicB.interchange _ ht (nestCups k) i i (i + (k + k)) rfl rfl
    (u ++ (nestCaps k).map (Slice.shift (i + k))) v hw₁
  have hw₂ := (IsotopicB.valid_iff h₂).1 hw₁
  have e₃ : (u ++ (nestCaps k).map (Slice.shift (i + k))) ++
      ((nestCups k).map (Slice.shift (i + (k + k))) ++
        ((halfTurn x).map (Slice.shift k) ++ nestCups k).map (Slice.shift i)) ++ v
      = u ++ ((nestCaps k).map (Slice.shift (i + k)) ++
        (nestCups k).map (Slice.shift (i + (k + k)))) ++
        (((halfTurn x).map (Slice.shift (i + k)) ++ (nestCups k).map (Slice.shift i)) ++ v) := by
    simp only [List.map_append, map_shift_map_shift, List.append_assoc]
  rw [e₃] at h₂ hw₂
  have h₃ := IsotopicB.zigzag k (i + k) (i + (k + k)) (by omega) u _ hw₂
  have e₄ : u ++ (((halfTurn x).map (Slice.shift (i + k)) ++ (nestCups k).map (Slice.shift i))
      ++ v) = u ++ ((halfTurn x).map (Slice.shift (i + k)) ++ (nestCups k).map (Slice.shift i))
        ++ v := by
    simp
  rw [e₄] at h₃
  exact h₁.trans (h₂.trans h₃)

/-- Under the closure, a box may be moved from below a list of slices to above it. -/
theorem IsotopicB.closure_box {s : Bool} {k : ℕ} (x : L k) (p q : ℕ) (Y : List (Slice L))
    (hY : Valid s (p + k + q) Y (p + k + q)) (hs : shade s p = false) :
    IsotopicB s 0 0 (nestCaps (p + k + q) ++ (Y ++ [Slice.box p x]) ++ nestCups (p + k + q))
      (nestCaps (p + k + q) ++ (Slice.box p x :: Y) ++ nestCups (p + k + q)) := by
  have hbx : Valid s (p + k + q + (p + k + q)) [Slice.box p x] (p + k + q + (p + k + q)) :=
    ⟨⟨by show p + k ≤ p + k + q + (p + k + q); omega, hs⟩,
      by show p + k + q + (p + k + q) - k + k = p + k + q + (p + k + q); omega⟩
  have hw : Valid s 0 (nestCaps (p + k + q) ++ (Y ++ [Slice.box p x]) ++ nestCups (p + k + q))
      0 :=
    (((valid_nestCaps s 0 (p + k + q)).cast rfl (by omega)).append
      ((hY.add_right (p + k + q)).append hbx)).append
      ((valid_nestCups s 0 (p + k + q)).cast (by omega) rfl)
  have hb : Valid (L := L) (shade s p) k [Slice.box 0 x] k :=
    ⟨⟨by show 0 + k ≤ k; omega, hs⟩, by show k - k + k = k; omega⟩
  -- the box moves below the inner closing cups
  have e₁ : nestCaps (p + k + q) ++ (Y ++ [Slice.box p x]) ++ nestCups (p + k + q) =
      (nestCaps (p + k + q) ++ Y) ++ (([Slice.box 0 x] : List (Slice L)).map (Slice.shift p) ++
        (nestCups q).map (Slice.shift (p + k))) ++
        ((nestCups k).map (Slice.shift p) ++ nestCups p) := by
    simp only [nestCups_add, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, Slice.shift_box, Nat.add_zero]
  rw [e₁] at hw ⊢
  have h₁ := IsotopicB.interchange _ hb (nestCups q) p (p + k) (p + k) rfl rfl _ _ hw
  have hw₁ := (IsotopicB.valid_iff h₁).1 hw
  -- it turns half-way onto the closing strings
  have e₂ : (nestCaps (p + k + q) ++ Y) ++ ((nestCups q).map (Slice.shift (p + k)) ++
      ([Slice.box 0 x] : List (Slice L)).map (Slice.shift p)) ++
        ((nestCups k).map (Slice.shift p) ++ nestCups p) =
      (nestCaps (p + k + q) ++ Y ++ (nestCups q).map (Slice.shift (p + k))) ++
        (Slice.box p x :: (nestCups k).map (Slice.shift p)) ++ nestCups p := by
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      Slice.shift_box, Nat.add_zero]
  rw [e₂] at h₁ hw₁
  have h₂ := IsotopicB.box_nestCups x p (p + k) rfl _ _ hw₁
  have hw₂ := (IsotopicB.valid_iff h₂).1 hw₁
  -- the half-turned box moves above the inner closing cups
  have e₃ : (nestCaps (p + k + q) ++ Y ++ (nestCups q).map (Slice.shift (p + k))) ++
      ((halfTurn x).map (Slice.shift (p + k)) ++ (nestCups k).map (Slice.shift p)) ++ nestCups p =
      (nestCaps (p + k + q) ++ Y) ++ ((nestCups q).map (Slice.shift (p + k)) ++
        (halfTurn x).map (Slice.shift (p + k))) ++
        ((nestCups k).map (Slice.shift p) ++ nestCups p) := by
    simp only [List.append_assoc]
  rw [e₃] at h₂ hw₂
  have h₃ := IsotopicB.interchange _ (valid_nestCups (shade s (p + k)) 0 q) (halfTurn x) (p + k)
    (p + k) (p + k + q + q) rfl (by omega) _ _ hw₂
  have hw₃ := (IsotopicB.valid_iff h₃).1 hw₂
  -- and above the list of slices
  have e₄ : (nestCaps (p + k + q) ++ Y) ++ ((halfTurn x).map (Slice.shift (p + k + q + q)) ++
      (nestCups q).map (Slice.shift (p + k))) ++ ((nestCups k).map (Slice.shift p) ++ nestCups p) =
      nestCaps (p + k + q) ++ (Y.map (Slice.shift 0) ++
        ((halfTurn x).map (Slice.shift q)).map (Slice.shift (p + k + q))) ++
        nestCups (p + k + q) := by
    simp only [nestCups_add, map_shift_map_shift, List.append_assoc, map_shift_zero]
  rw [e₄] at h₃ hw₃
  have h₄ := IsotopicB.interchange Y hY ((halfTurn x).map (Slice.shift q)) 0 (p + k + q)
    (p + k + q) (by omega) (by omega) _ _ hw₃
  have hw₄ := (IsotopicB.valid_iff h₄).1 hw₃
  -- it moves above the inner closing caps
  have e₅ : nestCaps (p + k + q) ++ (((halfTurn x).map (Slice.shift q)).map
      (Slice.shift (p + k + q)) ++ Y.map (Slice.shift 0)) ++ nestCups (p + k + q) =
      (nestCaps p ++ (nestCaps k).map (Slice.shift p)) ++ ((nestCaps q).map (Slice.shift (p + k)) ++
        (halfTurn x).map (Slice.shift (p + k + q + q))) ++ (Y ++ nestCups (p + k + q)) := by
    simp only [nestCaps_add, map_shift_map_shift, List.append_assoc, map_shift_zero]
  rw [e₅] at h₄ hw₄
  have h₅ := IsotopicB.interchange _ (valid_nestCaps (shade s (p + k)) 0 q) (halfTurn x) (p + k)
    (p + k + q + q) (p + k) (by omega) rfl _ _ hw₄
  have hw₅ := (IsotopicB.valid_iff h₅).1 hw₄
  -- it turns back to the box under the closing caps
  have e₆ : (nestCaps p ++ (nestCaps k).map (Slice.shift p)) ++
      ((halfTurn x).map (Slice.shift (p + k)) ++ (nestCaps q).map (Slice.shift (p + k))) ++
        (Y ++ nestCups (p + k + q)) =
      nestCaps p ++ ((nestCaps k).map (Slice.shift p) ++ (halfTurn x).map (Slice.shift (p + k))) ++
        ((nestCaps q).map (Slice.shift (p + k)) ++ (Y ++ nestCups (p + k + q))) := by
    simp only [List.append_assoc]
  rw [e₆] at h₅ hw₅
  have h₆ := IsotopicB.nestCaps_halfTurn x p (p + k) rfl _ _ hw₅
  have hw₆ := (IsotopicB.valid_iff h₆).1 hw₅
  -- and the box moves below the inner closing caps
  have e₇ : nestCaps p ++ ((nestCaps k).map (Slice.shift p) ++ [Slice.box p x]) ++
      ((nestCaps q).map (Slice.shift (p + k)) ++ (Y ++ nestCups (p + k + q))) =
      (nestCaps p ++ (nestCaps k).map (Slice.shift p)) ++
        (([Slice.box 0 x] : List (Slice L)).map (Slice.shift p) ++
          (nestCaps q).map (Slice.shift (p + k))) ++ (Y ++ nestCups (p + k + q)) := by
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      Slice.shift_box, Nat.add_zero]
  rw [e₇] at h₆ hw₆
  have h₇ := IsotopicB.interchange _ hb (nestCaps q) p (p + k) (p + k) rfl rfl _ _ hw₆
  have e₈ : (nestCaps p ++ (nestCaps k).map (Slice.shift p)) ++
      ((nestCaps q).map (Slice.shift (p + k)) ++
        ([Slice.box 0 x] : List (Slice L)).map (Slice.shift p)) ++ (Y ++ nestCups (p + k + q)) =
      nestCaps (p + k + q) ++ (Slice.box p x :: Y) ++ nestCups (p + k + q) := by
    simp only [nestCaps_add, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, Slice.shift_box, Nat.add_zero]
  rw [e₈] at h₇
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans h₇)))))

/-- Two nested caps moved to the right. -/
theorem map_shift_nestCaps_two (p : ℕ) :
    ((nestCaps 2).map (Slice.shift p) : List (Slice L)) = [Slice.cap p, Slice.cap (p + 1)] :=
  rfl

/-- Two nested cups moved to the right. -/
theorem map_shift_nestCups_two (p : ℕ) :
    ((nestCups 2).map (Slice.shift p) : List (Slice L)) = [Slice.cup (p + 1), Slice.cup p] :=
  rfl

/-- Under the closure, a cap may be moved from below a list of slices to above it. -/
theorem IsotopicB.closure_cap {s : Bool} (p q : ℕ) (Y : List (Slice L))
    (hY : Valid s (p + 2 + q) Y (p + q)) :
    IsotopicB s 0 0 (nestCaps (p + 2 + q) ++ (Y ++ [Slice.cap p]) ++ nestCups (p + 2 + q))
      (nestCaps (p + q) ++ (Slice.cap p :: Y) ++ nestCups (p + q)) := by
  have hcp : Valid (L := L) s (p + q + (p + 2 + q)) [Slice.cap p] (p + 2 + q + (p + 2 + q)) :=
    ⟨by show p ≤ p + q + (p + 2 + q); omega,
      by show p + q + (p + 2 + q) - 0 + 2 = p + 2 + q + (p + 2 + q); omega⟩
  have hw : Valid s 0 (nestCaps (p + 2 + q) ++ (Y ++ [Slice.cap p]) ++ nestCups (p + 2 + q))
      0 :=
    (((valid_nestCaps s 0 (p + 2 + q)).cast rfl (by omega)).append
      ((hY.add_right (p + 2 + q)).append hcp)).append
      ((valid_nestCups s 0 (p + 2 + q)).cast (by omega) rfl)
  have hc : Valid (L := L) (shade s p) 0 [Slice.cap 0] 2 := ⟨Nat.le_refl 0, rfl⟩
  -- the cap moves below the inner closing cups
  have e₁ : nestCaps (p + 2 + q) ++ (Y ++ [Slice.cap p]) ++ nestCups (p + 2 + q) =
      (nestCaps (p + 2 + q) ++ Y) ++ (([Slice.cap 0] : List (Slice L)).map (Slice.shift p) ++
        (nestCups q).map (Slice.shift (p + 2))) ++
        (Slice.cup (p + 1) :: Slice.cup p :: nestCups p) := by
    simp only [nestCups_add, map_shift_nestCups_two, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, Slice.shift_cap, Nat.add_zero]
  rw [e₁] at hw ⊢
  have h₁ := IsotopicB.interchange _ hc (nestCups q) p (p + 2) p rfl rfl _ _ hw
  have hw₁ := (IsotopicB.valid_iff h₁).1 hw
  -- a zigzag is removed: a cup joining two closing strings is left
  have e₂ : (nestCaps (p + 2 + q) ++ Y) ++ ((nestCups q).map (Slice.shift p) ++
      ([Slice.cap 0] : List (Slice L)).map (Slice.shift p)) ++
        (Slice.cup (p + 1) :: Slice.cup p :: nestCups p) =
      (nestCaps (p + 2 + q) ++ Y ++ (nestCups q).map (Slice.shift p)) ++
        [Slice.cap p, Slice.cup (p + 1)] ++ (Slice.cup p :: nestCups p) := by
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      Slice.shift_cap, Nat.add_zero]
  rw [e₂] at h₁ hw₁
  have h₂ := IsotopicB.of_snake ⟨p, Or.inl rfl⟩ hw₁
  have hw₂ := (IsotopicB.valid_iff h₂).1 hw₁
  -- this cup moves above the inner closing cups
  have e₃ : (nestCaps (p + 2 + q) ++ Y ++ (nestCups q).map (Slice.shift p)) ++
      (Slice.cup p :: nestCups p) =
      (nestCaps (p + 2 + q) ++ Y) ++ ((nestCups q).map (Slice.shift p) ++
        ([Slice.cup 0] : List (Slice L)).map (Slice.shift p)) ++ nestCups p := by
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      Slice.shift_cup, Nat.add_zero]
  rw [e₃] at h₂ hw₂
  have h₃ := IsotopicB.interchange _ (valid_nestCups (shade s p) 0 q) [Slice.cup 0] p p
    (p + q + q) rfl (by omega) _ _ hw₂
  have hw₃ := (IsotopicB.valid_iff h₃).1 hw₂
  -- above the list of slices
  have e₄ : (nestCaps (p + 2 + q) ++ Y) ++ (([Slice.cup 0] : List (Slice L)).map
      (Slice.shift (p + q + q)) ++ (nestCups q).map (Slice.shift p)) ++ nestCups p =
      nestCaps (p + 2 + q) ++ (Y.map (Slice.shift 0) ++
        ([Slice.cup q] : List (Slice L)).map (Slice.shift (p + q))) ++ nestCups (p + q) := by
    simp only [nestCups_add, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, Slice.shift_cup, Nat.add_zero, map_shift_zero]
  rw [e₄] at h₃ hw₃
  have h₄ := IsotopicB.interchange Y hY [Slice.cup q] 0 (p + q) (p + 2 + q) (by omega) (by omega)
    _ _ hw₃
  have hw₄ := (IsotopicB.valid_iff h₄).1 hw₃
  -- and above the inner closing caps
  have e₅ : nestCaps (p + 2 + q) ++ (([Slice.cup q] : List (Slice L)).map
      (Slice.shift (p + 2 + q)) ++ Y.map (Slice.shift 0)) ++ nestCups (p + q) =
      (nestCaps p ++ [Slice.cap p, Slice.cap (p + 1)]) ++ ((nestCaps q).map (Slice.shift (p + 2)) ++
        ([Slice.cup 0] : List (Slice L)).map (Slice.shift (p + 2 + q + q))) ++
        (Y ++ nestCups (p + q)) := by
    simp only [nestCaps_add, map_shift_nestCaps_two, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, Slice.shift_cup, Nat.add_zero,
      map_shift_zero]
  rw [e₅] at h₄ hw₄
  have h₅ := IsotopicB.interchange _ (valid_nestCaps (shade s (p + 2)) 0 q) [Slice.cup 0] (p + 2)
    (p + 2 + q + q) (p + 2) (by omega) rfl _ _ hw₄
  have hw₅ := (IsotopicB.valid_iff h₅).1 hw₄
  -- a second zigzag is removed: the cap is left under the closing caps
  have e₆ : (nestCaps p ++ [Slice.cap p, Slice.cap (p + 1)]) ++
      (([Slice.cup 0] : List (Slice L)).map (Slice.shift (p + 2)) ++
        (nestCaps q).map (Slice.shift (p + 2))) ++ (Y ++ nestCups (p + q)) =
      (nestCaps p ++ [Slice.cap p]) ++ [Slice.cap (p + 1), Slice.cup (p + 1 + 1)] ++
        ((nestCaps q).map (Slice.shift (p + 2)) ++ (Y ++ nestCups (p + q))) := by
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      Slice.shift_cup, Nat.add_zero]
  rw [e₆] at h₅ hw₅
  have h₆ := IsotopicB.of_snake ⟨p + 1, Or.inl rfl⟩ hw₅
  have hw₆ := (IsotopicB.valid_iff h₆).1 hw₅
  -- and moves below the inner closing caps
  have e₇ : (nestCaps p ++ [Slice.cap p]) ++
      ((nestCaps q).map (Slice.shift (p + 2)) ++ (Y ++ nestCups (p + q))) =
      nestCaps p ++ (([Slice.cap 0] : List (Slice L)).map (Slice.shift p) ++
        (nestCaps q).map (Slice.shift (p + 2))) ++ (Y ++ nestCups (p + q)) := by
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append,
      Slice.shift_cap, Nat.add_zero]
  rw [e₇] at h₆ hw₆
  have h₇ := IsotopicB.interchange _ hc (nestCaps q) p (p + 2) p rfl rfl _ _ hw₆
  have e₈ : nestCaps p ++ ((nestCaps q).map (Slice.shift p) ++
      ([Slice.cap 0] : List (Slice L)).map (Slice.shift p)) ++ (Y ++ nestCups (p + q)) =
      nestCaps (p + q) ++ (Slice.cap p :: Y) ++ nestCups (p + q) := by
    simp only [nestCaps_add, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, Slice.shift_cap, Nat.add_zero]
  rw [e₈] at h₇
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans h₇)))))

section Reflection

variable [∀ k, Star (L k)]

/-- Isotopic lists of slices have isotopic reflections. -/
theorem IsotopicB.reflect {s : Bool} {a b : ℕ} {w w' : List (Slice L)}
    (h : IsotopicB s a b w w') : IsotopicB s b a (starWord w) (starWord w') := by
  induction h with
  | rel x y h =>
    rcases Step.star h.2.2 with h' | h'
    · exact Relation.EqvGen.rel _ _ ⟨h.1.star, h.2.1.star, h'⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨h.2.1.star, h.1.star, h'⟩)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The reflection of the closing caps is the closing cups. -/
theorem starWord_nestCaps (n : ℕ) : starWord (nestCaps n : List (Slice L)) = nestCups n :=
  starWord_map_cap id (List.range n)

/-- The reflection of the closing cups is the closing caps. -/
theorem starWord_nestCups (n : ℕ) : starWord (nestCups n : List (Slice L)) = nestCaps n := by
  have h := starWord_map_cup (L := L) id (List.range n).reverse
  rw [List.reverse_reverse] at h
  exact h

end Reflection

/-- Reflecting a list of slices twice gives the list back, when the adjoint of labels is an
involution. -/
theorem starWord_involutive [∀ k, InvolutiveStar (L k)] (w : List (Slice L)) :
    starWord (starWord w) = w := by
  have e : ∀ g : Slice L, g.star.star = g := by
    rintro ⟨i, (_ | _) | ⟨k, x⟩⟩
    · rfl
    · rfl
    · show ((i, Sum.inr ⟨k, star (star x)⟩) : Slice L) = (i, Sum.inr ⟨k, x⟩)
      rw [star_star]
  induction w with
  | nil => rfl
  | cons g w ih => rw [starWord_cons, starWord_append, ih]; exact congrArg (· :: w) (e g)

/-- Reflection commutes with moving a list of slices to the right. -/
theorem starWord_map_shift [∀ k, Star (L k)] (i : ℕ) (w : List (Slice L)) :
    starWord (w.map (Slice.shift i)) = (starWord w).map (Slice.shift i) := by
  unfold starWord
  rw [List.map_reverse, List.map_map, List.map_map]
  refine congrArg List.reverse (List.map_congr_left fun g _ => ?_)
  rcases g with ⟨j, c | x⟩ <;> rfl

/-- The zigzag of `m` parallel strings in the other direction: nested caps whose left legs are
joined by nested cups to the strings on their left may be removed. -/
theorem IsotopicB.zigzag_left {s : Bool} {a b : ℕ} (m i j : ℕ) (hj : j = i + m)
    (u v : List (Slice L))
    (hw : Valid s a (u ++ ((nestCaps m).map (Slice.shift j) ++
      (nestCups m).map (Slice.shift i)) ++ v) b) :
    IsotopicB s a b (u ++ ((nestCaps m).map (Slice.shift j) ++
      (nestCups m).map (Slice.shift i)) ++ v) (u ++ v) := by
  let _ : ∀ k, InvolutiveStar (L k) := fun _ => { star := id, star_involutive := fun _ => rfl }
  have e : starWord (u ++ ((nestCaps m).map (Slice.shift j) ++
      (nestCups m).map (Slice.shift i)) ++ v) = starWord v ++ ((nestCaps m).map (Slice.shift i) ++
        (nestCups m).map (Slice.shift j)) ++ starWord u := by
    simp only [starWord_append, starWord_map_shift, starWord_nestCaps, starWord_nestCups,
      List.append_assoc]
  have hv := hw.star
  rw [e] at hv
  have h := (IsotopicB.zigzag m i j hj (starWord v) (starWord u) hv).reflect
  rw [← e, starWord_involutive, starWord_append, starWord_involutive, starWord_involutive] at h
  exact h

/-- Under the closure, a cup may be moved from below a list of slices to above it. -/
theorem IsotopicB.closure_cup {s : Bool} (p q : ℕ) (Y : List (Slice L))
    (hY : Valid s (p + q) Y (p + 2 + q)) :
    IsotopicB s 0 0 (nestCaps (p + q) ++ (Y ++ [Slice.cup p]) ++ nestCups (p + q))
      (nestCaps (p + 2 + q) ++ (Slice.cup p :: Y) ++ nestCups (p + 2 + q)) := by
  let _ : ∀ k, InvolutiveStar (L k) := fun _ => { star := id, star_involutive := fun _ => rfl }
  have h := (IsotopicB.closure_cap p q (starWord Y) hY.star).reflect
  have e₁ : starWord (nestCaps (p + 2 + q) ++ (starWord Y ++ [Slice.cap p]) ++
      nestCups (p + 2 + q)) =
      nestCaps (p + 2 + q) ++ (Slice.cup p :: Y) ++ nestCups (p + 2 + q) := by
    rw [starWord_append, starWord_append, starWord_append, starWord_nestCaps, starWord_nestCups,
      starWord_involutive, List.append_assoc]
    simp [PlanarAlgebraB.starWord, Slice.star, Slice.cap, Slice.cup]
  have e₂ : starWord (nestCaps (p + q) ++ (Slice.cap p :: starWord Y) ++ nestCups (p + q)) =
      nestCaps (p + q) ++ (Y ++ [Slice.cup p]) ++ nestCups (p + q) := by
    rw [starWord_append, starWord_append, starWord_cons, starWord_nestCaps, starWord_nestCups,
      starWord_involutive, List.append_assoc]
    simp [Slice.star, Slice.cap, Slice.cup]
  rw [e₁, e₂] at h
  exact h.symm

/-- Under the closure, a slice may be moved from below a list of slices to above it. -/
theorem IsotopicB.closure_slice {s : Bool} {a c : ℕ} (g : Slice L) (Y : List (Slice L))
    (hg : Valid s a [g] c) (hY : Valid s c Y a) :
    IsotopicB s 0 0 (nestCaps c ++ (Y ++ [g]) ++ nestCups c)
      (nestCaps a ++ (g :: Y) ++ nestCups a) := by
  rcases g with ⟨i, (_ | _) | ⟨k, x⟩⟩
  · have h' : i + 2 ≤ a ∧ a - 2 + 0 = c := hg
    obtain ⟨q, rfl⟩ : ∃ q, a = i + 2 + q := ⟨a - (i + 2), by omega⟩
    obtain rfl : c = i + q := by omega
    exact IsotopicB.closure_cup i q Y hY
  · have h' : i ≤ a ∧ a - 0 + 2 = c := hg
    obtain ⟨q, rfl⟩ : ∃ q, a = i + q := ⟨a - i, by omega⟩
    obtain rfl : c = i + 2 + q := by omega
    exact IsotopicB.closure_cap i q Y hY
  · have h' : (i + k ≤ a ∧ shade s i = false) ∧ a - k + k = c := hg
    obtain ⟨q, rfl⟩ : ∃ q, a = i + k + q := ⟨a - (i + k), by omega⟩
    obtain rfl : c = i + k + q := by omega
    exact IsotopicB.closure_box x i q Y hY h'.1.2

/-- Under the closure, two lists of slices may exchange their order. -/
theorem IsotopicB.closure_append_comm {s : Bool} : ∀ (x : List (Slice L)) {a b : ℕ}
    (y : List (Slice L)), Valid s a x b → Valid s b y a →
    IsotopicB s 0 0 (nestCaps a ++ (x ++ y) ++ nestCups a) (nestCaps b ++ (y ++ x) ++ nestCups b)
  | [], a, b, y, hx, _ => by
    have e : a = b := hx
    subst e
    rw [List.nil_append, List.append_nil]
    exact IsotopicB.refl _ _ _ _
  | g :: x, a, b, y, hx, hy => by
    have hg : Valid s a [g] (a - g.top + g.bot) := ⟨hx.1, rfl⟩
    have h₁ := IsotopicB.closure_slice g (x ++ y) hg (hx.2.append hy)
    have h₂ := IsotopicB.closure_append_comm x (y ++ [g]) hx.2 (hy.append hg)
    have e₁ : nestCaps (a - g.top + g.bot) ++ (x ++ y ++ [g]) ++ nestCups (a - g.top + g.bot) =
        nestCaps (a - g.top + g.bot) ++ (x ++ (y ++ [g])) ++ nestCups (a - g.top + g.bot) := by
      rw [List.append_assoc x y]
    have e₂ : nestCaps b ++ (y ++ [g] ++ x) ++ nestCups b =
        nestCaps b ++ (y ++ g :: x) ++ nestCups b := by
      simp
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact h₁.symm.trans h₂

/-- **The closure is cyclic**: closing all the strings of a product of two tangles around the
right does not depend on the order of the factors. -/
theorem TangleB.closure_comp_comm {s : Bool} {a b : ℕ} (X : TangleB L s a b)
    (Y : TangleB L s b a) : TangleB.closure a (X.comp Y) = TangleB.closure b (Y.comp X) := by
  obtain ⟨x, hx, rfl⟩ := X.exists_ofWord
  obtain ⟨y, hy, rfl⟩ := Y.exists_ofWord
  obtain ⟨h₁, e₁⟩ := TangleB.closure_ofWord a (x ++ y) (hx.append hy)
  obtain ⟨h₂, e₂⟩ := TangleB.closure_ofWord b (y ++ x) (hy.append hx)
  have e₁' : TangleB.closure a ((TangleB.ofWord x hx).comp (TangleB.ofWord y hy)) =
      TangleB.ofWord _ h₁ := e₁
  have e₂' : TangleB.closure b ((TangleB.ofWord y hy).comp (TangleB.ofWord x hx)) =
      TangleB.ofWord _ h₂ := e₂
  rw [e₁', e₂']
  have h := IsotopicB.closure_append_comm x y hx hy
  rw [List.append_assoc (nestCaps a), List.append_assoc (nestCaps b)] at h
  exact h.ofWord_eq h₁ h₂

/-- Closing all the strings of a product of two tangles with the same number of end points
does not depend on the order of the factors. -/
theorem TangleB.closure_mul_comm {s : Bool} {k : ℕ} (X Y : TangleB L s k k) :
    TangleB.closure k (X * Y) = TangleB.closure k (Y * X) :=
  TangleB.closure_comp_comm X Y

/-- The closure of a product of two formal combinations of tangles does not depend on the order
of the factors. -/
theorem TangleB.mapDomain_closure_mul_comm {K : Type w} [CommSemiring K] {s : Bool} {k : ℕ}
    (x y : MonoidAlgebra K (TangleB L s k k)) :
    MonoidAlgebra.mapDomain (TangleB.closure k) (x * y) =
      MonoidAlgebra.mapDomain (TangleB.closure k) (y * x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    rw [add_mul, mul_add, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, h₁, h₂]
  | single m r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      rw [mul_add, add_mul, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, h₁, h₂]
    | single m' r' =>
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
        TangleB.closure_mul_comm, mul_comm]

/-- **The trace of a planar algebra is a trace**: the normalised trace of a presentation takes
the same value on `x * y` and on `y * x`. -/
theorem Presentation.trace_mul_comm {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)]
    [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)} (Φ : Presentation K L P incl)
    (k : ℕ) (x y : P k) : Φ.trace k (x * y) = Φ.trace k (y * x) := by
  obtain ⟨x', rfl⟩ := Φ.surjective k x
  obtain ⟨y', rfl⟩ := Φ.surjective k y
  rw [← map_mul, ← map_mul, Presentation.trace_toFun, Presentation.trace_toFun,
    TangleB.mapDomain_closure_mul_comm]

end PlanarAlgebraB
