/-
Marks on closed strings.
-/
import Canon.Lemmas.Planar.Slices.Rotate
import Canon.Lemmas.Planar.Slices.SameColours
import Mathlib.Tactic.IntervalCases

/-!
# Marks on closed strings

The closed strings of a list of slices are labelled and marked by discs with two points, so that
they are seen by colourings of the marked list.

## Main definitions

* `PlanarSlices.Carries`: colourings of a list of slices are carried to another list.
* `PlanarSlices.IsClosedColouring`: the strands on some closed strings.
* `PlanarSlices.IsLabelling`: labels of the closed strings.
* `PlanarSlices.mark`: the marked list of slices.

## Main results

* `PlanarSlices.colours_zero_iff`,
  `PlanarSlices.colours_one_iff`: colourings of the gaps and of the strands.
* `PlanarSlices.exists_isLabelling`: labels exist.
* `PlanarSlices.IsLabelling.exists_carried`: labels are carried along.
* `PlanarSlices.isGapColouring_mark`, `PlanarSlices.isStrandColouring_mark`:
  the colourings of the marked list.
-/

open ShadedPlanar

noncomputable section

namespace PlanarSlices

/-! ### Colourings of a list of slices

A list of slices, read upwards, has rows of strands between its slices. A gap colouring gives a
colour to every gap of every row, so that gaps which belong to one region next to a slice have one
colour; a strand colouring gives a colour to every strand of every row, so that strands which
belong to one string next to a slice have one colour. Gaps and strands are numbered from the left,
from `0`. The numbers run over all of `ℕ`: beyond the last strand of a row the colours are carried
along by every slice. -/

section Colouring

variable {ι : Type} {K : Type*}

/-- The gaps of the row below the slice `g` have the colours `c`, those of the row above it the
colours `c'`, and the interval `m` of the disc `i` has the colour `d i m`, so that gaps and
intervals in one region next to the slice have one colour. -/
def GapRule (ν : ι → ℕ) (d : ι → ℕ → K) (g : Slice ι) (c c' : ℕ → K) : Prop :=
  (∀ t ≤ g.pos, c' t = c t) ∧ (∀ t, g.pos ≤ t → c' (t + g.legs ν) = c (t + g.inp)) ∧
    match g with
    | .disc p i => d i 0 = c p ∧ ∀ m < ν i, d i m = c' (p + m)
    | _ => True

/-- The strands of the row below the slice `g` have the colours `c`, those of the row above it the
colours `c'`, and the marked point `m` of the disc `i` has the colour `e i m`, so that strands and
marked points on one string next to the slice have one colour. -/
def StrandRule (ν : ι → ℕ) (e : ι → ℕ → K) (g : Slice ι) (c c' : ℕ → K) : Prop :=
  (∀ t < g.pos, c' t = c t) ∧ (∀ t, g.pos ≤ t → c' (t + g.legs ν) = c (t + g.inp)) ∧
    match g with
    | .min p => c' p = c' (p + 1)
    | .max p => c p = c (p + 1)
    | .disc p i => ∀ m < ν i, e i m = c' (p + m)

/-- `F k t` is the colour of the gap `t` of the row `k` of the list of slices `w`, the row `0` being
the lowest one, and `d i m` is the colour of the interval `m` of the disc `i`. -/
def IsGapColouring (ν : ι → ℕ) (w : List (Slice ι)) (d : ι → ℕ → K) (F : ℕ → ℕ → K) : Prop :=
  ∀ k, (h : k < w.length) → GapRule ν d w[k] (F k) (F (k + 1))

/-- `F k t` is the colour of the strand `t` of the row `k` of the list of slices `w`, the row `0`
being the lowest one, and `e i m` is the colour of the marked point `m` of the disc `i`. -/
def IsStrandColouring (ν : ι → ℕ) (w : List (Slice ι)) (e : ι → ℕ → K) (F : ℕ → ℕ → K) :
    Prop :=
  ∀ k, (h : k < w.length) → StrandRule ν e w[k] (F k) (F (k + 1))

variable {ν : ι → ℕ}

/-- `x.2` is the number of a strand in the row number `x.1` of the list of slices `w`, which starts
from no strand. -/
def IsPlace (ν : ι → ℕ) (w : List (Slice ι)) (x : ℕ × ℕ) : Prop :=
  x.1 ≤ w.length ∧ ∃ a, Runs ν 0 (w.take x.1) a ∧ x.2 < a

/-- Every colouring of `w` gives a colouring of `w'` with the same colours at the discs and at the
top, when the numbering of the marked points of the disc `i` begins at `ρ i` in `w` and at `ρ' i` in
`w'`. Strands related by `R` have the same colours and the same colours on their sides, where
`R true` keeps the upward direction and `R false` reverses it, and every strand of `w'` is related
to one of `w`. -/
structure Carries (ν ρ ρ' : ι → ℕ) (w w' : List (Slice ι)) (R : Bool → ℕ × ℕ → ℕ × ℕ → Prop) :
    Prop where
  exists_place : ∀ x', IsPlace ν w' x' → ∃ s x, IsPlace ν w x ∧ R s x x'
  exists_strandColouring : ∀ {K : Type} {e : ι → ℕ → K} {T : ℕ → ℕ → K},
    IsStrandColouring ν w (rotated ν ρ e) T → ∃ T', IsStrandColouring ν w' (rotated ν ρ' e) T' ∧
      T' w'.length = T w.length ∧ ∀ s x x', R s x x' → T' x'.1 x'.2 = T x.1 x.2
  exists_gapColouring : ∀ {K : Type} {d : ι → ℕ → K} {G : ℕ → ℕ → K},
    IsGapColouring ν w (rotated ν ρ d) G → ∃ G', IsGapColouring ν w' (rotated ν ρ' d) G' ∧
      G' w'.length = G w.length ∧ ∀ s x x', R s x x' →
        G' x'.1 x'.2 = G x.1 (bif s then x.2 else x.2 + 1) ∧
          G' x'.1 (x'.2 + 1) = G x.1 (bif s then x.2 + 1 else x.2)

end Colouring

/-! ### Colourings row by row

A colouring of a list of slices may be given slice after slice, or as a function of the row. Both
forms agree. -/

section RowForm

variable {ι : Type} {C : Type*} {ν : ι → ℕ} {ε : ℕ} {d : ι → ℕ → C} {g : Slice ι}
  {w : List (Slice ι)} {c c' : ℕ → C}

/-- Colours below and above a list of slices belong to a colouring of all levels exactly when every
row can be given colours that fit together at each slice. -/
theorem col_iff_exists : Col ε ν d w c c' ↔ ∃ F : ℕ → ℕ → C, F 0 = c ∧ F w.length = c' ∧
    ∀ k, (hk : k < w.length) → SliceCol ε ν d w[k] (F k) (F (k + 1)) := by
  induction w generalizing c with
  | nil =>
    exact ⟨fun h => ⟨fun _ => c, rfl, h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩,
      fun ⟨F, h₁, h₂, _⟩ => h₁.symm.trans h₂⟩
  | cons g w ih =>
    constructor
    · rintro ⟨c₁, h₁, h₂⟩
      obtain ⟨F, rfl, h₃, h₄⟩ := ih.1 h₂
      refine ⟨fun | 0 => c | k + 1 => F k, rfl, h₃, fun k hk => ?_⟩
      cases k with
      | zero => exact h₁
      | succ k => exact h₄ k (by simpa using hk)
    · rintro ⟨F, rfl, h₁, h₂⟩
      exact ⟨F 1, h₂ 0 (by simp), ih.2 ⟨fun k => F (k + 1), rfl, h₁, fun k hk =>
        h₂ (k + 1) (by simpa using hk)⟩⟩

/-- The rule for the gaps at a slice is the condition on colours with `ε = 0`. -/
theorem gapRule_iff : GapRule ν d g c c' ↔ SliceCol 0 ν d g c c' := by
  refine and_congr_right fun h₁ => and_congr_right fun h₂ => ?_
  cases g with
  | min p => exact iff_of_true trivial ((h₁ p le_rfl).trans (h₂ p le_rfl).symm)
  | max p => exact iff_of_true trivial ((h₁ p le_rfl).symm.trans (h₂ p le_rfl))
  | disc p i =>
    have h₃ : c' p = c p := h₁ p le_rfl
    have h₄ : c' (p + ν i) = c p := h₂ p le_rfl
    constructor
    · rintro ⟨h₅, h₆⟩ k hk
      rcases Nat.lt_or_ge k (ν i) with h | h
      · rw [Nat.mod_eq_of_lt h]
        exact (h₆ k h).symm
      · obtain rfl : k = ν i := by omega
        rw [Nat.mod_self]
        exact h₄.trans h₅.symm
    · intro h
      have h₅ := h 0 (Nat.zero_le _)
      rw [Nat.zero_mod] at h₅
      refine ⟨h₅.symm.trans h₃, fun m hm => ?_⟩
      have h₆ := h m hm.le
      rw [Nat.mod_eq_of_lt hm] at h₆
      exact h₆.symm

/-- The rule for the strands at a slice is the condition on colours with `ε = 1`. -/
theorem strandRule_iff : StrandRule ν d g c c' ↔ SliceCol 1 ν d g c c' := by
  refine and_congr_right fun h₁ => and_congr_right fun h₂ => ?_
  cases g with
  | min p => exact Iff.rfl
  | max p => exact Iff.rfl
  | disc p i =>
    refine forall_congr' fun k => forall_congr' fun hk => ?_
    rw [Nat.mod_eq_of_lt hk]
    exact eq_comm

/-- Colourings of the gaps, row by row. -/
theorem colours_zero_iff {c : ℕ → C} :
    Colours 0 ν w d c ↔ ∃ F, IsGapColouring ν w d F ∧ F w.length = c := by
  constructor
  · rintro ⟨c₀, h⟩
    obtain ⟨F, -, h₂, h₃⟩ := col_iff_exists.1 h
    exact ⟨F, fun k hk => gapRule_iff.2 (h₃ k hk), h₂⟩
  · rintro ⟨F, h, h'⟩
    exact ⟨F 0, col_iff_exists.2 ⟨F, rfl, h', fun k hk => gapRule_iff.1 (h k hk)⟩⟩

/-- Colourings of the strands, row by row. -/
theorem colours_one_iff {c : ℕ → C} :
    Colours 1 ν w d c ↔ ∃ F, IsStrandColouring ν w d F ∧ F w.length = c := by
  constructor
  · rintro ⟨c₀, h⟩
    obtain ⟨F, -, h₂, h₃⟩ := col_iff_exists.1 h
    exact ⟨F, fun k hk => strandRule_iff.2 (h₃ k hk), h₂⟩
  · rintro ⟨F, h, h'⟩
    exact ⟨F 0, col_iff_exists.2 ⟨F, rfl, h', fun k hk => strandRule_iff.1 (h k hk)⟩⟩

/-- Beyond the last strand the colours are carried along. -/
theorem IsStrandColouring.right {b : ℕ} {F : ℕ → ℕ → C} (h : IsStrandColouring ν w d F)
    (hw : Runs ν 0 w b) (t : ℕ) : F w.length (b + t) = F 0 t := by
  have h₁ := (col_iff_exists.2 ⟨F, rfl, rfl, fun k hk => strandRule_iff.1 (h k hk)⟩ :
    Col 1 ν d w (F 0) (F w.length)).right hw t
  rwa [Nat.zero_add] at h₁

end RowForm

/-! ### Labels of closed strings

The strands of a list of slices are labelled so that a strand on a closed string tells which string
this is, and all other strands have one special label `o`. When a second list of slices is carried
to the first one, strand by strand, its strands get such labels too. -/

section Labels

variable {ι : Type} {K K' : Type*} {ν ρ ρ' : ι → ℕ} {w w' : List (Slice ι)}
  {R : Bool → ℕ × ℕ → ℕ × ℕ → Prop}

/-- The rule for the gaps at a slice is kept when one map is applied to all colours. -/
theorem GapRule.map (f : K → K') {d : ι → ℕ → K} {g : Slice ι} {c c' : ℕ → K}
    (h : GapRule ν d g c c') :
    GapRule ν (fun i m => f (d i m)) g (fun t => f (c t)) fun t => f (c' t) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun t ht => congrArg f (h₁ t ht), fun t ht => congrArg f (h₂ t ht), ?_⟩
  cases g with
  | min p => trivial
  | max p => trivial
  | disc p i => exact ⟨congrArg f h₃.1, fun m hm => congrArg f (h₃.2 m hm)⟩

/-- The rule for the strands at a slice is kept when one map is applied to all colours. -/
theorem StrandRule.map (f : K → K') {d : ι → ℕ → K} {g : Slice ι} {c c' : ℕ → K}
    (h : StrandRule ν d g c c') :
    StrandRule ν (fun i m => f (d i m)) g (fun t => f (c t)) fun t => f (c' t) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun t ht => congrArg f (h₁ t ht), fun t ht => congrArg f (h₂ t ht), ?_⟩
  cases g with
  | min p => exact congrArg f h₃
  | max p => exact congrArg f h₃
  | disc p i => exact fun m hm => congrArg f (h₃ m hm)

/-- A colouring of the gaps stays one when one map is applied to all colours. -/
theorem IsGapColouring.map (f : K → K') {d : ι → ℕ → K} {F : ℕ → ℕ → K}
    (h : IsGapColouring ν w d F) :
    IsGapColouring ν w (fun i m => f (d i m)) fun k t => f (F k t) :=
  fun k hk => (h k hk).map f

/-- A colouring of the strands stays one when one map is applied to all colours. -/
theorem IsStrandColouring.map (f : K → K') {d : ι → ℕ → K} {F : ℕ → ℕ → K}
    (h : IsStrandColouring ν w d F) :
    IsStrandColouring ν w (fun i m => f (d i m)) fun k t => f (F k t) :=
  fun k hk => (h k hk).map f

/-- A colouring of the strands by truth values which is true only on closed strings. -/
def IsClosedColouring (ν : ι → ℕ) (w : List (Slice ι)) (f : ℕ → ℕ → Prop) : Prop :=
  IsStrandColouring ν w (fun _ _ => False) f ∧ ∀ t, ¬f w.length t

/-- The labels `U` tell the closed strings of the list `w` of slices apart, and all strands which
are on no closed string have the label `o`. -/
structure IsLabelling {L : Type} (ν : ι → ℕ) (w : List (Slice ι)) (o : L) (U : ℕ → ℕ → L) :
    Prop where
  isStrandColouring : IsStrandColouring ν w (fun _ _ => o) U
  top : ∀ t, U w.length t = o
  iff_of_eq : ∀ f, IsClosedColouring ν w f → ∀ x y, IsPlace ν w x → IsPlace ν w y →
    U x.1 x.2 = U y.1 y.2 → (f x.1 x.2 ↔ f y.1 y.2)
  not_of_eq : ∀ f, IsClosedColouring ν w f → ∀ x, IsPlace ν w x → U x.1 x.2 = o → ¬f x.1 x.2

/-- Labels exist: a strand is labelled with the colourings in which it is true. -/
theorem exists_isLabelling (ν : ι → ℕ) (w : List (Slice ι)) :
    ∃ (L : Type) (o : L) (U : ℕ → ℕ → L), IsLabelling ν w o U := by
  refine ⟨Set (ℕ → ℕ → Prop), ∅, fun k t => {f | IsClosedColouring ν w f ∧ f k t}, ?_, fun t => ?_,
    fun f hf x y _ _ h => ?_, fun f hf x _ h hx => ?_⟩
  · intro k hk
    have key : ∀ s t s' t', (∀ f, IsClosedColouring ν w f → f s t = f s' t') →
        {f | IsClosedColouring ν w f ∧ f s t} = {f | IsClosedColouring ν w f ∧ f s' t'} :=
      fun s t s' t' h => Set.ext fun f => and_congr_right fun hf => iff_of_eq (h f hf)
    refine ⟨fun t ht => key _ _ _ _ fun f hf => (hf.1 k hk).1 t ht,
      fun t ht => key _ _ _ _ fun f hf => (hf.1 k hk).2.1 t ht, ?_⟩
    have h := fun f (hf : IsClosedColouring ν w f) => (hf.1 k hk).2.2
    generalize w[k] = g at *
    cases g with
    | min p => exact key _ _ _ _ h
    | max p => exact key _ _ _ _ h
    | disc p i =>
      exact fun m hm => (Set.eq_empty_of_forall_notMem fun f hf => (h f hf.1 m hm).mpr hf.2).symm
  · exact Set.eq_empty_of_forall_notMem fun f hf => hf.1.2 t hf.2
  · have h₁ := Set.ext_iff.1 h f
    exact ⟨fun hx => (h₁.1 ⟨hf, hx⟩).2, fun hy => (h₁.2 ⟨hf, hy⟩).2⟩
  · exact Set.notMem_empty f (h ▸ (⟨hf, hx⟩ : f ∈ {f | IsClosedColouring ν w f ∧ f x.1 x.2}))

/-- Labels are carried along. -/
theorem IsLabelling.exists_carried {L : Type} {o : L} {U : ℕ → ℕ → L} (hU : IsLabelling ν w o U)
    (h : Carries ν ρ ρ' w w' R) (h' : Carries ν ρ' ρ w' w fun s => flip (R s)) :
    ∃ U', IsLabelling ν w' o U' ∧ ∀ s x x', R s x x' → U' x'.1 x'.2 = U x.1 x.2 := by
  obtain ⟨U', h₁, h₂, h₃⟩ := h.exists_strandColouring (e := fun _ _ => o) hU.isStrandColouring
  have key : ∀ f, IsClosedColouring ν w' f → ∃ f', IsClosedColouring ν w f' ∧
      ∀ s x x', R s x x' → (f x'.1 x'.2 ↔ f' x.1 x.2) := by
    intro f hf
    obtain ⟨f', h₄, h₅, h₆⟩ := h'.exists_strandColouring (e := fun _ _ => False) hf.1
    exact ⟨f', ⟨h₄, fun t => by rw [h₅]; exact hf.2 t⟩,
      fun s x x' hx => (h₆ s x' x hx).symm.to_iff⟩
  refine ⟨U', ⟨h₁, fun t => by rw [h₂]; exact hU.top t, fun f hf x' y' hx' hy' hxy => ?_,
    fun f hf x' hx' hxo => ?_⟩, h₃⟩
  · obtain ⟨f', hf', h₄⟩ := key f hf
    obtain ⟨s, x, hx, hxx⟩ := h.exists_place x' hx'
    obtain ⟨s', y, hy, hyy⟩ := h.exists_place y' hy'
    rw [h₃ s x x' hxx, h₃ s' y y' hyy] at hxy
    rw [h₄ s x x' hxx, h₄ s' y y' hyy]
    exact hU.iff_of_eq f' hf' x y hx hy hxy
  · obtain ⟨f', hf', h₄⟩ := key f hf
    obtain ⟨s, x, hx, hxx⟩ := h.exists_place x' hx'
    rw [h₃ s x x' hxx] at hxo
    rw [h₄ s x x' hxx]
    exact hU.not_of_eq f' hf' x hx hxo

end Labels

/-! ### Marks on closed strings

When the closed strings of a list of slices are labelled, the lowest minimum of each of them is
replaced by a disc with two points, a mark, whose name is the label. -/

section StringMarks

variable {ι L : Type} {K : Type*} {ν : ι → ℕ} {w : List (Slice ι)} {o : L} {U : ℕ → ℕ → L}
  {k : ℕ} {g : Slice ι} {c c' : ℕ → K} {D : ι ⊕ L → ℕ → K} {F : ℕ → ℕ → K}

/-- The minimum at the position `p` of the slice number `k` is the lowest point of a closed
string. -/
def IsLowest (o : L) (U : ℕ → ℕ → L) (k p : ℕ) : Prop :=
  U (k + 1) p ≠ o ∧ ∀ j ≤ k, ∀ t, U j t ≠ U (k + 1) p

open Classical in
/-- The slice number `k`, marked if it is the lowest point of a closed string. -/
def markSlice (o : L) (U : ℕ → ℕ → L) (k : ℕ) : Slice ι → Slice (ι ⊕ L)
  | .min p => if IsLowest o U k p then .disc p (.inr (U (k + 1) p)) else .min p
  | .max p => .max p
  | .disc p i => .disc p (.inl i)

/-- The list of slices in which every closed string is marked at its lowest point. -/
def mark (o : L) (U : ℕ → ℕ → L) (w : List (Slice ι)) : List (Slice (ι ⊕ L)) :=
  w.mapIdx (markSlice o U)

/-- The numbers of marked points of the discs and of the marks. -/
def markValency (ν : ι → ℕ) : ι ⊕ L → ℕ :=
  Sum.elim ν fun _ => 2

/-- Marks do not change the length of a list of slices. -/
@[simp]
theorem length_mark : (mark o U w).length = w.length :=
  List.length_mapIdx

/-- The slices of the marked list are the marked slices. -/
theorem getElem_mark (hk : k < (mark o U w).length) :
    (mark o U w)[k] = markSlice o U k (w[k]'(by simpa using hk)) :=
  List.getElem_mapIdx

/-- A minimum that is the lowest point of a closed string becomes a mark. -/
theorem markSlice_min_pos {p : ℕ} (h : IsLowest o U k p) :
    markSlice o U k (.min p : Slice ι) = .disc p (.inr (U (k + 1) p)) :=
  if_pos h

/-- A minimum that is not the lowest point of a closed string stays a minimum. -/
theorem markSlice_min_neg {p : ℕ} (h : ¬IsLowest o U k p) :
    markSlice o U k (.min p : Slice ι) = .min p :=
  if_neg h

/-- Erasing the mark of a slice gives the slice back. -/
theorem eraseSlice_markSlice (g : Slice ι) : eraseSlice (markSlice o U k g) = g := by
  cases g with
  | min p =>
    by_cases h : IsLowest o U k p
    · rw [markSlice_min_pos h]
      rfl
    · rw [markSlice_min_neg h]
      rfl
  | max p => rfl
  | disc p i => rfl

/-- Erasing the marks gives the list back. -/
theorem erase_mark : erase (mark o U w) = w := by
  refine List.ext_getElem (by simp [erase]) fun k h₁ h₂ => ?_
  simp only [erase, List.getElem_map, getElem_mark, eraseSlice_markSlice]

/-- A list with marks of two points fits together when the list without the marks does. -/
theorem runs_of_runs_erase {κ : Type} {μ : ι ⊕ κ → ℕ} (hX : ∀ i, μ (.inl i) = ν i)
    (hZ : ∀ k, μ (.inr k) = 2) {w : List (Slice (ι ⊕ κ))} {a b : ℕ}
    (h : Runs ν a (erase w) b) : Runs μ a w b := by
  induction w generalizing a with
  | nil => exact h
  | cons g w ih =>
    obtain ⟨h₁, h₂⟩ := h
    rw [pos_eraseSlice, inp_eraseSlice] at h₁
    rw [inp_eraseSlice, out_eraseSlice hX hZ] at h₂
    exact ⟨h₁, ih h₂⟩

/-- The marked list fits together when the list does, with the same numbers of strands. -/
theorem runs_mark {a b : ℕ} (h : Runs ν a w b) : Runs (markValency ν) a (mark o U w) b :=
  runs_of_runs_erase (fun _ => rfl) (fun _ => rfl) (by rwa [erase_mark])

/-- The rule for the gaps at a marked slice. -/
theorem gapRule_markSlice : GapRule (markValency ν) D (markSlice o U k g) c c' ↔
    GapRule ν (fun i => D (.inl i)) g c c' ∧ ∀ p, g = .min p → IsLowest o U k p →
      D (.inr (U (k + 1) p)) 0 = c p ∧ D (.inr (U (k + 1) p)) 1 = c' (p + 1) := by
  cases g with
  | min p =>
    by_cases h : IsLowest o U k p
    · rw [markSlice_min_pos h]
      constructor
      · rintro ⟨h₁, h₂, h₃, h₄⟩
        refine ⟨⟨h₁, h₂, trivial⟩, fun q hq _ => ?_⟩
        obtain rfl := Slice.min_inj.1 hq
        exact ⟨h₃, h₄ 1 one_lt_two⟩
      · rintro ⟨⟨h₁, h₂, -⟩, h₃⟩
        obtain ⟨h₄, h₅⟩ := h₃ p rfl h
        refine ⟨h₁, h₂, h₄, fun m hm => ?_⟩
        change m < 2 at hm
        interval_cases m
        · exact h₄.trans (h₁ p le_rfl).symm
        · exact h₅
    · rw [markSlice_min_neg h]
      refine ⟨fun h₁ => ⟨h₁, fun q hq hq' => ?_⟩, fun h₁ => h₁.1⟩
      obtain rfl := Slice.min_inj.1 hq
      exact absurd hq' h
  | max p => exact ⟨fun h => ⟨h, fun q hq => absurd hq nofun⟩, fun h => h.1⟩
  | disc p i => exact ⟨fun h => ⟨h, fun q hq => absurd hq nofun⟩, fun h => h.1⟩

/-- The rule for the strands at a marked slice, when the points of the mark have one colour. -/
theorem strandRule_markSlice : (StrandRule (markValency ν) D (markSlice o U k g) c c' ∧
    ∀ p, g = .min p → IsLowest o U k p → D (.inr (U (k + 1) p)) 0 = D (.inr (U (k + 1) p)) 1) ↔
    StrandRule ν (fun i => D (.inl i)) g c c' ∧ ∀ p, g = .min p → IsLowest o U k p →
      D (.inr (U (k + 1) p)) 0 = c' p ∧ D (.inr (U (k + 1) p)) 1 = c' p := by
  cases g with
  | min p =>
    by_cases h : IsLowest o U k p
    · rw [markSlice_min_pos h]
      constructor
      · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
        have h₅ : D (.inr (U (k + 1) p)) 0 = c' p := h₃ 0 two_pos
        have h₆ : D (.inr (U (k + 1) p)) 1 = c' (p + 1) := h₃ 1 one_lt_two
        refine ⟨⟨h₁, h₂, h₅.symm.trans ((h₄ p rfl h).trans h₆)⟩, fun q hq _ => ?_⟩
        obtain rfl := Slice.min_inj.1 hq
        exact ⟨h₅, (h₄ p rfl h).symm.trans h₅⟩
      · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
        obtain ⟨h₅, h₆⟩ := h₄ p rfl h
        refine ⟨⟨h₁, h₂, fun m hm => ?_⟩, fun q hq _ => ?_⟩
        · change m < 2 at hm
          interval_cases m
          · exact h₅
          · exact h₆.trans h₃
        · obtain rfl := Slice.min_inj.1 hq
          exact h₅.trans h₆.symm
    · rw [markSlice_min_neg h]
      constructor <;> rintro ⟨h₁, -⟩ <;> refine ⟨h₁, fun q hq hq' => ?_⟩ <;>
      · obtain rfl := Slice.min_inj.1 hq
        exact absurd hq' h
  | max p =>
    constructor <;> rintro ⟨h₁, -⟩ <;> exact ⟨h₁, fun q hq => absurd hq nofun⟩
  | disc p i =>
    constructor <;> rintro ⟨h₁, -⟩ <;> exact ⟨h₁, fun q hq => absurd hq nofun⟩

/-- The colourings of the gaps of the marked list. -/
theorem isGapColouring_mark : IsGapColouring (markValency ν) (mark o U w) D F ↔
    IsGapColouring ν w (fun i => D (.inl i)) F ∧ ∀ k, (hk : k < w.length) → ∀ p, w[k] = .min p →
      IsLowest o U k p → D (.inr (U (k + 1) p)) 0 = F k p ∧
        D (.inr (U (k + 1) p)) 1 = F (k + 1) (p + 1) := by
  simp only [IsGapColouring, length_mark, getElem_mark, gapRule_markSlice, forall_and]

/-- The colourings of the strands of the marked list, when the points of every mark have one
colour. -/
theorem isStrandColouring_mark : (IsStrandColouring (markValency ν) (mark o U w) D F ∧
    ∀ k, (hk : k < w.length) → ∀ p, w[k] = .min p → IsLowest o U k p →
      D (.inr (U (k + 1) p)) 0 = D (.inr (U (k + 1) p)) 1) ↔
    IsStrandColouring ν w (fun i => D (.inl i)) F ∧ ∀ k, (hk : k < w.length) → ∀ p, w[k] = .min p →
      IsLowest o U k p → D (.inr (U (k + 1) p)) 0 = F (k + 1) p ∧
        D (.inr (U (k + 1) p)) 1 = F (k + 1) p := by
  simp only [IsStrandColouring, length_mark, getElem_mark, ← forall_and, strandRule_markSlice]

/-! #### The discs of the marked list -/

/-- The discs of a list of slices are those that stand in one of the slices. -/
theorem mem_discs_iff {i : ι} : i ∈ discs w ↔
    ∃ k, ∃ hk : k < w.length, ∃ p, w[k] = Slice.disc p i := by
  have key : ∀ g : Slice ι, g.name? = some i ↔ ∃ p, g = Slice.disc p i := fun g => by
    cases g with
    | min p => exact iff_of_false nofun nofun
    | max p => exact iff_of_false nofun nofun
    | disc p j =>
      constructor
      · intro h
        exact ⟨p, by rw [Option.some.inj h]⟩
      · rintro ⟨q, hq⟩
        exact congrArg some (Slice.disc_inj.1 hq).2
  simp only [discs, List.mem_filterMap, key]
  constructor
  · rintro ⟨g, hg, p, rfl⟩
    obtain ⟨k, hk, h⟩ := List.getElem_of_mem hg
    exact ⟨k, hk, p, h⟩
  · rintro ⟨k, hk, p, h⟩
    exact ⟨_, List.getElem_mem hk, p, h⟩

/-- The discs of the list. -/
theorem inl_mem_discs_mark {i : ι} : Sum.inl i ∈ discs (mark o U w) ↔ i ∈ discs w := by
  have key : ∀ k (g : Slice ι), (∃ p, markSlice o U k g = Slice.disc p (.inl i)) ↔
      ∃ p, g = Slice.disc p i := fun k g => by
    cases g with
    | min p =>
      by_cases h : IsLowest o U k p
      · rw [markSlice_min_pos h]
        refine iff_of_false ?_ nofun
        rintro ⟨q, hq⟩
        exact absurd (Slice.disc_inj.1 hq).2 nofun
      · rw [markSlice_min_neg h]
        exact iff_of_false nofun nofun
    | max p => exact iff_of_false nofun nofun
    | disc p j =>
      exact exists_congr fun q => Slice.disc_inj.trans
        ((and_congr_right fun _ => Sum.inl_injective.eq_iff).trans Slice.disc_inj.symm)
  simp only [mem_discs_iff, length_mark, getElem_mark, key]

/-- The marks. -/
theorem inr_mem_discs_mark {a : L} : Sum.inr a ∈ discs (mark o U w) ↔
    ∃ k, ∃ hk : k < w.length, ∃ p, w[k] = Slice.min p ∧ IsLowest o U k p ∧ U (k + 1) p = a := by
  have key : ∀ k (g : Slice ι), (∃ p, markSlice o U k g = Slice.disc p (.inr a)) ↔
      ∃ p, g = Slice.min p ∧ IsLowest o U k p ∧ U (k + 1) p = a := fun k g => by
    cases g with
    | min p =>
      by_cases h : IsLowest o U k p
      · rw [markSlice_min_pos h]
        constructor
        · rintro ⟨q, hq⟩
          exact ⟨p, rfl, h, Sum.inr_injective (Slice.disc_inj.1 hq).2⟩
        · rintro ⟨q, hq, -, rfl⟩
          obtain rfl := Slice.min_inj.1 hq
          exact ⟨p, rfl⟩
      · rw [markSlice_min_neg h]
        refine iff_of_false nofun ?_
        rintro ⟨q, hq, h', -⟩
        obtain rfl := Slice.min_inj.1 hq
        exact h h'
    | max p => exact iff_of_false nofun nofun
    | disc p j =>
      refine iff_of_false ?_ nofun
      rintro ⟨q, hq⟩
      exact absurd (Slice.disc_inj.1 hq).2 nofun
  simp only [mem_discs_iff, length_mark, getElem_mark, key]

/-- No disc occurs twice in a list of slices exactly when different slices have different discs. -/
theorem nodup_discs_iff : (discs w).Nodup ↔ ∀ j k, (hj : j < w.length) → (hk : k < w.length) →
    j < k → ∀ p q i, w[j] = Slice.disc p i → w[k] ≠ Slice.disc q i := by
  have key : ∀ g : Slice ι, ∀ i, i ∈ g.name? ↔ ∃ p, g = Slice.disc p i := fun g i => by
    cases g with
    | min p => exact iff_of_false nofun nofun
    | max p => exact iff_of_false nofun nofun
    | disc p j =>
      constructor
      · intro h
        exact ⟨p, by rw [Option.some.inj h]⟩
      · rintro ⟨q, hq⟩
        exact congrArg some (Slice.disc_inj.1 hq).2
  rw [discs, List.Nodup, List.pairwise_filterMap, List.pairwise_iff_getElem]
  simp only [← Option.mem_def, key]
  constructor
  · intro h j k hj hk hjk p q i h₁ h₂
    exact h j k hj hk hjk i ⟨p, h₁⟩ i ⟨q, h₂⟩ rfl
  · rintro h j k hj hk hjk i ⟨p, h₁⟩ _ ⟨q, h₂⟩ rfl
    exact h j k hj hk hjk p q i h₁ h₂

/-- Every disc and every mark occurs once. -/
theorem nodup_discs_mark (hw : (discs w).Nodup) : (discs (mark o U w)).Nodup := by
  rw [nodup_discs_iff] at *
  intro j k hj hk hjk p q i h₁ h₂
  rw [length_mark] at hj hk
  rw [getElem_mark] at h₁ h₂
  have h₃ := eraseSlice_markSlice (o := o) (U := U) (k := j) w[j]
  have h₄ := eraseSlice_markSlice (o := o) (U := U) (k := k) w[k]
  rw [h₁] at h₃
  rw [h₂] at h₄
  cases i with
  | inl i => exact hw j k hj hk hjk p q i h₃.symm h₄.symm
  | inr a =>
    have key : ∀ l p, markSlice o U l (.min p : Slice ι) = .disc p (.inr a) →
        IsLowest o U l p ∧ U (l + 1) p = a := fun l p h => by
      by_cases h' : IsLowest o U l p
      · rw [markSlice_min_pos h'] at h
        exact ⟨h', Sum.inr_injective (Slice.disc_inj.1 h).2⟩
      · rw [markSlice_min_neg h'] at h
        exact absurd h nofun
    rw [← h₃] at h₁
    rw [← h₄] at h₂
    obtain ⟨-, h₅⟩ := key j p h₁
    obtain ⟨h₆, h₇⟩ := key k q h₂
    exact h₆.2 (j + 1) hjk p (h₅.trans h₇.symm)

/-! #### The lowest points of closed strings -/

/-- Below the lowest row there is no closed string. -/
theorem IsLabelling.zero (hU : IsLabelling ν w o U) {b : ℕ} (hw : Runs ν 0 w b) (t : ℕ) :
    U 0 t = o := by
  rw [← hU.isStrandColouring.right hw, hU.top]

/-- Every closed string has a lowest point. -/
theorem IsLabelling.exists_isLowest (hU : IsLabelling ν w o U) {b : ℕ} (hw : Runs ν 0 w b) {a : L}
    (ha : a ≠ o) {j t : ℕ} (hj : j ≤ w.length) (hjt : U j t = a) :
    ∃ k, ∃ hk : k < w.length, ∃ p, w[k] = Slice.min p ∧ IsLowest o U k p ∧ U (k + 1) p = a := by
  classical
  have hex : ∃ j, j ≤ w.length ∧ ∃ t, U j t = a := ⟨j, hj, t, hjt⟩
  obtain ⟨hj, t, hjt⟩ := Nat.find_spec hex
  have hmin := fun i (hi : i < Nat.find hex) => Nat.find_min hex hi
  generalize Nat.find hex = j at *
  cases j with
  | zero => exact absurd ((hU.zero hw t).symm.trans hjt).symm ha
  | succ k =>
    have hnew : ∀ i ≤ k, ∀ t, U i t ≠ a := fun i hi t h =>
      hmin i (Nat.lt_succ_of_le hi) ⟨by omega, t, h⟩
    obtain ⟨h₁, h₂, h₃⟩ := hU.isStrandColouring k hj
    have h₄ : w[k].pos ≤ t := not_lt.1 fun h => hnew k le_rfl t ((h₁ t h).symm.trans hjt)
    have h₅ : t < w[k].pos + w[k].legs ν := not_le.1 fun h => by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
      refine hnew k le_rfl (w[k].pos + s + w[k].inp) ?_
      rw [← h₂ _ (Nat.le_add_right _ _), ← hjt]
      exact congrArg _ (by omega)
    refine ⟨k, hj, ?_⟩
    generalize w[k] = g at *
    cases g with
    | min p =>
      have h₆ : U (k + 1) p = a := by
        change p ≤ t at h₄
        change t < p + 2 at h₅
        obtain rfl | rfl : t = p ∨ t = p + 1 := by omega
        · exact hjt
        · exact h₃.trans hjt
      refine ⟨p, rfl, ⟨h₆ ▸ ha, fun i hi t => h₆ ▸ hnew i hi t⟩, h₆⟩
    | max p =>
      change p ≤ t at h₄
      change t < p + 0 at h₅
      omega
    | disc p i =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h₄
      exact absurd ((h₃ m (by simpa [Slice.pos, Slice.legs] using h₅)).trans hjt).symm ha

end StringMarks

end PlanarSlices
