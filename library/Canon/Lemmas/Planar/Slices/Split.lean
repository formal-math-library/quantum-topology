/-
Cutting a picture along a region.
-/
import Canon.Lemmas.Planar.Slices.Colours

/-!
# Cutting a picture along a region

Discs are turned, and a picture is cut along a region that comes to the top in two places.

## Main definitions

* `PlanarSlices.Colours`: the colours at the discs and at the top belong to a colouring.
* `PlanarSlices.Near`: two gaps at the top lie in one region.

## Main results

* `PlanarSlices.Red.turned`: a full turn of a disc that has been turned before.
* `PlanarSlices.exists_split`: the cut.
-/

open ShadedPlanar

namespace PlanarSlices

/-! ### Discs that close off strands

A disc may be turned, and it may close off as many strands as it has marked points. -/

section Plug

variable {ι : Type} {ν : ι → ℕ}

/-- A list can be reduced above a given list. -/
theorem Red.append_left {w w' : List (Slice ι)} (h : Red ν w w') (u : List (Slice ι)) :
    Red ν (u ++ w) (u ++ w') :=
  (Red.refl ν u).append h

/-- A list can be reduced below a given list. -/
theorem Red.append_right {w w' : List (Slice ι)} (h : Red ν w w') (v : List (Slice ι)) :
    Red ν (w ++ v) (w' ++ v) :=
  h.append (Red.refl ν v)

/-- Nested zigzags are removed. -/
theorem Red.zigzags' (ν : ι → ℕ) (p n : ℕ) : Red ν (mins p n ++ maxes (p + n) n) [] := by
  induction n generalizing p with
  | zero => exact Red.refl ν _
  | succ n ih =>
    have h₁ : Runs ν 0 (mins 0 n) (2 * n) := by
      simpa using runs_mins (ν := ν) (Nat.le_refl 0) n
    refine (Red.at (Red.down_block h₁ (p + 1) 0 (.max 0)) [.min p] (maxes (p + 1 + n) n) ?_
      rfl).trans ((Red.at (Red.zigzag ν p) [] (mins (p + 1) n ++ maxes (p + 1 + n) n) ?_ rfl).trans
        (ih (p + 1)))
    · rw [mins_succ', maxes_succ, show p + (n + 1) + n = p + 1 + 2 * n by omega,
        show p + (n + 1) = p + 1 + n by omega, sh_mins]
      simp [Slice.setPos]
    · rw [sh_mins]
      simp [Slice.setPos]

/-- A turned disc starts from no strand and ends with the strands of the disc. -/
theorem runs_turned (m : ℕ) (i : ι) : Runs ν 0 (turned m i) (ν i) := by
  have h : Runs ν 0 [Slice.disc 0 i] (ν i) := ⟨le_rfl, Nat.zero_add _⟩
  simpa [turnBy, turned] using h.led m

/-- The slices of a plug which is moved to the right. -/
theorem sh_plug (p m : ℕ) (i : ι) : sh p (plug ν m i) =
    sh (p + ν i) (turned m i) ++ maxes p (ν i) := by
  rw [plug, sh_append, sh_sh, sh_maxes, Nat.add_zero]

/-- A plug closes off as many strands as its disc has marked points. -/
theorem runs_plug (m : ℕ) (i : ι) : Runs ν (ν i) (plug ν m i) 0 :=
  ((runs_turned m i).insert le_rfl).append (by
    simpa [Nat.two_mul] using runs_maxes (ν := ν) (Nat.zero_le 0) (ν i))

/-- A turned disc contains no other disc. -/
@[simp]
theorem discs_turned (m : ℕ) (i : ι) : discs (turned m i) = [i] := by
  simp [turned, discs_append, discs_cons, Slice.name?]

/-- A plug contains no disc but the one that closes off the strands. -/
@[simp]
theorem discs_plug (m : ℕ) (i : ι) : discs (plug ν m i) = [i] := by
  simp [plug, discs_append]

/-- A full turn of a disc. -/
theorem Red.disc (ν : ι → ℕ) (p : ℕ) (i : ι) :
    Red ν [.disc p i] (sh p (turned (ν i) i)) := by
  intro a b h
  have h' : p ≤ a ∧ a + ν i = b := h
  have h₁ : Runs ν a (sh p (turned (ν i) i)) b := h'.2 ▸ (runs_turned _ i).insert h'.1
  rw [sh_turned] at h₁ ⊢
  exact ⟨h₁, ((Red.turn_disc ν p i) a b h₁).2.symm⟩

/-- A full turn of a disc that has been turned before. -/
theorem Red.turned (ν : ι → ℕ) (p m : ℕ) (i : ι) : Red ν (sh p (turned m i))
    (mins p (ν i) ++ sh (p + ν i) (turned m i) ++ maxes p (ν i)) := by
  have e₁ := (mins_add (ι := ι) p m (ν i)).symm.trans
    ((congrArg (mins p) (Nat.add_comm _ _)).trans (mins_add p _ m))
  have e₂ := (maxes_add (ι := ι) p m (ν i)).symm.trans
    ((congrArg (maxes p) (Nat.add_comm _ _)).trans (maxes_add p _ m))
  refine Red.at (Red.disc ν (p + m) i) (mins p m) (maxes p m) (by simp [sh_turned]) ?_
  rw [sh_turned, sh_turned, show p + ν i + m = p + m + ν i by omega]
  simp only [List.append_assoc, List.cons_append] at e₁ e₂ ⊢
  rw [← List.append_assoc (mins p m), e₁, e₂, List.append_assoc]

end Plug

/-! ### Cutting a picture along a region

When two gaps at the top of a picture lie in one region, the picture consists of two pictures, one
between the two gaps and one outside, up to exchanges of heights. -/

section Split

variable {ι : Type} {ν : ι → ℕ} {C C' : Type*} {ε : ℕ}

/-- The colours `d` at the discs and `c` at the places above the list `w` of slices, which starts
from no strand, belong to a colouring of `w`. -/
def Colours (ε : ℕ) (ν : ι → ℕ) (w : List (Slice ι)) (d : ι → ℕ → C) (c : ℕ → C) : Prop :=
  ∃ c₀, Col ε ν d w c₀ c

/-- Colourings may be combined place by place. -/
theorem Colours.comp {K : Type*} (F : (K → C) → C') {w : List (Slice ι)} {d : K → ι → ℕ → C}
    {c : K → ℕ → C} (h : ∀ k, Colours ε ν w (d k) (c k)) :
    Colours ε ν w (fun i m => F fun k => d k i m) fun t => F fun k => c k t := by
  choose c₀ h₀ using h
  exact ⟨_, Col.comp F h₀⟩

/-- Two colourings may be combined place by place. -/
theorem Colours.comp₂ (F : C → C → C') {w : List (Slice ι)} {d d' : ι → ℕ → C} {c c' : ℕ → C}
    (h : Colours ε ν w d c) (h' : Colours ε ν w d' c') :
    Colours ε ν w (fun i m => F (d i m) (d' i m)) fun t => F (c t) (c' t) :=
  Colours.comp (K := Bool) (fun f => F (f true) (f false)) (d := fun b => cond b d d')
    (c := fun b => cond b c c') fun b => by cases b <;> assumption

/-- Only the colours of the places above the list matter. -/
theorem Colours.congr_right (hε : ε ≤ 1) {w : List (Slice ι)} {b : ℕ} (hw : Runs ν 0 w b)
    {d : ι → ℕ → C} {c c' : ℕ → C} (h : Colours ε ν w d c) (hc : ∀ t, t + ε ≤ b → c' t = c t) :
    Colours ε ν w d c' := by
  obtain ⟨c₀, h₀⟩ := h
  obtain ⟨x, hx, -⟩ := h₀.congr_right hε hw hc
  exact ⟨x, hx⟩

/-- Only the colours at the discs of the list matter. -/
theorem Colours.congr_discs {w : List (Slice ι)} {d d' : ι → ℕ → C} {c : ℕ → C}
    (h : Colours ε ν w d c) (hd : ∀ i ∈ discs w, d' i = d i) : Colours ε ν w d' c :=
  h.imp fun _ h => h.congr_discs hd

/-- Exchanges of heights keep the colourings of a list. -/
theorem Swap.colours (hε : ε ≤ 1) {w w' : List (Slice ι)} (h : Swap ν w w') (d : ι → ℕ → C)
    (c : ℕ → C) : Colours ε ν w d c ↔ Colours ε ν w' d c :=
  exists_congr fun _ => h.col hε d _ _

/-- Two places above a list of slices, which starts from no strand, lie in one region, or on one
string: no colouring tells them apart. -/
def Near (ε : ℕ) (ν : ι → ℕ) (w : List (Slice ι)) (x y : ℕ) : Prop :=
  ∀ (d : ι → ℕ → Prop) (c : ℕ → Prop), Colours ε ν w d c → (c x ↔ c y)

/-- A place above a list of slices, which starts from no strand, and a boundary interval of a disc
lie in one region, or the place and a marked point lie on one string. -/
def NearDisc (ε : ℕ) (ν : ι → ℕ) (w : List (Slice ι)) (x : ℕ) (i : ι) (m : ℕ) : Prop :=
  ∀ (d : ι → ℕ → Prop) (c : ℕ → Prop), Colours ε ν w d c → (c x ↔ d i m)

/-- The region of a gap, or the string of a strand, is a colouring. -/
theorem colours_near (w : List (Slice ι)) (x : ℕ) :
    Colours ε ν w (NearDisc ε ν w x) (Near ε ν w x) := by
  have h := Colours.comp (ε := ε) (ν := ν) (w := w)
    (K := {k : (ι → ℕ → Prop) × (ℕ → Prop) // Colours ε ν w k.1 k.2})
    (fun f => ∀ k, (k.1.2 x ↔ f k)) (d := fun k => k.1.1) (c := fun k => k.1.2) fun k => k.2
  have e₁ : (NearDisc ε ν w x) = fun i m => ∀ k : {k : (ι → ℕ → Prop) × (ℕ → Prop) //
      Colours ε ν w k.1 k.2}, (k.1.2 x ↔ k.1.1 i m) :=
    funext fun i => funext fun m => propext ⟨fun h k => h _ _ k.2, fun h d c hc => h ⟨(d, c), hc⟩⟩
  have e₂ : (Near ε ν w x) = fun t => ∀ k : {k : (ι → ℕ → Prop) × (ℕ → Prop) //
      Colours ε ν w k.1 k.2}, (k.1.2 x ↔ k.1.2 t) :=
    funext fun t => propext ⟨fun h k => h _ _ k.2, fun h d c hc => h ⟨(d, c), hc⟩⟩
  rw [e₁, e₂]
  exact h

/-- A place lies in its own region. -/
theorem Near.refl (w : List (Slice ι)) (x : ℕ) : Near ε ν w x x :=
  fun _ _ _ => Iff.rfl

/-- Lying in one region, or on one string, is a symmetric relation of places. -/
theorem Near.symm {w : List (Slice ι)} {x y : ℕ} (h : Near ε ν w x y) : Near ε ν w y x :=
  fun d c hc => (h d c hc).symm

/-- Lying in one region, or on one string, is a transitive relation of places. -/
theorem Near.trans {w : List (Slice ι)} {x y z : ℕ} (h : Near ε ν w x y) (h' : Near ε ν w y z) :
    Near ε ν w x z :=
  fun d c hc => (h d c hc).trans (h' d c hc)

/-- Exchanges of heights keep the relation of places to lie in one region or on one string. -/
theorem Swap.near (hε : ε ≤ 1) {w w' : List (Slice ι)} (h : Swap ν w w') {x y : ℕ} :
    Near ε ν w x y ↔ Near ε ν w' x y := by
  simp only [Near, h.colours hε]

/-! #### The cut -/

/-- Up to exchanges of heights, the list `w` of slices, which starts from no strand, consists of two
such lists. The second one ends with `k` strands and is put into the gap `g` of the first one. -/
def Split (ν : ι → ℕ) (w : List (Slice ι)) (g k : ℕ) : Prop :=
  ∃ u v a, Runs ν 0 u a ∧ Runs ν 0 v k ∧ g ≤ a ∧ Swap ν w (u ++ sh g v)

/-- A slice on the far left fits between the strands that enter it and those that leave it. -/
theorem runs_slice (ν : ι → ℕ) (s : Slice ι) : Runs ν s.inp [s.setPos 0] (s.legs ν) := by
  simp [Runs, pos_setPos, inp_setPos, out_setPos]

/-- A slice on the far left, moved to the right by `p` strands, is the slice at the position `p`. -/
theorem sh_slice (s : Slice ι) (p : ℕ) : sh p [s.setPos 0] = [s.setPos p] := by
  simp [Slice.shift, pos_setPos]

namespace Split

variable {w : List (Slice ι)} {g k : ℕ}

/-- A slice on the right of the inner part belongs to the outer part. -/
theorem snoc_right (h : Split ν w g k) (s : Slice ι) {b : ℕ} (hw : Runs ν 0 (w ++ [s]) b)
    (hs : g + k ≤ s.pos) : Split ν (w ++ [s]) g k := by
  obtain ⟨u, v, a, hu, hv, hg, h⟩ := h
  obtain ⟨b', hw', hs', -⟩ := runs_append.1 hw
  have h₁ : Runs ν a (sh g v) (a + k) := hv.insert hg
  obtain rfl := hw'.eq ((h.runs_iff _ _).2 (hu.append h₁))
  refine ⟨u ++ [s.setPos (s.pos - k)], v, a - s.inp + s.legs ν, hu.append ⟨?_, ?_⟩, hv, ?_, ?_⟩
  · simp only [pos_setPos, inp_setPos]
    omega
  · simp only [inp_setPos, out_setPos]
    rfl
  · omega
  · have h₂ := (Swap.slice hv s g (s.pos - g - k)).append_left u
    rw [show g + k + (s.pos - g - k) = s.pos by omega, setPos_pos,
      show g + 0 + (s.pos - g - k) = s.pos - k by omega] at h₂
    exact (h.append_right [s]).trans (by simpa using h₂)

/-- A slice on the left of the inner part belongs to the outer part. -/
theorem snoc_left (h : Split ν w g k) (s : Slice ι) (hs : s.pos + s.inp ≤ g) :
    Split ν (w ++ [s]) (g - s.inp + s.legs ν) k := by
  obtain ⟨u, v, a, hu, hv, hg, h⟩ := h
  refine ⟨u ++ [s], v, a - s.inp + s.legs ν, hu.append ⟨by omega, rfl⟩, hv, by omega, ?_⟩
  have h₂ := (Swap.block (runs_slice ν s) v s.pos (g - s.inp - s.pos)).symm.append_left u
  rw [sh_slice, setPos_pos, show s.pos + s.inp + (g - s.inp - s.pos) = g by omega,
    show s.pos + s.legs ν + (g - s.inp - s.pos) = g - s.inp + s.legs ν by omega] at h₂
  exact (h.append_right [s]).trans (by simpa using h₂)

/-- A slice on the strands of the inner part belongs to the inner part. -/
theorem snoc_inside (h : Split ν w g k) (s : Slice ι) (hs : g ≤ s.pos)
    (hs' : s.pos + s.inp ≤ g + k) : Split ν (w ++ [s]) g (k - s.inp + s.legs ν) := by
  obtain ⟨u, v, a, hu, hv, hg, h⟩ := h
  refine ⟨u, v ++ [s.setPos (s.pos - g)], a, hu, hv.append ⟨?_, ?_⟩, hg, ?_⟩
  · simp only [pos_setPos, inp_setPos]
    omega
  · simp only [inp_setPos, out_setPos]
    rfl
  · have h₁ : sh g [s.setPos (s.pos - g)] = [s] := by
      rw [sh_cons, Slice.shift, pos_setPos, setPos_setPos, Nat.add_sub_cancel' hs, setPos_pos]
      rfl
    rw [sh_append, h₁, ← List.append_assoc]
    exact h.append_right [s]

/-- Every list is split into itself and the empty list. -/
theorem refl (w : List (Slice ι)) {b : ℕ} (hw : Runs ν 0 w b) (hg : g ≤ b) : Split ν w g 0 :=
  ⟨w, [], b, hw, rfl, hg, by simpa using Swap.refl w⟩

end Split

/-- A colouring of the outer part extends to the inner part with one colour. -/
theorem Colours.outer (hε : ε ≤ 1) {u v : List (Slice ι)} {k g : ℕ} (hv : Runs ν 0 v k)
    (hd : (discs u).Disjoint (discs v)) {d : ι → ℕ → C} {c : ℕ → C} (h : Colours ε ν u d c) (α : C)
    (hα : ε = 0 → c g = α) : ∃ d' c', Colours ε ν (u ++ sh g v) d' c' ∧
      (∀ i ∈ discs u, d' i = d i) ∧ (∀ i ∈ discs v, ∀ m, d' i m = α) ∧
      (∀ t, t + ε ≤ g → c' t = c t) ∧
      (∀ t, t + ε ≤ k → c' (g + t) = α) ∧ ∀ t, c' (g + k + t) = c (g + t) := by
  classical
  obtain ⟨c₀, h₀⟩ := h
  obtain ⟨y, h₁, h₂⟩ := exists_col_const (x := fun t => c (g + t)) hε α hv fun t ht => by
    obtain ⟨rfl, rfl⟩ : t = 0 ∧ ε = 0 := by omega
    exact hα rfl
  have h₃ := h₁.right hv
  obtain ⟨c', k₁, k₂⟩ : ∃ c' : ℕ → C, (∀ t < g, c' t = c t) ∧ ∀ t, c' (g + t) = y t :=
    ⟨fun t => if t < g then c t else y (t - g), fun t ht => if_pos ht, fun t => by simp⟩
  have k₃ : ∀ t, t + ε ≤ g → c' t = c t := fun t ht => by
    rcases Nat.lt_or_ge t g with h | h
    · exact k₁ t h
    · obtain ⟨rfl, rfl⟩ : t = g ∧ ε = 0 := by omega
      exact (k₂ 0).trans ((h₂ 0 (by omega)).trans (hα rfl).symm)
  refine ⟨fun i m => if i ∈ discs v then α else d i m, c', ⟨c₀, col_append.2 ⟨c, ?_, ?_⟩⟩,
    fun i hi => funext fun m => if_neg (hd hi), fun i hi m => if_pos hi, k₃, fun t ht => ?_,
    fun t => ?_⟩
  · exact h₀.congr_discs fun i hi => funext fun m => if_neg (hd hi)
  · refine (col_sh hε).2 ⟨k₃, ?_⟩
    simp only [k₂]
    exact h₁.congr_discs fun i hi => funext fun m => if_pos hi
  · rw [k₂, h₂ t ht]
  · rw [Nat.add_assoc, k₂, h₃, Nat.zero_add]

/-- Gaps outside the inner part that lie in one region lie in one region of the outer part. -/
theorem Near.outer {u v : List (Slice ι)} {k g x y x' y' : ℕ} (hv : Runs ν 0 v k)
    (hd : (discs u).Disjoint (discs v)) (h : Near 0 ν (u ++ sh g v) x' y')
    (hx : x' = x ∧ x ≤ g ∨ x' = x + k ∧ g ≤ x) (hy : y' = y ∧ y ≤ g ∨ y' = y + k ∧ g ≤ y) :
    Near 0 ν u x y := by
  intro d c hc
  obtain ⟨d', c', h₁, -, -, h₂, -, h₃⟩ := hc.outer (by omega) hv hd (g := g) (c g) fun _ => rfl
  have key : ∀ z z', z' = z ∧ z ≤ g ∨ z' = z + k ∧ g ≤ z → c' z' = c z := by
    rintro z z' (⟨rfl, hz⟩ | ⟨rfl, hz⟩)
    · exact h₂ _ hz
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hz
      rw [← h₃]
      exact congrArg c' (by omega)
  rw [← key x x' hx, ← key y y' hy]
  exact h d' c' h₁

/-- A colouring of the regions extends to a minimum or a disc, with any colours between the new
strands. -/
theorem Colours.snoc {u : List (Slice ι)} {s : Slice ι} (hs : s.inp = 0)
    (hi : ∀ i, s.name? = some i → i ∉ discs u) {d : ι → ℕ → C} {c : ℕ → C}
    (h : Colours 0 ν u d c) (f : ℕ → C) : ∃ d' c', Colours 0 ν (u ++ [s]) d' c' ∧
      (∀ t ≤ s.pos, c' t = c t) ∧ (∀ t, s.pos < t → t < s.pos + s.legs ν → c' t = f t) ∧
      ∀ t, s.pos ≤ t → c' (t + s.legs ν) = c t := by
  classical
  obtain ⟨c', k₁, k₂, k₃⟩ : ∃ c' : ℕ → C, (∀ t ≤ s.pos, c' t = c t) ∧
      (∀ t, s.pos < t → t < s.pos + s.legs ν → c' t = f t) ∧
      ∀ t, s.pos ≤ t → c' (t + s.legs ν) = c t := by
    refine ⟨fun t => if t ≤ s.pos then c t else if t < s.pos + s.legs ν then f t else
      c (t - s.legs ν), fun t ht => if_pos ht, fun t ht ht' => ?_, fun t ht => ?_⟩
    · simp only
      rw [if_neg (by omega), if_pos ht']
    · simp only
      split_ifs
      · exact congrArg c (by omega)
      · omega
      · exact congrArg c (by omega)
  refine ⟨fun i m => if s.name? = some i then c' (s.pos + m) else d i m, c', ?_, k₁, k₂, k₃⟩
  obtain ⟨c₀, h₀⟩ := h
  refine ⟨c₀, col_append.2 ⟨c,
    h₀.congr_discs fun i hi' => funext fun m => if_neg fun h => hi i h hi',
    col_singleton.2 ⟨k₁, fun t ht => by rw [k₃ t ht, hs, Nat.add_zero], ?_⟩⟩⟩
  cases s with
  | min p => exact (k₁ p le_rfl).trans (k₃ p le_rfl).symm
  | max p => exact absurd hs (by simp [Slice.inp])
  | disc p i =>
    intro k hk
    simp only [Slice.name?, if_true, Slice.pos]
    rcases Nat.lt_or_ge k (ν i) with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain rfl : k = ν i := by omega
      rw [Nat.mod_self]
      exact (k₃ p le_rfl).trans (k₁ p le_rfl).symm

/-- A colouring of the regions with one colour on both sides of two neighbouring strands extends to
a maximum that joins them. -/
theorem Colours.snoc_max {u : List (Slice ι)} {p : ℕ} {d : ι → ℕ → C} {c : ℕ → C}
    (h : Colours 0 ν u d c) (hp : c p = c (p + 2)) :
    Colours 0 ν (u ++ [.max p]) d fun t => if t ≤ p then c t else c (t + 2) := by
  obtain ⟨c₀, h₀⟩ := h
  refine ⟨c₀, col_append.2 ⟨c, h₀, col_singleton.2 ⟨fun t ht => if_pos ht, fun t ht => ?_, hp⟩⟩⟩
  have ht' : p ≤ t := ht
  show (if t ≤ p then c t else c (t + 2)) = c (t + 2)
  split_ifs with h
  · obtain rfl : t = p := by omega
    exact hp
  · rfl

/-- Two pictures put side by side into a gap of a third one. -/
theorem Split.of_three {w u v v' : List (Slice ι)} {a g k k' : ℕ} (hu : Runs ν 0 u a)
    (hv : Runs ν 0 v k) (hv' : Runs ν 0 v' k') (hg : g ≤ a)
    (h : Swap ν w (u ++ sh g v ++ sh (g + k) v')) :
    Split ν w g k ∧ Split ν w (g + k) k' ∧ Split ν w g (k + k') := by
  refine ⟨⟨u ++ sh g v', v, a + k', hu.append (hv'.insert hg), hv, by omega, ?_⟩,
    ⟨u ++ sh g v, v', a + k, hu.append (hv.insert hg), hv', by omega, h⟩,
    ⟨u, v ++ sh k v', a, hu, hv.append (hv'.insert le_rfl), hg, ?_⟩⟩
  · have := (Swap.block hv v' g 0).append_left u
    exact h.trans (by simpa using this)
  · rwa [sh_append, sh_sh, ← List.append_assoc]

/-- When two gaps at the top of a picture lie in one region, the picture is cut into the part
between these gaps and the part outside. -/
theorem exists_split {w : List (Slice ι)} {b g k : ℕ} (hw : Runs ν 0 w b) (hd : (discs w).Nodup)
    (h : Near 0 ν w g (g + k)) (hk : g + k ≤ b) : Split ν w g k := by
  induction hn : w.length using Nat.strong_induction_on generalizing w b g k with
  | _ n ih =>
  subst hn
  -- the part outside a cut is shorter
  have hcut : ∀ {x l : ℕ}, l ≠ 0 → Split ν w x l → ∃ u v a, Runs ν 0 u a ∧ Runs ν 0 v l ∧ x ≤ a ∧
      a + l = b ∧ Swap ν w (u ++ sh x v) ∧ u.length < w.length ∧ (discs u).Nodup ∧
      (discs u).Disjoint (discs v) := by
    rintro x l hl ⟨u, v, a, hu, hv, hx, h⟩
    have h₁ : Runs ν a (sh x v) (a + l) := hv.insert hx
    have h₂ := h.perm_discs.nodup_iff.1 hd
    rw [discs_append, discs_sh] at h₂
    refine ⟨u, v, a, hu, hv, hx, ((h.runs_iff _ _).2 (hu.append h₁)).eq hw, h, ?_,
      h₂.of_append_left, List.disjoint_of_nodup_append h₂⟩
    rw [h.length_eq, List.length_append, length_sh]
    have : v ≠ [] := by rintro rfl; exact hl hv.symm
    have := List.length_pos_iff.2 this
    omega
  have hA : ∀ {x l l' : ℕ}, l ≠ 0 → Split ν w x l → Near 0 ν w x (x + l + l') → x + l + l' ≤ b →
      Split ν w (x + l) l' ∧ Split ν w x (l + l') := by
    intro x l l' hl h₁ h₂ h₃
    obtain ⟨u, v, a, hu, hv, hx, ha, hs, hlen, hdu, hduv⟩ := hcut hl h₁
    have h₄ : Near 0 ν u x (x + l') := ((hs.near (by omega)).1 h₂).outer hv hduv
      (Or.inl ⟨rfl, le_rfl⟩) (Or.inr ⟨by omega, by omega⟩)
    obtain ⟨u₂, v₂, a₂, hu₂, hv₂, hx₂, hs₂⟩ := ih _ hlen hu hdu h₄ (by omega) rfl
    have h₅ := Split.of_three hu₂ hv hv₂ hx₂ (w := w) (g := x) <|
      (hs.trans (hs₂.append_right _)).trans <| by
        have := (Swap.block hv v₂ x 0).symm.append_left u₂
        simpa using this
    exact h₅.2
  have hB : ∀ {x l l' : ℕ}, l' ≠ 0 → Split ν w (x + l) l' → Near 0 ν w x (x + l + l') →
      Split ν w x l := by
    intro x l l' hl h₁ h₂
    obtain ⟨u, v, a, hu, hv, hx, ha, hs, hlen, hdu, hduv⟩ := hcut hl h₁
    have h₄ : Near 0 ν u x (x + l) := ((hs.near (by omega)).1 h₂).outer hv hduv
      (Or.inl ⟨rfl, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
    obtain ⟨u₂, v₂, a₂, hu₂, hv₂, hx₂, hs₂⟩ := ih _ hlen hu hdu h₄ hx rfl
    exact (Split.of_three hu₂ hv₂ hv hx₂ (hs.trans (hs₂.append_right _))).1
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · exact Split.refl w hw hk
  rcases w.eq_nil_or_concat with rfl | ⟨u, s, rfl⟩
  · cases hw
    omega
  rw [List.concat_eq_append] at *
  obtain ⟨b₁, hu, hs, hb⟩ := runs_append.1 hw
  rw [discs_append] at hd
  have hdu := hd.of_append_left
  have hsu : ∀ i, s.name? = some i → i ∉ discs u := fun i hi h =>
    List.disjoint_of_nodup_append hd h (by rw [discs_cons, hi]; simp)
  have hs' : s.pos + s.inp ≤ b₁ := hs
  have hb' : b₁ - s.inp + s.legs ν = b := hb
  -- gaps that already lie in one region below the last slice
  have hE : ∀ {x l x' y' : ℕ}, x + l ≤ b → (x' = x ∧ x ≤ s.pos ∨ x' + s.legs ν = x + s.inp ∧
      s.pos + s.legs ν ≤ x) → (y' = x + l ∧ x + l ≤ s.pos ∨ y' + s.legs ν = x + l + s.inp ∧
      s.pos + s.legs ν ≤ x + l) → Near 0 ν u x' y' → Split ν (u ++ [s]) x l := by
    intro x l x' y' hl hx hy h
    have ih' := fun {g k : ℕ} => ih u.length (by simp) (g := g) (k := k) hu hdu
    rcases hx with ⟨rfl, hx⟩ | ⟨hx', hx⟩ <;> rcases hy with ⟨rfl, hy⟩ | ⟨hy', hy⟩
    · exact (ih' h (by omega) rfl).snoc_right s hw hy
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show x' ≤ y' by omega)
      have := (ih' h (by omega) rfl).snoc_inside s hx (by omega)
      rwa [show j - s.inp + s.legs ν = l by omega] at this
    · obtain rfl : l = 0 := by omega
      exact Split.refl _ hw hl
    · obtain rfl : y' = x' + l := by omega
      have := (ih' h (by omega) rfl).snoc_left s (by omega)
      rwa [show x' - s.inp + s.legs ν = x by omega] at this
  have hconst : ∀ α : Prop, ∃ d c, Colours 0 ν u d c ∧ ∀ t ≤ b₁, c t = α := fun α => by
    obtain ⟨y, h₁, h₂⟩ := exists_col_const (ε := 0) (x := fun _ => α) (by omega) α hu
      fun _ _ => rfl
    exact ⟨_, y, ⟨_, h₁⟩, h₂⟩
  by_cases hinp : s.inp = 0
  · have key : ∀ {d d' : ι → ℕ → Prop} {c c' : ℕ → Prop}, (∀ t ≤ s.pos, c' t = c t) →
        (∀ t, s.pos ≤ t → c' (t + s.legs ν) = c t) → ∀ {z z'}, (z' = z ∧ z ≤ s.pos ∨
        z' + s.legs ν = z + s.inp ∧ s.pos + s.legs ν ≤ z) → c' z = c z' := by
      rintro d d' c c' h₁ h₂ z z' (⟨rfl, hz⟩ | ⟨hz', hz⟩)
      · exact h₁ _ hz
      · rw [← h₂ z' (by omega)]
        exact congrArg c' (by omega)
    by_cases hg : g ≤ s.pos ∨ s.pos + s.legs ν ≤ g
    · obtain ⟨x', hx'⟩ : ∃ x', x' = g ∧ g ≤ s.pos ∨ x' + s.legs ν = g + s.inp ∧
          s.pos + s.legs ν ≤ g := by
        rcases hg with hg | hg
        · exact ⟨g, Or.inl ⟨rfl, hg⟩⟩
        · exact ⟨g - s.legs ν, Or.inr ⟨by omega, hg⟩⟩
      by_cases hg' : g + k ≤ s.pos ∨ s.pos + s.legs ν ≤ g + k
      · obtain ⟨y', hy'⟩ : ∃ y', y' = g + k ∧ g + k ≤ s.pos ∨ y' + s.legs ν = g + k + s.inp ∧
            s.pos + s.legs ν ≤ g + k := by
          rcases hg' with hg' | hg'
          · exact ⟨g + k, Or.inl ⟨rfl, hg'⟩⟩
          · exact ⟨g + k - s.legs ν, Or.inr ⟨by omega, hg'⟩⟩
        refine hE hk hx' hy' fun d c hc => ?_
        obtain ⟨d', c', h₁, h₂, -, h₃⟩ := hc.snoc hinp hsu fun _ => True
        rw [← key (d := d) (d' := d') h₂ h₃ hx', ← key (d := d) (d' := d') h₂ h₃ hy']
        exact h d' c' h₁
      · obtain ⟨d, c, hc, hc'⟩ := hconst True
        obtain ⟨d', c', h₁, h₂, h₃, h₄⟩ := hc.snoc hinp hsu fun _ => False
        have h₅ := h d' c' h₁
        rw [key (d := d) (d' := d') h₂ h₄ hx', hc' _ (by omega), h₃ _ (by omega) (by omega)] at h₅
        exact (h₅.1 trivial).elim
    · obtain ⟨d, c, hc, hc'⟩ := hconst False
      obtain ⟨d', c', h₁, h₂, h₃, h₄⟩ := hc.snoc hinp hsu fun t => t = g
      have h₅ := h d' c' h₁
      rw [h₃ _ (by omega) (by omega)] at h₅
      by_cases hg' : s.pos + s.legs ν ≤ g + k
      · have := h₄ (g + k - s.legs ν) (by omega)
        rw [show g + k - s.legs ν + s.legs ν = g + k by omega, hc' _ (by omega)] at this
        exact (this ▸ h₅.1 rfl).elim
      · rw [h₃ _ (by omega) (by omega)] at h₅
        exact absurd (h₅.1 rfl) (by omega)
  · obtain ⟨p, rfl⟩ : ∃ p, s = .max p := by
      cases s with
      | min p => exact absurd rfl hinp
      | max p => exact ⟨p, rfl⟩
      | disc p i => exact absurd rfl hinp
    simp only [Slice.pos, Slice.inp, Slice.legs, Nat.add_zero] at hE hs' hb'
    have hlift : ∀ x, ∃ x', (x' = x ∧ x ≤ p ∨ x' = x + 2 ∧ p ≤ x) ∧
        (if x ≤ p then x else x + 2) = x' := fun x => by
      by_cases hx : x ≤ p
      · exact ⟨x, Or.inl ⟨rfl, hx⟩, if_pos hx⟩
      · exact ⟨x + 2, Or.inr ⟨rfl, by omega⟩, if_neg hx⟩
    -- gaps in one region below the maximum are in one region above it
    have hN : ∀ {x y x' y' : ℕ}, (x' = x ∧ x ≤ p ∨ x' = x + 2 ∧ p ≤ x) →
        (y' = y ∧ y ≤ p ∨ y' = y + 2 ∧ p ≤ y) → Near 0 ν u x' y' →
        Near 0 ν (u ++ [.max p]) x y := by
      rintro x y x' y' hx hy h d c ⟨c₀, h₀⟩
      obtain ⟨c₁, h₁, h₂⟩ := col_append.1 h₀
      obtain ⟨h₂, h₃, -⟩ := col_singleton.1 h₂
      have key : ∀ {z z' : ℕ}, (z' = z ∧ z ≤ p ∨ z' = z + 2 ∧ p ≤ z) → c z = c₁ z' := by
        rintro z z' (⟨rfl, hz⟩ | ⟨rfl, hz⟩)
        · exact h₂ _ hz
        · exact h₃ _ hz
      rw [key hx, key hy]
      exact h d c₁ ⟨c₀, h₁⟩
    obtain ⟨x', hx', ex⟩ := hlift g
    obtain ⟨y', hy', ey⟩ := hlift (g + k)
    have hf := (colours_near (ε := 0) (ν := ν) u x').comp₂
      (fun a b => a ∨ (Near 0 ν u x' p ∨ Near 0 ν u x' (p + 2)) ∧ b)
      ((colours_near u p).comp₂ (· ∨ ·) (colours_near u (p + 2)))
    have hf' := h _ _ (hf.snoc_max (p := p) (propext ?_))
    · rw [← apply_ite (fun t => Near 0 ν u x' t ∨ (Near 0 ν u x' p ∨ Near 0 ν u x' (p + 2)) ∧
        (Near 0 ν u p t ∨ Near 0 ν u (p + 2) t)), ex, ← apply_ite (fun t => Near 0 ν u x' t ∨
        (Near 0 ν u x' p ∨ Near 0 ν u x' (p + 2)) ∧ (Near 0 ν u p t ∨ Near 0 ν u (p + 2) t)),
        ey] at hf'
      rcases hf'.1 (Or.inl (Near.refl _ _)) with h₁ | ⟨h₁, h₂⟩
      · exact hE hk hx' hy' h₁
      obtain ⟨q, hq, hxq⟩ : ∃ q, (q = p ∧ p ≤ p ∨ q = p + 2 ∧ p ≤ p) ∧ Near 0 ν u x' q :=
        h₁.elim (fun h => ⟨p, Or.inl ⟨rfl, le_rfl⟩, h⟩) fun h => ⟨p + 2, Or.inr ⟨rfl, le_rfl⟩, h⟩
      obtain ⟨r, hr, hry⟩ : ∃ r, (r = p ∧ p ≤ p ∨ r = p + 2 ∧ p ≤ p) ∧ Near 0 ν u r y' :=
        h₂.elim (fun h => ⟨p, Or.inl ⟨rfl, le_rfl⟩, h⟩) fun h => ⟨p + 2, Or.inr ⟨rfl, le_rfl⟩, h⟩
      rcases Nat.lt_trichotomy p g with hg | rfl | hg
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hg.le
        exact (hA (by omega) (hE (by omega) hq hx' hxq.symm) ((hN hq hx' hxq.symm).trans h) hk).1
      · exact hE hk hr hy' hry
      · rcases Nat.lt_trichotomy p (g + k) with hg' | rfl | hg'
        · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hg.le
          obtain ⟨l', hl'⟩ := Nat.exists_eq_add_of_le hg'.le
          have := (hA (l' := l') (by omega) (hE (by omega) hx' hq hxq) (hl' ▸ h) (by omega)).2
          rwa [show l + l' = k by omega] at this
        · exact hE hk hx' hq hxq
        · obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hg'.le
          exact hB (by omega) (hE (by omega) hy' hr hry.symm) (hN hx' hq hxq)
    · constructor
      · exact fun h => Or.inr ⟨h.elim Or.inl And.left, Or.inr (Near.refl _ _)⟩
      · exact fun h => Or.inr ⟨h.elim Or.inr And.left, Or.inl (Near.refl _ _)⟩

end Split

end PlanarSlices
