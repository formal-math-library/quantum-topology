/-
The value of a labelled tangle in a calculus of cups, caps and insertions.
-/
import Canon.Lemmas.PlanarAlgebra.SubfactorLink.Slices
import Canon.Lemmas.PlanarAlgebra.Isotopy
import Canon.PlanarAlgebra.Star

/-!
# Labelled tangles in a calculus of cups, caps and insertions

A labelled tangle is cut into slices, read from the top to the bottom.  Once each label of a
`k`-box is given a box with `k + k` points, a slice acts on the boxes below it: a cup creates two
points, a cap joins two and a labelled box acts on `k` of them.  A list of slices acts by the
composite, the top slice last, and its value is its action on nested cups.  This file shows that
the value depends on the tangle only.

## Main definitions and results

* `PlanarEmbedding.SliceCalculus.tangleOp`: the action of a list of slices.
* `PlanarEmbedding.SliceCalculus.tangleOp_shift`: a list of slices acts as the box that is its
  value.
* `PlanarEmbedding.StarCalculus.tangleVal`: the value of a tangle.
* `PlanarEmbedding.StarCalculus.tangleVal_star`: the value of the adjoint tangle.
-/

noncomputable section

namespace PlanarEmbedding

open PlanarAlgebraB (Slice Valid TangleB)

universe u

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)] {L : ℕ → Type u}

/-- The shading used for tangles is the shading of the calculus. -/
theorem tangleShade_eq (s : Bool) (i : ℕ) : PlanarAlgebraB.shade s i = shade s i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg not ih

/-- The two edges of a valid list of slices have numbers of end points of the same parity. -/
theorem even_of_valid {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) :
    Even (a + b) := by
  induction w generalizing a with
  | nil => exact ⟨a, congrArg (a + ·) h.symm⟩
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    obtain ⟨e, he⟩ := ih hw
    have htop := hg.pos_add_top_le
    have hp : Even (g.top + g.bot) := by
      rcases g with ⟨i, (_ | _) | x⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨x.1, rfl⟩
    obtain ⟨d, hd⟩ := hp
    exact ⟨e + g.top - d, by omega⟩

namespace SliceCalculus

variable (K : SliceCalculus W) (x : ∀ k, L k → W false) {s t : Bool}

/-- The action of a slice on the boxes below it. -/
def tangleSliceOp : Slice L → W s →ₗ[ℂ] W s
  | (i, Sum.inl false) => K.cup i
  | (i, Sum.inl true) => K.cap i
  | (i, Sum.inr ⟨k, l⟩) => K.actAt i k k (x k l)

/-- The action of a list of slices read from the top, the last slice acting first. -/
def tangleOp : List (Slice L) → W s →ₗ[ℂ] W s
  | [] => LinearMap.id
  | g :: w => K.tangleSliceOp x g ∘ₗ tangleOp w

/-- No slices act as the identity. -/
@[simp] theorem tangleOp_nil (y : W s) : K.tangleOp x [] y = y := rfl

/-- A list of slices acts by its tail followed by the top slice. -/
@[simp] theorem tangleOp_cons (g : Slice L) (w : List (Slice L)) (y : W s) :
    K.tangleOp x (g :: w) y = K.tangleSliceOp x g (K.tangleOp x w y) := rfl

/-- A concatenation acts as a composite. -/
theorem tangleOp_append (u v : List (Slice L)) (y : W s) :
    K.tangleOp x (u ++ v) y = K.tangleOp x u (K.tangleOp x v y) := by
  induction u with
  | nil => rfl
  | cons g u ih => rw [List.cons_append, tangleOp_cons, ih, tangleOp_cons]

variable {x} (hx : ∀ k l, x k l ∈ K.gr false (k + k))

include hx in
/-- A slice acts as a box at every position with the same shading where it fits. -/
theorem exists_actAt {a : ℕ} {g : Slice L} (hg : g.Fits s a) :
    ∃ (t : Bool) (z : W t), t = shade s g.pos ∧ z ∈ K.gr t (g.top + g.bot) ∧
      Even (g.top + g.bot) ∧ ∀ (s' : Bool) (i' a' : ℕ), t = shade s' i' →
        Slice.Fits s' a' ((i', g.2) : Slice L) → ∀ y ∈ K.gr s' (a' - g.top + g.bot),
          K.tangleSliceOp x ((i', g.2) : Slice L) y = K.actAt i' g.top g.bot z y := by
  rcases g with ⟨i, (_ | _) | ⟨k, l⟩⟩
  · refine ⟨_, _, rfl, K.arc_mem _, ⟨1, rfl⟩, fun s' i' a' ht hf y hy => ?_⟩
    change i' + 2 ≤ a' at hf
    change y ∈ K.gr s' (a' - 2 + 0) at hy
    rw [show shade s (Slice.pos (L := L) (i, Sum.inl false)) = shade s' i' from ht]
    exact K.cup_eq_actAt hy (by omega)
  · refine ⟨_, _, rfl, K.arc_mem _, ⟨1, rfl⟩, fun s' i' a' ht hf y hy => ?_⟩
    change i' ≤ a' at hf
    change y ∈ K.gr s' (a' - 0 + 2) at hy
    rw [show shade s (Slice.pos (L := L) (i, Sum.inl true)) = shade s' i' from ht]
    exact K.cap_eq_actAt (r := a' - i') (K.mem_of_eq hy (by omega))
  · exact ⟨false, x k l, hg.2.symm.trans (tangleShade_eq _ _), hx k l, ⟨k, rfl⟩,
      fun _ _ _ _ _ _ _ => rfl⟩

include hx in
/-- A slice acts as a box where it stands and at every other position of the same shading. -/
theorem exists_actAt_self {a : ℕ} {g : Slice L} (hg : g.Fits s a) :
    ∃ (t : Bool) (z : W t), t = shade s g.pos ∧ z ∈ K.gr t (g.top + g.bot) ∧
      Even (g.top + g.bot) ∧
      (∀ a', g.Fits s a' → ∀ y ∈ K.gr s (a' - g.top + g.bot),
        K.tangleSliceOp x g y = K.actAt g.pos g.top g.bot z y) ∧
      ∀ (s' : Bool) (p a' : ℕ), t = shade s' (p + g.pos) → (g.shift p).Fits s' a' →
        ∀ y ∈ K.gr s' (a' - g.top + g.bot),
          K.tangleSliceOp x (g.shift p) y = K.actAt (p + g.pos) g.top g.bot z y := by
  obtain ⟨t, z, ht, hz, hpar, hop⟩ := K.exists_actAt hx hg
  obtain ⟨i, κ⟩ := g
  exact ⟨t, z, ht, hz, hpar, fun a' hf => hop s i a' ht hf,
    fun s' p a' ht' hf => hop s' (p + i) a' ht' hf⟩

include hx in
/-- A slice gives the number of points of its upper side. -/
theorem tangleSliceOp_mem {a : ℕ} {g : Slice L} (hg : g.Fits s a) {y : W s}
    (hy : y ∈ K.gr s (a - g.top + g.bot)) : K.tangleSliceOp x g y ∈ K.gr s a := by
  obtain ⟨t, z, ht, hz, -, hop, -⟩ := K.exists_actAt_self hx hg
  have htop := hg.pos_add_top_le
  rw [hop a hg y hy]
  exact K.mem_of_eq (K.actAt_mem (r := a - g.top - g.pos) ht hz (K.mem_of_eq hy (by omega)))
    (by omega)

include hx in
/-- A list of slices gives the number of points of its top edge. -/
theorem tangleOp_mem {a b : ℕ} {w : List (Slice L)} (hw : Valid s a w b) {y : W s}
    (hy : y ∈ K.gr s b) : K.tangleOp x w y ∈ K.gr s a := by
  induction w generalizing a with
  | nil => cases hw; exact hy
  | cons g w ih => exact K.tangleSliceOp_mem hx hw.1 (ih hw.2)

include hx in
/-- Slices at different places may exchange heights. -/
theorem tangleOp_exchange {a b : ℕ} {l l' : List (Slice L)} (h : PlanarAlgebraB.Exchange l l')
    (hl : Valid s a l b) {y : W s} (hy : y ∈ K.gr s b) : K.tangleOp x l y = K.tangleOp x l' y := by
  have hl' := h.valid hl
  obtain ⟨g, κ, d, rfl, rfl⟩ := h
  obtain ⟨hg, hh, hb⟩ := hl
  obtain ⟨hh', hg', hb'⟩ := hl'
  change _ = b at hb
  change _ = b at hb'
  obtain ⟨t, z, ht, hz, hpar, hop, -⟩ := K.exists_actAt_self hx hg
  obtain ⟨t', z', ht', hz', -, hop'⟩ := K.exists_actAt hx hh
  have ep : ∀ i j : ℕ, Slice.top ((i, κ) : Slice L) = Slice.top ((j, κ) : Slice L) ∧
      Slice.bot ((i, κ) : Slice L) = Slice.bot ((j, κ) : Slice L) := fun i j => by
    rcases κ with (_ | _) | _ <;> exact ⟨rfl, rfl⟩
  have h1 := hg.pos_add_top_le
  have h2 := hh.pos_add_top_le
  have h4 := hg'.pos_add_top_le
  rw [(ep (g.pos + g.top + d) (g.pos + g.bot + d)).1,
    (ep (g.pos + g.top + d) (g.pos + g.bot + d)).2] at hg' hb' h4
  change g.pos + g.bot + d + _ ≤ _ at h2
  set j := g.pos + g.bot + d
  set c' := Slice.top ((j, κ) : Slice L)
  set b' := Slice.bot ((j, κ) : Slice L)
  set a' := a - c' + b'
  replace ht' : t' = shade s j := ht'
  have ht'' : t' = shade s (g.pos + g.top + d) := by
    rw [ht', ← shade_add_even s j hpar,
      show j + (g.top + g.bot) = g.pos + g.top + d + (g.bot + g.bot) by omega,
      shade_add_even _ _ ⟨g.bot, rfl⟩]
  have hy1 : y ∈ K.gr s (a - g.top + g.bot - c' + b') := K.mem_of_eq hy hb.symm
  have hy2 : y ∈ K.gr s (a' - g.top + g.bot) := K.mem_of_eq hy hb'.symm
  simp only [tangleOp_cons, tangleOp_nil]
  rw [hop' s j _ ht' hh y hy1,
    hop a hg _ (K.mem_of_eq
      (K.actAt_mem (r := a - g.top + g.bot - c' - j) ht' hz' (K.mem_of_eq hy1 (by omega)))
      (by omega)),
    hop a' hg' y hy2]
  have hy3 := K.actAt_mem (r := a' - g.top - g.pos) ht hz (K.mem_of_eq hy2 (by omega))
  rw [hop' s _ a ht'' hh' _ (K.mem_of_eq hy3 (by omega))]
  exact K.actAt_exchange (r := a - g.top + g.bot - c' - j) ht hpar hz ht' hz'
    (K.mem_of_eq hy1 (by omega))

/-- A zigzag is straight. -/
theorem tangleOp_snake {a b : ℕ} {l : List (Slice L)} (h : PlanarAlgebraB.Snake l)
    (hl : Valid s a l b) {y : W s} (hy : y ∈ K.gr s b) : K.tangleOp x l y = y := by
  obtain ⟨i, rfl | rfl⟩ := h
  · obtain ⟨h1, h2, h3⟩ := hl
    change i ≤ a at h1
    change i + 1 + 2 ≤ a - 0 + 2 at h2
    change a - 0 + 2 - 2 + 0 = b at h3
    exact K.cap_cup_succ (m := b) hy (by omega)
  · obtain ⟨h1, h2, h3⟩ := hl
    change i + 1 ≤ a at h1
    change a - 0 + 2 - 2 + 0 = b at h3
    exact K.cap_succ_cup (m := b) hy (by omega)

/-- Cups read from the top are the insertion of nested cups. -/
theorem tangleOp_cups {p m : ℕ} {y : W s} (hy : y ∈ K.gr s m) (hp : p ≤ m) (n : ℕ) :
    K.tangleOp x ((List.range n).reverse.map fun t => Slice.cup (p + t)) y =
      K.ins p (K.idn (shade s p) n) y := by
  induction n with
  | zero => simp [K.unit_ins rfl hy hp]
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.map_append, tangleOp_append, ih]
    exact (K.ins_cup rfl (K.idn_mem n) hy hp (by omega)).symm

/-- Caps read from the top are nested caps. -/
theorem tangleOp_caps (p n : ℕ) (y : W s) :
    K.tangleOp x ((List.range n).map fun t => Slice.cap (p + t)) y = K.contract p n y := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, tangleOp_cons, contract_succ, ← ih]
    have e : (fun t => (Slice.cap (p + t) : Slice L)) ∘ Nat.succ =
        fun t => Slice.cap (p + 1 + t) := by
      funext t; simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 1; omega
    rw [e]
    rfl

include hx in
/-- A list of slices that is moved to the right acts as the box that is its value. -/
theorem tangleOp_shift {p a b R : ℕ} {w : List (Slice L)} (hw : Valid t a w b)
    (ht : t = shade s p) {y : W s} (hy : y ∈ K.gr s (p + b + R)) :
    K.tangleOp x (w.map (Slice.shift p)) y =
      K.actAt p a b (K.tangleOp x w (K.idn t b)) y := by
  induction w generalizing a with
  | nil =>
    cases hw
    subst ht
    exact (K.actAt_idn hy).symm
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    have hf := K.tangleOp_mem hx (hw.add_right b) (K.idn_mem (s := t) b)
    rw [List.map_cons, tangleOp_cons, ih hw, tangleOp_cons]
    obtain ⟨u, z, hu, hz, -, hop, hop'⟩ := K.exists_actAt_self hx hg
    have htop := hg.pos_add_top_le
    have hu' : u = shade s (p + g.pos) := by rw [shade_add, ← ht]; exact hu
    have hgs : (g.shift p).Fits s (p + a + R) :=
      Slice.Fits.shift (by rw [tangleShade_eq, ← ht]; exact hg) (by omega)
    have hy1 := K.actAt_mem (c := a - g.top + g.bot) (r := R) ht hf hy
    rw [hop' s p (p + a + R) hu' hgs _ (K.mem_of_eq hy1 (by omega)),
      hop (a + b) (hg.mono (by omega)) _
        (K.mem_of_eq hf (by omega))]
    have key := K.actAt_actAt (r := a - g.top - g.pos) ht hu hz
      (K.mem_of_eq hf (by omega)) hy
    rwa [show g.pos + g.bot + (a - g.top - g.pos) = a - g.top + g.bot by omega,
      show g.pos + g.top + (a - g.top - g.pos) = a by omega] at key

include hx in
/-- A list of slices acts as the box that is its value. -/
theorem tangleOp_eq_act {a b r : ℕ} {w : List (Slice L)} (hw : Valid s a w b) {y : W s}
    (hy : y ∈ K.gr s (b + r)) :
    K.tangleOp x w y = K.act a b (K.tangleOp x w (K.idn s b)) y := by
  have h := K.tangleOp_shift hx (p := 0) (R := r) hw (shade_zero s).symm
    (K.mem_of_eq hy (by omega))
  rwa [PlanarAlgebraB.map_shift_zero,
    actAt_zero] at h

end SliceCalculus

namespace StarCalculus

variable (K : StarCalculus W) {x : ∀ k, L k → W false}
  (hx : ∀ k l, x k l ∈ K.gr false (k + k)) {s : Bool}

include hx in
/-- A full turn of a box changes nothing. -/
theorem tangleOp_rotation {a b : ℕ} {p : Sigma L → Prop} {l l' : List (Slice L)}
    (h : PlanarAlgebraB.Rotation p l l') (hl : Valid s a l b) {y : W s} (hy : y ∈ K.gr s b) :
    K.tangleOp x l y = K.tangleOp x l' y := by
  obtain ⟨i, k, z, -, rfl, h'⟩ := h
  obtain ⟨⟨hik, hs⟩, hb⟩ := hl
  change i + k ≤ a at hik
  change PlanarAlgebraB.shade s i = false at hs
  change a - k + k = b at hb
  rw [tangleShade_eq] at hs
  have hy' : y ∈ K.gr s (i + k + (a - (i + k))) := K.mem_of_eq hy (by omega)
  rcases h' with rfl | rfl
  · simp only [SliceCalculus.tangleOp_append, SliceCalculus.tangleOp_cons,
      SliceCalculus.tangleOp_nil]
    rw [K.tangleOp_caps,
      K.tangleOp_cups hy' (show i + k ≤ i + k + _ by omega)]
    exact (K.actAt_turn_right hs.symm (hx k z) hy').symm
  · simp only [SliceCalculus.tangleOp_append, SliceCalculus.tangleOp_cons,
      SliceCalculus.tangleOp_nil]
    rw [K.tangleOp_caps,
      K.tangleOp_cups hy' (show i ≤ i + k + _ by omega)]
    exact (K.actAt_turn_left hs.symm (hx k z) hy').symm

include hx in
/-- An isotopy move does not change the action. -/
theorem tangleOp_step {a b : ℕ} {p : Sigma L → Prop} {w w' : List (Slice L)}
    (h : PlanarAlgebraB.Step p w w') (hw : Valid s a w b) {y : W s} (hy : y ∈ K.gr s b) :
    K.tangleOp x w y = K.tangleOp x w' y := by
  obtain ⟨u, v, l, l', rfl, rfl, hl⟩ := h
  obtain ⟨c', hul, hv⟩ := hw.of_append
  obtain ⟨c, -, hlv⟩ := hul.of_append
  simp only [SliceCalculus.tangleOp_append]
  congr 1
  have hy' := K.tangleOp_mem hx hv hy
  rcases hl with ⟨hs, rfl⟩ | he | hr
  · rw [K.tangleOp_snake hs hlv hy', SliceCalculus.tangleOp_nil]
  · exact K.tangleOp_exchange hx he hlv hy'
  · exact K.tangleOp_rotation hx hr hlv hy'

/-- The value of a tangle: its action on nested cups. -/
def tangleVal (hx : ∀ k l, x k l ∈ K.gr false (k + k)) {s : Bool} {a b : ℕ} :
    TangleB L s a b → W s :=
  Quot.lift (fun w => K.tangleOp x w.1 (K.idn s b)) fun w _ h =>
    K.tangleOp_step hx h (w.2.add_right b) (K.idn_mem b)

/-- The value of the tangle of a list of slices. -/
theorem tangleVal_ofWord {a b : ℕ} (w : List (Slice L)) (h : Valid s a w b) :
    K.tangleVal hx (TangleB.ofWord w h) = K.tangleOp x w (K.idn s b) := rfl

/-- The value has the points of the two edges. -/
theorem tangleVal_mem {a b : ℕ} (T : TangleB L s a b) :
    K.tangleVal hx T ∈ K.gr s (a + b) := by
  obtain ⟨⟨w, hw⟩⟩ := T
  exact K.tangleOp_mem hx (hw.add_right b) (K.idn_mem b)

/-- Stacking is composition. -/
theorem tangleVal_comp {a b c : ℕ} (T : TangleB L s a b) (T' : TangleB L s b c) :
    K.tangleVal hx (T.comp T') = K.act a b (K.tangleVal hx T) (K.tangleVal hx T') := by
  obtain ⟨⟨w, hw⟩⟩ := T
  obtain ⟨⟨w', hw'⟩⟩ := T'
  exact (K.tangleOp_append x w w' _).trans
    (K.tangleOp_eq_act hx hw (K.tangleOp_mem hx (hw'.add_right c) (K.idn_mem c)))

/-- The value of the empty tangle is nested cups. -/
theorem tangleVal_one {k : ℕ} : K.tangleVal hx (1 : TangleB L s k k) = K.idn s k := rfl

/-- One more string on the right is one more cup. -/
theorem tangleVal_addStrand {k : ℕ} (T : TangleB L s k k) :
    K.tangleVal hx T.addStrand = K.cup k (K.tangleVal hx T) := by
  obtain ⟨⟨w, hw⟩⟩ := T
  have hf := K.tangleOp_mem hx (hw.add_right k) (K.idn_mem (s := s) k)
  show K.tangleOp x w (K.cup k (K.idn s k)) = K.cup k (K.tangleOp x w (K.idn s k))
  rw [K.tangleOp_eq_act hx hw (K.mem_of_eq (K.cup_mem (K.idn_mem k) (p := k) (by omega))
      (show k + k + 2 = k + (k + 2) by omega)),
    show K.cup k (K.idn s k) = K.cup (k + 0) (K.idn s k) from rfl,
    K.act_cup ⟨k, rfl⟩ hf (K.idn_mem k) (Nat.zero_le _), K.act_idn hf ⟨k, rfl⟩, Nat.add_zero]

section Star

/-- A cap on nested cups is a cup on one cup fewer. -/
theorem cap_idn_eq_cup {i n : ℕ} (hi : i ≤ n) :
    K.cap i (K.idn s (n + 2)) = K.cup (n + n - i) (K.idn s n) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hI := K.idn_mem (s := s) i
  have hX := K.idn_mem (s := shade s i) e
  have hI2 := K.cup_mem (K.cup_mem hI (p := i) (by omega)) (p := i + 1) (by omega)
  have hXI := K.ins_mem (s := s) rfl hX hI (show i ≤ i + i by omega)
  rw [show i + e + 2 = i + 2 + e by omega, K.idn_add (i + 2) e, shade_add_two,
    show i + e + (i + e) - i = i + (e + e) by omega, K.idn_add i e,
    K.cap_ins_left (m := i + i + 2) rfl hX (K.idn_mem (i + 2) |> (K.mem_of_eq · (by omega)))
      le_rfl (by omega)]
  show K.ins i _ (K.cap i (K.cup (i + 1) (K.cup i (K.idn s i)))) = _
  rw [K.cap_cup_succ (K.cup_mem hI (p := i) (by omega)) (by omega),
    K.cup_eq_ins hI (show i ≤ i + i by omega), K.cup_eq_ins hXI (show i + (e + e) ≤ _ by omega),
    shade_add_even s i ⟨e, rfl⟩]
  exact K.ins_comm rfl rfl (shade_add_even s i ⟨e, rfl⟩).symm hX (K.arc_mem _) hI le_rfl (by omega)

/-- Reflection reflects the box that acts on nested cups. -/
theorem adj_act_idn {k : ℕ} {z : W s} (hz : z ∈ K.gr s (k + k)) (r : ℕ) :
    K.adj (K.act k k z (K.idn s (k + r))) = K.act k k (K.adj z) (K.idn s (k + r)) := by
  induction r with
  | zero =>
    rw [Nat.add_zero, K.act_idn hz ⟨k, rfl⟩, K.act_idn (K.adj_mem hz) ⟨k, rfl⟩]
  | succ r ih =>
    have hy : K.idn s (k + r) ∈ K.gr s (k + (r + (k + r))) :=
      K.mem_of_eq (K.idn_mem _) (by omega)
    rw [← Nat.add_assoc, SliceCalculus.idn_succ, K.act_cup ⟨k, rfl⟩ hz hy (by omega),
      K.act_cup ⟨k, rfl⟩ (K.adj_mem hz) hy (by omega),
      K.adj_cup (K.act_mem hz hy) (by omega), ih,
      show k + (r + (k + r)) - (k + r) = k + r by omega]

variable [∀ k, InvolutiveStar (L k)] (hstar : ∀ k l, x k (star l) = K.adj (x k l))

include hx hstar in
/-- The adjoint slice gives the reflected value. -/
theorem tangleOp_slice_star {a : ℕ} {g : Slice L} (hg : g.Fits s a) :
    K.tangleOp x [g.star] (K.idn s a) =
      K.adj (K.tangleOp x [g] (K.idn s (a - g.top + g.bot))) := by
  rcases g with ⟨i, (_ | _) | ⟨k, l⟩⟩
  · obtain ⟨n, rfl⟩ : ∃ n, a = n + 2 := ⟨a - 2, by change i + 2 ≤ a at hg; omega⟩
    change i + 2 ≤ n + 2 at hg
    show K.cap i (K.idn s (n + 2)) = K.adj (K.cup i (K.idn s n))
    rw [K.adj_cup (K.idn_mem n) (by omega), K.adj_idn, K.cap_idn_eq_cup (by omega)]
  · change i ≤ a at hg
    show K.cup i (K.idn s a) = K.adj (K.cap i (K.idn s (a + 2)))
    rw [K.cap_idn_eq_cup hg, K.adj_cup (K.idn_mem a) (by omega), K.adj_idn,
      show a + a - (a + a - i) = i by omega]
  · obtain ⟨hik, hs⟩ : i + k ≤ a ∧ PlanarAlgebraB.shade s i = false := hg
    rw [tangleShade_eq] at hs
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hik
    show K.actAt i k k (x k (star l)) (K.idn s (i + k + r)) =
      K.adj (K.actAt i k k (x k l) (K.idn s (i + k + r - k + k)))
    rw [show i + k + r - k + k = i + (k + r) by omega, show i + k + r = i + (k + r) by omega,
      K.idn_add i (k + r), hs, hstar]
    have hI := K.idn_mem (s := s) i
    have hf : K.idn false (k + r) ∈ K.gr false (0 + k + (k + r + r)) :=
      K.mem_of_eq (K.idn_mem _) (by omega)
    have hy : K.idn false (k + r) ∈ K.gr false (k + (k + r + r)) :=
      K.mem_of_eq (K.idn_mem _) (by omega)
    have key : ∀ z ∈ K.gr false (k + k),
        K.actAt i k k z (K.ins i (K.idn false (k + r)) (K.idn s i)) =
          K.ins i (K.act k k z (K.idn false (k + r))) (K.idn s i) := by
      intro z hz
      have h := K.ins_actAt (p := i) (i := 0) hs.symm (shade_zero false).symm hz hf hI (by omega)
      rw [K.actAt_zero, Nat.add_zero] at h
      exact h.symm
    rw [key _ (K.adj_mem (hx k l)), key _ (hx k l),
      K.adj_ins hs.symm (K.act_mem (hx k l) hy) hI (by omega), K.adj_idn,
      K.adj_act_idn (hx k l) r, Nat.add_sub_cancel]

include hx hstar in
/-- The adjoint list of slices gives the reflected value. -/
theorem tangleOp_starWord {a b : ℕ} {w : List (Slice L)} (hw : Valid s a w b) :
    K.tangleOp x (PlanarAlgebraB.starWord w) (K.idn s a) =
      K.adj (K.tangleOp x w (K.idn s b)) := by
  induction w generalizing a with
  | nil => cases hw; exact (K.adj_idn _).symm
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    set a' := a - g.top + g.bot
    have h1 : Valid s a [g] a' := ⟨hg, rfl⟩
    have hfg := K.tangleOp_mem hx (h1.add_right a') (K.idn_mem (s := s) a')
    have hfw := K.tangleOp_mem hx (hw.add_right b) (K.idn_mem (s := s) b)
    have hfs : K.tangleOp x [g.star] (K.idn s a) ∈ K.gr s (a' + a) := by
      rw [K.tangleOp_slice_star hx hstar hg]
      exact K.mem_of_eq (K.adj_mem hfg) (Nat.add_comm _ _)
    rw [PlanarAlgebraB.starWord_cons, SliceCalculus.tangleOp_append,
      K.tangleOp_eq_act hx hw.star hfs, ih hw, K.tangleOp_slice_star hx hstar hg,
      show g :: w = [g] ++ w from rfl, SliceCalculus.tangleOp_append,
      K.tangleOp_eq_act hx h1 hfw, K.adj_act (even_of_valid hw) hfg hfw]

include hx hstar in
/-- The value of the adjoint tangle is the reflected value. -/
theorem tangleVal_star {a b : ℕ} (T : TangleB L s a b) :
    K.tangleVal hx T.star = K.adj (K.tangleVal hx T) := by
  obtain ⟨⟨w, hw⟩⟩ := T
  exact K.tangleOp_starWord hx hstar hw

end Star

end StarCalculus

end PlanarEmbedding

end
