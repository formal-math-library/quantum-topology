import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Laws
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.LayerTracks
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.EventAlgebra

/-!
# The tracks of a braid carried past a further strand

A further strand is carried from its position to the last one on one side of the others, the
others braid, and it is carried back. These tracks are homotopic to those in which the further
strand stands still and the others braid in a band bent to the other side of it.

## Main definitions

* `Canon.PlaneMotion.carriedWord`: carried to the last position, a braid, carried back;
* `Canon.PlaneMotion.bentTracks`: the braid in a bent band beside a strand that stands still.

## Main results

* `Canon.PlaneMotion.homotopic_carriedWord`
* `Canon.PlaneMotion.braid_carriedWord`: its braid is the conjugate seen from behind or in front.
-/

noncomputable section

open Set
open scoped ContDiff
open Real (smoothTransition)

namespace Canon.PlaneMotion

open BraidWord (Layer invWord layerBump layerBump_mem)
open BraidWord.Layer

variable {C S : Set ℂ} {γ δ : ℂ → ℝ → ℂ} {m : ℕ}

/-- Tracks are homotopic to those to which they move straight without meeting. -/
theorem homotopic_of_lineMap (hC : Convex ℝ C) (hγ : IsTracks C S γ)
    (hd : ∀ q ∈ S, ContDiff ℝ ∞ (δ q)) (he : ∀ q ∈ S, ∀ z ∉ Ioo (0 : ℝ) 1, δ q z = q)
    (hm : ∀ q ∈ S, ∀ z, δ q z ∈ C)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ S, ∀ q' ∈ S, ∀ z ∈ Ioo (0 : ℝ) 1,
      γ q z + u • (δ q z - γ q z) = γ q' z + u • (δ q' z - γ q' z) → q = q') :
    Homotopic C S γ δ := by
  refine .single (IsHomotopyStep.of_family (Γ := fun u q z => γ q z + u • (δ q z - γ q z))
    (fun q hq => ?_) (fun u hu => ⟨fun q hq => ?_, fun q hq z hz => ?_, fun q hq z => ?_,
      fun q hq q' hq' z h => ?_⟩) (fun q _ => by simp) fun q _ => by simp)
  · exact ((hγ.contDiff q hq).comp contDiff_snd).add
      (contDiff_fst.smul (((hd q hq).comp contDiff_snd).sub ((hγ.contDiff q hq).comp contDiff_snd)))
  · exact (hγ.contDiff q hq).add (((hd q hq).sub (hγ.contDiff q hq)).const_smul u)
  · simp [hγ.ends q hq z hz, he q hq z hz]
  · exact hC.add_smul_sub_mem (hγ.mem q hq z) (hm q hq z) hu
  · by_cases hz : z ∈ Ioo (0 : ℝ) 1
    · exact hinj u hu q hq q' hq' z hz h
    · simpa [hγ.ends q hq z hz, he q hq z hz, hγ.ends q' hq' z hz, he q' hq' z hz] using h

/-- The rectangle is convex. -/
lemma convex_rect (m : ℕ) : Convex ℝ (rect m) :=
  (convex_Icc (0 : ℝ) (m + 1)).linear_preimage Complex.reLm |>.inter
    ((convex_Icc (-1 : ℝ) 1).linear_preimage Complex.imLm)

open Classical in
/-- Tracks given at each slot. -/
def slotTracks (g : Fin m → ℝ → ℂ) (q : ℂ) (z : ℝ) : ℂ :=
  if h : ∃ p : Fin m, slotPoint p = q then g h.choose z else q

@[simp]
lemma slotTracks_slotPoint (g : Fin m → ℝ → ℂ) (p : Fin m) :
    slotTracks g (slotPoint p) = g p := by
  have h : ∃ j : Fin m, slotPoint j = slotPoint p := ⟨p, rfl⟩
  funext z
  rw [slotTracks, dif_pos h, Fin.ext (slotPoint_injective h.choose_spec)]

/-- Interpolation keeps a strict order. -/
private lemma interp_lt {a a' b b' u : ℝ} (ha : a < a') (hb : b < b') (hu : u ∈ Icc (0 : ℝ) 1) :
    a + u * (b - a) < a' + u * (b' - a') := by
  rcases hu.1.eq_or_lt with h | h
  · subst h
    linarith
  · nlinarith [mul_pos h (sub_pos.2 hb), mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 ha).le]

/-! ### Carrying a position to the last -/

/-- The sign of a crossing. -/
def crossingSign (s : Bool) : ℝ := if s then 1 else -1

lemma crossingSign_mul_self (s : Bool) : crossingSign s * crossingSign s = 1 := by
  cases s <;> simp [crossingSign]

/-- The word that carries the position `k` to the last one with crossings of one sign. -/
def carryWord (m k : ℕ) (s : Bool) : BraidWord (m + 1) :=
  List.ofFn fun j : Fin (m - k) => (⟨k + j, by omega⟩, s)

lemma length_carryWord (k : ℕ) (s : Bool) : (carryWord m k s).length = m - k :=
  List.length_ofFn

lemma carryWord_of_le {k : ℕ} (h : m ≤ k) (s : Bool) : carryWord m k s = [] :=
  List.length_eq_zero_iff.1 (by rw [length_carryWord]; omega)

lemma carryWord_succ {k : ℕ} (h : k < m) (s : Bool) :
    carryWord m k s = (⟨k, by omega⟩, s) :: carryWord m (k + 1) s := by
  rw [carryWord, List.ofFn_congr (show m - k = m - (k + 1) + 1 by omega), List.ofFn_succ]
  simp [carryWord, Nat.add_assoc, Nat.add_comm 1]

/-- Carried to the last position, the strand keeps to one side and the others, in their order,
to the other. -/
lemma carryWord_spec (s : Bool) (k : Fin (m + 1)) :
    bottom (ofWord (carryWord m k s)) k = Fin.last m ∧
      (∀ p : Fin m, bottom (ofWord (carryWord m k s)) (k.succAbove p) = p.castSucc) ∧
      ∀ u, StrictMono (fun p : Fin m => x (ofWord (carryWord m k s)) (k.succAbove p) u) ∧
        0 ≤ crossingSign s * y (ofWord (carryWord m k s)) k u ∧
        ∀ p : Fin m, crossingSign s * y (ofWord (carryWord m k s)) (k.succAbove p) u ≤ 0 := by
  induction h : m - (k : ℕ) generalizing k with
  | zero =>
    obtain rfl : k = Fin.last m := Fin.ext (by simp; omega)
    rw [Fin.val_last, carryWord_of_le le_rfl]
    refine ⟨by simp [ofWord, bottom], fun p => by simp [ofWord, bottom], fun u =>
      ⟨fun p p' hp => ?_, by simp [ofWord, y], fun p => by simp [ofWord, y]⟩⟩
    simpa [ofWord, x] using (Nat.cast_lt (α := ℝ)).2 hp
  | succ d ih =>
    have hk : (k : ℕ) < m := by omega
    set k' : Fin (m + 1) := ⟨k + 1, by omega⟩
    obtain ⟨hq, ho, hc⟩ := ih k' (by simp [k']; omega)
    set c := crossingSign s
    set A := carryWord m k' s
    set i : Fin (m + 1 - 1) := ⟨k, by omega⟩
    have e : ofWord (carryWord m k s) = some (i, c) :: ofWord A := by
      rw [carryWord_succ hk]
      rfl
    have hl : BraidGroup.left i = k := Fin.ext rfl
    have hr : BraidGroup.right i = k' := Fin.ext rfl
    have hne : k' ≠ k := fun h => by simpa [k'] using congrArg Fin.val h
    have hperm : perm (some (i, c)) k = k' ∧ ∀ p : Fin m,
        perm (some (i, c)) (k.succAbove p) = k'.succAbove p := by
      simp only [perm, hl, hr]
      refine ⟨Equiv.swap_apply_left _ _, fun p => ?_⟩
      rw [Equiv.swap_apply_def]
      split_ifs with h₁ h₂
      · exact absurd h₁ (Fin.succAbove_ne _ _)
      all_goals
        simp only [Fin.ext_iff, Fin.succAbove, k', Fin.lt_def, Fin.val_castSucc] at *
        split_ifs at * <;> simp at * <;> omega
    have hpush : push (some (i, c)) k = c ∧
        ∀ p : Fin m, c * push (some (i, c)) (k.succAbove p) ≤ 0 := by
      simp only [push, hl, hr]
      refine ⟨if_pos trivial, fun p => ?_⟩
      rw [if_neg (Fin.succAbove_ne _ _)]
      split_ifs <;> simp [c, crossingSign_mul_self]
    refine ⟨by rw [e, bottom, Equiv.Perm.mul_apply, hperm.1, hq],
      fun p => by rw [e, bottom, Equiv.Perm.mul_apply, hperm.2, ho], fun u => ?_⟩
    obtain ⟨hmono, hy, hy'⟩ := hc (u - 1)
    simp only [e, x, y, hperm]
    refine ⟨fun p p' hp => ?_, ?_, fun p => ?_⟩
    · by_cases hu : 1 ≤ u
      · simpa [smoothTransition.one_of_one_le hu] using hmono hp
      · rw [not_le] at hu
        have h₁ : ((k.succAbove p : ℕ) : ℝ) + 1 ≤ (k.succAbove p' : ℕ) := by
          exact_mod_cast Fin.strictMono_succAbove k hp
        have h₂ : ((k'.succAbove p : ℕ) : ℝ) + 1 ≤ (k'.succAbove p' : ℕ) := by
          exact_mod_cast Fin.strictMono_succAbove k' hp
        simp only [x_above _ _ (by linarith : u - 1 ≤ 0)]
        nlinarith [smoothTransition.nonneg u, smoothTransition.le_one u]
    · rw [mul_add, hpush.1, ← mul_assoc, crossingSign_mul_self]
      linarith [(layerBump_mem u).1]
    · rw [mul_add, ← mul_assoc]
      exact add_nonpos (hy' p) (mul_nonpos_of_nonpos_of_nonneg (hpush.2 p)
        (by linarith [(layerBump_mem u).1]))

/-- Carried to the last position, the braid `t`, carried back. -/
def carriedWord (k : Fin (m + 1)) (s : Bool) (t : BraidWord m) : BraidWord (m + 1) :=
  carryWord m k s ++ t.map (fun l => (⟨l.1, by omega⟩, l.2)) ++ invWord (carryWord m k s)

variable {t : BraidWord m} {k : Fin (m + 1)} {s : Bool}

/-- The layers of the carried word. -/
lemma ofWord_carriedWord (k : Fin (m + 1)) (s : Bool) (t : BraidWord m) :
    ofWord (carriedWord k s t) =
      ofWord (carryWord m k s) ++ widen m.le_succ t ++ inv (ofWord (carryWord m k s)) := by
  rw [← ofWord_invWord]
  simp [carriedWord, ofWord, widen]

lemma bottom_carriedWord (ht : BraidGroup.toPerm (BraidGroup.ofWord t) = 1) :
    bottom (ofWord (carriedWord k s t)) = 1 := by
  simp [ofWord_carriedWord, bottom_append, bottom_widen _ ht, bottom_inv]

/-- The carrying word is `behindLast`, with negative crossings the inverse of `toLast`. -/
theorem braid_carryWord (k : ℕ) (s : Bool) : BraidGroup.ofWord (carryWord m k s) =
    cond s (BraidGroup.behindLast m k) (BraidGroup.toLast m k)⁻¹ := by
  induction h : m - k generalizing k with
  | zero =>
    have hk : m ≤ k := by omega
    cases s <;>
      simp [carryWord_of_le hk, BraidGroup.behindLast_of_le hk, BraidGroup.toLast_of_le m hk,
        BraidGroup.ofWord]
  | succ d ih =>
    have hk : k < m := by omega
    have e : BraidGroup.natGen (m + 1) k = BraidGroup.σ (⟨k, hk⟩ : Fin (m + 1 - 1)) :=
      BraidGroup.natGen_val (n := m + 1) ⟨k, hk⟩
    rw [carryWord_succ hk, BraidGroup.ofWord_cons, ih (k + 1) (by omega)]
    cases s <;>
      simp [BraidGroup.behindLast_succ hk, BraidGroup.toLast_succ m hk, ← e]

/-- The braid of the carried word. -/
theorem braid_carriedWord (k : Fin (m + 1)) (s : Bool) (t : BraidWord m) :
    BraidGroup.ofWord (carriedWord k s t) =
      cond s (BraidGroup.behindLast m k) (BraidGroup.toLast m k)⁻¹ *
        BraidGroup.inclusion m.le_succ (BraidGroup.ofWord t) *
        (cond s (BraidGroup.behindLast m k) (BraidGroup.toLast m k)⁻¹)⁻¹ := by
  rw [carriedWord, BraidGroup.ofWord_append, BraidGroup.ofWord_append, BraidWord.braid_invWord,
    braid_carryWord, BraidGroup.ofWord_map_inclusion m.le_succ t (fun i => ⟨i, by omega⟩)
      fun _ => rfl]

variable (k s) in
/-- Above, in and below the middle layers the carried word moves as the carrying or as `t`. -/
lemma coord_carriedWord (ht : BraidGroup.toPerm (BraidGroup.ofWord t) = 1) (u : ℝ) :
    0 ≤ crossingSign s * y (ofWord (carriedWord k s t)) k u ∧
    ((u ∈ Icc ((m - k : ℕ) : ℝ) ((m - k : ℕ) + t.length) ∧
        x (ofWord (carriedWord k s t)) k u = m + 1 ∧ y (ofWord (carriedWord k s t)) k u = 0 ∧
        ∀ p : Fin m, x (ofWord (carriedWord k s t)) (k.succAbove p) u =
            x (ofWord t) p (u - (m - k : ℕ)) ∧
          y (ofWord (carriedWord k s t)) (k.succAbove p) u = y (ofWord t) p (u - (m - k : ℕ))) ∨
      (StrictMono fun p : Fin m => x (ofWord (carriedWord k s t)) (k.succAbove p) u) ∧
        ∀ p : Fin m, x (ofWord t) p (u - (m - k : ℕ)) = (p : ℕ) + 1 ∧
          y (ofWord t) p (u - (m - k : ℕ)) = 0 ∧
          crossingSign s * y (ofWord (carriedWord k s t)) (k.succAbove p) u ≤ 0) := by
  obtain ⟨hq, ho, hc⟩ := carryWord_spec (m := m) s k
  set a : ℝ := ((m - k : ℕ) : ℝ)
  set A := ofWord (carryWord m k s) with hAdef
  have hA : A.length = m - k := (List.length_map _).trans (length_carryWord _ _)
  have hbt : bottom (ofWord t) = 1 := by rw [bottom_ofWord, ht, inv_one]
  have hL : (ofWord t).length = t.length := List.length_map _
  obtain ⟨w₁, w₂⟩ := coord_widen m.le_succ t
  have hinv : ∀ j v, x (inv A) (bottom A j) v = x A j (a - v) ∧
      y (inv A) (bottom A j) v = y A j (a - v) := fun j v => by
    simpa [a, hA] using coord_inv A j v
  have hX : ∀ j, x (ofWord (carriedWord k s t)) j u = x A j u +
      (x (widen m.le_succ t) (bottom A j) (u - a) - ((bottom A j : ℕ) + 1)) +
        (x A j (a - (u - (a + t.length))) - ((bottom A j : ℕ) + 1)) ∧
      y (ofWord (carriedWord k s t)) j u = y A j u + y (widen m.le_succ t) (bottom A j) (u - a) +
        y A j (a - (u - (a + t.length))) := fun j => by
    rw [← (hinv j _).1, ← (hinv j _).2, ofWord_carriedWord, ← hAdef]
    simp only [x_append, y_append, bottom_append, bottom_widen _ ht, one_mul, List.length_append,
      length_widen, hA, Nat.cast_add]
    exact ⟨rfl, rfl⟩
  have hxo : ∀ p : Fin m, x (ofWord (carriedWord k s t)) (k.succAbove p) u = x A (k.succAbove p) u +
      (x (ofWord t) p (u - a) - ((p : ℕ) + 1)) +
        (x A (k.succAbove p) (a - (u - (a + t.length))) - ((p : ℕ) + 1)) ∧
      y (ofWord (carriedWord k s t)) (k.succAbove p) u = y A (k.succAbove p) u +
        y (ofWord t) p (u - a) + y A (k.succAbove p) (a - (u - (a + t.length))) := fun p => by
    obtain ⟨e₁, e₂⟩ := (w₁ p).2 (u - a)
    obtain ⟨e, e'⟩ := hX (k.succAbove p)
    rw [ho p] at e e'
    exact ⟨by rw [e, ← e₁]; rfl, by rw [e', ← e₂]; rfl⟩
  obtain ⟨e₁, e₂⟩ := (w₂ (Fin.last m) le_rfl).2 (u - a)
  obtain ⟨ex, ey⟩ := hX k
  rw [hq, e₁] at ex
  rw [hq, e₂] at ey
  refine ⟨by rw [ey, add_zero, mul_add]; exact add_nonneg (hc _).2.1 (hc _).2.1, ?_⟩
  rcases lt_or_ge u a with hu | hu
  · refine .inr ⟨fun p p' hp => ?_, fun p => ⟨x_above _ _ (by linarith), y_above _ _ (by linarith),
      ?_⟩⟩
    · simp only [hxo, x_above (ofWord t) _ (by linarith : u - a ≤ 0),
        x_below A _ (by rw [hA]; linarith [(Nat.cast_nonneg t.length : (0 : ℝ) ≤ _)] :
          (A.length : ℝ) ≤ a - (u - (a + t.length))), ho, Fin.val_castSucc]
      simpa using (hc u).1 hp
    · rw [(hxo p).2, y_above (ofWord t) _ (by linarith : u - a ≤ 0), add_zero, mul_add]
      exact add_nonpos ((hc _).2.2 p) ((hc _).2.2 p)
  rcases le_or_gt u (a + t.length) with hu' | hu'
  · have below : (A.length : ℝ) ≤ u := by rw [hA]; exact hu
    have below' : (A.length : ℝ) ≤ a - (u - (a + t.length)) := by rw [hA]; linarith
    refine .inl ⟨⟨hu, hu'⟩, ?_, ?_, fun p => ?_⟩
    · simp [ex, x_below A _ below, x_below A _ below', hq]
    · simp [ey, y_below A _ below, y_below A _ below']
    · simp [hxo, x_below A _ below, x_below A _ below', y_below A _ below, y_below A _ below', ho]
  · have below : ((ofWord t).length : ℝ) ≤ u - a := by rw [hL]; linarith
    refine .inr ⟨fun p p' hp => ?_, fun p => ⟨by rw [x_below _ _ below, hbt]; rfl,
      y_below _ _ below, ?_⟩⟩
    · simp only [hxo, x_below _ _ below, hbt, Equiv.Perm.one_apply, x_below A _
        (by rw [hA]; linarith [(Nat.cast_nonneg t.length : (0 : ℝ) ≤ _)] : (A.length : ℝ) ≤ u),
        ho, Fin.val_castSucc]
      simpa using (hc (a - (u - (a + t.length)))).1 hp
    · rw [(hxo p).2, y_below _ _ below, add_zero, mul_add]
      exact add_nonpos ((hc _).2.2 p) ((hc _).2.2 p)

/-- The braid in a band bent by `h` beside a strand that stands still: `f` places the slots and
`ε` is the width of the band. -/
def bentTracks (k : Fin (m + 1)) (f h : ℝ → ℝ) (ε : ℝ) (t : BraidWord m) : ℂ → ℝ → ℂ :=
  slotTracks (Fin.insertNth (α := fun _ => ℝ → ℂ) k (fun _ => slotPoint k) fun p z =>
    ⟨f (layerTracks (ofWord t) (slotPoint p) z).re,
      ε * (layerTracks (ofWord t) (slotPoint p) z).im +
        h (f (layerTracks (ofWord t) (slotPoint p) z).re)⟩)

/-! ### The steps of the homotopy -/

/-- The depth in the carried word at the height `z`. -/
private def depth (k : Fin (m + 1)) (t : BraidWord m) (z : ℝ) : ℝ :=
  (2 * ((m - k : ℕ) : ℝ) + t.length) * (1 - z)

/-- How far the others are pushed aside. -/
private def push₁ (k : Fin (m + 1)) (t : BraidWord m) (z : ℝ) : ℝ :=
  smoothTransition (depth k t z) *
    smoothTransition (2 * ((m - k : ℕ) : ℝ) + t.length - depth k t z)

/-- The coordinate towards the back of another strand, pushed aside. -/
private def aside (k : Fin (m + 1)) (s : Bool) (t : BraidWord m) (p : Fin m) (z : ℝ) : ℝ :=
  y (ofWord (carriedWord k s t)) (k.succAbove p) (depth k t z) + push₁ k t z *
    (-crossingSign s / 4 - 3 / 4 * y (ofWord (carriedWord k s t)) (k.succAbove p) (depth k t z))

/-- The carried word with the others pushed aside. -/
private def asideTracks (k : Fin (m + 1)) (s : Bool) (t : BraidWord m) : ℂ → ℝ → ℂ :=
  slotTracks (Fin.insertNth (α := fun _ => ℝ → ℂ) k
    (fun z => ⟨x (ofWord (carriedWord k s t)) k (depth k t z),
      y (ofWord (carriedWord k s t)) k (depth k t z)⟩)
    fun p z => ⟨x (ofWord (carriedWord k s t)) (k.succAbove p) (depth k t z), aside k s t p z⟩)

/-- The others at their places in the row, pushed aside. -/
private def rowTracks (k : Fin (m + 1)) (s : Bool) (f : ℝ → ℝ) (t : BraidWord m) : ℂ → ℝ → ℂ :=
  slotTracks (Fin.insertNth (α := fun _ => ℝ → ℂ) k (fun _ => slotPoint k)
    fun p z => ⟨f (x (ofWord t) p (depth k t z - (m - k : ℕ))), aside k s t p z⟩)

/-- The bent band at the pace of the carried word. -/
private def bandTracks (k : Fin (m + 1)) (f h : ℝ → ℝ) (ε : ℝ) (t : BraidWord m) : ℂ → ℝ → ℂ :=
  slotTracks (Fin.insertNth (α := fun _ => ℝ → ℂ) k (fun _ => slotPoint k)
    fun p z => ⟨f (x (ofWord t) p (depth k t z - (m - k : ℕ))),
      ε * y (ofWord t) p (depth k t z - (m - k : ℕ)) +
        h (f (x (ofWord t) p (depth k t z - (m - k : ℕ))))⟩)

variable (k s t) in
private lemma layerTracks_carried (j : Fin (m + 1)) (z : ℝ) :
    layerTracks (ofWord (carriedWord k s t)) (slotPoint j) z =
      ⟨x (ofWord (carriedWord k s t)) j (depth k t z),
        y (ofWord (carriedWord k s t)) j (depth k t z)⟩ := by
  have e : ((ofWord (carriedWord k s t)).length : ℝ) = 2 * ((m - k : ℕ) : ℝ) + t.length := by
    rw [ofWord_carriedWord, List.length_append, List.length_append, length_widen, length_inv,
      show (ofWord (carryWord m k s)).length = m - k from
        (List.length_map _).trans (length_carryWord _ _)]
    push_cast
    ring
  rw [layerTracks_slot, e]
  rfl

private lemma contDiff_depth : ContDiff ℝ ∞ (depth k t) :=
  contDiff_const.mul (contDiff_const.sub contDiff_id)

private lemma contDiff_aside (p : Fin m) : ContDiff ℝ ∞ (aside k s t p) := by
  have h := (contDiff_y (ofWord (carriedWord k s t)) (k.succAbove p)).comp (contDiff_depth (t := t)
    (k := k))
  exact h.add (((smoothTransition.contDiff.comp contDiff_depth).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_depth))).mul
    (contDiff_const.sub (contDiff_const.mul h)))

private lemma push₁_mem (z : ℝ) : push₁ k t z ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩

private lemma push₁_pos (htn : t ≠ []) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : 0 < push₁ k t z := by
  have : (1 : ℝ) ≤ t.length := by exact_mod_cast List.length_pos_iff.2 htn
  refine mul_pos (smoothTransition.pos_of_pos (mul_pos (by positivity) (by linarith [hz.2])))
    (smoothTransition.pos_of_pos ?_)
  simp only [depth]
  nlinarith [hz.1, (Nat.cast_nonneg (m - k : ℕ) : (0 : ℝ) ≤ _)]

private lemma coeff_ne_zero (w : BraidWord m) : ∀ l ∈ ofWord w, coeff l ≠ 0 := fun l hl e => by
  simpa [e] using isSigned_ofWord w l hl

private lemma bounds_ofWord (w : BraidWord m) (j : Fin m) (u : ℝ) :
    (1 ≤ x (ofWord w) j u ∧ x (ofWord w) j u ≤ m) ∧ |y (ofWord w) j u| ≤ 1 / 2 :=
  bounds (ofWord w) (fun l hl => (isSigned_ofWord w l hl).le) j u

private lemma abs_aside_le (p : Fin m) (z : ℝ) : |aside k s t p z| ≤ 1 / 2 := by
  have := abs_le.1 (bounds_ofWord (carriedWord k s t) (k.succAbove p) (depth k t z)).2
  obtain ⟨r₀, r₁⟩ := push₁_mem (k := k) (t := t) z
  rw [aside, abs_le]
  cases s <;> simp only [crossingSign, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> nlinarith

private lemma carried_outside (ht : BraidGroup.toPerm (BraidGroup.ofWord t) = 1) (p : Fin m)
    {z : ℝ} (hz : z ∉ Ioo (0 : ℝ) 1) : push₁ k t z = 0 ∧
      x (ofWord (carriedWord k s t)) (k.succAbove p) (depth k t z) = (k.succAbove p : ℕ) + 1 ∧
      aside k s t p z = 0 ∧
      x (ofWord t) p (depth k t z - (m - k : ℕ)) = (p : ℕ) + 1 ∧
      y (ofWord t) p (depth k t z - (m - k : ℕ)) = 0 := by
  have e := (isTracks_layerTracks (bottom_carriedWord (k := k) (s := s) ht)
    (isSigned_ofWord _)).ends _ ⟨k.succAbove p, rfl⟩ z hz
  rw [layerTracks_carried] at e
  simp only [Complex.ext_iff, slotPoint] at e
  have hbt : bottom (ofWord t) = 1 := by rw [bottom_ofWord, ht, inv_one]
  have ha : (0 : ℝ) ≤ (m - k : ℕ) := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ t.length := Nat.cast_nonneg _
  rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
  · have hd : 2 * ((m - k : ℕ) : ℝ) + t.length ≤ depth k t z := by
      simp only [depth]
      nlinarith
    have hp : push₁ k t z = 0 := by
      simp [push₁, smoothTransition.zero_of_nonpos
        (by linarith : 2 * ((m - k : ℕ) : ℝ) + t.length - depth k t z ≤ 0)]
    have h' : ((ofWord t).length : ℝ) ≤ depth k t z - (m - k : ℕ) := by
      rw [show (ofWord t).length = t.length from List.length_map _]
      linarith
    exact ⟨hp, e.1, by simp [aside, hp, e.2], by rw [x_below _ _ h', hbt]; rfl, y_below _ _ h'⟩
  · have hd : depth k t z ≤ 0 := by
      simp only [depth]
      nlinarith
    have hp : push₁ k t z = 0 := by simp [push₁, smoothTransition.zero_of_nonpos hd]
    exact ⟨hp, e.1, by simp [aside, hp, e.2], x_above _ _ (by linarith),
      y_above _ _ (by linarith)⟩

variable {f h : ℝ → ℝ} {ε : ℝ}

private lemma placed_mem (hf : StrictMono f)
    (hslot : ∀ p : Fin m, f ((p : ℕ) + 1) = (k.succAbove p : ℕ) + 1) (p : Fin m) (u : ℝ) :
    f (x (ofWord t) p u) ∈ Icc (1 : ℝ) (m + 1) ∧ ((k : ℕ) = m → f (x (ofWord t) p u) ≤ m) := by
  have hm : 0 < m := p.pos
  obtain ⟨l₁, l₂⟩ := (bounds_ofWord t p u).1
  have lo := hf.monotone l₁
  have hi := hf.monotone l₂
  have e₀ := hslot ⟨0, hm⟩
  have e₁ := hslot ⟨m - 1, by omega⟩
  have em : (((m - 1 : ℕ)) : ℝ) + 1 = m := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    simp
  simp only [em, Nat.cast_zero, zero_add] at e₀ e₁
  rw [e₀] at lo
  rw [e₁] at hi
  have h₃ : ((k.succAbove ⟨m - 1, by omega⟩ : ℕ) : ℝ) + 1 ≤ m + 1 := by
    exact_mod_cast (k.succAbove ⟨m - 1, by omega⟩).isLt
  refine ⟨⟨le_trans (by simp) lo, hi.trans h₃⟩, fun hk => hi.trans ?_⟩
  rw [show k = Fin.last m from Fin.ext hk, Fin.succAbove_last, Fin.val_castSucc]
  exact em.le

/-- Pushed aside, another strand is on the other side of the carried one, except in the middle
when nothing is carried. -/
private lemma aside_side (ht : BraidGroup.toPerm (BraidGroup.ofWord t) = 1) (htn : t ≠ [])
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (p : Fin m) :
    (k : ℕ) = m ∧ x (ofWord (carriedWord k s t)) (k.succAbove p) (depth k t z) ≤ m ∧
      x (ofWord (carriedWord k s t)) k (depth k t z) = m + 1 ∧
      y (ofWord (carriedWord k s t)) k (depth k t z) = 0 ∨
    crossingSign s * aside k s t p z < 0 := by
  have := crossingSign_mul_self s
  obtain ⟨r₀, r₁⟩ := push₁_mem (k := k) (t := t) z
  obtain ⟨hyq, ⟨hmid, exq, eyq, hpm⟩ | ⟨-, hp⟩⟩ := coord_carriedWord k s ht (depth k t z)
  · by_cases hkm : (k : ℕ) = m
    · exact .inl ⟨hkm, (hpm p).1 ▸ (bounds_ofWord t p _).1.2, exq, eyq⟩
    · refine .inr ?_
      have h1 : (1 : ℝ) ≤ (m - k : ℕ) := by
        have := k.isLt
        exact_mod_cast (by omega : 1 ≤ m - (k : ℕ))
      have hr : push₁ k t z = 1 := by
        rw [push₁, smoothTransition.one_of_one_le (by linarith [hmid.1]),
          smoothTransition.one_of_one_le (by linarith [hmid.2]), one_mul]
      have := abs_le.1 (bounds_ofWord (carriedWord k s t) (k.succAbove p) (depth k t z)).2
      rw [aside, hr]
      cases s <;> simp only [crossingSign, Bool.false_eq_true, if_false, if_true] <;> linarith
  · refine .inr ?_
    have := (hp p).2.2
    have := push₁_pos (k := k) htn hz
    simp only [aside]
    nlinarith

private lemma homotopic_asideTracks (ht : BraidGroup.toPerm (BraidGroup.ofWord t) = 1) :
    Homotopic (rect (m + 1)) (slots (m + 1)) (layerTracks (ofWord (carriedWord k s t)))
      (asideTracks k s t) := by
  have htr := isTracks_layerTracks (bottom_carriedWord (k := k) (s := s) ht) (isSigned_ofWord _)
  have hne := coeff_ne_zero (carriedWord k s t)
  refine homotopic_of_lineMap (convex_rect _) htr ?_ ?_ ?_ ?_
  · rintro _ ⟨j, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove k j with e | ⟨p, e⟩ <;>
      simp only [e, asideTracks, slotTracks_slotPoint, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
    · exact Complex.equivRealProdCLM.symm.contDiff.comp
        (((contDiff_x _ _).comp contDiff_depth).prodMk ((contDiff_y _ _).comp contDiff_depth))
    · exact Complex.equivRealProdCLM.symm.contDiff.comp
        (((contDiff_x _ _).comp contDiff_depth).prodMk (contDiff_aside p))
  · rintro _ ⟨j, rfl⟩ z hz
    rcases Fin.eq_self_or_eq_succAbove k j with e | ⟨p, e⟩ <;>
      simp only [e, asideTracks, slotTracks_slotPoint, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
    · rw [← layerTracks_carried]
      exact htr.ends _ ⟨k, rfl⟩ z hz
    · obtain ⟨-, hx, hy, -⟩ := carried_outside (k := k) (s := s) ht p hz
      simp [slotPoint, hx, hy]
  · rintro _ ⟨j, rfl⟩ z
    rcases Fin.eq_self_or_eq_succAbove k j with e | ⟨p, e⟩ <;>
      simp only [e, asideTracks, slotTracks_slotPoint, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
    · rw [← layerTracks_carried]
      exact htr.mem _ ⟨k, rfl⟩ z
    · obtain ⟨⟨l₁, l₂⟩, -⟩ :=
        bounds_ofWord (carriedWord k s t) (k.succAbove p) (depth k t z)
      have := abs_le.1 (abs_aside_le (k := k) (s := s) (t := t) p z)
      push_cast at l₂
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩
  · rintro u hu _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ z - he
    simp only [asideTracks, slotTracks_slotPoint, layerTracks_carried] at he
    obtain ⟨r₀, r₁⟩ := push₁_mem (k := k) (t := t) z
    have hur : u * push₁ k t z ≤ 1 := mul_le_one₀ hu.2 r₀ r₁
    -- the strand carried does not meet another
    have key : ∀ p : Fin m, x (ofWord (carriedWord k s t)) k (depth k t z) =
        x (ofWord (carriedWord k s t)) (k.succAbove p) (depth k t z) →
        y (ofWord (carriedWord k s t)) k (depth k t z) =
          y (ofWord (carriedWord k s t)) (k.succAbove p) (depth k t z) +
            u * (aside k s t p z -
              y (ofWord (carriedWord k s t)) (k.succAbove p) (depth k t z)) → False := by
      intro p hx hy
      by_cases hu0 : u * push₁ k t z = 0
      · refine Fin.succAbove_ne k p (injective_of_coeff_ne_zero _ hne hx.symm ?_)
        rw [hy, aside, add_sub_cancel_left, ← mul_assoc, hu0, zero_mul, add_zero]
      have hpos : 0 < u * push₁ k t z := lt_of_le_of_ne (mul_nonneg hu.1 r₀) (Ne.symm hu0)
      obtain ⟨hyq, ⟨-, exq, -, hpm⟩ | ⟨-, hp⟩⟩ := coord_carriedWord k s ht (depth k t z)
      · have := (bounds_ofWord t p (depth k t z - (m - k : ℕ))).1.2
        rw [exq, (hpm p).1] at hx
        linarith
      · have := (hp p).2.2
        have := crossingSign_mul_self s
        rw [hy] at hyq
        simp only [aside] at hyq
        nlinarith
    rcases Fin.eq_self_or_eq_succAbove k i with e | ⟨p, e⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove k j with e' | ⟨p', e'⟩ <;>
      simp only [e, e', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at he ⊢ <;>
      simp [Complex.ext_iff] at he
    · exact (key p' he.1 he.2).elim
    · exact (key p he.1.symm he.2.symm).elim
    · obtain rfl : p = p' := by
        refine Fin.succAbove_right_injective (p := k)
          (injective_of_coeff_ne_zero _ hne he.1 ?_)
        have e := he.2
        simp only [aside] at e
        exact mul_left_cancel₀ (show 1 - 3 / 4 * (u * push₁ k t z) ≠ 0 by linarith)
          (by linear_combination e)
      rfl

private lemma homotopic_rowTracks (ht : BraidGroup.toPerm (BraidGroup.ofWord t) = 1) (htn : t ≠ [])
    (hf : StrictMono f) (hfs : ContDiff ℝ ∞ f)
    (hslot : ∀ p : Fin m, f ((p : ℕ) + 1) = (k.succAbove p : ℕ) + 1) :
    Homotopic (rect (m + 1)) (slots (m + 1)) (asideTracks k s t) (rowTracks k s f t) := by
  refine homotopic_of_lineMap (convex_rect _) (homotopic_asideTracks ht).right ?_ ?_ ?_ ?_
  · rintro _ ⟨j, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove k j with e | ⟨p, e⟩ <;>
      simp only [e, rowTracks, slotTracks_slotPoint, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
    · exact contDiff_const
    · exact Complex.equivRealProdCLM.symm.contDiff.comp
        ((hfs.comp ((contDiff_x _ _).comp (contDiff_depth.sub contDiff_const))).prodMk
          (contDiff_aside p))
  · rintro _ ⟨j, rfl⟩ z hz
    rcases Fin.eq_self_or_eq_succAbove k j with e | ⟨p, e⟩ <;>
      simp only [e, rowTracks, slotTracks_slotPoint, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
    obtain ⟨-, -, hy, hx, -⟩ := carried_outside (k := k) (s := s) ht p hz
    simp [slotPoint, hy, hx, hslot]
  · rintro _ ⟨j, rfl⟩ z
    rcases Fin.eq_self_or_eq_succAbove k j with e | ⟨p, e⟩ <;>
      simp only [e, rowTracks, slotTracks_slotPoint, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
    · exact slots_subset ⟨k, rfl⟩
    · have := abs_le.1 (abs_aside_le (k := k) (s := s) (t := t) p z)
      obtain ⟨l₁, l₂⟩ := (placed_mem (t := t) hf hslot p (depth k t z - (m - k : ℕ))).1
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩
  · rintro u hu _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ z hz he
    simp only [asideTracks, rowTracks, slotTracks_slotPoint] at he
    set v := depth k t z
    have hu' : 0 ≤ 1 - u := by linarith [hu.2]
    have key : ∀ p : Fin m, x (ofWord (carriedWord k s t)) k v +
        u * ((k : ℕ) + 1 - x (ofWord (carriedWord k s t)) k v) =
          x (ofWord (carriedWord k s t)) (k.succAbove p) v +
            u * (f (x (ofWord t) p (v - (m - k : ℕ)))
            - x (ofWord (carriedWord k s t)) (k.succAbove p) v) →
        y (ofWord (carriedWord k s t)) k v + u * (0 - y (ofWord (carriedWord k s t)) k v) =
          aside k s t p z → False := fun p hx hy => by
      rcases aside_side (k := k) (s := s) ht htn hz p with ⟨hkm, h₂, hq, -⟩ | hneg
      · have h₁ := (placed_mem (t := t) hf hslot p (v - (m - k : ℕ))).2 hkm
        rw [hq, hkm] at hx
        rw [hkm] at h₁
        nlinarith [mul_nonneg hu.1 (sub_nonneg.2 h₁), mul_nonneg hu' (sub_nonneg.2 h₂)]
      · rw [← hy] at hneg
        nlinarith [(coord_carriedWord k s ht v).1]
    rcases Fin.eq_self_or_eq_succAbove k i with e | ⟨p, e⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove k j with e' | ⟨p', e'⟩ <;>
      simp only [e, e', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at he ⊢ <;>
      simp [Complex.ext_iff, slotPoint] at he
    · exact (key p' he.1 (by linear_combination he.2)).elim
    · exact (key p he.1.symm (by linear_combination -he.2)).elim
    · obtain ⟨ex, ey⟩ := he
      obtain rfl : p = p' := by
        obtain ⟨-, ⟨-, -, -, hpm⟩ | ⟨hmono, hp⟩⟩ := coord_carriedWord k s ht v
        · rw [(hpm p).1, (hpm p').1] at ex
          have hg : StrictMono fun r : ℝ => r + u * (f r - r) := fun r r' hr => by
            exact interp_lt hr (hf hr) hu
          refine Fin.succAbove_right_injective (p := k) (injective_of_coeff_ne_zero _
            (coeff_ne_zero _) (u := v) (by rw [(hpm p).1, (hpm p').1]; exact hg.injective ex) ?_)
          simp only [aside] at ey
          exact mul_left_cancel₀ (show 1 - 3 / 4 * push₁ k t z ≠ 0 by
            linarith [(push₁_mem (k := k) (t := t) z).2]) (by linear_combination ey)
        · refine StrictMono.injective (f := fun r : Fin m =>
            x (ofWord (carriedWord k s t)) (k.succAbove r) v +
              u * (f (x (ofWord t) r (v - (m - k : ℕ)))
              - x (ofWord (carriedWord k s t)) (k.succAbove r) v)) (fun r r' hr => ?_) ex
          have h₁ := hmono hr
          have h₂ : f (x (ofWord t) r (v - (m - k : ℕ))) < f (x (ofWord t) r' (v - (m - k : ℕ))) :=
            hf (by rw [(hp r).1, (hp r').1]; simpa using hr)
          exact interp_lt h₁ h₂ hu
      rfl

private lemma homotopic_bandTracks (ht : BraidGroup.toPerm (BraidGroup.ofWord t) = 1)
    (htn : t ≠ []) (hf : StrictMono f) (hfs : ContDiff ℝ ∞ f) (hhs : ContDiff ℝ ∞ h)
    (hslot : ∀ p : Fin m, f ((p : ℕ) + 1) = (k.succAbove p : ℕ) + 1)
    (hzero : ∀ p : Fin m, h ((k.succAbove p : ℕ) + 1) = 0)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hh : ∀ x, |h x| ≤ 1 / 2)
    (hside : crossingSign s * h ((k : ℕ) + 1) < -(ε / 2)) :
    Homotopic (rect (m + 1)) (slots (m + 1)) (rowTracks k s f t) (bandTracks k f h ε t) := by
  refine homotopic_of_lineMap (convex_rect _) (homotopic_rowTracks ht htn hf hfs hslot).right
    ?_ ?_ ?_ ?_
  · rintro _ ⟨j, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove k j with e | ⟨p, e⟩ <;>
      simp only [e, bandTracks, slotTracks_slotPoint, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
    · exact contDiff_const
    · have hx := hfs.comp
        ((contDiff_x (ofWord t) p).comp ((contDiff_depth (k := k) (t := t)).sub
          (contDiff_const (c := ((m - k : ℕ) : ℝ)))))
      exact Complex.equivRealProdCLM.symm.contDiff.comp (hx.prodMk ((contDiff_const.mul
        ((contDiff_y _ _).comp (contDiff_depth.sub contDiff_const))).add (hhs.comp hx)))
  · rintro _ ⟨j, rfl⟩ z hz
    rcases Fin.eq_self_or_eq_succAbove k j with e | ⟨p, e⟩ <;>
      simp only [e, bandTracks, slotTracks_slotPoint, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
    obtain ⟨-, -, -, hx, hy⟩ := carried_outside (k := k) (s := s) ht p hz
    simp [slotPoint, hy, hx, hslot, hzero]
  · rintro _ ⟨j, rfl⟩ z
    rcases Fin.eq_self_or_eq_succAbove k j with e | ⟨p, e⟩ <;>
      simp only [e, bandTracks, slotTracks_slotPoint, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
    · exact slots_subset ⟨k, rfl⟩
    · set u := depth k t z - (m - k : ℕ)
      have := abs_le.1 (bounds_ofWord t p u).2
      have := abs_le.1 (hh (f (x (ofWord t) p u)))
      obtain ⟨l₁, l₂⟩ := (placed_mem (t := t) hf hslot p u).1
      obtain ⟨e₀, e₁⟩ := hε
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; nlinarith, by simp; nlinarith⟩
  · rintro u hu _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ z hz he
    simp only [rowTracks, bandTracks, slotTracks_slotPoint] at he
    set v := depth k t z
    have key : ∀ p : Fin m, ((k : ℕ) : ℝ) + 1 = f (x (ofWord t) p (v - (m - k : ℕ))) →
        0 = aside k s t p z + u * (ε * y (ofWord t) p (v - (m - k : ℕ)) +
          h (f (x (ofWord t) p (v - (m - k : ℕ)))) - aside k s t p z) → False := fun p hx hy => by
      rcases aside_side (k := k) (s := s) ht htn hz p with ⟨hkm, -⟩ | hneg
      · have h₁ := (placed_mem (t := t) hf hslot p (v - (m - k : ℕ))).2 hkm
        rw [hkm] at hx h₁
        linarith
      · rw [← hx] at hy
        have := abs_le.1 (bounds_ofWord t p (v - (m - k : ℕ))).2
        have hneg' : crossingSign s *
            (ε * y (ofWord t) p (v - (m - k : ℕ)) + h ((k : ℕ) + 1)) < 0 := by
          revert hside
          cases s <;> simp only [crossingSign, Bool.false_eq_true, if_false, if_true] <;>
            intro hside <;> nlinarith [hε.1]
        rcases hu.1.eq_or_lt with hu0 | hu0
        · simp [← hu0] at hy
          simp [← hy] at hneg
        · have h₂ := mul_neg_of_pos_of_neg hu0 hneg'
          have h₃ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hu.2) hneg.le
          exact absurd (congrArg (crossingSign s * ·) hy) (by simp only [mul_zero]; linarith)
    rcases Fin.eq_self_or_eq_succAbove k i with e | ⟨p, e⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove k j with e' | ⟨p', e'⟩ <;>
      simp only [e, e', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at he ⊢ <;>
      simp [Complex.ext_iff, slotPoint] at he
    · exact (key p' he.1 he.2).elim
    · exact (key p he.1.symm he.2.symm).elim
    · obtain ⟨ex, ey⟩ := he
      have hxx := hf.injective ex
      obtain rfl : p = p' := by
        obtain ⟨-, ⟨-, -, -, hpm⟩ | ⟨-, hp⟩⟩ := coord_carriedWord k s ht v
        · refine Fin.succAbove_right_injective (p := k) (injective_of_coeff_ne_zero _
            (coeff_ne_zero _) (u := v) (by rw [(hpm p).1, (hpm p').1, hxx]) ?_)
          have h₁ : (0 : ℝ) < (1 - u) * (1 - 3 / 4 * push₁ k t z) + u * ε := by
            rcases hu.1.eq_or_lt with h | h
            · subst h
              linarith [(push₁_mem (k := k) (t := t) z).2]
            · nlinarith [(push₁_mem (k := k) (t := t) z).2, hu.2, hε.1]
          rw [hxx, ← (hpm p).2, ← (hpm p').2] at ey
          simp only [aside] at ey
          exact mul_left_cancel₀ h₁.ne' (by linear_combination ey)
        · rw [(hp p).1, (hp p').1] at hxx
          exact Fin.ext (by exact_mod_cast add_right_cancel hxx)
      rfl

/-- The carried word moves as the braid in a band bent to the other side of the strand carried. -/
theorem homotopic_carriedWord (k : Fin (m + 1)) (s : Bool)
    (ht : BraidGroup.toPerm (BraidGroup.ofWord t) = 1) (htn : t ≠ [])
    (hf : StrictMono f) (hfs : ContDiff ℝ ∞ f) (hhs : ContDiff ℝ ∞ h)
    (hslot : ∀ p : Fin m, f ((p : ℕ) + 1) = (k.succAbove p : ℕ) + 1)
    (hzero : ∀ p : Fin m, h ((k.succAbove p : ℕ) + 1) = 0)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hh : ∀ x, |h x| ≤ 1 / 2)
    (hside : crossingSign s * h ((k : ℕ) + 1) < -(ε / 2)) :
    Homotopic (rect (m + 1)) (slots (m + 1)) (layerTracks (ofWord (carriedWord k s t)))
      (bentTracks k f h ε t) := by
  have h₃ := homotopic_bandTracks ht htn hf hfs hhs hslot hzero hε hh hside
  refine ((homotopic_asideTracks ht).trans (homotopic_rowTracks ht htn hf hfs hslot)).trans
    (h₃.trans ?_)
  set a : ℝ := ((m - k : ℕ) : ℝ) with ha
  set L : ℝ := (t.length : ℝ) with hL
  have hL0 : 1 ≤ L := by rw [hL]; exact_mod_cast List.length_pos_iff.2 htn
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hT0 : 0 < 2 * a + L := by linarith
  have hlen : ((ofWord t).length : ℝ) = L := by
    rw [show (ofWord t).length = t.length from List.length_map _]
  have key : ∀ φ : ℝ → ℝ, ∀ z w, depth k t w - a = L * (1 - φ z) → ∀ q ∈ slots (m + 1),
      bandTracks k f h ε t q w = bentTracks k f h ε t q (φ z) := by
    rintro φ z w e _ ⟨j, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove k j with ej | ⟨p, ej⟩ <;>
      simp only [ej, bandTracks, bentTracks, slotTracks_slotPoint, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, layerTracks_slot, hlen, ← ha, e]
  have hbent : ∀ q ∈ slots (m + 1), ∀ z,
      bentTracks k f h ε t q z = bandTracks k f h ε t q ((L * z + a) / (2 * a + L)) :=
    fun q hq z => (key id z _ (by simp only [depth, ← ha, ← hL, id]; field_simp; ring) q hq).symm
  have htr : IsTracks (rect (m + 1)) (slots (m + 1)) (bentTracks k f h ε t) :=
    { contDiff := fun q hq => by
        rw [funext (hbent q hq)]
        exact (h₃.right.contDiff q hq).comp (by fun_prop)
      ends := by
        rintro _ ⟨j, rfl⟩ z hz
        rcases Fin.eq_self_or_eq_succAbove k j with ej | ⟨p, ej⟩ <;>
          simp only [ej, bentTracks, slotTracks_slotPoint, Fin.insertNth_apply_same,
            Fin.insertNth_apply_succAbove]
        have e := (isTracks_layerTracks (l := ofWord t) (by rw [bottom_ofWord, ht, inv_one])
          (isSigned_ofWord _)).ends _ ⟨p, rfl⟩ z hz
        dsimp only at e
        rw [e]
        simp [slotPoint, hslot, hzero]
      mem := fun q hq z => by rw [hbent q hq]; exact h₃.right.mem q hq _
      injective := fun q hq q' hq' z e => by
        rw [hbent q hq, hbent q' hq'] at e
        exact h₃.right.injective q hq q' hq' _ e }
  refine (Homotopic.of_eq h₃.right (δ := retime (fun z => ((2 * a + L) * z - a) / L)
    (bentTracks k f h ε t)) fun q hq => funext fun z =>
      key (fun z => ((2 * a + L) * z - a) / L) z z ?_ q hq).trans
        (htr.homotopic_retime_id (by fun_prop) (fun z hz => ?_) fun z hz => ?_)
  · simp only [depth, ← ha, ← hL]
    field_simp
    ring
  · exact div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hT0.le hz]) (by linarith)
  · exact (one_le_div (by linarith : (0 : ℝ) < L)).2
      (by nlinarith [mul_nonneg hT0.le (sub_nonneg.2 hz)])

end Canon.PlaneMotion
