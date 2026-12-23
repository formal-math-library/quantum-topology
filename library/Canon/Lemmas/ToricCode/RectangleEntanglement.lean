import Canon.Lemmas.Quantum.FlatSpectrum
import Canon.Lemmas.ToricCode.Operators
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Entanglement of a rectangle in the code space of the toric code

Let `Λ` be the set of the edges of the `L × L` torus whose two ends lie in a block of
`(a + 1) × (b + 1)` vertices that does not wrap around the torus. A vector of the code space,
written as a function of a bit pattern on `Λ` and one outside `Λ`, vanishes unless the pattern on
`Λ` is the coboundary of a function on the block; its rows depend only on the values of this
function on the perimeter, normalised to vanish at one corner, and rows with different values are
orthogonal and all have the same norm. Hence the reduced density matrix of a unit vector on `Λ`
has `2 ^ (2 (a + b) - 1)` equal nonzero eigenvalues.

## Main results

* `ToricCode.Rectangle.exists_flat_decomposition`: the data of a flat Schmidt decomposition.
* `ToricCode.Rectangle.sum_negMulLog_eigenvalues`: the entropy of the rectangle.
* `ToricCode.Rectangle.card_eigenvalues_ne_zero`: the rank of its reduced density matrix.
* `ToricCode.exists_norm_eq_one_mem_codeSpace`: the code space has a unit vector.
-/

open scoped ComplexConjugate

namespace ToricCode

/-- The code space of the toric code has a unit vector. -/
theorem exists_norm_eq_one_mem_codeSpace (L : ℕ) [NeZero L] :
    ∃ ψ ∈ codeSpace L, ‖ψ‖ = 1 := by
  refine ⟨((‖classVec L 0‖ : ℂ))⁻¹ • classVec L 0, ?_,
    norm_smul_inv_norm (classVec_ne_zero L 0)⟩
  refine (codeSpace L).smul_mem _ ⟨fun s => ?_, fun p => ?_⟩
  · rw [vertexOp_eq_pauliXString]; exact (classVec_fixed L 0).1 s
  · rw [plaquetteOp_eq_pauliZString]; exact (classVec_fixed L 0).2 p

namespace Rectangle

variable {L : ℕ} [NeZero L] (i j : ZMod L) (a b : ℕ)

/-- A vertex lies in the block of `(a + 1) × (b + 1)` vertices with lower-left corner `(i, j)`. -/
def InBlock (v : ZMod L × ZMod L) : Prop := (v.1 - i).val ≤ a ∧ (v.2 - j).val ≤ b

/-- A vertex lies in the block and on its perimeter. -/
def OnPerimeter (v : ZMod L × ZMod L) : Prop :=
  InBlock i j a b v ∧
    ((v.1 - i).val = 0 ∨ (v.1 - i).val = a ∨ (v.2 - j).val = 0 ∨ (v.2 - j).val = b)

/-- An edge has both of its ends in the block. -/
def EdgeInBlock (e : ZMod L × ZMod L × Fin 2) : Prop :=
  InBlock i j a b (e.1, e.2.1) ∧
    InBlock i j a b (if e.2.2 = 0 then (e.1 + 1, e.2.1) else (e.1, e.2.1 + 1))

open Classical in
/-- The potential of a bit pattern on the block: its sum along the path that runs from the corner
`(i, j)` first along the bottom side and then upwards; outside the block it is zero. -/
noncomputable def potential (c : ZMod L × ZMod L × Fin 2 → ZMod 2) (v : ZMod L × ZMod L) :
    ZMod 2 :=
  if InBlock i j a b v then
    (∑ k ∈ Finset.range (v.1 - i).val, c (i + k, j, 0)) +
      ∑ k ∈ Finset.range (v.2 - j).val, c (v.1, j + k, 1)
  else 0

omit [NeZero L] in
/-- Coordinates below `L` determine the point. -/
theorem val_add_natCast_sub {n : ℕ} (hn : n < L) : (i + n - i).val = n := by
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hn]

/-- A step backwards from the coordinate `0` has coordinate `L - 1`. -/
theorem sub_one_eq : i - 1 = i + ((L - 1 : ℕ) : ZMod L) := by
  rw [Nat.cast_sub (NeZero.one_le), ZMod.natCast_self, Nat.cast_one, zero_sub, ← sub_eq_add_neg]

omit [NeZero L] in
/-- The block in coordinates. -/
theorem inBlock_coord {m n : ℕ} (hm : m < L) (hn : n < L) :
    InBlock i j a b (i + m, j + n) ↔ m ≤ a ∧ n ≤ b := by
  rw [InBlock, val_add_natCast_sub i hm, val_add_natCast_sub j hn]

variable {i j a b}

/-- A point of the block is the translate of its coordinates. -/
theorem exists_coord {v : ZMod L × ZMod L} (hv : InBlock i j a b v) :
    ∃ x ≤ a, ∃ y ≤ b, v = (i + (x : ZMod L), j + (y : ZMod L)) := by
  refine ⟨_, hv.1, _, hv.2, ?_⟩
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel, add_sub_cancel]

variable (i j a b)

omit [NeZero L] in
/-- The potential in coordinates. -/
theorem potential_coord (c : ZMod L × ZMod L × Fin 2 → ZMod 2) {x y : ℕ} (hx : x ≤ a) (hy : y ≤ b)
    (hxL : x < L) (hyL : y < L) :
    potential i j a b c (i + x, j + y) =
      (∑ k ∈ Finset.range x, c (i + k, j, 0)) + ∑ k ∈ Finset.range y, c (i + x, j + k, 1) := by
  rw [potential, if_pos ((inBlock_coord i j a b hxL hyL).2 ⟨hx, hy⟩), val_add_natCast_sub i hxL,
    val_add_natCast_sub j hyL]

omit [NeZero L] in
/-- The potential is additive. -/
theorem potential_add (c c' : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    potential i j a b (c + c') = potential i j a b c + potential i j a b c' := by
  funext v
  simp only [potential, Pi.add_apply, Finset.sum_add_distrib]
  split_ifs <;> abel

omit [NeZero L] in
/-- The potential vanishes at the corner. -/
theorem potential_corner (c : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    potential i j a b c (i, j) = 0 := by
  simp [potential]

omit [NeZero L] in
/-- The potential vanishes outside the block. -/
theorem potential_eq_zero (c : ZMod L × ZMod L × Fin 2 → ZMod 2) {v : ZMod L × ZMod L}
    (hv : ¬InBlock i j a b v) : potential i j a b c v = 0 := by
  rw [potential, if_neg hv]

variable {a b} (ha' : a + 2 ≤ L) (hb' : b + 2 ≤ L)

include ha' hb'

omit [NeZero L] hb' in
/-- The horizontal edges of the block. -/
theorem edgeInBlock_zero {x y : ℕ} (hx : x < L) (hy : y < L) :
    EdgeInBlock i j a b (i + x, j + y, 0) ↔ x < a ∧ y ≤ b := by
  simp only [EdgeInBlock, ↓reduceIte]
  rw [inBlock_coord i j a b hx hy]
  refine ⟨fun ⟨⟨hxa, hyb⟩, h⟩ => ?_, fun ⟨hxa, hyb⟩ => ⟨⟨hxa.le, hyb⟩, ?_⟩⟩
  · rw [add_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_add,
      inBlock_coord i j a b (by omega) hy] at h
    exact ⟨h.1, hyb⟩
  · rw [add_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_add,
      inBlock_coord i j a b (by omega) hy]
    exact ⟨hxa, hyb⟩

omit [NeZero L] ha' in
/-- The vertical edges of the block. -/
theorem edgeInBlock_one {x y : ℕ} (hx : x < L) (hy : y < L) :
    EdgeInBlock i j a b (i + x, j + y, 1) ↔ x ≤ a ∧ y < b := by
  simp only [EdgeInBlock, (by decide : ¬(1 : Fin 2) = 0), if_false]
  rw [inBlock_coord i j a b hx hy]
  refine ⟨fun ⟨⟨hxa, hyb⟩, h⟩ => ?_, fun ⟨hxa, hyb⟩ => ⟨⟨hxa, hyb.le⟩, ?_⟩⟩
  · rw [add_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_add,
      inBlock_coord i j a b hx (by omega)] at h
    exact ⟨hxa, h.2⟩
  · rw [add_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_add,
      inBlock_coord i j a b hx (by omega)]
    exact ⟨hxa, hyb⟩

/-- The potential depends on the edges of the block alone. -/
theorem potential_congr {c c' : ZMod L × ZMod L × Fin 2 → ZMod 2}
    (h : ∀ e, EdgeInBlock i j a b e → c e = c' e) :
    potential i j a b c = potential i j a b c' := by
  funext v
  by_cases hv : InBlock i j a b v
  · obtain ⟨x, hx, y, hy, rfl⟩ := exists_coord hv
    rw [potential_coord i j a b c hx hy (by omega) (by omega),
      potential_coord i j a b c' hx hy (by omega) (by omega)]
    congr 1 <;> refine Finset.sum_congr rfl fun k hk => h _ ?_ <;> rw [Finset.mem_range] at hk
    · have := (edgeInBlock_zero i j ha' (b := b) (x := k) (y := 0) (by omega) (by omega)).2
        ⟨by omega, Nat.zero_le _⟩
      simpa using this
    · exact (edgeInBlock_one i j hb' (by omega) (by omega)).2 ⟨hx, by omega⟩
  · rw [potential_eq_zero i j a b c hv, potential_eq_zero i j a b c' hv]

omit [NeZero L] in
/-- The coboundary of the potential of a cocycle on a horizontal edge of the block. -/
theorem coboundary_potential_zero {c : ZMod L × ZMod L × Fin 2 → ZMod 2} (hc : IsCocycle c)
    {x y : ℕ} (hx : x < a) (hy : y ≤ b) :
    coboundary (potential i j a b c) (i + x, j + y, 0) = c (i + x, j + y, 0) := by
  rw [coboundary_apply_zero, add_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_add,
    potential_coord i j a b c hx hy (by omega) (by omega),
    potential_coord i j a b c hx.le hy (by omega) (by omega)]
  clear hy
  induction y with
  | zero =>
    have key : ∀ p q : ZMod 2, p + q + 0 + (p + 0) = q := by decide
    simp only [Finset.range_zero, Finset.sum_empty, Finset.sum_range_succ, Nat.cast_zero, add_zero]
    simpa using key (∑ k ∈ Finset.range x, c (i + k, j, 0)) (c (i + x, j, 0))
  | succ y ih =>
    have key : ∀ p p' u u' v v' w w' : ZMod 2, p + u + (p' + u') = w → w + w' + v' + v = 0 →
        p + (u + v) + (p' + (u' + v')) = w' := by decide
    rw [Finset.sum_range_succ _ y, Finset.sum_range_succ _ y]
    refine key _ _ _ _ _ _ _ _ ih ?_
    have h := hc (i + x) (j + y)
    simp only [Nat.cast_succ, ← add_assoc] at h ⊢
    exact h

/-- On the edges of the block a cocycle is the coboundary of its potential. -/
theorem coboundary_potential {c : ZMod L × ZMod L × Fin 2 → ZMod 2} (hc : IsCocycle c)
    {e : ZMod L × ZMod L × Fin 2} (he : EdgeInBlock i j a b e) :
    coboundary (potential i j a b c) e = c e := by
  obtain ⟨u, w, d⟩ := e
  obtain ⟨x, hx, y, hy, huw⟩ := exists_coord he.1
  simp only [Prod.mk.injEq] at huw
  obtain ⟨rfl, rfl⟩ := huw
  revert d
  refine Fin.forall_fin_two.2 ⟨fun he => ?_, fun he => ?_⟩
  · rw [edgeInBlock_zero i j ha' (by omega) (by omega)] at he
    exact coboundary_potential_zero i j ha' hb' hc he.1 he.2
  · rw [edgeInBlock_one i j hb' (by omega) (by omega)] at he
    have key : ∀ p q r : ZMod 2, p + (q + r) + (p + q) = r := by decide
    rw [coboundary_apply_one, add_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_add,
      potential_coord i j a b c hx he.2 (by omega) (by omega),
      potential_coord i j a b c hx hy (by omega) (by omega), Finset.sum_range_succ]
    exact key _ _ _

/-- The potential of a coboundary is the function minus its value at the corner. -/
theorem potential_coboundary (g : ZMod L × ZMod L → ZMod 2) {v : ZMod L × ZMod L}
    (hv : InBlock i j a b v) :
    potential i j a b (coboundary g) v = g v + g (i, j) := by
  have tele : ∀ (h : ℕ → ZMod 2) (n : ℕ),
      ∑ k ∈ Finset.range n, (h (k + 1) + h k) = h n + h 0 := by
    intro h n
    induction n with
    | zero => simp [ZModModule.add_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      exact (by decide : ∀ p q r : ZMod 2, p + q + (r + p) = r + q) _ _ _
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_coord hv
  rw [potential_coord i j a b _ hx hy (by omega) (by omega)]
  simp only [coboundary_apply_zero, coboundary_apply_one]
  have h1 := tele (fun k => g (i + k, j)) x
  have h2 := tele (fun k => g (i + x, j + k)) y
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero] at h1 h2
  rw [h1, h2]
  exact (by decide : ∀ p q r : ZMod 2, p + q + (r + p) = r + q) _ _ _

/-- A function that vanishes off the interior of the block has a coboundary supported on the
edges of the block. -/
theorem coboundary_eq_zero {g : ZMod L × ZMod L → ZMod 2}
    (hout : ∀ v, ¬InBlock i j a b v → g v = 0) (hper : ∀ v, OnPerimeter i j a b v → g v = 0)
    {e : ZMod L × ZMod L × Fin 2} (he : ¬EdgeInBlock i j a b e) : coboundary g e = 0 := by
  have hint : ∀ v, g v ≠ 0 → ∃ x y : ℕ, 0 < x ∧ x < a ∧ 0 < y ∧ y < b ∧
      v = (i + (x : ZMod L), j + (y : ZMod L)) := by
    intro v hv
    have hB : InBlock i j a b v := of_not_not fun h => hv (hout v h)
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_coord hB
    have hP : ¬OnPerimeter i j a b (i + (x : ZMod L), j + (y : ZMod L)) := fun h => hv (hper _ h)
    simp only [OnPerimeter, hB, true_and, val_add_natCast_sub i (show x < L by omega),
      val_add_natCast_sub j (show y < L by omega)] at hP
    exact ⟨x, y, by omega, by omega, by omega, by omega, rfl⟩
  have inBlk : ∀ x y : ℕ, x ≤ a → y ≤ b → InBlock i j a b (i + (x : ZMod L), j + (y : ZMod L)) :=
    fun x y hx hy => (inBlock_coord i j a b (by omega) (by omega)).2 ⟨hx, hy⟩
  obtain ⟨u, w, d⟩ := e
  revert d
  refine Fin.forall_fin_two.2 ⟨fun he => ?_, fun he => ?_⟩
  · have hz : g (u, w) = 0 ∧ g (u + 1, w) = 0 := by
      constructor <;> by_contra hne <;> apply he <;>
        obtain ⟨x, y, hx0, hxa, hy0, hyb, hv⟩ := hint _ hne <;>
        simp only [Prod.mk.injEq] at hv <;> simp only [EdgeInBlock, ↓reduceIte]
      · rw [hv.1, hv.2]
        refine ⟨inBlk x y hxa.le hyb.le, ?_⟩
        rw [add_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_add]
        exact inBlk _ y hxa hyb.le
      · rw [eq_sub_of_add_eq hv.1, hv.2, sub_add_cancel]
        refine ⟨?_, inBlk x y hxa.le hyb.le⟩
        rw [add_sub_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_sub hx0]
        exact inBlk _ y (by omega) hyb.le
    rw [coboundary_apply_zero, hz.1, hz.2, add_zero]
  · have hz : g (u, w) = 0 ∧ g (u, w + 1) = 0 := by
      constructor <;> by_contra hne <;> apply he <;>
        obtain ⟨x, y, hx0, hxa, hy0, hyb, hv⟩ := hint _ hne <;>
        simp only [Prod.mk.injEq] at hv <;>
        simp only [EdgeInBlock, (by decide : ¬(1 : Fin 2) = 0), if_false]
      · rw [hv.1, hv.2]
        refine ⟨inBlk x y hxa.le hyb.le, ?_⟩
        rw [add_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_add]
        exact inBlk x _ hxa.le hyb
      · rw [hv.1, eq_sub_of_add_eq hv.2, sub_add_cancel]
        refine ⟨?_, inBlk x y hxa.le hyb.le⟩
        rw [add_sub_assoc, ← Nat.cast_one (R := ZMod L), ← Nat.cast_sub hy0]
        exact inBlk x _ hxa.le (by omega)
    rw [coboundary_apply_one, hz.1, hz.2, add_zero]

/-- A cocycle supported on the edges of the block vanishes on those of its perimeter, hence its
potential vanishes on the perimeter. -/
theorem potential_perimeter_eq_zero {d : ZMod L × ZMod L × Fin 2 → ZMod 2} (hd : IsCocycle d)
    (hout : ∀ e, ¬EdgeInBlock i j a b e → d e = 0) {v : ZMod L × ZMod L}
    (hv : OnPerimeter i j a b v) : potential i j a b d v = 0 := by
  have out : ∀ m n : ℕ, m < L → n < L → (a < m ∨ b < n) → ∀ k : Fin 2,
      d (i + (m : ZMod L), j + (n : ZMod L), k) = 0 := fun m n hm hn h k => hout _ fun he => by
    have := (inBlock_coord i j a b hm hn).1 he.1
    omega
  have bottom : ∀ x < a, d (i + (x : ZMod L), j, 0) = 0 := fun x hx => by
    have h := hd (i + x) (j - 1)
    rw [sub_add_cancel, sub_one_eq j, add_assoc i, ← Nat.cast_one (R := ZMod L), ← Nat.cast_add,
      out _ _ (by omega) (by omega) (Or.inr (by omega)),
      out _ _ (by omega) (by omega) (Or.inr (by omega)),
      out _ _ (by omega) (by omega) (Or.inr (by omega))] at h
    simpa using h
  have left : ∀ y < b, d (i, j + (y : ZMod L), 1) = 0 := fun y hy => by
    have h := hd (i - 1) (j + y)
    rw [sub_add_cancel, sub_one_eq i, add_assoc j, ← Nat.cast_one (R := ZMod L), ← Nat.cast_add,
      out _ _ (by omega) (by omega) (Or.inl (by omega)),
      out _ _ (by omega) (by omega) (Or.inl (by omega)),
      out _ _ (by omega) (by omega) (Or.inl (by omega))] at h
    simpa using h
  have top : ∀ x < a, d (i + (x : ZMod L), j + (b : ZMod L), 0) = 0 := fun x hx => by
    have hv1 : ∀ m : ℕ, m < L → d (i + (m : ZMod L), j + (b : ZMod L), 1) = 0 := fun m hm =>
      hout _ fun he => by
        have := (edgeInBlock_one i j hb' hm (by omega)).1 he
        omega
    have h := hd (i + x) (j + b)
    rw [add_assoc j, add_assoc i, ← Nat.cast_one (R := ZMod L), ← Nat.cast_add, ← Nat.cast_add,
      out x (b + 1) (by omega) (by omega) (Or.inr (by omega)),
      hv1 _ (by omega), hv1 _ (by omega)] at h
    simpa using h
  have right : ∀ y < b, d (i + (a : ZMod L), j + (y : ZMod L), 1) = 0 := fun y hy => by
    have hh : ∀ n : ℕ, n < L → d (i + (a : ZMod L), j + (n : ZMod L), 0) = 0 := fun n hn =>
      hout _ fun he => by
        have := (edgeInBlock_zero i j ha' (by omega) hn).1 he
        omega
    have h := hd (i + a) (j + y)
    rw [add_assoc j, add_assoc i, ← Nat.cast_one (R := ZMod L), ← Nat.cast_add, ← Nat.cast_add,
      hh _ (by omega), hh _ (by omega),
      out (a + 1) y (by omega) (by omega) (Or.inl (by omega))] at h
    simpa using h
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_coord hv.1
  have hxy := hv.2
  rw [val_add_natCast_sub i (show x < L by omega),
    val_add_natCast_sub j (show y < L by omega)] at hxy
  rw [potential_coord i j a b d hx hy (by omega) (by omega)]
  have h0 : ∑ k ∈ Finset.range x, d (i + k, j, 0) = 0 :=
    Finset.sum_eq_zero fun k hk => bottom k (by rw [Finset.mem_range] at hk; omega)
  rcases hxy with hxy | hxy | hxy | hxy
  · subst hxy
    rw [h0, zero_add]
    refine Finset.sum_eq_zero fun k hk => ?_
    simpa using left k (by rw [Finset.mem_range] at hk; omega)
  · rw [h0, zero_add, hxy]
    exact Finset.sum_eq_zero fun k hk => right k (by rw [Finset.mem_range] at hk; omega)
  · rw [h0, zero_add, hxy, Finset.range_zero, Finset.sum_empty]
  · have htop : ∀ n ≤ a, potential i j a b d (i + (n : ZMod L), j + (b : ZMod L)) = 0 := by
      intro n hn
      induction n with
      | zero =>
        rw [potential_coord i j a b d (Nat.zero_le _) le_rfl (by omega) (by omega)]
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, add_zero]
        exact Finset.sum_eq_zero fun k hk => left k (Finset.mem_range.1 hk)
      | succ n ih =>
        have h := coboundary_potential_zero i j ha' hb' hd hn le_rfl
        rw [top n hn, coboundary_apply_zero, ih (by omega), add_zero] at h
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact h
    rw [hxy, ← potential_coord i j a b d hx le_rfl (by omega) (by omega)]
    exact htop x hx

/-- The perimeter without its corner has `2 (a + b) - 1` vertices. -/
theorem card_perimeter_sub_corner (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.card {v : ZMod L × ZMod L // OnPerimeter i j a b v ∧ v ≠ (i, j)} = 2 * (a + b) - 1 := by
  classical
  set B := Finset.range (a + 1) ×ˢ Finset.range (b + 1)
  set I := Finset.Ioo 0 a ×ˢ Finset.Ioo 0 b
  have hIB : I ⊆ B := fun p => by simp [I, B]; omega
  have h0 : ((0, 0) : ℕ × ℕ) ∈ B \ I := by simp [I, B]
  let φ : ℕ × ℕ → ZMod L × ZMod L := fun p => (i + (p.1 : ZMod L), j + (p.2 : ZMod L))
  have hφ : Set.InjOn φ ((B \ I).erase (0, 0)) := by
    intro p hp q hq h
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff, B, I,
      Finset.mem_product, Finset.mem_range] at hp hq
    simp only [φ, Prod.mk.injEq, add_right_inj] at h
    have h1 := congrArg ZMod.val h.1
    have h2 := congrArg ZMod.val h.2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1 h2
    exact Prod.ext h1 h2
  have hset : Finset.univ.filter (fun v => OnPerimeter i j a b v ∧ v ≠ (i, j)) =
      ((B \ I).erase (0, 0)).image φ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase,
      Finset.mem_sdiff, Finset.mem_product, Finset.mem_range, Finset.mem_Ioo, B, I, φ]
    constructor
    · rintro ⟨hv, hne⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := exists_coord hv.1
      have hxy := hv.2
      rw [val_add_natCast_sub i (show x < L by omega),
        val_add_natCast_sub j (show y < L by omega)] at hxy
      refine ⟨(x, y), ⟨fun h => hne ?_, ⟨by omega, by omega⟩, by omega⟩, rfl⟩
      simp only [Prod.mk.injEq] at h
      simp [h.1, h.2]
    · rintro ⟨⟨x, y⟩, ⟨hne, ⟨hx, hy⟩, hI⟩, rfl⟩
      refine ⟨
        ⟨(inBlock_coord i j a b (by omega) (by omega)).2 ⟨by omega, by omega⟩, ?_⟩, fun h => ?_⟩
      · rw [val_add_natCast_sub i (show x < L by omega),
          val_add_natCast_sub j (show y < L by omega)]
        omega
      · simp only [Prod.mk.injEq, add_eq_left] at h
        have h1 := congrArg ZMod.val h.1
        have h2 := congrArg ZMod.val h.2
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at h1 h2
        exact hne (Prod.ext h1 h2)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset, Finset.card_image_of_injOn hφ,
    Finset.card_erase_of_mem h0, Finset.card_sdiff_of_subset hIB]
  simp only [B, I, Finset.card_product, Finset.card_range, Nat.card_Ioo, Nat.sub_zero]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  simp only [Nat.add_sub_cancel_left]
  have : (1 + a + 1) * (1 + b + 1) = a * b + 2 * a + 2 * b + 4 := by ring
  omega

omit ha' hb'

/-- The reduced density matrix of a code vector on a rectangle has a flat Schmidt decomposition
with `2 ^ (2 (a + b) - 1)` blocks. -/
theorem exists_flat_decomposition (ha : 1 ≤ a) (ha' : a + 2 ≤ L) (hb : 1 ≤ b) (hb' : b + 2 ≤ L)
    {Λ : Finset (ZMod L × ZMod L × Fin 2)} (hΛ : ∀ e, e ∈ Λ ↔ EdgeInBlock i j a b e)
    {ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)} (hψ : ψ ∈ codeSpace L)
    (hnorm : ‖ψ‖ = 1) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (S : Finset (Λ → ZMod 2))
      (f : (Λ → ZMod 2) → K) (m : ℕ) (N : ℂ),
      Fintype.card K = 2 ^ (2 * (a + b) - 1) ∧ 0 < m ∧
      (∀ s, s ∉ S → ∀ z, ψ.ofLp
        ((Equiv.piEquivPiSubtypeProd (· ∈ Λ) fun _ => ZMod 2).symm (s, z)) = 0) ∧
      (∀ k, (S.filter fun s => f s = k).card = m) ∧
      (∀ s ∈ S, ∀ t ∈ S, ∑ z, ψ.ofLp
          ((Equiv.piEquivPiSubtypeProd (· ∈ Λ) fun _ => ZMod 2).symm (s, z)) *
        conj (ψ.ofLp ((Equiv.piEquivPiSubtypeProd (· ∈ Λ) fun _ => ZMod 2).symm (t, z))) =
          if f s = f t then N else 0) ∧
      ∑ s, ∑ z, ψ.ofLp ((Equiv.piEquivPiSubtypeProd (· ∈ Λ) fun _ => ZMod 2).symm (s, z)) *
        conj (ψ.ofLp ((Equiv.piEquivPiSubtypeProd (· ∈ Λ) fun _ => ZMod 2).symm (s, z))) = 1 := by
  classical
  have hX : ∀ g x, ψ.ofLp (x + coboundary g) = ψ.ofLp x :=
    (forall_pauliXString_starVec_apply_eq_iff L ψ).1 fun s => by
      rw [← vertexOp_eq_pauliXString]; exact hψ.1 s
  have hZ : ∀ x, ¬IsCocycle x → ψ.ofLp x = 0 :=
    (forall_pauliZString_faceVec_apply_eq_iff L ψ).1 fun p => by
      rw [← plaquetteOp_eq_pauliZString]; exact hψ.2 p
  set glue := (Equiv.piEquivPiSubtypeProd (· ∈ Λ) fun _ => ZMod 2).symm with hglue
  have glue_mem : ∀ s z e (h : e ∈ Λ), glue (s, z) e = s ⟨e, h⟩ := fun s z e h => by
    simp [hglue, h]
  have glue_not_mem : ∀ s z e (h : e ∉ Λ), glue (s, z) e = z ⟨e, h⟩ := fun s z e h => by
    simp [hglue, h]
  have glue_add : ∀ s s' z z', glue (s + s', z + z') = glue (s, z) + glue (s', z') := by
    intro s s' z z'
    funext e
    by_cases h : e ∈ Λ <;> simp [hglue, h]
  let pot : (Λ → ZMod 2) → ZMod L × ZMod L → ZMod 2 := fun s =>
    potential i j a b (glue (s, 0))
  have pot_glue : ∀ s z, potential i j a b (glue (s, z)) = pot s := fun s z =>
    potential_congr i j ha' hb' fun e he => by
      rw [glue_mem _ _ _ ((hΛ e).2 he), glue_mem _ _ _ ((hΛ e).2 he)]
  have pot_add : ∀ s t, pot (s + t) = pot s + pot t := fun s t => by
    simp only [pot]
    rw [← potential_add, ← glue_add, add_zero]
  let S : Finset (Λ → ZMod 2) :=
    Finset.univ.filter fun s => ∀ e : Λ, coboundary (pot s) e = s e
  have mem_S : ∀ s, s ∈ S ↔ ∀ e : Λ, coboundary (pot s) e = s e := fun s => by simp [S]
  have S_add : ∀ s t, s ∈ S → t ∈ S → s + t ∈ S := by
    intro s t hs ht
    rw [mem_S] at hs ht ⊢
    intro e
    rw [pot_add, coboundary_add, Pi.add_apply, hs, ht, Pi.add_apply]
  have supp : ∀ s, s ∉ S → ∀ z, ψ.ofLp (glue (s, z)) = 0 := by
    intro s hs z
    refine hZ _ fun hc => hs ((mem_S s).2 fun e => ?_)
    rw [← pot_glue s z, coboundary_potential i j ha' hb' hc ((hΛ _).1 e.2), glue_mem _ _ _ e.2]
  let f : (Λ → ZMod 2) → {v : ZMod L × ZMod L // OnPerimeter i j a b v ∧ v ≠ (i, j)} → ZMod 2 :=
    fun s v => pot s v
  have f_add : ∀ s t, f (s + t) = f s + f t := fun s t => by
    funext v
    simp only [f, pot_add, Pi.add_apply]
  have surj : ∀ k, ∃ s ∈ S, f s = k := by
    intro k
    let g : ZMod L × ZMod L → ZMod 2 := fun v =>
      if h : OnPerimeter i j a b v ∧ v ≠ (i, j) then k ⟨v, h⟩ else 0
    have hg : g (i, j) = 0 := dif_neg fun h => h.2 rfl
    have hpot : ∀ v, InBlock i j a b v → pot (fun e => coboundary g e) v = g v := by
      intro v hv
      rw [show pot (fun e : Λ => coboundary g e) = potential i j a b (coboundary g) from
        potential_congr i j ha' hb' fun e he => glue_mem _ _ _ ((hΛ e).2 he),
        potential_coboundary i j ha' hb' g hv, hg, add_zero]
    refine ⟨fun e => coboundary g e, (mem_S _).2 fun e => ?_, funext fun v => ?_⟩
    · obtain ⟨⟨u, w, d⟩, he⟩ := e
      have he' := (hΛ _).1 he
      revert d
      refine Fin.forall_fin_two.2 ⟨fun he he' => ?_, fun he he' => ?_⟩
      · simp only [coboundary_apply_zero, hpot _ he'.1]
        rw [hpot _ (by simpa using he'.2)]
      · simp only [coboundary_apply_one, hpot _ he'.1]
        rw [hpot _ (by simpa using he'.2)]
    · simp only [f]
      rw [hpot _ v.2.1.1]
      exact dif_pos v.2
  have perimeter_eq : ∀ s t, f s = f t → ∀ v, OnPerimeter i j a b v → (pot s + pot t) v = 0 := by
    intro s t hst v hv
    by_cases hc : v = (i, j)
    · subst hc
      simp [pot, potential_corner]
    · rw [Pi.add_apply, show pot s v = pot t v from congrFun hst ⟨v, hv, hc⟩]
      exact ZModModule.add_self _
  have same : ∀ s ∈ S, ∀ t ∈ S, f s = f t → ∀ z,
      ψ.ofLp (glue (t, z)) = ψ.ofLp (glue (s, z)) := by
    intro s hs t ht hst z
    rw [← hX (pot s + pot t) (glue (s, z))]
    refine congrArg _ ?_
    funext e
    by_cases he : e ∈ Λ
    · rw [Pi.add_apply, glue_mem _ _ _ he, glue_mem _ _ _ he, coboundary_add, Pi.add_apply,
        (mem_S s).1 hs ⟨e, he⟩, (mem_S t).1 ht ⟨e, he⟩, ← add_assoc, ZModModule.add_self,
        zero_add]
    · rw [Pi.add_apply, glue_not_mem _ _ _ he, glue_not_mem _ _ _ he,
        coboundary_eq_zero i j ha' hb' (fun v hv => by simp [pot, potential_eq_zero i j a b _ hv])
          (perimeter_eq s t hst) (fun h => he ((hΛ e).2 h)), add_zero]
  have orth : ∀ s t, f s ≠ f t → ∀ z,
      ψ.ofLp (glue (s, z)) * conj (ψ.ofLp (glue (t, z))) = 0 := by
    intro s t hne z
    by_contra h
    have hcs : IsCocycle (glue (s, z)) := of_not_not fun hc => h (by rw [hZ _ hc, zero_mul])
    have hct : IsCocycle (glue (t, z)) := of_not_not fun hc =>
      h (by rw [hZ _ hc, map_zero, mul_zero])
    refine hne (funext fun v => ?_)
    have hd := potential_perimeter_eq_zero i j ha' hb' (hcs.add hct) (fun e he => by
      have he' : e ∉ Λ := fun hm => he ((hΛ e).1 hm)
      rw [Pi.add_apply, glue_not_mem _ _ _ he', glue_not_mem _ _ _ he']
      exact ZModModule.add_self _) v.2.1
    rw [potential_add, pot_glue, pot_glue, Pi.add_apply] at hd
    exact (by decide : ∀ p q : ZMod 2, p + q = 0 → p = q) _ _ hd
  have norm_eq : ∀ s ∈ S, ∑ z, ψ.ofLp (glue (s, z)) * conj (ψ.ofLp (glue (s, z))) =
      ∑ z, ψ.ofLp (glue (0, z)) * conj (ψ.ofLp (glue (0, z))) := by
    intro s hs
    let w : {e // e ∉ Λ} → ZMod 2 := fun e => coboundary (pot s) e
    have hw : coboundary (pot s) = glue (s, w) := by
      funext e
      by_cases he : e ∈ Λ
      · rw [glue_mem _ _ _ he, (mem_S s).1 hs ⟨e, he⟩]
      · rw [glue_not_mem _ _ _ he]
    symm
    refine Fintype.sum_equiv (Equiv.addRight w) _ _ fun z => ?_
    rw [Equiv.coe_addRight, show glue (s, z + w) = glue (0, z) + coboundary (pot s) by
      rw [hw, ← glue_add, zero_add], hX]
  refine ⟨{v : ZMod L × ZMod L // OnPerimeter i j a b v ∧ v ≠ (i, j)} → ZMod 2, inferInstance,
    inferInstance, S, f, (S.filter fun s => f s = 0).card,
    ∑ z, ψ.ofLp (glue (0, z)) * conj (ψ.ofLp (glue (0, z))), ?_, ?_, supp, fun k => ?_, ?_, ?_⟩
  · rw [Fintype.card_fun, ZMod.card, ← Nat.card_eq_fintype_card,
      card_perimeter_sub_corner i j ha' hb' ha hb]
  · obtain ⟨s, hs, hf⟩ := surj 0
    exact Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, hf⟩⟩
  · obtain ⟨t, ht, rfl⟩ := surj k
    refine Finset.card_bij' (fun s _ => s + t) (fun s _ => s + t) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨S_add _ _ hs.1 ht, by rw [f_add, hs.2]; exact ZModModule.add_self _⟩
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨S_add _ _ hs.1 ht, by rw [f_add, hs.2, zero_add]⟩
    · intro s _
      rw [add_assoc, ZModModule.add_self, add_zero]
    · intro s _
      rw [add_assoc, ZModModule.add_self, add_zero]
  · intro s hs t ht
    split_ifs with hst
    · rw [← norm_eq s hs]
      exact Finset.sum_congr rfl fun z _ => by rw [same s hs t ht hst z]
    · exact Finset.sum_eq_zero fun z _ => orth s t hst z
  · rw [← Fintype.sum_prod_type', Equiv.sum_comp glue fun x => ψ.ofLp x * conj (ψ.ofLp x)]
    simp only [Complex.mul_conj']
    have h := EuclideanSpace.norm_sq_eq ψ
    rw [hnorm, one_pow] at h
    exact_mod_cast h.symm

variable (ha : 1 ≤ a) (ha' : a + 2 ≤ L) (hb : 1 ≤ b) (hb' : b + 2 ≤ L)
  {Λ : Finset (ZMod L × ZMod L × Fin 2)} (hΛ : ∀ e, e ∈ Λ ↔ EdgeInBlock i j a b e)
  {ψ : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)} (hψ : ψ ∈ codeSpace L)
  (hnorm : ‖ψ‖ = 1) {ρ : Matrix (Λ → ZMod 2) (Λ → ZMod 2) ℂ} (hA : ρ.IsHermitian)
  (hρ : ∀ s t, ρ s t = ∑ z, ψ.ofLp
    ((Equiv.piEquivPiSubtypeProd (· ∈ Λ) fun _ => ZMod 2).symm (s, z)) *
    conj (ψ.ofLp ((Equiv.piEquivPiSubtypeProd (· ∈ Λ) fun _ => ZMod 2).symm (t, z))))

include ha ha' hb hb' hΛ hψ hnorm hρ

/-- The reduced density matrix of a unit code vector on a rectangle has `2 ^ (2 (a + b) - 1)`
nonzero eigenvalues. -/
theorem card_eigenvalues_ne_zero :
    Nat.card {k // hA.eigenvalues k ≠ 0} = 2 ^ (2 * (a + b) - 1) := by
  obtain ⟨K, _, _, S, f, m, N, hK, hm, hsupp, hfib, hgram, hn⟩ :=
    exists_flat_decomposition i j ha ha' hb hb' hΛ hψ hnorm
  rw [Quantum.FlatSpectrum.card_eigenvalues_ne_zero _ S f m N hA hρ hsupp hm hfib hgram hn, hK]

/-- The entropy of a rectangle in a unit code vector is `n log 2 - log 2`, for `n = 2 (a + b)` the
length of its perimeter. -/
theorem sum_negMulLog_eigenvalues :
    ∑ k, Real.negMulLog (hA.eigenvalues k) =
      (2 * (a + b) : ℕ) * Real.log 2 - Real.log 2 := by
  obtain ⟨K, _, _, S, f, m, N, hK, hm, hsupp, hfib, hgram, hn⟩ :=
    exists_flat_decomposition i j ha ha' hb hb' hΛ hψ hnorm
  rw [Quantum.FlatSpectrum.sum_negMulLog_eigenvalues _ S f m N hA hρ hsupp hm hfib hgram hn, hK,
    Nat.cast_pow, Real.log_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

end Rectangle

end ToricCode
