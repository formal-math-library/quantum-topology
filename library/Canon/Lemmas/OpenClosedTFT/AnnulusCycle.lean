/-
The annulus with up to three intervals, alternating with free arcs, on one of its boundary
circles.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.Lemmas.OpenClosedTFT.AnnulusSurfaces
import Canon.Lemmas.Skein.BoundarySegment

/-!
# Annuli with alternating intervals

For `q ≤ 3` the lower circle of the annulus is cut at the angles `0, 1, …, 2 q - 1`.  The
segments starting at an even angle are incoming open strings, the others are free boundary, and
the upper circle is an outgoing closed string.

## Main definitions and results

* `OpenClosedAnnulus.cycle q hq hq3`
* `OpenClosedAnnulus.isString_cycleString`, `OpenClosedAnnulus.eq_of_isString_cycle`
-/

open Set Surface.CutExamples
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedAnnulus

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory

variable {q : ℕ}

/-- The cutting angles: `k` for `k < 2 q`, then `2 π`. -/
def cycleAngle (q k : ℕ) : ℝ := if k < 2 * q then k else 2 * Real.pi

/-- The pieces: the segments between successive angles, and the upper circle. -/
def cyclePiece (q : ℕ) (k : Fin (2 * q + 1)) : Piece Annulus :=
  if (k : ℕ) < 2 * q then
    (annulusEdge (cycleAngle q k) (cycleAngle q (k + 1)),
      Sum.inr (annulusPt (cycleAngle q k), annulusPt (cycleAngle q (k + 1))))
  else (range annulusTopPt, Sum.inl false)

/-- The segments that start at odd angles are free. -/
def cycleLabel (q : ℕ) (k : Fin (2 * q + 1)) : Option Unit :=
  if (k : ℕ) % 2 = 1 then some () else none

theorem cycleAngle_zero (hq : 0 < q) : cycleAngle q 0 = 0 := by
  simp [cycleAngle, hq]

theorem cycleAngle_last (q : ℕ) : cycleAngle q (2 * q) = 2 * Real.pi := by
  simp [cycleAngle]

theorem cast_lt_two_pi (hq3 : q ≤ 3) {k : ℕ} (hk : k < 2 * q) : (k : ℝ) < 2 * Real.pi := by
  have h : (k : ℝ) ≤ 5 := by exact_mod_cast (show k ≤ 5 by omega)
  linarith [Real.pi_gt_three]

theorem cycleAngle_lt (hq3 : q ≤ 3) {j k : ℕ} (hjk : j < k) (hk : k ≤ 2 * q) :
    cycleAngle q j < cycleAngle q k := by
  have hj : j < 2 * q := lt_of_lt_of_le hjk hk
  simp only [cycleAngle, hj, if_true]
  split_ifs with h
  · exact_mod_cast hjk
  · exact cast_lt_two_pi hq3 hj

theorem cycleAngle_le (hq3 : q ≤ 3) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ 2 * q) :
    cycleAngle q j ≤ cycleAngle q k := by
  rcases hjk.lt_or_eq with h | rfl
  · exact (cycleAngle_lt hq3 h hk).le
  · exact le_rfl

theorem cycleAngle_nonneg (q k : ℕ) : 0 ≤ cycleAngle q k := by
  unfold cycleAngle
  split_ifs
  · exact Nat.cast_nonneg k
  · positivity

theorem cyclePiece_of_lt {k : Fin (2 * q + 1)} (hk : (k : ℕ) < 2 * q) :
    cyclePiece q k = (annulusEdge (cycleAngle q k) (cycleAngle q (k + 1)),
      Sum.inr (annulusPt (cycleAngle q k), annulusPt (cycleAngle q (k + 1)))) :=
  if_pos hk

theorem cyclePiece_last {k : Fin (2 * q + 1)} (hk : (k : ℕ) = 2 * q) :
    cyclePiece q k = (range annulusTopPt, Sum.inl false) :=
  if_neg (by omega)

/-- Every point of the lower circle lies on a segment. -/
theorem exists_cycle_segment (hq : 0 < q) (t₀ : ℝ) :
    ∃ k : Fin (2 * q + 1), annulusPt t₀ ∈ (cyclePiece q k).carrier := by
  obtain ⟨t, ht, e⟩ := exists_mem_Ico_annulusPt t₀
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht.1
  have hfl' : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  refine ⟨⟨min ⌊t⌋₊ (2 * q - 1), by omega⟩, ?_⟩
  rw [e, cyclePiece_of_lt (show min ⌊t⌋₊ (2 * q - 1) < 2 * q by omega)]
  refine ⟨t, ⟨?_, ?_⟩, rfl⟩ <;> simp only [cycleAngle]
  · rw [if_pos (show min ⌊t⌋₊ (2 * q - 1) < 2 * q by omega)]
    exact le_trans (by exact_mod_cast min_le_left _ _) hfl
  · split_ifs with h
    · rw [min_eq_left (show ⌊t⌋₊ ≤ 2 * q - 1 by omega)]
      push_cast
      exact hfl'.le
    · exact ht.2.le

/-- Two segments, the first before the second, meet in an end of both, and their parities
differ. -/
theorem cycle_meet_aux (hq : 0 < q) (hq3 : q ≤ 3) {i j : ℕ} (hij : i < j) (hj : j < 2 * q)
    {z : Annulus} (hz : z ∈ annulusEdge (cycleAngle q i) (cycleAngle q (i + 1)) ∩
      annulusEdge (cycleAngle q j) (cycleAngle q (j + 1))) :
    (z = annulusPt (cycleAngle q (i + 1)) ∧ z = annulusPt (cycleAngle q j) ∧ j = i + 1) ∨
      (z = annulusPt (cycleAngle q i) ∧ z = annulusPt (cycleAngle q (j + 1)) ∧ i = 0 ∧
        j + 1 = 2 * q) := by
  rcases mem_inter_annulusEdge (cycleAngle_nonneg q i)
      (cycleAngle_le hq3 i.le_succ (by omega)) (cycleAngle_le hq3 hij (by omega))
      (cycleAngle_le hq3 j.le_succ (by omega))
      ((cycleAngle_le hq3 (Nat.succ_le_of_lt hj) le_rfl).trans (cycleAngle_last q).le) hz with
    ⟨h, rfl⟩ | ⟨h1, h2, rfl⟩
  · refine Or.inl ⟨rfl, by rw [h], ?_⟩
    by_contra hne
    exact (cycleAngle_lt hq3 (show i + 1 < j by omega) hj.le).ne h
  · have hi : i = 0 := by
      by_contra hne
      have := cycleAngle_lt hq3 (Nat.pos_of_ne_zero hne) (show i ≤ 2 * q by omega)
      rw [cycleAngle_zero hq, h1] at this
      exact lt_irrefl _ this
    have hj' : j + 1 = 2 * q := by
      by_contra hne
      have := cycleAngle_lt hq3 (show j + 1 < 2 * q by omega) le_rfl
      rw [cycleAngle_last, h2] at this
      exact lt_irrefl _ this
    exact Or.inr ⟨by rw [h1], by rw [h2, annulusPt_two_pi], hi, hj'⟩

/-- The annulus with `q` incoming intervals and `q` free arcs on the lower circle and the upper
circle as an outgoing closed string. -/
def cycle (q : ℕ) (hq : 0 < q) (hq3 : q ≤ 3) : OpenClosedBorderedSurface.{0} Unit where
  W := Annulus
  orientation := annulusOrientation
  n := 2 * q + 1
  piece := cyclePiece q
  label := cycleLabel q
  isPieceOf k := by
    by_cases hk : (k : ℕ) < 2 * q
    · rw [cyclePiece_of_lt hk]
      have h2 : cycleAngle q (k + 1) ≤ 2 * Real.pi :=
        (cycleAngle_le hq3 hk le_rfl).trans (cycleAngle_last q).le
      refine isPieceOf_annulusEdge (cycleAngle_nonneg q k)
        (cycleAngle_lt hq3 k.1.lt_succ_self hk) h2 ?_
      by_cases h0 : (k : ℕ) = 0
      · have : cycleAngle q (k + 1) < 2 * Real.pi :=
          (cycleAngle_lt hq3 (show (k : ℕ) + 1 < 2 * q by omega) le_rfl).trans_le
            (cycleAngle_last q).le
        linarith [cycleAngle_nonneg q k]
      · have := cycleAngle_lt hq3 (Nat.pos_of_ne_zero h0) hk.le
        rw [cycleAngle_zero hq] at this
        linarith
    · rw [cyclePiece_last (by omega)]
      exact ⟨annulusTopPt 0, annulusTopPt_mem_boundary 0,
        connectedComponentIn_boundary_annulusTopPt 0⟩
  boundary_subset := by
    rw [boundary_annulus_eq]
    rintro z (⟨t₀, rfl⟩ | hz)
    · exact mem_iUnion.2 (exists_cycle_segment hq t₀)
    · refine mem_iUnion.2 ⟨⟨2 * q, by omega⟩, ?_⟩
      rw [cyclePiece_last rfl]
      exact hz
  meet i j hij z hz := by
    have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    by_cases hi : (i : ℕ) < 2 * q <;> by_cases hj : (j : ℕ) < 2 * q
    · rw [cyclePiece_of_lt hi, cyclePiece_of_lt hj] at hz
      rw [cyclePiece_of_lt hi]
      rcases hne.lt_or_gt with h | h
      · rcases cycle_meet_aux hq hq3 h hj hz with ⟨h1, -, e⟩ | ⟨h1, -, e, e'⟩
        · exact ⟨Or.inr h1, by simp only [cycleLabel]; split_ifs <;> simp <;> omega⟩
        · exact ⟨Or.inl h1, by simp only [cycleLabel]; split_ifs <;> simp <;> omega⟩
      · rcases cycle_meet_aux hq hq3 h hi hz.symm with ⟨-, h1, e⟩ | ⟨-, h1, e, e'⟩
        · exact ⟨Or.inl h1, by simp only [cycleLabel]; split_ifs <;> simp <;> omega⟩
        · exact ⟨Or.inr h1, by simp only [cycleLabel]; split_ifs <;> simp <;> omega⟩
    · rw [cyclePiece_of_lt hi, cyclePiece_last (show (j : ℕ) = 2 * q by omega)] at hz
      exact (not_mem_edge_top hz).elim
    · rw [cyclePiece_of_lt hj, cyclePiece_last (show (i : ℕ) = 2 * q by omega)] at hz
      exact (not_mem_edge_top hz.symm).elim
    · omega
  ends_subset k z hz := by
    by_cases hk : (k : ℕ) < 2 * q
    · rw [cyclePiece_of_lt hk] at hz
      rcases hz with rfl | rfl
      · by_cases h0 : (k : ℕ) = 0
        · refine ⟨⟨2 * q - 1, by omega⟩, by simp [Fin.ext_iff]; omega, ?_⟩
          rw [cyclePiece_of_lt (show 2 * q - 1 < 2 * q by omega), h0, cycleAngle_zero hq,
            ← annulusPt_two_pi]
          show annulusPt _ ∈ annulusEdge (cycleAngle q (2 * q - 1)) (cycleAngle q (2 * q - 1 + 1))
          rw [show 2 * q - 1 + 1 = 2 * q by omega, cycleAngle_last]
          exact right_mem_annulusEdge
            ((cycleAngle_le hq3 (Nat.sub_le _ 1) le_rfl).trans (cycleAngle_last q).le)
        · refine ⟨⟨(k : ℕ) - 1, by omega⟩, by simp [Fin.ext_iff]; omega, ?_⟩
          rw [cyclePiece_of_lt (show (k : ℕ) - 1 < 2 * q by omega)]
          show annulusPt _ ∈ annulusEdge (cycleAngle q (k - 1)) (cycleAngle q ((k : ℕ) - 1 + 1))
          rw [show (k : ℕ) - 1 + 1 = k by omega]
          exact right_mem_annulusEdge (cycleAngle_le hq3 (Nat.sub_le _ 1) hk.le)
      · by_cases h0 : (k : ℕ) + 1 = 2 * q
        · refine ⟨⟨0, by omega⟩, by simp [Fin.ext_iff]; omega, ?_⟩
          rw [cyclePiece_of_lt (show 0 < 2 * q by omega), h0, cycleAngle_last, annulusPt_two_pi]
          show annulusPt _ ∈ annulusEdge (cycleAngle q 0) (cycleAngle q (0 + 1))
          rw [cycleAngle_zero hq]
          exact left_mem_annulusEdge (cycleAngle_nonneg q _)
        · refine ⟨⟨(k : ℕ) + 1, by omega⟩, by simp [Fin.ext_iff], ?_⟩
          rw [cyclePiece_of_lt (show (k : ℕ) + 1 < 2 * q by omega)]
          exact left_mem_annulusEdge (cycleAngle_le hq3 (show (k : ℕ) + 1 ≤ k + 1 + 1 by omega)
            (show (k : ℕ) + 1 + 1 ≤ 2 * q by omega))
    · rw [cyclePiece_last (by omega)] at hz
      exact absurd hz (Set.notMem_empty z)

/-- A short segment of the lower circle runs along the boundary orientation. -/
theorem hasDirection_edge {t₀ t₁ : ℝ} (h : t₀ < t₁) (h1 : t₁ ≤ t₀ + 1) :
    HasDirection annulusOrientation true
      (annulusEdge t₀ t₁, Sum.inr (annulusPt t₀, annulusPt t₁)) := by
  obtain ⟨ψ, hψ, hp⟩ := exists_isOrientedHalfDisc_annulusEdgeParam h h1
  refine ⟨ψ, hψ, ?_, ?_, ?_⟩
  · rw [← range_annulusEdgeParam h]
    exact congrArg range (funext fun t => (hp t).symm)
  · simpa [annulusEdgeParam] using (hp 0).symm
  · simpa [annulusEdgeParam] using (hp 1).symm

/-- The interval of the cycle with the index `i`: the segment `2 i`. -/
def cycleString (q : ℕ) (i : Fin q) : Fin (2 * q + 1) :=
  ⟨2 * (i : ℕ), by omega⟩

/-- The list of the intervals against the order of the angles: `0`, then the last one, and so
on. -/
def cycleInc (q : ℕ) (i : Fin q) : Fin (2 * q + 1) :=
  cycleString q ⟨(q - i) % q, Nat.mod_lt _ i.pos⟩

/-- The upper circle. -/
def cycleOut (q : ℕ) (_ : Fin 1) : Fin (2 * q + 1) :=
  ⟨2 * q, by omega⟩

theorem cycleString_injective (q : ℕ) : Function.Injective (cycleString q) :=
  fun i j h => by
    simp only [cycleString, Fin.ext_iff] at h
    exact Fin.ext (by omega)

theorem sub_mod_eq {q i : ℕ} (h : i < q) : (q - i) % q = if i = 0 then 0 else q - i := by
  split_ifs with h0
  · simp [h0]
  · exact Nat.mod_eq_of_lt (by omega)

theorem cycleInc_injective (q : ℕ) : Function.Injective (cycleInc q) := fun i j h => by
  have h' := congrArg Fin.val (cycleString_injective q h)
  simp only [sub_mod_eq i.isLt, sub_mod_eq j.isLt] at h'
  exact Fin.ext (by split_ifs at h' <;> omega)

theorem exists_cycleInc_eq (i : Fin q) : ∃ j, cycleInc q j = cycleString q i := by
  refine ⟨⟨(q - i) % q, Nat.mod_lt _ i.pos⟩, congrArg (cycleString q) (Fin.ext ?_)⟩
  show (q - (q - i) % q) % q = i
  rw [sub_mod_eq i.isLt]
  split_ifs with h
  · simp [h]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The even segments are incoming open strings. -/
theorem isString_cycleString (hq : 0 < q) (hq3 : q ≤ 3) (i : Fin q) :
    IsString (cycle q hq hq3) true (some ((), ())) (cycleString q i) := by
  have hi : 2 * (i : ℕ) < 2 * q := by omega
  have hp : (cycle q hq hq3).piece (cycleString q i) = _ :=
    cyclePiece_of_lt (k := cycleString q i) hi
  refine ⟨?_, ?_, ?_, _, _, _, hp, ?_, ?_⟩
  · exact if_neg (by simp [cycleString])
  · rw [hp]
    refine hasDirection_edge (cycleAngle_lt hq3 (Nat.lt_succ_self _) hi) ?_
    simp [cycleAngle, cycleString, show 2 * (i : ℕ) + 1 < 2 * q by omega, hi]
  · exact if_neg (by simp [cycleString])
  · obtain ⟨j, hj, hz⟩ := (cycle q hq hq3).ends_subset (cycleString q i)
      (annulusPt (cycleAngle q (2 * (i : ℕ)))) (by rw [hp]; exact Or.inl rfl)
    have hmem : annulusPt (cycleAngle q (2 * (i : ℕ))) ∈
        ((cycle q hq hq3).piece (cycleString q i)).carrier := by
      rw [hp]
      exact left_mem_annulusEdge (cycleAngle_le hq3 (Nat.le_succ _) hi)
    obtain ⟨-, hm⟩ := (cycle q hq hq3).meet (cycleString q i) j hj.symm _ ⟨hmem, hz⟩
    obtain ⟨⟨⟩, hu⟩ := Option.ne_none_iff_exists'.1 (hm.1 (if_neg (by simp [cycleString])))
    exact ⟨j, hz, hu⟩
  · obtain ⟨j, hj, hz⟩ := (cycle q hq hq3).ends_subset (cycleString q i)
      (annulusPt (cycleAngle q (2 * (i : ℕ) + 1))) (by rw [hp]; exact Or.inr rfl)
    have hmem : annulusPt (cycleAngle q (2 * (i : ℕ) + 1)) ∈
        ((cycle q hq hq3).piece (cycleString q i)).carrier := by
      rw [hp]
      exact right_mem_annulusEdge (cycleAngle_le hq3 (Nat.le_succ _) hi)
    obtain ⟨-, hm⟩ := (cycle q hq hq3).meet (cycleString q i) j hj.symm _ ⟨hmem, hz⟩
    obtain ⟨⟨⟩, hu⟩ := Option.ne_none_iff_exists'.1 (hm.1 (if_neg (by simp [cycleString])))
    exact ⟨j, hz, hu⟩

/-- The upper circle is an outgoing closed string. -/
theorem isString_cycleOut (hq : 0 < q) (hq3 : q ≤ 3) (j : Fin 1) :
    IsString (cycle q hq hq3) false none (cycleOut q j) := by
  have hp : (cycle q hq hq3).piece (cycleOut q j) = _ := cyclePiece_last (k := cycleOut q j) rfl
  refine ⟨if_neg (by simp [cycleOut]), ?_, ?_⟩ <;> rw [hp]
  · rfl
  · rfl

/-- A string is an interval or the upper circle. -/
theorem eq_of_isString_cycle (hq : 0 < q) (hq3 : q ≤ 3) {e : Bool} {s : Option (Unit × Unit)}
    {k : Fin (2 * q + 1)} (h : IsString (cycle q hq hq3) e s k) :
    (∃ i, k = cycleString q i) ∨ k = cycleOut q 0 ∧ e = false := by
  have hk : (k : ℕ) % 2 = 0 := by
    have hl : cycleLabel q k = none := h.1
    simp only [cycleLabel] at hl
    split_ifs at hl
    omega
  by_cases hlt : (k : ℕ) < 2 * q
  · exact Or.inl ⟨⟨(k : ℕ) / 2, by omega⟩, Fin.ext (by simp [cycleString]; omega)⟩
  · have hd := h.2.1
    rw [show (cycle q hq hq3).piece k = _ from cyclePiece_last (by omega)] at hd
    exact Or.inr ⟨Fin.ext (show (k : ℕ) = 2 * q by omega), (hd : false = e).symm⟩

/-- An interval is not read against the boundary orientation. -/
theorem not_isString_false_cycleString (hq : 0 < q) (hq3 : q ≤ 3) (i : Fin q)
    {s : Option (Unit × Unit)} : ¬ IsString (cycle q hq hq3) false s (cycleString q i) := by
  intro h
  obtain ⟨-, h₁, -⟩ := isString_cycleString hq hq3 i
  have h₂ := h.2.1
  have hi : 2 * (i : ℕ) < 2 * q := by omega
  rw [show (cycle q hq hq3).piece (cycleString q i) = _ from
    cyclePiece_of_lt (k := cycleString q i) hi] at h₁ h₂
  obtain ⟨ψ, hψ, hr, h0, h1⟩ := h₁
  obtain ⟨ψ', hψ', hr', h0', -⟩ := h₂
  have key := (Skein.BoundaryDirection.eq_of_range_eq hψ hψ'
    (hr.trans hr'.symm)).1
  have hinj := hψ.2.2.1 (Skein.HalfPlaneBoundary.bpt_mem_standardHalfDisc (u := 0) (by norm_num))
    (Skein.HalfPlaneBoundary.bpt_mem_standardHalfDisc (u := -1) (by norm_num))
    ((h0.trans ((h0.symm.trans key).trans h0')).trans h1.symm)
  have h2 := congrArg (fun p : EuclideanHalfSpace 2 => p.1 1) hinj
  simp [Skein.HalfPlaneBoundary.bpt_val_one] at h2

/-- The intervals against the order of the angles and the upper circle enumerate the strings. -/
theorem isEnumeration_cycle (hq : 0 < q) (hq3 : q ≤ 3) :
    IsEnumeration (cycle q hq hq3) (fun _ => some ((), ())) (fun _ => none) (cycleInc q)
      (cycleOut q) := by
  refine ⟨cycleInc_injective q, Function.injective_of_subsingleton _,
    fun i => isString_cycleString hq hq3 _, fun j => isString_cycleOut hq hq3 j, ?_, ?_⟩
  · intro k s hk
    rcases eq_of_isString_cycle hq hq3 hk with ⟨i, rfl⟩ | ⟨-, h⟩
    · exact exists_cycleInc_eq i
    · exact absurd h (by decide)
  · intro k s hk
    rcases eq_of_isString_cycle hq hq3 hk with ⟨i, rfl⟩ | ⟨rfl, -⟩
    · exact (not_isString_false_cycleString hq hq3 i hk).elim
    · exact ⟨0, rfl⟩

/-- The same strings, the intervals listed in the order of the angles. -/
theorem isEnumeration_cycleString (hq : 0 < q) (hq3 : q ≤ 3) :
    IsEnumeration (cycle q hq hq3) (fun _ => some ((), ())) (fun _ => none) (cycleString q)
      (cycleOut q) := by
  obtain ⟨-, h2, -, h4, h5, h6⟩ := isEnumeration_cycle hq hq3
  refine ⟨cycleString_injective q, h2, isString_cycleString hq hq3, h4, fun k s hk => ?_, h6⟩
  obtain ⟨i, rfl⟩ := h5 k s hk
  exact mem_range_self _

end OpenClosedAnnulus

end
