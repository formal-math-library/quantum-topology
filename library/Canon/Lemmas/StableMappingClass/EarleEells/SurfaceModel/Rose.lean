/-
Gate data of a disc with crossed bands and lone bands.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.GateData
import Canon.Lemmas.Surface.LoneBandModel
import Mathlib.Topology.Order.Lattice

/-!
# The gates of the disc with bands

The disc with `2 g` crossed bands and `n` lone bands (`Surface.BandModel.loneCarrier g n`) has
its bands attached along unit arcs of a circle of length `8 (g + n)`.  One sheet with the same
unit intervals as gates, paired as the bands pair the arcs, is the interior of this model.  This
file defines the data and records where the ends of the bands are.

## Main definitions and results

* `StableMappingClass.EarleEells.rose`: the gate data.
* `StableMappingClass.EarleEells.loneBand_zero`, `StableMappingClass.EarleEells.loneBand_one`.
-/

open Set Function

noncomputable section

namespace StableMappingClass.EarleEells

open Surface.BandModel

variable (g n : ℕ)

/-- The bands of the model. -/
abbrev RoseBand : Type := (Fin g ⊕ Fin g) ⊕ Fin n

/-- The left end of the first gate of a band. -/
def bandStart : RoseBand g n → ℕ :=
  Sum.elim (Sum.elim (fun j => 8 * j + 2) fun j => 8 * j) fun j => 8 * (g + j)

/-- The left end of a gate. -/
def gateStart (q : RoseBand g n × Bool) : ℕ := bandStart g n q.1 + if q.2 then 4 else 0

/-- A gate ends before the last arc of the circle. -/
theorem gateStart_add_two_le (q : RoseBand g n × Bool) : gateStart g n q + 2 ≤ 8 * (g + n) := by
  rcases q with ⟨(j | j) | j, e⟩ <;> have := j.isLt <;> cases e <;>
    simp [gateStart, bandStart] <;> omega

/-- Different gates start at different places. -/
theorem injective_gateStart : Injective (gateStart g n) := by
  rintro ⟨(j | j) | j, e⟩ ⟨(j' | j') | j', e'⟩ h <;> have := j.isLt <;> have := j'.isLt <;>
    cases e <;> cases e' <;> simp [gateStart, bandStart, Fin.ext_iff] at h ⊢ <;> omega

/-- The gate data of the disc with bands. -/
@[reducible] def rose : GateData where
  Sheet := Unit
  Gate := RoseBand g n × Bool
  sheet _ := ()
  lo q := gateStart g n q
  hi q := gateStart g n q + 1
  mate q := (q.1, !q.2)
  lo_lt_hi q := lt_add_one _
  mate_mate q := by simp
  mate_ne q h := by simpa using congrArg Prod.snd h
  length_mate q := by ring
  disjoint q q' _ h := by
    rw [Set.disjoint_left]
    intro x hx hx'
    refine h (injective_gateStart g n ?_)
    have h1 : gateStart g n q < gateStart g n q' + 1 := by
      exact_mod_cast lt_trans hx.1 hx'.2
    have h2 : gateStart g n q' < gateStart g n q + 1 := by
      exact_mod_cast lt_trans hx'.1 hx.2
    omega

instance : Finite (rose g n).Gate := inferInstanceAs (Finite (RoseBand g n × Bool))

/-- The gates have disjoint closures: they start at even places and have length one. -/
theorem isSeparated_rose : (rose g n).IsSeparated := by
  intro q q' _ h
  have hev : ∀ q : RoseBand g n × Bool, Even (gateStart g n q) := by
    rintro ⟨(j | j) | j, e⟩ <;> cases e <;> simp [gateStart, bandStart, parity_simps]
  obtain ⟨a, ha⟩ := hev q
  obtain ⟨b, hb⟩ := hev q'
  have hne := (injective_gateStart g n).ne h
  rcases Nat.lt_or_gt_of_ne hne with h' | h'
  · exact Or.inl (show (gateStart g n q : ℝ) + 1 < gateStart g n q' by
      exact_mod_cast (by omega : gateStart g n q + 1 < gateStart g n q'))
  · exact Or.inr (show (gateStart g n q' : ℝ) + 1 < gateStart g n q by
      exact_mod_cast (by omega : gateStart g n q' + 1 < gateStart g n q))

/-- The identification of two paired gates. -/
theorem rose_shift (q : (rose g n).Gate) : (rose g n).shift q = 2 * bandStart g n q.1 + 5 := by
  rcases q with ⟨b, e⟩
  cases e <;> simp [GateData.shift, gateStart] <;> ring

/-- A gate lies in the part of the line of the circle without its last arc. -/
theorem rose_mem_Icc {q : (rose g n).Gate} {x : ℝ} (hx : x ∈ (rose g n).interval q) :
    x ∈ Icc (0 : ℝ) ((8 * (g + n) : ℕ) - 1) := by
  have h : ((gateStart g n q + 2 : ℕ) : ℝ) ≤ ((8 * (g + n) : ℕ) : ℝ) := by
    exact_mod_cast gateStart_add_two_le g n q
  push_cast at h ⊢
  obtain ⟨h1, h2⟩ := hx
  simp only at h1 h2
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (gateStart g n q)]

/-- The depth of a point of the line: its distance from the ends of its gate. -/
def depth (x : ℝ) : ℝ :=
  ∑ q : RoseBand g n × Bool, max 0 (min (x - gateStart g n q) (gateStart g n q + 1 - x))

/-- The depth is continuous. -/
theorem continuous_depth : Continuous (depth g n) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.max ((continuous_id.sub continuous_const).min
      (continuous_const.sub continuous_id))

/-- The depth is not negative. -/
theorem depth_nonneg (x : ℝ) : 0 ≤ depth g n x :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

/-- The depth is positive exactly on the gates. -/
theorem depth_pos_iff {x : ℝ} : 0 < depth g n x ↔ ∃ q, x ∈ (rose g n).interval q := by
  constructor
  · intro h
    obtain ⟨q, -, hq⟩ := Finset.exists_lt_of_sum_lt
      (s := Finset.univ) (f := fun _ : RoseBand g n × Bool => (0 : ℝ)) (g := fun q =>
        max 0 (min (x - gateStart g n q) (gateStart g n q + 1 - x))) (by simpa [depth] using h)
    simp only [lt_max_iff, lt_self_iff_false, false_or, lt_min_iff, sub_pos] at hq
    exact ⟨q, hq.1, hq.2⟩
  · rintro ⟨q, h1, h2⟩
    refine Finset.sum_pos' (fun _ _ => le_max_left _ _) ⟨q, Finset.mem_univ _, ?_⟩
    exact lt_max_of_lt_right (lt_min (sub_pos.2 h1) (sub_pos.2 h2))

/-- The point of the unit circle at a length along the circle of length `8 (g + n)`. -/
def circlePoint (u : ℝ) : ℂ × ℝ := ((Circle.exp (step (g + n) * u) : ℂ), 0)

/-- An arc of the model is a unit interval of the circle. -/
theorem arc_eq_circlePoint (i : Fin (g + n)) (k : ℕ) (s : unitInterval) :
    arc (g + n) i k s = circlePoint g n ((8 * i + k : ℕ) + s) := by
  rw [arc_apply, circlePoint]
  push_cast
  ring_nf

/-- The bottom of a band lies on its first gate, reversed. -/
theorem loneBand_zero (b : RoseBand g n) (s : unitInterval) :
    loneBand g n b (s, 0) = circlePoint g n (bandStart g n b + (1 - s)) := by
  have h : ∀ (F : C(unitInterval × unitInterval, ℂ × ℝ)) (i : Fin (g + n)) (k : ℕ),
      F.comp Surface.squareBottom = Surface.reverseArc (arc (g + n) i k) →
      F (s, 0) = circlePoint g n ((8 * i + k : ℕ) + (1 - s)) := by
    intro F i k e
    have := DFunLike.congr_fun e s
    rw [Surface.reverseArc_apply, arc_eq_circlePoint, unitInterval.coe_symm_eq] at this
    exact this
  rcases b with (j | j) | j
  · exact (h _ _ 2 (bandV_comp_squareBottom _ _)).trans (by simp [bandStart])
  · exact (h _ _ 0 (bandH_comp_squareBottom _ _)).trans (by simp [bandStart])
  · exact (h _ _ 0 (bandH_comp_squareBottom _ _)).trans (by simp [bandStart])

/-- The top of a band lies on its second gate. -/
theorem loneBand_one (b : RoseBand g n) (s : unitInterval) :
    loneBand g n b (s, 1) = circlePoint g n (bandStart g n b + 4 + s) := by
  have h : ∀ (F : C(unitInterval × unitInterval, ℂ × ℝ)) (i : Fin (g + n)) (k : ℕ),
      F.comp Surface.squareTop = Surface.reverseArc (arc (g + n) i k) →
      F (s, 1) = circlePoint g n ((8 * i + k : ℕ) + s) := by
    intro F i k e
    have e' := DFunLike.congr_fun e (unitInterval.symm s)
    rw [Surface.reverseArc_apply, arc_eq_circlePoint, unitInterval.symm_symm] at e'
    have : Surface.squareTop (unitInterval.symm s) = (s, 1) := by simp [Surface.squareTop]
    rw [ContinuousMap.comp_apply, this] at e'
    exact e'
  rcases b with (j | j) | j
  · exact (h _ _ 6 (bandV_comp_squareTop _ _)).trans (by simp [bandStart]; congr 1; ring)
  · exact (h _ _ 4 (bandH_comp_squareTop _ _)).trans (by simp [bandStart])
  · exact (h _ _ 4 (bandH_comp_squareTop _ _)).trans (by simp [bandStart])

end StableMappingClass.EarleEells
