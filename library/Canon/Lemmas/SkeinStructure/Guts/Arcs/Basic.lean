/-
Angles, arcs and the topology of blocks glued along rectangles.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Blocks
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Basic properties of blocks

Two arcs on the rim that do not meet can be lifted to disjoint intervals of angles, one after the
other.  A union of blocks is compact, and a family of open sets of the blocks which respects the
gluing has an open image as soon as that lies in the interior of the union.

## Main results

* `SkeinStructure.Guts.exists_shift`: lifting an arc beside another.
* `SkeinStructure.Guts.Blocks.isOpen_iUnion_image`: open images.
* `SkeinStructure.Guts.Blocks.rectangle_disjoint`: the rectangles are disjoint.
-/

open Set Topology Metric Filter
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- A point of the rim depends continuously on its angle. -/
theorem continuous_anglePoint : Continuous anglePoint :=
  (continuous_subtype_val.comp Circle.exp.continuous).subtype_mk _

/-- A point of angle is on the rim. -/
theorem norm_anglePoint (θ : ℝ) : ‖(anglePoint θ : ℂ)‖ = 1 :=
  Circle.norm_coe _

/-- Angles of one point differ by whole turns. -/
theorem anglePoint_eq_iff {θ θ' : ℝ} :
    anglePoint θ = anglePoint θ' ↔ ∃ n : ℤ, θ = θ' + n * (2 * π) := by
  rw [← Circle.exp_eq_exp]
  exact ⟨fun h => Circle.ext (congrArg Subtype.val h :), fun h => by rw [anglePoint, anglePoint,
    Subtype.mk.injEq, h]⟩

/-- A whole number of turns changes no point. -/
theorem anglePoint_add_int (θ : ℝ) (n : ℤ) : anglePoint (θ + n * (2 * π)) = anglePoint θ :=
  anglePoint_eq_iff.2 ⟨n, rfl⟩

/-- One turn changes no point. -/
theorem anglePoint_add_two_pi (θ : ℝ) : anglePoint (θ + 2 * π) = anglePoint θ :=
  anglePoint_eq_iff.2 ⟨1, by simp⟩

/-- Every angle is one in a given turn, up to whole turns. -/
theorem exists_int_add_mem_Ico (θ a : ℝ) :
    ∃ n : ℤ, θ + n * (2 * π) ∈ Ico a (a + 2 * π) := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ a
  exact ⟨n, by simpa [zsmul_eq_mul] using hn⟩

/-- Every point of the rim has an angle in a given turn. -/
theorem exists_anglePoint_eq {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) (a : ℝ) :
    ∃ θ ∈ Ico a (a + 2 * π), anglePoint θ = z := by
  obtain ⟨n, hn⟩ := exists_int_add_mem_Ico (Complex.arg z) a
  refine ⟨_, hn, ?_⟩
  rw [anglePoint_add_int]
  refine Subtype.ext ?_
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [hz, Complex.ofReal_one, one_mul] at h
  simpa [anglePoint, Circle.coe_exp] using h

/-- Angles in one turn give distinct points. -/
theorem injOn_anglePoint (a : ℝ) : InjOn anglePoint (Ico a (a + 2 * π)) := by
  intro θ hθ θ' hθ' h
  obtain ⟨n, hn⟩ := anglePoint_eq_iff.1 h
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with h0 | h0 | h0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      nlinarith [Real.pi_pos, hθ.1, hθ'.2]
    · exact h0
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
      nlinarith [Real.pi_pos, hθ.2, hθ'.1]
  simpa [hn0] using hn

/-- An arc starts at its first angle. -/
@[simp] theorem rimArc_zero (a b : ℝ) : rimArc a b 0 = anglePoint a := by
  simp [rimArc]

/-- An arc ends at its last angle. -/
@[simp] theorem rimArc_one (a b : ℝ) : rimArc a b 1 = anglePoint b := by
  simp [rimArc]

/-- An arc covers the angles between its ends. -/
theorem range_rimArc (a b : ℝ) : range (rimArc a b) = anglePoint '' uIcc a b := by
  rw [← segment_eq_uIcc, segment_eq_image', image_image]
  ext z
  simp only [mem_range, mem_image, Subtype.exists, rimArc, smul_eq_mul]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by ring_nf⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by ring_nf⟩

/-- An arc of less than a turn is injective. -/
theorem rimArc_injective {a b : ℝ} (hab : a ≠ b) (h : |b - a| < 2 * π) :
    Function.Injective (rimArc a b) := by
  intro t u htu
  obtain ⟨n, hn⟩ := anglePoint_eq_iff.1 htu
  have hlt : |((t : ℝ) - u) * (b - a)| < 2 * π := by
    rw [abs_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)) h
    · linarith [t.2.1, u.2.2]
    · linarith [t.2.2, u.2.1]
  rw [show ((t : ℝ) - u) * (b - a) = n * (2 * π) by linarith, abs_mul,
    abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hlt
  have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn
  exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hab.symm) (by linarith))

/-- An arc may be lifted a whole number of turns. -/
theorem rimArc_add_int (a b : ℝ) (n : ℤ) :
    rimArc (a + n * (2 * π)) (b + n * (2 * π)) = rimArc a b := by
  funext t
  exact anglePoint_eq_iff.2 ⟨n, by ring⟩

/-- An arc that misses the arc of the angles from `c` to `d` lies over the rest of the turn. -/
theorem exists_shift {a b c d : ℝ} (hcd : c ≤ d)
    (hdisj : Disjoint (anglePoint '' uIcc a b) (anglePoint '' Icc c d)) :
    ∃ n : ℤ, uIcc (a + n * (2 * π)) (b + n * (2 * π)) ⊆ Ioo d (c + 2 * π) := by
  obtain ⟨n, hn⟩ := exists_int_add_mem_Ico a d
  have havoid : ∀ θ ∈ uIcc (a + n * (2 * π)) (b + n * (2 * π)), ∀ θ' ∈ Icc c d, ∀ m : ℤ,
      θ ≠ θ' + m * (2 * π) := by
    intro θ hθ θ' hθ' m hm
    refine disjoint_left.1 hdisj ⟨θ - n * (2 * π), ?_, rfl⟩ ⟨θ', hθ', ?_⟩
    · rw [mem_uIcc] at hθ ⊢
      rcases hθ with h | h
      · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
      · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact anglePoint_eq_iff.2 ⟨n - m, by push_cast; linarith⟩
  have ha := left_mem_uIcc (a := a + n * (2 * π)) (b := b + n * (2 * π))
  have h1 : d < a + n * (2 * π) :=
    lt_of_le_of_ne hn.1 fun h => havoid _ ha d (right_mem_Icc.2 hcd) 0 (by simp [h])
  have h2 : a + n * (2 * π) < c + 2 * π := by
    by_contra h
    exact havoid _ ha (a + n * (2 * π) - 2 * π) ⟨by linarith, by linarith [hn.2]⟩ 1 (by simp)
  refine ⟨n, fun θ hθ => ⟨?_, ?_⟩⟩
  · by_contra h
    have hmem : d ∈ uIcc (a + n * (2 * π)) (b + n * (2 * π)) :=
      uIcc_subset_uIcc_left hθ (mem_uIcc.2 (Or.inr ⟨not_lt.1 h, h1.le⟩))
    exact havoid _ hmem d (right_mem_Icc.2 hcd) 0 (by simp)
  · by_contra h
    have hmem : c + 2 * π ∈ uIcc (a + n * (2 * π)) (b + n * (2 * π)) :=
      uIcc_subset_uIcc_left hθ (mem_uIcc.2 (Or.inl ⟨h2.le, not_lt.1 h⟩))
    exact havoid _ hmem c (left_mem_Icc.2 hcd) 1 (by simp)

/-- Turning keeps the two ends. -/
theorem turnHeight_end_iff {f : Bool} {s : I} :
    (turnHeight f s = 0 ∨ turnHeight f s = 1) ↔ s = 0 ∨ s = 1 := by
  cases f <;> simp [turnHeight, or_comm]

variable {k : ℕ}

/-- The other arc of the other arc. -/
@[simp] theorem otherArc_otherArc (j : Fin k × Bool) : otherArc (otherArc j) = j := by
  simp [otherArc]

/-- An arc is not its other arc. -/
theorem otherArc_ne (j : Fin k × Bool) : otherArc j ≠ j := by
  simp [otherArc, Prod.ext_iff]

/-- The other arc is of the same pair. -/
@[simp] theorem otherArc_fst (j : Fin k × Bool) : (otherArc j).1 = j.1 :=
  rfl

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b : ℕ} (B : Blocks P W b k)

/-- An arc is continuous. -/
theorem continuous_arc (j : Fin k × Bool) : Continuous (B.arc j) :=
  continuous_rimArc _ _

/-- An arc is injective. -/
theorem arc_injective (j : Fin k × Bool) : Function.Injective (B.arc j) :=
  rimArc_injective (B.first_ne_last j) (B.abs_sub_lt j)

/-- The points of an arc are on the rim. -/
theorem norm_arc (j : Fin k × Bool) (t : I) : ‖(B.arc j t : ℂ)‖ = 1 :=
  norm_anglePoint _

/-- Arcs of one block are disjoint. -/
theorem arc_eq_arc {j j' : Fin k × Bool} {t t' : I} (ho : B.owner j = B.owner j')
    (h : B.arc j t = B.arc j' t') : j = j' ∧ t = t' := by
  obtain rfl : j = j' := by
    by_contra hne
    exact disjoint_left.1 (B.disjoint_arcs hne ho) (mem_range_self t) ⟨t', h.symm⟩
  exact ⟨rfl, B.arc_injective j h⟩

/-- The gluing, through the arcs. -/
theorem block_arc (j : Fin k × Bool) (t s : I) :
    B.block (B.owner j) (B.arc j t, s) =
      B.block (B.owner (otherArc j)) (B.arc (otherArc j) t, turnHeight (B.flip j.1) s) :=
  B.glue j t s

/-- A point off the arcs has no other preimage. -/
theorem eq_of_notMem_arc {r r' : Fin b} {p p' : closedBall (0 : ℂ) 1 × I}
    (h : B.block r p = B.block r' p')
    (hp : ∀ j, B.owner j = r → ∀ t, B.arc j t ≠ p.1) : r = r' ∧ p = p' := by
  rcases B.eq_of_block_eq r r' p p' h with h' | ⟨j, t, hr, hp1, -⟩
  · exact h'
  · exact absurd hp1.symm (hp j hr.symm t)

/-- A point on an arc has the other preimage only. -/
theorem eq_or_eq_of_block_eq {j : Fin k × Bool} {t s : I} {r : Fin b}
    {p : closedBall (0 : ℂ) 1 × I} (h : B.block (B.owner j) (B.arc j t, s) = B.block r p) :
    (r = B.owner j ∧ p = (B.arc j t, s)) ∨
      (r = B.owner (otherArc j) ∧ p = (B.arc (otherArc j) t, turnHeight (B.flip j.1) s)) := by
  rcases B.eq_of_block_eq _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨i, u, hr, hu, rfl, hu', hs⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := B.arc_eq_arc hr hu
    exact Or.inr ⟨rfl, Prod.ext hu' hs⟩

/-- A block lies in the union. -/
theorem block_mem (r : Fin b) (p : closedBall (0 : ℂ) 1 × I) : B.block r p ∈ W :=
  B.iUnion_range.subset (mem_iUnion_of_mem r (mem_range_self p))

include B in
/-- The union of the blocks is compact. -/
theorem isCompact : IsCompact W := by
  rw [← B.iUnion_range]
  exact isCompact_iUnion fun r => isCompact_range (B.block r).continuous

/-- Open sets of the blocks which respect the gluing have an open image inside the interior. -/
theorem isOpen_iUnion_image [T2Space X] {U : Fin b → Set (closedBall (0 : ℂ) 1 × I)}
    (hU : ∀ r, IsOpen (U r))
    (hsat : ∀ j t s, (B.arc j t, s) ∈ U (B.owner j) →
      (B.arc (otherArc j) t, turnHeight (B.flip j.1) s) ∈ U (B.owner (otherArc j)))
    (hint : ∀ r, B.block r '' U r ⊆ interior W) :
    IsOpen (⋃ r, B.block r '' U r) := by
  have heq : ⋃ r, B.block r '' U r = interior W \ ⋃ r, B.block r '' (U r)ᶜ := by
    refine Subset.antisymm ?_ ?_
    · simp only [iUnion_subset_iff]
      rintro r _ ⟨p, hp, rfl⟩
      refine ⟨hint r ⟨p, hp, rfl⟩, ?_⟩
      rw [mem_iUnion]
      rintro ⟨r', p', hp', he⟩
      rcases B.eq_of_block_eq r r' p p' he.symm with ⟨rfl, rfl⟩ | ⟨j, t, rfl, h1, rfl, h2, h3⟩
      · exact hp' hp
      · have h := hsat j t p.2 (by rwa [Blocks.arc, ← h1])
        refine hp' ?_
        rwa [show p' = (B.arc (otherArc j) t, turnHeight (B.flip j.1) p.2) from Prod.ext h2 h3]
    · rintro x ⟨hx, hx'⟩
      have hW := interior_subset hx
      rw [← B.iUnion_range, mem_iUnion] at hW
      obtain ⟨r, p, rfl⟩ := hW
      by_cases hp : p ∈ U r
      · exact mem_iUnion_of_mem r ⟨p, hp, rfl⟩
      · exact (hx' (mem_iUnion_of_mem r ⟨p, hp, rfl⟩)).elim
  rw [heq]
  exact isOpen_interior.sdiff (isCompact_iUnion fun r =>
    (hU r).isClosed_compl.isCompact.image (B.block r).continuous).isClosed

/-- The points of a rectangle, from either of its arcs. -/
theorem mem_rectangle_iff {e : Fin k} (o : Bool) {x : X} :
    x ∈ B.rectangle e ↔ ∃ t s, B.block (B.owner (e, o)) (B.arc (e, o) t, s) = x := by
  cases o
  · simp [rectangle]
  · constructor
    · rintro ⟨⟨t, s⟩, rfl⟩
      exact ⟨t, turnHeight (B.flip e) s, (B.block_arc (e, false) t s).symm⟩
    · rintro ⟨t, s, rfl⟩
      exact ⟨(t, turnHeight (B.flip e) s), (B.block_arc (e, true) t s).symm⟩

/-- A rectangle lies in the union. -/
theorem rectangle_subset (e : Fin k) : B.rectangle e ⊆ W :=
  range_subset_iff.2 fun _ => B.block_mem _ _

/-- Different pairs have disjoint rectangles. -/
theorem rectangle_disjoint {e e' : Fin k} (h : e ≠ e') :
    Disjoint (B.rectangle e) (B.rectangle e') := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨t, s, rfl⟩ := (B.mem_rectangle_iff false).1 hx
  obtain ⟨t', s', he⟩ := (B.mem_rectangle_iff false).1 hx'
  rcases B.eq_or_eq_of_block_eq he.symm with ⟨ho, hp⟩ | ⟨ho, hp⟩
  · exact h (congrArg Prod.fst (B.arc_eq_arc ho (congrArg Prod.fst hp)).1).symm
  · exact h (congrArg Prod.fst (B.arc_eq_arc ho (congrArg Prod.fst hp)).1).symm

/-- A point of the rim near a marked one is marked if it is off the open arcs. -/
theorem eventually_marked {r : Fin b} {z : closedBall (0 : ℂ) 1} (hz : z ∈ B.marked r) :
    ∀ᶠ z' in 𝓝 z, z' ∈ B.freeRim r → z' ∈ B.marked r := by
  have hc : Continuous fun z' => B.block r (z', 0) :=
    (B.block r).continuous.comp (continuous_id.prodMk continuous_const)
  filter_upwards [(isOpen_interior.preimage hc).mem_nhds (B.marked_mem r z hz 0).1]
    with z' hz' hfree
  by_contra hm
  exact B.notMem_interior r z' hfree.1 (fun j hj t ht => hfree.2 j hj t ht) hm 0 hz'

end Blocks

end SkeinStructure.Guts

end
