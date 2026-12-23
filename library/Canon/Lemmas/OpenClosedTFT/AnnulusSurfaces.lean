/-
Open-closed Riemann surfaces on the closed annulus: the two boundary circles as pieces, and the
lower circle cut into open string boundaries and boundary-sector segments.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.DecoratedSurface
import Canon.Lemmas.Skein.AnnulusTopCharts
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Open-closed Riemann surfaces on the closed annulus

Two families of `OpenClosedBorderedSurface`s on the closed annulus `circle × [0, 1]`.

## Main definitions

* `OpenClosedAnnulus.twoCircles ε l`: the two boundary circles as pieces, with arbitrary marks
  and labels: the cylinder with two closed string boundaries, or with a closed boundary-sector
  curve at one or both ends.
* `OpenClosedAnnulus.openStrings a b c ε`: the circle `circle × {0}` cut at the angles `0`, `1`,
  `2`, `3` into two open string boundaries and two boundary-sector segments with the labels `a`
  and `b`, and the circle `circle × {1}` as a fifth piece.
-/

open Set Surface.CutExamples
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedAnnulus

open OpenClosedBorderedSurface

/-! ### Angles on the circle `circle × {0}` -/

/-- The point `annulusPt t` does not change when an integer multiple of `2π` is added to the angle
`t`. -/
theorem annulusPt_add_int_mul (t : ℝ) (m : ℤ) :
    annulusPt (t + m * (2 * Real.pi)) = annulusPt t := by
  unfold annulusPt
  rw [(Circle.periodic_exp.int_mul m) t]

/-- The points `annulusPt (2 * π)` and `annulusPt 0` are equal. -/
theorem annulusPt_two_pi : annulusPt (2 * Real.pi) = annulusPt 0 := by
  have h := annulusPt_add_int_mul 0 1
  simpa using h

/-- Two angles `s` and `t` with `annulusPt s = annulusPt t` differ by an integer multiple of `2π`.
-/
theorem annulusPt_eq {s t : ℝ} (h : annulusPt s = annulusPt t) :
    ∃ m : ℤ, s = t + m * (2 * Real.pi) :=
  Circle.exp_eq_exp.1 (congrArg Prod.fst
    ((Manifold.ModelChange.equiv _ (Circle × Set.Icc (0 : ℝ) 1) _).injective h))

/-- Two angles `s` and `t` of `[0, 2π]` with `annulusPt s = annulusPt t` are equal, or they are the
two ends `0` and `2π` of the interval. -/
theorem annulusPt_eq_cases {s t : ℝ} (hs : s ∈ Icc 0 (2 * Real.pi))
    (ht : t ∈ Icc 0 (2 * Real.pi)) (h : annulusPt s = annulusPt t) :
    s = t ∨ (s = 0 ∧ t = 2 * Real.pi) ∨ (s = 2 * Real.pi ∧ t = 0) := by
  obtain ⟨m, hm⟩ := annulusPt_eq h
  have hpi := Real.pi_pos
  rcases lt_trichotomy m 0 with h0 | h0 | h0
  · have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    refine Or.inr (Or.inl ⟨le_antisymm ?_ hs.1, le_antisymm ht.2 ?_⟩) <;>
      nlinarith [hs.1, hs.2, ht.1, ht.2]
  · left
    rw [hm, h0]
    simp
  · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h0
    refine Or.inr (Or.inr ⟨le_antisymm hs.2 ?_, le_antisymm ?_ ht.1⟩) <;>
      nlinarith [hs.1, hs.2, ht.1, ht.2]

/-- Every point `annulusPt t₀` is the point `annulusPt t` of an angle `t` of `[0, 2π)`. -/
theorem exists_mem_Ico_annulusPt (t₀ : ℝ) :
    ∃ t ∈ Ico 0 (2 * Real.pi), annulusPt t₀ = annulusPt t := by
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨toIcoMod hp 0 t₀, by simpa using toIcoMod_mem_Ico hp 0 t₀, ?_⟩
  have h : toIcoMod hp 0 t₀ = t₀ + ((-toIcoDiv hp 0 t₀ : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [toIcoMod]
    push_cast
    rw [zsmul_eq_mul]
    ring
  rw [h, annulusPt_add_int_mul]

/-! ### Segments of the circle `circle × {0}` -/

/-- The parametrisation `annulusEdgeParam a b` is continuous. -/
theorem continuous_annulusEdgeParam (a b : ℝ) : Continuous (annulusEdgeParam a b) :=
  continuous_annulusPt.comp
    (continuous_const.add (continuous_subtype_val.mul continuous_const))

/-- For `0 ≤ a < b ≤ 2π` with `b - a < 2π` the parametrisation `annulusEdgeParam a b` is injective.
-/
theorem injective_annulusEdgeParam {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 2 * Real.pi) (hlt : b - a < 2 * Real.pi) :
    Function.Injective (annulusEdgeParam a b) := by
  intro s t h
  have hs := s.2
  have ht := t.2
  have hd : 0 < b - a := sub_pos.2 hab
  have key : a + (s : ℝ) * (b - a) = a + (t : ℝ) * (b - a) := by
    rcases annulusPt_eq_cases (s := a + (s : ℝ) * (b - a)) (t := a + (t : ℝ) * (b - a))
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ h
      with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact e
    · exfalso
      nlinarith [hs.1, hs.2, ht.1, ht.2]
    · exfalso
      nlinarith [hs.1, hs.2, ht.1, ht.2]
  exact Subtype.ext (mul_right_cancel₀ hd.ne' (add_left_cancel key))

/-- For `0 ≤ a < b ≤ 2π` with `b - a < 2π` the parametrisation `annulusEdgeParam a b` is a
topological embedding. -/
theorem isEmbedding_annulusEdgeParam {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 2 * Real.pi) (hlt : b - a < 2 * Real.pi) :
    Topology.IsEmbedding (annulusEdgeParam a b) :=
  ((continuous_annulusEdgeParam a b).isClosedEmbedding
    (injective_annulusEdgeParam h0 hab hb hlt)).isEmbedding

/-- The segment with the angles between `a` and `b`, from the angle `a` to the angle `b`. -/
theorem isPieceOf_annulusEdge {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * Real.pi)
    (hlt : b - a < 2 * Real.pi) :
    Piece.IsPieceOf ((𝓡∂ 2).boundary Annulus)
      (annulusEdge a b, Sum.inr (annulusPt a, annulusPt b)) := by
  refine ⟨annulusEdge_subset_boundary a b, annulusEdgeParam a b,
    isEmbedding_annulusEdgeParam h0 hab hb hlt, range_annulusEdgeParam hab, ?_, ?_⟩
  · simp [annulusEdgeParam]
  · simp [annulusEdgeParam]

/-- The same segment, from the angle `b` to the angle `a`. -/
theorem isPieceOf_annulusEdge_rev {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * Real.pi)
    (hlt : b - a < 2 * Real.pi) :
    Piece.IsPieceOf ((𝓡∂ 2).boundary Annulus)
      (annulusEdge a b, Sum.inr (annulusPt b, annulusPt a)) := by
  refine ⟨annulusEdge_subset_boundary a b, annulusEdgeParam a b ∘ unitInterval.symm,
    (isEmbedding_annulusEdgeParam h0 hab hb hlt).comp
      unitInterval.symmHomeomorph.isEmbedding, ?_, ?_, ?_⟩
  · exact (unitInterval.symmHomeomorph.surjective.range_comp (annulusEdgeParam a b)).trans
      (range_annulusEdgeParam hab)
  · simp [annulusEdgeParam]
  · simp [annulusEdgeParam]

/-- Two segments of the circle `circle × {0}` whose intervals of angles follow each other
inside `[0, 2 π]` meet at most in the common end of the intervals and in the point of angle
`0 = 2 π`. -/
theorem mem_inter_annulusEdge {a b c d : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hd : d ≤ 2 * Real.pi) {z : Annulus}
    (hz : z ∈ annulusEdge a b ∩ annulusEdge c d) :
    (b = c ∧ z = annulusPt b) ∨ (a = 0 ∧ d = 2 * Real.pi ∧ z = annulusPt 0) := by
  obtain ⟨⟨s, hs, rfl⟩, ⟨t, ht, e⟩⟩ := hz
  have hpi := Real.pi_pos
  rcases annulusPt_eq_cases (s := s) (t := t) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ e.symm with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hsb : s = b := le_antisymm hs.2 (by linarith [ht.1])
    exact Or.inl ⟨by linarith [hs.2, ht.1], by rw [hsb]⟩
  · exact Or.inr ⟨by linarith [hs.1], by linarith [ht.2], by rw [h1]⟩
  · exfalso
    linarith [hs.2, ht.1]


/-! ### The two boundary circles as pieces -/

variable {L : Type}

/-- The pieces of `twoCircles`: the circle `circle × {0}` and the circle `circle × {1}`. -/
def circlePiece (ε : Fin 2 → Bool) (i : Fin 2) : Piece Annulus :=
  (if i = 0 then range annulusPt else range annulusTopPt, Sum.inl (ε i))

/-- The set of the points `annulusPt t` and the set of the points `annulusTopPt t` are disjoint. -/
theorem disjoint_range_annulusPt_range_annulusTopPt :
    Disjoint (range annulusPt) (range annulusTopPt) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, e⟩
  exact annulusTopPt_ne_annulusPt t s e

/-- The closed annulus with its two boundary circles as the pieces of the cut: the circle
`circle × {0}` with the mark `ε 0` and the label `l 0`, the circle `circle × {1}` with the mark
`ε 1` and the label `l 1`. -/
def twoCircles (ε : Fin 2 → Bool) (l : Fin 2 → Option L) : OpenClosedBorderedSurface.{0} L where
  W := Annulus
  orientation := annulusOrientation
  n := 2
  piece := circlePiece ε
  label := l
  isPieceOf := by
    intro i
    fin_cases i
    · exact ⟨annulusPt 0, annulusPt_mem_boundary 0, connectedComponentIn_boundary_annulusPt 0⟩
    · exact ⟨annulusTopPt 0, annulusTopPt_mem_boundary 0,
        connectedComponentIn_boundary_annulusTopPt 0⟩
  boundary_subset := by
    rw [boundary_annulus_eq]
    rintro z (hz | hz)
    · exact mem_iUnion.2 ⟨0, hz⟩
    · exact mem_iUnion.2 ⟨1, hz⟩
  meet := by
    intro i j hij z hz
    exfalso
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact Set.disjoint_left.1 disjoint_range_annulusPt_range_annulusTopPt hz.1 hz.2
    · exact Set.disjoint_left.1 disjoint_range_annulusPt_range_annulusTopPt hz.2 hz.1
    · exact hij rfl
  ends_subset := by
    intro i z hz
    exact absurd hz (Set.notMem_empty z)


/-! ### The circle `circle × {0}` cut into four segments -/

/-- Every point of an arc `annulusEdge a b` is a point `annulusPt t`. -/
theorem annulusEdge_subset_range (a b : ℝ) : annulusEdge a b ⊆ range annulusPt := by
  rintro _ ⟨t, -, rfl⟩
  exact mem_range_self t

/-- For `a ≤ b` the point `annulusPt a` lies on the arc `annulusEdge a b`. -/
theorem left_mem_annulusEdge {a b : ℝ} (h : a ≤ b) : annulusPt a ∈ annulusEdge a b :=
  ⟨a, ⟨le_rfl, h⟩, rfl⟩

/-- For `a ≤ b` the point `annulusPt b` lies on the arc `annulusEdge a b`. -/
theorem right_mem_annulusEdge {a b : ℝ} (h : a ≤ b) : annulusPt b ∈ annulusEdge a b :=
  ⟨b, ⟨h, le_rfl⟩, rfl⟩

/-- The number `3` is less than `2π`. -/
theorem three_lt_two_pi : (3 : ℝ) < 2 * Real.pi := by
  linarith [Real.pi_gt_three]

/-- A common point of the arcs `annulusEdge 0 1` and `annulusEdge 1 2` is the point `annulusPt 1`.
-/
theorem eq_of_mem_01_12 {z : Annulus} (hz : z ∈ annulusEdge 0 1 ∩ annulusEdge 1 2) :
    z = annulusPt 1 := by
  have h3 := three_lt_two_pi
  rcases mem_inter_annulusEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨-, h⟩ | ⟨-, h, -⟩
  · exact h
  · linarith

/-- A common point of the arcs `annulusEdge 1 2` and `annulusEdge 2 3` is the point `annulusPt 2`.
-/
theorem eq_of_mem_12_23 {z : Annulus} (hz : z ∈ annulusEdge 1 2 ∩ annulusEdge 2 3) :
    z = annulusPt 2 := by
  have h3 := three_lt_two_pi
  rcases mem_inter_annulusEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨-, h⟩ | ⟨-, h, -⟩
  · exact h
  · linarith

/-- A common point of the arcs `annulusEdge 2 3` and `annulusEdge 3 (2 * π)` is the point
`annulusPt 3`. -/
theorem eq_of_mem_23_3π {z : Annulus}
    (hz : z ∈ annulusEdge 2 3 ∩ annulusEdge 3 (2 * Real.pi)) : z = annulusPt 3 := by
  have h3 := three_lt_two_pi
  rcases mem_inter_annulusEdge (by norm_num) (by norm_num) (by norm_num) (by linarith)
    le_rfl hz with ⟨-, h⟩ | ⟨h, -, -⟩
  · exact h
  · norm_num at h

/-- A common point of the arcs `annulusEdge 0 1` and `annulusEdge 3 (2 * π)` is the point
`annulusPt 0`. -/
theorem eq_of_mem_01_3π {z : Annulus}
    (hz : z ∈ annulusEdge 0 1 ∩ annulusEdge 3 (2 * Real.pi)) : z = annulusPt 0 := by
  have h3 := three_lt_two_pi
  rcases mem_inter_annulusEdge (by norm_num) (by norm_num) (by norm_num) (by linarith)
    le_rfl hz with ⟨h, -⟩ | ⟨-, -, h⟩
  · norm_num at h
  · exact h

/-- The arcs `annulusEdge 0 1` and `annulusEdge 2 3` have no common point. -/
theorem not_mem_01_23 {z : Annulus} (hz : z ∈ annulusEdge 0 1 ∩ annulusEdge 2 3) : False := by
  have h3 := three_lt_two_pi
  rcases mem_inter_annulusEdge (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) hz with ⟨h, -⟩ | ⟨-, h, -⟩
  · norm_num at h
  · linarith

/-- The arcs `annulusEdge 1 2` and `annulusEdge 3 (2 * π)` have no common point. -/
theorem not_mem_12_3π {z : Annulus}
    (hz : z ∈ annulusEdge 1 2 ∩ annulusEdge 3 (2 * Real.pi)) : False := by
  have h3 := three_lt_two_pi
  rcases mem_inter_annulusEdge (by norm_num) (by norm_num) (by norm_num) (by linarith)
    le_rfl hz with ⟨h, -⟩ | ⟨h, -, -⟩
  · norm_num at h
  · norm_num at h

/-- No point of an arc `annulusEdge a b` is a point `annulusTopPt t`. -/
theorem not_mem_edge_top {a b : ℝ} {z : Annulus}
    (hz : z ∈ annulusEdge a b ∩ range annulusTopPt) : False :=
  Set.disjoint_left.1 disjoint_range_annulusPt_range_annulusTopPt
    (annulusEdge_subset_range a b hz.1) hz.2

/-- The pieces of `openStrings`. -/
def stringPiece (ε : Bool) : Fin 5 → Piece Annulus
  | 0 => (annulusEdge 0 1, Sum.inr (annulusPt 0, annulusPt 1))
  | 1 => (annulusEdge 1 2, Sum.inr (annulusPt 1, annulusPt 2))
  | 2 => (annulusEdge 2 3, Sum.inr (annulusPt 3, annulusPt 2))
  | 3 => (annulusEdge 3 (2 * Real.pi), Sum.inr (annulusPt 3, annulusPt 0))
  | 4 => (range annulusTopPt, Sum.inl ε)

/-- The labels of `openStrings`. -/
def stringLabel (a b : L) (c : Option L) : Fin 5 → Option L
  | 0 => none
  | 1 => some a
  | 2 => none
  | 3 => some b
  | 4 => c

/-- The closed annulus with the circle `circle × {0}` cut at the angles `0`, `1`, `2`, `3`:

* the piece `0` is an open string boundary from the angle `0` to the angle `1`;
* the piece `1` is a boundary-sector segment with the label `a`, from the angle `1` to `2`;
* the piece `2` is an open string boundary from the angle `3` back to the angle `2`;
* the piece `3` is a boundary-sector segment with the label `b`, from the angle `3` to `2 π`;
* the piece `4` is the circle `circle × {1}`, with the mark `ε` and the label `c` (a closed
  string boundary for `c = none`). -/
def openStrings (a b : L) (c : Option L) (ε : Bool) : OpenClosedBorderedSurface.{0} L where
  W := Annulus
  orientation := annulusOrientation
  n := 5
  piece := stringPiece ε
  label := stringLabel a b c
  isPieceOf := by
    have h3 := three_lt_two_pi
    intro i
    fin_cases i
    · exact isPieceOf_annulusEdge (by norm_num) (by norm_num) (by linarith) (by linarith)
    · exact isPieceOf_annulusEdge (by norm_num) (by norm_num) (by linarith) (by linarith)
    · exact isPieceOf_annulusEdge_rev (by norm_num) (by norm_num) (by linarith) (by linarith)
    · have h := isPieceOf_annulusEdge (a := 3) (b := 2 * Real.pi) (by norm_num) h3 le_rfl
        (by linarith)
      rwa [annulusPt_two_pi] at h
    · exact ⟨annulusTopPt 0, annulusTopPt_mem_boundary 0,
        connectedComponentIn_boundary_annulusTopPt 0⟩
  boundary_subset := by
    rw [boundary_annulus_eq]
    rintro z (⟨t₀, rfl⟩ | hz)
    · obtain ⟨t, ht, e⟩ := exists_mem_Ico_annulusPt t₀
      rw [e]
      rcases le_total t 1 with h1 | h1
      · exact mem_iUnion.2 ⟨0, t, ⟨ht.1, h1⟩, rfl⟩
      rcases le_total t 2 with h2 | h2
      · exact mem_iUnion.2 ⟨1, t, ⟨h1, h2⟩, rfl⟩
      rcases le_total t 3 with h3 | h3
      · exact mem_iUnion.2 ⟨2, t, ⟨h2, h3⟩, rfl⟩
      · exact mem_iUnion.2 ⟨3, t, ⟨h3, ht.2.le⟩, rfl⟩
    · exact mem_iUnion.2 ⟨4, hz⟩
  meet := by
    intro i j hij z hz
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [eq_of_mem_01_12 hz]
      exact ⟨Or.inr rfl, by simp [stringLabel]⟩
    · exact (not_mem_01_23 hz).elim
    · rw [eq_of_mem_01_3π hz]
      exact ⟨Or.inl rfl, by simp [stringLabel]⟩
    · exact (not_mem_edge_top hz).elim
    · rw [eq_of_mem_01_12 hz.symm]
      exact ⟨Or.inl rfl, by simp [stringLabel]⟩
    · exact absurd rfl hij
    · rw [eq_of_mem_12_23 hz]
      exact ⟨Or.inr rfl, by simp [stringLabel]⟩
    · exact (not_mem_12_3π hz).elim
    · exact (not_mem_edge_top hz).elim
    · exact (not_mem_01_23 hz.symm).elim
    · rw [eq_of_mem_12_23 hz.symm]
      exact ⟨Or.inr rfl, by simp [stringLabel]⟩
    · exact absurd rfl hij
    · rw [eq_of_mem_23_3π hz]
      exact ⟨Or.inl rfl, by simp [stringLabel]⟩
    · exact (not_mem_edge_top hz).elim
    · rw [eq_of_mem_01_3π hz.symm]
      exact ⟨Or.inr rfl, by simp [stringLabel]⟩
    · exact (not_mem_12_3π hz.symm).elim
    · rw [eq_of_mem_23_3π hz.symm]
      exact ⟨Or.inl rfl, by simp [stringLabel]⟩
    · exact absurd rfl hij
    · exact (not_mem_edge_top hz).elim
    · exact (not_mem_edge_top hz.symm).elim
    · exact (not_mem_edge_top hz.symm).elim
    · exact (not_mem_edge_top hz.symm).elim
    · exact (not_mem_edge_top hz.symm).elim
    · exact absurd rfl hij
  ends_subset := by
    have h3 := three_lt_two_pi
    intro i z hz
    fin_cases i
    · rcases hz with rfl | rfl
      · exact ⟨3, by decide, annulusPt_two_pi ▸ right_mem_annulusEdge h3.le⟩
      · exact ⟨1, by decide, left_mem_annulusEdge (by norm_num)⟩
    · rcases hz with rfl | rfl
      · exact ⟨0, by decide, right_mem_annulusEdge (by norm_num)⟩
      · exact ⟨2, by decide, left_mem_annulusEdge (by norm_num)⟩
    · rcases hz with rfl | rfl
      · exact ⟨3, by decide, left_mem_annulusEdge h3.le⟩
      · exact ⟨1, by decide, right_mem_annulusEdge (by norm_num)⟩
    · rcases hz with rfl | rfl
      · exact ⟨2, by decide, right_mem_annulusEdge (by norm_num)⟩
      · exact ⟨0, by decide, left_mem_annulusEdge (by norm_num)⟩
    · exact absurd hz (Set.notMem_empty z)

end OpenClosedAnnulus

end
