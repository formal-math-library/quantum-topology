/-
Disjoint discs in a half space over disjoint curves of its boundary plane.
-/
import Canon.Lemmas.Jordan.CirclePartition
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Caps over disjoint plane curves

Let finitely many disjoint Jordan curves be given in the boundary plane of the half space
`ℂ × [0, ∞)`.  Over the cell of each of them stands the graph of a multiple of the distance to
the complement of its inside, the multiple growing with the number of cells within; these caps
are disjoint discs bounded by the curves.  Every point of the half space off the caps is joined
to the plane off the caps, so a set that is open and closed off the caps is known from its trace.

## Main definitions

* `SkeinStructure.Guts.capHeight`: the height of a cap.
* `SkeinStructure.Guts.cap`: the cap.

## Main results

* `SkeinStructure.Guts.capHeight_lt`: an inner cap runs below an outer one.
* `SkeinStructure.Guts.disjoint_cap`: caps are disjoint.
* `SkeinStructure.Guts.exists_joinedIn_plane`: the complement of the caps reaches the plane.
-/

open Set Metric Jordan

noncomputable section

namespace SkeinStructure.Guts

variable {ι : Type*} {J : ι → Set ℂ}

/-- The distance to the complement of the inside of the curve `i`. -/
def capDepth (J : ι → Set ℂ) (i : ι) (z : ℂ) : ℝ :=
  infDist z (inside (J i))ᶜ

/-- The number of curves of the family in the cell of the curve `i`. -/
def capRank (J : ι → Set ℂ) (i : ι) : ℕ :=
  Nat.card {j | cell (J j) ⊆ cell (J i)}

/-- The height of the cap over the cell of the curve `i`. -/
def capHeight (J : ι → Set ℂ) (i : ι) (z : ℂ) : ℝ :=
  capRank J i * capDepth J i z

/-- The cap over the cell of the curve `i`. -/
def cap (J : ι → Set ℂ) (i : ι) : Set (ℂ × ℝ) :=
  {p | p.1 ∈ cell (J i) ∧ p.2 = capHeight J i p.1}

/-- The height of a cap is continuous. -/
theorem continuous_capHeight (i : ι) : Continuous (capHeight J i) :=
  continuous_const.mul (continuous_infDist_pt _)

/-- Heights of caps are nonnegative. -/
theorem capHeight_nonneg (i : ι) (z : ℂ) : 0 ≤ capHeight J i z :=
  mul_nonneg (Nat.cast_nonneg _) infDist_nonneg

variable [Finite ι]

omit [Finite ι] in
/-- The inside of a Jordan curve is not the whole plane. -/
theorem nonempty_compl_inside {i : ι} (hi : IsJordanCurve (J i)) : (inside (J i))ᶜ.Nonempty :=
  hi.nonempty.mono fun _ hz h => (disjoint_inside (J i)).le_bot ⟨h, hz⟩

omit [Finite ι] in
/-- The depth is positive inside the curve. -/
theorem capDepth_pos {i : ι} (hi : IsJordanCurve (J i)) {z : ℂ} (hz : z ∈ inside (J i)) :
    0 < capDepth J i z :=
  (hi.isOpen_inside.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl_inside hi)).1
    fun h => h hz

/-- A cell holds at least its own curve. -/
theorem capRank_pos (i : ι) : 0 < capRank J i :=
  have : Nonempty {j | cell (J j) ⊆ cell (J i)} := ⟨⟨i, subset_refl (cell (J i))⟩⟩
  Nat.card_pos

/-- A cap is above the plane inside its curve. -/
theorem capHeight_pos {i : ι} (hi : IsJordanCurve (J i)) {z : ℂ} (hz : z ∈ inside (J i)) :
    0 < capHeight J i z :=
  mul_pos (Nat.cast_pos.2 (capRank_pos i)) (capDepth_pos hi hz)

omit [Finite ι] in
/-- The cap meets the plane in its curve only. -/
theorem capHeight_eq_zero {i : ι} {z : ℂ} (hz : z ∉ inside (J i)) : capHeight J i z = 0 := by
  rw [capHeight, capDepth, infDist_zero_of_mem (show z ∈ (inside (J i))ᶜ from hz), mul_zero]

/-- On its cell a cap has height zero exactly on the curve. -/
theorem capHeight_eq_zero_iff {i : ι} (hi : IsJordanCurve (J i)) {z : ℂ}
    (hz : z ∈ cell (J i)) : capHeight J i z = 0 ↔ z ∈ J i :=
  ⟨fun h => hz.resolve_left fun h' => (capHeight_pos hi h').ne' h,
    fun h => capHeight_eq_zero fun h' => (disjoint_inside (J i)).le_bot ⟨h', h⟩⟩

variable (hJ : ∀ i, IsJordanCurve (J i)) (hd : Pairwise fun i j => Disjoint (J i) (J j))
include hJ hd

omit [Finite ι] in
/-- The cells of two disjoint curves are nested or disjoint. -/
theorem cell_cases {i j : ι} (hij : i ≠ j) :
    cell (J j) ⊆ inside (J i) ∨ cell (J i) ⊆ inside (J j) ∨ Disjoint (cell (J i)) (cell (J j)) := by
  by_cases h₁ : ∃ x ∈ J j, x ∈ cell (J i)
  · obtain ⟨x, hx, hxi⟩ := h₁
    exact Or.inl ((hJ i).cell_subset_inside_of_mem (hJ j) (hd hij.symm) hx hxi)
  by_cases h₂ : ∃ x ∈ J i, x ∈ cell (J j)
  · obtain ⟨x, hx, hxj⟩ := h₂
    exact Or.inr (Or.inl ((hJ j).cell_subset_inside_of_mem (hJ i) (hd hij) hx hxj))
  push Not at h₁ h₂
  refine Or.inr (Or.inr (disjoint_left.2 fun z hzi hzj => ?_))
  have hzi' : z ∈ inside (J i) := hzi.resolve_right fun h => h₂ z h hzj
  have hzj' : z ∈ inside (J j) := hzj.resolve_right fun h => h₁ z h hzi
  have hsub : inside (J i) ⊆ inside (J j) :=
    subset_inside_of_isPreconnected (hJ i).isConnected_inside.isPreconnected
      (disjoint_left.2 fun w hw hwj => h₁ w hwj (Or.inl hw)) hzi' hzj'
  obtain ⟨x, hx⟩ := (hJ i).nonempty
  refine h₂ x hx ?_
  rw [(hJ j).cell_eq_closure]
  exact closure_mono hsub ((hJ i).closure_inside.symm ▸ Or.inr hx)

omit hd in
/-- A cell inside another holds fewer curves. -/
theorem capRank_lt {i j : ι} (h : cell (J j) ⊆ inside (J i)) : capRank J j < capRank J i := by
  refine (toFinite _).card_lt_card
    ⟨fun k hk => hk.trans (h.trans subset_union_left), fun hsub => ?_⟩
  obtain ⟨x, hx⟩ := (hJ i).nonempty
  exact (disjoint_inside (J i)).le_bot ⟨h (hsub (subset_refl (cell (J i))) (Or.inr hx)), hx⟩

omit hd in
/-- An inner cap stays a whole depth of the outer curve below the outer one. -/
theorem capHeight_add_capDepth_le {i j : ι} (h : cell (J j) ⊆ inside (J i)) (z : ℂ) :
    capHeight J j z + capDepth J i z ≤ capHeight J i z := by
  have h₁ : capDepth J j z ≤ capDepth J i z :=
    infDist_le_infDist_of_subset
      (compl_subset_compl.2 ((inside_subset_cell _).trans h)) (nonempty_compl_inside (hJ i))
  have h₂ : (capRank J j : ℝ) + 1 ≤ capRank J i := by exact_mod_cast capRank_lt hJ h
  have h₃ : 0 ≤ capDepth J i z := infDist_nonneg
  have h₄ : (capRank J j : ℝ) * capDepth J j z ≤ capRank J j * capDepth J i z :=
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
  simp only [capHeight]
  nlinarith [mul_le_mul_of_nonneg_right h₂ h₃]

omit hd in
/-- An inner cap runs below an outer one. -/
theorem capHeight_lt {i j : ι} (h : cell (J j) ⊆ inside (J i)) {z : ℂ} (hz : z ∈ inside (J i)) :
    capHeight J j z < capHeight J i z := by
  linarith [capHeight_add_capDepth_le hJ h z, capDepth_pos (hJ i) hz]

/-- The caps of two curves are disjoint. -/
theorem disjoint_cap {i j : ι} (hij : i ≠ j) : Disjoint (cap J i) (cap J j) := by
  refine disjoint_left.2 fun p hi hj => ?_
  rcases cell_cases hJ hd hij with h | h | h
  · exact (capHeight_lt hJ h (h hj.1)).ne (hj.2.symm.trans hi.2)
  · exact (capHeight_lt hJ h (h hi.1)).ne (hi.2.symm.trans hj.2)
  · exact disjoint_left.1 h hi.1 hj.1

omit hd in
/-- A point of the inside of a curve lies outside the cells within. -/
theorem exists_mem_inside_notMem_cell (b : ι) :
    ∃ w ∈ inside (J b), ∀ i, cell (J i) ⊆ inside (J b) → w ∉ cell (J i) := by
  by_contra! hw
  have hcl : IsClosed (⋃ i ∈ {i | cell (J i) ⊆ inside (J b)}, cell (J i)) :=
    (toFinite _).isClosed_biUnion fun i _ => (hJ i).isCompact_cell.isClosed
  have heq : inside (J b) = ⋃ i ∈ {i | cell (J i) ⊆ inside (J b)}, cell (J i) :=
    (Subset.antisymm (fun w hwb => by
      obtain ⟨i, hi, hwi⟩ := hw w hwb
      exact mem_iUnion₂.2 ⟨i, hi, hwi⟩) (iUnion₂_subset fun i hi => hi))
  obtain ⟨x, hx⟩ := (hJ b).nonempty
  have hxc : x ∈ closure (inside (J b)) := (hJ b).closure_inside.symm ▸ Or.inr hx
  rw [(heq ▸ hcl : IsClosed (inside (J b))).closure_eq] at hxc
  exact (disjoint_inside (J b)).le_bot ⟨hxc, hx⟩

/-- **The complement of the caps reaches the plane.**  Every point of the half space off the caps
is joined off them to a point of the plane off the curves. -/
theorem exists_joinedIn_plane {p : ℂ × ℝ} (hp : 0 ≤ p.2) (hc : ∀ i, p ∉ cap J i) :
    ∃ z : ℂ, (∀ i, z ∉ J i) ∧
      JoinedIn {q : ℂ × ℝ | 0 ≤ q.2 ∧ ∀ i, q ∉ cap J i} p (z, 0) := by
  classical
  obtain ⟨z, t⟩ := p
  have hvert : ∀ (w : ℂ) (a c : ℝ), 0 ≤ a → 0 ≤ c →
      (∀ i, w ∈ cell (J i) → capHeight J i w ∉ uIcc a c) →
      JoinedIn {q : ℂ × ℝ | 0 ≤ q.2 ∧ ∀ i, q ∉ cap J i} (w, a) (w, c) := fun w a c ha hc' h => by
    refine (JoinedIn.map (((convex_uIcc a c).isPathConnected ⟨a, left_mem_uIcc⟩).joinedIn a
      left_mem_uIcc c right_mem_uIcc) (f := fun s => (w, s)) (by fun_prop)).mono ?_
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨le_trans ?_ hs.1, fun i hi => h i hi.1 ?_⟩
    · exact le_min ha hc'
    · obtain ⟨-, e⟩ := hi
      exact (show capHeight J i w = s from e.symm) ▸ hs
  by_cases hA : ∃ i, z ∈ cell (J i) ∧ t < capHeight J i z
  · -- between the lowest cap above the point and the caps within it
    obtain ⟨b, ⟨hbz, hbt⟩, hmin⟩ := (toFinite {i | z ∈ cell (J i) ∧ t < capHeight J i z})
      |>.exists_minimalFor (capRank J) _ hA
    have hzb : z ∈ inside (J b) := hbz.resolve_right fun h =>
      (hp.trans_lt hbt).ne' (capHeight_eq_zero fun h' => (disjoint_inside (J b)).le_bot ⟨h', h⟩)
    let mid : ℂ → ℝ := fun w => capHeight J b w - capDepth J b w / 2
    have hmid : ∀ w ∈ inside (J b), 0 < mid w ∧ mid w < capHeight J b w := fun w hw => by
      have h₁ := capDepth_pos (hJ b) hw
      have h₂ : (1 : ℝ) ≤ capRank J b := by exact_mod_cast capRank_pos b
      constructor <;> simp only [mid, capHeight] <;> nlinarith
    -- a cap over a point inside `b` is above it, or a whole depth below it
    have hcases : ∀ w ∈ inside (J b), ∀ i, w ∈ cell (J i) →
        (cell (J i) ⊆ inside (J b) ∧ capHeight J i w < mid w) ∨
          capHeight J b w ≤ capHeight J i w := by
      intro w hw i hwi
      rcases eq_or_ne b i with rfl | hne
      · exact Or.inr le_rfl
      rcases cell_cases hJ hd hne with h | h | h
      · refine Or.inl ⟨h, ?_⟩
        have := capHeight_add_capDepth_le hJ h w
        have := capDepth_pos (hJ b) hw
        simp only [mid]
        linarith
      · exact Or.inr (capHeight_lt hJ h (h (Or.inl hw))).le
      · exact absurd hwi (disjoint_left.1 h (Or.inl hw))
    have hgood : ∀ w ∈ inside (J b), ∀ i, (w, mid w) ∉ cap J i := fun w hw i hi => by
      rcases hcases w hw i hi.1 with h | h
      · exact h.2.ne hi.2.symm
      · exact (((hmid w hw).2).trans_le h).ne hi.2
    obtain ⟨w, hwb, hwout⟩ := exists_mem_inside_notMem_cell hJ b
    refine ⟨w, fun i hwi => ?_, ?_⟩
    · rcases hcases w hwb i (Or.inr hwi) with h | h
      · exact hwout i h.1 (Or.inr hwi)
      · rw [(capHeight_eq_zero_iff (hJ i) (Or.inr hwi)).2 hwi] at h
        exact (capHeight_pos (hJ b) hwb).not_ge h
    have h₁ : JoinedIn {q : ℂ × ℝ | 0 ≤ q.2 ∧ ∀ i, q ∉ cap J i} (z, t) (z, mid z) := by
      refine hvert z t _ hp (hmid z hzb).1.le fun i hzi hmem => ?_
      rcases hcases z hzb i hzi with ⟨hsub, hlt⟩ | h
      · have ht : capHeight J i z < t := by
          refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun e => hc i ⟨hzi, e.symm⟩
          exact (capRank_lt hJ hsub).not_ge (hmin ⟨hzi, h⟩ (capRank_lt hJ hsub).le)
        exact (lt_min ht hlt).not_ge hmem.1
      · exact ((max_lt hbt (hmid z hzb).2).trans_le h).not_ge hmem.2
    have h₂ : JoinedIn {q : ℂ × ℝ | 0 ≤ q.2 ∧ ∀ i, q ∉ cap J i} (z, mid z) (w, mid w) := by
      refine (JoinedIn.map (((hJ b).isOpen_inside.isConnected_iff_isPathConnected.1
        (hJ b).isConnected_inside).joinedIn z hzb w hwb) (f := fun u => (u, mid u)) ?_).mono ?_
      · exact continuous_id.prodMk ((continuous_capHeight b).sub
          ((continuous_infDist_pt _).div_const _))
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨(hmid u hu).1.le, hgood u hu⟩
    refine (h₁.trans h₂).trans (hvert w _ 0 (hmid w hwb).1.le le_rfl fun i hwi hmem => ?_)
    rcases hcases w hwb i hwi with h | h
    · exact hwout i h.1 hwi
    · exact ((max_lt (hmid w hwb).2 (capHeight_pos (hJ b) hwb)).trans_le h).not_ge hmem.2
  · -- above all caps over the point: go up, then far away
    push Not at hA
    have hK : IsCompact (⋃ i, cell (J i)) := isCompact_iUnion fun i => (hJ i).isCompact_cell
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨w, hw⟩ := nonempty_compl_closedBall (0 : ℂ) R
    have hwout : ∀ i, w ∉ cell (J i) := fun i h => hw (hR (mem_iUnion.2 ⟨i, h⟩))
    obtain ⟨M, hM⟩ : BddAbove (⋃ i, capHeight J i '' cell (J i)) :=
      (isCompact_iUnion fun i => (hJ i).isCompact_cell.image (continuous_capHeight i)).bddAbove
    let T := max M t + 1
    have hT : ∀ i u, u ∈ cell (J i) → capHeight J i u < T := fun i u hu =>
      lt_of_le_of_lt ((hM (mem_iUnion.2 ⟨i, mem_image_of_mem _ hu⟩)).trans (le_max_left M t))
        (lt_add_one _)
    have hT0 : 0 ≤ T := le_trans hp ((le_max_right M t).trans (lt_add_one _).le)
    refine ⟨w, fun i h => hwout i (Or.inr h), ?_⟩
    have h₁ : JoinedIn {q : ℂ × ℝ | 0 ≤ q.2 ∧ ∀ i, q ∉ cap J i} (z, t) (z, T) := by
      refine hvert z t T hp hT0 fun i hzi hmem => ?_
      have : capHeight J i z < t :=
        lt_of_le_of_ne (hA i hzi) fun e => hc i ⟨hzi, e.symm⟩
      exact (lt_min this (this.trans_le ((le_max_right M t).trans (lt_add_one _).le))).not_ge hmem.1
    have h₂ : JoinedIn {q : ℂ × ℝ | 0 ≤ q.2 ∧ ∀ i, q ∉ cap J i} (z, T) (w, T) := by
      refine (JoinedIn.map ((convex_univ.isPathConnected ⟨z, mem_univ z⟩).joinedIn z (mem_univ _) w
        (mem_univ _)) (f := fun u : ℂ => (u, T)) (by fun_prop)).mono ?_
      rintro _ ⟨u, -, rfl⟩
      exact ⟨hT0, fun i hi => (hT i u hi.1).ne hi.2.symm⟩
    exact (h₁.trans h₂).trans (hvert w T 0 hT0 le_rfl fun i hi => absurd hi (hwout i))

end SkeinStructure.Guts

end
