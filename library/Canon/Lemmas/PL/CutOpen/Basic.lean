/-
A simplicial complex cut open along a subcomplex.
-/
import Canon.Lemmas.Links2.BarycentricSubdivision.Coordinate
import Canon.Lemmas.PL.CutOpen.Side
import Canon.Lemmas.Triangulation.Realization

/-!
# Complexes cut open

The complex of the chains of sides of a finite set `R` of simplices collapses onto the closure of
the union of the open simplices of `R`.  The collapse is linear on simplices, has finite fibres, is
injective over the open simplices of `R`, and every point has small neighbourhoods whose part over
them is connected.  So it is what remains when the closure is cut open along the other simplices.

## Main definitions

* `PL.cutSpace R`: the complex cut open.
* `PL.collapse R`: the collapse.
* `PL.IsTop y a`: the point `y` lies over the open simplex `a.face`, on its side `a`.
* `PL.regionPart R`: the part over the open simplices of `R`.

## Main results

* `PL.exists_isTop`, `PL.collapse_ne_zero_iff`, `PL.sum_collapse`: where a point lies.
* `PL.eq_of_collapse_eq`, `PL.exists_collapse_eq`: over a point there is one point on each side.
* `PL.exists_nhds_isPathConnected`: the small neighbourhoods.
-/

open Set Topology AbstractSimplicialComplex Published2.OrderComplex

noncomputable section

namespace PL

variable {V : Type*} {R : Set (Finset V)} [Fintype (Side R)] {y y' : Side R → ℝ} {a b : Side R}

variable (R) in
/-- The complex of the chains of sides, as a subset of a coordinate space. -/
def cutSpace : Set (Side R → ℝ) := (orderComplex (Side R)).stdRealization

variable (R) in
/-- The collapse of the complex cut open: a side goes to the barycentre of its face. -/
def collapse : (Side R → ℝ) →ₗ[ℝ] V → ℝ :=
  Fintype.linearCombination ℝ fun a : Side R =>
    (a.face : Set V).indicator fun _ => (a.face.card : ℝ)⁻¹

instance : CompactSpace (cutSpace R) := (orderComplex (Side R)).compactSpace_realization

theorem mem_cutSpace : y ∈ cutSpace R ↔ (∀ a, 0 ≤ y a) ∧ ∑ a, y a = 1 ∧
    ∀ a b, y a ≠ 0 → y b ≠ 0 → a ≤ b ∨ b ≤ a := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 h
    refine ⟨hy.1.1, hy.1.2, fun a b ha hb => ?_⟩
    exact hs.2.total (mem_of_mem_closedFace_of_ne_zero hy ha)
      (mem_of_mem_closedFace_of_ne_zero hy hb)
  · rintro ⟨h0, h1, h⟩
    refine mem_iUnion₂.2 ⟨Finset.univ.filter fun a => y a ≠ 0, ⟨?_, fun a ha b hb _ => ?_⟩,
      ⟨h0, h1⟩, fun a ha => by simpa using ha⟩
    · obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
      exact ⟨a, by simpa using ha⟩
    · exact h a b (by simpa using ha) (by simpa using hb)

/-- The greatest side with a coordinate that does not vanish. -/
def IsTop (y : Side R → ℝ) (a : Side R) : Prop := y a ≠ 0 ∧ ∀ b, y b ≠ 0 → b ≤ a

/-- Each point lies on a side. -/
theorem exists_isTop (hy : y ∈ cutSpace R) : ∃ a, IsTop y a := by
  classical
  obtain ⟨-, h1, h⟩ := mem_cutSpace.1 hy
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
  obtain ⟨m, hm⟩ := (Finset.univ.filter fun a => y a ≠ 0).exists_maximal ⟨a, by simpa using ha⟩
  have hm0 : y m ≠ 0 := by simpa using hm.prop
  exact ⟨m, hm0, fun b hb => (h b m hb hm0).elim id fun h' => hm.le_of_ge (by simpa using hb) h'⟩

omit [Fintype (Side R)] in
theorem IsTop.eq (h : IsTop y a) (h' : IsTop y b) : a = b :=
  le_antisymm (h'.2 a h.1) (h.2 b h'.1)

theorem collapse_apply (y : Side R → ℝ) (v : V) [∀ a : Side R, Decidable (v ∈ a.face)] :
    collapse R y v = ∑ a : Side R with v ∈ a.face, y a / a.face.card := by
  classical
  rw [collapse, Fintype.linearCombination_apply, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : v ∈ a.face <;> simp [h, div_eq_mul_inv]

/-- The coordinates of the collapse are not negative. -/
theorem collapse_nonneg (hy : y ∈ cutSpace R) (v : V) : 0 ≤ collapse R y v := by
  classical
  rw [collapse_apply]
  exact Finset.sum_nonneg fun a _ => div_nonneg ((mem_cutSpace.1 hy).1 a) (Nat.cast_nonneg _)

/-- A point lies over the open simplex of its side. -/
theorem collapse_ne_zero_iff (hy : y ∈ cutSpace R) (ha : IsTop y a) (v : V) :
    collapse R y v ≠ 0 ↔ v ∈ a.face := by
  classical
  have h0 : ∀ b : Side R, 0 ≤ y b / b.face.card := fun b =>
    div_nonneg ((mem_cutSpace.1 hy).1 b) (Nat.cast_nonneg _)
  rw [collapse_apply]
  constructor
  · intro h
    obtain ⟨b, hb, hb0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (ha.2 b (left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hb0))).1
      (Finset.mem_filter.1 hb).2
  · intro h
    refine (Finset.sum_pos' (fun b _ => h0 b) ⟨a, by simpa using h, (h0 a).lt_of_ne' ?_⟩).ne'
    exact div_ne_zero ha.1 (Nat.cast_ne_zero.2 a.face_nonempty.card_ne_zero)

/-- The collapse of a point has total one. -/
theorem sum_collapse (hy : y ∈ cutSpace R) {s : Finset V} (hs : ∀ a, y a ≠ 0 → a.face ⊆ s) :
    ∑ v ∈ s, collapse R y v = 1 := by
  classical
  rw [← (mem_cutSpace.1 hy).2.1]
  simp only [collapse_apply, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : y a = 0
  · simp [ha]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hs a ha),
    Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀]
  exact Nat.cast_ne_zero.2 a.face_nonempty.card_ne_zero

/-- Different sides with coordinates that do not vanish have different faces. -/
theorem sum_single_apply (ha : IsTop y a) (hb : b ≤ a) :
    (∑ c : Side R, Finsupp.single c.face (y c)) b.face = y b := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    rw [Finsupp.single_apply_eq_zero]
    intro h
    by_contra h0
    exact hc (Side.eq_of_le (ha.2 c h0) hb h.symm)
  · simp

open Published2.BarycentricSubdivision in
/-- The coordinates of a point are those of its collapse in the barycentric subdivision. -/
theorem isCoordinates (hy : y ∈ cutSpace R) {x : V →₀ ℝ} (hx : ∀ v, x v = collapse R y v) :
    IsCoordinates ⊤ x (∑ a : Side R, Finsupp.single a.face (y a)) := by
  classical
  obtain ⟨h0, h1, hch⟩ := mem_cutSpace.1 hy
  obtain ⟨a, ha⟩ := exists_isTop hy
  have hs : ∀ s ∈ (∑ a : Side R, Finsupp.single a.face (y a)).support,
      ∃ b, y b ≠ 0 ∧ b.face = s := fun s hs => by
    rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hs
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    rw [Finsupp.single_apply_ne_zero] at hb
    exact ⟨b, hb.2, hb.1.symm⟩
  have hs' : (∑ a : Side R, Finsupp.single a.face (y a)).support =
      (Finset.univ.filter fun b : Side R => y b ≠ 0).image Side.face := by
    ext s
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := hs s h
      exact Finset.mem_image_of_mem _ (by simpa using hb)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
      have hb' : y b ≠ 0 := by simpa using hb
      rw [Finsupp.mem_support_iff, sum_single_apply ha (ha.2 b hb')]
      exact hb'
  have hsum (g : Finset V → ℝ) : ∑ s ∈ (∑ a : Side R, Finsupp.single a.face (y a)).support,
      (∑ a : Side R, Finsupp.single a.face (y a)) s * g s = ∑ b, y b * g b.face := by
    rw [hs', Finset.sum_image]
    · refine (Finset.sum_congr rfl fun b hb => ?_).trans
        (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_)
      · rw [sum_single_apply ha (ha.2 b (by simpa using hb))]
      · rw [show y b = 0 by simpa using hb, zero_mul]
    · intro b hb c hc h
      exact Side.eq_of_le (ha.2 b (by simpa using hb)) (ha.2 c (by simpa using hc)) h
  refine ⟨⟨?_, fun s h => ?_, fun s h t h' _ => ?_⟩, fun s => ?_, ?_, ?_⟩
  · rw [hs']
    exact ⟨_, Finset.mem_image_of_mem _ (by simpa using ha.1)⟩
  · obtain ⟨b, -, rfl⟩ := hs s h
    exact b.face_nonempty
  · obtain ⟨b, hb, rfl⟩ := hs s h
    obtain ⟨c, hc, rfl⟩ := hs t h'
    exact (hch b c hb hc).imp And.left And.left
  · rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun b _ => Finsupp.single_nonneg.2 (h0 b) s
  · simpa using (hsum fun _ => (1 : ℝ)).trans (by simpa using h1)
  · ext v
    rw [hx, collapse_apply, Finset.sum_filter, Finsupp.finsetSum_apply]
    refine (hsum fun s => (s.centroid ℝ fun v => Finsupp.single v (1 : ℝ)) v).trans
      (Finset.sum_congr rfl fun b _ => ?_)
    rw [centroid_single_apply b.face_nonempty]
    split_ifs <;> simp [div_eq_mul_inv]

/-- Over a point there is at most one point on each side. -/
theorem eq_of_collapse_eq (hy : y ∈ cutSpace R) (hy' : y' ∈ cutSpace R) (ha : IsTop y a)
    (ha' : IsTop y' a) (h : collapse R y = collapse R y') : y = y' := by
  classical
  let x : V →₀ ℝ := Finsupp.onFinset a.face (collapse R y) fun v hv =>
    (collapse_ne_zero_iff hy ha v).1 hv
  have hc := (isCoordinates hy (x := x) fun _ => rfl).unique
    (isCoordinates hy' (x := x) fun v => congrFun h v)
  ext b
  by_cases hb : b ≤ a
  · rw [← sum_single_apply ha hb, hc, sum_single_apply ha' hb]
  · rw [not_not.1 fun h => hb (ha.2 b h), not_not.1 fun h => hb (ha'.2 b h)]

/-- Over a point of an open simplex there is a point on each side of the simplex. -/
theorem exists_collapse_eq {x : V → ℝ} (h0 : ∀ v, 0 ≤ x v) (h1 : ∑ v ∈ a.face, x v = 1)
    (hx : ∀ v, x v ≠ 0 ↔ v ∈ a.face) : ∃ y ∈ cutSpace R, IsTop y a ∧ collapse R y = x := by
  classical
  obtain ⟨c, hc0, hcs, hch, hcx⟩ := Published2.BarycentricSubdivision.exists_chain _
    (Finsupp.onFinset a.face x fun v hv => (hx v).1 hv) le_rfl h0
  have hsub : ∀ s ∈ c.support, s.Nonempty ∧ s ⊆ a.face := fun s hs =>
    ⟨(hcs s hs).1, (hcs s hs).2.trans Finsupp.support_onFinset_subset⟩
  let z : Side R → ℝ := fun b => if b ≤ a then c b.face else 0
  have hz (b : Side R) (hb : z b ≠ 0) : b ≤ a ∧ c b.face ≠ 0 := by
    by_cases h : b ≤ a
    · exact ⟨h, fun h' => hb ((if_pos h).trans h')⟩
    · exact absurd (if_neg h) hb
  have hsum (g : Finset V → ℝ) : ∑ b : Side R, z b * g b.face = ∑ s ∈ c.support, c s * g s := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun b => z b ≠ 0))
      fun b _ hb => ?_]
    · refine Finset.sum_nbij Side.face (fun b hb => ?_) (fun b hb b' hb' h => ?_)
        (fun s hs => ?_) fun b hb => ?_
      · exact Finsupp.mem_support_iff.2 (hz b (Finset.mem_filter.1 hb).2).2
      · exact Side.eq_of_le (hz b (Finset.mem_filter.1 hb).2).1
          (hz b' (Finset.mem_filter.1 hb').2).1 h
      · obtain ⟨b, hb, rfl⟩ := a.exists_le (hsub s hs).2 (hsub s hs).1
        refine ⟨b, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ b, ?_⟩), rfl⟩
        exact (if_pos hb).trans_ne (Finsupp.mem_support_iff.1 hs)
      · rw [show z b = c b.face from if_pos (hz b (Finset.mem_filter.1 hb).2).1]
    · rw [show z b = 0 by simpa using hb, zero_mul]
  have hx' (v : V) : x v = ∑ s ∈ c.support, c s * if v ∈ s then (s.card : ℝ)⁻¹ else 0 := by
    rw [← Finsupp.onFinset_apply (s := a.face) (f := x) (hf := fun v hv => (hx v).1 hv), ← hcx,
      Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finsupp.smul_apply, Published2.BarycentricSubdivision.centroid_single_apply (hsub s hs).1,
      smul_eq_mul]
  have hzx : collapse R z = x := funext fun v => by
    rw [hx', ← hsum, collapse_apply, Finset.sum_filter]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp [div_eq_mul_inv]
  obtain ⟨t, ht⟩ := a.side_nonempty
  have hzS : z ∈ cutSpace R := by
    refine mem_cutSpace.2 ⟨fun b => ?_, ?_, fun b b' hb hb' => ?_⟩
    · by_cases h : b ≤ a
      · exact (hc0 _).trans_eq (if_pos h).symm
      · exact (if_neg h).ge
    · rw [← h1]
      simp only [hx']
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun b _ => (mul_one _).symm).trans ((hsum fun _ => 1).trans
        (Finset.sum_congr rfl fun s hs => ?_))
      rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.2 (hsub s hs).2,
        Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
      exact Nat.cast_ne_zero.2 (hsub s hs).1.card_ne_zero
    · exact (hch.total (Finsupp.mem_support_iff.2 (hz b hb).2)
        (Finsupp.mem_support_iff.2 (hz b' hb').2)).imp
        (Side.le_iff ((hz b hb).1.2 ht) ((hz b' hb').1.2 ht)).2
        (Side.le_iff ((hz b' hb').1.2 ht) ((hz b hb).1.2 ht)).2
  obtain ⟨b, hb⟩ := exists_isTop hzS
  have hba : b = a := by
    refine Side.eq_of_le (hz b hb.1).1 le_rfl (Finset.ext fun v => ?_)
    rw [← collapse_ne_zero_iff hzS hb, hzx, hx]
  exact ⟨z, hzS, hba ▸ hb, hzx⟩

variable (R) in
/-- The points over the open simplices of `R`. -/
def regionPart : Set (Side R → ℝ) := {y ∈ cutSpace R | ∃ a, IsTop y a ∧ a.face ∈ R}

/-- Points with comparable coordinates are joined by a segment. -/
theorem segment_subset_regionPart (hy : y ∈ regionPart R) (hy' : y' ∈ regionPart R)
    (h : ∀ a b, y a ≠ 0 → y' b ≠ 0 → a ≤ b ∨ b ≤ a) : segment ℝ y y' ⊆ regionPart R := by
  obtain ⟨hyS, a, ha, haR⟩ := hy
  obtain ⟨hyS', a', ha', haR'⟩ := hy'
  obtain ⟨h0, h1, hc⟩ := mem_cutSpace.1 hyS
  obtain ⟨h0', h1', hc'⟩ := mem_cutSpace.1 hyS'
  rintro _ ⟨r, r', hr, hr', hrr, rfl⟩
  have hne (b : Side R) : (r • y + r' • y') b ≠ 0 ↔ r ≠ 0 ∧ y b ≠ 0 ∨ r' ≠ 0 ∧ y' b ≠ 0 := by
    have e1 := mul_nonneg hr (h0 b)
    have e2 := mul_nonneg hr' (h0' b)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ne_eq,
      add_eq_zero_iff_of_nonneg e1 e2, mul_eq_zero]
    tauto
  refine ⟨mem_cutSpace.2 ⟨fun b => add_nonneg (mul_nonneg hr (h0 b)) (mul_nonneg hr' (h0' b)), ?_,
    fun b b' hb hb' => ?_⟩, ?_⟩
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h1', hrr]
  · rcases (hne b).1 hb with hb | hb <;> rcases (hne b').1 hb' with hb' | hb'
    · exact hc b b' hb.2 hb'.2
    · exact h b b' hb.2 hb'.2
    · exact (h b' b hb'.2 hb.2).symm
    · exact hc' b b' hb.2 hb'.2
  · rcases hr.eq_or_lt with rfl | hr
    · refine ⟨a', ⟨(hne a').2 (.inr ⟨by linarith, ha'.1⟩), fun b hb => ?_⟩, haR'⟩
      exact ha'.2 b (((hne b).1 hb).resolve_left fun h => h.1 rfl).2
    rcases hr'.eq_or_lt with rfl | hr'
    · refine ⟨a, ⟨(hne a).2 (.inl ⟨by linarith, ha.1⟩), fun b hb => ?_⟩, haR⟩
      exact ha.2 b (((hne b).1 hb).resolve_right fun h => h.1 rfl).2
    rcases h a a' ha.1 ha'.1 with h | h
    · refine ⟨a', ⟨(hne a').2 (.inr ⟨hr'.ne', ha'.1⟩), fun b hb => ?_⟩, haR'⟩
      exact ((hne b).1 hb).elim (fun hb => (ha.2 b hb.2).trans h) fun hb => ha'.2 b hb.2
    · refine ⟨a, ⟨(hne a).2 (.inl ⟨hr.ne', ha.1⟩), fun b hb => ?_⟩, haR⟩
      exact ((hne b).1 hb).elim (fun hb => ha.2 b hb.2) fun hb => (ha'.2 b hb.2).trans h

/-- Every point has small neighbourhoods whose part over the open simplices of `R` is connected. -/
theorem exists_nhds_isPathConnected (hy : y ∈ cutSpace R) {U : Set (Side R → ℝ)} (hU : U ∈ 𝓝 y) :
    ∃ W ∈ 𝓝 y, cutSpace R ∩ W ⊆ U ∧ IsPathConnected (regionPart R ∩ W) := by
  classical
  obtain ⟨h0, h1, hc⟩ := mem_cutSpace.1 hy
  obtain ⟨a, ha⟩ := exists_isTop hy
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, hδε⟩ := exists_between (lt_min hε one_pos)
  obtain ⟨hδε, hδ1⟩ := lt_min_iff.1 hδε
  let W : Set (Side R → ℝ) := {z | ∀ b, y b ≠ 0 → (1 - δ) * y b < z b}
  have hjoin {z z' : Side R → ℝ} (hz : z ∈ regionPart R ∩ W) (hz' : z' ∈ regionPart R ∩ W)
      (h : ∀ b b', z b ≠ 0 → z' b' ≠ 0 → b ≤ b' ∨ b' ≤ b) : JoinedIn (regionPart R ∩ W) z z' := by
    refine .of_segment_subset (subset_inter (segment_subset_regionPart hz.1 hz'.1 h) ?_)
    rintro _ ⟨r, r', hr, hr', hrr, rfl⟩ b hb
    exact convex_Ioi (𝕜 := ℝ) ((1 - δ) * y b) (mem_Ioi.2 (hz.2 b hb)) (mem_Ioi.2 (hz'.2 b hb))
      hr hr' hrr
  -- the points near `y` towards the simplices on its side
  let p (c : Side R) : Side R → ℝ := (1 - δ / 2) • y + (δ / 2) • Pi.single c 1
  have hpc (c b : Side R) : p c b = (1 - δ / 2) * y b + δ / 2 * if b = c then 1 else 0 := by
    simp [p, Pi.single_apply]
  have hp0 (c b : Side R) : p c b ≠ 0 ↔ y b ≠ 0 ∨ b = c := by
    have e1 : 0 < 1 - δ / 2 := by linarith
    rw [hpc]
    by_cases hbc : b = c
    · have := mul_nonneg e1.le (h0 b)
      simp only [hbc, if_true, or_true, iff_true]
      rw [← hbc]
      linarith
    · simp [hbc, e1.ne']
  have hp {c : Side R} (hac : a ≤ c) (hcR : c.face ∈ R) : p c ∈ regionPart R ∩ W := by
    refine ⟨⟨mem_cutSpace.2 ⟨fun b => ?_, ?_, fun b b' hb hb' => ?_⟩, c, ⟨(hp0 c c).2 (.inr rfl),
      fun b hb => ?_⟩, hcR⟩, fun b hb => ?_⟩
    · rw [hpc]
      have := h0 b
      split_ifs <;> nlinarith
    · simp only [hpc, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
      simp
    · rcases (hp0 c b).1 hb with hb | hb <;> rcases (hp0 c b').1 hb' with hb' | hb'
      · exact hc b b' hb hb'
      · exact .inl (hb' ▸ (ha.2 b hb).trans hac)
      · exact .inr (hb ▸ (ha.2 b' hb').trans hac)
      · exact .inl (hb.trans hb'.symm).le
    · exact ((hp0 c b).1 hb).elim (fun hb => (ha.2 b hb).trans hac) fun hb => hb.le
    · have := (h0 b).lt_of_ne' hb
      rw [hpc]
      split_ifs <;> nlinarith
  refine ⟨W, Filter.eventually_all.2 fun b => ?_, fun z hz => hεU ?_, ?_⟩
  · by_cases hb : y b = 0
    · exact .of_forall fun z h => absurd hb h
    · refine ((continuous_apply b).continuousAt.eventually (lt_mem_nhds (a := (1 - δ) * y b)
        ?_)).mono fun z hz _ => hz
      nlinarith [(h0 b).lt_of_ne' hb]
  · obtain ⟨hz0, hz1, -⟩ := mem_cutSpace.1 hz.1
    have hlow (b : Side R) : 0 ≤ z b - (1 - δ) * y b := by
      by_cases hb : y b = 0
      · simpa [hb] using hz0 b
      · exact (sub_pos.2 (hz.2 b hb)).le
    have hup (b : Side R) : z b - (1 - δ) * y b ≤ δ := by
      refine (Finset.single_le_sum (fun b _ => hlow b) (Finset.mem_univ b)).trans_eq ?_
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, hz1]
      ring
    have hle (b : Side R) : y b ≤ 1 :=
      h1 ▸ Finset.single_le_sum (fun b _ => h0 b) (Finset.mem_univ b)
    refine (dist_pi_lt_iff hε).2 fun b => ?_
    rw [Real.dist_eq, abs_lt]
    have := hlow b
    have := hup b
    constructor <;> nlinarith [h0 b, hle b]
  · obtain ⟨t, ht⟩ := a.side_nonempty
    have hT {t : Finset V} (ht : t ∈ a.side) : ∃ c, a ≤ c ∧ c.face = t := by
      obtain ⟨htR, hat⟩ := Side.mem_and_subset ht
      refine ⟨Side.of htR subset_rfl (a.face_nonempty.mono hat), ?_, rfl⟩
      exact (Side.le_iff ht (Side.mem_side_of _ _ _)).2 hat
    obtain ⟨c, hac, rfl⟩ := hT ht
    have hcR := (Side.mem_and_subset ht).1
    -- all of these points are joined
    let J : Set (Finset V) := {u | u ∈ a.side ∧ ∀ d, a ≤ d → d.face = u →
      JoinedIn (regionPart R ∩ W) (p c) (p d)}
    have hstep {d d' : Side R} (hd : a ≤ d) (hd' : a ≤ d') (hdR : d.face ∈ R) (hdR' : d'.face ∈ R)
        (h : d.face ⊆ d'.face) : JoinedIn (regionPart R ∩ W) (p d) (p d') := by
      have hdd : d ≤ d' := by
        have h1 : d'.face ∈ d.side := by
          rw [Side.side_eq (Side.face_mem_side hdR)]
          exact .of_subset hdR hdR' subset_rfl h
        exact (Side.le_iff h1 (Side.face_mem_side hdR')).2 h
      refine hjoin (hp hd hdR) (hp hd' hdR') fun b b' hb hb' => ?_
      rcases (hp0 d b).1 hb with hb | hb <;> rcases (hp0 d' b').1 hb' with hb' | hb'
      · exact hc b b' hb hb'
      · exact .inl (hb' ▸ (ha.2 b hb).trans hd')
      · exact .inr (hb ▸ (ha.2 b' hb').trans hd)
      · exact .inl (hb ▸ hb' ▸ hdd)
    have hJ {t u : Finset V} (h : SameSide R a.face t u) : t ∈ J ↔ u ∈ J := by
      induction h with
      | rel t u h =>
        obtain ⟨htR, huR, hat, htu⟩ := h
        have hs : SameSide R a.face t u := .of_subset htR huR hat htu
        constructor
        · rintro ⟨ht, h⟩
          have hu : u ∈ a.side := Side.side_eq ht ▸ hs
          obtain ⟨d, had, rfl⟩ := hT ht
          exact ⟨hu, fun d' hd' hdu => (h d had rfl).trans
            (hstep had hd' htR (hdu ▸ huR) (hdu ▸ htu))⟩
        · rintro ⟨hu, h⟩
          have ht : t ∈ a.side := Side.side_eq hu ▸ hs.symm
          obtain ⟨d, had, rfl⟩ := hT hu
          exact ⟨ht, fun d' hd' hdt => (h d had rfl).trans
            (hstep hd' had (hdt ▸ htR) huR (hdt ▸ htu)).symm⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    refine ⟨p c, hp hac hcR, fun {z} hz => ?_⟩
    obtain ⟨hzS, d, hd, hdR⟩ := hz.1
    have hyz (b : Side R) (hb : y b ≠ 0) : z b ≠ 0 := by
      have := hz.2 b hb
      have := mul_nonneg (sub_nonneg.2 hδ1.le) (h0 b)
      exact (by linarith : 0 < z b).ne'
    have had : a ≤ d := hd.2 a (hyz a ha.1)
    have hcJ : c.face ∈ J := ⟨ht, fun d hd hdc => by
      rw [Side.eq_of_mem (hdc ▸ hcR) hdc]
      exact .refl (hp hac hcR)⟩
    have hcd := had.2 (Side.face_mem_side hdR)
    rw [Side.side_eq ht] at hcd
    refine (((hJ hcd).1 hcJ).2 d had rfl).trans (hjoin (hp had hdR) hz fun b b' hb hb' => ?_)
    refine (mem_cutSpace.1 hzS).2.2 b b' (((hp0 d b).1 hb).elim (hyz b) fun h => h ▸ hd.1) hb'

end PL
