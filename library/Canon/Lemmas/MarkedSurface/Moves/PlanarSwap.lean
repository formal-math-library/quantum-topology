/-
The planar swap: a crosscut of a good circle around a segment of the real axis which is in
general position with finitely many closed sets.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Resolve
import Canon.Lemmas.MarkedSurface.Moves.GoodCircle
import Canon.Lemmas.MarkedSurface.PlanarParity
import Canon.Lemmas.MarkedSurface.TriangleSector
import Canon.Lemmas.Jordan.Subdivision

/-!
# The planar swap

Let `A i` be finitely many closed subsets of the plane, each of them locally a line or a cross at
its points in an open set, and let `J` be a Jordan curve in that open set around a segment
`[a, b]` of the real axis, which it meets in `a` and `b` only.  This file constructs a crosscut
of `J` from `a` to `b` which leaves `a` and `b` along the real axis and which, away from the two
end points, crosses every member wherever it meets it.

The crosscut consists of a piece of the real axis and a short slanted segment at either end,
and between them of a part of an arc in general position with all members, taken in a thin open
rectangle above the segment.  The construction takes the arc in general position (the
transverse arc for a finite family) and the curve (the good circle) as hypotheses; the last
statement supplies them.

## Main statements

* `Jordan.IsArc.exists_subarc_between`: an arc between two disjoint closed sets contains an arc
  that meets the two sets in its end points only.
* `MarkedSurface.exists_mem_forall_notMem_of_planarAt`: finitely many sets that are locally
  lines or crosses leave a point free in every open set.
* `MarkedSurface.exists_isArc_transverse_family_of_isJordanCurve`: the crosscut, for a given
  Jordan curve.
* `MarkedSurface.exists_isJordanCurve_isArc_transverse_family_of`: the planar swap, from the
  transverse arc and the good circle as hypotheses.
* `MarkedSurface.exists_isJordanCurve_isArc_transverse_family`: the planar swap.
-/

open Set Topology Metric

namespace Jordan

variable {X : Type*} [TopologicalSpace X]

/-- An arc from a point of a closed set `F₁` to a point of a disjoint closed set `F₂` contains an
arc from `F₁` to `F₂` which meets the two sets in its end points only, and which is a
neighbourhood, in the given arc, of each of its other points. -/
theorem IsArc.exists_subarc_between [T2Space X] {A F₁ F₂ : Set X} {x y : X} (h : IsArc A x y)
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hx : x ∈ F₁) (hy : y ∈ F₂) (hd : Disjoint F₁ F₂) :
    ∃ (A' : Set X) (c d : X), A' ⊆ A ∧ IsArc A' c d ∧ A' ∩ F₁ = {c} ∧ A' ∩ F₂ = {d} ∧
      ∀ z ∈ A', z ≠ c → z ≠ d → ∃ U, IsOpen U ∧ z ∈ U ∧ A ∩ U ⊆ A' := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := h
  have hS₁ : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F₁) :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc hF₁
  have hb₁ : BddAbove (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F₁) := ⟨1, fun t ht => ht.1.2⟩
  have hs := hS₁.csSup_mem ⟨0, left_mem_Icc.2 zero_le_one, hx⟩ hb₁
  set s := sSup (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F₁) with hsdef
  have hsub : Icc s 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1.1 le_rfl
  have hS₂ : IsClosed (Icc s 1 ∩ γ ⁻¹' F₂) :=
    (hγ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc hF₂
  have hb₂ : BddBelow (Icc s 1 ∩ γ ⁻¹' F₂) := ⟨s, fun t ht => ht.1.1⟩
  have ht := hS₂.csInf_mem ⟨1, right_mem_Icc.2 hs.1.2, hy⟩ hb₂
  set t := sInf (Icc s 1 ∩ γ ⁻¹' F₂) with htdef
  have hst : s < t := by
    refine lt_of_le_of_ne ht.1.1 fun hst => hd.le_bot ⟨hs.2, ?_⟩
    rw [hst]
    exact ht.2
  have hsub' : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1.1 ht.1.2
  refine ⟨γ '' Icc s t, γ s, γ t, image_mono hsub',
    IsArc.of_Icc hst (hγ.mono hsub') (hinj.mono hsub'), ?_, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, huF⟩
      have hus : u ≤ s := le_csSup hb₁ ⟨hsub' hu, huF⟩
      rw [mem_singleton_iff, le_antisymm hus hu.1]
    · rintro rfl
      exact ⟨mem_image_of_mem γ (left_mem_Icc.2 hst.le), hs.2⟩
  · ext z
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, huF⟩
      have htu : t ≤ u := csInf_le hb₂ ⟨⟨hu.1, (hsub' hu).2⟩, huF⟩
      rw [mem_singleton_iff, le_antisymm hu.2 htu]
    · rintro rfl
      exact ⟨mem_image_of_mem γ (right_mem_Icc.2 hst.le), ht.2⟩
  · rintro _ ⟨u, hu, rfl⟩ hzc hzd
    have hus : s < u := lt_of_le_of_ne hu.1 fun h => hzc (by rw [h])
    have hut : u < t := lt_of_le_of_ne hu.2 fun h => hzd (by rw [h])
    have hsub₁ : Icc 0 s ∪ Icc t 1 ⊆ Icc (0 : ℝ) 1 :=
      union_subset (Icc_subset_Icc le_rfl hs.1.2) (Icc_subset_Icc (hs.1.1.trans ht.1.1) le_rfl)
    refine ⟨(γ '' (Icc 0 s ∪ Icc t 1))ᶜ, ?_, ?_, ?_⟩
    · exact ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
        (hγ.mono hsub₁)).isClosed.isOpen_compl
    · rintro ⟨v, hv, hvu⟩
      have hvu' : v = u := hinj (hsub₁ hv) (hsub' hu) hvu
      rcases hv with hv | hv
      · linarith [hv.2]
      · linarith [hv.1]
    · rintro _ ⟨⟨v, hv, rfl⟩, hvU⟩
      refine mem_image_of_mem γ ⟨?_, ?_⟩
      · by_contra hvs
        exact hvU (mem_image_of_mem γ (Or.inl ⟨hv.1, (not_le.1 hvs).le⟩))
      · by_contra hvt
        exact hvU (mem_image_of_mem γ (Or.inr ⟨(not_le.1 hvt).le, hv.2⟩))

/-- An arc is an infinite set. -/
theorem IsArc.infinite {A : Set X} {x y : X} (h : IsArc A x y) : A.Infinite := by
  obtain ⟨γ, -, hinj, rfl, -, -⟩ := h
  exact (Icc_infinite zero_lt_one).image hinj

end Jordan

namespace MarkedSurface

/-! ### Points off finitely many sets -/

/-- Finitely many closed subsets of the plane, each locally a line or a cross at its points in
`V`, and a finite set leave a point free in every nonempty open subset of `V`. -/
theorem exists_mem_forall_notMem_of_planarAt {ι : Type*} [Finite ι] {A : ι → Set ℂ}
    {V F W : Set ℂ} (hA : ∀ i, IsClosed (A i))
    (hloc : ∀ i, ∀ z ∈ A i, z ∈ V → PlanarAt (A i) z {w | w.im = 0} ∨ PlanarAt (A i) z cross)
    (hF : F.Finite) (hW : IsOpen W) (hWV : W ⊆ V) (hne : W.Nonempty) :
    ∃ x ∈ W, (∀ i, x ∉ A i) ∧ x ∉ F := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧
      ∀ i ∈ s, Disjoint U (A i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨W, hW, hne, Subset.rfl, by simp⟩
    | insert i s _ ih =>
      obtain ⟨U, hU, hUne, hUW, hUs⟩ := ih
      refine ⟨U \ A i, hU.sdiff (hA i), ?_, sdiff_subset.trans hUW, fun j hj => ?_⟩
      · by_contra hempty
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
        obtain ⟨z, hz⟩ := hUne
        have hzint : z ∈ interior (A i) := mem_interior.2 ⟨U, hempty, hU, hz⟩
        rcases hloc i z (hempty hz) (hWV (hUW hz)) with h | h
        · exact h.notMem_interior (fun w hw => Or.inr hw) hzint
        · exact h.notMem_interior Subset.rfl hzint
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact disjoint_sdiff_left
        · exact (hUs j hj).mono_left sdiff_subset
  obtain ⟨U, hU, hUne, hUW, hUs⟩ := key Finset.univ
  obtain ⟨x, hxU, -, hxF⟩ := (dense_univ.sdiff_finite hF).inter_open_nonempty U hU hUne
  exact ⟨x, hUW hxU, fun i hi => (hUs i (Finset.mem_univ i)).le_bot ⟨hxU, hi⟩, hxF⟩

/-! ### Rectangles and segments -/

/-- A rectangle above the real axis, with its lower side, is convex. -/
theorem convex_setOf_re_im_nonneg (x₁ x₂ y : ℝ) :
    Convex ℝ {z : ℂ | x₁ < z.re ∧ z.re < x₂ ∧ 0 ≤ z.im ∧ z.im < y} := by
  have h := (((convex_halfSpace_re_gt x₁).inter (convex_halfSpace_re_lt x₂)).inter
    (convex_halfSpace_im_ge 0)).inter (convex_halfSpace_im_lt y)
  convert h using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, and_assoc]

/-- An open rectangle above the real axis is convex. -/
theorem convex_setOf_re_im_pos (x₁ x₂ y : ℝ) :
    Convex ℝ {z : ℂ | x₁ < z.re ∧ z.re < x₂ ∧ 0 < z.im ∧ z.im < y} := by
  have h := (((convex_halfSpace_re_gt x₁).inter (convex_halfSpace_re_lt x₂)).inter
    (convex_halfSpace_im_gt 0)).inter (convex_halfSpace_im_lt y)
  convert h using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, and_assoc]

/-- An open rectangle above the real axis is open. -/
theorem isOpen_setOf_re_im_pos (x₁ x₂ y : ℝ) :
    IsOpen {z : ℂ | x₁ < z.re ∧ z.re < x₂ ∧ 0 < z.im ∧ z.im < y} := by
  have h : IsOpen ({z : ℂ | x₁ < z.re} ∩ {z | z.re < x₂} ∩ {z | 0 < z.im} ∩ {z | z.im < y}) :=
    (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      (isOpen_lt continuous_const Complex.continuous_im)).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  convert h using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, and_assoc]

/-- A point of a segment from a point of the real axis to a point off the real axis lies on the
real axis only if it is the first end point. -/
theorem eq_of_mem_segment_of_im_eq_zero {x c z : ℂ} (hx : x.im = 0) (hc : c.im ≠ 0)
    (hz : z ∈ segment ℝ x c) (hz0 : z.im = 0) : z = x := by
  obtain ⟨s, hs0, hs1, hre, him⟩ := mem_segment_iff_exists_re_im.1 hz
  rw [hz0, hx, mul_zero, zero_add] at him
  have hs : s = 0 := by
    rcases mul_eq_zero.1 him.symm with h | h
    · exact h
    · exact absurd h hc
  subst hs
  refine Complex.ext ?_ ?_
  · rw [hre]
    ring
  · rw [hz0, hx]

/-- A segment of the real axis followed by a segment that leaves the real axis is an arc. -/
theorem isArc_segment_union_segment {x y c : ℂ} (hx : x.im = 0) (hy : y.im = 0) (hxy : x ≠ y)
    (hc : c.im ≠ 0) : Jordan.IsArc (segment ℝ x y ∪ segment ℝ y c) x c := by
  have hyc : y ≠ c := fun h => hc (h ▸ hy)
  refine (Jordan.isArc_segment hxy).union (Jordan.isArc_segment hyc) ?_
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨right_mem_segment ℝ x y,
    left_mem_segment ℝ y c⟩)
  rintro z ⟨hz₁, hz₂⟩
  obtain ⟨s, -, -, -, him⟩ := mem_segment_iff_exists_re_im.1 hz₁
  rw [hx, hy, mul_zero, mul_zero, add_zero] at him
  exact eq_of_mem_segment_of_im_eq_zero hy hc hz₂ him

/-- A point whose coordinates are close to those of a real number lies in a disc around it. -/
theorem mem_ball_ofReal_of_abs_add_abs_lt {z : ℂ} {x ρ : ℝ} (h : |z.re - x| + |z.im| < ρ) :
    z ∈ ball (x : ℂ) ρ := by
  rw [mem_ball, Complex.dist_eq]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  simpa using h

/-- The real part of a point of a disc around a real number is close to that number. -/
theorem abs_re_sub_lt_of_mem_ball_ofReal {z : ℂ} {x ρ : ℝ} (h : z ∈ ball (x : ℂ) ρ) :
    |z.re - x| < ρ := by
  rw [mem_ball, Complex.dist_eq] at h
  refine lt_of_le_of_lt ?_ h
  simpa using Complex.abs_re_le_norm (z - x)

/-! ### The crosscut -/

/-- **The crosscut of the planar swap**, for a given Jordan curve and with the transverse arc of a
finite family as a hypothesis.  Let `J` be a Jordan curve whose closed domain lies in `V`, which
meets the real axis in `a` and `b` only and has the segment `[a, b]` in its closed domain; let
the members `A i`, `i ∈ P`, miss `a` and `b`, and let `O` be an open set around `a` and `b`.
Then there is a crosscut `Γ` of `J` from `a` to `b` which agrees with the real axis near `a` and
`b`, in discs of a radius at most `r₀`; it crosses every member in `P` wherever it meets it,
crosses every member wherever it meets it outside `O`, misses the finite set `F` outside `O`,
and has a point inside `J` off all members and off `F`. -/
theorem exists_isArc_transverse_family_of_isJordanCurve {ι : Type*} [Finite ι] {A : ι → Set ℂ}
    {P : Set ι} {V F O J : Set ℂ} (hA : ∀ i, IsClosed (A i))
    (hloc : ∀ i, ∀ z ∈ A i, z ∈ V → PlanarAt (A i) z {w | w.im = 0} ∨ PlanarAt (A i) z cross)
    (hF : F.Finite) {a b : ℝ} (hab : a < b)
    (haP : ∀ i ∈ P, (a : ℂ) ∉ A i) (hbP : ∀ i ∈ P, (b : ℂ) ∉ A i)
    (hO : IsOpen O) (haO : (a : ℂ) ∈ O) (hbO : (b : ℂ) ∈ O)
    (hP1 : ∀ Ω : Set ℂ, IsOpen Ω → IsConnected Ω →
      (∀ i, ∀ z ∈ A i, z ∈ Ω → PlanarAt (A i) z {w | w.im = 0} ∨ PlanarAt (A i) z cross) →
      ∀ p q : ℂ, p ∈ Ω → q ∈ Ω → p ≠ q → (∀ i, p ∉ A i) → (∀ i, q ∉ A i) → p ∉ F → q ∉ F →
      ∃ Γ : Set ℂ, Jordan.IsArc Γ p q ∧ Γ ⊆ Ω ∧ Disjoint Γ F ∧
        ∀ i, (Γ ∩ A i).Finite ∧ ∀ z ∈ Γ ∩ A i, CrossesAt Γ (A i) z)
    (hJ : Jordan.IsJordanCurve J) (hJV : Jordan.cell J ⊆ V)
    (hJre : J ∩ {z | z.im = 0} = {(a : ℂ), (b : ℂ)})
    (hJseg : segment ℝ (a : ℂ) b ⊆ Jordan.cell J) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ Γ : Set ℂ, Jordan.IsArc Γ a b ∧ Γ ⊆ Jordan.inside J ∪ {(a : ℂ), (b : ℂ)} ∧
      (∃ r > 0, r ≤ r₀ ∧
        Γ ∩ ball (a : ℂ) r = {z | z.im = 0 ∧ a ≤ z.re} ∩ ball (a : ℂ) r ∧
        Γ ∩ ball (b : ℂ) r = {z | z.im = 0 ∧ z.re ≤ b} ∩ ball (b : ℂ) r) ∧
      (∀ i ∈ P, ∀ z ∈ Γ ∩ A i, CrossesAt Γ (A i) z) ∧
      (∀ i, ∀ z ∈ Γ ∩ A i, z ∉ O → CrossesAt Γ (A i) z) ∧ Γ ∩ F ⊆ O ∧
      ∃ s ∈ Γ ∩ Jordan.inside J, (∀ i, s ∉ A i) ∧ s ∉ F := by
  have hJo : IsOpen (Jordan.inside J) := hJ.isOpen_inside
  -- the open segment lies inside the curve
  have hin : ∀ x : ℝ, a < x → x < b → (x : ℂ) ∈ Jordan.inside J := by
    intro x hax hxb
    have hx : (x : ℂ) ∈ segment ℝ (a : ℂ) b := by
      rw [segment_ofReal_eq hab.le]
      exact ⟨Complex.ofReal_im x, by simpa using hax.le, by simpa using hxb.le⟩
    rcases hJseg hx with h | h
    · exact h
    · have hx' : (x : ℂ) ∈ ({(a : ℂ), (b : ℂ)} : Set ℂ) := hJre ▸ ⟨h, Complex.ofReal_im x⟩
      rcases hx' with h | h
      · exact absurd (Complex.ofReal_injective h) hax.ne'
      · exact absurd (Complex.ofReal_injective h) hxb.ne
  -- discs around the end points inside `O` that the members in `P` miss
  have hPc : IsClosed (⋃ i ∈ P, A i) := P.toFinite.isClosed_biUnion fun i _ => hA i
  have hOP : IsOpen (O \ ⋃ i ∈ P, A i) := hO.sdiff hPc
  obtain ⟨ρ₁, hρ₁, hρ₁a⟩ := Metric.isOpen_iff.1 hOP a ⟨haO, by simpa using haP⟩
  obtain ⟨ρ₂, hρ₂, hρ₂b⟩ := Metric.isOpen_iff.1 hOP b ⟨hbO, by simpa using hbP⟩
  obtain ⟨r₁, hr₁, hr₁ρ₁, hr₁ρ₂, hr₁r₀, hr₁ab⟩ :
      ∃ r₁ > 0, r₁ ≤ ρ₁ ∧ r₁ ≤ ρ₂ ∧ r₁ ≤ r₀ ∧ 2 * r₁ ≤ b - a := by
    refine ⟨min (min ρ₁ ρ₂) (min r₀ ((b - a) / 2)),
      lt_min (lt_min hρ₁ hρ₂) (lt_min hr₀ (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have h := (min_le_right (min ρ₁ ρ₂) (min r₀ ((b - a) / 2))).trans (min_le_right _ _)
    linarith
  have hballa : ball (a : ℂ) r₁ ⊆ O \ ⋃ i ∈ P, A i := (ball_subset_ball hr₁ρ₁).trans hρ₁a
  have hballb : ball (b : ℂ) r₁ ⊆ O \ ⋃ i ∈ P, A i := (ball_subset_ball hr₁ρ₂).trans hρ₂b
  -- a thin rectangle above the segment, inside the curve
  obtain ⟨η, hη, hηr, hηJ⟩ : ∃ η > 0, η ≤ r₁ / 4 ∧ ∀ z : ℂ, a + r₁ / 4 < z.re →
      z.re < b - r₁ / 4 → 0 ≤ z.im → z.im < η → z ∈ Jordan.inside J := by
    have hle : a + r₁ / 4 ≤ b - r₁ / 4 := by linarith
    have hKc : IsCompact (segment ℝ ((a + r₁ / 4 : ℝ) : ℂ) ((b - r₁ / 4 : ℝ) : ℂ)) := by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    have hKin : segment ℝ ((a + r₁ / 4 : ℝ) : ℂ) ((b - r₁ / 4 : ℝ) : ℂ) ⊆ Jordan.inside J := by
      rw [segment_ofReal_eq hle]
      rintro z ⟨hz0, hz1, hz2⟩
      have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz0])
      rw [hz]
      exact hin _ (by linarith) (by linarith)
    obtain ⟨η₀, hη₀, hη₀J⟩ := hKc.exists_thickening_subset_open hJo hKin
    refine ⟨min η₀ (r₁ / 4), lt_min hη₀ (by linarith), min_le_right _ _,
      fun z h1 h2 h3 h4 => hη₀J ?_⟩
    rw [mem_thickening_iff]
    refine ⟨(z.re : ℂ), ?_, ?_⟩
    · rw [segment_ofReal_eq hle]
      exact ⟨Complex.ofReal_im _, by simpa using h1.le, by simpa using h2.le⟩
    · have hz : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I :=
        Complex.ext (by simp) (by simp)
      rw [Complex.dist_eq, hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg h3]
      exact lt_of_lt_of_le h4 (min_le_left _ _)
  set Ω : Set ℂ := {z | a + r₁ / 4 < z.re ∧ z.re < b - r₁ / 4 ∧ 0 < z.im ∧ z.im < η} with hΩ
  have hΩo : IsOpen Ω := isOpen_setOf_re_im_pos _ _ _
  have hΩJ : Ω ⊆ Jordan.inside J := fun z hz => hηJ z hz.1 hz.2.1 hz.2.2.1.le hz.2.2.2
  have hΩV : Ω ⊆ V := hΩJ.trans ((Jordan.inside_subset_cell J).trans hJV)
  -- two points off all members, near the two ends
  obtain ⟨p, ⟨hp1, hp2, hp3, hp4⟩, hpA, hpF⟩ := exists_mem_forall_notMem_of_planarAt hA hloc hF
    (isOpen_setOf_re_im_pos (a + r₁ / 4) (a + 3 * r₁ / 4) η)
    (fun z hz => hΩV ⟨hz.1, by linarith [hz.2.1], hz.2.2.1, hz.2.2.2⟩)
    ⟨⟨a + r₁ / 2, η / 2⟩, show a + r₁ / 4 < a + r₁ / 2 ∧ a + r₁ / 2 < a + 3 * r₁ / 4 ∧
      0 < η / 2 ∧ η / 2 < η from ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  obtain ⟨q, ⟨hq1, hq2, hq3, hq4⟩, hqA, hqF⟩ := exists_mem_forall_notMem_of_planarAt hA hloc hF
    (isOpen_setOf_re_im_pos (b - 3 * r₁ / 4) (b - r₁ / 4) η)
    (fun z hz => hΩV ⟨by linarith [hz.1], hz.2.1, hz.2.2.1, hz.2.2.2⟩)
    ⟨⟨b - r₁ / 2, η / 2⟩, show b - 3 * r₁ / 4 < b - r₁ / 2 ∧ b - r₁ / 2 < b - r₁ / 4 ∧
      0 < η / 2 ∧ η / 2 < η from ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  have hpΩ : p ∈ Ω := ⟨hp1, by linarith, hp3, hp4⟩
  have hqΩ : q ∈ Ω := ⟨by linarith, hq2, hq3, hq4⟩
  have hpq : p ≠ q := fun h => by
    rw [h] at hp2
    linarith
  -- the transverse arc between them, in the rectangle
  obtain ⟨Γ₀, hΓ₀, hΓ₀Ω, hΓ₀F, hΓ₀A⟩ := hP1 Ω hΩo
    ⟨⟨p, hpΩ⟩, (convex_setOf_re_im_pos _ _ _).isPreconnected⟩
    (fun i z hz hzΩ => hloc i z hz (hΩV hzΩ)) p q hpΩ hqΩ hpq hpA hqA hpF hqF
  -- the slanted segments at the two ends, and the part of the arc between them
  have ha'im : ((a + r₁ / 2 : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
  have hb'im : ((b - r₁ / 2 : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
  have hsa : ∀ z ∈ segment ℝ ((a + r₁ / 2 : ℝ) : ℂ) p,
      a + r₁ / 4 < z.re ∧ z.re < a + 3 * r₁ / 4 ∧ 0 ≤ z.im ∧ z.im < η := fun z hz =>
    (convex_setOf_re_im_nonneg _ _ _).segment_subset
      (show a + r₁ / 4 < ((a + r₁ / 2 : ℝ) : ℂ).re ∧ ((a + r₁ / 2 : ℝ) : ℂ).re < a + 3 * r₁ / 4 ∧
        0 ≤ ((a + r₁ / 2 : ℝ) : ℂ).im ∧ ((a + r₁ / 2 : ℝ) : ℂ).im < η from by
          rw [ha'im, Complex.ofReal_re]
          exact ⟨by linarith, by linarith, le_rfl, hη⟩)
      (show _ ∧ _ ∧ _ ∧ _ from ⟨hp1, hp2, hp3.le, hp4⟩) hz
  have hsb : ∀ z ∈ segment ℝ ((b - r₁ / 2 : ℝ) : ℂ) q,
      b - 3 * r₁ / 4 < z.re ∧ z.re < b - r₁ / 4 ∧ 0 ≤ z.im ∧ z.im < η := fun z hz =>
    (convex_setOf_re_im_nonneg _ _ _).segment_subset
      (show b - 3 * r₁ / 4 < ((b - r₁ / 2 : ℝ) : ℂ).re ∧ ((b - r₁ / 2 : ℝ) : ℂ).re < b - r₁ / 4 ∧
        0 ≤ ((b - r₁ / 2 : ℝ) : ℂ).im ∧ ((b - r₁ / 2 : ℝ) : ℂ).im < η from by
          rw [hb'im, Complex.ofReal_re]
          exact ⟨by linarith, by linarith, le_rfl, hη⟩)
      (show _ ∧ _ ∧ _ ∧ _ from ⟨hq1, hq2, hq3.le, hq4⟩) hz
  have hF₁ : IsClosed (segment ℝ ((a + r₁ / 2 : ℝ) : ℂ) p) :=
    (Jordan.isArc_segment fun h => hp3.ne' (by rw [← h, ha'im])).isClosed
  have hF₂ : IsClosed (segment ℝ ((b - r₁ / 2 : ℝ) : ℂ) q) :=
    (Jordan.isArc_segment fun h => hq3.ne' (by rw [← h, hb'im])).isClosed
  have hdisj : Disjoint (segment ℝ ((a + r₁ / 2 : ℝ) : ℂ) p)
      (segment ℝ ((b - r₁ / 2 : ℝ) : ℂ) q) :=
    Set.disjoint_left.2 fun z hz hz' => by linarith [(hsa z hz).2.1, (hsb z hz').1]
  obtain ⟨A', c, d, hA'Γ₀, hA', hA'c, hA'd, hA'nhds⟩ := hΓ₀.exists_subarc_between hF₁ hF₂
    (right_mem_segment ℝ _ p) (right_mem_segment ℝ _ q) hdisj
  have hc : c ∈ A' ∩ segment ℝ ((a + r₁ / 2 : ℝ) : ℂ) p := hA'c ▸ mem_singleton c
  have hd : d ∈ A' ∩ segment ℝ ((b - r₁ / 2 : ℝ) : ℂ) q := hA'd ▸ mem_singleton d
  have hA'Ω : A' ⊆ Ω := hA'Γ₀.trans hΓ₀Ω
  have hac : segment ℝ ((a + r₁ / 2 : ℝ) : ℂ) c ⊆ segment ℝ ((a + r₁ / 2 : ℝ) : ℂ) p :=
    (convex_segment _ p).segment_subset (left_mem_segment ℝ _ p) hc.2
  have hbd : segment ℝ ((b - r₁ / 2 : ℝ) : ℂ) d ⊆ segment ℝ ((b - r₁ / 2 : ℝ) : ℂ) q :=
    (convex_segment _ q).segment_subset (left_mem_segment ℝ _ q) hd.2
  -- the pieces of the real axis
  have hSa : segment ℝ (a : ℂ) ((a + r₁ / 2 : ℝ) : ℂ) =
      {z | z.im = 0 ∧ a ≤ z.re ∧ z.re ≤ a + r₁ / 2} := segment_ofReal_eq (by linarith)
  have hSb : segment ℝ (b : ℂ) ((b - r₁ / 2 : ℝ) : ℂ) =
      {z | z.im = 0 ∧ b - r₁ / 2 ≤ z.re ∧ z.re ≤ b} := by
    rw [segment_symm]
    exact segment_ofReal_eq (by linarith)
  -- the hooks at the two ends
  have hGa : Jordan.IsArc (segment ℝ (a : ℂ) ((a + r₁ / 2 : ℝ) : ℂ) ∪
      segment ℝ ((a + r₁ / 2 : ℝ) : ℂ) c) a c :=
    isArc_segment_union_segment (Complex.ofReal_im a) ha'im
      (fun h => by
        have h' := Complex.ofReal_injective h
        linarith) (hA'Ω hc.1).2.2.1.ne'
  have hGb : Jordan.IsArc (segment ℝ (b : ℂ) ((b - r₁ / 2 : ℝ) : ℂ) ∪
      segment ℝ ((b - r₁ / 2 : ℝ) : ℂ) d) b d :=
    isArc_segment_union_segment (Complex.ofReal_im b) hb'im
      (fun h => by
        have h' := Complex.ofReal_injective h
        linarith) (hA'Ω hd.1).2.2.1.ne'
  have hGaball : segment ℝ (a : ℂ) ((a + r₁ / 2 : ℝ) : ℂ) ∪
      segment ℝ ((a + r₁ / 2 : ℝ) : ℂ) c ⊆ ball (a : ℂ) r₁ := by
    rintro z (hz | hz)
    · rw [hSa] at hz
      refine mem_ball_ofReal_of_abs_add_abs_lt ?_
      rw [hz.1, abs_zero, add_zero, abs_of_nonneg (by linarith [hz.2.1])]
      linarith [hz.2.2]
    · obtain ⟨h1, h2, h3, h4⟩ := hsa z (hac hz)
      refine mem_ball_ofReal_of_abs_add_abs_lt ?_
      rw [abs_of_nonneg (by linarith), abs_of_nonneg h3]
      linarith
  have hGbball : segment ℝ (b : ℂ) ((b - r₁ / 2 : ℝ) : ℂ) ∪
      segment ℝ ((b - r₁ / 2 : ℝ) : ℂ) d ⊆ ball (b : ℂ) r₁ := by
    rintro z (hz | hz)
    · rw [hSb] at hz
      refine mem_ball_ofReal_of_abs_add_abs_lt ?_
      rw [hz.1, abs_zero, add_zero, abs_of_nonpos (by linarith [hz.2.2])]
      linarith [hz.2.1]
    · obtain ⟨h1, h2, h3, h4⟩ := hsb z (hbd hz)
      refine mem_ball_ofReal_of_abs_add_abs_lt ?_
      rw [abs_of_nonpos (by linarith), abs_of_nonneg h3]
      linarith
  -- the crosscut is an arc
  have hGaA' : (segment ℝ (a : ℂ) ((a + r₁ / 2 : ℝ) : ℂ) ∪
      segment ℝ ((a + r₁ / 2 : ℝ) : ℂ) c) ∩ A' = {c} := by
    ext z
    constructor
    · rintro ⟨hz | hz, hzA'⟩
      · rw [hSa] at hz
        exact absurd hz.1 (hA'Ω hzA').2.2.1.ne'
      · exact hA'c ▸ ⟨hzA', hac hz⟩
    · rintro rfl
      exact ⟨Or.inr (right_mem_segment ℝ _ _), hc.1⟩
  have hG₂ := hGa.union hA' hGaA'
  have hG₂Gb : (segment ℝ (a : ℂ) ((a + r₁ / 2 : ℝ) : ℂ) ∪
      segment ℝ ((a + r₁ / 2 : ℝ) : ℂ) c ∪ A') ∩ (segment ℝ (b : ℂ) ((b - r₁ / 2 : ℝ) : ℂ) ∪
      segment ℝ ((b - r₁ / 2 : ℝ) : ℂ) d) = {d} := by
    ext z
    constructor
    · rintro ⟨hz | hz, hz'⟩
      · have h1 := abs_re_sub_lt_of_mem_ball_ofReal (hGaball hz)
        have h2 := abs_re_sub_lt_of_mem_ball_ofReal (hGbball hz')
        rw [abs_lt] at h1 h2
        linarith
      · rcases hz' with hz' | hz'
        · rw [hSb] at hz'
          exact absurd hz'.1 (hA'Ω hz).2.2.1.ne'
        · exact hA'd ▸ ⟨hz, hbd hz'⟩
    · rintro rfl
      exact ⟨Or.inr hd.1, Or.inr (right_mem_segment ℝ _ _)⟩
  have hΓ := hG₂.union hGb.symm hG₂Gb
  have hcl : IsClosed (segment ℝ (a : ℂ) ((a + r₁ / 2 : ℝ) : ℂ) ∪
      segment ℝ ((a + r₁ / 2 : ℝ) : ℂ) c ∪ (segment ℝ (b : ℂ) ((b - r₁ / 2 : ℝ) : ℂ) ∪
      segment ℝ ((b - r₁ / 2 : ℝ) : ℂ) d)) := hGa.isClosed.union hGb.isClosed
  -- away from the two discs the crosscut is the transverse arc
  have hcross : ∀ i, ∀ z ∈ (segment ℝ (a : ℂ) ((a + r₁ / 2 : ℝ) : ℂ) ∪
      segment ℝ ((a + r₁ / 2 : ℝ) : ℂ) c ∪ A' ∪ (segment ℝ (b : ℂ) ((b - r₁ / 2 : ℝ) : ℂ) ∪
      segment ℝ ((b - r₁ / 2 : ℝ) : ℂ) d)) ∩ A i, z ∉ ball (a : ℂ) r₁ → z ∉ ball (b : ℂ) r₁ →
      CrossesAt (segment ℝ (a : ℂ) ((a + r₁ / 2 : ℝ) : ℂ) ∪
        segment ℝ ((a + r₁ / 2 : ℝ) : ℂ) c ∪ A' ∪ (segment ℝ (b : ℂ) ((b - r₁ / 2 : ℝ) : ℂ) ∪
        segment ℝ ((b - r₁ / 2 : ℝ) : ℂ) d)) (A i) z := by
    rintro i z ⟨hzΓ, hzA⟩ hza hzb
    have hzA' : z ∈ A' := by
      rcases hzΓ with (hz | hz) | hz
      · exact absurd (hGaball hz) hza
      · exact hz
      · exact absurd (hGbball hz) hzb
    have hzc : z ≠ c := fun h => hza (hGaball (Or.inr (h ▸ right_mem_segment ℝ _ _)))
    have hzd : z ≠ d := fun h => hzb (hGbball (Or.inr (h ▸ right_mem_segment ℝ _ _)))
    obtain ⟨U₀, hU₀, hzU₀, hU₀A'⟩ := hA'nhds z hzA' hzc hzd
    refine ((hΓ₀A i).2 z ⟨hA'Γ₀ hzA', hzA⟩).of_inter_eq (hU₀.sdiff hcl)
      ⟨hzU₀, fun h => h.elim (fun h => hza (hGaball h)) fun h => hzb (hGbball h)⟩ ?_ rfl
    ext w
    constructor
    · rintro ⟨hw, hwU⟩
      exact ⟨Or.inl (Or.inr (hU₀A' ⟨hw, hwU.1⟩)), hwU⟩
    · rintro ⟨(hw | hw) | hw, hwU⟩
      · exact absurd (Or.inl hw) hwU.2
      · exact ⟨hA'Γ₀ hw, hwU⟩
      · exact absurd (Or.inr hw) hwU.2
  refine ⟨_, hΓ, ?_, ⟨r₁ / 4, by linarith, by linarith, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro z (((hz | hz) | hz) | (hz | hz))
    · rw [hSa] at hz
      have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz.1])
      rcases hz.2.1.eq_or_lt with h | h
      · exact Or.inr (Or.inl (by rw [hz', ← h]))
      · rw [hz']
        exact Or.inl (hin _ h (by linarith [hz.2.2]))
    · obtain ⟨h1, h2, h3, h4⟩ := hsa z (hac hz)
      exact Or.inl (hηJ z h1 (by linarith) h3 h4)
    · exact Or.inl (hΩJ (hA'Ω hz))
    · rw [hSb] at hz
      have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz.1])
      rcases hz.2.2.eq_or_lt with h | h
      · exact Or.inr (Or.inr (by rw [hz', h]; rfl))
      · rw [hz']
        exact Or.inl (hin _ (by linarith [hz.2.1]) h)
    · obtain ⟨h1, h2, h3, h4⟩ := hsb z (hbd hz)
      exact Or.inl (hηJ z (by linarith) h2 h3 h4)
  · ext z
    constructor
    · rintro ⟨hz, hzb⟩
      have h := abs_re_sub_lt_of_mem_ball_ofReal hzb
      rw [abs_lt] at h
      refine ⟨?_, hzb⟩
      rcases hz with ((hz | hz) | hz) | (hz | hz)
      · rw [hSa] at hz
        exact ⟨hz.1, hz.2.1⟩
      · linarith [(hsa z (hac hz)).1]
      · linarith [(hA'Ω hz).1]
      · rw [hSb] at hz
        linarith [hz.2.1]
      · linarith [(hsb z (hbd hz)).1]
    · rintro ⟨⟨hz0, hz1⟩, hzb⟩
      have h := abs_re_sub_lt_of_mem_ball_ofReal hzb
      rw [abs_lt] at h
      refine ⟨Or.inl (Or.inl (Or.inl ?_)), hzb⟩
      rw [hSa]
      exact ⟨hz0, hz1, by linarith⟩
  · ext z
    constructor
    · rintro ⟨hz, hzb⟩
      have h := abs_re_sub_lt_of_mem_ball_ofReal hzb
      rw [abs_lt] at h
      refine ⟨?_, hzb⟩
      rcases hz with ((hz | hz) | hz) | (hz | hz)
      · rw [hSa] at hz
        linarith [hz.2.2]
      · linarith [(hsa z (hac hz)).2.1]
      · linarith [(hA'Ω hz).2.1]
      · rw [hSb] at hz
        exact ⟨hz.1, hz.2.2⟩
      · linarith [(hsb z (hbd hz)).2.1]
    · rintro ⟨⟨hz0, hz1⟩, hzb⟩
      have h := abs_re_sub_lt_of_mem_ball_ofReal hzb
      rw [abs_lt] at h
      refine ⟨Or.inr (Or.inl ?_), hzb⟩
      rw [hSb]
      exact ⟨hz0, by linarith, hz1⟩
  · intro i hi z hz
    exact hcross i z hz (fun h => (hballa h).2 (mem_iUnion₂.2 ⟨i, hi, hz.2⟩))
      fun h => (hballb h).2 (mem_iUnion₂.2 ⟨i, hi, hz.2⟩)
  · intro i z hz hzO
    exact hcross i z hz (fun h => hzO (hballa h).1) fun h => hzO (hballb h).1
  · rintro z ⟨(hz | hz) | hz, hzF⟩
    · exact (hballa (hGaball hz)).1
    · exact absurd hzF (Set.disjoint_left.1 hΓ₀F (hA'Γ₀ hz))
    · exact (hballb (hGbball hz)).1
  · have hfin : (A' ∩ ⋃ i, A i).Finite := by
      refine (Set.finite_iUnion fun i => (hΓ₀A i).1).subset ?_
      rintro z ⟨hz, hzA⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hzA
      exact mem_iUnion.2 ⟨i, hA'Γ₀ hz, hi⟩
    obtain ⟨s, hsA', hsA⟩ := (hA'.infinite.sdiff hfin).nonempty
    exact ⟨s, ⟨Or.inl (Or.inr hsA'), hΩJ (hA'Ω hsA')⟩,
      fun i hi => hsA ⟨hsA', mem_iUnion.2 ⟨i, hi⟩⟩,
      fun hsF => Set.disjoint_left.1 hΓ₀F (hA'Γ₀ hsA') hsF⟩

/-- **The planar swap**, with the transverse arc of a finite family and the good circle as
hypotheses.  Let the members `A i`, `i ∈ P`, miss the end points of the segment `[a, b]` of the
real axis, and let `O` be an open set around the two end points.  Then there are a Jordan curve
`J` around the segment which meets the real axis in `a` and `b` only, is a vertical segment near
each of them and meets each member in `P` only in finitely many crossings, and a crosscut `Γ` of
`J` from `a` to `b` which agrees with the real axis near `a` and `b`, crosses every member in
`P` wherever it meets it, crosses every member wherever it meets it outside `O`, misses the
finite set `F` outside `O`, and has a point inside `J` off all members and off `F`.

The hypothesis `hP1` is the transverse arc for the family `A`, and `hP2` is the good circle for
the members in `P`. -/
theorem exists_isJordanCurve_isArc_transverse_family_of {ι : Type*} [Finite ι] {A : ι → Set ℂ}
    {P : Set ι} {V F O : Set ℂ} (hA : ∀ i, IsClosed (A i))
    (hloc : ∀ i, ∀ z ∈ A i, z ∈ V → PlanarAt (A i) z {w | w.im = 0} ∨ PlanarAt (A i) z cross)
    (hF : F.Finite) {a b : ℝ} (hab : a < b)
    (haP : ∀ i ∈ P, (a : ℂ) ∉ A i) (hbP : ∀ i ∈ P, (b : ℂ) ∉ A i)
    (hO : IsOpen O) (haO : (a : ℂ) ∈ O) (hbO : (b : ℂ) ∈ O)
    (hP1 : ∀ Ω : Set ℂ, IsOpen Ω → IsConnected Ω →
      (∀ i, ∀ z ∈ A i, z ∈ Ω → PlanarAt (A i) z {w | w.im = 0} ∨ PlanarAt (A i) z cross) →
      ∀ p q : ℂ, p ∈ Ω → q ∈ Ω → p ≠ q → (∀ i, p ∉ A i) → (∀ i, q ∉ A i) → p ∉ F → q ∉ F →
      ∃ Γ : Set ℂ, Jordan.IsArc Γ p q ∧ Γ ⊆ Ω ∧ Disjoint Γ F ∧
        ∀ i, (Γ ∩ A i).Finite ∧ ∀ z ∈ Γ ∩ A i, CrossesAt Γ (A i) z)
    (hP2 : ∃ J : Set ℂ, Jordan.IsJordanCurve J ∧ Jordan.cell J ⊆ V ∧
      J ∩ {z | z.im = 0} = {(a : ℂ), (b : ℂ)} ∧ segment ℝ (a : ℂ) b ⊆ Jordan.cell J ∧
      (∃ r > 0, J ∩ ball (a : ℂ) r = {z | z.re = a} ∩ ball (a : ℂ) r ∧
        J ∩ ball (b : ℂ) r = {z | z.re = b} ∩ ball (b : ℂ) r) ∧
      ∀ i : P, (J ∩ A i).Finite ∧ ∀ z ∈ J ∩ A i, CrossesAt J (A i) z) :
    ∃ J Γ : Set ℂ, Jordan.IsJordanCurve J ∧ Jordan.cell J ⊆ V ∧
      J ∩ {z | z.im = 0} = {(a : ℂ), (b : ℂ)} ∧ segment ℝ (a : ℂ) b ⊆ Jordan.cell J ∧
      Jordan.IsArc Γ a b ∧ Γ ⊆ Jordan.inside J ∪ {(a : ℂ), (b : ℂ)} ∧
      (∃ r > 0, J ∩ ball (a : ℂ) r = {z | z.re = a} ∩ ball (a : ℂ) r ∧
        J ∩ ball (b : ℂ) r = {z | z.re = b} ∩ ball (b : ℂ) r ∧
        Γ ∩ ball (a : ℂ) r = {z | z.im = 0 ∧ a ≤ z.re} ∩ ball (a : ℂ) r ∧
        Γ ∩ ball (b : ℂ) r = {z | z.im = 0 ∧ z.re ≤ b} ∩ ball (b : ℂ) r) ∧
      (∀ i ∈ P, (J ∩ A i).Finite ∧ ∀ z ∈ J ∩ A i, CrossesAt J (A i) z) ∧
      (∀ i ∈ P, ∀ z ∈ Γ ∩ A i, CrossesAt Γ (A i) z) ∧
      (∀ i, ∀ z ∈ Γ ∩ A i, z ∉ O → CrossesAt Γ (A i) z) ∧ Γ ∩ F ⊆ O ∧
      ∃ s ∈ Γ ∩ Jordan.inside J, (∀ i, s ∉ A i) ∧ s ∉ F := by
  obtain ⟨J, hJ, hJV, hJre, hJseg, ⟨r₀, hr₀, hJa, hJb⟩, hJP⟩ := hP2
  obtain ⟨Γ, hΓ, hΓJ, ⟨r, hr, hrr₀, hΓa, hΓb⟩, hΓP, hΓO, hΓF, hs⟩ :=
    exists_isArc_transverse_family_of_isJordanCurve hA hloc hF hab haP hbP hO haO hbO hP1 hJ hJV
      hJre hJseg hr₀
  have key : ∀ {S T : Set ℂ} {x : ℂ}, S ∩ ball x r₀ = T ∩ ball x r₀ →
      S ∩ ball x r = T ∩ ball x r := by
    intro S T x h
    have hsub : ball x r ⊆ ball x r₀ := ball_subset_ball hrr₀
    ext z
    have hz := Set.ext_iff.1 h z
    exact ⟨fun hz' => ⟨(hz.1 ⟨hz'.1, hsub hz'.2⟩).1, hz'.2⟩,
      fun hz' => ⟨(hz.2 ⟨hz'.1, hsub hz'.2⟩).1, hz'.2⟩⟩
  exact ⟨J, Γ, hJ, hJV, hJre, hJseg, hΓ, hΓJ, ⟨r, hr, key hJa, key hJb, hΓa, hΓb⟩,
    fun i hi => hJP ⟨i, hi⟩, hΓP, hΓO, hΓF, hs⟩

/-- **The planar swap.**  Let `A i` be finitely many closed subsets of the plane, each locally a
line or a cross at its points in the open set `V`, which contains the segment `[a, b]` of the
real axis; let the members `A i`, `i ∈ P`, miss `a` and `b`, and let `O` be an open set around
`a` and `b`.  Then there are a Jordan curve `J` whose closed domain lies in `V` and contains the
segment, which meets the real axis in `a` and `b` only, is a vertical segment near each of them
and meets each member in `P` only in finitely many crossings, and a crosscut `Γ` of `J` from `a`
to `b` which agrees with the real axis near `a` and `b`, crosses every member in `P` wherever it
meets it, crosses every member wherever it meets it outside `O`, misses the finite set `F`
outside `O`, and has a point inside `J` off all members and off `F`. -/
theorem exists_isJordanCurve_isArc_transverse_family {ι : Type*} [Finite ι] {A : ι → Set ℂ}
    {P : Set ι} {V F O : Set ℂ} (hV : IsOpen V) (hA : ∀ i, IsClosed (A i))
    (hloc : ∀ i, ∀ z ∈ A i, z ∈ V → PlanarAt (A i) z {w | w.im = 0} ∨ PlanarAt (A i) z cross)
    (hF : F.Finite) {a b : ℝ} (hab : a < b) (hseg : segment ℝ (a : ℂ) b ⊆ V)
    (haP : ∀ i ∈ P, (a : ℂ) ∉ A i) (hbP : ∀ i ∈ P, (b : ℂ) ∉ A i)
    (hO : IsOpen O) (haO : (a : ℂ) ∈ O) (hbO : (b : ℂ) ∈ O) :
    ∃ J Γ : Set ℂ, Jordan.IsJordanCurve J ∧ Jordan.cell J ⊆ V ∧
      J ∩ {z | z.im = 0} = {(a : ℂ), (b : ℂ)} ∧ segment ℝ (a : ℂ) b ⊆ Jordan.cell J ∧
      Jordan.IsArc Γ a b ∧ Γ ⊆ Jordan.inside J ∪ {(a : ℂ), (b : ℂ)} ∧
      (∃ r > 0, J ∩ ball (a : ℂ) r = {z | z.re = a} ∩ ball (a : ℂ) r ∧
        J ∩ ball (b : ℂ) r = {z | z.re = b} ∩ ball (b : ℂ) r ∧
        Γ ∩ ball (a : ℂ) r = {z | z.im = 0 ∧ a ≤ z.re} ∩ ball (a : ℂ) r ∧
        Γ ∩ ball (b : ℂ) r = {z | z.im = 0 ∧ z.re ≤ b} ∩ ball (b : ℂ) r) ∧
      (∀ i ∈ P, (J ∩ A i).Finite ∧ ∀ z ∈ J ∩ A i, CrossesAt J (A i) z) ∧
      (∀ i ∈ P, ∀ z ∈ Γ ∩ A i, CrossesAt Γ (A i) z) ∧
      (∀ i, ∀ z ∈ Γ ∩ A i, z ∉ O → CrossesAt Γ (A i) z) ∧ Γ ∩ F ⊆ O ∧
      ∃ s ∈ Γ ∩ Jordan.inside J, (∀ i, s ∉ A i) ∧ s ∉ F :=
  exists_isJordanCurve_isArc_transverse_family_of hA hloc hF hab haP hbP hO haO hbO
    (fun _ hΩ hΩc hloc' _ _ hp hq hpq hpA hqA hpF hqF =>
      exists_isArc_transverse_family hΩ hΩc hA hloc' hF hp hq hpq hpA hqA hpF hqF)
    (exists_isJordanCurve_transverse_family (A := fun i : P => A i) hV (fun i => hA i)
      (fun i => hloc i) hab hseg (fun i => haP i i.2) (fun i => hbP i i.2))

end MarkedSurface
