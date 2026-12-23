/-
An annulus of the torus around the loop `Circle × {1}`, and arcs across a gap of it.
-/
import Canon.MarkedSurface.LoopBracelet
import Canon.Lemmas.MarkedSurface.TorusDiagonals
import Canon.Lemmas.MarkedSurface.Parallel.Fan
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts

/-!
# An annulus of the torus and arcs across a gap

On the torus `Circle × Circle` a point `p` has the angles `x = arg p.1` and `y = arg p.2` in
`(-π, π]`.  The map `torusWideAnnulus` sends `(a, t)` to the point with first coordinate `a` and
`y = 3 t`; on `Circle × [-1, 1]` it parametrises the annulus `|y| ≤ 3` around the loop
`Circle × {1}`.  Over the arc `|x| ≤ 2` of the first circle, the graph of a function `f` is the
arc `torusArc f`, run through from `x = -2` to `x = 2`.

The two parallel loops `torusDoubleParallel` and the loop `torusDouble` that runs twice around
are both made of the two strands `|x| ≥ 2`, `|y| = 2`, at the heights `-2/3` and `2/3` of the
annulus, and of two such arcs: the graphs of `-max |x| 1` and `max |x| 1`, which are disjoint,
for the first, and the two diagonals, which cross once, for the second.

## Main results

* `MarkedSurface.isAnnularNeighbourhood_torusWideAnnulus`: the parametrisation of the annulus.
* `MarkedSurface.torusArc_ends`, `MarkedSurface.torusArc_mem_gap`: an arc across the gap.
* `MarkedSurface.exists_arcs_torusDoubleParallel`, `MarkedSurface.exists_arcs_torusDouble`: the
  two diagrams as strands joined by arcs.
* `MarkedSurface.torusGraph_tall_eq`, `MarkedSurface.torusGraph_tall_not_subset`: a strand
  closed up by an arc that leaves the annulus.
-/

open Set Topology

namespace MarkedSurface

/-! ### The annulus -/

/-- The parametrisation of the annulus `|y| ≤ 3` of the torus: the point `(a, t)` is sent to the
point with first coordinate `a` whose second coordinate has the angle `3 t`. -/
noncomputable def torusWideAnnulus (q : Circle × ℝ) : Circle × Circle :=
  (q.1, Circle.exp (3 * q.2))

/-- The angle of the second coordinate of a point of the annulus. -/
theorem arg_torusWideAnnulus_snd {q : Circle × ℝ} (hq : q.2 ∈ Icc (-1 : ℝ) 1) :
    ((torusWideAnnulus q).2 : ℂ).arg = 3 * q.2 := by
  have := Real.pi_gt_three
  exact Circle.arg_exp (by linarith [hq.1]) (by linarith [hq.2])

/-- Every point of the torus is the image of the point with the same first coordinate at the
height one third of the angle of its second coordinate. -/
theorem torusWideAnnulus_arg_div (p : Circle × Circle) :
    torusWideAnnulus (p.1, (p.2 : ℂ).arg / 3) = p := by
  refine Prod.ext rfl ?_
  change Circle.exp (3 * ((p.2 : ℂ).arg / 3)) = p.2
  rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), Circle.exp_arg]

/-- The image of a part of the closed annulus, in terms of the angle of the second coordinate. -/
theorem mem_image_torusWideAnnulus_iff {A : Set (Circle × ℝ)}
    (hA : A ⊆ univ ×ˢ Icc (-1 : ℝ) 1) {p : Circle × Circle} :
    p ∈ torusWideAnnulus '' A ↔ (p.1, (p.2 : ℂ).arg / 3) ∈ A := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h : ((torusWideAnnulus q).1, ((torusWideAnnulus q).2 : ℂ).arg / 3) = q := by
      rw [arg_torusWideAnnulus_snd (hA hq).2]
      exact Prod.ext rfl (mul_div_cancel_left₀ _ (by norm_num))
    rwa [h]
  · exact fun h => ⟨_, h, torusWideAnnulus_arg_div p⟩

/-- The closed annulus `Circle × [-1, 1]` is embedded in the torus. -/
theorem isEmbedding_torusWideAnnulus :
    IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict torusWideAnnulus) := by
  have hcomp : CompactSpace ↥((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
  have hcont : Continuous torusWideAnnulus := by
    unfold torusWideAnnulus
    fun_prop
  refine (Continuous.isClosedEmbedding (hcont.comp continuous_subtype_val) ?_).isEmbedding
  rintro ⟨q, hq⟩ ⟨q', hq'⟩ h
  have h' : torusWideAnnulus q = torusWideAnnulus q' := h
  have h1 : (torusWideAnnulus q).1 = (torusWideAnnulus q').1 := by rw [h']
  have h2 : ((torusWideAnnulus q).2 : ℂ).arg = ((torusWideAnnulus q').2 : ℂ).arg := by rw [h']
  rw [arg_torusWideAnnulus_snd hq.2, arg_torusWideAnnulus_snd hq'.2] at h2
  exact Subtype.ext (Prod.ext h1 (by linarith))

/-- The image of the open annulus `Circle × (-1, 1)` is the open set `|y| < 3`. -/
theorem isOpen_image_torusWideAnnulus :
    IsOpen (torusWideAnnulus '' univ ×ˢ Ioo (-1 : ℝ) 1) := by
  have h : torusWideAnnulus '' univ ×ˢ Ioo (-1 : ℝ) 1 =
      {p : Circle × Circle | |(p.2 : ℂ).arg| < 3} := by
    ext p
    refine (mem_image_torusWideAnnulus_iff
      (prod_mono_right Ioo_subset_Icc_self)).trans ?_
    change (p.1, (p.2 : ℂ).arg / 3) ∈ univ ×ˢ Ioo (-1 : ℝ) 1 ↔ |(p.2 : ℂ).arg| < 3
    rw [mem_prod, abs_lt, mem_Ioo]
    constructor
    · rintro ⟨-, h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact ⟨mem_univ _, by linarith, by linarith⟩
  rw [h]
  exact isOpen_lt (continuous_abs_arg.comp continuous_snd) continuous_const

/-- The core of the annulus is the loop `Circle × {1}`. -/
theorem image_torusWideAnnulus_core :
    torusWideAnnulus '' univ ×ˢ {0} = {p : Circle × Circle | p.2 = 1} := by
  ext p
  have hsub : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ univ ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono_right (by simp)
  refine (mem_image_torusWideAnnulus_iff hsub).trans ?_
  change (p.1, (p.2 : ℂ).arg / 3) ∈ univ ×ˢ ({0} : Set ℝ) ↔ p.2 = 1
  rw [mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    have h0 : (p.2 : ℂ).arg = 0 := by
      have h' : (p.2 : ℂ).arg / 3 = 0 := h
      linarith
    rw [← Circle.exp_arg p.2, h0, Circle.exp_zero]
  · intro h
    refine ⟨mem_univ _, ?_⟩
    change (p.2 : ℂ).arg / 3 = 0
    rw [h]
    simp

/-- The annulus `|y| ≤ 3` of the torus is an annular neighbourhood of the loop `Circle × {1}`. -/
theorem isAnnularNeighbourhood_torusWideAnnulus :
    IsAnnularNeighbourhood (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
      torusWideAnnulus :=
  ⟨isEmbedding_torusWideAnnulus, isOpen_image_torusWideAnnulus, disjoint_empty _,
    image_torusWideAnnulus_core⟩

/-- The heights `-2/3 < 2/3` of two strands lie strictly between `-1` and `1`. -/
theorem strictMono_torusHeights :
    StrictMono ![(-2 / 3 : ℝ), 2 / 3] ∧ ∀ j, ![(-2 / 3 : ℝ), 2 / 3] j ∈ Ioo (-1 : ℝ) 1 := by
  constructor
  · rw [Fin.strictMono_iff_lt_succ, Fin.forall_fin_one]
    norm_num
  · rw [Fin.forall_fin_two]
    constructor <;> constructor <;> norm_num

/-! ### Arcs over the gap -/

/-- The arc of the torus that is the graph of `f` over the arc `|x| ≤ 2` of the first circle,
run through from `x = -2` to `x = 2`. -/
noncomputable def torusArc (f : ℝ → ℝ) (s : unitInterval) : Circle × Circle :=
  (Circle.exp (4 * (s : ℝ) - 2), Circle.exp (f (4 * (s : ℝ) - 2)))

/-- The angle of the first coordinate along the arc. -/
theorem arg_torusArc_fst (f : ℝ → ℝ) (s : unitInterval) :
    ((torusArc f s).1 : ℂ).arg = 4 * (s : ℝ) - 2 := by
  have := Real.pi_gt_three
  exact Circle.arg_exp (by linarith [s.2.1]) (by linarith [s.2.2])

/-- The arc is the graph of `f` over the arc `|x| ≤ 2`. -/
theorem mem_range_torusArc_iff {f : ℝ → ℝ} {p : Circle × Circle} :
    p ∈ range (torusArc f) ↔ |(p.1 : ℂ).arg| ≤ 2 ∧ p.2 = Circle.exp (f (p.1 : ℂ).arg) := by
  constructor
  · rintro ⟨s, rfl⟩
    rw [arg_torusArc_fst]
    exact ⟨abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [abs_le] at h1
    refine ⟨⟨((p.1 : ℂ).arg + 2) / 4, by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩
    have h3 : 4 * (((p.1 : ℂ).arg + 2) / 4) - 2 = (p.1 : ℂ).arg := by ring
    refine Prod.ext ?_ ?_
    · change Circle.exp (4 * (((p.1 : ℂ).arg + 2) / 4) - 2) = p.1
      rw [h3, Circle.exp_arg]
    · change Circle.exp (f (4 * (((p.1 : ℂ).arg + 2) / 4) - 2)) = p.2
      rw [h3, h2]

/-- An arc across the gap: the graph of a continuous function `f` with `f (-2) = 3 u` and
`f 2 = 3 v` is a continuous injective path from the point of the annulus at the height `u` over
the angle `-2` to the point at the height `v` over the angle `2`, and it meets the part of the
annulus over the angles of absolute value at least `2` only at its two end points. -/
theorem torusArc_ends {f : ℝ → ℝ} (hf : Continuous f) {u v : ℝ} (hu : f (-2) = 3 * u)
    (hv : f 2 = 3 * v) (T : Set ℝ) :
    Continuous (torusArc f) ∧ Function.Injective (torusArc f) ∧
      torusArc f 0 = torusWideAnnulus (Circle.exp (-2), u) ∧
      torusArc f 1 = torusWideAnnulus (Circle.exp 2, v) ∧
      ∀ s, torusArc f s ∈ torusWideAnnulus '' {q | 2 ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ T} →
        s = 0 ∨ s = 1 := by
  have h1 : Continuous fun s : unitInterval => 4 * (s : ℝ) - 2 := by fun_prop
  refine ⟨(Circle.exp.continuous.comp h1).prodMk (Circle.exp.continuous.comp (hf.comp h1)),
    fun s s' h => ?_, ?_, ?_, ?_⟩
  · have h2 : ((torusArc f s).1 : ℂ).arg = ((torusArc f s').1 : ℂ).arg := by rw [h]
    rw [arg_torusArc_fst, arg_torusArc_fst] at h2
    exact Subtype.ext (by linarith)
  · change (Circle.exp (4 * ((0 : unitInterval) : ℝ) - 2),
      Circle.exp (f (4 * ((0 : unitInterval) : ℝ) - 2))) = (Circle.exp (-2), Circle.exp (3 * u))
    norm_num [hu]
  · change (Circle.exp (4 * ((1 : unitInterval) : ℝ) - 2),
      Circle.exp (f (4 * ((1 : unitInterval) : ℝ) - 2))) = (Circle.exp 2, Circle.exp (3 * v))
    norm_num [hv]
  · rintro s ⟨q, ⟨hq, -⟩, hqs⟩
    have h2 : (q.1 : ℂ).arg = 4 * (s : ℝ) - 2 := by
      rw [← arg_torusArc_fst f s, ← hqs]
      rfl
    rw [h2] at hq
    rcases le_abs'.1 hq with h | h
    · exact Or.inl (Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1]))
    · exact Or.inr (Subtype.ext (show (s : ℝ) = 1 by linarith [s.2.2]))

/-- An arc across the gap whose function is bounded by `3` stays in the part of the closed
annulus over the angles of absolute value at most `2`. -/
theorem torusArc_mem_gap {f : ℝ → ℝ} (hb : ∀ x, |x| ≤ 2 → |f x| ≤ 3) (s : unitInterval) :
    torusArc f s ∈ torusWideAnnulus '' {q | |(q.1 : ℂ).arg| ≤ 2 ∧ q.2 ∈ Icc (-1 : ℝ) 1} := by
  have hs : |4 * (s : ℝ) - 2| ≤ 2 := abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  have hfs := abs_le.1 (hb _ hs)
  refine ⟨(Circle.exp (4 * (s : ℝ) - 2), f (4 * (s : ℝ) - 2) / 3), ⟨?_, ?_, ?_⟩, ?_⟩
  · change |((torusArc f s).1 : ℂ).arg| ≤ 2
    rwa [arg_torusArc_fst]
  · change -1 ≤ f (4 * (s : ℝ) - 2) / 3
    linarith [hfs.1]
  · change f (4 * (s : ℝ) - 2) / 3 ≤ 1
    linarith [hfs.2]
  · refine Prod.ext rfl ?_
    change Circle.exp (3 * (f (4 * (s : ℝ) - 2) / 3)) = Circle.exp (f (4 * (s : ℝ) - 2))
    rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]

/-! ### Two strands joined by two arcs -/

/-- The two strands at the heights `-2/3` and `2/3` of the annulus, over the angles of absolute
value at least `2`: the points with `|x| ≥ 2` and `|y| = 2`. -/
theorem mem_image_torusWideAnnulus_strands_iff {p : Circle × Circle} :
    p ∈ torusWideAnnulus '' {q | 2 ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range ![(-2 / 3 : ℝ), 2 / 3]} ↔
      2 ≤ |(p.1 : ℂ).arg| ∧ |(p.2 : ℂ).arg| = 2 := by
  have hsub : {q : Circle × ℝ | 2 ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range ![(-2 / 3 : ℝ), 2 / 3]} ⊆
      univ ×ˢ Icc (-1 : ℝ) 1 := by
    rintro q ⟨-, i, hi⟩
    refine ⟨mem_univ _, ?_⟩
    rw [← hi]
    fin_cases i <;> constructor <;> norm_num
  refine (mem_image_torusWideAnnulus_iff hsub).trans ?_
  change 2 ≤ |(p.1 : ℂ).arg| ∧ (p.2 : ℂ).arg / 3 ∈ range ![(-2 / 3 : ℝ), 2 / 3] ↔ _
  rw [mem_range, Fin.exists_fin_two, abs_eq (by norm_num : (0 : ℝ) ≤ 2)]
  refine and_congr_right fun _ => ?_
  change -2 / 3 = (p.2 : ℂ).arg / 3 ∨ 2 / 3 = (p.2 : ℂ).arg / 3 ↔ _
  constructor
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-- A point of the circle has angle `m` or `-m`, for `0 ≤ m ≤ 2`, exactly if it is `exp (-i m)`
or `exp (i m)`. -/
theorem abs_arg_eq_iff_of_le_two {b : Circle} {m : ℝ} (h0 : 0 ≤ m) (h2 : m ≤ 2) :
    |(b : ℂ).arg| = m ↔ b = Circle.exp (-m) ∨ b = Circle.exp m :=
  (abs_arg_eq_iff h0 (by linarith [Real.pi_gt_three])).trans or_comm

/-- The two parallel loops of the torus are a curve diagram. -/
theorem isCurveDiagram_torusDoubleParallel :
    IsCurveDiagram (∅ : Set (Circle × Circle)) torusDoubleParallel := by
  rw [torusDoubleParallel_eq]
  refine (isCurveDiagram_torusGraph continuous_clampAngle).union_of_inter_subset
    (isCurveDiagram_torusGraph continuous_clampAngle.neg) ?_
  rw [disjoint_torusGraph_clampAngle.inter_eq]

/-- **The two parallel loops as a band diagram of the identity.**  The two parallel loops of the
torus are the two strands together with two disjoint arcs across the gap, the graphs of
`-max |x| 1` and of `max |x| 1`, each of which joins the two ends of one strand. -/
theorem exists_arcs_torusDoubleParallel :
    ∃ γ : Fin 2 → unitInterval → Circle × Circle,
      (∀ j, Continuous (γ j) ∧ Function.Injective (γ j) ∧
        γ j 0 = torusWideAnnulus (Circle.exp (-2), ![(-2 / 3 : ℝ), 2 / 3] j) ∧
        γ j 1 = torusWideAnnulus (Circle.exp 2, ![(-2 / 3 : ℝ), 2 / 3] j) ∧
        (∀ s, γ j s ∈
          torusWideAnnulus '' {q | |(q.1 : ℂ).arg| ≤ 2 ∧ q.2 ∈ Icc (-1 : ℝ) 1}) ∧
        ∀ s, γ j s ∈ torusWideAnnulus ''
          {q | 2 ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range ![(-2 / 3 : ℝ), 2 / 3]} → s = 0 ∨ s = 1) ∧
      (∀ i j, i ≠ j → (range (γ i) ∩ range (γ j)).Subsingleton ∧
        Transverse (∅ : Set (Circle × Circle)) (range (γ i)) (range (γ j))) ∧
      torusDoubleParallel = torusWideAnnulus ''
        {q | 2 ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range ![(-2 / 3 : ℝ), 2 / 3]} ∪ ⋃ j, range (γ j) := by
  have hc : Continuous fun x : ℝ => max |x| 1 := continuous_abs.max continuous_const
  have hb : ∀ x : ℝ, |x| ≤ 2 → |max |x| 1| ≤ 3 := fun x hx => by
    rw [abs_of_nonneg (le_max_of_le_right zero_le_one)]
    exact max_le (by linarith) (by norm_num)
  have hd : Disjoint (range (torusArc fun x => -max |x| 1))
      (range (torusArc fun x => max |x| 1)) := by
    refine disjoint_left.2 fun p h0 h1 => ?_
    have h0' := (mem_range_torusArc_iff.1 h0).2
    have h1' := (mem_range_torusArc_iff.1 h1).2
    have hm : (1 : ℝ) ≤ max |(p.1 : ℂ).arg| 1 := le_max_right _ _
    have hm2 : max |(p.1 : ℂ).arg| 1 ≤ 2 := max_le (mem_range_torusArc_iff.1 h0).1 (by norm_num)
    have := eq_zero_of_exp_eq_exp_neg (by linarith) (by linarith [Real.pi_gt_three])
      (h1'.symm.trans h0')
    linarith
  have htr : ∀ {K K' : Set (Circle × Circle)}, Disjoint K K' →
      (K ∩ K').Subsingleton ∧ Transverse (∅ : Set (Circle × Circle)) K K' := fun h =>
    ⟨by rw [h.inter_eq]; exact subsingleton_empty,
      fun p hp => (disjoint_left.1 h hp.1 hp.2).elim,
      fun p hp => (disjoint_left.1 h hp.1 hp.2).elim⟩
  refine ⟨fun j => torusArc (![fun x => -max |x| 1, fun x => max |x| 1] j), ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    constructor
    · obtain ⟨h1, h2, h3, h4, h5⟩ := torusArc_ends (f := fun x => -max |x| 1) hc.neg
        (u := -2 / 3) (v := -2 / 3) (by norm_num) (by norm_num)
        (range ![(-2 / 3 : ℝ), 2 / 3])
      exact ⟨h1, h2, h3, h4, torusArc_mem_gap (f := fun x => -max |x| 1) fun x hx => by
        rw [abs_neg]
        exact hb x hx, h5⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := torusArc_ends (f := fun x => max |x| 1) hc
        (u := 2 / 3) (v := 2 / 3) (by norm_num) (by norm_num) (range ![(-2 / 3 : ℝ), 2 / 3])
      exact ⟨h1, h2, h3, h4, torusArc_mem_gap hb, h5⟩
  · rw [Fin.forall_fin_two]
    constructor
    · rw [Fin.forall_fin_two]
      exact ⟨fun h => absurd rfl h, fun _ => htr hd⟩
    · rw [Fin.forall_fin_two]
      exact ⟨fun _ => htr hd.symm, fun h => absurd rfl h⟩
  · ext p
    rw [mem_union, mem_image_torusWideAnnulus_strands_iff, mem_iUnion, Fin.exists_fin_two]
    change |(p.2 : ℂ).arg| = max (min |(p.1 : ℂ).arg| 2) 1 ↔
      _ ∨ p ∈ range (torusArc fun x => -max |x| 1) ∨ p ∈ range (torusArc fun x => max |x| 1)
    rw [mem_range_torusArc_iff, mem_range_torusArc_iff]
    rcases le_or_gt |(p.1 : ℂ).arg| 2 with h | h
    · rw [min_eq_left h, abs_arg_eq_iff_of_le_two (le_max_of_le_right zero_le_one)
        (max_le h (by norm_num))]
      constructor
      · rintro (h' | h')
        · exact Or.inr (Or.inl ⟨h, h'⟩)
        · exact Or.inr (Or.inr ⟨h, h'⟩)
      · rintro (⟨h2, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩)
        · have h3 : |(p.1 : ℂ).arg| = 2 := le_antisymm h h2
          rw [h3, show max (2 : ℝ) 1 = 2 by norm_num]
          exact (abs_arg_eq_iff_of_le_two zero_le_two le_rfl).1 h'
        · exact Or.inl h'
        · exact Or.inr h'
    · rw [min_eq_right h.le, show max (2 : ℝ) 1 = 2 by norm_num]
      constructor
      · exact fun h' => Or.inl ⟨h.le, h'⟩
      · rintro (⟨-, h'⟩ | ⟨h2, -⟩ | ⟨h2, -⟩)
        · exact h'
        · exact absurd h2 (not_le.2 h)
        · exact absurd h2 (not_le.2 h)

/-- The two diagonals over the gap meet only in the point `(1, 1)`. -/
theorem range_torusArc_diagonals_inter :
    range (torusArc fun x => x) ∩ range (torusArc fun x => -x) ⊆ {(1, 1)} := by
  rintro p ⟨h0, h1⟩
  rw [mem_range_torusArc_iff] at h0 h1
  have hpi := Real.pi_gt_three
  have hx := abs_le.1 h0.1
  have h : (p.1 : ℂ).arg = 0 := by
    rcases le_total 0 (p.1 : ℂ).arg with hs | hs
    · exact eq_zero_of_exp_eq_exp_neg hs (by linarith) (h0.2.symm.trans h1.2)
    · have := eq_zero_of_exp_eq_exp_neg (t := -(p.1 : ℂ).arg) (by linarith) (by linarith)
        (by rw [neg_neg]; exact h1.2.symm.trans h0.2)
      linarith
  refine mem_singleton_iff.2 (Prod.ext ?_ ?_)
  · change p.1 = 1
    rw [← Circle.exp_arg p.1, h, Circle.exp_zero]
  · change p.2 = 1
    rw [h0.2, h, Circle.exp_zero]

/-- The two diagonals over the gap cross transversally. -/
theorem transverse_torusArc_diagonals :
    Transverse (∅ : Set (Circle × Circle)) (range (torusArc fun x => x))
      (range (torusArc fun x => -x)) := by
  refine ⟨fun p hp _ => ?_, fun p _ hp => absurd hp (notMem_empty p)⟩
  obtain rfl : p = (1, 1) := mem_singleton_iff.1 (range_torusArc_diagonals_inter hp)
  obtain ⟨e, he, he0, hD, hA⟩ := exists_chart_torusDiagonals
  rw [image_inter_source_eq_iff] at hD hA
  have hU : IsOpen {q : Circle × Circle | |(q.1 : ℂ).arg| < 2} :=
    isOpen_lt (continuous_abs_arg.comp continuous_fst) continuous_const
  have h1 : ((1 : Circle), (1 : Circle)) ∈ {q : Circle × Circle | |(q.1 : ℂ).arg| < 2} := by
    change |((1 : Circle) : ℂ).arg| < 2
    simp
  refine ⟨e.restrOpen _ hU, ⟨he, h1⟩, he0, ?_, ?_⟩
  · rw [image_inter_source_eq_iff]
    rintro q ⟨hq, hq2⟩
    have hq2' : |(q.1 : ℂ).arg| < 2 := hq2
    refine Iff.trans ?_ (hD q hq)
    rw [mem_range_torusArc_iff]
    change |(q.1 : ℂ).arg| ≤ 2 ∧ q.2 = Circle.exp (q.1 : ℂ).arg ↔ q.2 = q.1
    rw [Circle.exp_arg]
    exact and_iff_right hq2'.le
  · rw [image_inter_source_eq_iff]
    rintro q ⟨hq, hq2⟩
    have hq2' : |(q.1 : ℂ).arg| < 2 := hq2
    refine Iff.trans ?_ (hA q hq)
    rw [mem_range_torusArc_iff]
    change |(q.1 : ℂ).arg| ≤ 2 ∧ q.2 = Circle.exp (-(q.1 : ℂ).arg) ↔ q.2 = q.1⁻¹
    rw [Circle.exp_neg, Circle.exp_arg]
    exact and_iff_right hq2'.le

/-- **The loop that runs twice around as a band diagram of the transposition.**  The loop of
the torus that runs twice around the first factor is the two strands together with the two
diagonals across the gap, each of which joins an end of one strand to an end of the other, and
which cross once, transversally. -/
theorem exists_arcs_torusDouble :
    ∃ γ : Fin 2 → unitInterval → Circle × Circle,
      (∀ j, Continuous (γ j) ∧ Function.Injective (γ j) ∧
        γ j 0 = torusWideAnnulus (Circle.exp (-2), ![(-2 / 3 : ℝ), 2 / 3] j) ∧
        γ j 1 = torusWideAnnulus (Circle.exp 2, ![(-2 / 3 : ℝ), 2 / 3] (Equiv.swap 0 1 j)) ∧
        (∀ s, γ j s ∈
          torusWideAnnulus '' {q | |(q.1 : ℂ).arg| ≤ 2 ∧ q.2 ∈ Icc (-1 : ℝ) 1}) ∧
        ∀ s, γ j s ∈ torusWideAnnulus ''
          {q | 2 ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range ![(-2 / 3 : ℝ), 2 / 3]} → s = 0 ∨ s = 1) ∧
      (∀ i j, i ≠ j → (range (γ i) ∩ range (γ j)).Subsingleton ∧
        Transverse (∅ : Set (Circle × Circle)) (range (γ i)) (range (γ j))) ∧
      torusDouble = torusWideAnnulus ''
        {q | 2 ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range ![(-2 / 3 : ℝ), 2 / 3]} ∪ ⋃ j, range (γ j) := by
  have hb : ∀ x : ℝ, |x| ≤ 2 → |x| ≤ 3 := fun x hx => by linarith
  have hsub := range_torusArc_diagonals_inter
  refine ⟨fun j => torusArc (![fun x => x, fun x => -x] j), ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    constructor
    · obtain ⟨h1, h2, h3, h4, h5⟩ := torusArc_ends (f := fun x => x) continuous_id
        (u := -2 / 3) (v := 2 / 3) (by norm_num) (by norm_num) (range ![(-2 / 3 : ℝ), 2 / 3])
      exact ⟨h1, h2, h3, h4, torusArc_mem_gap hb, h5⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := torusArc_ends (f := fun x => -x) continuous_neg
        (u := 2 / 3) (v := -2 / 3) (by norm_num) (by norm_num) (range ![(-2 / 3 : ℝ), 2 / 3])
      exact ⟨h1, h2, h3, h4, torusArc_mem_gap (f := fun x => -x) fun x hx => by
        rw [abs_neg]
        exact hb x hx, h5⟩
  · rw [Fin.forall_fin_two]
    constructor
    · rw [Fin.forall_fin_two]
      exact ⟨fun h => absurd rfl h, fun _ =>
        ⟨subsingleton_singleton.anti hsub, transverse_torusArc_diagonals⟩⟩
    · rw [Fin.forall_fin_two]
      exact ⟨fun _ => ⟨subsingleton_singleton.anti (inter_comm _ _ ▸ hsub),
        transverse_comm.1 transverse_torusArc_diagonals⟩, fun h => absurd rfl h⟩
  · ext p
    rw [mem_union, mem_image_torusWideAnnulus_strands_iff, mem_iUnion, Fin.exists_fin_two]
    change |(p.2 : ℂ).arg| = min |(p.1 : ℂ).arg| 2 ↔
      _ ∨ p ∈ range (torusArc fun x => x) ∨ p ∈ range (torusArc fun x => -x)
    rw [mem_range_torusArc_iff, mem_range_torusArc_iff]
    have hpi := Real.pi_gt_three
    rcases le_or_gt |(p.1 : ℂ).arg| 2 with h | h
    · rw [min_eq_left h]
      have hx := abs_le.1 h
      have key : |(p.2 : ℂ).arg| = |(p.1 : ℂ).arg| ↔
          p.2 = Circle.exp (p.1 : ℂ).arg ∨ p.2 = Circle.exp (-(p.1 : ℂ).arg) := by
        rw [abs_arg_eq_iff_of_le_two (abs_nonneg _) h]
        rcases le_total 0 (p.1 : ℂ).arg with hs | hs
        · rw [abs_of_nonneg hs]
          exact or_comm
        · rw [abs_of_nonpos hs, neg_neg]
      rw [key]
      constructor
      · rintro (h' | h')
        · exact Or.inr (Or.inl ⟨h, h'⟩)
        · exact Or.inr (Or.inr ⟨h, h'⟩)
      · rintro (⟨h2, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩)
        · have h3 : |(p.1 : ℂ).arg| = 2 := le_antisymm h h2
          rw [← key, h3]
          exact h'
        · exact Or.inl h'
        · exact Or.inr h'
    · rw [min_eq_right h.le]
      constructor
      · exact fun h' => Or.inl ⟨h.le, h'⟩
      · rintro (⟨-, h'⟩ | ⟨h2, -⟩ | ⟨h2, -⟩)
        · exact h'
        · exact absurd h2 (not_le.2 h)
        · exact absurd h2 (not_le.2 h)

/-! ### An arc that leaves the annulus -/

/-- The strand at the height `0` of the annulus together with the graph over the gap of the
function `π / 2 * (2 - |x|)`, an arc that joins the two ends of the strand, is the graph of a
continuous function on the circle. -/
theorem torusGraph_tall_eq :
    torusGraph (fun a => Real.pi / 2 * (2 - cutAngle a)) =
      torusWideAnnulus '' {q | 2 ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range fun _ : Fin 1 => (0 : ℝ)} ∪
        ⋃ _ : Fin 1, range (torusArc fun x => Real.pi / 2 * (2 - |x|)) := by
  have hsub : {q : Circle × ℝ | 2 ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range fun _ : Fin 1 => (0 : ℝ)} ⊆
      univ ×ˢ Icc (-1 : ℝ) 1 := by
    rintro q ⟨-, i, hi⟩
    have hq0 : q.2 = 0 := hi.symm
    exact ⟨mem_univ _, by rw [hq0]; norm_num, by rw [hq0]; norm_num⟩
  have hone : ∀ b : Circle, (b : ℂ).arg / 3 ∈ (range fun _ : Fin 1 => (0 : ℝ)) ↔ b = 1 :=
    fun b => by
      constructor
      · rintro ⟨i, h⟩
        have h0 : (b : ℂ).arg = 0 := by
          have h' : (0 : ℝ) = (b : ℂ).arg / 3 := h
          linarith
        rw [← Circle.exp_arg b, h0, Circle.exp_zero]
      · rintro rfl
        exact ⟨0, by simp⟩
  ext p
  rw [mem_union, mem_image_torusWideAnnulus_iff hsub, mem_iUnion, exists_const,
    mem_range_torusArc_iff]
  change p.2 = Circle.exp (Real.pi / 2 * (2 - min |(p.1 : ℂ).arg| 2)) ↔
    (2 ≤ |(p.1 : ℂ).arg| ∧ (p.2 : ℂ).arg / 3 ∈ range fun _ : Fin 1 => (0 : ℝ)) ∨ _
  rw [hone]
  rcases le_or_gt |(p.1 : ℂ).arg| 2 with h | h
  · rw [min_eq_left h]
    constructor
    · exact fun h' => Or.inr ⟨h, h'⟩
    · rintro (⟨h2, h'⟩ | ⟨-, h'⟩)
      · rw [h', le_antisymm h h2, sub_self, mul_zero, Circle.exp_zero]
      · exact h'
  · rw [min_eq_right h.le, sub_self, mul_zero, Circle.exp_zero]
    constructor
    · exact fun h' => Or.inl ⟨h.le, h'⟩
    · rintro (⟨-, h'⟩ | ⟨h2, -⟩)
      · exact h'
      · exact absurd h2 (not_le.2 h)

/-- The graph over the gap of the function `π / 2 * (2 - |x|)` leaves the annulus `|y| ≤ 3`: it
passes through the point with the angles `x = 0` and `y = π`. -/
theorem torusGraph_tall_not_subset :
    ¬ torusGraph (fun a => Real.pi / 2 * (2 - cutAngle a)) ⊆
      torusWideAnnulus '' univ ×ˢ Icc (-1 : ℝ) 1 := by
  intro h
  have hp : ((1 : Circle), Circle.exp Real.pi) ∈
      torusGraph fun a => Real.pi / 2 * (2 - cutAngle a) := by
    change Circle.exp Real.pi = Circle.exp (Real.pi / 2 * (2 - cutAngle 1))
    have hc : cutAngle 1 = 0 := by simp [cutAngle]
    rw [hc]
    congr 1
    ring
  have h1 := ((mem_image_torusWideAnnulus_iff subset_rfl).1 (h hp)).2.2
  have h2 : ((Circle.exp Real.pi : Circle) : ℂ).arg = Real.pi :=
    Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl
  have h3 : Real.pi / 3 ≤ 1 := h2 ▸ h1
  linarith [Real.pi_gt_three]

end MarkedSurface
