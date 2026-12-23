/-
The free arcs of the merging strip.
-/
import Canon.Bordism.OpenClosed.Generators
import Canon.Lemmas.OpenClosedBordism.PlanarBoundary
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The free arcs of the merging strip

The end of the first incoming interval and the beginning of the second lie on one free arc of the
merging strip, the beginning of the first and the end of the second on two different ones.

## Main results

* `OpenClosedBordism.merge_joined`, `OpenClosedBordism.merge_not_joined`.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace CompactOrientedCurve

/-- The interior points of the interval have values other than `0` and `1`. -/
theorem mem_interior_interval_iff (x : interval.carrier) :
    x ∈ (𝓡∂ 1).interior interval.carrier ↔ intervalVal x ≠ 0 ∧ intervalVal x ≠ 1 := by
  rw [← ModelWithCorners.compl_boundary]
  show x ∉ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ↔ _
  rw [boundary_Icc]
  constructor
  · exact fun h => ⟨fun e => h (Or.inl (Subtype.ext e)), fun e => h (Or.inr (Subtype.ext e))⟩
  · rintro ⟨h0, h1⟩ (h | h)
    · exact h0 (congrArg Subtype.val h)
    · exact h1 (congrArg Subtype.val h)

end CompactOrientedCurve

namespace OpenClosedBordism

open CompactOrientedCurve (intervalVal)

/-- The end of the first incoming interval and the beginning of the second lie on a connected part
of the free boundary of the merging strip. -/
theorem merge_joined {x x' : CompactOrientedCurve.interval.carrier} (hx : intervalVal x = 1)
    (hx' : intervalVal x' = 0) : ∃ S : Set merge.carrier, IsPreconnected S ∧
      S ⊆ merge.freeBoundary ∧ merge.inEnd (Sum.inl x) ∈ S ∧ merge.inEnd (Sum.inr x') ∈ S := by
  obtain ⟨ι, he, hr, hl, hrt, hout⟩ : ∃ ι, IsStandardMerge merge ι :=
    Classical.choose_spec exists_isStandardMerge
  have hs := he.isSmoothDomain
  have hemb : Topology.IsEmbedding ι :=
    (hs.contMDiff.continuous.isClosedEmbedding hs.injective).isEmbedding
  set T : Set ℂ := {z | z.im = 2 ∧ 1 ≤ z.re ∧ z.re ≤ 2} with hT
  have hTr : T ⊆ range ι := fun z ⟨h1, h2, h3⟩ =>
    hr ▸ ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hTc : IsPreconnected T := by
    refine Convex.isPreconnected fun z hz w hw a b ha hb hab => ?_
    simp only [hT, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hz hw ⊢
    obtain rfl : b = 1 - a := by linarith
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  refine ⟨ι ⁻¹' T, hemb.isInducing.isPreconnected_image.1
    ((image_preimage_eq_of_subset hTr).symm ▸ hTc), fun w hw => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (mem_boundary_iff_notMem_interior_range hs he.2 w).2 fun hi => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hi)
    have hz : ι w + (ε / 2 : ℝ) * Complex.I ∈ range ι := hball (by
      rw [Metric.mem_ball, dist_self_add_left, norm_mul, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_of_nonneg (by linarith)]
      linarith)
    have h := (hr.le hz).2.1
    simp [hw.1] at h
    linarith
  · rintro (⟨y | y, hy, rfl⟩ | ⟨y, -, rfl⟩)
    · have h := hw.1
      rw [hl] at h
      simp at h
      exact ((CompactOrientedCurve.mem_interior_interval_iff y).1
        (ModelWithCorners.isInteriorPoint_disjointUnion_left hy rfl)).2 (by linarith)
    · have h := hw.1
      rw [hrt] at h
      simp at h
      exact ((CompactOrientedCurve.mem_interior_interval_iff y).1
        (ModelWithCorners.isInteriorPoint_disjointUnion_right hy rfl)).1 (by linarith)
    · have h := hw.1
      rw [hout] at h
      simp at h
  · show ι _ ∈ T
    rw [hl, hx]
    norm_num [hT]
  · show ι _ ∈ T
    rw [hrt, hx']
    norm_num [hT]

/-- The beginning of the first incoming interval and the end of the second lie on no connected
part of the free boundary of the merging strip. -/
theorem merge_not_joined {x x' : CompactOrientedCurve.interval.carrier} (hx : intervalVal x = 0)
    (hx' : intervalVal x' = 1) {S : Set merge.carrier} (hS : IsPreconnected S)
    (hsub : S ⊆ merge.freeBoundary) (h : merge.inEnd (Sum.inl x) ∈ S) :
    merge.inEnd (Sum.inr x') ∉ S := by
  intro h'
  obtain ⟨ι, he, hr, hl, hrt, hout⟩ : ∃ ι, IsStandardMerge merge ι :=
    Classical.choose_spec exists_isStandardMerge
  have hs := he.isSmoothDomain
  obtain ⟨z, hz1, hz2⟩ : (ι '' S ∩ ({z : ℂ | z.re < 3 / 2 ∧ z.im < 3 / 2} ∩
      ({z : ℂ | 3 / 2 < z.re} ∪ {z | 3 / 2 < z.im}))).Nonempty := by
    refine (hS.image ι hs.contMDiff.continuous.continuousOn) _ _
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im continuous_const))
      ((isOpen_lt continuous_const Complex.continuous_re).union
        (isOpen_lt continuous_const Complex.continuous_im)) ?_
      ⟨_, ⟨_, h, rfl⟩, by rw [hl, hx]; norm_num⟩ ⟨_, ⟨_, h', rfl⟩, by rw [hrt, hx']; norm_num⟩
    rintro _ ⟨w, hw, rfl⟩
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_lt] at hno
    obtain ⟨hno, hre, him⟩ := hno
    have hne := (mem_boundary_iff_notMem_interior_range hs he.2 w).1 (hsub hw).1
    obtain ⟨a, b, c, d, e, f⟩ := hr.le (mem_range_self w)
    have hcase : (ι w).im = 0 ∨ (ι w).re + (ι w).im = 1 ∨ (ι w).im - (ι w).re = 1 ∨
        (ι w).re - (ι w).im = 2 := by
      by_contra hO
      push Not at hO
      refine hne (interior_maximal (t := {z : ℂ | 0 < z.im ∧ z.im < 2 ∧ 1 < z.re + z.im ∧
        z.re + z.im < 4 ∧ z.im - z.re < 1 ∧ z.re - z.im < 2}) (fun z hz => hr.ge ?_) ?_ ?_)
      · obtain ⟨a, b, c, d, e, f⟩ := hz
        exact ⟨a.le, b.le, c.le, d.le, e.le, f.le⟩
      · simp only [ofPred_and]
        exact ((isOpen_lt continuous_const Complex.continuous_im).inter
          ((isOpen_lt Complex.continuous_im continuous_const).inter
          ((isOpen_lt continuous_const (Complex.continuous_re.add Complex.continuous_im)).inter
          ((isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const).inter
          ((isOpen_lt (Complex.continuous_im.sub Complex.continuous_re) continuous_const).inter
            (isOpen_lt (Complex.continuous_re.sub Complex.continuous_im) continuous_const))))))
      · exact ⟨lt_of_le_of_ne a (Ne.symm hO.1), by linarith, lt_of_le_of_ne c (Ne.symm hO.2.1),
          by linarith, lt_of_le_of_ne e hO.2.2.1, lt_of_le_of_ne f hO.2.2.2⟩
    by_cases hr' : (ι w).re < 3 / 2
    · have hi' : (ι w).im = 3 / 2 := le_antisymm him (hno hr')
      rcases hcase with h0 | h0 | h0 | h0 <;> try linarith
      let y : CompactOrientedCurve.interval.carrier :=
        (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1)
      have hy : intervalVal y = 1 / 2 := rfl
      refine (hsub hw).2 (Or.inl ⟨Sum.inl y, ModelWithCorners.interiorPoint_inl y
        ((CompactOrientedCurve.mem_interior_interval_iff y).2 (by rw [hy]; norm_num)),
        hs.injective ?_⟩)
      rw [hl, hy]
      apply Complex.ext <;> simp <;> linarith
    · have hre' : (ι w).re = 3 / 2 := le_antisymm hre (not_lt.1 hr')
      rcases hcase with h0 | h0 | h0 | h0 <;> try linarith
      let y : CompactOrientedCurve.interval.carrier :=
        (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1)
      have hy : intervalVal y = 1 / 2 := rfl
      refine (hsub hw).2 (Or.inr ⟨y,
        (CompactOrientedCurve.mem_interior_interval_iff y).2 (by rw [hy]; norm_num),
        hs.injective ?_⟩)
      rw [hout, hy]
      apply Complex.ext <;> simp <;> linarith
  rcases hz2 with ⟨⟨h1, h2⟩, h3 | h3⟩
  · exact lt_asymm h1 h3
  · exact lt_asymm h2 h3

end OpenClosedBordism

end
