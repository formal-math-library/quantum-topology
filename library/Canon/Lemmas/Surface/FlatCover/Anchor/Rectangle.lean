/-
Natural rectangles beside a leaf and the sides of the leaves crossing them.
-/
import Canon.Lemmas.Surface.FlatCover.Anchor.Leaves

/-!
# Rectangles beside a leaf

Beside every point of a complete horizontal leaf there is, on at least one side, a natural
rectangle of a size proportional to the squares and stars of the structure: either the point has
a square, or it lies in a half disc of a star and the rectangle points away from the special
point.  A complete leaf through a point of a natural rectangle has the two parts of the
rectangle beside it on its two sides.

* `Surface.FlatCover.IsHSeg.im_pos_of_halfMap`: complete leaves avoid the prongs.
* `Surface.FlatCover.exists_rectangle_beside`: the rectangle.
* `Surface.FlatCover.rectangle_sides`, `rectangle_sides_vertical`: the sides.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [T2Space X]
  {D : FlatCover G X} {l m : ℝ → X} {F : ℂ → X}

/-- A complete horizontal leaf does not meet the horizontal prongs of a half disc. -/
theorem IsHSeg.im_pos_of_halfMap (hl : D.IsHSeg l univ) {q : D.Special} {j : ℤ} {w : ℂ}
    (hw : w ∈ halfDisc D.radius) {t : ℝ} (he : l t = D.halfMap q j w) : 0 < w.im := by
  refine hw.1.lt_of_ne fun h0 => ?_
  have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h0.symm)
  have hre : w.re ≠ 0 := fun h => hw.2.1 (by rw [hwr, h, ofReal_zero])
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤˣ, ((τ : ℤ) : ℝ) * |w.re| = w.re := by
    rcases le_or_gt 0 w.re with h | h
    · exact ⟨1, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp [abs_of_neg h]⟩
  have habs : |w.re| < D.radius := (abs_re_le_norm w).trans_lt hw.2.2
  have hh : D.IsHSeg (fun v => D.halfMap q j (((τ : ℤ) : ℂ) * v + 0)) (Ioc 0 |w.re|) :=
    isHSeg_comp (D.isNatural_halfMap q j) τ 0 fun v hv => show _ ∈ halfDisc D.radius from
      ⟨by simp, by simpa using hv.1.ne', by
        rcases Int.units_eq_one_or τ with rfl | rfl <;>
          simpa [abs_of_pos hv.1] using hv.2.trans_lt habs⟩
  obtain ⟨σ, hσ⟩ := hl.exists_reparam hh isPreconnected_Ioc ⟨abs_pos.2 hre, le_rfl⟩ (u₀ := t)
    (by simp only [add_zero]; rw [he]; congr 1; rw [hwr]; exact_mod_cast hτ)
  have hg : D.IsHSeg (fun s => l (((σ : ℤ) : ℝ) * (-s - |w.re|) + t)) (Icc (-1) 0) :=
    ((hl.comp_affine (-σ) (t - ((σ : ℤ) : ℝ) * |w.re|) (mapsTo_univ _ _)).congr fun s _ => by
      simp only [Units.val_neg, Int.cast_neg]
      ring_nf).mono (subset_univ _)
  rcases Int.units_eq_one_or τ with rfl | rfl
  · refine hg.not_germ (by norm_num) q (2 * j) ?_
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 hre)] with v hv
    rw [← D.halfMap_ofReal q j hv.1.le]
    simpa using (hσ ⟨hv.1, hv.2.le⟩).symm
  · refine hg.not_germ (by norm_num) q (2 * j + 2) ?_
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 hre)] with v hv
    rw [← D.halfMap_neg_ofReal q j hv.1 (hv.2.trans habs)]
    simpa using (hσ ⟨hv.1, hv.2.le⟩).symm

/-- **A rectangle beside a point of a leaf.** If the points outside the stars of radius `8 ε`
have squares of size `4 ε`, a natural rectangle rests on the leaf around each of its points. -/
theorem exists_rectangle_beside (hl : D.IsHSeg l univ) {ε : ℝ} (hε : 0 < ε)
    (hr : 24 * ε ≤ D.radius)
    (hsq : ∀ x, D.OutsideStars (8 * ε) x → ∃ f : ℂ → X, f 0 = x ∧
      IsNatural D.charts f {z | |z.re| < 4 * ε ∧ |z.im| < 4 * ε}) (u : ℝ) :
    ∃ F : ℂ → X, ∃ η > (0 : ℝ), ∃ σ : ℤˣ,
      IsNatural D.charts F (Ioo (-(4 * ε)) (4 * ε) ×ℂ Ioo (-η) (4 * ε)) ∧
        ∀ x ∈ Ioo (-(4 * ε)) (4 * ε), F (x : ℂ) = l (((σ : ℤ) : ℝ) * x + u) := by
  obtain ⟨F, η, hη, hF, hF0⟩ : ∃ F : ℂ → X, ∃ η > (0 : ℝ),
      IsNatural D.charts F (Ioo (-(4 * ε)) (4 * ε) ×ℂ Ioo (-η) (4 * ε)) ∧ F 0 = l u := by
    by_cases hout : D.OutsideStars (8 * ε) (l u)
    · obtain ⟨f, hf0, hf⟩ := hsq _ hout
      exact ⟨f, 4 * ε, by linarith, hf.mono fun z hz => ⟨abs_lt.2 hz.1, abs_lt.2 hz.2⟩, hf0⟩
    · obtain ⟨q, k, z, hz, he⟩ : ∃ q k, ∃ z ∈ quarterDisc (8 * ε), D.quarter q k z = l u := by
        by_contra! h
        exact hout ⟨hl.point_ne (mem_univ u), h⟩
      obtain ⟨j, w, hw, e⟩ := D.exists_halfMap_eq q k (by linarith : 8 * ε ≤ D.radius) hz
      have hpos := hl.im_pos_of_halfMap ⟨hw.1, hw.2.1, hw.2.2.trans_le (by linarith)⟩
        (e.trans he).symm
      refine ⟨fun v => D.halfMap q j (v + w), w.im, hpos, ?_, by simp [e, he]⟩
      have h := (D.isNatural_halfMap q j).comp_affine 1 w
        (U := Ioo (-(4 * ε)) (4 * ε) ×ℂ Ioo (-w.im) (4 * ε)) fun v hv => ?_
      · simpa using h
      · obtain ⟨hv1, hv2, hv2'⟩ := hv
        simp only [Units.val_one, Int.cast_one, one_mul]
        refine ⟨by simp; linarith, fun h => ?_, ?_⟩
        · have := congrArg Complex.im h
          simp at this
          linarith
        · refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
          have h1 := abs_lt.2 hv1
          have h2 : |(v + w).im| ≤ 4 * ε + 8 * ε := by
            have := (abs_im_le_norm w).trans_lt hw.2.2
            rw [abs_lt] at this
            rw [add_im, abs_le]
            constructor <;> linarith
          have := (abs_re_le_norm w).trans_lt hw.2.2
          rw [add_re]
          linarith [abs_add_le v.re w.re]
  have hh : D.IsHSeg (fun x : ℝ => F (x : ℂ)) (Ioo (-(4 * ε)) (4 * ε)) := by
    simpa using isHSeg_line hF 0 fun x hx => show _ ∈ _ ×ℂ _ from
      ⟨by simpa using hx, by simp; constructor <;> linarith⟩
  obtain ⟨σ, hσ⟩ := hl.exists_reparam hh isPreconnected_Ioo (t₀ := 0) (u₀ := u)
    ⟨by linarith, by linarith⟩ (by simpa using hF0)
  exact ⟨F, η, hη, σ, hF, fun x hx => by simpa using hσ hx⟩

omit [T2Space X] in
/-- The points of a line past its only crossing with a leaf are on one side. -/
theorem mem_side_of_gt {L U V : Set X} (h : IsSidePair L U V) {g : ℝ → X} (hg : Continuous g)
    {b x₂ : ℝ} (hb : ∀ x, g x ∈ L → x = b) (h₂ : b < x₂) (hmem : g x₂ ∈ U) {x : ℝ}
    (hx : b < x) : g x ∈ U :=
  h.subset_of_mem (isPreconnected_Ioi.image g hg.continuousOn)
    (Set.disjoint_left.2 (forall_mem_image.2 fun y (hy : b < y) hy' => hy.ne' (hb y hy')))
    (mem_image_of_mem g h₂) hmem (mem_image_of_mem g hx)

omit [T2Space X] in
/-- The points of a line before its only crossing with a leaf are on one side. -/
theorem mem_side_of_lt {L U V : Set X} (h : IsSidePair L U V) {g : ℝ → X} (hg : Continuous g)
    {b x₁ : ℝ} (hb : ∀ x, g x ∈ L → x = b) (h₁ : x₁ < b) (hmem : g x₁ ∈ V) {x : ℝ}
    (hx : x < b) : g x ∈ V :=
  h.symm.subset_of_mem (isPreconnected_Iio.image g hg.continuousOn)
    (Set.disjoint_left.2 (forall_mem_image.2 fun y (hy : y < b) hy' => hy.ne (hb y hy')))
    (mem_image_of_mem g h₁) hmem (mem_image_of_mem g hx)

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X]

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X] in
/-- A vertical segment through a point of a complete vertical leaf runs along it. -/
theorem IsVSeg.exists_reparam (hm : D.IsVSeg m univ) {g : ℝ → X} {s : Set ℝ} (hg : D.IsVSeg g s)
    (hs : IsPreconnected s) {t₀ : ℝ} (ht : t₀ ∈ s) {u₀ : ℝ} (he : g t₀ = m u₀) :
    ∃ σ : ℤˣ, EqOn g (fun u => m (((σ : ℤ) : ℝ) * (u - t₀) + u₀)) s := by
  have hg' : D.rotate.IsHSeg (fun t => g (-t)) (-s) := isHSeg_rotate.2 (by simpa using hg)
  obtain ⟨σ, hσ⟩ := (isHSeg_rotate_univ.2 hm).exists_reparam hg'
    (by rw [← Set.image_neg_eq_neg]; exact hs.image _ continuous_neg.continuousOn)
    (t₀ := -t₀) (by simpa using ht) (u₀ := u₀) (by simpa using he)
  refine ⟨-σ, fun u hu => ?_⟩
  have := hσ (show -u ∈ -s by simpa using hu)
  simp only [neg_neg] at this
  rw [this]
  simp only [Units.val_neg, Int.cast_neg]
  congr 1
  ring

variable {x₀ x₁ y₀ y₁ : ℝ}

omit [ContinuousConstSMul G X] in
/-- **The sides of a horizontal leaf in a natural rectangle.** -/
theorem rectangle_sides (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (hF : IsNatural D.charts F (Ioo x₀ x₁ ×ℂ Ioo y₀ y₁)) {z : ℂ}
    (hz : z ∈ Ioo x₀ x₁ ×ℂ Ioo y₀ y₁) (he : F z ∈ range l) :
    ∃ U V, IsSidePair (range l) U V ∧
      ∀ w ∈ Ioo x₀ x₁ ×ℂ Ioo y₀ y₁, (w.im = z.im → F w ∈ range l) ∧
        (z.im < w.im → F w ∈ U) ∧ (w.im < z.im → F w ∈ V) := by
  obtain ⟨t₁, ht₁⟩ := exists_between hz.2.1
  obtain ⟨t₂, ht₂⟩ := exists_between hz.2.2
  have hline : ∀ w ∈ Ioo x₀ x₁ ×ℂ Ioo y₀ y₁, w.im = z.im → F w ∈ range l := fun w hw hi => by
    have hh : D.IsHSeg (fun x => F ((x : ℂ) + z.im * I)) (Ioo x₀ x₁) :=
      isHSeg_line hF _ fun x hx => show _ ∈ _ ×ℂ _ from ⟨by simpa using hx, by simpa using hz.2⟩
    have := hl.image_subset_range hh isPreconnected_Ioo hz.1 (by simpa using he)
      (mem_image_of_mem _ hw.1)
    simpa [← hi] using this
  have hv : ∀ x ∈ Ioo x₀ x₁, D.IsVSeg (fun t => F ((t : ℂ) * I + x)) (Ioo y₀ y₁) := fun x hx => by
    simpa using isVSeg_comp hF 1 (x : ℂ) (s := Ioo y₀ y₁)
      fun t ht => show _ ∈ _ ×ℂ _ from ⟨by simpa using hx, by simpa using ht⟩
  have hsd := fun x (hx : x ∈ Ioo x₀ x₁) => leaf_sides P hl ordConnected_Ioo (hv x hx) (t := z.im)
    (t₁ := t₁) (t₂ := t₂) ⟨ht₁.1, ht₁.2.trans hz.2.2⟩ ⟨hz.2.1.trans ht₂.1, ht₂.2⟩ ht₁.2 ht₂.1
    (hline _ ⟨by simpa using hx, by simpa using hz.2⟩ (by simp))
  obtain ⟨h, hup, hdown⟩ := hsd z.re hz.1
  have hoff : ∀ w ∈ Ioo x₀ x₁ ×ℂ Ioo y₀ y₁, w.im ≠ z.im → F w ∉ range l := fun w hw hne hmem => by
    have hzw : F ((w.im : ℂ) * I + w.re) ∈ range l := by rwa [add_comm, re_add_im]
    rcases hne.lt_or_gt with hlt | hlt
    · exact (hsd w.re hw.1).1.symm.notMem_of_mem_left ((hsd w.re hw.1).2.2 _ hw.2 hlt) hzw
    · exact (hsd w.re hw.1).1.notMem_of_mem_left ((hsd w.re hw.1).2.1 _ hw.2 hlt) hzw
  refine ⟨_, _, h, fun w hw => ⟨hline w hw, fun hlt => ?_, fun hlt => ?_⟩⟩
  · refine h.subset_of_mem ((((convex_Ioo x₀ x₁).linear_preimage reLm).inter
      ((convex_Ioo z.im y₁).linear_preimage imLm)).isPreconnected.image F
        (hF.continuousOn.mono fun v hv => ⟨hv.1, hz.2.1.trans hv.2.1, hv.2.2⟩)) ?_
      (mem_image_of_mem F (show (t₂ : ℂ) * I + z.re ∈ _ from ⟨by simpa using hz.1,
        by simpa using ht₂⟩)) (hup t₂ ⟨hz.2.1.trans ht₂.1, ht₂.2⟩ ht₂.1)
      (mem_image_of_mem F (show w ∈ _ from ⟨hw.1, hlt, hw.2.2⟩))
    exact Set.disjoint_left.2 (forall_mem_image.2 fun v hv =>
      hoff v ⟨hv.1, hz.2.1.trans hv.2.1, hv.2.2⟩ hv.2.1.ne')
  · refine h.symm.subset_of_mem ((((convex_Ioo x₀ x₁).linear_preimage reLm).inter
      ((convex_Ioo y₀ z.im).linear_preimage imLm)).isPreconnected.image F
        (hF.continuousOn.mono fun v hv => ⟨hv.1, hv.2.1, hv.2.2.trans hz.2.2⟩)) ?_
      (mem_image_of_mem F (show (t₁ : ℂ) * I + z.re ∈ _ from ⟨by simpa using hz.1,
        by simpa using ht₁⟩)) (hdown t₁ ⟨ht₁.1, ht₁.2.trans hz.2.2⟩ ht₁.2)
      (mem_image_of_mem F (show w ∈ _ from ⟨hw.1, hw.2.1, hlt⟩))
    exact Set.disjoint_left.2 (forall_mem_image.2 fun v hv =>
      hoff v ⟨hv.1, hv.2.1, hv.2.2.trans hz.2.2⟩ hv.2.2.ne)

omit [ContinuousConstSMul G X] in
/-- **The sides of a vertical leaf in a natural rectangle.** -/
theorem rectangle_sides_vertical (P : D.IsIrreducible) (hm : D.IsVSeg m univ)
    (hF : IsNatural D.charts F (Ioo x₀ x₁ ×ℂ Ioo y₀ y₁)) {z : ℂ}
    (hz : z ∈ Ioo x₀ x₁ ×ℂ Ioo y₀ y₁) (he : F z ∈ range m) :
    ∃ U V, IsSidePair (range m) U V ∧
      ∀ w ∈ Ioo x₀ x₁ ×ℂ Ioo y₀ y₁, (w.re = z.re → F w ∈ range m) ∧
        (z.re < w.re → F w ∈ U) ∧ (w.re < z.re → F w ∈ V) := by
  -- the rectangle turned by a quarter turn, for the exchanged structure
  have hI : ∀ v : ℂ, -I * (I * v) = v := fun v => by linear_combination (-v) * I_mul_I
  have hmem : ∀ v : ℂ, v ∈ Ioo x₀ x₁ ×ℂ Ioo y₀ y₁ ↔
      I * v ∈ Ioo (-y₁) (-y₀) ×ℂ Ioo x₀ x₁ := fun v => by
    simp [mem_reProdIm, neg_lt_neg_iff, and_comm]
  have hF' : IsNatural D.rotate.charts (fun v => F (-I * v))
      (Ioo (-y₁) (-y₀) ×ℂ Ioo x₀ x₁) := by
    refine isNatural_turnChart.2 ?_
    have e : (-I * ·) '' (Ioo (-y₁) (-y₀) ×ℂ Ioo x₀ x₁) = Ioo x₀ x₁ ×ℂ Ioo y₀ y₁ :=
      Subset.antisymm (forall_mem_image.2 fun v hv => (hmem _).2 (by
          rwa [show I * (-I * v) = v by linear_combination (-v) * I_mul_I]))
        fun v hv => ⟨I * v, (hmem v).1 hv, hI v⟩
    rw [e]
    exact hF.congr fun v _ => by rw [hI]
  obtain ⟨U, V, h, hUV⟩ := rectangle_sides P.rotate (isHSeg_rotate_univ.2 hm) hF' ((hmem z).1 hz)
    (by rw [hI]; exact he)
  refine ⟨U, V, h, fun w hw => ?_⟩
  have := hUV (I * w) ((hmem w).1 hw)
  simpa only [hI, I_mul_im] using this

end Surface.FlatCover
