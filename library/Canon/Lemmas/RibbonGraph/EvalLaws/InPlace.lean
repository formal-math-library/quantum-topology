/-
The value of a diagram without coupons that consists of two diagrams side by side, in place.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.AnnularFigure
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeLaws
import Canon.Lemmas.RibbonGraph.HeightProfiles

/-!
# Two diagrams side by side, in place

The juxtaposition of two ribbon diagrams retracts the first into the half `y < 1 / 2` of the cube
and the second into the half `y > 1 / 2`. Here the two diagrams are left where they are: let the
ribbons of `E` lie on the side `y < c` of a plane and those of `G` on the side `y > c`, and let
the ribbons of `P` be those of `E` and of `G`. Then, for diagrams without coupons between centred
boundaries:

* `RibbonGraphB.Diagram.isTensor_tangleClass_of_figure_eq_union`: the class of the tangles of
  `P` is a tensor product of the classes of `E` and of `G`;
* `RibbonGraphB.Diagram.cval_tangleClass_of_figure_eq_union`: in a ribbon category, the value of
  the class of `P` at the concatenated words is the tensor product of the values;
* `RibbonGraphB.Diagram.cval_tangleClass_union_cylinder`,
  `RibbonGraphB.Diagram.cval_tangleClass_cylinder_union`: when one of the two consists of the
  vertical ribbons over a boundary, the value of `P` is the value of the other whiskered by the
  product of the word of that boundary.

A tangle of `P` is a tensor product of tangles of `E` and of `G` in the box of width `2`, rescaled
by an increasing diffeomorphism of the width that is the identity on the side of `E` and the
translation by `-1` on the side of `G`.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### Words of boundaries side by side -/

namespace Boundary

variable {C : Type u}

/-- The points of a boundary whose points are those of a first boundary, on the side `y < c` of
a line, and of a second, on the side `y > c`, are read as the points of the first followed by
the points of the second. -/
theorem pointList_eq_append {A A₁ A₂ : Boundary C} (h : A.pts = A₁.pts ∪ A₂.pts) {c : ℝ}
    (h₁ : ∀ a ∈ A₁.pts, a.1.2 < c) (h₂ : ∀ a ∈ A₂.pts, c < a.1.2) :
    A.pointList = A₁.pointList ++ A₂.pointList := by
  refine (eq_pointList A ?_ ?_).symm
  · rw [List.pairwise_append]
    refine ⟨A₁.pairwise_pointList, A₂.pairwise_pointList, fun a ha b hb => Or.inl ?_⟩
    exact (h₁ a (A₁.mem_pointList.1 ha)).trans (h₂ b (A₂.mem_pointList.1 hb))
  · intro a
    rw [List.mem_append, mem_pointList, mem_pointList, h, mem_union]

/-- The word of a boundary whose points are those of a first boundary, on the side `y < c` of a
line, and of a second, on the side `y > c`, is the concatenation of the two words. -/
theorem colWord_eq_append {A A₁ A₂ : Boundary C} (h : A.pts = A₁.pts ∪ A₂.pts) {c : ℝ}
    (h₁ : ∀ a ∈ A₁.pts, a.1.2 < c) (h₂ : ∀ a ∈ A₂.pts, c < a.1.2) :
    A.colWord = A₁.colWord ++ A₂.colWord := by
  rw [colWord, pointList_eq_append h h₁ h₂, List.map_append]
  rfl

end Boundary

/-! ### The rescaling of the width -/

/-- An increasing diffeomorphism of the line that is the identity up to `u` and the translation
by `-1` from some point before `1 + c` on, for `u < c`. -/
theorem exists_isIncrDiffeo_gap {u c : ℝ} (huc : u < c) :
    ∃ (f : ℝ → ℝ) (p : ℝ), TangleB.IsIncrDiffeo f ∧ u < p ∧ p < 1 + c ∧
      (∀ t, t ≤ u → f t = t) ∧ (∀ t, p ≤ t → f t = t - 1) ∧
      (∀ t, t < u → deriv f t = 1) ∧ ∀ t, p < t → deriv f t = 1 := by
  have hid' : ∀ t : ℝ, 0 < deriv (id : ℝ → ℝ) t := fun t => by
    rw [deriv_id]
    exact one_pos
  obtain ⟨f, p, hf, hf', hup, hpc, hl, hr⟩ :=
    exists_glue_affine (f := id) contDiff_id hid' (a := 1) (b := -1) (u := u) (p := 1 + c)
      one_pos (by linarith) (by simp only [id]; linarith)
  have hl' : ∀ t x, t - 1 < x → x < u → f x = 1 * x + 0 := fun t x _ hx => by
    rw [hl x hx.le]
    simp
  have hr' : ∀ t x, p < x → x < t + 1 → f x = 1 * x + -1 := fun t x hx _ => hr x hx.le
  have hr₂ : ∀ t, p ≤ t → f t = t + -1 := fun t ht => by rw [hr t ht]; ring
  refine ⟨f, p, ⟨hf, hf', hf.continuous.surjective ?_ ?_⟩, hup, hpc, fun t ht => hl t ht,
    fun t ht => by rw [hr t ht]; ring, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : Tendsto (fun t : ℝ => t + -1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop p] with t ht
    exact (hr₂ t ht).symm
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot u] with t ht
    exact (hl t ht).symm
  · exact deriv_eq_of_affine_on (hl' t) (by linarith) ht
  · exact deriv_eq_of_affine_on (hr' t) ht (by linarith)

namespace Diagram

section Class

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A₁ B₁ A₂ B₂ : Boundary C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Every point of a vertical ribbon over a boundary lies over a point of the boundary. -/
theorem _root_.RibbonGraphB.Boundary.exists_eq_of_mem_cylinder (W : Boundary C)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ W.cylinder.1) :
    ∃ a ∈ W.pts, z.1.2.1 = a.1.2 := by
  obtain ⟨a, ha, t, -, x, -, y, -, w, rfl⟩ := hz
  exact ⟨a, ha, rfl⟩

/-- The vertical ribbons over the points of a boundary on the side `y > c` of a line lie on the
side `y > c` of the plane over it. -/
theorem _root_.RibbonGraphB.Boundary.lt_of_mem_cylinderDiagram (W : Boundary C) {c : ℝ}
    (hW : ∀ a ∈ W.pts, c < a.1.2) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ W.cylinderDiagram.figure.1) : c < z.1.2.1 := by
  rw [W.figure_cylinderDiagram] at hz
  obtain ⟨a, ha, e⟩ := W.exists_eq_of_mem_cylinder hz
  rw [e]
  exact hW a ha

/-- The vertical ribbons over the points of a boundary on the side `y < c` of a line lie on the
side `y < c` of the plane over it. -/
theorem _root_.RibbonGraphB.Boundary.gt_of_mem_cylinderDiagram (W : Boundary C) {c : ℝ}
    (hW : ∀ a ∈ W.pts, a.1.2 < c) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ W.cylinderDiagram.figure.1) : z.1.2.1 < c := by
  rw [W.figure_cylinderDiagram] at hz
  obtain ⟨a, ha, e⟩ := W.exists_eq_of_mem_cylinder hz
  rw [e]
  exact hW a ha

/-- The ribbons of a diagram on the side `y < c` of a plane stay at a distance from the plane. -/
theorem exists_lt_of_figure_lt (E : Diagram A B) {c : ℝ} (hc : 0 < c)
    (hE : ∀ z ∈ E.figure.1, z.1.2.1 < c) :
    ∃ u, 0 < u ∧ u < c ∧ ∀ z ∈ E.figure.1, z.1.2.1 < u := by
  have hK : IsCompact (⋃ r, E.strand r '' Icc (0 : ℝ) 1) :=
    isCompact_iUnion fun r =>
      isCompact_Icc.image (E.strand_contDiff r).continuous
  have hmem : ∀ z ∈ E.figure.1, z.1 ∈ ⋃ r, E.strand r '' Icc (0 : ℝ) 1 := fun z hz => by
    rw [← E.image_fst_figure]
    exact mem_image_of_mem _ hz
  have hpt : ∀ p ∈ ⋃ r, E.strand r '' Icc (0 : ℝ) 1, p.2.1 < c := fun p hp => by
    rw [← E.image_fst_figure] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    exact hE z hz
  rcases (⋃ r, E.strand r '' Icc (0 : ℝ) 1).eq_empty_or_nonempty with h0 | hne
  · refine ⟨c / 2, by linarith, by linarith, fun z hz => ?_⟩
    have := hmem z hz
    rw [h0] at this
    exact absurd this (notMem_empty _)
  · obtain ⟨p₀, hp₀, hmax⟩ := hK.exists_isMaxOn hne
      (continuous_fst.comp continuous_snd).continuousOn
    have h1 := hpt p₀ hp₀
    refine ⟨(max p₀.2.1 0 + c) / 2, ?_, ?_, fun z hz => ?_⟩
    · have := le_max_right p₀.2.1 0
      linarith
    · have : max p₀.2.1 0 < c := max_lt h1 hc
      linarith
    · have h2 : z.1.2.1 ≤ p₀.2.1 := hmax (hmem z hz)
      have h3 := le_max_left p₀.2.1 0
      have : max p₀.2.1 0 < c := max_lt h1 hc
      linarith

/-- **A tensor product of tangles of two diagrams side by side is a tangle of their union**,
after a rescaling of the width of the box. Let the ribbons of the diagram `P` be those of `E`
and of `G`, and let `f` be an increasing diffeomorphism of the line that is the identity on the
widths of the ribbons of `E` and the translation by `-1` on the widths, increased by `1`, of the
ribbons of `G`. If `T₁` is a tangle of `E`, `T₂` a tangle of `G` and `U` is `T₁` with `T₂`
placed to its right, then `U` rescaled by `f` is a tangle of `P`. -/
theorem isTangle_rescale_of_figure_eq_union {E : Diagram A₁ B₁} {G : Diagram A₂ B₂}
    {P : Diagram A B} (hfig : P.figure.1 = E.figure.1 ∪ G.figure.1) {u p : ℝ} {f : ℝ → ℝ}
    (hf : TangleB.IsIncrDiffeo f) (hf0 : f 0 = 0) (hp2 : p ≤ 2)
    (hl : ∀ t, t ≤ u → f t = t) (hr : ∀ t, p ≤ t → f t = t - 1)
    (hl' : ∀ t, t < u → deriv f t = 1) (hr' : ∀ t, p < t → deriv f t = 1)
    (hE : ∀ z ∈ E.figure.1, z.1.2.1 < u) (hG : ∀ z ∈ G.figure.1, p < z.1.2.1 + 1)
    {a₁ c₁ a₂ c₂ a c : ℕ} {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {U : FramedTangleB a c} (h₁ : E.IsTangle T₁) (h₂ : G.IsTangle T₂) (hU : T₁.IsTensor T₂ U) :
    P.IsTangle (U.rescale f (fun z => z) hf TangleB.isIncrDiffeo_id hf0 rfl) := by
  have hid : ∀ z : ℝ, deriv (fun z : ℝ => z) z = 1 := fun z => deriv_id _
  have key₁ : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.1 < u →
      (((f q.1.1, q.1.2.1, q.1.2.2), (deriv f q.1.1 * q.2.1, q.2.2.1,
        deriv (fun z : ℝ => z) q.1.2.2 * q.2.2.2)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) = q := by
    intro q hq
    rw [hl _ hq.le, hl' _ hq, hid, one_mul, one_mul]
  have key₂ : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), p < q.1.1 + 1 →
      (((f (q.1.1 + 1), q.1.2.1, q.1.2.2), (deriv f (q.1.1 + 1) * q.2.1, q.2.2.1,
        deriv (fun z : ℝ => z) q.1.2.2 * q.2.2.2)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) = q := by
    intro q hq
    rw [hr _ hq.le, hr' _ hq, hid, one_mul, one_mul, add_sub_cancel_right]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show f U.width = 1
    rw [hU.1.2.2.1, h₁.1, h₂.1, hr _ (by linarith)]
    norm_num
  · show U.height = 1
    rw [hU.1.2.1, h₁.2.1]
  · show (U.toTangleB.rescale f (fun z => z) hf TangleB.isIncrDiffeo_id hf0
      rfl).orientedCarrier = _
    rw [TangleB.orientedCarrier_rescale, hU.1.2.2.2, h₁.2.2.1, h₂.2.2.1, h₁.1, hfig]
    simp only [image_union, image_image]
    congr 1
    · refine image_congr fun z hz => ?_
      exact key₁ (toBox z.1, -toBoxL z.2.1) (hE z hz)
    · refine image_congr fun z hz => ?_
      have := key₂ (toBox z.1, -toBoxL z.2.1) (hG z hz)
      simpa using this
  · intro q hq
    rw [FramedTangleB.framing_rescale, hU.2, h₁.1] at hq
    obtain ⟨q₀, hq₀ | ⟨q₁, hq₁, rfl⟩, rfl⟩ := hq
    · obtain ⟨z, hz, rfl⟩ := h₁.2.2.2 q₀ hq₀
      refine ⟨z, ?_, key₁ (toBox z.1, toBoxL z.2.2.1) (hE z hz)⟩
      rw [hfig]
      exact Or.inl hz
    · obtain ⟨z, hz, rfl⟩ := h₂.2.2.2 q₁ hq₁
      refine ⟨z, ?_, ?_⟩
      · rw [hfig]
        exact Or.inr hz
      · have := key₂ (toBox z.1, toBoxL z.2.2.1) (hG z hz)
        simpa using this

/-- **The class of two diagrams side by side is a tensor product.** Let `E`, `G` and `P` be
diagrams without coupons between centred boundaries. If the ribbons of `E` lie on the side
`y < c` of a plane, those of `G` on the side `y > c`, and the ribbons of `P` are those of `E`
and of `G`, then the class of the tangles of `P` is a tensor product of the classes of `E` and
of `G`. -/
theorem isTensor_tangleClass_of_figure_eq_union {E : Diagram A₁ B₁} {G : Diagram A₂ B₂}
    {P : Diagram A B} (hfig : P.figure.1 = E.figure.1 ∪ G.figure.1) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hE : ∀ z ∈ E.figure.1, z.1.2.1 < c) (hG : ∀ z ∈ G.figure.1, c < z.1.2.1)
    (hE0 : E.graph.coupons = 0) (hG0 : G.graph.coupons = 0) (hP0 : P.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) (hA₁ : A₁.IsCentred) (hB₁ : B₁.IsCentred)
    (hA₂ : A₂.IsCentred) (hB₂ : B₂.IsCentred) :
    (E.tangleClass hE0 hA₁ hB₁).IsTensor (G.tangleClass hG0 hA₂ hB₂)
      (P.tangleClass hP0 hA hB) := by
  obtain ⟨u, hu0, huc, hEu⟩ := E.exists_lt_of_figure_lt hc0 hE
  obtain ⟨f, p, hf, hup, hpc, hl, hr, hl', hr'⟩ := exists_isIncrDiffeo_gap huc
  have h₁ := E.isTangle_tangle hE0 hA₁ hB₁
  have h₂ := G.isTangle_tangle hG0 hA₂ hB₂
  have hU := FramedTangleB.isTensor_tensor (E.tangle hE0 hA₁ hB₁) (G.tangle hG0 hA₂ hB₂)
    (h₁.2.1.trans h₂.2.1.symm)
  have hR := isTangle_rescale_of_figure_eq_union hfig hf (hl 0 hu0.le) (by linarith) hl hr hl'
    hr' hEu (fun z hz => by have := hG z hz; linarith) h₁ h₂ hU
  have hcl : (P.tangleClass hP0 hA hB).IsClassOf
      (FramedTangleB.tensor (E.tangle hE0 hA₁ hB₁) (G.tangle hG0 hA₂ hB₂)
        (h₁.2.1.trans h₂.2.1.symm)) :=
    (hR.isClassOf hP0 hA hB).of_freeEndIsotopic
      (FramedTangleB.isotopic_rescale _ _ _ _ _).symm.freeEndIsotopic
  exact ⟨_, _, _, _, _, _, _, _, _, h₁.isClassOf hE0 hA₁ hB₁, h₂.isClassOf hG0 hA₂ hB₂, hcl, hU⟩

end Class

section Value

open TangleB.RibbonCat Autonomous

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) {A B A₁ B₁ A₂ B₂ : Boundary V}

/-- **The value of two diagrams side by side is the tensor product of the values.** Let `E`,
`G` and `P` be diagrams without coupons between centred boundaries, `P` without annular
ribbons. If the ribbons of `E` lie on the side `y < c` of a plane, those of `G` on the side
`y > c`, the ribbons of `P` are those of `E` and of `G`, and the words of the bottom and of the
top of `P` are the concatenations of the words of `E` and of `G`, then the value of the class
of `P` is the tensor product of the values of the classes of `E` and of `G`, between the
comparisons of the products of the concatenations. -/
theorem cval_tangleClass_of_figure_eq_union {E : Diagram A₁ B₁} {G : Diagram A₂ B₂}
    {P : Diagram A B} (hfig : P.figure.1 = E.figure.1 ∪ G.figure.1) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hE : ∀ z ∈ E.figure.1, z.1.2.1 < c) (hG : ∀ z ∈ G.figure.1, c < z.1.2.1)
    (hE0 : E.graph.coupons = 0) (hG0 : G.graph.coupons = 0) (hP0 : P.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) (hA₁ : A₁.IsCentred) (hB₁ : B₁.IsCentred)
    (hA₂ : A₂.IsCentred) (hB₂ : B₂.IsCentred) (hann : ∀ r, P.graph.annular r = false)
    (hwA : A.colWord = A₁.colWord ++ A₂.colWord) (hwB : B.colWord = B₁.colWord ++ B₂.colWord) :
    (P.tangleClass hP0 hA hB).cval hθ A.colWord B.colWord =
      (castIso signedObj hwA).hom ≫ (appIso signedObj A₁.colWord A₂.colWord).hom ≫
        ((E.tangleClass hE0 hA₁ hB₁).cval hθ A₁.colWord B₁.colWord ⊗ₘ
          (G.tangleClass hG0 hA₂ hB₂).cval hθ A₂.colWord B₂.colWord) ≫
        (appIso signedObj B₁.colWord B₂.colWord).inv ≫ (castIso signedObj hwB).inv := by
  have key := TangleB.FramedHom.cval_of_isTensor hθ
    (isTensor_tangleClass_of_figure_eq_union hfig hc0 hc1 hE hG hE0 hG0 hP0 hA hB hA₁ hB₁ hA₂
      hB₂) (P.noCircles_tangleClass hP0 hA hB hann) (E.admits_tangleClass hE0 hA₁ hB₁)
    (G.admits_tangleClass hG0 hA₂ hB₂) hA₁.signs_eq.symm hB₁.signs_eq.symm hA₂.signs_eq.symm
    hB₂.signs_eq.symm
  rw [TangleB.FramedHom.cval_eq_castIso hθ _ hwA hwB, key]
  simp only [Category.assoc]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The diagram of vertical ribbons over a centred boundary is monotone in the plane of the
centres. -/
theorem isMonotone_cylinderDiagram {W : Boundary V} (hW : W.IsCentred) :
    W.cylinderDiagram.IsMonotone := by
  intro r s _
  obtain ⟨h1, h2⟩ := hW _ (W.nthPoint_mem r)
  refine ⟨h1, ?_, ?_⟩
  · show 0 < (W.nthPoint r).2.1.1
    rw [h2]
    exact one_pos
  · show (deriv (vsegment (W.nthPoint r).1 0 1) s).2.2 ≠ 0
    rw [deriv_vsegment]
    norm_num

/-- The class of the tangles of the diagram of vertical ribbons over a centred boundary has the
identity as value. -/
theorem cval_tangleClass_cylinderDiagram {W : Boundary V} (hW : W.IsCentred) :
    (W.cylinderDiagram.tangleClass rfl hW hW).cval hθ W.colWord W.colWord = 𝟙 _ :=
  TangleB.FramedHom.cval_of_isClassOf_strands hθ (TangleB.FramedHom.isClassOf_mk _ _)
    ((isMonotone_cylinderDiagram hW).isClassOf_strands rfl hW hW _ _) W.colWord
    hW.signs_eq.symm

/-- **Vertical ribbons added on the right.** Let `E` and `P` be diagrams without coupons between
centred boundaries, `P` without annular ribbons, and let `W` be a centred boundary. If the
ribbons of `E` lie on the side `y < c` of a plane, the points of `W` on the side `y > c`, and
the ribbons of `P` are those of `E` and the vertical ribbons over `W`, then the value of the
class of `P` is the value of the class of `E` whiskered by the product of the word of `W`. -/
theorem cval_tangleClass_union_cylinder {E : Diagram A₁ B₁} {W : Boundary V} {P : Diagram A B}
    (hfig : P.figure.1 = E.figure.1 ∪ W.cylinder.1) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hE : ∀ z ∈ E.figure.1, z.1.2.1 < c) (hW : ∀ a ∈ W.pts, c < a.1.2)
    (hE0 : E.graph.coupons = 0) (hP0 : P.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) (hA₁ : A₁.IsCentred) (hB₁ : B₁.IsCentred) (hW' : W.IsCentred)
    (hann : ∀ r, P.graph.annular r = false) (hwA : A.colWord = A₁.colWord ++ W.colWord)
    (hwB : B.colWord = B₁.colWord ++ W.colWord) :
    (P.tangleClass hP0 hA hB).cval hθ A.colWord B.colWord =
      (castIso signedObj hwA).hom ≫ (appIso signedObj A₁.colWord W.colWord).hom ≫
        (E.tangleClass hE0 hA₁ hB₁).cval hθ A₁.colWord B₁.colWord ▷
          listObj signedObj W.colWord ≫
        (appIso signedObj B₁.colWord W.colWord).inv ≫ (castIso signedObj hwB).inv := by
  have hfig' : P.figure.1 = E.figure.1 ∪ W.cylinderDiagram.figure.1 := by
    rw [W.figure_cylinderDiagram, hfig]
  rw [cval_tangleClass_of_figure_eq_union hθ hfig' hc0 hc1 hE
    (fun z hz => W.lt_of_mem_cylinderDiagram hW hz) hE0 rfl hP0
    hA hB hA₁ hB₁ hW' hW' hann hwA hwB, cval_tangleClass_cylinderDiagram hθ hW', tensorHom_id]

/-- **Vertical ribbons added on the left.** Let `G` and `P` be diagrams without coupons between
centred boundaries, `P` without annular ribbons, and let `W` be a centred boundary. If the
points of `W` lie on the side `y < c` of a line, the ribbons of `G` on the side `y > c` of the
plane over it, and the ribbons of `P` are the vertical ribbons over `W` and those of `G`, then
the value of the class of `P` is the value of the class of `G` whiskered by the product of the
word of `W`. -/
theorem cval_tangleClass_cylinder_union {G : Diagram A₂ B₂} {W : Boundary V} {P : Diagram A B}
    (hfig : P.figure.1 = W.cylinder.1 ∪ G.figure.1) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hW : ∀ a ∈ W.pts, a.1.2 < c) (hG : ∀ z ∈ G.figure.1, c < z.1.2.1)
    (hG0 : G.graph.coupons = 0) (hP0 : P.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) (hA₂ : A₂.IsCentred) (hB₂ : B₂.IsCentred) (hW' : W.IsCentred)
    (hann : ∀ r, P.graph.annular r = false) (hwA : A.colWord = W.colWord ++ A₂.colWord)
    (hwB : B.colWord = W.colWord ++ B₂.colWord) :
    (P.tangleClass hP0 hA hB).cval hθ A.colWord B.colWord =
      (castIso signedObj hwA).hom ≫ (appIso signedObj W.colWord A₂.colWord).hom ≫
        listObj signedObj W.colWord ◁
          (G.tangleClass hG0 hA₂ hB₂).cval hθ A₂.colWord B₂.colWord ≫
        (appIso signedObj W.colWord B₂.colWord).inv ≫ (castIso signedObj hwB).inv := by
  have hfig' : P.figure.1 = W.cylinderDiagram.figure.1 ∪ G.figure.1 := by
    rw [W.figure_cylinderDiagram, hfig]
  rw [cval_tangleClass_of_figure_eq_union hθ hfig' hc0 hc1
    (fun z hz => W.gt_of_mem_cylinderDiagram hW hz) hG rfl hG0
    hP0 hA hB hW' hW' hA₂ hB₂ hann hwA hwB, cval_tangleClass_cylinderDiagram hθ hW',
    id_tensorHom]

end Value

end Diagram

end RibbonGraphB

end
