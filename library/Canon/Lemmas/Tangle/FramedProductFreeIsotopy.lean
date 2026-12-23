/-
The product of framed tangles up to isotopy with free ends: the framed form of
`Canon.Lemmas.Tangle.ProductFreeIsotopy`.

Let a framed tangle be a product of two factors in normal form near the faces: vertical near
their end points (`TangleB.HasVerticalEnds`), with the framing `(0, -1, 0)` there
(`FramedTangleB.HasBlackboardEnds`).  If the factors are isotopic with free
ends to two framed tangles that can be stacked, the product is isotopic with free ends to a
product of two factors that are fixed-end isotopic to those two
(`FramedTangleB.IsProduct.exists_fixedEndIsotopic_factors`): the product is rescaled, and the
shears of the factors that stop their end points are glued across the junction.  With the
product on fixed-end isotopy classes (`Canon.Lemmas.Tangle.FramedProductIsotopy`) this gives
the product on classes up to isotopy with free ends (`FramedTangleB.IsProduct.freeEndIsotopic`).
-/
import Canon.Lemmas.Tangle.ProductFreeIsotopy
import Canon.Lemmas.Tangle.FramedProductIsotopy
import Canon.Lemmas.Tangle.FramedXShear

open Set Filter Topology
open scoped ContDiff

namespace FramedTangleB

variable {a c a' c' a₁ c₁ a₂ c₂ : ℕ}

/-- The point of a pair of the framing is a point of the tangle. -/
theorem exists_mem_orientedCarrier_of_mem_framing (T : FramedTangleB a c)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.framing) :
    ∃ v, (q.1, v) ∈ T.toTangleB.orientedCarrier := by
  rcases hq with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · exact ⟨_, T.toTangleB.mem_orientedCarrier_arc i ht one_pos⟩
  · exact ⟨_, T.toTangleB.mem_orientedCarrier_circle j t one_pos⟩

/-! ### Shearing a product -/

/-- **Shearing a product of framed tangles.**  Let `T` be a product of `S₁` and `S₂`, both in
normal form near the faces, and let horizontal shears of `S₁` and of `S₂` be given that do not
depend on the height near the junction and agree at the points of the junction.  Then some
horizontal shear carries `T` to a product of the two sheared framed tangles. -/
theorem IsProduct.exists_xShear {S₁ : FramedTangleB a₁ c₁} {S₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} (h : S₁.IsProduct S₂ T) (hv₁ : S₁.toTangleB.HasVerticalEnds)
    (hv₂ : S₂.toTangleB.HasVerticalEnds) (hb₁ : S₁.HasBlackboardEnds)
    (hb₂ : S₂.HasBlackboardEnds) {χ₁ χ₂ : ℝ × ℝ → ℝ} (h₁ : TangleB.IsXShear χ₁ S₁.width)
    (h₂ : TangleB.IsXShear χ₂ S₂.width) {δ : ℝ} (hδ : 0 < δ)
    (hlo : ∀ x z, z ≤ δ → χ₁ (x, z) = χ₁ (x, 0))
    (hhi : ∀ x z, S₂.height - δ ≤ z → χ₂ (x, z) = χ₂ (x, S₂.height))
    (hmatch : ∀ x v, ((x, 0, 0), v) ∈ S₁.toTangleB.orientedCarrier →
      χ₁ (x, 0) = χ₂ (x, S₂.height)) :
    ∃ (χ : ℝ × ℝ → ℝ) (hχ : TangleB.IsXShear χ T.width),
      (S₁.xShear χ₁ h₁).IsProduct (S₂.xShear χ₂ h₂) (T.xShear χ hχ) := by
  obtain ⟨hP, hfr⟩ := h
  obtain ⟨δ₁, hδ₁, hcol₁⟩ := hb₁.exists_pos_forall_mem_framing
  obtain ⟨δ₂, hδ₂, hcol₂⟩ := hb₂.exists_pos_forall_mem_framing
  obtain ⟨δ', hδ', hδ'δ, hδ'₁, hδ'₂⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ δ' ≤ δ₁ ∧ δ' ≤ δ₂ :=
    ⟨min δ (min δ₁ δ₂), lt_min hδ (lt_min hδ₁ hδ₂), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨χ, hχ, η, hη, hηδ, hFA, hFB, hP'⟩ := hP.exists_xShear_apply hv₁ hv₂ h₁ h₂ hδ'
    (fun x z hz => hlo x z (hz.trans hδ'δ)) (fun x z hz => hhi x z (by linarith)) hmatch
  refine ⟨χ, hχ, hP', ?_⟩
  rw [framing_xShear, framing_xShear, framing_xShear, hfr, image_union, image_image,
    image_image]
  congr 1
  · refine image_congr fun q hq => ?_
    obtain ⟨e1, e2⟩ := hFA q.1 q.2 (S₂.exists_mem_orientedCarrier_of_mem_framing hq) fun hlt => by
      rw [hcol₂ q hq (Or.inr (by linarith))]
    rw [e1, e2]
  · refine image_congr fun q hq => ?_
    obtain ⟨e1, e2⟩ := hFB q.1 q.2 (S₁.exists_mem_orientedCarrier_of_mem_framing hq) fun hlt => by
      rw [hcol₁ q hq (Or.inl (by linarith))]
    show (TangleB.xShearMap χ (q.1 + (0, 0, S₂.height)),
      TangleB.xShearVec χ (q.1 + (0, 0, S₂.height)) q.2) =
      (TangleB.xShearMap χ₁ q.1 + (0, 0, S₂.height), TangleB.xShearVec χ₁ q.1 q.2)
    rw [e1, e2]

/-! ### Rescaling a product -/

/-- **Rescaling a product of framed tangles.**  The image of a product of `S₁` and `S₂` under a
rescaling of its box is a product of the images of `S₁` and `S₂` under the rescalings of their
boxes with the same rescaling of the width; the rescaling `g₁` of the height of the upper
factor `S₁` is the rescaling `g` of the height of the product, read from the height of the
junction. -/
theorem IsProduct.rescale {S₁ : FramedTangleB a₁ c₁} {S₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} (h : S₁.IsProduct S₂ T) {f g g₁ : ℝ → ℝ}
    (hf : TangleB.IsIncrDiffeo f) (hg : TangleB.IsIncrDiffeo g) (hg₁ : TangleB.IsIncrDiffeo g₁)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hg₁0 : g₁ 0 = 0)
    (hgg : ∀ z, g₁ z = g (z + S₂.height) - g S₂.height) :
    (S₁.rescale f g₁ hf hg₁ hf0 hg₁0).IsProduct (S₂.rescale f g hf hg hf0 hg0)
      (T.rescale f g hf hg hf0 hg0) := by
  obtain ⟨hP, hfr⟩ := h
  have hd : ∀ z, deriv g₁ z = deriv g (z + S₂.height) := by
    intro z
    have e : g₁ = fun z => g (z + S₂.height) - g S₂.height := funext hgg
    have h1 : HasDerivAt (fun z : ℝ => z + S₂.height) 1 z := (hasDerivAt_id z).add_const _
    have h2 : HasDerivAt (fun z => g (z + S₂.height) - g S₂.height)
        (deriv g (z + S₂.height) * 1) z :=
      ((hg.hasDerivAt (z + S₂.height)).comp z h1).sub_const (g S₂.height)
    rw [e, h2.deriv, mul_one]
  refine ⟨hP.rescale hf hg hg₁ hf0 hg0 hg₁0 hgg, ?_⟩
  rw [framing_rescale, framing_rescale, framing_rescale, hfr, image_union, image_image,
    image_image]
  congr 1
  refine image_congr fun q _ => ?_
  show ((f (q.1 + (0, 0, S₂.height)).1, (q.1 + (0, 0, S₂.height)).2.1,
      g (q.1 + (0, 0, S₂.height)).2.2),
    (deriv f (q.1 + (0, 0, S₂.height)).1 * q.2.1, q.2.2.1,
      deriv g (q.1 + (0, 0, S₂.height)).2.2 * q.2.2.2)) =
    ((f q.1.1, q.1.2.1, g₁ q.1.2.2) + (0, 0, g S₂.height),
      (deriv f q.1.1 * q.2.1, q.2.2.1, deriv g₁ q.1.2.2 * q.2.2.2))
  have hp1 : (q.1 + (0, 0, S₂.height)).1 = q.1.1 := by simp
  have hp2 : (q.1 + (0, 0, S₂.height)).2.1 = q.1.2.1 := by simp
  have hp3 : (q.1 + (0, 0, S₂.height)).2.2 = q.1.2.2 + S₂.height := by simp
  rw [hp1, hp2, hp3, hd, hgg]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl
  · simp
  · simp
  · simp

/-! ### From isotopies with free ends of the factors to fixed-end isotopies -/

/-- **A product whose factors move with free ends.**  Let the framed tangle `T` be a product of
`S₁` and `S₂`, both in normal form near the faces, and let `S₁'` and `S₂'` be the factors of a
product.  If `S₁` is isotopic with free ends to `S₁'` and `S₂` to `S₂'`, then `T` is isotopic
with free ends to a product of two framed tangles in normal form near the faces that are
fixed-end isotopic to `S₁'` and to `S₂'`.

The product is first rescaled so that its factors lie in the boxes of `S₁'` and `S₂'`; then
horizontal shears of the two factors that turn the isotopies with free ends into fixed-end
isotopies are glued across the junction, where the product consists of vertical segments with
the framing `(0, -1, 0)`. -/
theorem IsProduct.exists_fixedEndIsotopic_factors {S₁ S₁' : FramedTangleB a₁ c₁}
    {S₂ S₂' : FramedTangleB a₂ c₂} {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (h : S₁.IsProduct S₂ T) (h' : S₁'.IsProduct S₂' T') (hv₁ : S₁.toTangleB.HasVerticalEnds)
    (hv₂ : S₂.toTangleB.HasVerticalEnds) (hb₁ : S₁.HasBlackboardEnds)
    (hb₂ : S₂.HasBlackboardEnds) (i₁ : S₁.FreeEndIsotopic S₁') (i₂ : S₂.FreeEndIsotopic S₂') :
    ∃ (R₁ : FramedTangleB a₁ c₁) (R₂ : FramedTangleB a₂ c₂) (R : FramedTangleB a c),
      R₁.IsProduct R₂ R ∧ T.FreeEndIsotopic R ∧ R₁.FixedEndIsotopic S₁' ∧
      R₂.FixedEndIsotopic S₂' ∧ R₁.toTangleB.HasVerticalEnds ∧ R₂.toTangleB.HasVerticalEnds ∧
      R₁.HasBlackboardEnds ∧ R₂.HasBlackboardEnds := by
  -- the rescaling that carries the boxes of the factors onto those of `S₁'` and `S₂'`
  obtain ⟨f, g, g₁, hf, hg, hg₁, hf0, hg0, hg₁0, hfw, hg2, hg1, hgg⟩ :=
    TangleB.exists_isIncrDiffeo_stack S₂.width_pos S₂'.width_pos S₁.height_pos S₂.height_pos
      S₁'.height_pos S₂'.height_pos
  have hP := h.rescale hf hg hg₁ hf0 hg0 hg₁0 hgg
  have mv₁ : (S₁.rescale f g₁ hf hg₁ hf0 hg₁0).toTangleB.HasVerticalEnds :=
    hv₁.rescale hf hg₁ hf0 hg₁0
  have mv₂ : (S₂.rescale f g hf hg hf0 hg0).toTangleB.HasVerticalEnds :=
    hv₂.rescale hf hg hf0 hg0
  have mb₁ := hb₁.rescale hf hg₁ hf0 hg₁0
  have mb₂ := hb₂.rescale hf hg hf0 hg0
  have hw₁ : (S₁.rescale f g₁ hf hg₁ hf0 hg₁0).width = S₁'.width := by
    show f S₁.width = S₁'.width
    rw [h.1.width_eq, hfw, h'.1.width_eq]
  -- the shears that stop the end points of the factors
  obtain ⟨χ₁, hχ₁, hlo₁, hhi₁, j₁⟩ :=
    ((S₁.isotopic_rescale hf hg₁ hf0 hg₁0).freeEndIsotopic.symm.trans
      i₁).exists_xShear_fixedEndIsotopic hw₁ hg1
  obtain ⟨χ₂, hχ₂, hlo₂, hhi₂, j₂⟩ :=
    ((S₂.isotopic_rescale hf hg hf0 hg0).freeEndIsotopic.symm.trans
      i₂).exists_xShear_fixedEndIsotopic hfw hg2
  have hp₁ : 0 < (S₁.rescale f g₁ hf hg₁ hf0 hg₁0).height :=
    (S₁.rescale f g₁ hf hg₁ hf0 hg₁0).height_pos
  have hp₂ : 0 < (S₂.rescale f g hf hg hf0 hg0).height :=
    (S₂.rescale f g hf hg hf0 hg0).height_pos
  obtain ⟨δ, hδ, hδ₁, hδ₂⟩ : ∃ δ : ℝ, 0 < δ ∧
      δ ≤ (S₁.rescale f g₁ hf hg₁ hf0 hg₁0).height / 3 ∧
      δ ≤ (S₂.rescale f g hf hg hf0 hg0).height / 3 :=
    ⟨min ((S₁.rescale f g₁ hf hg₁ hf0 hg₁0).height / 3)
      ((S₂.rescale f g hf hg hf0 hg0).height / 3), lt_min (by linarith) (by linarith),
      min_le_left _ _, min_le_right _ _⟩
  -- the glued shear
  obtain ⟨χ, hχ, hR⟩ := hP.exists_xShear mv₁ mv₂ mb₁ mb₂ hχ₁ hχ₂ hδ
    (fun x z hz => hlo₁ x z (hz.trans hδ₁)) (fun x z hz => hhi₂ x z (by linarith))
    (TangleB.xShear_junction_eq hP.1.ends_iff h'.1.ends_iff (h₁ := hχ₁) (h₂ := hχ₂) j₁.toTangleB
      j₂.toTangleB)
  refine ⟨_, _, _, hR, ?_, j₁, j₂, ?_, ?_, mb₁.xShear hχ₁, mb₂.xShear hχ₂⟩
  · exact (T.isotopic_rescale hf hg hf0 hg0).freeEndIsotopic.trans (freeEndIsotopic_xShear _ hχ)
  · exact mv₁.xShear hχ₁ (δ := (S₁.rescale f g₁ hf hg₁ hf0 hg₁0).height / 3) (by linarith) hlo₁
      (fun x z hz => hhi₁ x z (by linarith))
  · exact mv₂.xShear hχ₂ (δ := (S₂.rescale f g hf hg hf0 hg0).height / 3) (by linarith) hlo₂
      (fun x z hz => hhi₂ x z (by linarith))

/-! ### The product on classes up to isotopy with free ends -/

/-- **The product of framed tangles is well defined up to isotopy with free ends.**  Let `T`
be a product of `S₁` and `S₂` and `T'` a product of `S₁'` and `S₂'`, the four factors being
framed tangles in normal form near the faces.  If `S₁` is isotopic
with free ends to `S₁'` and `S₂` to `S₂'`, then `T` is isotopic with free ends to a framed
tangle in the box of `T'` with the oriented image and the framing of `T'`.  The numbers of
components of `T` and `T'` are not assumed to agree. -/
theorem IsProduct.exists_freeEndIsotopic {S₁ S₁' : FramedTangleB a₁ c₁}
    {S₂ S₂' : FramedTangleB a₂ c₂} {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (h : S₁.IsProduct S₂ T) (h' : S₁'.IsProduct S₂' T')
    (hv₁ : S₁.toTangleB.HasVerticalEnds) (hv₁' : S₁'.toTangleB.HasVerticalEnds)
    (hv₂ : S₂.toTangleB.HasVerticalEnds) (hv₂' : S₂'.toTangleB.HasVerticalEnds)
    (hb₁ : S₁.HasBlackboardEnds) (hb₁' : S₁'.HasBlackboardEnds) (hb₂ : S₂.HasBlackboardEnds)
    (hb₂' : S₂'.HasBlackboardEnds) (i₁ : S₁.FreeEndIsotopic S₁')
    (i₂ : S₂.FreeEndIsotopic S₂') :
    ∃ T'' : FramedTangleB a c, T.FreeEndIsotopic T'' ∧ T''.width = T'.width ∧
      T''.height = T'.height ∧ T''.orientedCarrier = T'.orientedCarrier ∧
      T''.framing = T'.framing := by
  obtain ⟨R₁, R₂, R, hR, hTR, j₁, j₂, mv₁, mv₂, mb₁, mb₂⟩ :=
    h.exists_fixedEndIsotopic_factors h' hv₁ hv₂ hb₁ hb₂ i₁ i₂
  obtain ⟨T'', hiso, hoc, hfr⟩ :=
    hR.exists_fixedEndIsotopic h' mv₁ hv₁' mv₂ hv₂' mb₁ hb₁' mb₂ hb₂' j₁ j₂
  refine ⟨T'', hTR.trans hiso.isotopic.freeEndIsotopic, ?_, ?_, hoc, hfr⟩
  · rw [← hiso.toTangleB.width_eq, hR.1.width_right, h'.1.width_right]
    exact j₂.toTangleB.width_eq
  · rw [← hiso.toTangleB.height_eq, hR.1.height_eq, h'.1.height_eq, j₁.toTangleB.height_eq,
      j₂.toTangleB.height_eq]

/-- **The product of framed tangles is well defined up to isotopy with free ends.**  Let `T`
be a product of `S₁` and `S₂` and `T'` a product of `S₁'` and `S₂'`, the four factors being
framed tangles in normal form near the faces.  If `S₁` is isotopic
with free ends to `S₁'` and `S₂` to `S₂'`, then `T` is isotopic with free ends to `T'`. -/
theorem IsProduct.freeEndIsotopic {S₁ S₁' : FramedTangleB a₁ c₁}
    {S₂ S₂' : FramedTangleB a₂ c₂}
    {T T' : FramedTangleB a c} (h : S₁.IsProduct S₂ T) (h' : S₁'.IsProduct S₂' T')
    (hv₁ : S₁.toTangleB.HasVerticalEnds) (hv₁' : S₁'.toTangleB.HasVerticalEnds)
    (hv₂ : S₂.toTangleB.HasVerticalEnds) (hv₂' : S₂'.toTangleB.HasVerticalEnds)
    (hb₁ : S₁.HasBlackboardEnds) (hb₁' : S₁'.HasBlackboardEnds) (hb₂ : S₂.HasBlackboardEnds)
    (hb₂' : S₂'.HasBlackboardEnds) (i₁ : S₁.FreeEndIsotopic S₁')
    (i₂ : S₂.FreeEndIsotopic S₂') : T.FreeEndIsotopic T' := by
  obtain ⟨T'', hiso, hw, hh, hoc, hfr⟩ :=
    h.exists_freeEndIsotopic h' hv₁ hv₁' hv₂ hv₂' hb₁ hb₁' hb₂ hb₂' i₁ i₂
  exact hiso.trans (isReparam_of_orientedCarrier_eq_of_framing_eq hw hh hoc
    hfr).fixedEndIsotopic.isotopic.freeEndIsotopic

end FramedTangleB
