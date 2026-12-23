/-
The tensor product of framed tangles is well defined on isotopy classes: tensor products of
framed tangles that are fixed-end isotopic, isotopic, or isotopic with free ends are so related.
This is the framed form of `Canon.Lemmas.Tangle.TensorIsotopy`.
-/
import Canon.Lemmas.Tangle.FramedRound
import Canon.Lemmas.Tangle.FramedXShear
import Canon.Lemmas.Tangle.FramedProductIsotopy
import Canon.Lemmas.Tangle.TensorIsotopy

open Set Filter Topology
open scoped ContDiff

namespace FramedTangleB

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-! ### Two framed tangles side by side -/

/-- The point of a pair of the framing is a point of the tangle. -/
theorem fst_mem_carrier_of_mem_framing (T : FramedTangleB a c)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.framing) : q.1 ∈ T.carrier := by
  rcases hq with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  · exact Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)

/-- The framing vectors of the first arcs of two framed tangles side by side are those of the
left one. -/
theorem tensor_arcFrame_castAdd (T₁ : FramedTangleB a₁ c₁) (T₂ : FramedTangleB a₂ c₂)
    (h : T₁.height = T₂.height) (i : Fin a₁) :
    (tensor T₁ T₂ h).arcFrame (Fin.castAdd a₂ i) = T₁.arcFrame i :=
  Fin.append_left _ _ i

/-- The framing vectors of the last arcs of two framed tangles side by side are those of the
right one. -/
theorem tensor_arcFrame_natAdd (T₁ : FramedTangleB a₁ c₁) (T₂ : FramedTangleB a₂ c₂)
    (h : T₁.height = T₂.height) (i : Fin a₂) :
    (tensor T₁ T₂ h).arcFrame (Fin.natAdd a₁ i) = T₂.arcFrame i :=
  Fin.append_right _ _ i

/-- The framing vectors of the first closed components of two framed tangles side by side are
those of the left one. -/
theorem tensor_circleFrame_castAdd (T₁ : FramedTangleB a₁ c₁) (T₂ : FramedTangleB a₂ c₂)
    (h : T₁.height = T₂.height) (j : Fin c₁) :
    (tensor T₁ T₂ h).circleFrame (Fin.castAdd c₂ j) = T₁.circleFrame j :=
  Fin.append_left _ _ j

/-- The framing vectors of the last closed components of two framed tangles side by side are
those of the right one. -/
theorem tensor_circleFrame_natAdd (T₁ : FramedTangleB a₁ c₁) (T₂ : FramedTangleB a₂ c₂)
    (h : T₁.height = T₂.height) (j : Fin c₂) :
    (tensor T₁ T₂ h).circleFrame (Fin.natAdd c₁ j) = T₂.circleFrame j :=
  Fin.append_right _ _ j

/-- The framing of two framed tangles side by side consists of the framing of the left one and
of the framing of the right one moved to the right by the width of the left one. -/
theorem framing_tensor (T₁ : FramedTangleB a₁ c₁) (T₂ : FramedTangleB a₂ c₂)
    (h : T₁.height = T₂.height) :
    (tensor T₁ T₂ h).framing = T₁.framing ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (T₁.width, 0, 0), q.2)) '' T₂.framing := by
  have ha₁ : ∀ i t, (tensor T₁ T₂ h).arc (Fin.castAdd a₂ i) t = T₁.arc i t := fun i t =>
    congrFun (TangleB.tensor_arc_castAdd T₁.toTangleB T₂.toTangleB h i) t
  have ha₂ : ∀ i t, (tensor T₁ T₂ h).arc (Fin.natAdd a₁ i) t = T₂.arc i t + (T₁.width, 0, 0) :=
    fun i t => congrFun (TangleB.tensor_arc_natAdd T₁.toTangleB T₂.toTangleB h i) t
  have hc₁ : ∀ j t, (tensor T₁ T₂ h).circle (Fin.castAdd c₂ j) t = T₁.circle j t := fun j t =>
    congrFun (TangleB.tensor_circle_castAdd T₁.toTangleB T₂.toTangleB h j) t
  have hc₂ : ∀ j t, (tensor T₁ T₂ h).circle (Fin.natAdd c₁ j) t =
      T₂.circle j t + (T₁.width, 0, 0) :=
    fun j t => congrFun (TangleB.tensor_circle_natAdd T₁.toTangleB T₂.toTangleB h j) t
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · induction i using Fin.addCases with
      | left i =>
        rw [ha₁, tensor_arcFrame_castAdd]
        exact Or.inl (Or.inl ⟨i, t, ht, rfl⟩)
      | right i =>
        rw [ha₂, tensor_arcFrame_natAdd]
        exact Or.inr ⟨(T₂.arc i t, T₂.arcFrame i t), Or.inl ⟨i, t, ht, rfl⟩, rfl⟩
    · induction j using Fin.addCases with
      | left j =>
        rw [hc₁, tensor_circleFrame_castAdd]
        exact Or.inl (Or.inr ⟨j, t, rfl⟩)
      | right j =>
        rw [hc₂, tensor_circleFrame_natAdd]
        exact Or.inr ⟨(T₂.circle j t, T₂.circleFrame j t), Or.inr ⟨j, t, rfl⟩, rfl⟩
  · rintro ((⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩) | ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩)
    · exact Or.inl ⟨Fin.castAdd a₂ i, t, ht, by rw [ha₁, tensor_arcFrame_castAdd]⟩
    · exact Or.inr ⟨Fin.castAdd c₂ j, t, by rw [hc₁, tensor_circleFrame_castAdd]⟩
    · exact Or.inl ⟨Fin.natAdd a₁ i, t, ht, by rw [ha₂, tensor_arcFrame_natAdd]⟩
    · exact Or.inr ⟨Fin.natAdd c₁ j, t, by rw [hc₂, tensor_circleFrame_natAdd]⟩

/-- Two framed tangles side by side form a tensor product of the two. -/
theorem isTensor_tensor (T₁ : FramedTangleB a₁ c₁) (T₂ : FramedTangleB a₂ c₂)
    (h : T₁.height = T₂.height) : T₁.IsTensor T₂ (tensor T₁ T₂ h) :=
  ⟨TangleB.isTensor_tensor T₁.toTangleB T₂.toTangleB h, framing_tensor T₁ T₂ h⟩

/-- Tensor products of factors that agree up to reparametrisation agree up to
reparametrisation. -/
theorem IsTensor.isReparam {T₁ T₁' : FramedTangleB a₁ c₁} {T₂ T₂' : FramedTangleB a₂ c₂}
    {T T' : FramedTangleB a c} (h : T₁.IsTensor T₂ T) (h' : T₁'.IsTensor T₂' T')
    (h₁ : T₁.IsReparam T₁') (h₂ : T₂.IsReparam T₂') : T.IsReparam T' := by
  refine isReparam_of_pairs_subset (h.1.isReparam h'.1 h₁.toTangleB h₂.toTangleB) ?_
  have e : T'.framing = T.framing := by
    rw [h'.2, h.2, ← h₁.framing_eq, ← h₂.framing_eq, ← h₁.toTangleB.width_eq]
  exact e.le

/-! ### Families side by side -/

/-- Two smooth families of framed tangles of the same height, placed side by side, form a
smooth family. -/
theorem IsSmoothFamily.tensor {F₁ : ℝ → FramedTangleB a₁ c₁} {F₂ : ℝ → FramedTangleB a₂ c₂}
    (hF₁ : IsSmoothFamily F₁) (hF₂ : IsSmoothFamily F₂)
    (hh : ∀ s, (F₁ s).height = (F₂ s).height) :
    IsSmoothFamily fun s => tensor (F₁ s) (F₂ s) (hh s) := by
  refine ⟨hF₁.1.tensor hF₂.1 hh, fun i => ?_, fun j => ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      simp only [tensor_arcFrame_castAdd]
      exact hF₁.contDiff_arcFrame i
    | right i =>
      simp only [tensor_arcFrame_natAdd]
      exact hF₂.contDiff_arcFrame i
  · induction j using Fin.addCases with
    | left j =>
      simp only [tensor_circleFrame_castAdd]
      exact hF₁.contDiff_circleFrame j
    | right j =>
      simp only [tensor_circleFrame_natAdd]
      exact hF₂.contDiff_circleFrame j

/-! ### Fixed-end isotopy -/

/-- The tensor product of framed tangles is well defined on fixed-end isotopy classes: tensor
products of fixed-end isotopic factors are fixed-end isotopic.  The two isotopies are placed
side by side. -/
theorem IsTensor.fixedEndIsotopic {T₁ T₁' : FramedTangleB a₁ c₁} {T₂ T₂' : FramedTangleB a₂ c₂}
    {T T' : FramedTangleB (a₁ + a₂) (c₁ + c₂)} (h : T₁.IsTensor T₂ T) (h' : T₁'.IsTensor T₂' T')
    (h₁ : T₁.FixedEndIsotopic T₁') (h₂ : T₂.FixedEndIsotopic T₂') : T.FixedEndIsotopic T' := by
  obtain ⟨F₁, hF₁, hE₁, h10, h11⟩ := h₁
  obtain ⟨F₂, hF₂, hE₂, h20, h21⟩ := h₂
  have hh : ∀ s, (F₁ s).height = (F₂ s).height := fun s => by
    rw [hF₁.1.height_eq s 0, hF₂.1.height_eq s 0, ← h10.toTangleB.height_eq,
      ← h20.toTangleB.height_eq]
    exact h.1.height_eq
  exact ⟨fun s => tensor (F₁ s) (F₂ s) (hh s), hF₁.tensor hF₂ hh,
    hE₁.tensor hE₂ (fun s => hF₁.1.width_eq s 0) hh,
    h.isReparam (isTensor_tensor _ _ (hh 0)) h10 h20,
    (isTensor_tensor _ _ (hh 1)).isReparam h' h11 h21⟩

/-! ### Rescaling a tensor product -/

/-- Rescalings by equal maps are equal. -/
theorem rescale_congr (T : FramedTangleB a c) {f f' g g' : ℝ → ℝ} (hff : f = f') (hgg : g = g')
    (hf : TangleB.IsIncrDiffeo f) (hg : TangleB.IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf' : TangleB.IsIncrDiffeo f') (hg' : TangleB.IsIncrDiffeo g') (hf0' : f' 0 = 0)
    (hg0' : g' 0 = 0) : T.rescale f g hf hg hf0 hg0 = T.rescale f' g' hf' hg' hf0' hg0' := by
  subst hff
  subst hgg
  rfl

/-- Rescaling two framed tangles side by side.  If `f` agrees with `f₁` near the left tangle
and with `f₂`, moved to the right of the rescaled left box, near the right tangle, then the
rescaling of the tensor product by `f` and `g` is, up to reparametrisation, the tensor product
of the rescalings by `f₁`, `g` and by `f₂`, `g`. -/
theorem isReparam_rescale_tensor (T₁ : FramedTangleB a₁ c₁) (T₂ : FramedTangleB a₂ c₂)
    (hh : T₁.height = T₂.height) {f f₁ f₂ g : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f)
    (hf₁ : TangleB.IsIncrDiffeo f₁) (hf₂ : TangleB.IsIncrDiffeo f₂) (hg : TangleB.IsIncrDiffeo g)
    (hf0 : f 0 = 0) (hf₁0 : f₁ 0 = 0) (hf₂0 : f₂ 0 = 0) (hg0 : g 0 = 0)
    (h₁ : ∀ p ∈ T₁.carrier, f =ᶠ[𝓝 p.1] f₁)
    (h₂ : ∀ p ∈ T₂.carrier,
      f =ᶠ[𝓝 (p.1 + T₁.width)] fun x => f₂ (x - T₁.width) + f₁ T₁.width)
    (hw : f (T₁.width + T₂.width) = f₁ T₁.width + f₂ T₂.width)
    (hh' : (T₁.rescale f₁ g hf₁ hg hf₁0 hg0).height = (T₂.rescale f₂ g hf₂ hg hf₂0 hg0).height) :
    ((tensor T₁ T₂ hh).rescale f g hf hg hf0 hg0).IsReparam
      (tensor (T₁.rescale f₁ g hf₁ hg hf₁0 hg0) (T₂.rescale f₂ g hf₂ hg hf₂0 hg0) hh') := by
  have hd₂ : ∀ x : ℝ, deriv (fun x => f₂ (x - T₁.width) + f₁ T₁.width) (x + T₁.width) =
      deriv f₂ x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x - T₁.width) 1 (x + T₁.width) :=
      (hasDerivAt_id _).sub_const _
    have h2 : HasDerivAt f₂ (deriv f₂ x) (x + T₁.width - T₁.width) := by
      rw [add_sub_cancel_right]
      exact hf₂.hasDerivAt x
    have h3 := (h2.comp (x + T₁.width) h1).add_const (f₁ T₁.width)
    rw [mul_one] at h3
    exact h3.deriv
  refine isReparam_of_pairs_subset (TangleB.isReparam_rescale_tensor T₁.toTangleB T₂.toTangleB hh
    hf hf₁ hf₂ hg hf0 hf₁0 hf₂0 hg0 (fun p hp => (h₁ p hp).self_of_nhds)
    (fun p hp => by
      have e : f (p.1 + T₁.width) = f₂ (p.1 + T₁.width - T₁.width) + f₁ T₁.width :=
        (h₂ p hp).self_of_nhds
      rw [e, add_sub_cancel_right]) hw hh') ?_
  have e : (tensor (T₁.rescale f₁ g hf₁ hg hf₁0 hg0) (T₂.rescale f₂ g hf₂ hg hf₂0 hg0)
      hh').framing = ((tensor T₁ T₂ hh).rescale f g hf hg hf0 hg0).framing := by
    rw [framing_tensor, framing_rescale, framing_rescale, framing_rescale, framing_tensor,
      image_union, image_image, image_image]
    congr 1
    · refine image_congr fun q hq => ?_
      have hq := h₁ q.1 (T₁.fst_mem_carrier_of_mem_framing hq)
      rw [hq.self_of_nhds, hq.deriv_eq]
    · refine image_congr fun q hq => ?_
      have hq := h₂ q.1 (T₂.fst_mem_carrier_of_mem_framing hq)
      have e1 : f (q.1.1 + T₁.width) = f₂ q.1.1 + f₁ T₁.width := by
        have e : f (q.1.1 + T₁.width) = f₂ (q.1.1 + T₁.width - T₁.width) + f₁ T₁.width :=
          hq.self_of_nhds
        rw [e, add_sub_cancel_right]
      have e2 : deriv f (q.1.1 + T₁.width) = deriv f₂ q.1.1 := by
        rw [hq.deriv_eq, hd₂]
      show ((f₂ q.1.1, q.1.2.1, g q.1.2.2) + (f₁ T₁.width, 0, 0),
          (deriv f₂ q.1.1 * q.2.1, q.2.2.1, deriv g q.1.2.2 * q.2.2.2)) =
        ((f (q.1 + (T₁.width, 0, 0)).1, (q.1 + (T₁.width, 0, 0)).2.1,
          g (q.1 + (T₁.width, 0, 0)).2.2),
          (deriv f (q.1 + (T₁.width, 0, 0)).1 * q.2.1, q.2.2.1,
            deriv g (q.1 + (T₁.width, 0, 0)).2.2 * q.2.2.2))
      have hp1 : (q.1 + (T₁.width, 0, 0)).1 = q.1.1 + T₁.width := rfl
      have hp2 : (q.1 + (T₁.width, 0, 0)).2.1 = q.1.2.1 := by simp
      have hp3 : (q.1 + (T₁.width, 0, 0)).2.2 = q.1.2.2 := by simp
      rw [hp1, hp2, hp3, e1, e2]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl
      · rfl
      · simp
      · simp
  exact e.le

/-- Two rescalings of a framed tangle with the same rescaling of the width, whose rescalings of
the height give boxes of the same height, are fixed-end isotopic. -/
theorem fixedEndIsotopic_rescale_of_height_eq (T : FramedTangleB a c) {f g₁ g₂ : ℝ → ℝ}
    (hf : TangleB.IsIncrDiffeo f) (hg₁ : TangleB.IsIncrDiffeo g₁) (hg₂ : TangleB.IsIncrDiffeo g₂)
    (hf0 : f 0 = 0) (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0) (hh : g₁ T.height = g₂ T.height) :
    (T.rescale f g₁ hf hg₁ hf0 hg₁0).FixedEndIsotopic (T.rescale f g₂ hf hg₂ hf0 hg₂0) := by
  have hk : TangleB.IsIncrDiffeo fun z => g₂ (Function.invFun g₁ z) := hg₂.comp hg₁.invFun
  have hk0 : g₂ (Function.invFun g₁ 0) = 0 := by
    rw [hg₁.invFun_zero hg₁0, hg₂0]
  have hkh : g₂ (Function.invFun g₁ (T.rescale f g₁ hf hg₁ hf0 hg₁0).height) =
      (T.rescale f g₁ hf hg₁ hf0 hg₁0).height := by
    show g₂ (Function.invFun g₁ (g₁ T.height)) = g₁ T.height
    rw [hg₁.invFun_apply, hh]
  have key := fixedEndIsotopic_rescale_of_fixed (T.rescale f g₁ hf hg₁ hf0 hg₁0)
    TangleB.isIncrDiffeo_id hk rfl hk0 rfl hkh (fun i => ⟨rfl, rfl⟩)
  have e : (T.rescale f g₁ hf hg₁ hf0 hg₁0).rescale (fun x => x)
      (fun z => g₂ (Function.invFun g₁ z)) TangleB.isIncrDiffeo_id hk rfl hk0 =
      T.rescale f g₂ hf hg₂ hf0 hg₂0 := by
    rw [rescale_rescale T hf hg₁ hf0 hg₁0 TangleB.isIncrDiffeo_id hk rfl hk0 hf0
      (by rw [hg₁0]; exact hk0)]
    exact rescale_congr T rfl (funext fun t => by rw [hg₁.invFun_apply]) _ _ _ _ _ _ _ _
  rw [e] at key
  exact key

/-- A tensor product of rescalings of two framed tangles is isotopic to the tensor product of
the framed tangles.  The two rescalings of the widths are glued to one rescaling of the width
of the tensor product, and the two rescalings of the heights are joined by a fixed-end
isotopy. -/
theorem IsTensor.isotopic_of_isRescaling {T₁ R₁ : FramedTangleB a₁ c₁}
    {T₂ R₂ : FramedTangleB a₂ c₂} {T R : FramedTangleB (a₁ + a₂) (c₁ + c₂)}
    (h : T₁.IsTensor T₂ T) (hR : R₁.IsTensor R₂ R) (h₁ : T₁.IsRescaling R₁)
    (h₂ : T₂.IsRescaling R₂) : T.IsotopicB R := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hf₁0, hg₁0, rfl⟩ := h₁.exists_eq_rescale
  obtain ⟨f₂, g₂, hf₂, hg₂, hf₂0, hg₂0, rfl⟩ := h₂.exists_eq_rescale
  have hh : T₁.height = T₂.height := h.1.height_eq
  have hH : g₁ T₂.height = g₂ T₂.height := by
    have e : g₁ T₁.height = g₂ T₂.height := hR.1.height_eq
    rw [hh] at e
    exact e
  -- the two rescalings of the widths, glued between the two tangles
  obtain ⟨δ₁, hδ₁, hδ₁w, hm₁⟩ := T₁.toTangleB.exists_margin
  obtain ⟨δ₂, hδ₂, hδ₂w, hm₂⟩ := T₂.toTangleB.exists_margin
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₁ ∧ δ < δ₂ :=
    ⟨min δ₁ δ₂ / 2, half_pos (lt_min hδ₁ hδ₂),
      (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _),
      (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)⟩
  obtain ⟨f, hf, hfa, hfb⟩ := hf₁.exists_glue (hf₂.shift T₁.width (f₁ T₁.width))
    (a := T₁.width - δ) (b := T₁.width + δ) (by linarith) (by
      have e1 : f₁ (T₁.width - δ) < f₁ T₁.width := hf₁.strictMono (by linarith)
      have e2 : 0 < f₂ (T₁.width + δ - T₁.width) := by
        rw [add_sub_cancel_left, ← hf₂0]
        exact hf₂.strictMono hδ0
      linarith)
  have hf0 : f 0 = 0 := by
    rw [hfa 0 (by linarith), hf₁0]
  -- the rescaled tensor product is the tensor product of the rescaled factors
  have hh' : (T₁.rescale f₁ g₁ hf₁ hg₁ hf₁0 hg₁0).height =
      (T₂.rescale f₂ g₁ hf₂ hg₁ hf₂0 hg₁0).height := congrArg g₁ hh
  have r1 : (T.rescale f g₁ hf hg₁ hf0 hg₁0).IsReparam
      ((tensor T₁ T₂ hh).rescale f g₁ hf hg₁ hf0 hg₁0) :=
    (h.isReparam (isTensor_tensor T₁ T₂ hh) (IsReparam.refl _) (IsReparam.refl _)).rescale
      hf hg₁ hf0 hg₁0
  have r2 := isReparam_rescale_tensor T₁ T₂ hh hf hf₁ hf₂ hg₁ hf0 hf₁0 hf₂0 hg₁0
    (fun p hp => by
      have hp1 : p.1 < T₁.width - δ := by linarith [(hm₁ p hp).2]
      exact eventually_of_mem (Iio_mem_nhds hp1) fun x hx => hfa x (le_of_lt hx))
    (fun p hp => by
      have hp1 : T₁.width + δ < p.1 + T₁.width := by linarith [(hm₂ p hp).1]
      exact eventually_of_mem (Ioi_mem_nhds hp1) fun x hx => hfb x (le_of_lt hx))
    (by rw [hfb _ (by linarith), add_sub_cancel_left, add_comm]) hh'
  -- the two rescalings of the height of the second factor
  have r4 : (T₂.rescale f₂ g₁ hf₂ hg₁ hf₂0 hg₁0).FixedEndIsotopic
      (T₂.rescale f₂ g₂ hf₂ hg₂ hf₂0 hg₂0) :=
    fixedEndIsotopic_rescale_of_height_eq T₂ hf₂ hg₁ hg₂ hf₂0 hg₁0 hg₂0 hH
  exact ⟨_, isRescaling_rescale T hf hg₁ hf0 hg₁0,
    (r1.trans r2).fixedEndIsotopic.trans
      ((isTensor_tensor _ _ hh').fixedEndIsotopic hR (FixedEndIsotopic.refl _) r4)⟩

/-! ### Isotopy and isotopy with free ends -/

/-- The tensor product of framed tangles is well defined on isotopy classes: tensor products
of isotopic factors are isotopic. -/
theorem IsTensor.isotopic {T₁ T₁' : FramedTangleB a₁ c₁} {T₂ T₂' : FramedTangleB a₂ c₂}
    {T T' : FramedTangleB (a₁ + a₂) (c₁ + c₂)} (h : T₁.IsTensor T₂ T) (h' : T₁'.IsTensor T₂' T')
    (h₁ : T₁.IsotopicB T₁') (h₂ : T₂.IsotopicB T₂') : T.IsotopicB T' := by
  obtain ⟨R₁, hr₁, hi₁⟩ := h₁
  obtain ⟨R₂, hr₂, hi₂⟩ := h₂
  have hh : R₁.height = R₂.height := by
    rw [hi₁.toTangleB.height_eq, hi₂.toTangleB.height_eq]
    exact h'.1.height_eq
  obtain ⟨Q, hQ, hQR⟩ := h.isotopic_of_isRescaling (isTensor_tensor R₁ R₂ hh) hr₁ hr₂
  exact ⟨Q, hQ, hQR.trans ((isTensor_tensor R₁ R₂ hh).fixedEndIsotopic h' hi₁ hi₂)⟩

/-- **The tensor product of framed tangles is well defined up to isotopy with free ends**:
tensor products of factors that are isotopic with free ends are isotopic with free ends. -/
theorem IsTensor.freeEndIsotopic {T₁ T₁' : FramedTangleB a₁ c₁} {T₂ T₂' : FramedTangleB a₂ c₂}
    {T T' : FramedTangleB (a₁ + a₂) (c₁ + c₂)} (h : T₁.IsTensor T₂ T) (h' : T₁'.IsTensor T₂' T')
    (h₁ : T₁.FreeEndIsotopic T₁') (h₂ : T₂.FreeEndIsotopic T₂') : T.FreeEndIsotopic T' := by
  obtain ⟨R₁, hr₁, F₁, hF₁, h10, h11⟩ := h₁
  obtain ⟨R₂, hr₂, F₂, hF₂, h20, h21⟩ := h₂
  have hh : ∀ s, (F₁ s).height = (F₂ s).height := fun s => by
    rw [hF₁.1.height_eq s 1, hF₂.1.height_eq s 1, h11.toTangleB.height_eq,
      h21.toTangleB.height_eq]
    exact h'.1.height_eq
  have hR : R₁.height = R₂.height := by
    rw [h10.toTangleB.height_eq, h20.toTangleB.height_eq]
    exact hh 0
  have s1 : T.FreeEndIsotopic (tensor R₁ R₂ hR) :=
    (h.isotopic_of_isRescaling (isTensor_tensor R₁ R₂ hR) hr₁ hr₂).freeEndIsotopic
  have s2 : (tensor R₁ R₂ hR).FreeEndIsotopic T' :=
    ⟨_, IsRescaling.refl _, fun s => tensor (F₁ s) (F₂ s) (hh s), hF₁.tensor hF₂ hh,
      (isTensor_tensor _ _ hR).isReparam (isTensor_tensor _ _ (hh 0)) h10 h20,
      (isTensor_tensor _ _ (hh 1)).isReparam h' h11 h21⟩
  exact s1.trans s2

end FramedTangleB
