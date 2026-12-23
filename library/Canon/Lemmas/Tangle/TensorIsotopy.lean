/-
The tensor product of tangles is well defined on isotopy classes: tensor products of tangles
that are fixed-end isotopic, isotopic, or isotopic with free ends are so related.
-/
import Canon.Lemmas.Tangle.Product
import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.Family
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Analysis.ReparamGluing

/-!
# The tensor product on isotopy classes of tangles

Placing two isotopies side by side gives an isotopy of the tensor products
(`TangleB.IsTensor.fixedEndIsotopic`). When the boxes of the factors are rescaled first, the two
rescalings of the widths are glued to one rescaling of the width of the tensor product, and the
two rescalings of the heights are joined by a fixed-end isotopy; this gives the same for isotopy
(`TangleB.IsTensor.isotopic`) and for isotopy with free ends (`TangleB.IsTensor.freeEndIsotopic`).
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

/-! ### Gluing increasing diffeomorphisms of the line -/

/-- Two increasing diffeomorphisms of the line can be glued: if `a < b` and `f₁ a < f₂ b`, some
increasing diffeomorphism agrees with `f₁` on `(-∞, a]` and with `f₂` on `[b, ∞)`. -/
theorem IsIncrDiffeo.exists_glue {f₁ f₂ : ℝ → ℝ} (h₁ : IsIncrDiffeo f₁) (h₂ : IsIncrDiffeo f₂)
    {a b : ℝ} (hab : a < b) (h : f₁ a < f₂ b) :
    ∃ f : ℝ → ℝ, IsIncrDiffeo f ∧ (∀ x ≤ a, f x = f₁ x) ∧ ∀ x, b ≤ x → f x = f₂ x := by
  obtain ⟨φ, hφc, hφd, hφa, hφb⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between hab
    (Eventually.of_forall fun t => h₁.contDiff.contDiffAt)
    (Eventually.of_forall fun t => h₂.contDiff.contDiffAt) h (h₁.deriv_pos a) (h₂.deriv_pos b)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun x => if x ≤ a then f₁ x else if x ≤ b then φ x else f₂ x :=
    ⟨_, rfl⟩
  have hfa : ∀ x ≤ a, f x = f₁ x := fun x hx => by rw [hf]; exact if_pos hx
  have hfm : ∀ x, a < x → x ≤ b → f x = φ x := fun x hx hx' => by
    rw [hf]
    simp only [if_neg (not_le.2 hx), if_pos hx']
  have hfb : ∀ x, b ≤ x → f x = f₂ x := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hlt
    · rw [hfm _ hab le_rfl]
      exact hφb.self_of_nhds
    · rw [hf]
      simp only [if_neg (not_le.2 (hab.trans hlt)), if_neg (not_le.2 hlt)]
  -- near every point the glued function is one of the three smooth functions
  have hloc : ∀ x, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ f =ᶠ[𝓝 x] g := by
    intro x
    rcases lt_trichotomy x a with hx | rfl | hx
    · exact ⟨f₁, h₁.contDiff, h₁.deriv_pos,
        eventually_of_mem (Iio_mem_nhds hx) fun t ht => hfa t (le_of_lt ht)⟩
    · refine ⟨f₁, h₁.contDiff, h₁.deriv_pos, ?_⟩
      filter_upwards [hφa, Iio_mem_nhds hab] with t ht htb
      by_cases hta : t ≤ x
      · exact hfa t hta
      · rw [hfm t (not_le.1 hta) (le_of_lt htb)]
        exact ht
    · rcases lt_trichotomy x b with hxb | rfl | hxb
      · refine ⟨φ, hφc, hφd, ?_⟩
        filter_upwards [Ioi_mem_nhds hx, Iio_mem_nhds hxb] with t h1 h2
        exact hfm t h1 (le_of_lt h2)
      · refine ⟨f₂, h₂.contDiff, h₂.deriv_pos, ?_⟩
        filter_upwards [hφb, Ioi_mem_nhds hab] with t ht hta
        by_cases htb : t ≤ x
        · rw [hfm t hta htb]
          exact ht
        · exact hfb t (le_of_lt (not_le.1 htb))
      · exact ⟨f₂, h₂.contDiff, h₂.deriv_pos,
          eventually_of_mem (Ioi_mem_nhds hxb) fun t ht => hfb t (le_of_lt ht)⟩
  have hcont : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun x => by
    obtain ⟨g, hg, -, he⟩ := hloc x
    exact hg.contDiffAt.congr_of_eventuallyEq he
  have hderiv : ∀ x, 0 < deriv f x := fun x => by
    obtain ⟨g, -, hgd, he⟩ := hloc x
    rw [he.deriv_eq]
    exact hgd x
  refine ⟨f, ⟨hcont, hderiv, fun y => ?_⟩, hfa, hfb⟩
  rcases le_total y (f₁ a) with hy | hy
  · obtain ⟨x, rfl⟩ := h₁.surjective y
    exact ⟨x, hfa x (h₁.strictMono.le_iff_le.1 hy)⟩
  · rcases le_total (f₂ b) y with hy' | hy'
    · obtain ⟨x, rfl⟩ := h₂.surjective y
      exact ⟨x, hfb x (h₂.strictMono.le_iff_le.1 hy')⟩
    · have hy0 : y ∈ Icc (f a) (f b) := by
        rw [hfa a le_rfl, hfb b le_rfl]
        exact ⟨hy, hy'⟩
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab.le hcont.continuous.continuousOn hy0
      exact ⟨x, hx⟩

/-- An increasing diffeomorphism of the line, moved to the right by `u` and up by `v`, is an
increasing diffeomorphism. -/
theorem IsIncrDiffeo.shift {f : ℝ → ℝ} (hf : IsIncrDiffeo f) (u v : ℝ) :
    IsIncrDiffeo fun x => f (x - u) + v := by
  have hd : ∀ x, HasDerivAt (fun x => f (x - u) + v) (deriv f (x - u)) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => x - u) 1 x := (hasDerivAt_id x).sub_const u
    simpa using ((hf.hasDerivAt (x - u)).comp x h1).add_const v
  refine ⟨(hf.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const, fun x => ?_,
    fun y => ?_⟩
  · rw [(hd x).deriv]
    exact hf.deriv_pos _
  · obtain ⟨x, hx⟩ := hf.surjective (y - v)
    exact ⟨x + u, by simp [hx]⟩

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-! ### The side walls -/

/-- The image of a tangle keeps a positive distance from the two side walls `x = 0` and
`x = width` of its box. -/
theorem exists_margin (T : TangleB a c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ T.width ∧ ∀ p ∈ T.carrier, δ ≤ p.1 ∧ p.1 ≤ T.width - δ := by
  have hmem : ∀ p ∈ T.carrier, p.1 ∈ Ioo (0 : ℝ) T.width := by
    intro p hp
    rcases hp with hp | hp
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact T.arc_fst_mem_Ioo i ht
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact T.circle_fst_mem_Ioo j t
  rcases T.carrier.eq_empty_or_nonempty with he | hne
  · exact ⟨T.width, T.width_pos, le_rfl, fun p hp => absurd hp (by rw [he]; exact notMem_empty p)⟩
  · obtain ⟨p₀, hp₀, hmin⟩ := T.isCompact_carrier.exists_isMinOn hne
      (continuous_fst.continuousOn)
    obtain ⟨p₁, hp₁, hmax⟩ := T.isCompact_carrier.exists_isMaxOn hne
      (continuous_fst.continuousOn)
    refine ⟨min p₀.1 (T.width - p₁.1), lt_min (hmem p₀ hp₀).1 (sub_pos.2 (hmem p₁ hp₁).2),
      (min_le_left _ _).trans (hmem p₀ hp₀).2.le,
      fun p hp => ⟨(min_le_left _ _).trans (hmin hp), ?_⟩⟩
    have h1 : p.1 ≤ p₁.1 := hmax hp
    have h2 := min_le_right p₀.1 (T.width - p₁.1)
    linarith

/-! ### Tensor products up to reparametrisation -/

/-- Tensor products of factors that agree up to reparametrisation agree up to
reparametrisation. -/
theorem IsTensor.isReparam {T₁ T₁' : TangleB a₁ c₁} {T₂ T₂' : TangleB a₂ c₂} {T T' : TangleB a c}
    (h : IsTensor T₁ T₂ T) (h' : IsTensor T₁' T₂' T') (h₁ : T₁.IsReparam T₁')
    (h₂ : T₂.IsReparam T₂') : T.IsReparam T' :=
  have hu := h.unique ((isTensor_congr h₁ h₂ (IsReparam.refl T')).2 h')
  isReparam_of_orientedCarrier_eq hu.1 hu.2.1 hu.2.2

/-! ### Families side by side -/

/-- Two smooth families of tangles of the same height, placed side by side, form a smooth
family. -/
theorem IsSmoothFamily.tensor {F₁ : ℝ → TangleB a₁ c₁} {F₂ : ℝ → TangleB a₂ c₂}
    (hF₁ : IsSmoothFamily F₁) (hF₂ : IsSmoothFamily F₂) (hh : ∀ s, (F₁ s).height = (F₂ s).height) :
    IsSmoothFamily fun s => tensor (F₁ s) (F₂ s) (hh s) := by
  have hw : ∀ s, (F₁ s).width = (F₁ 0).width := fun s => hF₁.width_eq s 0
  refine IsSmoothFamily.of_forall (fun s => ?_) (fun s => ?_) (fun i => ?_) (fun j => ?_)
  · simp only [tensor_width, hF₁.width_eq s 0, hF₂.width_eq s 0]
  · simp only [tensor_height, hF₁.height_eq s 0]
  · induction i using Fin.addCases with
    | left i => simpa using hF₁.contDiff_arc i
    | right i =>
      simp only [tensor_arc_natAdd, hw]
      exact (hF₂.contDiff_arc i).add contDiff_const
  · induction j using Fin.addCases with
    | left j => simpa using hF₁.contDiff_circle j
    | right j =>
      simp only [tensor_circle_natAdd, hw]
      exact (hF₂.contDiff_circle j).add contDiff_const

/-- Two families of tangles with fixed end points, the first in a fixed box, placed side by
side, form a family with fixed end points. -/
theorem HasFixedEnds.tensor {F₁ : ℝ → TangleB a₁ c₁} {F₂ : ℝ → TangleB a₂ c₂}
    (hE₁ : HasFixedEnds F₁) (hE₂ : HasFixedEnds F₂) (hw : ∀ s, (F₁ s).width = (F₁ 0).width)
    (hh : ∀ s, (F₁ s).height = (F₂ s).height) :
    HasFixedEnds fun s => tensor (F₁ s) (F₂ s) (hh s) := by
  refine HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_)
  · induction i using Fin.addCases with
    | left i => simpa using hE₁.arc_zero s 0 i
    | right i => simp only [tensor_arc_natAdd, hw s, hE₂.arc_zero s 0 i]
  · induction i using Fin.addCases with
    | left i => simpa using hE₁.arc_one s 0 i
    | right i => simp only [tensor_arc_natAdd, hw s, hE₂.arc_one s 0 i]

/-! ### Fixed-end isotopy -/

/-- The tensor product is well defined on fixed-end isotopy classes: tensor products of
fixed-end isotopic factors are fixed-end isotopic. The two isotopies are placed side by side. -/
theorem IsTensor.fixedEndIsotopic {T₁ T₁' : TangleB a₁ c₁} {T₂ T₂' : TangleB a₂ c₂}
    {T T' : TangleB (a₁ + a₂) (c₁ + c₂)} (h : IsTensor T₁ T₂ T) (h' : IsTensor T₁' T₂' T')
    (h₁ : T₁.FixedEndIsotopic T₁') (h₂ : T₂.FixedEndIsotopic T₂') : T.FixedEndIsotopic T' := by
  obtain ⟨F₁, hF₁, hE₁, h10, h11⟩ := h₁
  obtain ⟨F₂, hF₂, hE₂, h20, h21⟩ := h₂
  have hh : ∀ s, (F₁ s).height = (F₂ s).height := fun s => by
    rw [hF₁.height_eq s 0, hF₂.height_eq s 0, ← h10.height_eq, ← h20.height_eq]
    exact h.height_eq
  exact ⟨fun s => tensor (F₁ s) (F₂ s) (hh s), hF₁.tensor hF₂ hh,
    hE₁.tensor hE₂ (fun s => hF₁.width_eq s 0) hh,
    h.isReparam (isTensor_tensor _ _ (hh 0)) h10 h20,
    (isTensor_tensor _ _ (hh 1)).isReparam h' h11 h21⟩

/-! ### Rescaling a tensor product -/

/-- Rescaling two tangles side by side. If `f` agrees with `f₁` on the left tangle and with
`f₂`, moved to the right of the rescaled left box, on the right tangle, then the rescaling of
the tensor product by `f` and `g` is, up to reparametrisation, the tensor product of the
rescalings by `f₁`, `g` and by `f₂`, `g`. -/
theorem isReparam_rescale_tensor (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (hh : T₁.height = T₂.height) {f f₁ f₂ g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hf₁ : IsIncrDiffeo f₁) (hf₂ : IsIncrDiffeo f₂) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0)
    (hf₁0 : f₁ 0 = 0) (hf₂0 : f₂ 0 = 0) (hg0 : g 0 = 0)
    (h₁ : ∀ p ∈ T₁.carrier, f p.1 = f₁ p.1)
    (h₂ : ∀ p ∈ T₂.carrier, f (p.1 + T₁.width) = f₂ p.1 + f₁ T₁.width)
    (hw : f (T₁.width + T₂.width) = f₁ T₁.width + f₂ T₂.width)
    (hh' : (T₁.rescale f₁ g hf₁ hg hf₁0 hg0).height = (T₂.rescale f₂ g hf₂ hg hf₂0 hg0).height) :
    ((tensor T₁ T₂ hh).rescale f g hf hg hf0 hg0).IsReparam
      (tensor (T₁.rescale f₁ g hf₁ hg hf₁0 hg0) (T₂.rescale f₂ g hf₂ hg hf₂0 hg0) hh') := by
  have harc₁ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T₁.arc i t ∈ T₁.carrier := fun i t ht =>
    Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  have harc₂ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T₂.arc i t ∈ T₂.carrier := fun i t ht =>
    Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  have hcirc₁ : ∀ j t, T₁.circle j t ∈ T₁.carrier := fun j t =>
    Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)
  have hcirc₂ : ∀ j t, T₂.circle j t ∈ T₂.carrier := fun j t =>
    Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)
  refine isReparam_of_eqOn hw rfl (fun i t ht => ?_) (fun j t => ?_)
  · induction i using Fin.addCases with
    | left i =>
      rw [tensor_arc_castAdd]
      show (f₁ (T₁.arc i t).1, (T₁.arc i t).2.1, g (T₁.arc i t).2.2) =
        (f ((tensor T₁ T₂ hh).arc (Fin.castAdd a₂ i) t).1,
          ((tensor T₁ T₂ hh).arc (Fin.castAdd a₂ i) t).2.1,
          g ((tensor T₁ T₂ hh).arc (Fin.castAdd a₂ i) t).2.2)
      rw [tensor_arc_castAdd, h₁ _ (harc₁ i t ht)]
    | right i =>
      rw [tensor_arc_natAdd]
      show (f₂ (T₂.arc i t).1, (T₂.arc i t).2.1, g (T₂.arc i t).2.2) + (f₁ T₁.width, 0, 0) =
        (f ((tensor T₁ T₂ hh).arc (Fin.natAdd a₁ i) t).1,
          ((tensor T₁ T₂ hh).arc (Fin.natAdd a₁ i) t).2.1,
          g ((tensor T₁ T₂ hh).arc (Fin.natAdd a₁ i) t).2.2)
      rw [tensor_arc_natAdd]
      simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, add_zero, h₂ _ (harc₂ i t ht)]
  · induction j using Fin.addCases with
    | left j =>
      rw [tensor_circle_castAdd]
      show (f₁ (T₁.circle j t).1, (T₁.circle j t).2.1, g (T₁.circle j t).2.2) =
        (f ((tensor T₁ T₂ hh).circle (Fin.castAdd c₂ j) t).1,
          ((tensor T₁ T₂ hh).circle (Fin.castAdd c₂ j) t).2.1,
          g ((tensor T₁ T₂ hh).circle (Fin.castAdd c₂ j) t).2.2)
      rw [tensor_circle_castAdd, h₁ _ (hcirc₁ j t)]
    | right j =>
      rw [tensor_circle_natAdd]
      show (f₂ (T₂.circle j t).1, (T₂.circle j t).2.1, g (T₂.circle j t).2.2) +
          (f₁ T₁.width, 0, 0) =
        (f ((tensor T₁ T₂ hh).circle (Fin.natAdd c₁ j) t).1,
          ((tensor T₁ T₂ hh).circle (Fin.natAdd c₁ j) t).2.1,
          g ((tensor T₁ T₂ hh).circle (Fin.natAdd c₁ j) t).2.2)
      rw [tensor_circle_natAdd]
      simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, add_zero, h₂ _ (hcirc₂ j t)]

/-- Two rescalings of a tangle with the same rescaling of the width, whose rescalings of the
height give boxes of the same height, are fixed-end isotopic. -/
theorem fixedEndIsotopic_rescale_of_height_eq (T : TangleB a c) {f g₁ g₂ : ℝ → ℝ}
    (hf : IsIncrDiffeo f) (hg₁ : IsIncrDiffeo g₁) (hg₂ : IsIncrDiffeo g₂) (hf0 : f 0 = 0)
    (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0) (hh : g₁ T.height = g₂ T.height) :
    (T.rescale f g₁ hf hg₁ hf0 hg₁0).FixedEndIsotopic (T.rescale f g₂ hf hg₂ hf0 hg₂0) := by
  have hk : IsIncrDiffeo fun z => g₂ (Function.invFun g₁ z) := hg₂.comp hg₁.invFun
  have hend : ∀ p ∈ endLines T.width T.height, g₂ p.2.2 = g₁ p.2.2 := by
    rintro p ⟨-, -, -, hp | hp⟩
    · rw [hp, hg₁0, hg₂0]
    · rw [hp, hh]
  refine IsRescalingVia.fixedEndIsotopic (f := fun x => x)
    (g := fun z => g₂ (Function.invFun g₁ z))
    (IsRescalingVia.of_forall isIncrDiffeo_id hk rfl rfl ?_ ?_ (fun i t => ?_) (fun j t => ?_))
    rfl hh.symm (fun i => ⟨?_, ?_⟩)
  · show g₂ (Function.invFun g₁ 0) = 0
    rw [hg₁.invFun_zero hg₁0, hg₂0]
  · show g₂ (Function.invFun g₁ (g₁ T.height)) = g₂ T.height
    rw [hg₁.invFun_apply]
  · show (f (T.arc i t).1, (T.arc i t).2.1, g₂ (T.arc i t).2.2) =
      (f (T.arc i t).1, (T.arc i t).2.1, g₂ (Function.invFun g₁ (g₁ (T.arc i t).2.2)))
    rw [hg₁.invFun_apply]
  · show (f (T.circle j t).1, (T.circle j t).2.1, g₂ (T.circle j t).2.2) =
      (f (T.circle j t).1, (T.circle j t).2.1, g₂ (Function.invFun g₁ (g₁ (T.circle j t).2.2)))
    rw [hg₁.invFun_apply]
  · show (f (T.arc i 0).1, (T.arc i 0).2.1, g₂ (T.arc i 0).2.2) =
      (f (T.arc i 0).1, (T.arc i 0).2.1, g₁ (T.arc i 0).2.2)
    rw [hend _ (T.arc_zero_mem i)]
  · show (f (T.arc i 1).1, (T.arc i 1).2.1, g₂ (T.arc i 1).2.2) =
      (f (T.arc i 1).1, (T.arc i 1).2.1, g₁ (T.arc i 1).2.2)
    rw [hend _ (T.arc_one_mem i)]

/-- A tensor product of rescalings of two tangles is isotopic to the tensor product of the
tangles. The two rescalings of the widths are glued to one rescaling of the width of the tensor
product, and the two rescalings of the heights are joined by a fixed-end isotopy. -/
theorem IsTensor.isotopic_of_isRescaling {T₁ R₁ : TangleB a₁ c₁} {T₂ R₂ : TangleB a₂ c₂}
    {T R : TangleB (a₁ + a₂) (c₁ + c₂)} (h : IsTensor T₁ T₂ T) (hR : IsTensor R₁ R₂ R)
    (h₁ : T₁.IsRescaling R₁) (h₂ : T₂.IsRescaling R₂) : T.IsotopicB R := by
  obtain ⟨f₁, g₁, hv₁⟩ := h₁
  obtain ⟨f₂, g₂, hv₂⟩ := h₂
  have hf₁ : IsIncrDiffeo f₁ := hv₁.diffeo_fst
  have hg₁ : IsIncrDiffeo g₁ := hv₁.diffeo_snd
  have hf₂ : IsIncrDiffeo f₂ := hv₂.diffeo_fst
  have hg₂ : IsIncrDiffeo g₂ := hv₂.diffeo_snd
  have hf₁0 : f₁ 0 = 0 := hv₁.fst_zero
  have hg₁0 : g₁ 0 = 0 := hv₁.snd_zero
  have hf₂0 : f₂ 0 = 0 := hv₂.fst_zero
  have hg₂0 : g₂ 0 = 0 := hv₂.snd_zero
  have e₁ : R₁ = T₁.rescale f₁ g₁ hf₁ hg₁ hf₁0 hg₁0 := hv₁.eq_rescale
  have e₂ : R₂ = T₂.rescale f₂ g₂ hf₂ hg₂ hf₂0 hg₂0 := hv₂.eq_rescale
  have hh : T₁.height = T₂.height := h.height_eq
  have hH : g₁ T₂.height = g₂ T₂.height :=
    calc g₁ T₂.height = g₁ T₁.height := by rw [hh]
      _ = R₁.height := hv₁.snd_height
      _ = R₂.height := hR.height_eq
      _ = g₂ T₂.height := hv₂.snd_height.symm
  -- the two rescalings of the widths, glued between the two tangles
  obtain ⟨δ₁, hδ₁, hδ₁w, hm₁⟩ := T₁.exists_margin
  obtain ⟨δ₂, hδ₂, hδ₂w, hm₂⟩ := T₂.exists_margin
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min δ₁ δ₂ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ lt_min hδ₁ hδ₂
  have hδ1 : δ ≤ δ₁ := hδ ▸ min_le_left _ _
  have hδ2 : δ ≤ δ₂ := hδ ▸ min_le_right _ _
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
    (fun p hp => hfa _ (by linarith [(hm₁ p hp).2]))
    (fun p hp => by
      rw [hfb _ (by linarith [(hm₂ p hp).1]), add_sub_cancel_right])
    (by rw [hfb _ (by linarith), add_sub_cancel_left, add_comm]) hh'
  -- the two rescalings of the height of the second factor
  have r3 : (T₁.rescale f₁ g₁ hf₁ hg₁ hf₁0 hg₁0).FixedEndIsotopic R₁ := by
    rw [← e₁]
    exact FixedEndIsotopic.refl _
  have r4 : (T₂.rescale f₂ g₁ hf₂ hg₁ hf₂0 hg₁0).FixedEndIsotopic R₂ := by
    rw [e₂]
    exact fixedEndIsotopic_rescale_of_height_eq T₂ hf₂ hg₁ hg₂ hf₂0 hg₁0 hg₂0 hH
  exact IsotopicB.of_rescaling ⟨f, g₁, isRescalingVia_rescale T hf hg₁ hf0 hg₁0⟩
    ((r1.trans r2).fixedEndIsotopic.trans
      ((isTensor_tensor _ _ hh').fixedEndIsotopic hR r3 r4))

/-! ### Isotopy and isotopy with free ends -/

/-- The tensor product is well defined on isotopy classes: tensor products of isotopic factors
are isotopic. -/
theorem IsTensor.isotopic {T₁ T₁' : TangleB a₁ c₁} {T₂ T₂' : TangleB a₂ c₂}
    {T T' : TangleB (a₁ + a₂) (c₁ + c₂)} (h : IsTensor T₁ T₂ T) (h' : IsTensor T₁' T₂' T')
    (h₁ : T₁.IsotopicB T₁') (h₂ : T₂.IsotopicB T₂') : T.IsotopicB T' := by
  obtain ⟨R₁, hr₁, hi₁⟩ := h₁.exists_rescaling
  obtain ⟨R₂, hr₂, hi₂⟩ := h₂.exists_rescaling
  have hh : R₁.height = R₂.height := by
    rw [hi₁.height_eq, hi₂.height_eq]
    exact h'.height_eq
  exact (h.isotopic_of_isRescaling (isTensor_tensor R₁ R₂ hh) hr₁ hr₂).trans
    ((isTensor_tensor R₁ R₂ hh).fixedEndIsotopic h' hi₁ hi₂).isotopic

/-- The tensor product is well defined on classes of tangles up to isotopy with free ends:
tensor products of factors that are isotopic with free ends are isotopic with free ends. -/
theorem IsTensor.freeEndIsotopic {T₁ T₁' : TangleB a₁ c₁} {T₂ T₂' : TangleB a₂ c₂}
    {T T' : TangleB (a₁ + a₂) (c₁ + c₂)} (h : IsTensor T₁ T₂ T) (h' : IsTensor T₁' T₂' T')
    (h₁ : T₁.FreeEndIsotopic T₁') (h₂ : T₂.FreeEndIsotopic T₂') : T.FreeEndIsotopic T' := by
  obtain ⟨R₁, hr₁, F₁, hF₁, h10, h11⟩ := h₁
  obtain ⟨R₂, hr₂, F₂, hF₂, h20, h21⟩ := h₂
  have hh : ∀ s, (F₁ s).height = (F₂ s).height := fun s => by
    rw [hF₁.height_eq s 1, hF₂.height_eq s 1, h11.height_eq, h21.height_eq]
    exact h'.height_eq
  have hR : R₁.height = R₂.height := by
    rw [h10.height_eq, h20.height_eq]
    exact hh 0
  have s1 : T.FreeEndIsotopic (tensor R₁ R₂ hR) :=
    (h.isotopic_of_isRescaling (isTensor_tensor R₁ R₂ hR) hr₁ hr₂).freeEndIsotopic
  have s2 : (tensor R₁ R₂ hR).FreeEndIsotopic T' :=
    ⟨_, IsRescaling.refl _, fun s => tensor (F₁ s) (F₂ s) (hh s), hF₁.tensor hF₂ hh,
      (isTensor_tensor _ _ hR).isReparam (isTensor_tensor _ _ (hh 0)) h10 h20,
      (isTensor_tensor _ _ (hh 1)).isReparam h' h11 h21⟩
  exact s1.trans s2

end TangleB
