/-
What an embedding of half-open cylinders leaves deforms onto each of its ends.
-/
import Canon.Lemmas.Topology.EndProduct.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homotopy.Equiv

/-!
# The ends of what an embedding of half-open cylinders leaves

An embedding of the half-open cylinder on `Y` in the one on `X` leaves a part of the latter between
the top and the image of the top.  The cylinder retracts to this part along the lines of the smaller
one.  So the inclusions of both ends in this part are homotopy equivalences, as they would be if it
were a product.

## Main definitions

* `EndProduct.rest j`: what the embedding `j` leaves.

## Main results

* `EndProduct.IsEndEmbedding.exists_retraction`: the retraction.
* `EndProduct.IsEndEmbedding.exists_homotopyEquiv_top`,
  `EndProduct.IsEndEmbedding.exists_homotopyEquiv_bottom`: the inclusions of the ends are homotopy
  equivalences.
-/

open Set Topology
open scoped unitInterval

namespace EndProduct

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1}

/-- What the embedding `j` of half-open cylinders leaves: the part between the top and the image of
the top. -/
def rest (j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1) : Set (X × Ioc (0 : ℝ) 1) :=
  (j '' {q | (q.2 : ℝ) < 1})ᶜ

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- In the image of the smaller cylinder only the image of its top is left. -/
theorem exists_apply_one_eq {x : X × Ioc (0 : ℝ) 1} (hx : x ∈ rest j) (h : x ∈ range j) :
    ∃ y, j (y, ⟨1, one_pos, le_rfl⟩) = x := by
  obtain ⟨⟨y, t⟩, rfl⟩ := h
  obtain rfl : t = ⟨1, one_pos, le_rfl⟩ :=
    Subtype.ext (t.2.2.eq_of_not_lt fun h => hx ⟨(y, t), h, rfl⟩)
  exact ⟨y, rfl⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Nothing outside the image of the smaller cylinder is removed. -/
theorem compl_range_subset_rest : (range j)ᶜ ⊆ rest j :=
  compl_subset_compl.2 (image_subset_range _ _)

/-- The height that divides the way from the height `a` to the height `b` in the ratio `s`. -/
def heightBetween (a b : Ioc (0 : ℝ) 1) (s : I) : Ioc (0 : ℝ) 1 :=
  ⟨(1 - s : ℝ) • (a : ℝ) + (s : ℝ) • (b : ℝ),
    convex_Ioc 0 1 a.2 b.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)⟩

@[simp]
theorem heightBetween_zero (a b : Ioc (0 : ℝ) 1) : heightBetween a b 0 = a :=
  Subtype.ext (by simp [heightBetween])

@[simp]
theorem heightBetween_one (a b : Ioc (0 : ℝ) 1) : heightBetween a b 1 = b :=
  Subtype.ext (by simp [heightBetween])

@[fun_prop]
theorem _root_.Continuous.heightBetween {Z : Type*} [TopologicalSpace Z] {a b : Z → Ioc (0 : ℝ) 1}
    {s : Z → I} (ha : Continuous a) (hb : Continuous b) (hs : Continuous s) :
    Continuous fun z => heightBetween (a z) (b z) (s z) := by
  unfold EndProduct.heightBetween
  fun_prop

/-- The heights between two small heights are small. -/
theorem heightBetween_lt {a b : Ioc (0 : ℝ) 1} {ε : ℝ} (ha : (a : ℝ) < ε) (hb : (b : ℝ) < ε)
    (s : I) : (heightBetween a b s : ℝ) < ε :=
  convex_Iio ε ha hb (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)

namespace IsEndEmbedding

variable (hj : IsEndEmbedding j)

include hj

/-- The image of the top belongs to what is left. -/
theorem apply_one_mem (y : Y) : j (y, ⟨1, one_pos, le_rfl⟩) ∈ rest j := by
  rintro ⟨q, hq, e⟩
  obtain rfl := hj.isClosedEmbedding.injective e
  exact lt_irrefl (1 : ℝ) hq

/-- The top belongs to what is left. -/
theorem one_mem (x : X) : (x, (⟨1, one_pos, le_rfl⟩ : Ioc (0 : ℝ) 1)) ∈ rest j := by
  rintro ⟨q, -, e⟩
  exact (hj.lt_one q).ne (by rw [e])

/-- The complement of the image of the smaller cylinder is open in what is left. -/
theorem isOpenEmbedding_compl_range :
    IsOpenEmbedding (Set.inclusion (compl_range_subset_rest (j := j))) :=
  .of_continuous_injective_isOpenMap (_root_.continuous_inclusion _) (Set.inclusion_injective _)
    (hj.isClosedEmbedding.isClosed_range.isOpen_compl.isOpenMap_inclusion _)

/-- **The half-open cylinder retracts to what is left**, along the lines of the smaller one. -/
theorem exists_retraction : ∃ r : C(X × Ioc (0 : ℝ) 1, rest j), (∀ x : rest j, r x = x) ∧
    ∀ q, (r (j q) : X × Ioc (0 : ℝ) 1) = j (q.1, ⟨1, one_pos, le_rfl⟩) := by
  classical
  let J := hj.isClosedEmbedding.isEmbedding.toHomeomorph
  let f : X × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1 := fun x =>
    if h : x ∈ range j then j ((J.symm ⟨x, h⟩).1, ⟨1, one_pos, le_rfl⟩) else x
  have hf : ∀ q, f (j q) = j (q.1, ⟨1, one_pos, le_rfl⟩) := fun q => by
    have : J.symm ⟨j q, mem_range_self q⟩ = q := J.symm_apply_apply q
    simp only [f, dif_pos (mem_range_self q), this]
  have hr : ∀ x ∈ rest j, f x = x := fun x hx => by
    by_cases h : x ∈ range j
    · obtain ⟨y, rfl⟩ := exists_apply_one_eq hx h
      exact hf _
    · exact dif_neg h
  have hm : ∀ x, f x ∈ rest j := fun x => by
    by_cases h : x ∈ range j
    · obtain ⟨q, rfl⟩ := h
      rw [hf]
      exact hj.apply_one_mem _
    · have h' : x ∈ rest j := fun h' => h (image_subset_range _ _ h')
      rwa [hr x h']
  have hu : range j ∪ rest j = univ := eq_univ_of_forall fun x =>
    or_iff_not_imp_left.2 fun h h' => h (image_subset_range _ _ h')
  have hc : Continuous f := by
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hr)
      hj.isClosedEmbedding.isClosed_range hj.isOpen_image.isClosed_compl
    rw [continuousOn_iff_continuous_domRestrict]
    have : (range j).domRestrict f =
        (fun q => j (q.1, ⟨1, one_pos, le_rfl⟩)) ∘ J.symm := funext fun x => dif_pos x.2
    rw [this]
    have := hj.isClosedEmbedding.continuous
    fun_prop
  exact ⟨⟨fun x => ⟨f x, hm x⟩, hc.subtype_mk _⟩, fun x => Subtype.ext (hr x x.2), hf⟩

/-- **The top is a deformation retract of what is left.** -/
theorem exists_homotopyEquiv_top :
    ∃ e : ContinuousMap.HomotopyEquiv X (rest j), (∀ x, e x = ⟨_, hj.one_mem x⟩) ∧
      ∀ p, e.symm p = p.1.1 := by
  obtain ⟨r, hr, -⟩ := hj.exists_retraction
  let i : C(X, rest j) := ⟨fun x => ⟨_, hj.one_mem x⟩, by fun_prop⟩
  let π : C(rest j, X) := ⟨fun p => p.1.1, by fun_prop⟩
  refine ⟨⟨i, π, .refl _, ⟨⟨⟨fun p => r (p.2.1.1, heightBetween ⟨1, one_pos, le_rfl⟩ p.2.1.2 p.1),
    by fun_prop⟩, fun p => ?_, fun p => ?_⟩⟩⟩, fun _ => rfl, fun _ => rfl⟩
  · show r (p.1.1, heightBetween _ p.1.2 0) = i (π p)
    rw [heightBetween_zero]
    exact hr (i (π p))
  · show r (p.1.1, heightBetween _ p.1.2 1) = p
    rw [heightBetween_one]
    exact hr p

/-- Near the open end of the smaller cylinder the heights in the larger one are small. -/
theorem exists_forall_apply_lt [CompactSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : Ioc (0 : ℝ) 1, ∀ q, q.2 ≤ δ → ((j q).2 : ℝ) < ε := by
  have hC := hj.isClosedEmbedding.isCompact_preimage (isCompact_univ.prod (isCompact_setOf_le hε))
  rcases (j ⁻¹' (univ ×ˢ {t : Ioc (0 : ℝ) 1 | ε ≤ t})).eq_empty_or_nonempty with h | h
  · exact ⟨⟨1, one_pos, le_rfl⟩, fun q _ => not_le.1 fun h' => h.subset ⟨trivial, h'⟩⟩
  · obtain ⟨q₀, -, hq₀⟩ := hC.exists_isMinOn h (f := fun q => (q.2 : ℝ)) (by fun_prop)
    refine ⟨⟨q₀.2 / 2, half_pos q₀.2.2.1, (half_le_self q₀.2.2.1.le).trans q₀.2.2.2⟩,
      fun q hq => not_le.1 fun h' => ?_⟩
    have h1 : (q₀.2 : ℝ) ≤ q.2 := hq₀ ⟨trivial, h'⟩
    have h2 : (q.2 : ℝ) ≤ q₀.2 / 2 := hq
    linarith [q₀.2.2.1]

/-- **The image of the top carries the homotopy type of what is left**, when the heights in the
larger cylinder are small near the open end of the smaller one. -/
theorem exists_homotopyEquiv_bottom
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : Ioc (0 : ℝ) 1, ∀ q, q.2 ≤ δ → ((j q).2 : ℝ) < ε) :
    ∃ e : ContinuousMap.HomotopyEquiv Y (rest j), ∀ y, e y = ⟨_, hj.apply_one_mem y⟩ := by
  obtain ⟨e₀, he₀, he₀'⟩ := hj.exists_homotopyEquiv_top
  obtain ⟨ε, hε, hε'⟩ := hj.exists_mem_range
  obtain ⟨δ, hδ⟩ := h ε hε
  let J := hj.isClosedEmbedding.isEmbedding.toHomeomorph
  have hjc := hj.isClosedEmbedding.continuous
  have hJ : ∀ x, j (J.symm x) = x := fun x => congrArg Subtype.val (J.apply_symm_apply x)
  let u : Ioc (0 : ℝ) 1 := ⟨1, one_pos, le_rfl⟩
  let a : Ioc (0 : ℝ) 1 := ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _⟩
  have ha : (a : ℝ) < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let i : C(Y, rest j) := ⟨fun y => ⟨_, hj.apply_one_mem y⟩, by fun_prop⟩
  let c : C(Y, X) := ⟨fun y => (j (y, u)).1, by fun_prop⟩
  let d : C(X, Y) := ⟨fun x => (J.symm ⟨(x, a), hε' _ ha⟩).1, by fun_prop⟩
  -- down along the lines of the smaller cylinder and then along those of the larger one
  have hdc : (ContinuousMap.id Y).Homotopic (d.comp c) := by
    let c' : C(Y, X) := ⟨fun y => (j (y, δ)).1, by fun_prop⟩
    have h1 : (ContinuousMap.id Y).Homotopic (d.comp c') := by
      have hm : ∀ (s : I) (y : Y), ((j (y, δ)).1, heightBetween (j (y, δ)).2 a s) ∈ range j :=
        fun s y => hε' _ (heightBetween_lt (hδ (y, δ) le_rfl) ha s)
      refine ⟨⟨⟨fun p => (J.symm ⟨_, hm p.1 p.2⟩).1, by fun_prop⟩, fun y => ?_, fun y => ?_⟩⟩
      · have : (⟨_, hm 0 y⟩ : range j) = J (y, δ) :=
          Subtype.ext (Prod.ext rfl (heightBetween_zero _ _))
        exact congrArg Prod.fst ((congrArg J.symm this).trans (J.symm_apply_apply (y, δ)))
      · exact congrArg (fun x => (J.symm x).1)
          (Subtype.ext (Prod.ext rfl (heightBetween_one _ _)))
    have h2 : c'.Homotopic c := ⟨⟨⟨fun p => (j (p.2, heightBetween δ u p.1)).1, by fun_prop⟩,
      fun y => by simp [c'], fun y => by simp [c]⟩⟩
    exact h1.trans (.comp (.refl d) h2)
  have hcd : (ContinuousMap.id X).Homotopic (c.comp d) := by
    have hm : ∀ x : X, (x, a) ∈ range j := fun x => hε' _ ha
    refine ⟨⟨⟨fun p => (j ((J.symm ⟨_, hm p.2⟩).1, heightBetween (J.symm ⟨_, hm p.2⟩).2 u p.1)).1,
      by fun_prop⟩, fun x => ?_, fun x => ?_⟩⟩
    · show (j (_, heightBetween _ _ 0)).1 = x
      rw [heightBetween_zero]
      exact congrArg Prod.fst (hJ ⟨_, hm x⟩)
    · show (j (_, heightBetween _ _ 1)).1 = _
      rw [heightBetween_one]
      rfl
  -- the projection of what is left along the larger cylinder has the inverse `e₀`
  let π : C(rest j, X) := e₀.invFun
  have hπ : (e₀.toFun.comp π).Homotopic (.id _) := e₀.right_inv
  have hπi : π.comp i = c := ContinuousMap.ext fun y => he₀' _
  have hi : (e₀.toFun.comp c).Homotopic i := by
    have h := hπ.comp (.refl i)
    rwa [ContinuousMap.comp_assoc, hπi, ContinuousMap.id_comp] at h
  refine ⟨⟨i, d.comp π, ?_, ?_⟩, fun _ => rfl⟩
  · rw [ContinuousMap.comp_assoc, hπi]
    exact hdc.symm
  · have h1 : ((e₀.toFun.comp c).comp (d.comp π)).Homotopic (i.comp (d.comp π)) :=
      hi.comp (.refl _)
    have h2 : (e₀.toFun.comp (.comp (.id X) π)).Homotopic
        (e₀.toFun.comp ((c.comp d).comp π)) := .comp (.refl _) (hcd.comp (.refl π))
    exact h1.symm.trans (h2.symm.trans hπ)

end IsEndEmbedding

omit [TopologicalSpace Y] in
/-- **The vertical lines are a product structure** over a set above which the image of the smaller
cylinder consists of the points up to some height. -/
theorem isProductAbove_of_height {S : Set X} {h : X → Ioc (0 : ℝ) 1} (hc : ContinuousOn h S)
    (h1 : ∀ x ∈ S, (h x : ℝ) < 1) (hlt : ∀ x ∈ S, ∀ t, (x, t) ∈ j '' {q | (q.2 : ℝ) < 1} ↔ t < h x)
    (heq : ∀ x ∈ S, ∀ t, (x, t) ∈ j '' {q | (q.2 : ℝ) = 1} ↔ t = h x)
    {Φ : X × I → X × Ioc (0 : ℝ) 1}
    (hΦ : ∀ x ∈ S, ∀ t, Φ (x, t) = (x, heightBetween (h x) ⟨1, one_pos, le_rfl⟩ t)) :
    IsProductAbove j S Φ := by
  have hr : ∀ x ∈ S, 0 < 1 - (h x : ℝ) := fun x hx => sub_pos.2 (h1 x hx)
  have hv : ∀ (a : Ioc (0 : ℝ) 1) (t : I), (heightBetween a ⟨1, one_pos, le_rfl⟩ t : ℝ) =
      a + (1 - a) * t := fun a t => by
    simp only [heightBetween, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, fun x hx => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
    have hc' : Continuous fun q : ↥(S ×ˢ (univ : Set I)) => h q.1.1 :=
      hc.comp (f := fun q : ↥(S ×ˢ (univ : Set I)) => (⟨q.1.1, q.2.1⟩ : S)) (by fun_prop)
    rw [show (S ×ˢ univ).domRestrict Φ = fun q => (q.1.1, heightBetween (h q.1.1)
      ⟨1, one_pos, le_rfl⟩ q.1.2) from funext fun q => hΦ _ q.2.1 _]
    exact Continuous.prodMk (by fun_prop) (hc'.heightBetween continuous_const (by fun_prop))
  · rintro ⟨x, s⟩ ⟨hx, -⟩ ⟨y, t⟩ ⟨hy, -⟩ e
    rw [hΦ x hx, hΦ y hy] at e
    obtain rfl : x = y := congrArg Prod.fst e
    have h1 := congrArg (fun p => (p.2 : ℝ)) e
    simp only [hv] at h1
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (hr x hx).ne' (add_left_cancel h1)))
  · ext p
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, -⟩, rfl⟩
      rw [hΦ _ hx]
      refine ⟨⟨hx, trivial⟩, fun h' => ?_⟩
      have h1 : (_ : ℝ) < h x := (hlt x hx _).1 h'
      rw [hv] at h1
      have := mul_nonneg (hr x hx).le t.2.1
      linarith
    · rintro ⟨⟨hp, -⟩, hp'⟩
      have h1 : (h p.1 : ℝ) ≤ p.2 := not_lt.1 fun h' => hp' ((hlt p.1 hp p.2).2 h')
      refine ⟨(p.1, ⟨(p.2 - h p.1) / (1 - h p.1), div_nonneg (sub_nonneg.2 h1) (hr _ hp).le,
        div_le_one_of_le₀ (sub_le_sub_right p.2.2.2 _) (hr _ hp).le⟩), ⟨hp, trivial⟩, ?_⟩
      rw [hΦ _ hp]
      refine Prod.ext rfl (Subtype.ext ((hv _ _).trans ?_))
      rw [mul_div_cancel₀ _ (hr _ hp).ne', add_sub_cancel]
  · rw [hΦ x hx, heightBetween_one]
  · ext p
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, rfl⟩, rfl⟩
      rw [hΦ _ hx, heightBetween_zero]
      exact ⟨⟨hx, trivial⟩, (heq x hx _).2 rfl⟩
    · rintro ⟨⟨hp, -⟩, hp'⟩
      refine ⟨(p.1, 0), ⟨hp, rfl⟩, ?_⟩
      rw [hΦ _ hp, heightBetween_zero, ← (heq p.1 hp p.2).1 hp']

omit [TopologicalSpace Y] in
open unitInterval in
/-- A product structure over a set makes a side of what is left, which runs down from the top to the
image of the top. -/
theorem IsProductAbove.exists_side {A : Set X} {Φ : X × I → X × Ioc (0 : ℝ) 1}
    (h : IsProductAbove j A Φ) : ∃ s : C(A × I, rest j), Function.Injective s ∧
      (∀ q, (s q : X × Ioc (0 : ℝ) 1) = Φ (q.1, σ q.2)) ∧
      (∀ p, p ∈ range s ↔ p.1.1 ∈ A) ∧ (∀ q, ((s q).1.2 : ℝ) = 1 ↔ q.2 = 0) ∧
      (∀ q, (s q).1 ∈ range j ↔ q.2 = 1) ∧
      ∀ p : rest j, p.1.1 ∈ A → p.1 ∈ range j → ∃ x, s (x, 1) = p := by
  have hm : ∀ (x : A) t, (Φ (x, t)).1 ∈ A ∧ Φ (x, t) ∈ rest j := fun x t => by
    have h1 : Φ (x, t) ∈ A ×ˢ univ \ j '' {q | (q.2 : ℝ) < 1} :=
      h.image_eq ▸ ⟨_, ⟨x.2, trivial⟩, rfl⟩
    exact ⟨h1.1.1, h1.2⟩
  have hinj : ∀ (x y : A) s t, Φ (x, s) = Φ (y, t) → x = y ∧ s = t := fun x y s t e => by
    have h1 := h.injOn ⟨x.2, trivial⟩ ⟨y.2, trivial⟩ e
    exact ⟨Subtype.ext (congrArg Prod.fst h1), congrArg Prod.snd h1⟩
  let s : C(A × I, rest j) := ⟨fun q => ⟨Φ (q.1, σ q.2), (hm _ _).2⟩,
    (h.continuousOn.comp_continuous (by fun_prop) fun q => ⟨q.1.2, trivial⟩).subtype_mk _⟩
  have h0 : ∀ p : rest j, p.1.1 ∈ A → p.1 ∈ range j → ∃ x, s (x, 1) = p := fun p hp hp' => by
    obtain ⟨y, hy⟩ := exists_apply_one_eq p.2 hp'
    have h1 : p.1 ∈ A ×ˢ univ ∩ j '' {q | (q.2 : ℝ) = 1} := ⟨⟨hp, trivial⟩, _, rfl, hy⟩
    rw [← h.image_zero] at h1
    obtain ⟨⟨x, t⟩, ⟨hx, rfl⟩, e⟩ := h1
    exact ⟨⟨x, hx⟩, Subtype.ext ((congrArg (fun t => Φ (x, t)) symm_one).trans e)⟩
  refine ⟨s, fun q q' e => ?_, fun _ => rfl, fun p => ?_, fun q => ⟨fun e => ?_, fun e => ?_⟩,
    fun q => ⟨fun e => ?_, fun e => ?_⟩, h0⟩
  · have h1 := hinj _ _ _ _ (congrArg Subtype.val e)
    exact Prod.ext h1.1 (symm_inj.1 h1.2)
  · refine ⟨?_, fun hp => ?_⟩
    · rintro ⟨q, rfl⟩
      exact (hm _ _).1
    · have h1 : p.1 ∈ A ×ˢ univ \ j '' {q | (q.2 : ℝ) < 1} := ⟨⟨hp, trivial⟩, p.2⟩
      rw [← h.image_eq] at h1
      obtain ⟨⟨x, t⟩, ⟨hx, -⟩, e⟩ := h1
      exact ⟨(⟨x, hx⟩, σ t), Subtype.ext ((congrArg (fun t => Φ (x, t)) (symm_symm t)).trans e)⟩
  · have h1 : Φ (q.1, σ q.2) = Φ ((Φ (q.1, σ q.2)).1, 1) := by
      rw [h.apply_one _ (hm q.1 (σ q.2)).1]
      exact Prod.ext rfl (Subtype.ext e)
    exact symm_eq_one.1 (hinj _ ⟨_, (hm _ _).1⟩ _ _ h1).2
  · show ((Φ (q.1, σ q.2)).2 : ℝ) = 1
    rw [e, symm_zero, h.apply_one _ q.1.2]
  · obtain ⟨x, hx⟩ := h0 _ (hm q.1 (σ q.2)).1 e
    exact (symm_inj.1 (hinj _ _ _ _ (congrArg Subtype.val hx)).2).symm
  · have h1 : (s q).1 ∈ A ×ˢ univ ∩ j '' {q | (q.2 : ℝ) = 1} := by
      rw [← h.image_zero]
      exact ⟨(q.1, σ q.2), ⟨q.1.2, by rw [e, symm_one]; rfl⟩, rfl⟩
    exact image_subset_range _ _ h1.2

end EndProduct
