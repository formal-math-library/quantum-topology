/-
Collars of the boundary of compact topological manifolds.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.BoundaryGluing
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.HalfSpaceChart
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.UnitInterval

/-!
# Collars of compact topological manifolds with boundary

Let `Y` be the boundary of a compact manifold `X` and `f ≤ 0` a continuous function.  Adding to
`X × 0` the segments over the points `y` of `Y` down to the depth `f y` gives a subspace
`TopManifold.underGraph Y f` of `X × ℝ`.  A chart of `X` along a piece of `Y` slides the depths
over that piece, so finitely many slides carry `underGraph Y f` to `X`; for the depth `-1` this is
a collar of `Y`, with no choice of collars being glued.

Route: Connelly's proof of Brown's collaring theorem for a compact boundary.

## Main results

* `TopManifold.exists_homeomorph_underGraph`: `underGraph Y f ≃ₜ X`, with `(y, f y) ↦ y`.
* `TopManifold.exists_boundaryCollar`: a collar of the boundary.
-/

open Set Topology Metric
open scoped unitInterval

namespace TopManifold

/-- The union of `X × 0` with the segments over the points `y` of `Y` down to the depth `f y`. -/
def underGraph {X : Type*} (Y : Set X) (f : X → ℝ) : Set (X × ℝ) :=
  {p | p.2 = 0 ∨ (p.1 ∈ Y ∧ f p.1 ≤ p.2 ∧ p.2 ≤ 0)}

/-- A continuity criterion on a compact image. -/
theorem continuousOn_image_of_isCompact {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [T2Space β] {K : Set α} (hK : IsCompact K) {P : α → β} {F : β → γ}
    (hP : ContinuousOn P K) (hF : ContinuousOn (F ∘ P) K) : ContinuousOn F (P '' K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  refine continuousOn_iff_isClosed.2 fun C hC => ?_
  have h : IsCompact ({a : K | F (P a) ∈ C}) :=
    (hC.preimage (continuousOn_iff_continuous_domRestrict.1 hF)).isCompact
  refine ⟨(fun a : K => P a) '' {a : K | F (P a) ∈ C},
    (h.image (continuousOn_iff_continuous_domRestrict.1 hP)).isClosed, ?_⟩
  ext b
  simp only [mem_inter_iff, mem_preimage, mem_image, mem_ofPred_eq, Subtype.exists]
  constructor
  · rintro ⟨hb, a, ha, rfl⟩
    exact ⟨⟨a, ha, hb, rfl⟩, a, ha, rfl⟩
  · rintro ⟨⟨a, ha, hb, rfl⟩, h⟩
    exact ⟨hb, h⟩

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- A chart along the piece `B` of `Y`: `c (y, r)` is the point at height `r ≤ 1` over `y ∈ B`,
and the points of height less than one over the part of `B` in `W` fill the open set `C`. -/
structure IsCollarChart (Y B W C : Set X) (c : X × ℝ → X) : Prop where
  /-- The piece is compact. -/
  isCompact : IsCompact B
  /-- The piece lies in `Y`. -/
  subset : B ⊆ Y
  /-- The part of `Y` in `W` lies in the piece. -/
  inter_subset : Y ∩ W ⊆ B
  /-- The chart is continuous. -/
  continuousOn : ContinuousOn c (B ×ˢ Icc 0 1)
  /-- The chart is injective. -/
  injOn : InjOn c (B ×ˢ Icc 0 1)
  /-- The chart starts at the identity. -/
  map_zero : ∀ y ∈ B, c (y, 0) = y
  /-- Only the bottom lies in `Y`. -/
  eq_zero : ∀ y ∈ B, ∀ r ∈ Icc (0 : ℝ) 1, c (y, r) ∈ Y → r = 0
  /-- The open part is open. -/
  isOpen : IsOpen C
  /-- The open part consists of the heights less than one over `W`. -/
  mem_iff : ∀ x, x ∈ C ↔ ∃ y ∈ B ∩ W, ∃ r ∈ Ico (0 : ℝ) 1, c (y, r) = x

/-- A point of the boundary has a chart along a neighbourhood of it in the boundary. -/
theorem exists_isCollarChart [T2Space X] (hX : IsTopologicalManifold n X) {x : X}
    (hx : x ∈ boundary n X) :
    ∃ (B W C : Set X) (c : X × ℝ → X), IsOpen W ∧ x ∈ W ∧
      IsCollarChart (boundary n X) B W C c := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨Φ, hΦ⟩ := hX.exists_halfSpace_chart x
  have h0 : (Φ x).1 0 = 0 := (mem_boundary_iff_of_mem_source Φ hΦ).1 hx
  obtain ⟨V, hV, hVt⟩ := isOpen_induced_iff.1 Φ.open_target
  have hxV : (Φ x).1 ∈ V := by
    have h := Φ.map_source hΦ
    rw [← hVt] at h
    exact h
  obtain ⟨P, hP, hxP, ε, hε, hbox⟩ := exists_setZeroth_box_subset hV hxV h0
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hP.mem_nhds hxP)
  set a : ℝ := ε / 2 with ha
  have ha0 : 0 < a := half_pos hε
  set K : Set (EuclideanSpace ℝ (Fin n)) := {v | v 0 = 0} ∩ closedBall (Φ x).1 δ with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).inter_left
      (isClosed_eq (EuclideanSpace.proj (0 : Fin n)).continuous continuous_const)
  have hKt : ∀ v ∈ K, ∀ r : ℝ, 0 ≤ r → r < ε → clampZeroth (setZeroth v r) ∈ Φ.target ∧
      (clampZeroth (setZeroth v r)).1 = setZeroth v r := by
    intro v hv r hr hrε
    have he : (clampZeroth (setZeroth v r)).1 = setZeroth v r := by
      show setZeroth (setZeroth v r) (max (setZeroth v r 0) 0) = _
      rw [setZeroth_setZeroth, setZeroth_apply_zero, max_eq_left hr]
    refine ⟨?_, he⟩
    rw [← hVt]
    show (clampZeroth (setZeroth v r)).1 ∈ V
    rw [he]
    refine hbox _ ?_ (by rw [setZeroth_apply_zero, abs_of_nonneg hr]; exact hrε)
    rw [setZeroth_setZeroth]
    have : setZeroth v 0 = v := by
      have h := setZeroth_self v
      rwa [show v 0 = 0 from hv.1] at h
    rw [this]
    exact hball hv.2
  set B : Set X := Φ.source ∩ boundary n X ∩ {z | (Φ z).1 ∈ closedBall (Φ x).1 δ} with hB
  set W : Set X := Φ.source ∩ {z | setZeroth (Φ z).1 0 ∈ ball (Φ x).1 δ} with hW
  set C : Set X := Φ.source ∩ {z | setZeroth (Φ z).1 0 ∈ ball (Φ x).1 δ ∧ (Φ z).1 0 < a} with hC
  set c : X × ℝ → X := fun q => Φ.symm (clampZeroth (setZeroth (Φ q.1).1 (a * q.2))) with hc
  have hzero : ∀ v : EuclideanHalfSpace n, v.1 0 = 0 → setZeroth v.1 0 = v.1 := fun v hv => by
    have h := setZeroth_self v.1
    rwa [hv] at h
  have hBK : ∀ y ∈ B, (Φ y).1 ∈ K := fun y hy =>
    ⟨(mem_boundary_iff_of_mem_source Φ hy.1.1).1 hy.1.2, hy.2⟩
  have har : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ a * r ∧ a * r < ε := fun r hr =>
    ⟨mul_nonneg ha0.le hr.1, lt_of_le_of_lt (mul_le_of_le_one_right ha0.le hr.2) (half_lt_self hε)⟩
  have hct : ∀ q ∈ B ×ˢ Icc (0 : ℝ) 1,
      clampZeroth (setZeroth (Φ q.1).1 (a * q.2)) ∈ Φ.target ∧
      (Φ (c q)).1 = setZeroth (Φ q.1).1 (a * q.2) := by
    rintro ⟨y, r⟩ ⟨hy, hr⟩
    obtain ⟨h1, h2⟩ := hKt _ (hBK y hy) _ (har r hr).1 (har r hr).2
    exact ⟨h1, by rw [hc, Φ.right_inv h1, h2]⟩
  have hπ : ContinuousOn (fun z => setZeroth (Φ z).1 0) Φ.source :=
    (continuous_setZeroth.comp (continuous_subtype_val.prodMk continuous_const)).comp_continuousOn
      Φ.continuousOn
  have hWo : IsOpen W := hπ.isOpen_inter_preimage Φ.open_source isOpen_ball
  refine ⟨B, W, C, c, hWo, ⟨hΦ, by
    show setZeroth (Φ x).1 0 ∈ ball (Φ x).1 δ
    rw [hzero _ h0]; exact mem_ball_self hδ⟩, ?_⟩
  refine ⟨?_, fun y hy => hy.1.2, fun y hy => ⟨⟨hy.2.1, hy.1⟩, ?_⟩, ?_, ?_, fun y hy => ?_,
    fun y hy r hr h => ?_, ?_, fun z => ?_⟩
  · have hKc' : IsCompact (Subtype.val ⁻¹' K : Set (EuclideanHalfSpace n)) :=
      IsClosedEmbedding.isCompact_preimage (IsClosed.isClosedEmbedding_subtypeVal
          (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin n)).continuous)) hKc
    have hsub : (Subtype.val ⁻¹' K : Set (EuclideanHalfSpace n)) ⊆ Φ.target := fun v hv => by
      have h := hKt v.1 hv 0 le_rfl hε
      have e : clampZeroth (setZeroth v.1 0) = v := Subtype.ext (by rw [h.2, hzero v hv.1])
      exact e ▸ h.1
    have e : B = Φ.symm '' (Subtype.val ⁻¹' K) := by
      ext y
      constructor
      · exact fun hy => ⟨Φ y, hBK y hy, Φ.left_inv hy.1.1⟩
      · rintro ⟨v, hv, rfl⟩
        have hs := Φ.map_target (hsub hv)
        refine ⟨⟨hs, (mem_boundary_iff_of_mem_source Φ hs).2 ?_⟩, ?_⟩
        · rw [Φ.right_inv (hsub hv)]; exact hv.1
        · rw [mem_ofPred_eq, Φ.right_inv (hsub hv)]; exact hv.2
    exact e ▸ hKc'.image_of_continuousOn (Φ.continuousOn_symm.mono hsub)
  · show (Φ y).1 ∈ closedBall (Φ x).1 δ
    rw [← hzero _ ((mem_boundary_iff_of_mem_source Φ hy.2.1).1 hy.1)]
    exact ball_subset_closedBall hy.2.2
  · refine Φ.continuousOn_symm.comp (continuous_clampZeroth.comp_continuousOn ?_)
      fun q hq => (hct q hq).1
    have h1 : ContinuousOn (fun q : X × ℝ => (Φ q.1).1) (B ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_subtype_val.comp_continuousOn Φ.continuousOn).comp continuous_fst.continuousOn
        fun q hq => hq.1.1.1
    exact continuous_setZeroth.comp_continuousOn
      (h1.prodMk (continuous_const.mul continuous_snd).continuousOn)
  · intro q hq q' hq' he
    have h : setZeroth (Φ q.1).1 (a * q.2) = setZeroth (Φ q'.1).1 (a * q'.2) := by
      rw [← (hct q hq).2, ← (hct q' hq').2, he]
    have hr := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v 0) h
    simp only [setZeroth_apply_zero] at hr
    have hy := congrArg (fun v => setZeroth v 0) h
    simp only [setZeroth_setZeroth] at hy
    rw [hzero _ (hBK _ hq.1).1, hzero _ (hBK _ hq'.1).1] at hy
    exact Prod.ext (Φ.injOn hq.1.1.1 hq'.1.1.1 (Subtype.ext hy))
      (mul_left_cancel₀ ha0.ne' hr)
  · have e : clampZeroth (setZeroth (Φ y).1 (a * 0)) = Φ y := Subtype.ext <| by
      rw [mul_zero, (hKt _ (hBK y hy) 0 le_rfl hε).2, hzero _ (hBK y hy).1]
    show Φ.symm (clampZeroth (setZeroth (Φ y).1 (a * 0))) = y
    rw [e, Φ.left_inv hy.1.1]
  · have hs : c (y, r) ∈ Φ.source := Φ.map_target (hct (y, r) ⟨hy, hr⟩).1
    have h1 := (mem_boundary_iff_of_mem_source Φ hs).1 h
    rw [(hct (y, r) ⟨hy, hr⟩).2, setZeroth_apply_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left ha0.ne'
  · have h2 : ContinuousOn (fun z => (setZeroth (Φ z).1 0, (Φ z).1 0)) Φ.source :=
      hπ.prodMk (((EuclideanSpace.proj (0 : Fin n)).continuous.comp
        continuous_subtype_val).comp_continuousOn Φ.continuousOn)
    exact h2.isOpen_inter_preimage Φ.open_source (isOpen_ball.prod isOpen_Iio)
  · constructor
    · rintro ⟨hzs, hzb, hza⟩
      have hv : setZeroth (Φ z).1 0 ∈ K := ⟨setZeroth_apply_zero _ _, ball_subset_closedBall hzb⟩
      obtain ⟨ht, he⟩ := hKt _ hv 0 le_rfl hε
      rw [setZeroth_setZeroth] at ht he
      set y : X := Φ.symm (clampZeroth (setZeroth (Φ z).1 0)) with hy
      have hys : y ∈ Φ.source := Φ.map_target ht
      have hyv : (Φ y).1 = setZeroth (Φ z).1 0 := by rw [hy, Φ.right_inv ht, he]
      have hyb : y ∈ boundary n X :=
        (mem_boundary_iff_of_mem_source Φ hys).2 (by rw [hyv, setZeroth_apply_zero])
      refine ⟨y, ⟨⟨⟨hys, hyb⟩, by rw [mem_ofPred_eq, hyv]; exact hv.2⟩, hys, ?_⟩,
        (Φ z).1 0 / a, ⟨div_nonneg (Φ z).2 ha0.le, (div_lt_one ha0).2 hza⟩, ?_⟩
      · rw [mem_ofPred_eq, hyv, setZeroth_setZeroth]; exact hzb
      · have e : setZeroth (Φ y).1 (a * ((Φ z).1 0 / a)) = (Φ z).1 := by
          rw [hyv, setZeroth_setZeroth, mul_div_cancel₀ _ ha0.ne', setZeroth_self]
        have e' : clampZeroth (setZeroth (Φ y).1 (a * ((Φ z).1 0 / a))) = Φ z := by
          rw [e]
          refine Subtype.ext ?_
          show setZeroth (Φ z).1 (max ((Φ z).1 0) 0) = (Φ z).1
          rw [max_eq_left (Φ z).2, setZeroth_self]
        show Φ.symm (clampZeroth (setZeroth (Φ y).1 (a * ((Φ z).1 0 / a)))) = z
        rw [e', Φ.left_inv hzs]
    · rintro ⟨y, hy, r, hr, rfl⟩
      have hq : (y, r) ∈ B ×ˢ Icc (0 : ℝ) 1 := ⟨hy.1, hr.1, hr.2.le⟩
      refine ⟨Φ.map_target (hct _ hq).1, ?_, ?_⟩
      · rw [(hct _ hq).2, setZeroth_setZeroth]; exact hy.2.2
      · rw [(hct _ hq).2, setZeroth_apply_zero]
        exact mul_lt_of_lt_one_right ha0 hr.2

variable {Y : Set X}

/-- The point of parameter `u` on the segment over `y` from the depth `g y` up to the height
one. -/
private noncomputable def strip (c : X × ℝ → X) (g : X → ℝ) (q : X × ℝ) : X × ℝ :=
  (if 0 ≤ g q.1 + q.2 * (1 - g q.1) then c (q.1, g q.1 + q.2 * (1 - g q.1)) else q.1,
    min (g q.1 + q.2 * (1 - g q.1)) 0)

open Classical in
/-- The slide from the depth `g` to the depth `f` along a chart. -/
private noncomputable def slide (B : Set X) (c : X × ℝ → X) (g f : X → ℝ) (z : X × ℝ) : X × ℝ :=
  if h : ∃ q ∈ B ×ˢ Icc (0 : ℝ) 1, strip c g q = z then strip c f h.choose else z

section Slide

variable {B W C : Set X} {c : X × ℝ → X} {f g : X → ℝ}

omit [TopologicalSpace X] in
/-- The height of a point of a segment stays between the depth and one. -/
private theorem height_mem (hg : ∀ x, g x ≤ 0) {y : X} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    g y + u * (1 - g y) ∈ Icc (g y) 1 :=
  ⟨le_add_of_nonneg_right (mul_nonneg hu.1 (by linarith [hg y])), by nlinarith [hu.2, hg y]⟩

/-- The points of a segment lie in the union. -/
private theorem strip_mem (h : IsCollarChart Y B W C c) (hg : ∀ x, g x ≤ 0) {q : X × ℝ}
    (hq : q ∈ B ×ˢ Icc (0 : ℝ) 1) : strip c g q ∈ underGraph Y g := by
  obtain ⟨h1, -⟩ := height_mem hg (y := q.1) hq.2
  by_cases h0 : 0 ≤ g q.1 + q.2 * (1 - g q.1)
  · exact Or.inl (min_eq_right h0)
  · refine Or.inr ⟨?_, ?_, min_le_right _ _⟩
    · simp only [strip, if_neg h0]
      exact h.subset hq.1
    · simp only [strip, if_neg h0]
      exact le_min h1 (hg _)

/-- The segments depend continuously on their parameters. -/
private theorem continuousOn_strip (h : IsCollarChart Y B W C c) (hg : ∀ x, g x ≤ 0)
    (hgc : Continuous g) : ContinuousOn (strip c g) (B ×ˢ Icc (0 : ℝ) 1) := by
  have hr : Continuous fun q : X × ℝ => g q.1 + q.2 * (1 - g q.1) := by fun_prop
  refine ContinuousOn.prodMk ?_ (hr.min continuous_const).continuousOn
  refine ContinuousOn.if ?_ ?_ continuous_fst.continuousOn
  · rintro q ⟨hq, hqf⟩
    have h0 : g q.1 + q.2 * (1 - g q.1) = 0 :=
      (frontier_le_subset_eq continuous_const hr hqf).symm
    rw [h0]
    exact h.map_zero q.1 hq.1
  · refine h.continuousOn.comp (continuous_fst.prodMk hr).continuousOn ?_
    rintro q ⟨hq, hqc⟩
    rw [(isClosed_le continuous_const hr).closure_eq] at hqc
    exact ⟨hq.1, hqc, (height_mem hg hq.2).2⟩

/-- The segments over different points, and the heights on one, are different. -/
private theorem injOn_strip (h : IsCollarChart Y B W C c) (hg : ∀ x, g x ≤ 0) :
    InjOn (strip c g) (B ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨y, u⟩ ⟨hy, hu⟩ ⟨y', u'⟩ ⟨hy', hu'⟩ he
  set r := g y + u * (1 - g y) with hr
  set r' := g y' + u' * (1 - g y') with hr'
  have e1 : (if 0 ≤ r then c (y, r) else y) = if 0 ≤ r' then c (y', r') else y' :=
    congrArg Prod.fst he
  have e2 : min r 0 = min r' 0 := congrArg Prod.snd he
  have key : y = y' ∧ r = r' := by
    by_cases h0 : 0 ≤ r
    · have h0' : 0 ≤ r' := by
        by_contra h'
        rw [min_eq_right h0, min_eq_left (not_le.1 h').le] at e2
        exact h' e2.le
      rw [if_pos h0, if_pos h0'] at e1
      exact Prod.mk_inj.1 (h.injOn (x₁ := (y, r)) ⟨hy, h0, (height_mem hg hu).2⟩
        (x₂ := (y', r')) ⟨hy', h0', (height_mem hg hu').2⟩ e1)
    · have h0' : ¬ 0 ≤ r' := fun h' => by
        rw [min_eq_left (not_le.1 h0).le, min_eq_right h'] at e2
        exact h0 e2.ge
      rw [if_neg h0, if_neg h0'] at e1
      rw [min_eq_left (not_le.1 h0).le, min_eq_left (not_le.1 h0').le] at e2
      exact ⟨e1, e2⟩
  obtain ⟨rfl, hrr⟩ := key
  refine Prod.ext rfl (mul_right_cancel₀ (b := 1 - g y) (by linarith [hg y]) ?_)
  show u * (1 - g y) = u' * (1 - g y)
  linarith

/-- On a segment the slide is the segment of the new depth with the same parameter. -/
private theorem slide_strip (h : IsCollarChart Y B W C c) (hg : ∀ x, g x ≤ 0) {q : X × ℝ}
    (hq : q ∈ B ×ˢ Icc (0 : ℝ) 1) : slide B c g f (strip c g q) = strip c f q := by
  have he : ∃ q' ∈ B ×ˢ Icc (0 : ℝ) 1, strip c g q' = strip c g q := ⟨q, hq, rfl⟩
  simp only [slide, dif_pos he]
  exact congrArg _ (injOn_strip h hg he.choose_spec.1 hq he.choose_spec.2)

/-- Outside the open part of the chart the slide changes nothing. -/
private theorem slide_of_notMem (h : IsCollarChart Y B W C c) (hg : ∀ x, g x ≤ 0)
    (hfg : ∀ y ∈ Y \ W, f y = g y) {z : X × ℝ} (hz : z.1 ∉ C) : slide B c g f z = z := by
  by_cases he : ∃ q ∈ B ×ˢ Icc (0 : ℝ) 1, strip c g q = z
  · obtain ⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩ := he
    rw [slide_strip h hg (q := (y, u)) ⟨hy, hu⟩]
    rcases eq_or_lt_of_le hu.2 with hu1 | hu1
    · simp only at hu1
      subst hu1
      simp [strip]
    · have hyW : y ∉ W := fun hyW => hz <| by
        have hlt : g y + u * (1 - g y) < 1 := by nlinarith [hg y]
        rw [h.mem_iff]
        by_cases h0 : 0 ≤ g y + u * (1 - g y)
        · exact ⟨y, ⟨hy, hyW⟩, _, ⟨h0, hlt⟩, by simp [strip, h0]⟩
        · exact ⟨y, ⟨hy, hyW⟩, 0, ⟨le_rfl, one_pos⟩, by simp [strip, h0, h.map_zero y hy]⟩
      simp only [strip, hfg y ⟨h.subset hy, hyW⟩]
  · simp only [slide, dif_neg he]

/-- A point of the union over the open part of the chart is on a segment. -/
private theorem exists_strip_eq (h : IsCollarChart Y B W C c) (hg : ∀ x, g x ≤ 0) {z : X × ℝ}
    (hz : z ∈ underGraph Y g) (hzC : z.1 ∈ C) :
    ∃ q ∈ B ×ˢ Icc (0 : ℝ) 1, strip c g q = z := by
  obtain ⟨y, hy, r, hr, he⟩ := (h.mem_iff _).1 hzC
  have hp : ∀ s ∈ Icc (g y) 1, ∃ u ∈ Icc (0 : ℝ) 1, g y + u * (1 - g y) = s := fun s hs => by
    have hd : 0 < 1 - g y := by linarith [hg y]
    exact ⟨(s - g y) / (1 - g y), ⟨div_nonneg (by linarith [hs.1]) hd.le,
      (div_le_one hd).2 (by linarith [hs.2])⟩, by rw [div_mul_cancel₀ _ hd.ne']; ring⟩
  rcases eq_or_ne z.2 0 with hz2 | hz2
  · obtain ⟨u, hu, hur⟩ := hp r ⟨(hg y).trans hr.1, hr.2.le⟩
    refine ⟨(y, u), ⟨hy.1, hu⟩, ?_⟩
    simp only [strip, hur, if_pos hr.1, min_eq_right hr.1]
    exact Prod.ext he hz2.symm
  · obtain ⟨hzY, hzg, hz0⟩ := hz.resolve_left hz2
    have hr0 : r = 0 := h.eq_zero y hy.1 r ⟨hr.1, hr.2.le⟩ (he ▸ hzY)
    have hyz : y = z.1 := by rw [← he, hr0, h.map_zero y hy.1]
    have hz0' : ¬ 0 ≤ z.2 := fun h' => hz2 (le_antisymm hz0 h')
    obtain ⟨u, hu, hur⟩ := hp z.2 ⟨hyz ▸ hzg, hz0.trans zero_le_one⟩
    refine ⟨(y, u), ⟨hy.1, hu⟩, ?_⟩
    simp only [strip, hur, if_neg hz0', min_eq_left hz0]
    exact Prod.ext hyz rfl

/-- The slide maps the one union into the other, and the opposite slide undoes it. -/
private theorem slide_mem_and_slide_slide (h : IsCollarChart Y B W C c) (hg : ∀ x, g x ≤ 0)
    (hf : ∀ x, f x ≤ 0) (hfg : ∀ y ∈ Y \ W, f y = g y) {z : X × ℝ} (hz : z ∈ underGraph Y g) :
    slide B c g f z ∈ underGraph Y f ∧ slide B c f g (slide B c g f z) = z := by
  by_cases hzC : z.1 ∈ C
  · obtain ⟨q, hq, rfl⟩ := exists_strip_eq h hg hz hzC
    rw [slide_strip h hg hq]
    exact ⟨strip_mem h hf hq, slide_strip h hf hq⟩
  · rw [slide_of_notMem h hg hfg hzC]
    refine ⟨?_, slide_of_notMem h hf (fun y hy => (hfg y hy).symm) hzC⟩
    rcases hz with hz | ⟨hzY, hzg, hz0⟩
    · exact Or.inl hz
    · refine Or.inr ⟨hzY, ?_, hz0⟩
      rwa [hfg z.1 ⟨hzY, fun hW => hzC ((h.mem_iff _).2
        ⟨z.1, ⟨h.inter_subset ⟨hzY, hW⟩, hW⟩, 0, ⟨le_rfl, one_pos⟩,
          h.map_zero _ (h.inter_subset ⟨hzY, hW⟩)⟩)⟩]

/-- The slide is continuous on the union. -/
private theorem continuousOn_slide [T2Space X] (h : IsCollarChart Y B W C c)
    (hY : IsClosed Y) (hgc : Continuous g) (hfc : Continuous f) (hg : ∀ x, g x ≤ 0)
    (hf : ∀ x, f x ≤ 0) (hfg : ∀ y ∈ Y \ W, f y = g y) :
    ContinuousOn (slide B c g f) (underGraph Y g) := by
  have hK : IsCompact (B ×ˢ Icc (0 : ℝ) 1) := h.isCompact.prod isCompact_Icc
  have hA : IsClosed (underGraph Y g) :=
    (isClosed_eq continuous_snd continuous_const).union
      ((hY.preimage continuous_fst).inter ((isClosed_le (hgc.comp continuous_fst)
        continuous_snd).inter (isClosed_le continuous_snd continuous_const)))
  have h1 : ContinuousOn (slide B c g f) (strip c g '' (B ×ˢ Icc (0 : ℝ) 1)) :=
    continuousOn_image_of_isCompact hK (continuousOn_strip h hg hgc)
      ((continuousOn_strip h hf hfc).congr fun q hq => slide_strip h hg hq)
  have h2 : ContinuousOn (slide B c g f) (underGraph Y g ∩ Prod.fst ⁻¹' Cᶜ) :=
    continuousOn_id.congr fun z hz => slide_of_notMem h hg hfg hz.2
  refine (h1.union_of_isClosed h2 (hK.image_of_continuousOn (continuousOn_strip h hg hgc)).isClosed
    (hA.inter (h.isOpen.isClosed_compl.preimage continuous_fst))).mono fun z hz => ?_
  by_cases hzC : z.1 ∈ C
  · obtain ⟨q, hq, he⟩ := exists_strip_eq h hg hz hzC
    exact Or.inl ⟨q, hq, he⟩
  · exact Or.inr ⟨hz, hzC⟩

/-- **One step.** Depths that agree off a chart give homeomorphic unions, compatibly with the
lower ends of the segments. Points off the chart are kept, and a segment of unit depth that is
slid away becomes the lower half of the line of the chart over it. -/
theorem IsCollarChart.exists_homeomorph [T2Space X] (h : IsCollarChart Y B W C c)
    (hY : IsClosed Y) (hgc : Continuous g) (hfc : Continuous f) (hg : ∀ x, g x ≤ 0)
    (hf : ∀ x, f x ≤ 0) (hfg : ∀ y ∈ Y \ W, f y = g y) :
    ∃ e : underGraph Y g ≃ₜ underGraph Y f,
      (∀ z : underGraph Y g, z.1.1 ∈ Y → z.1.2 = g z.1.1 → (e z).1 = (z.1.1, f z.1.1)) ∧
      (∀ z : underGraph Y g, z.1.1 ∉ C → (e z).1 = z.1) ∧
      ∀ y ∈ B, g y = -1 → f y = 0 → ∀ (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1)
        (hz : (y, t - 1) ∈ underGraph Y g), (e ⟨(y, t - 1), hz⟩).1 = (c (y, t / 2), 0) := by
  have hgf : ∀ y ∈ Y \ W, g y = f y := fun y hy => (hfg y hy).symm
  refine ⟨
    { toFun := fun z => ⟨slide B c g f z.1, (slide_mem_and_slide_slide h hg hf hfg z.2).1⟩
      invFun := fun z => ⟨slide B c f g z.1, (slide_mem_and_slide_slide h hf hg hgf z.2).1⟩
      left_inv := fun z => Subtype.ext (slide_mem_and_slide_slide h hg hf hfg z.2).2
      right_inv := fun z => Subtype.ext (slide_mem_and_slide_slide h hf hg hgf z.2).2
      continuous_toFun := ((continuousOn_slide h hY hgc hfc hg hf hfg).comp_continuous
        continuous_subtype_val fun z => z.2).subtype_mk _
      continuous_invFun := ((continuousOn_slide h hY hfc hgc hf hg hgf).comp_continuous
        continuous_subtype_val fun z => z.2).subtype_mk _ }, ?_,
    fun z hz => slide_of_notMem h hg hfg hz, fun y hyB hgy hfy t ht hz => ?_⟩
  rotate_left
  · show slide B c g f (y, t - 1) = _
    have hu : t / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hq : strip c g (y, t / 2) = (y, t - 1) := by
      have hr : g y + t / 2 * (1 - g y) = t - 1 := by rw [hgy]; ring
      simp only [strip, hr]
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · simp [h1, h.map_zero y hyB]
      · rw [if_neg (by linarith), min_eq_left (by linarith)]
    rw [← hq, slide_strip h hg (q := (y, t / 2)) ⟨hyB, hu⟩]
    simp [strip, hfy, hu.1]
  rintro ⟨⟨y, s⟩, hz⟩ hyY hs
  obtain rfl : s = g y := hs
  show slide B c g f (y, g y) = (y, f y)
  by_cases hyB : y ∈ B
  · have hbot : ∀ d : X → ℝ, (∀ x, d x ≤ 0) → strip c d (y, 0) = (y, d y) := fun d hd => by
      rcases eq_or_lt_of_le (hd y) with h0 | h0
      · simp [strip, h0, h.map_zero y hyB]
      · simp [strip, not_le.2 h0, h0.le]
    rw [← hbot g hg, slide_strip h hg (q := (y, 0)) ⟨hyB, le_rfl, zero_le_one⟩, hbot f hf]
  · have hW : y ∉ W := fun hW => hyB (h.inter_subset ⟨hyY, hW⟩)
    have hC : y ∉ C := fun hC => by
      obtain ⟨y', hy', r, hr, he⟩ := (h.mem_iff _).1 hC
      have hr0 := h.eq_zero y' hy'.1 r ⟨hr.1, hr.2.le⟩ (he ▸ hyY)
      rw [hr0, h.map_zero y' hy'.1] at he
      exact hyB (he ▸ hy'.1)
    rw [slide_of_notMem h hg hfg (z := (y, g y)) hC, hfg y ⟨hyY, hW⟩]

end Slide

/-- A chart has a part round a given point of its base whose segments avoid a given closed set. -/
theorem IsCollarChart.exists_avoiding [T2Space X] [LocallyCompactSpace X] {Y B W C F : Set X}
    {c : X × ℝ → X} (h : IsCollarChart Y B W C c) (hW : IsOpen W) {x : X} (hx : x ∈ Y ∩ W)
    (hF : IsClosed F) (hxF : x ∉ F) :
    ∃ (B' W' C' : Set X) (c' : X × ℝ → X), IsOpen W' ∧ x ∈ W' ∧
      IsCollarChart Y B' W' C' c' ∧ Disjoint C' F := by
  have hxB := h.inter_subset hx
  have h0 : c (x, 0) ∉ F := by rwa [h.map_zero x hxB]
  have hnear : ∀ᶠ q in 𝓝[B ×ˢ Icc (0 : ℝ) 1] (x, (0 : ℝ)), c q ∉ F :=
    (h.continuousOn _ ⟨hxB, by simp⟩).eventually_mem (hF.isOpen_compl.mem_nhds h0)
  obtain ⟨U, hU, hUF⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnear
  obtain ⟨U₁, hU₁, J, hJ, hUJ⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨ε, hε, hεJ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hJ
  obtain ⟨K, hKnhds, hKU, hK⟩ := local_compact_nhds hU₁
  set η := min ε 1 with hη
  have hη0 : 0 < η := lt_min hε one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hsc : ∀ r ∈ Icc (0 : ℝ) 1, η * r ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨mul_nonneg hη0.le hr.1, mul_le_one₀ hη1 hr.1 hr.2⟩
  set B' := B ∩ K
  set W' := W ∩ interior K
  set C' := C \ c '' ((B \ W') ×ˢ Icc (0 : ℝ) 1 ∪ B ×ˢ Icc η 1)
  have hBW : IsCompact (B \ W') := h.isCompact.diff (hW.inter isOpen_interior)
  have hsub : (B \ W') ×ˢ Icc (0 : ℝ) 1 ∪ B ×ˢ Icc η 1 ⊆ B ×ˢ Icc (0 : ℝ) 1 := union_subset
    (prod_mono sdiff_subset subset_rfl) (prod_mono subset_rfl (Icc_subset_Icc hη0.le le_rfl))
  have hC' : ∀ z, z ∈ C' ↔ ∃ y ∈ B' ∩ W', ∃ r ∈ Ico (0 : ℝ) 1, c (y, η * r) = z := fun z => by
    constructor
    · rintro ⟨hz, hne⟩
      obtain ⟨y, hy, r, hr, rfl⟩ := (h.mem_iff z).1 hz
      have hyW : y ∈ W' := by
        by_contra hW'
        exact hne ⟨(y, r), Or.inl ⟨⟨hy.1, hW'⟩, hr.1, hr.2.le⟩, rfl⟩
      have hrη : r < η := by
        by_contra hrη
        exact hne ⟨(y, r), Or.inr ⟨hy.1, not_lt.1 hrη, hr.2.le⟩, rfl⟩
      refine ⟨y, ⟨⟨hy.1, interior_subset hyW.2⟩, hyW⟩, r / η,
        ⟨div_nonneg hr.1 hη0.le, (div_lt_one hη0).2 hrη⟩, ?_⟩
      rw [mul_div_cancel₀ _ hη0.ne']
    · rintro ⟨y, ⟨hy, hyW⟩, r, hr, rfl⟩
      have hr' : η * r < η := mul_lt_of_lt_one_right hη0 hr.2
      refine ⟨(h.mem_iff _).2 ⟨y, ⟨hy.1, hyW.1⟩, η * r,
        ⟨mul_nonneg hη0.le hr.1, hr'.trans_le hη1⟩, rfl⟩, ?_⟩
      rintro ⟨q, hq, he⟩
      obtain rfl := h.injOn (hsub hq) ⟨hy.1, hsc r ⟨hr.1, hr.2.le⟩⟩ he
      rcases hq with hq | hq
      · exact hq.1.2 hyW
      · exact hq.2.1.not_gt hr'
  refine ⟨B', W', C', fun q => c (q.1, η * q.2), hW.inter isOpen_interior,
    ⟨hx.2, mem_interior_iff_mem_nhds.2 hKnhds⟩, ⟨h.isCompact.inter_right hK.isClosed,
      inter_subset_left.trans h.subset,
      fun y hy => ⟨h.inter_subset ⟨hy.1, hy.2.1⟩, interior_subset hy.2.2⟩,
      h.continuousOn.comp (by fun_prop) fun q hq => ⟨hq.1.1, hsc _ hq.2⟩,
      fun q hq q' hq' he => ?_, fun y hy => by simpa using h.map_zero y hy.1,
      fun y hy r hr hY => ?_, ?_, hC'⟩, ?_⟩
  · have he' := Prod.ext_iff.1 (h.injOn (x₁ := (q.1, η * q.2)) ⟨hq.1.1, hsc _ hq.2⟩
      (x₂ := (q'.1, η * q'.2)) ⟨hq'.1.1, hsc _ hq'.2⟩ he)
    exact Prod.ext he'.1 (mul_left_cancel₀ hη0.ne' he'.2)
  · exact (mul_eq_zero.1 (h.eq_zero y hy.1 _ (hsc r hr) hY)).resolve_left hη0.ne'
  · exact h.isOpen.sdiff (((hBW.prod isCompact_Icc).union
      (h.isCompact.prod isCompact_Icc)).image_of_continuousOn (h.continuousOn.mono hsub)).isClosed
  · refine disjoint_left.2 fun z hz => ?_
    obtain ⟨y, hy, r, hr, rfl⟩ := (hC' z).1 hz
    refine hUF ⟨hUJ ⟨hKU hy.1.2, hεJ ?_⟩, hy.1.1, hsc r ⟨hr.1, hr.2.le⟩⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hη0.le hr.1)]
    exact (mul_le_of_le_one_right hη0.le hr.2.le).trans (min_le_left _ _)

/-- **Absorption of segments over the boundary, relative to a closed set.** For a compact manifold
the union of `X × 0` with segments over the boundary points, of continuous depth, is homeomorphic
to `X`, the lower end of each segment going to the boundary point below which it hangs. The points
of a closed set are kept when the depth is zero near those of them on the boundary. -/
theorem exists_homeomorph_underGraph_fixing [CompactSpace X] (hX : IsTopologicalManifold n X)
    {f : X → ℝ} (hfc : Continuous f) (hf : ∀ x, f x ≤ 0) {F : Set X} (hF : IsClosed F)
    (hFf : ∀ y ∈ F ∩ boundary n X, ∀ᶠ z in 𝓝 y, f z = 0) :
    ∃ e : underGraph (boundary n X) f ≃ₜ X,
      (∀ z : underGraph (boundary n X) f,
        z.1.1 ∈ boundary n X → z.1.2 = f z.1.1 → e z = z.1.1) ∧
      ∀ x ∈ F, e ⟨(x, 0), Or.inl rfl⟩ = x := by
  have : T2Space X := hX.t2Space
  have hY : IsClosed (boundary n X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have hsmall : ∀ x ∈ boundary n X \ F, ∃ (B W C : Set X) (c : X × ℝ → X) (φ : C(X, ℝ)),
      IsCollarChart (boundary n X) B W C c ∧ Disjoint C F ∧ (∀ z ∉ W, φ z = 0) ∧
      (∀ z, φ z ∈ Icc (0 : ℝ) 1) ∧ ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, φ z = 1 := by
    intro x hx
    obtain ⟨B₀, W₀, C₀, c₀, hW₀, hxW₀, h₀⟩ := exists_isCollarChart hX hx.1
    obtain ⟨B, W, C, c, hW, hxW, h, hd⟩ := h₀.exists_avoiding hW₀ ⟨hx.1, hxW₀⟩ hF hx.2
    obtain ⟨U, hU, hxU, hUW⟩ : ∃ U, IsOpen U ∧ x ∈ U ∧ closure U ⊆ W := by
      obtain ⟨t, ht, htc, htW⟩ := exists_mem_nhds_isClosed_subset (hW.mem_nhds hxW)
      exact ⟨interior t, isOpen_interior, mem_interior_iff_mem_nhds.2 ht,
        (closure_minimal interior_subset htc).trans htW⟩
    obtain ⟨φ, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed hW.isClosed_compl
      isClosed_closure (disjoint_compl_left.mono_right hUW)
    exact ⟨B, W, C, c, φ, h, hd, fun z hz => h0 hz, h01, U, hU, hxU,
      fun z hz => h1 (subset_closure hz)⟩
  choose! B W C c φ hchart hCF hφ0 hφ01 U hU hxU hφU using hsmall
  set Z := boundary n X \ interior {z | f z = 0}
  have hZF : Z ⊆ boundary n X \ F := fun z hz =>
    ⟨hz.1, fun hzF => hz.2 (mem_interior_iff_mem_nhds.2 (hFf z ⟨hzF, hz.1⟩))⟩
  obtain ⟨t, htZ, ht⟩ := (hY.sdiff isOpen_interior).isCompact.elim_nhds_subcover U fun x hx =>
    (hU x (hZF hx)).mem_nhds (hxU x (hZF hx))
  classical
  set w : Finset X → X → ℝ := fun s z => f z * max 0 (1 - ∑ i ∈ s, φ i z) with hw
  have hwc : ∀ s, Continuous (w s) := fun s =>
    hfc.mul (continuous_const.max (continuous_const.sub
      (continuous_finsetSum _ fun i _ => (φ i).continuous)))
  have hw0 : ∀ s z, w s z ≤ 0 := fun s z =>
    mul_nonpos_of_nonpos_of_nonneg (hf z) (le_max_left _ _)
  have step : ∀ s ⊆ t, ∃ e : underGraph (boundary n X) f ≃ₜ underGraph (boundary n X) (w s),
      (∀ z : underGraph (boundary n X) f, z.1.1 ∈ boundary n X → z.1.2 = f z.1.1 →
        (e z).1 = (z.1.1, w s z.1.1)) ∧
      ∀ z : underGraph (boundary n X) f, z.1.1 ∈ F → (e z).1 = z.1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have hwe : w ∅ = f := funext fun z => by simp [hw]
      rw [hwe]
      exact ⟨Homeomorph.refl _, fun z _ hz => Prod.ext rfl hz, fun z _ => rfl⟩
    | insert i s his ih =>
      intro hst
      obtain ⟨e, he, heF⟩ := ih fun j hj => hst (Finset.mem_insert_of_mem hj)
      have hi : i ∈ boundary n X \ F := hZF (htZ i (hst (Finset.mem_insert_self i s)))
      obtain ⟨e', he', heC, -⟩ := (hchart i hi).exists_homeomorph hY (hwc s) (hwc (insert i s))
        (hw0 s) (hw0 _) fun y hy => by simp [hw, Finset.sum_insert his, hφ0 i hi y hy.2]
      refine ⟨e.trans e', fun z hzY hz => ?_, fun z hz => ?_⟩
      · have h1 := he z hzY hz
        show (e' (e z)).1 = _
        rw [he' (e z) (by rw [h1]; exact hzY) (by rw [h1]), h1]
      · have h1 := heF z hz
        show (e' (e z)).1 = _
        rw [heC (e z) (by rw [h1]; exact disjoint_right.1 (hCF i hi) hz), h1]
  obtain ⟨e, he, heF⟩ := step t Finset.Subset.rfl
  have hwt : ∀ y ∈ boundary n X, w t y = 0 := by
    intro y hy
    by_cases hy0 : y ∈ interior {z | f z = 0}
    · simp [hw, (interior_subset hy0 : y ∈ {z | f z = 0}).out]
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht ⟨hy, hy0⟩)
    have h1 : 1 ≤ ∑ j ∈ t, φ j y := by
      rw [← hφU i (hZF (htZ i hi)) y hyi]
      exact Finset.single_le_sum (fun j hj => (hφ01 j (hZF (htZ j hj)) y).1) hi
    simp [hw, max_eq_left (sub_nonpos.2 h1)]
  have hflat : ∀ z ∈ underGraph (boundary n X) (w t), z.2 = 0 := by
    rintro z (hz | ⟨hzY, hz1, hz2⟩)
    · exact hz
    · rw [hwt _ hzY] at hz1
      exact le_antisymm hz2 hz1
  let p : underGraph (boundary n X) (w t) ≃ₜ X :=
    { toFun := fun z => z.1.1
      invFun := fun x => ⟨(x, 0), Or.inl rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl (hflat _ z.2).symm)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _ }
  refine ⟨e.trans p, fun z hzY hz => ?_, fun x hx => ?_⟩
  · show (e z).1.1 = _
    rw [he z hzY hz]
  · show (e _).1.1 = _
    rw [heF _ hx]

/-- **Absorption of segments over the boundary.** For a compact manifold the union of `X × 0`
with segments over the boundary points, of continuous depth, is homeomorphic to `X`, the lower
end of each segment going to the boundary point below which it hangs. -/
theorem exists_homeomorph_underGraph [CompactSpace X] (hX : IsTopologicalManifold n X)
    {f : X → ℝ} (hfc : Continuous f) (hf : ∀ x, f x ≤ 0) :
    ∃ e : underGraph (boundary n X) f ≃ₜ X, ∀ z : underGraph (boundary n X) f,
      z.1.1 ∈ boundary n X → z.1.2 = f z.1.1 → e z = z.1.1 := by
  obtain ⟨e, he, -⟩ := exists_homeomorph_underGraph_fixing hX hfc hf isClosed_empty
    fun y hy => hy.1.elim
  exact ⟨e, he⟩

/-- **Collar neighbourhood theorem** for compact topological manifolds: the boundary has a closed
collar whose part of height less than one is open. -/
theorem exists_boundaryCollar [CompactSpace X] (hX : IsTopologicalManifold n X) :
    ∃ k : C(boundary n X × I, X), IsClosedEmbedding k ∧ (∀ y, k (y, 0) = y) ∧
      (∀ y t, k (y, t) ∈ boundary n X → t = 0) ∧
      IsOpen (k '' {p | (p.2 : ℝ) < 1}) := by
  have : T2Space X := hX.t2Space
  have hY : IsClosed (boundary n X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  obtain ⟨e, he⟩ := exists_homeomorph_underGraph hX (f := fun _ => -1) continuous_const
    (fun _ => by norm_num)
  have : CompactSpace (boundary n X) := isCompact_iff_compactSpace.1 hY.isCompact
  let k₀ : C(boundary n X × I, underGraph (boundary n X) fun _ => -1) :=
    ⟨fun p => ⟨(p.1, (p.2 : ℝ) - 1), Or.inr ⟨p.1.2, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩⟩,
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const)).subtype_mk _⟩
  have hk₀ : Function.Injective k₀ := fun p q h => by
    have h' := congrArg (fun z : underGraph (boundary n X) fun _ => -1 => z.1) h
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h'
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (by linarith))
  have hbot : ∀ y, e (k₀ (y, 0)) = y := fun y => he _ y.2 (by simp [k₀])
  refine ⟨(e : C(underGraph (boundary n X) fun _ => -1, X)).comp k₀,
    ((e : C(underGraph (boundary n X) fun _ => -1, X)).comp k₀).continuous.isClosedEmbedding
      (e.injective.comp hk₀), hbot, fun y t h => ?_, ?_⟩
  · have h1 := hbot ⟨_, h⟩
    exact (Prod.mk_inj.1 (hk₀ (e.injective h1))).2.symm
  · have himg : k₀ '' {p | (p.2 : ℝ) < 1} =
        {z : underGraph (boundary n X) fun _ => -1 | z.1.2 < 0} := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        show (p.2 : ℝ) - 1 < 0
        have hp' : (p.2 : ℝ) < 1 := hp
        linarith
      · intro hz
        obtain ⟨hzY, hz1, hz2⟩ := z.2.resolve_left (ne_of_lt hz)
        refine ⟨(⟨z.1.1, hzY⟩, ⟨z.1.2 + 1, by linarith, by linarith⟩), ?_, ?_⟩
        · show z.1.2 + 1 < 1
          have hz' : z.1.2 < 0 := hz
          linarith
        · exact Subtype.ext (Prod.ext rfl (by simp [k₀]))
    rw [ContinuousMap.coe_comp, image_comp, himg]
    exact e.isOpenMap _ (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)

end TopManifold
