import Canon.Models.FigureEightCurl

open Set Real
open Khovanov
open Khovanov.PlaneDiagram

namespace FigureEightCurl

/-- If finitely many pairwise disjoint open sets cover `A`, and each of them cuts `A` in a connected
set, then `A` has as many components as there are sets in the cover.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma ncomp_eq_of_cover {E K : Type*} [TopologicalSpace E] [Finite K] {A : Set E} (V : K → Set E)
    (hopen : ∀ i, IsOpen (V i)) (hsep : Pairwise (Function.onFun Disjoint V))
    (hcov : A ⊆ ⋃ i, V i) (hpiece : ∀ i, IsConnected (A ∩ V i)) :
    CurveDiagram.ncomp A = Nat.card K := by
  -- label each point of `A` by the unique member of the cover containing it
  have hex : ∀ a : A, ∃ i, (a : E) ∈ V i := fun a => mem_iUnion.1 (hcov a.2)
  choose idx hidx using hex
  have huniq : ∀ (a : A) (i : K), (a : E) ∈ V i → idx a = i := by
    intro a i hi
    by_contra hne
    exact (hsep hne).notMem_of_mem_left (hidx a) hi
  -- the label is locally constant
  have hlc : ∀ s : Set K, IsOpen (idx ⁻¹' s) := by
    intro s
    refine isOpen_iff_forall_mem_open.2 fun a ha =>
      ⟨(Subtype.val : A → E) ⁻¹' V (idx a), fun b hb => ?_,
        (hopen _).preimage continuous_subtype_val, hidx a⟩
    have hb' : (b : E) ∈ V (idx a) := hb
    have hab : idx b = idx a := huniq b (idx a) hb'
    change idx b ∈ s
    rw [hab]
    exact ha
  have hclopen : ∀ i, IsClopen (idx ⁻¹' {i}) := by
    intro i
    refine ⟨isOpen_compl_iff.1 ?_, hlc _⟩
    rw [← preimage_compl]
    exact hlc _
  have hpre : ∀ i, IsPreconnected ((Subtype.val : A → E) ⁻¹' V i) := by
    intro i
    have himage : IsPreconnected
        ((Subtype.val : A → E) '' ((Subtype.val : A → E) ⁻¹' V i)) := by
      rw [Subtype.image_preimage_coe]
      exact (hpiece i).isPreconnected
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.1 himage
  -- so two points share a component exactly when they share a label
  have hsame : ∀ a b : A, connectedComponent a = connectedComponent b ↔ idx a = idx b := by
    intro a b
    constructor
    · intro h
      have hb : b ∈ connectedComponent a := by
        rw [h]
        exact mem_connectedComponent
      have ha : a ∈ idx ⁻¹' {idx a} := mem_preimage.2 (mem_singleton (idx a))
      have hba : b ∈ idx ⁻¹' {idx a} := (hclopen (idx a)).connectedComponent_subset ha hb
      exact (mem_singleton_iff.1 (mem_preimage.1 hba)).symm
    · intro h
      have hb : (b : E) ∈ V (idx a) := by
        rw [h]
        exact hidx b
      have ha : a ∈ (Subtype.val : A → E) ⁻¹' V (idx a) := hidx a
      have hb' : b ∈ (Subtype.val : A → E) ⁻¹' V (idx a) := hb
      exact connectedComponent_eq ((hpre (idx a)).subset_connectedComponent ha hb')
  choose pt hpt using fun i => (hpiece i).nonempty
  have hlabel : ∀ i, idx ⟨pt i, (hpt i).1⟩ = i := fun i => huniq _ i (hpt i).2
  have hbij : Function.Bijective
      (fun i : K => ConnectedComponents.mk (⟨pt i, (hpt i).1⟩ : A)) := by
    constructor
    · intro i j hij
      have hcc : connectedComponent (⟨pt i, (hpt i).1⟩ : A) =
          connectedComponent (⟨pt j, (hpt j).1⟩ : A) := ConnectedComponents.coe_eq_coe.1 hij
      exact (hlabel i).symm.trans (((hsame _ _).1 hcc).trans (hlabel j))
    · intro z
      obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe z
      exact ⟨idx a, ConnectedComponents.coe_eq_coe.2 ((hsame _ _).2 (hlabel (idx a)))⟩
  exact (Nat.card_eq_of_bijective _ hbij).symm

/-- The real sign attached to a Boolean: `1` for `true` and `-1` for `false`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
def curlSgn (s : Bool) : ℝ :=
  if s then 1 else -1

/-- A sign multiplied by itself gives `1`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma sgn_mul_self (s : Bool) : curlSgn s * curlSgn s = 1 := by
  cases s <;> norm_num [curlSgn]

/-- The square of a sign is `1`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma sgn_sq (s : Bool) : curlSgn s ^ 2 = 1 := by
  rw [pow_two, sgn_mul_self]

/-- A closed disc centred at the crossing of the curl, given by `x² + y² ≤ 369/625`. Its boundary
circle passes through the curl at the four points `(±12/25, ±3/5)`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
def curlDisc : Set (ℝ × ℝ) :=
  {q | q.1 ^ 2 + q.2 ^ 2 ≤ 369 / 625}

/-- Under the identification of the plane with `ℂ`, `curlDisc` corresponds to a closed ball.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curlDisc_eq :
    curlDisc =
      Complex.equivRealProdCLM.toHomeomorph.symm ⁻¹' Metric.closedBall 0 √(369 / 625) := by
  ext q
  have hsymm : Complex.equivRealProdCLM.toHomeomorph.symm q = (q.1 : ℂ) + q.2 * Complex.I :=
    Complex.equivRealProdCLM_symm_apply q
  have hnorm : ‖Complex.equivRealProdCLM.toHomeomorph.symm q‖ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    rw [hsymm, Complex.sq_norm, Complex.normSq_add_mul_I]
  change q.1 ^ 2 + q.2 ^ 2 ≤ 369 / 625 ↔ _
  rw [mem_preimage, Metric.mem_closedBall, dist_zero_right,
    Real.le_sqrt (norm_nonneg _) (by norm_num), hnorm]

/-- A point is interior to `curlDisc` exactly when it satisfies the strict inequality.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma mem_interior_curlDisc {q : ℝ × ℝ} :
    q ∈ interior curlDisc ↔ q.1 ^ 2 + q.2 ^ 2 < 369 / 625 := by
  have hsymm : Complex.equivRealProdCLM.toHomeomorph.symm q = (q.1 : ℂ) + q.2 * Complex.I :=
    Complex.equivRealProdCLM_symm_apply q
  have hnorm : ‖Complex.equivRealProdCLM.toHomeomorph.symm q‖ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    rw [hsymm, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hint : interior curlDisc =
      Complex.equivRealProdCLM.toHomeomorph.symm ⁻¹' Metric.ball 0 √(369 / 625) := by
    rw [curlDisc_eq, ← Homeomorph.preimage_interior]
    rw [interior_closedBall _ (by positivity)]
  rw [hint, mem_preimage, Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _), hnorm]

/-- The frontier of `curlDisc` is the circle `x² + y² = 369/625`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma mem_frontier_curlDisc {q : ℝ × ℝ} :
    q ∈ frontier curlDisc ↔ q.1 ^ 2 + q.2 ^ 2 = 369 / 625 := by
  have hsymm : Complex.equivRealProdCLM.toHomeomorph.symm q = (q.1 : ℂ) + q.2 * Complex.I :=
    Complex.equivRealProdCLM_symm_apply q
  have hnorm : ‖Complex.equivRealProdCLM.toHomeomorph.symm q‖ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    rw [hsymm, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hfront : frontier curlDisc =
      Complex.equivRealProdCLM.toHomeomorph.symm ⁻¹' Metric.sphere 0 √(369 / 625) := by
    rw [curlDisc_eq, ← Homeomorph.preimage_frontier]
    rw [frontier_closedBall _ (by positivity)]
  rw [hfront, mem_preimage, mem_sphere_iff_norm, sub_zero, ← hnorm]
  constructor
  · intro h
    rw [h]
    exact Real.sq_sqrt (by norm_num)
  · intro h
    rw [← h]
    exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- The set `curlDisc` is a closed disc in the topological sense: rescaling the unit disc of `ℂ`
parametrises it.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma isClosedDisc_curlDisc :
    CurveDiagram.IsClosedDisc (ℝ × ℝ) curlDisc := by
  set rad := √(369 / 625 : ℝ)
  have hrad : 0 < rad := by positivity
  let G : ℂ ≃ₜ ℝ × ℝ :=
    (Homeomorph.smulOfNeZero rad hrad.ne').trans Complex.equivRealProdCLM.toHomeomorph
  refine ⟨fun z => G z, G.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  ext q
  rw [curlDisc_eq]
  simp only [Metric.mem_closedBall, dist_zero_right, mem_preimage, mem_range, Subtype.exists]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [G, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      Homeomorph.smulOfNeZero_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hrad]
    exact mul_le_of_le_one_right hrad.le hz
  · intro hq
    refine ⟨rad⁻¹ • Complex.equivRealProdCLM.toHomeomorph.symm q, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hrad), inv_mul_le_iff₀ hrad,
        mul_one]
      exact hq
    · simp only [G, Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply, smul_smul,
        mul_inv_cancel₀ hrad.ne', one_smul, Homeomorph.apply_symm_apply]

/-- The image of the curl, parametrised by the angle `α = 2πt` in place of the time `t`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma mem_curl_image {q : ℝ × ℝ} :
    q ∈ curl.image ↔ ∃ α, (sin α * cos α, sin α) = q := by
  constructor
  · intro hq
    obtain ⟨_, t, ht⟩ := mem_iUnion.1 hq
    exact ⟨2 * π * t, ht⟩
  · rintro ⟨α, rfl⟩
    have hα : 2 * π * (α / (2 * π)) = α := by field_simp
    refine mem_iUnion.2 ⟨(0 : Fin 1), α / (2 * π), ?_⟩
    simp only [curl, curlFun, hα]

/-- How far the point of the curl at angle `α` is from the origin, squared, in terms of `sin² α`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_sq (α : ℝ) :
    (sin α * cos α) ^ 2 + sin α ^ 2 = sin α ^ 2 * (2 - sin α ^ 2) := by
  linear_combination (sin α ^ 2) * sin_sq_add_cos_sq α

/-- The square of a sine is at most `1`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma sin_sq_le_one' (α : ℝ) : sin α ^ 2 ≤ 1 := by
  have hcos := sq_nonneg (cos α)
  linarith [sin_sq_add_cos_sq α]

/-- `curlDisc` contains the point of the curl at angle `α` precisely when `sin² α ≤ 9/25`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_mem_curlDisc (α : ℝ) :
    (sin α * cos α, sin α) ∈ curlDisc ↔ sin α ^ 2 ≤ 9 / 25 := by
  change (sin α * cos α) ^ 2 + sin α ^ 2 ≤ 369 / 625 ↔ _
  have hgap : (0 : ℝ) < 41 / 25 - sin α ^ 2 := by linarith [sin_sq_le_one' α]
  rw [curl_sq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! hlt
    nlinarith [mul_pos (sub_pos.2 hlt) hgap]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) hgap.le]

/-- The interior of `curlDisc` contains the point of the curl at angle `α` precisely when
`sin² α < 9/25`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_mem_interior (α : ℝ) :
    (sin α * cos α, sin α) ∈ interior curlDisc ↔ sin α ^ 2 < 9 / 25 := by
  rw [mem_interior_curlDisc]
  change (sin α * cos α) ^ 2 + sin α ^ 2 < 369 / 625 ↔ _
  have hgap : (0 : ℝ) < 41 / 25 - sin α ^ 2 := by linarith [sin_sq_le_one' α]
  rw [curl_sq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! hge
    nlinarith [mul_nonneg (sub_nonneg.2 hge) hgap.le]
  · nlinarith [mul_pos (sub_pos.2 h) hgap]

/-- The boundary circle of `curlDisc` contains the point of the curl at angle `α` precisely when
`sin² α = 9/25`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_mem_frontier (α : ℝ) :
    (sin α * cos α, sin α) ∈ frontier curlDisc ↔ sin α ^ 2 = 9 / 25 := by
  rw [mem_frontier_curlDisc]
  change (sin α * cos α) ^ 2 + sin α ^ 2 = 369 / 625 ↔ _
  have hle := sin_sq_le_one' α
  rw [curl_sq]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hroots : (sin α ^ 2 - 9 / 25) * (sin α ^ 2 - 41 / 25) = 0 := by
      linear_combination -h
    rcases mul_eq_zero.1 hroots with hsmall | hlarge
    · linarith
    · linarith
  · rw [h]
    norm_num

/-- For `0 ≤ a ≤ 1` and any choice of the two signs, the point `(±a√(1 - a²), ±a)` is on the curl.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_point_mem (s u : Bool) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (curlSgn s * (a * √(1 - a ^ 2)), curlSgn u * a) ∈ curl.image := by
  have hsin := sin_arcsin (by linarith : -1 ≤ a) ha1
  have hcos := cos_arcsin a
  -- an angle whose sine and cosine carry the required signs
  obtain ⟨α, hα, hα'⟩ : ∃ α : ℝ, sin α = curlSgn u * a ∧
      cos α = curlSgn s * curlSgn u * √(1 - a ^ 2) := by
    cases s <;> cases u
    · refine ⟨-arcsin a, ?_, ?_⟩
      · rw [sin_neg, hsin]
        norm_num [curlSgn]
      · rw [cos_neg, hcos]
        norm_num [curlSgn]
    · refine ⟨π - arcsin a, ?_, ?_⟩
      · rw [sin_pi_sub, hsin]
        norm_num [curlSgn]
      · rw [cos_pi_sub, hcos]
        norm_num [curlSgn]
    · refine ⟨arcsin a + π, ?_, ?_⟩
      · rw [sin_add_pi, hsin]
        norm_num [curlSgn]
      · rw [cos_add_pi, hcos]
        norm_num [curlSgn]
    · refine ⟨arcsin a, ?_, ?_⟩
      · rw [hsin]
        norm_num [curlSgn]
      · rw [hcos]
        norm_num [curlSgn]
  refine mem_curl_image.2 ⟨α, Prod.ext ?_ hα⟩
  change sin α * cos α = curlSgn s * (a * √(1 - a ^ 2))
  rw [hα, hα']
  linear_combination (curlSgn s * a * √(1 - a ^ 2)) * sgn_mul_self u

/-- If `v² = w²` with `w ≥ 0`, and `v` has the given sign, then `v` is that sign times `w`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma eq_sgn_mul {v w : ℝ} (s : Bool) (hw : 0 ≤ w) (hvw : v ^ 2 = w ^ 2)
    (hv : 0 < curlSgn s * v) : v = curlSgn s * w := by
  have hprod : (curlSgn s * v - w) * (curlSgn s * v + w) = 0 := by
    linear_combination v ^ 2 * sgn_sq s + hvw
  rcases mul_eq_zero.1 hprod with h | h
  · linear_combination curlSgn s * h - v * sgn_sq s
  · exfalso
    linarith

/-- The open quadrant of the plane in which the coordinates have the signs prescribed by the pair
`s`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
def quadrant (s : Bool × Bool) : Set (ℝ × ℝ) :=
  {q | 0 < curlSgn s.1 * q.1 ∧ 0 < curlSgn s.2 * q.2}

/-- Multiplying a nonzero real number by its own sign makes it positive.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma sgn_decide_pos {a : ℝ} (ha : a ≠ 0) :
    0 < curlSgn (decide (0 < a)) * a := by
  rcases lt_or_ge 0 a with hpos | hnonpos
  · rw [decide_eq_true hpos]
    simpa [curlSgn] using hpos
  · have hneg : a < 0 := lt_of_le_of_ne hnonpos ha
    rw [decide_eq_false (not_lt.2 hnonpos)]
    simpa [curlSgn] using hneg

/-- Taking the crossing out of the part of the curl inside `curlDisc` leaves four pieces, and each
quadrant contains exactly one of them.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_ncomp :
    CurveDiagram.ncomp
      ((curl.image ∩ curlDisc) \ {((0 : ℝ), (0 : ℝ))}) = 4 := by
  have hquad : Nat.card (Bool × Bool) = 4 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]
  -- applying a sign twice changes nothing
  have hinv : ∀ (s : Bool) (v : ℝ), curlSgn s * (curlSgn s * v) = v := by
    intro s v
    linear_combination v * sgn_mul_self s
  -- a real number determines the sign that makes it positive
  have hsign : ∀ (s s' : Bool) (v : ℝ), 0 < curlSgn s * v → 0 < curlSgn s' * v → s = s' := by
    intro s s' v hv hv'
    cases s <;> cases s' <;>
      simp only [curlSgn, Bool.false_eq_true, ↓reduceIte] at hv hv' <;>
      first
        | rfl
        | (exfalso; linarith)
  refine Eq.trans (ncomp_eq_of_cover quadrant ?_ ?_ ?_ ?_) hquad
  · intro k
    have hfst : Continuous fun q : ℝ × ℝ => curlSgn k.1 * q.1 := by fun_prop
    have hsnd : Continuous fun q : ℝ × ℝ => curlSgn k.2 * q.2 := by fun_prop
    exact (isOpen_lt continuous_const hfst).inter (isOpen_lt continuous_const hsnd)
  · intro k k' hkk
    change Disjoint (quadrant k) (quadrant k')
    refine Set.disjoint_left.2 ?_
    rintro q ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩
    exact hkk (Prod.ext (hsign _ _ _ h₁ h₁') (hsign _ _ _ h₂ h₂'))
  · rintro q ⟨⟨hq, hdisc⟩, hne⟩
    obtain ⟨α, rfl⟩ := mem_curl_image.1 hq
    replace hdisc := (curl_mem_curlDisc α).1 hdisc
    have hsin : sin α ≠ 0 := fun h => hne (by simp only [h, zero_mul, mem_singleton_iff])
    have hcos : cos α ≠ 0 := fun h => by nlinarith [sin_sq_add_cos_sq α]
    refine mem_iUnion_of_mem (decide (0 < sin α * cos α), decide (0 < sin α)) ?_
    exact ⟨sgn_decide_pos (mul_ne_zero hsin hcos), sgn_decide_pos hsin⟩
  · rintro ⟨s, u⟩
    -- the piece is the image of a half-open interval, parametrised by the height
    suffices himg : ((curl.image ∩ curlDisc) \ {((0 : ℝ), (0 : ℝ))}) ∩ quadrant (s, u) =
        (fun a : ℝ => (curlSgn s * (a * √(1 - a ^ 2)), curlSgn u * a)) ''
          Ioc (0 : ℝ) (3 / 5) by
      have hconn := isConnected_Ioc (show (0 : ℝ) < 3 / 5 by norm_num)
      rw [himg]
      exact hconn.image _ (by fun_prop)
    apply Subset.antisymm
    · rintro q ⟨⟨⟨hq, hdisc⟩, -⟩, hq₁, hq₂⟩
      obtain ⟨α, rfl⟩ := mem_curl_image.1 hq
      replace hdisc := (curl_mem_curlDisc α).1 hdisc
      have hfst : 0 < curlSgn s * (sin α * cos α) := hq₁
      have hsnd : 0 < curlSgn u * sin α := hq₂
      have hsq : (curlSgn u * sin α) ^ 2 = sin α ^ 2 := by
        rw [mul_pow, sgn_sq, one_mul]
      have hcs : 1 - (curlSgn u * sin α) ^ 2 = cos α ^ 2 := by
        linear_combination -hsq - sin_sq_add_cos_sq α
      have hnonneg : 0 ≤ 1 - (curlSgn u * sin α) ^ 2 := by
        rw [hcs]
        exact sq_nonneg _
      have hheight : curlSgn u * sin α ≤ 3 / 5 := by nlinarith [hsq]
      have hfst_eq : sin α * cos α =
          curlSgn s * (curlSgn u * sin α * √(1 - (curlSgn u * sin α) ^ 2)) :=
        eq_sgn_mul s (mul_nonneg hsnd.le (sqrt_nonneg _))
          (by rw [mul_pow, mul_pow, sq_sqrt hnonneg, hcs, hsq]) hfst
      exact ⟨curlSgn u * sin α, ⟨hsnd, hheight⟩, Prod.ext hfst_eq.symm (hinv u (sin α))⟩
    · rintro _ ⟨a, ⟨ha0, ha1⟩, rfl⟩
      have hasq : a ^ 2 ≤ 9 / 25 := by nlinarith [mul_nonneg ha0.le (sub_nonneg.2 ha1)]
      have hrest : 0 < 1 - a ^ 2 := by linarith
      have hrt : 0 < √(1 - a ^ 2) := sqrt_pos.2 hrest
      have hrtsq : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := sq_sqrt hrest.le
      have hfst : 0 < curlSgn s * (curlSgn s * (a * √(1 - a ^ 2))) := by
        rw [hinv]
        exact mul_pos ha0 hrt
      have hsnd : 0 < curlSgn u * (curlSgn u * a) := by
        rw [hinv]
        exact ha0
      refine ⟨⟨⟨curl_point_mem s u ha0.le (by linarith), ?_⟩, ?_⟩, hfst, hsnd⟩
      · change (curlSgn s * (a * √(1 - a ^ 2))) ^ 2 + (curlSgn u * a) ^ 2 ≤ 369 / 625
        rw [mul_pow, sgn_sq, one_mul, mul_pow, hrtsq, mul_pow, sgn_sq, one_mul]
        have hgap : (0 : ℝ) ≤ 41 / 25 - a ^ 2 := by linarith
        nlinarith [mul_nonneg (sub_nonneg.2 hasq) hgap]
      · intro hzero
        have hz : curlSgn u * a = 0 := congrArg Prod.snd (mem_singleton_iff.1 hzero)
        rw [hz, mul_zero] at hsnd
        exact lt_irrefl _ hsnd

/-- The square root of `1 - (3/5)²` is `4/5`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma sqrt_sixteen :
    √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
  have hsquare : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
  rw [hsquare]
  exact sqrt_sq (by norm_num)

/-- The points common to the curl and the rim of `curlDisc` are the four points
`(±12/25, ±3/5)`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_rim :
    curl.image ∩ frontier curlDisc =
      {(12 / 25, 3 / 5), (-(12 / 25), 3 / 5),
        (12 / 25, -(3 / 5)), (-(12 / 25), -(3 / 5))} := by
  have hroots : ∀ v w : ℝ, v ^ 2 = w ^ 2 → v = w ∨ v = -w := by
    intro v w hvw
    have hfactor : (v - w) * (v + w) = 0 := by linear_combination hvw
    rcases mul_eq_zero.1 hfactor with hz | hz
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hcorner : ∀ s u : Bool,
      (curlSgn s * (12 / 25), curlSgn u * (3 / 5)) ∈ curl.image ∩ frontier curlDisc := by
    intro s u
    have hprod : (3 / 5 : ℝ) * √(1 - (3 / 5) ^ 2) = 12 / 25 := by
      rw [sqrt_sixteen]
      norm_num
    refine ⟨?_, mem_frontier_curlDisc.2 ?_⟩
    · rw [← hprod]
      exact curl_point_mem s u (by norm_num) (by norm_num)
    · change (curlSgn s * (12 / 25)) ^ 2 + (curlSgn u * (3 / 5)) ^ 2 = 369 / 625
      linear_combination (144 / 625 : ℝ) * sgn_sq s + (9 / 25 : ℝ) * sgn_sq u
  apply Subset.antisymm
  · rintro q ⟨hq, hfr⟩
    obtain ⟨α, rfl⟩ := mem_curl_image.1 hq
    replace hfr := (curl_mem_frontier α).1 hfr
    have hcossq : cos α ^ 2 = 16 / 25 := by
      rw [cos_sq']
      linarith
    have hsin := hroots (sin α) (3 / 5) (by rw [hfr]; norm_num)
    have hcos := hroots (cos α) (4 / 5) (by rw [hcossq]; norm_num)
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hsin with hs | hs <;> rcases hcos with hc | hc <;> rw [hs, hc] <;> norm_num
  · intro q hq
    simp only [mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · simpa only [curlSgn, ↓reduceIte, one_mul] using hcorner true true
    · simpa only [curlSgn, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] using
        hcorner false true
    · simpa only [curlSgn, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] using
        hcorner true false
    · simpa only [curlSgn, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] using
        hcorner false false

/-- There are exactly four points of the curl on the rim of `curlDisc`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_rim_ncard :
    (curl.image ∩ frontier curlDisc).ncard = 4 := by
  rw [curl_rim]
  rw [ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair]
  all_goals
    simp only [ne_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    norm_num

/-- The angle, `arcsin (3/5)`, travelled by a leg of the curl from the crossing to the rim of
`curlDisc`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
noncomputable def exitAngle : ℝ :=
  arcsin (3 / 5)

/-- The exit angle has sine `3/5`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma sin_exitAngle : sin exitAngle = 3 / 5 := by
  rw [exitAngle]
  exact sin_arcsin (by norm_num) (by norm_num)

/-- The exit angle has cosine `4/5`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma cos_exitAngle : cos exitAngle = 4 / 5 := (cos_arcsin (3 / 5)).trans sqrt_sixteen

/-- `0 < exitAngle`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma exitAngle_pos : 0 < exitAngle := by
  rw [exitAngle, arcsin_pos]
  norm_num

/-- The exit angle measured in the parameter of the curl: how long a leg stays in `curlDisc`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
noncomputable def exitTime : ℝ :=
  exitAngle / (2 * π)

/-- Multiplying the exit time by `2π` gives back the exit angle.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma two_pi_exitTime :
    2 * π * exitTime = exitAngle := by
  unfold exitTime
  field_simp

/-- Starting from a parameter of the crossing, in either direction, the curl first reaches the rim
of `curlDisc` after the time `exitTime`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_legExit (t₀ : ℝ) (ht₀ : sin (2 * π * t₀) = 0)
    (d : SignType) (hd : d = 1 ∨ d = -1) :
    curl.LegExit curlDisc (0 : Fin 1) t₀ d
      (curlFun (t₀ + d * exitTime)).1 := by
  have hcos : cos (2 * π * t₀) ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq (2 * π * t₀) - sin (2 * π * t₀) * ht₀
  -- the height depends, up to sign, only on the time elapsed since the crossing
  have hheight : ∀ v : ℝ, sin (2 * π * (t₀ + d * v)) ^ 2 = sin (2 * π * v) ^ 2 := by
    intro v
    rcases hd with rfl | rfl
    · have hang : 2 * π * (t₀ + ((1 : SignType) : ℝ) * v) = 2 * π * t₀ + 2 * π * v := by
        rw [SignType.coe_one]
        ring
      rw [hang, sin_add, ht₀, zero_mul, zero_add, mul_pow, hcos, one_mul]
    · have hang : 2 * π * (t₀ + ((-1 : SignType) : ℝ) * v) = 2 * π * t₀ - 2 * π * v := by
        rw [SignType.coe_neg_one]
        ring
      rw [hang, sin_sub, ht₀, zero_mul, zero_sub, neg_sq, mul_pow, hcos, one_mul]
  -- before the exit angle the height is below `3/5`
  have hlow : ∀ w : ℝ, 0 < w → w < exitAngle → sin w ^ 2 < 9 / 25 := by
    intro w hw0 hw1
    have hright : exitAngle ≤ π / 2 := arcsin_le_pi_div_two _
    have hsin0 : 0 < sin w := sin_pos_of_pos_of_lt_pi hw0 (by linarith [pi_pos])
    have hsin1 : sin w < 3 / 5 := by
      rw [← sin_exitAngle]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hright hw1
    nlinarith
  have hinside : ∀ v : ℝ,
      (curlFun v).1 ∈ interior curlDisc ↔ sin (2 * π * v) ^ 2 < 9 / 25 :=
    fun v => curl_mem_interior (2 * π * v)
  have hexit : 0 < exitTime := div_pos exitAngle_pos (by positivity)
  refine ⟨exitTime, hexit, rfl, ?_, ?_⟩
  · change ¬ (curlFun (t₀ + d * exitTime)).1 ∈ interior curlDisc
    rw [hinside, hheight, two_pi_exitTime, sin_exitAngle]
    norm_num
  · intro r hr
    change (curlFun (t₀ + d * r)).1 ∈ interior curlDisc
    rw [hinside, hheight]
    refine hlow _ ?_ ?_
    · nlinarith [pi_pos, hr.1]
    · rw [← two_pi_exitTime]
      nlinarith [pi_pos, hr.2]

/-- Followed forwards, the over strand reaches the rim of `curlDisc` at `(12/25, 3/5)`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_exit_over_one :
    (curlFun (0 + ((1 : SignType) : ℝ) * exitTime)).1 =
      (12 / 25, 3 / 5) := by
  have hangle : 2 * π * (0 + ((1 : SignType) : ℝ) * exitTime) = exitAngle := by
    rw [SignType.coe_one, one_mul, zero_add, two_pi_exitTime]
  simp only [curlFun, hangle, sin_exitAngle, cos_exitAngle]
  norm_num

/-- Followed backwards, the over strand reaches the rim of `curlDisc` at `(-12/25, -3/5)`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_exit_over_neg :
    (curlFun (0 + ((-1 : SignType) : ℝ) * exitTime)).1 =
      (-(12 / 25), -(3 / 5)) := by
  have hangle : 2 * π * (0 + ((-1 : SignType) : ℝ) * exitTime) = -exitAngle := by
    rw [SignType.coe_neg_one, neg_one_mul, zero_add, mul_neg, two_pi_exitTime]
  simp only [curlFun, hangle, sin_neg, cos_neg, sin_exitAngle, cos_exitAngle]
  norm_num

/-- Followed forwards, the under strand reaches the rim of `curlDisc` at `(12/25, -3/5)`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_exit_under_one :
    (curlFun (1 / 2 + ((1 : SignType) : ℝ) * exitTime)).1 =
      (12 / 25, -(3 / 5)) := by
  have hangle :
      2 * π * (1 / 2 + ((1 : SignType) : ℝ) * exitTime) = exitAngle + π := by
    rw [SignType.coe_one]
    linear_combination two_pi_exitTime
  simp only [curlFun, hangle, sin_add_pi, cos_add_pi, sin_exitAngle, cos_exitAngle]
  norm_num

/-- Followed backwards, the under strand reaches the rim of `curlDisc` at `(-12/25, 3/5)`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_exit_under_neg :
    (curlFun (1 / 2 + ((-1 : SignType) : ℝ) * exitTime)).1 =
      (-(12 / 25), 3 / 5) := by
  have hangle :
      2 * π * (1 / 2 + ((-1 : SignType) : ℝ) * exitTime) = π - exitAngle := by
    rw [SignType.coe_neg_one]
    linear_combination (-1 : ℝ) * two_pi_exitTime
  simp only [curlFun, hangle, sin_pi_sub, cos_pi_sub, sin_exitAngle, cos_exitAngle]
  norm_num

/-- The coordinates of the point at time `r` on the segment from `x` to `y`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma segment_apply_eq (x y : ℝ × ℝ) (r : unitInterval) :
    Path.segment x y r =
      ((1 - r) * x.1 + r * y.1, (1 - r) * x.2 + r * y.2) := by
  rw [Path.segment_apply]
  rw [AffineMap.lineMap_apply_module]
  rfl

/-- If both endpoints satisfy `x² ≤ 144/625` and `y² ≤ 9/25`, the segment joining them stays in
`curlDisc`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma segment_mem_curlDisc {x y : ℝ × ℝ}
    (hx : x.1 ^ 2 ≤ 144 / 625 ∧ x.2 ^ 2 ≤ 9 / 25)
    (hy : y.1 ^ 2 ≤ 144 / 625 ∧ y.2 ^ 2 ≤ 9 / 25)
    (r : unitInterval) : Path.segment x y r ∈ curlDisc := by
  have hr0 : (0 : ℝ) ≤ r := r.2.1
  have hr1 : (0 : ℝ) ≤ 1 - r := sub_nonneg.2 r.2.2
  have hconvex : ∀ v w m : ℝ, v ^ 2 ≤ m → w ^ 2 ≤ m →
      ((1 - (r : ℝ)) * v + (r : ℝ) * w) ^ 2 ≤ m := by
    intro v w m hv hw
    nlinarith [mul_nonneg (mul_nonneg hr0 hr1) (sq_nonneg (v - w)),
      mul_nonneg hr1 (sub_nonneg.2 hv), mul_nonneg hr0 (sub_nonneg.2 hw)]
  have hfst := hconvex x.1 y.1 _ hx.1 hy.1
  have hsnd := hconvex x.2 y.2 _ hx.2 hy.2
  rw [segment_apply_eq]
  change ((1 - (r : ℝ)) * x.1 + (r : ℝ) * y.1) ^ 2 +
    ((1 - (r : ℝ)) * x.2 + (r : ℝ) * y.2) ^ 2 ≤ 369 / 625
  linarith

/-- `0 < exitTime`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma exitTime_pos : 0 < exitTime := by
  rw [exitTime]
  exact div_pos exitAngle_pos (by positivity)

/-- The exit angle does not exceed a right angle.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma exitAngle_le : exitAngle ≤ π / 2 := by
  rw [exitAngle]
  exact arcsin_le_pi_div_two _

/-- The exit angle is strictly smaller than a right angle, its cosine being nonzero.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma exitAngle_lt : exitAngle < π / 2 := by
  refine lt_of_le_of_ne exitAngle_le fun heq => ?_
  have hcos := cos_exitAngle
  rw [heq, cos_pi_div_two] at hcos
  norm_num at hcos

/-- The sine vanishes at the angle `2π · 0`, the first parameter over the crossing.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma sin_two_pi_zero : sin (2 * π * 0) = 0 := by simp

/-- The sine vanishes at the angle `2π · 1/2`, the second parameter over the crossing.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma sin_two_pi_half : sin (2 * π * (1 / 2)) = 0 := by
  have half_turn : 2 * π * (1 / 2) = π := by ring
  rw [half_turn, sin_pi]

/-- An angle of absolute value at most `exitAngle` has `sin² ≤ 9/25`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma sin_sq_le_of_abs_le {w : ℝ} (hw : |w| ≤ exitAngle) :
    sin w ^ 2 ≤ 9 / 25 := by
  have hcos : 4 / 5 ≤ cos w := by
    rw [← cos_exitAngle, ← Real.cos_abs w]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg w)
      (by linarith [exitAngle_le, pi_pos]) hw
  nlinarith [sin_sq_add_cos_sq w, sq_nonneg (cos w - 4 / 5)]

/-- An angle of absolute value less than `exitAngle` has `sin² < 9/25`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma sin_sq_lt_of_abs_lt {w : ℝ} (hw : |w| < exitAngle) :
    sin w ^ 2 < 9 / 25 := by
  have hcos : 4 / 5 < cos w := by
    rw [← cos_exitAngle, ← Real.cos_abs w]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg w)
      (by linarith [exitAngle_le, pi_pos]) hw
  nlinarith [sin_sq_add_cos_sq w, sq_nonneg (cos w - 4 / 5)]

/-- A parameter at distance at most `exitTime` from `c` differs from it by an angle of at most
`exitAngle`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_arc_abs {c r : ℝ} (hr : r ∈ Icc (c - exitTime) (c + exitTime)) :
    |2 * π * (r - c)| ≤ exitAngle := by
  have hdist : |r - c| ≤ exitTime := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [← two_pi_exitTime, abs_mul, abs_of_pos Real.two_pi_pos]
  exact mul_le_mul_of_nonneg_left hdist Real.two_pi_pos.le

/-- A parameter at distance less than `exitTime` from `c` differs from it by an angle of less than
`exitAngle`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_arc_abs_lt {c r : ℝ} (hr : r ∈ Ioo (c - exitTime) (c + exitTime)) :
    |2 * π * (r - c)| < exitAngle := by
  have hdist : |r - c| < exitTime := abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [← two_pi_exitTime, abs_mul, abs_of_pos Real.two_pi_pos]
  exact mul_lt_mul_of_pos_left hdist Real.two_pi_pos

/-- For a parameter `c` over the crossing, the projected curl written in terms of the angle
`2π(r - c)`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_proj_arc {c : ℝ} (hc : sin (2 * π * c) = 0) (r : ℝ) :
    (curlFun r).1 =
      (sin (2 * π * (r - c)) * cos (2 * π * (r - c)), cos (2 * π * c) * sin (2 * π * (r - c))) := by
  have hsq : cos (2 * π * c) ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq (2 * π * c) - sin (2 * π * c) * hc
  have hsin : sin (2 * π * r) = cos (2 * π * c) * sin (2 * π * (r - c)) := by
    rw [show 2 * π * r = 2 * π * c + 2 * π * (r - c) by ring, sin_add, hc]
    ring
  have hcos : cos (2 * π * r) = cos (2 * π * c) * cos (2 * π * (r - c)) := by
    rw [show 2 * π * r = 2 * π * c + 2 * π * (r - c) by ring, cos_add, hc]
    ring
  change (sin (2 * π * r) * cos (2 * π * r), sin (2 * π * r)) = _
  rw [hsin, hcos, Prod.mk.injEq]
  refine ⟨?_, rfl⟩
  linear_combination (sin (2 * π * (r - c)) * cos (2 * π * (r - c))) * hsq

/-- Shifting the parameter by a `c` over the crossing does not change the square of the sine.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_sin_sq {c : ℝ} (hc : sin (2 * π * c) = 0) (r : ℝ) :
    sin (2 * π * r) ^ 2 = sin (2 * π * (r - c)) ^ 2 := by
  have hsq : cos (2 * π * c) ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq (2 * π * c) - sin (2 * π * c) * hc
  have hsnd := congrArg Prod.snd (curl_proj_arc hc r)
  change sin (2 * π * r) = cos (2 * π * c) * sin (2 * π * (r - c)) at hsnd
  rw [hsnd]
  linear_combination sin (2 * π * (r - c)) ^ 2 * hsq

/-- Up to time `exitTime` on either side of a crossing parameter, the curl stays in `curlDisc`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_arc_mem {c : ℝ} (hc : sin (2 * π * c) = 0) {r : ℝ}
    (hr : r ∈ Icc (c - exitTime) (c + exitTime)) :
    (curl.toFun (0 : Fin 1) r).1 ∈ curl.image ∩ curlDisc := by
  have bound : sin (2 * π * r) ^ 2 ≤ 9 / 25 :=
    (curl_sin_sq hc r).trans_le (sin_sq_le_of_abs_le (curl_arc_abs hr))
  have onCurl : (curl.toFun (0 : Fin 1) r).1 ∈ curl.image :=
    mem_iUnion.2 ⟨(0 : Fin 1), ⟨r, rfl⟩⟩
  refine ⟨onCurl, ?_⟩
  change (sin (2 * π * r) * cos (2 * π * r), sin (2 * π * r)) ∈ curlDisc
  rw [curl_mem_curlDisc]
  exact bound

/-- Strictly before time `exitTime` on either side of a crossing parameter, the curl is in the
interior of `curlDisc`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_arc_mem_interior {c : ℝ} (hc : sin (2 * π * c) = 0) {r : ℝ}
    (hr : r ∈ Ioo (c - exitTime) (c + exitTime)) :
    (curl.toFun (0 : Fin 1) r).1 ∈ interior curlDisc := by
  have bound : sin (2 * π * r) ^ 2 < 9 / 25 :=
    (curl_sin_sq hc r).trans_lt (sin_sq_lt_of_abs_lt (curl_arc_abs_lt hr))
  exact (curl_mem_interior (2 * π * r)).2 bound

/-- The arc round a crossing parameter `c` attains each angle `u` with `|u| ≤ exitAngle`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_arc_exists {c : ℝ} (hc : sin (2 * π * c) = 0) {u : ℝ}
    (hle : |u| ≤ exitAngle) :
    ∃ r ∈ Icc (c - exitTime) (c + exitTime),
      (curl.toFun (0 : Fin 1) r).1 = (sin u * cos u, cos (2 * π * c) * sin u) := by
  obtain ⟨x, hx⟩ : ∃ x, 2 * π * x = u := ⟨u / (2 * π), by field_simp⟩
  have lower : -exitTime ≤ x :=
    le_of_mul_le_mul_left
      (by rw [mul_neg, hx, two_pi_exitTime]; exact (abs_le.1 hle).1) Real.two_pi_pos
  have upper : x ≤ exitTime :=
    le_of_mul_le_mul_left
      (by rw [hx, two_pi_exitTime]; exact (abs_le.1 hle).2) Real.two_pi_pos
  refine ⟨c + x, ⟨by linarith, by linarith⟩, ?_⟩
  have hproj := curl_proj_arc hc (c + x)
  rw [add_sub_cancel_left, hx] at hproj
  exact hproj

/-- Distinct parameters of the arc round a crossing parameter project to distinct points.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_injOn_arc {c : ℝ} (hc : sin (2 * π * c) = 0) :
    InjOn (fun r => (curl.toFun (0 : Fin 1) r).1) (Icc (c - exitTime) (c + exitTime)) := by
  have hcos : cos (2 * π * c) ≠ 0 := fun h0 => by
    have hone := sin_sq_add_cos_sq (2 * π * c)
    rw [hc, h0] at hone
    norm_num at hone
  have range : ∀ r ∈ Icc (c - exitTime) (c + exitTime),
      2 * π * (r - c) ∈ Icc (-(π / 2)) (π / 2) := fun r hr =>
    mem_Icc.2 (abs_le.1 ((curl_arc_abs hr).trans exitAngle_le))
  intro a ha b hb hab
  have heq : (curlFun a).1 = (curlFun b).1 := hab
  rw [curl_proj_arc hc a, curl_proj_arc hc b, Prod.mk.injEq] at heq
  have hsin := mul_left_cancel₀ hcos heq.2
  have hang := injOn_sin (range a ha) (range b hb) hsin
  have hdiff := mul_left_cancel₀ Real.two_pi_pos.ne' hang
  linarith

/-- The part of the curl in `curlDisc` consists of the arcs round the parameters `0` and `1/2`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_image_inter_curlDisc :
    curl.image ∩ curlDisc =
      (fun r => (curl.toFun (0 : Fin 1) r).1) '' Icc (0 - exitTime) (0 + exitTime) ∪
        (fun r => (curl.toFun (0 : Fin 1) r).1) '' Icc (1 / 2 - exitTime) (1 / 2 + exitTime) := by
  refine Subset.antisymm ?_ ?_
  · rintro Q ⟨hQ, hdisc⟩
    obtain ⟨θ, rfl⟩ := mem_curl_image.1 hQ
    rw [curl_mem_curlDisc] at hdisc
    have hlo : -(3 / 5) ≤ sin θ := by nlinarith [sq_nonneg (sin θ + 3 / 5)]
    have hhi : sin θ ≤ 3 / 5 := by nlinarith [sq_nonneg (sin θ - 3 / 5)]
    -- replace `θ` by the angle in `[-π/2, π/2]` with the same sine
    obtain ⟨φ, hφ, hsin⟩ : ∃ φ, |φ| ≤ exitAngle ∧ sin φ = sin θ := by
      refine ⟨arcsin (sin θ), abs_le.2 ⟨?_, monotone_arcsin hhi⟩,
        sin_arcsin (neg_one_le_sin θ) (sin_le_one θ)⟩
      rw [exitAngle, ← arcsin_neg]
      exact monotone_arcsin hlo
    have squares : cos θ ^ 2 = cos φ ^ 2 := by
      linear_combination sin_sq_add_cos_sq θ - sin_sq_add_cos_sq φ + (sin φ + sin θ) * hsin
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ squares with hcos | hcos
    · left
      obtain ⟨r, hr, hval⟩ := curl_arc_exists sin_two_pi_zero hφ
      refine ⟨r, hr, hval.trans ?_⟩
      rw [mul_zero, cos_zero, one_mul, hsin, hcos]
    · right
      obtain ⟨r, hr, hval⟩ :=
        curl_arc_exists (u := -φ) sin_two_pi_half (by rwa [abs_neg])
      refine ⟨r, hr, hval.trans ?_⟩
      rw [angle_half, cos_pi, sin_neg, cos_neg, hsin, hcos, Prod.mk.injEq]
      exact ⟨by ring, by ring⟩
  · rintro _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact curl_arc_mem sin_two_pi_zero hr
    · exact curl_arc_mem sin_two_pi_half hr

/-- The crossing is the only common point of the two arcs of the curl in `curlDisc`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_arcs_inter :
    (fun r => (curl.toFun (0 : Fin 1) r).1) '' Icc (0 - exitTime) (0 + exitTime) ∩
      (fun r => (curl.toFun (0 : Fin 1) r).1) '' Icc (1 / 2 - exitTime) (1 / 2 + exitTime) =
      {((0 : ℝ), (0 : ℝ))} := by
  have cos_pos' : ∀ x : ℝ, |x| ≤ exitAngle → 0 < cos x := fun x hx =>
    cos_pos_of_mem_Ioo (mem_Ioo.2 (abs_lt.1 (hx.trans_lt exitAngle_lt)))
  have centre : ∀ c : ℝ, c ∈ Icc (c - exitTime) (c + exitTime) := by
    intro c
    have hpos := exitTime_pos
    constructor <;> linarith
  refine eq_singleton_iff_unique_mem.2 ⟨⟨⟨0, centre 0, curl_isCrossing.1⟩,
    ⟨1 / 2, centre (1 / 2), curl_isCrossing.2.1⟩⟩, ?_⟩
  rintro _ ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
  have heq : (curlFun q).1 = (curlFun p).1 := hqp
  rw [curl_proj_arc sin_two_pi_half q, curl_proj_arc sin_two_pi_zero p, angle_half, cos_pi,
    mul_zero, cos_zero, Prod.mk.injEq] at heq
  obtain ⟨hfst, hsnd⟩ := heq
  have hsum : 0 < cos (2 * π * (p - 0)) + cos (2 * π * (q - 1 / 2)) :=
    add_pos (cos_pos' _ (curl_arc_abs hp)) (cos_pos' _ (curl_arc_abs hq))
  have hprod :
      sin (2 * π * (p - 0)) * (cos (2 * π * (p - 0)) + cos (2 * π * (q - 1 / 2))) = 0 := by
    linear_combination -hfst - cos (2 * π * (q - 1 / 2)) * hsnd
  have hzero : sin (2 * π * (p - 0)) = 0 :=
    (mul_eq_zero.1 hprod).resolve_right hsum.ne'
  change (curlFun p).1 = _
  rw [curl_proj_arc sin_two_pi_zero p, hzero]
  simp only [zero_mul, mul_zero]

/-- The points of the curl on the rim of `curlDisc` are the endpoints of its two arcs.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_rim_ends :
    curl.image ∩ frontier curlDisc =
      {(curl.toFun (0 : Fin 1) (0 - exitTime)).1,
        (curl.toFun (0 : Fin 1) (0 + exitTime)).1, (curl.toFun (0 : Fin 1) (1 / 2 - exitTime)).1,
        (curl.toFun (0 : Fin 1) (1 / 2 + exitTime)).1} :=
  Set.ext fun Q => by
    have move : ∀ (r r' : ℝ) (P : ℝ × ℝ), (curlFun r).1 = P → r = r' →
        (curl.toFun (0 : Fin 1) r').1 = P := by
      intro r r' P hP hr
      rw [← hr]
      exact hP
    have overNeg : (curl.toFun (0 : Fin 1) (0 - exitTime)).1 = (-(12 / 25), -(3 / 5)) :=
      move _ _ _ curl_exit_over_neg
        (by rw [SignType.coe_neg_one, neg_one_mul, sub_eq_add_neg])
    have overPos : (curl.toFun (0 : Fin 1) (0 + exitTime)).1 = (12 / 25, 3 / 5) :=
      move _ _ _ curl_exit_over_one (by rw [SignType.coe_one, one_mul])
    have underNeg : (curl.toFun (0 : Fin 1) (1 / 2 - exitTime)).1 = (-(12 / 25), 3 / 5) :=
      move _ _ _ curl_exit_under_neg
        (by rw [SignType.coe_neg_one, neg_one_mul, sub_eq_add_neg])
    have underPos : (curl.toFun (0 : Fin 1) (1 / 2 + exitTime)).1 = (12 / 25, -(3 / 5)) :=
      move _ _ _ curl_exit_under_one (by rw [SignType.coe_one, one_mul])
    rw [curl_rim, overNeg, overPos, underNeg, underPos]
    simp only [mem_singleton_iff, mem_insert_iff]
    tauto

/-- The exit point of the over leg `e` of the curl from `curlDisc`, namely `e · (12/25, 3/5)`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
noncomputable def curlLegY (e : SignType) : ℝ × ℝ :=
  ((e : ℝ) * (12 / 25), (e : ℝ) * (3 / 5))

/-- The exit point from `curlDisc` of the under leg which the `s`-resolution of the curl connects
to the over leg `d`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
noncomputable def curlLegZ (s : Bool) (d : SignType) : ℝ × ℝ :=
  if s then (-(d : ℝ) * (12 / 25), (d : ℝ) * (3 / 5))
  else ((d : ℝ) * (12 / 25), -(d : ℝ) * (3 / 5))

/-- The two segments which the `s`-resolution of the curl has in `curlDisc`, running from
`curlLegY d` to `curlLegZ s d`. They are vertical when `s = false` and horizontal when `s = true`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
def curlChords (s : Bool) : Set (ℝ × ℝ) :=
  range (Path.segment (curlLegY 1) (curlLegZ s 1)) ∪
    range (Path.segment (curlLegY (-1)) (curlLegZ s (-1)))

/-- The endpoints of the chords satisfy `x² ≤ 144/625` and `y² ≤ 9/25`; these inequalities define
the box used below.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curlLeg_box (s : Bool) (d : SignType) (hd : d = 1 ∨ d = -1) :
    ((curlLegY d).1 ^ 2 ≤ 144 / 625 ∧ (curlLegY d).2 ^ 2 ≤ 9 / 25) ∧
      ((curlLegZ s d).1 ^ 2 ≤ 144 / 625 ∧ (curlLegZ s d).2 ^ 2 ≤ 9 / 25) := by
  rcases hd with rfl | rfl <;> cases s <;>
    simp only [curlLegZ, curlLegY, SignType.coe_neg_one, SignType.coe_one, ↓reduceIte,
      Bool.false_eq_true] <;>
    norm_num

/-- Both chords are contained in `curlDisc`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curlChords_subset (s : Bool) : curlChords s ⊆ curlDisc := by
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · obtain ⟨hY, hZ⟩ := curlLeg_box s 1 (Or.inl rfl)
    exact segment_mem_curlDisc hY hZ x
  · obtain ⟨hY, hZ⟩ := curlLeg_box s (-1) (Or.inr rfl)
    exact segment_mem_curlDisc hY hZ x

/-- A set whose part in `curlDisc` is `curlChords s` is an `s`-smoothing of the curl at the
crossing.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
theorem curl_isSmoothingAt_of_inter (s : Bool) {A : Set (ℝ × ℝ)}
    (hA : A ∩ curlDisc = curlChords s) : curl.IsSmoothingAt (0, 0) s curlDisc A := by
  have centre : ((0 : ℝ), (0 : ℝ)) ∈ interior curlDisc :=
    mem_interior_curlDisc.2 (by norm_num)
  -- where the over strand leaves the disc
  have overPos : ((12 / 25 : ℝ), (3 / 5 : ℝ)) = curlLegY 1 := by
    simp only [curlLegY, one_mul, SignType.coe_one]
  have overNeg : (-(12 / 25 : ℝ), -(3 / 5 : ℝ)) = curlLegY (-1) := by
    simp only [curlLegY, neg_one_mul, SignType.coe_neg_one]
  -- where the under strand leaves the disc, named according to the resolution
  have vertPos : ((12 / 25 : ℝ), -(3 / 5 : ℝ)) = curlLegZ false 1 := by
    simp only [curlLegZ, Bool.false_eq_true, ↓reduceIte, SignType.coe_one, neg_mul, one_mul]
  have vertNeg : (-(12 / 25 : ℝ), (3 / 5 : ℝ)) = curlLegZ false (-1) := by
    simp only [curlLegZ, Bool.false_eq_true, ↓reduceIte, SignType.coe_neg_one, neg_mul,
      neg_neg, one_mul]
  have horPos : (-(12 / 25 : ℝ), (3 / 5 : ℝ)) = curlLegZ true 1 := by
    simp only [curlLegZ, ↓reduceIte, SignType.coe_one, neg_mul, one_mul]
  have horNeg : ((12 / 25 : ℝ), -(3 / 5 : ℝ)) = curlLegZ true (-1) := by
    simp only [curlLegZ, ↓reduceIte, SignType.coe_neg_one, neg_mul, neg_neg, one_mul]
  have apart : ∀ d : SignType, d = 1 ∨ d = -1 → curlLegY d ≠ curlLegZ s d := by
    rintro _ (rfl | rfl) <;> cases s <;>
      simp only [curlLegZ, curlLegY, SignType.coe_neg_one, SignType.coe_one, ne_eq,
        Prod.mk.injEq, ↓reduceIte, Bool.false_eq_true] <;>
      norm_num
  have hexitTime := exitTime_pos
  refine ⟨isClosedDisc_curlDisc, centre, ?_, curl_rim_ncard, curl_ncomp, (0 : Fin 1), 0,
    (0 : Fin 1), 1 / 2, curl_isCrossing, curlLegY, curlLegZ s,
    fun d => Path.segment (curlLegY d) (curlLegZ s d), ?_, ?_, hA, 0 - exitTime, 0 + exitTime,
    1 / 2 - exitTime, 1 / 2 + exitTime, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, curl_image_inter_curlDisc,
    curl_injOn_arc sin_two_pi_zero, curl_injOn_arc sin_two_pi_half,
    fun _ hr => curl_arc_mem_interior sin_two_pi_zero hr,
    fun _ hr => curl_arc_mem_interior sin_two_pi_half hr,
    curl_arcs_inter, curl_rim_ends⟩
  · rw [curl_crossings]
    exact inter_eq_left.2 (singleton_subset_iff.2 (interior_subset centre))
  · intro d hd
    have hsign := curl_crossingSign curl_isCrossing
    rw [hsign]
    simp only [mem_singleton_iff, mem_insert_iff] at hd
    refine ⟨?_, ?_, Path.segment_injective_of_ne (apart d hd)⟩
    · rcases hd with rfl | rfl
      · have hexit := curl_legExit 0 sin_two_pi_zero 1 (Or.inl rfl)
        rw [curl_exit_over_one, overPos] at hexit
        exact hexit
      · have hexit := curl_legExit 0 sin_two_pi_zero (-1) (Or.inr rfl)
        rw [curl_exit_over_neg, overNeg] at hexit
        exact hexit
    · have fwd := curl_legExit (1 / 2) sin_two_pi_half 1 (Or.inl rfl)
      have bwd := curl_legExit (1 / 2) sin_two_pi_half (-1) (Or.inr rfl)
      rw [curl_exit_under_one] at fwd
      rw [curl_exit_under_neg] at bwd
      cases s <;> rcases hd with rfl | rfl
      · rw [vertPos] at fwd
        exact fwd
      · rw [vertNeg] at bwd
        exact bwd
      · rw [horPos] at bwd
        exact bwd
      · rw [horNeg] at fwd
        exact fwd
  · -- one of the two coordinates is constant on each chord, with opposite values
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hyx⟩
    rw [segment_apply_eq, segment_apply_eq] at hyx
    have eq₁ := congrArg Prod.fst hyx
    have eq₂ := congrArg Prod.snd hyx
    cases s <;>
      simp only [curlLegZ, curlLegY, SignType.coe_neg_one, SignType.coe_one, ↓reduceIte,
        Bool.false_eq_true] at eq₁ eq₂ <;>
      linarith

/-- Multiplying `|y|` by the sign of `y` gives back `y`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma sgn_decide_abs (y : ℝ) : curlSgn (decide (0 ≤ y)) * |y| = y := by
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy, decide_eq_true hy]
    simp only [one_mul, curlSgn, ↓reduceIte]
  · rw [abs_of_neg (not_le.1 hy), decide_eq_false hy]
    simp only [curlSgn, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, neg_neg]

/-- The piece of the curl outside the interior of `curlDisc` in the quadrant with signs `(s, t)`,
parametrised by `x ↦ (±x√(1 - x²), ±x)` for `3/5 ≤ x ≤ 1`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
def curlArc (s t : Bool) : Set (ℝ × ℝ) :=
  (fun x => (curlSgn s * (x * √(1 - x ^ 2)), curlSgn t * x)) '' Icc (3 / 5) 1

/-- The union, over the four quadrants, of the arcs of the curl outside the interior of
`curlDisc`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
def curlArcs : Set (ℝ × ℝ) :=
  curlArc true true ∪ curlArc false true ∪
    (curlArc true false ∪ curlArc false false)

/-- A point is in `curlArcs` exactly when it is on the arc of some quadrant.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma mem_curlArcs {q : ℝ × ℝ} : q ∈ curlArcs ↔ ∃ s t, q ∈ curlArc s t := by
  refine ⟨?_, ?_⟩
  · rintro ((hq | hq) | (hq | hq))
    · exact ⟨true, true, hq⟩
    · exact ⟨false, true, hq⟩
    · exact ⟨true, false, hq⟩
    · exact ⟨false, false, hq⟩
  · rintro ⟨s, t, hq⟩
    cases s <;> cases t
    · exact Or.inr (Or.inr hq)
    · exact Or.inl (Or.inr hq)
    · exact Or.inr (Or.inl hq)
    · exact Or.inl (Or.inl hq)

/-- Each arc contains the point `(±12/25, ±3/5)` of the rim in its own quadrant.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curlArc_rim (s t : Bool) : (curlSgn s * (12 / 25), curlSgn t * (3 / 5)) ∈ curlArc s t := by
  have hfst : (3 / 5 : ℝ) * √(1 - (3 / 5) ^ 2) = 12 / 25 := by
    rw [sqrt_sixteen]
    norm_num
  refine ⟨3 / 5, left_mem_Icc.2 (by norm_num), ?_⟩
  change (curlSgn s * (3 / 5 * √(1 - (3 / 5) ^ 2)), curlSgn t * (3 / 5)) = _
  rw [hfst]

/-- Removing the interior of `curlDisc` from the curl leaves precisely the four arcs.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
theorem curl_image_diff :
    curl.image \ interior curlDisc = curlArcs := by
  ext q
  constructor
  · rintro ⟨hq, hfar⟩
    obtain ⟨φ, rfl⟩ := mem_curl_image.1 hq
    rw [curl_mem_interior, not_lt] at hfar
    have hmin : 3 / 5 ≤ |sin φ| := by nlinarith [abs_nonneg (sin φ), sq_abs (sin φ)]
    have hcos : √(1 - |sin φ| ^ 2) = |cos φ| := by
      rw [sq_abs, ← cos_sq', sqrt_sq_eq_abs]
    refine mem_curlArcs.2 ⟨decide (0 ≤ sin φ * cos φ), decide (0 ≤ sin φ), |sin φ|,
      ⟨hmin, abs_sin_le_one φ⟩, ?_⟩
    beta_reduce
    rw [hcos, ← abs_mul, sgn_decide_abs, sgn_decide_abs]
  · intro hq
    obtain ⟨s, t, x, ⟨hmin, hmax⟩, rfl⟩ := mem_curlArcs.1 hq
    refine ⟨curl_point_mem s t (by linarith) hmax, fun hnear => ?_⟩
    have hone : (0 : ℝ) ≤ 1 - x ^ 2 := by nlinarith
    have hrim : (0 : ℝ) ≤ x ^ 2 - 9 / 25 := by nlinarith
    rw [mem_interior_curlDisc] at hnear
    simp only [mul_pow, sgn_sq, one_mul, sq_sqrt hone] at hnear
    nlinarith [mul_nonneg hrim hone]

/-- The box is convex: it contains the segment joining any two of its points.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma segment_sq_le {y z : ℝ × ℝ} (hy : y.1 ^ 2 ≤ 144 / 625 ∧ y.2 ^ 2 ≤ 9 / 25)
    (hz : z.1 ^ 2 ≤ 144 / 625 ∧ z.2 ^ 2 ≤ 9 / 25) (x : unitInterval) :
    (Path.segment y z x).1 ^ 2 ≤ 144 / 625 ∧ (Path.segment y z x).2 ^ 2 ≤ 9 / 25 := by
  have hx : (0 : ℝ) ≤ x := x.2.1
  have hx' : (0 : ℝ) ≤ 1 - (x : ℝ) := sub_nonneg.2 x.2.2
  have mix : ∀ v w m : ℝ, v ^ 2 ≤ m → w ^ 2 ≤ m →
      ((1 - (x : ℝ)) * v + (x : ℝ) * w) ^ 2 ≤ m := by
    intro v w m hv hw
    nlinarith [mul_nonneg (mul_nonneg hx hx') (sq_nonneg (v - w)),
      mul_nonneg hx' (sub_nonneg.2 hv), mul_nonneg hx (sub_nonneg.2 hw)]
  have mix₁ := mix _ _ _ hy.1 hz.1
  have mix₂ := mix _ _ _ hy.2 hz.2
  rw [segment_apply_eq]
  dsimp only
  refine ⟨?_, ?_⟩
  · nlinarith [mix₁]
  · nlinarith [mix₂]

/-- Every point of the chords is in the box.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curlChords_box {s : Bool} {q : ℝ × ℝ} (hq : q ∈ curlChords s) :
    q.1 ^ 2 ≤ 144 / 625 ∧ q.2 ^ 2 ≤ 9 / 25 := by
  rcases hq with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have ends := curlLeg_box s 1 (Or.inl rfl)
    exact segment_sq_le ends.1 ends.2 x
  · have ends := curlLeg_box s (-1) (Or.inr rfl)
    exact segment_sq_le ends.1 ends.2 x

/-- The four arcs pass through every corner `(±12/25, ±3/5)` of the box.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma mem_curlArcs_of_sq {q : ℝ × ℝ} (hfst : q.1 ^ 2 = (12 / 25) ^ 2)
    (hsnd : q.2 ^ 2 = (3 / 5) ^ 2) : q ∈ curlArcs := by
  have size : ∀ v m : ℝ, 0 < m → v ^ 2 = m ^ 2 → |v| = m := by
    intro v m hm hv
    rw [← abs_of_pos hm]
    exact (sq_eq_sq_iff_abs_eq_abs v m).1 hv
  have size₁ : |q.1| = 12 / 25 := size _ _ (by norm_num) hfst
  have size₂ : |q.2| = 3 / 5 := size _ _ (by norm_num) hsnd
  have corner := curlArc_rim (decide (0 ≤ q.1)) (decide (0 ≤ q.2))
  rw [← size₁, ← size₂, sgn_decide_abs, sgn_decide_abs] at corner
  exact mem_curlArcs.2 ⟨_, _, corner⟩

/-- A point of the chords outside the interior of `curlDisc` belongs to the four arcs.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curlChords_diff (s : Bool) : curlChords s \ interior curlDisc ⊆ curlArcs := by
  rintro q ⟨hq, hfar⟩
  obtain ⟨box₁, box₂⟩ := curlChords_box hq
  have hnorm : 369 / 625 ≤ q.1 ^ 2 + q.2 ^ 2 :=
    not_lt.1 fun hlt => hfar (mem_interior_curlDisc.2 hlt)
  exact mem_curlArcs_of_sq (by linarith) (by linarith)

/-- The `s`-resolution of the curl, made of the four arcs outside `curlDisc` and the two chords
`curlChords s` which connect them inside it.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
def curlResolution (s : Bool) : Set (ℝ × ℝ) :=
  curlArcs ∪ curlChords s

/-- The `s`-resolution and the curl agree outside the interior of `curlDisc`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
theorem curlResolution_diff (s : Bool) :
    curlResolution s \ interior curlDisc = curl.image \ interior curlDisc := by
  ext q
  constructor
  · rintro ⟨hq | hq, hfar⟩
    · rw [curl_image_diff]
      exact hq
    · rw [curl_image_diff]
      exact curlChords_diff s ⟨hq, hfar⟩
  · intro hq
    have onArc : q ∈ curlArcs := by
      rw [← curl_image_diff]
      exact hq
    exact ⟨Or.inl onArc, hq.2⟩

/-- The chords contain all the points where the curl meets the rim.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_rim_subset_curlChords (s : Bool) :
    curl.image ∩ frontier curlDisc ⊆ curlChords s := by
  have start₁ : curlLegY 1 ∈ curlChords s := Or.inl ⟨0, Path.source _⟩
  have stop₁ : curlLegZ s 1 ∈ curlChords s := Or.inl ⟨1, Path.target _⟩
  have start₂ : curlLegY (-1) ∈ curlChords s := Or.inr ⟨0, Path.source _⟩
  have stop₂ : curlLegZ s (-1) ∈ curlChords s := Or.inr ⟨1, Path.target _⟩
  rw [curl_rim]
  rintro _ (rfl | rfl | rfl | rfl) <;> cases s <;>
    simp only [curlLegZ, curlLegY, SignType.coe_neg_one, SignType.coe_one, ↓reduceIte,
      Bool.false_eq_true, neg_mul, one_mul, neg_neg] at start₁ stop₁ start₂ stop₂ <;>
    first | exact start₁ | exact stop₁ | exact start₂ | exact stop₂

/-- The part of the `s`-resolution in `curlDisc` consists of the two chords.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
theorem curlResolution_inter (s : Bool) : curlResolution s ∩ curlDisc = curlChords s := by
  ext q
  constructor
  · rintro ⟨hq | hq, hdisc⟩
    · have outer : q ∈ curl.image \ interior curlDisc := by
        rw [curl_image_diff]
        exact hq
      have hmax : q.1 ^ 2 + q.2 ^ 2 ≤ 369 / 625 := hdisc
      have hmin : 369 / 625 ≤ q.1 ^ 2 + q.2 ^ 2 :=
        not_lt.1 fun hlt => outer.2 (mem_interior_curlDisc.2 hlt)
      have onRim : q ∈ frontier curlDisc :=
        mem_frontier_curlDisc.2 (le_antisymm hmax hmin)
      exact curl_rim_subset_curlChords s ⟨outer.1, onRim⟩
    · exact hq
  · intro hq
    exact ⟨Or.inr hq, curlChords_subset s hq⟩

/-- Smoothing the crossing of the curl inside `curlDisc` gives `curlResolution s`: it is a
resolution `D(M)` of the curl whenever `M` contains the crossing exactly when `s` is true, that is,
when the crossing is `1`-resolved.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
theorem curl_isResolution
    {M : Finset (ℝ × ℝ)} (hM : ↑M ⊆ curl.crossings)
    (s : Bool) (hs : ((0, 0) : ℝ × ℝ) ∈ M ↔ s = true) :
    curl.IsResolution M (curlResolution s) := by
  have lone : curl.crossings = {((0, 0) : ℝ × ℝ)} := curl_crossings
  -- the value of the membership test does not depend on the decidability instance
  have value : ∀ inst : Decidable (((0, 0) : ℝ × ℝ) ∈ M), @decide _ inst = s := by
    intro inst
    exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans hs)
  refine ⟨hM, fun _ => curlDisc, ?_, ?_, ?_⟩
  · rw [lone]
    exact pairwiseDisjoint_singleton (0, 0) _
  · rw [lone]
    rw [biUnion_singleton]
    exact curlResolution_diff s
  · intro p hp
    rw [lone] at hp
    obtain rfl := mem_singleton_iff.1 hp
    rw [value]
    refine curl_isSmoothingAt_of_inter s ?_
    exact curlResolution_inter s

end FigureEightCurl
