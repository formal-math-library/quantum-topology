/-
The torus `Circle × Circle` and its point `(1, 1)`: the unit square model, the complement of the
point, and a disc around it.  Everything is stated in terms of Mathlib alone.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Homotopy.Contractible
import Canon.Lemmas.Topology.CircleMaps
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Surface.Curve

/-!
# The torus around its neutral element

Lemmas about `Circle × Circle` that serve the once-punctured torus.

* `Torus.squareMap`: the map `(s, t) ↦ (exp (2πis), exp (2πit))` from the unit square onto the
  torus.  It is a quotient map, it identifies exactly the points of opposite sides, and the
  points sent to `1` are the four corners.
* The complement of `1` is connected, dense and not compact.
* `Torus.discMap`: the map `z ↦ (exp (i Re z), exp (i Im z))`, which embeds the closed unit disc
  of `ℂ` as a neighbourhood of `1`, and the closed embedding of the punctured disc that it gives
  into the complement of `1`.
* `Torus.not_nullhomotopic_of_comp_injective`: a loop that some map to the circle turns into an
  injective map is not null-homotopic.
* `Torus.not_isSimpleClosedCurve_of_image_val`: a circle of the first factor with one point
  removed is not a simple closed curve.
-/

open Real Set Topology

noncomputable section

namespace Torus

/-- Two numbers of `[0, 1]` give the same point `exp (2πis)` of the circle exactly when they are
equal or are the two end points. -/
theorem exp_two_pi_mul_eq_iff {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hpi : (0 : ℝ) < 2 * π := by positivity
    have hst : s = t + m := by
      have : 2 * π * s = 2 * π * (t + m) := by rw [hm]; ring
      exact mul_left_cancel₀ hpi.ne' this
    have h1 : (m : ℝ) ≤ 1 := by linarith [hs.2, ht.1]
    have h2 : (-1 : ℝ) ≤ m := by linarith [hs.1, ht.2]
    have h1' : m ≤ 1 := by exact_mod_cast h1
    have h2' : -1 ≤ m := by exact_mod_cast h2
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · right; left
      simp only [Int.cast_neg, Int.cast_one] at hst
      exact ⟨by linarith [hs.1, ht.2], by linarith [hs.1, ht.2]⟩
    · left; simpa using hst
    · right; right
      simp only [Int.cast_one] at hst
      exact ⟨by linarith [hs.2, ht.1], by linarith [hs.2, ht.1]⟩
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp
    · simp

/-- The point `exp (2πis)` with `s` in `[0, 1]` is `1` exactly at the two end points. -/
theorem exp_two_pi_mul_eq_one_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Circle.exp (2 * π * s) = 1 ↔ s = 0 ∨ s = 1 := by
  have h := exp_two_pi_mul_eq_iff hs (left_mem_Icc.2 zero_le_one)
  simp only [mul_zero, Circle.exp_zero] at h
  rw [h]
  constructor
  · rintro (h | ⟨-, h'⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact absurd h' zero_ne_one
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h, trivial⟩)

/-- Every point of the circle is `exp (2πis)` for some `s` in `[0, 1]`. -/
theorem exists_exp_two_pi_mul_eq (z : Circle) :
    ∃ s : unitInterval, Circle.exp (2 * π * s) = z := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have harg := Complex.arg_mem_Ioc (z : ℂ)
  by_cases h0 : 0 ≤ Complex.arg (z : ℂ)
  · refine ⟨⟨Complex.arg (z : ℂ) / (2 * π), div_nonneg h0 hpi.le, ?_⟩, ?_⟩
    · rw [div_le_one hpi]; linarith [harg.2, Real.pi_pos]
    · simp only
      rw [mul_div_cancel₀ _ hpi.ne', Circle.exp_arg]
  · push Not at h0
    refine ⟨⟨Complex.arg (z : ℂ) / (2 * π) + 1, ?_, ?_⟩, ?_⟩
    · have : -1 ≤ Complex.arg (z : ℂ) / (2 * π) := by
        rw [le_div_iff₀ hpi]; linarith [harg.1, Real.pi_pos]
      linarith
    · have : Complex.arg (z : ℂ) / (2 * π) < 0 := div_neg_of_neg_of_pos h0 hpi
      linarith
    · simp only
      rw [mul_add, mul_div_cancel₀ _ hpi.ne', mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one,
        Circle.exp_arg]

/-- The map from the unit square onto the torus that glues opposite sides:
`(s, t) ↦ (exp (2πis), exp (2πit))`. -/
def squareMap (p : unitInterval × unitInterval) : Circle × Circle :=
  (Circle.exp (2 * π * p.1), Circle.exp (2 * π * p.2))

theorem continuous_squareMap : Continuous squareMap := by
  unfold squareMap
  fun_prop

theorem squareMap_surjective : Function.Surjective squareMap := by
  rintro ⟨z, w⟩
  obtain ⟨s, hs⟩ := exists_exp_two_pi_mul_eq z
  obtain ⟨t, ht⟩ := exists_exp_two_pi_mul_eq w
  exact ⟨(s, t), Prod.ext hs ht⟩

/-- The map of the square onto the torus is a quotient map: the torus is the square with its
sides glued. -/
theorem isQuotientMap_squareMap : IsQuotientMap squareMap :=
  continuous_squareMap.isClosedMap.isQuotientMap continuous_squareMap squareMap_surjective

/-- Two points of the square have the same image in the torus exactly when, in each coordinate,
they agree or are the two end points `0` and `1`: only points of opposite sides are glued. -/
theorem squareMap_eq_iff (p q : unitInterval × unitInterval) :
    squareMap p = squareMap q ↔
      ((p.1 : ℝ) = q.1 ∨ ((p.1 : ℝ) = 0 ∧ (q.1 : ℝ) = 1) ∨ ((p.1 : ℝ) = 1 ∧ (q.1 : ℝ) = 0)) ∧
      ((p.2 : ℝ) = q.2 ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 1) ∨ ((p.2 : ℝ) = 1 ∧ (q.2 : ℝ) = 0)) := by
  simp only [squareMap, Prod.mk.injEq]
  rw [exp_two_pi_mul_eq_iff p.1.2 q.1.2, exp_two_pi_mul_eq_iff p.2.2 q.2.2]

/-- The points of the square sent to `(1, 1)` are the four corners. -/
theorem squareMap_eq_one_iff (p : unitInterval × unitInterval) :
    squareMap p = 1 ↔ ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) ∧ ((p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1) := by
  simp only [squareMap, Prod.ext_iff, Prod.fst_one, Prod.snd_one]
  rw [exp_two_pi_mul_eq_one_iff p.1.2, exp_two_pi_mul_eq_one_iff p.2.2]

/-- The image of the centre of the square is the point `(-1, -1)`. -/
theorem squareMap_half :
    squareMap (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) = (-1, -1) := by
  have : Circle.exp (2 * π * (1 / 2)) = -1 := by
    rw [show 2 * π * (1 / 2) = π by ring]
    apply Circle.ext
    simp [Circle.coe_exp]
  simp only [squareMap, this]

/-- The circle without the point `1` is connected. -/
theorem isConnected_circle_ne_one : IsConnected {z : Circle | z ≠ 1} := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have h : {z : Circle | z ≠ 1} = Circle.exp '' Ioo 0 (2 * π) := by
    ext z
    simp only [mem_ofPred_eq, mem_image, mem_Ioo]
    constructor
    · intro hz
      obtain ⟨s, hs⟩ := exists_exp_two_pi_mul_eq z
      have hs0 : (s : ℝ) ≠ 0 := by
        intro h0
        apply hz
        rw [← hs, h0, mul_zero, Circle.exp_zero]
      have hs1 : (s : ℝ) ≠ 1 := by
        intro h1
        apply hz
        rw [← hs, h1, mul_one, Circle.exp_two_pi]
      refine ⟨2 * π * s, ⟨?_, ?_⟩, hs⟩
      · exact mul_pos hpi (lt_of_le_of_ne s.2.1 (Ne.symm hs0))
      · have : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hs1
        nlinarith
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩ h1
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
      rw [hn] at hx0 hx1
      have h0 : (0 : ℝ) < n := by
        by_contra hcon
        push Not at hcon
        nlinarith
      have h1' : (n : ℝ) < 1 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      have : (0 : ℤ) < n := by exact_mod_cast h0
      have : n < 1 := by exact_mod_cast h1'
      omega
  rw [h]
  exact (isConnected_Ioo hpi).image _ Circle.exp.continuous.continuousOn

/-- The torus without the point `(1, 1)` is connected. -/
theorem isConnected_ne_one : IsConnected {x : Circle × Circle | x ≠ 1} := by
  have h : {x : Circle × Circle | x ≠ 1} =
      ({z : Circle | z ≠ 1} ×ˢ (univ : Set Circle)) ∪ ((univ : Set Circle) ×ˢ {z : Circle | z ≠ 1}) := by
    ext ⟨z, w⟩
    simp only [mem_ofPred_eq, ne_eq, Prod.mk_eq_one, not_and_or, mem_union, mem_prod, mem_univ,
      and_true, true_and]
  rw [h]
  have hc : IsConnected (univ : Set Circle) := isConnected_univ
  refine IsConnected.union ⟨(-1, -1), ?_, ?_⟩ (isConnected_circle_ne_one.prod hc)
    (hc.prod isConnected_circle_ne_one)
  · refine ⟨?_, mem_univ _⟩
    show (-1 : Circle) ≠ 1
    intro h
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this
  · refine ⟨mem_univ _, ?_⟩
    show (-1 : Circle) ≠ 1
    intro h
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this

/-- The torus without the point `(1, 1)` is dense in the torus. -/
theorem dense_ne_one : Dense {x : Circle × Circle | x ≠ 1} := by
  have : {x : Circle × Circle | x ≠ 1} = {1}ᶜ := by ext; simp
  rw [this]
  have : Nontrivial (Circle × Circle) := ⟨⟨1, (-1, -1), by
    intro h
    have h' := congrArg (fun x : Circle × Circle => ((x.1 : Circle) : ℂ)) h
    norm_num at h'⟩⟩
  exact dense_compl_singleton _

/-- The torus without the point `(1, 1)` is not compact: it is not closed. -/
theorem not_isCompact_ne_one : ¬ IsCompact {x : Circle × Circle | x ≠ 1} := by
  intro h
  have hcl := h.isClosed.closure_eq
  rw [dense_ne_one.closure_eq] at hcl
  have : (1 : Circle × Circle) ∈ {x : Circle × Circle | x ≠ 1} := by rw [← hcl]; trivial
  exact this rfl

/-- The map `z ↦ (exp (i Re z), exp (i Im z))` from the complex plane to the torus.  On the closed
unit disc it is a chart around the point `(1, 1)`, the image of the origin. -/
def discMap (z : ℂ) : Circle × Circle :=
  (Circle.exp z.re, Circle.exp z.im)

theorem continuous_discMap : Continuous discMap := by
  unfold discMap
  fun_prop

theorem discMap_zero : discMap 0 = 1 := by
  simp [discMap, Prod.ext_iff]

/-- On the closed unit disc the map `discMap` is injective. -/
theorem injOn_discMap : InjOn discMap (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz w hw h
  rw [mem_closedBall_zero_iff] at hz hw
  simp only [discMap, Prod.mk.injEq] at h
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have key : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → Circle.exp a = Circle.exp b → a = b := by
    intro a b ha hb hab
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hab
    have ha' := abs_le.1 ha
    have hb' := abs_le.1 hb
    have h1 : (m : ℝ) < 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have h2 : (-1 : ℝ) < m := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    have : m = 0 := by omega
    rw [hm, this]; simp
  apply Complex.ext
  · exact key _ _ ((Complex.abs_re_le_norm z).trans hz) ((Complex.abs_re_le_norm w).trans hw) h.1
  · exact key _ _ ((Complex.abs_im_le_norm z).trans hz) ((Complex.abs_im_le_norm w).trans hw) h.2

/-- In the closed unit disc only the origin is sent to `(1, 1)`. -/
theorem discMap_eq_one_iff {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    discMap z = 1 ↔ z = 0 := by
  constructor
  · intro h
    exact injOn_discMap hz (Metric.mem_closedBall_self zero_le_one) (h.trans discMap_zero.symm)
  · rintro rfl
    exact discMap_zero

/-- The restriction of `discMap` to the punctured closed unit disc, as a map into the complement
of `(1, 1)`. -/
def puncturedDiscMap (z : ↥(Metric.closedBall (0 : ℂ) 1 \ {0})) :
    {x : Circle × Circle // x ≠ 1} :=
  ⟨discMap z, fun h => z.2.2 ((discMap_eq_one_iff z.2.1).1 h)⟩

/-- The punctured closed unit disc is embedded in the torus without the point `(1, 1)` as a
closed subset. -/
theorem isClosedEmbedding_puncturedDiscMap : IsClosedEmbedding puncturedDiscMap := by
  have hcont : Continuous puncturedDiscMap :=
    Continuous.subtype_mk (continuous_discMap.comp continuous_subtype_val) _
  have hdisc : IsClosedEmbedding ((Metric.closedBall (0 : ℂ) 1).domRestrict discMap) := by
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact (continuous_discMap.comp continuous_subtype_val).isClosedEmbedding
      (injOn_iff_injective.1 injOn_discMap)
  have hcomp : (Subtype.val : {x : Circle × Circle // x ≠ 1} → Circle × Circle) ∘ puncturedDiscMap =
      (Metric.closedBall (0 : ℂ) 1).domRestrict discMap ∘ Set.inclusion sdiff_subset := by
    ext z <;> rfl
  have hemb : IsEmbedding puncturedDiscMap := by
    refine IsEmbedding.of_comp hcont continuous_subtype_val ?_
    rw [hcomp]
    exact hdisc.isEmbedding.comp (IsEmbedding.inclusion _)
  refine ⟨hemb, ?_⟩
  have hrange : range puncturedDiscMap =
      Subtype.val ⁻¹' (discMap '' Metric.closedBall (0 : ℂ) 1) := by
    ext y
    simp only [mem_range, mem_preimage, mem_image]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2.1, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact y.2 (hzy.symm.trans discMap_zero)
      exact ⟨⟨z, hz, hz0⟩, Subtype.ext hzy⟩
  rw [hrange]
  exact ((isCompact_closedBall (0 : ℂ) 1).image continuous_discMap).isClosed.preimage
    continuous_subtype_val

/-- A map from the circle to a space `Y` which becomes injective after composition with some
continuous map `Y → Circle` is not null-homotopic: the composite is a homeomorphism of the circle,
and the circle is not contractible. -/
theorem not_nullhomotopic_of_comp_injective {Y : Type*} [TopologicalSpace Y] (γ : C(Circle, Y))
    (g : C(Y, Circle)) (hinj : Function.Injective (g ∘ γ)) : ¬ γ.Nullhomotopic := by
  intro hγ
  have h1 : (g.comp γ).Nullhomotopic := hγ.comp_right g
  have hsurj : Function.Surjective (g ∘ γ) :=
    Circle.surjective_of_continuous_of_injective (g.comp γ).continuous hinj
  let e : Circle ≃ₜ Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩)
      (g.comp γ).continuous
  have h2 : ((g.comp γ).comp (e.symm : C(Circle, Circle))).Nullhomotopic := h1.comp_left _
  have h3 : (g.comp γ).comp (e.symm : C(Circle, Circle)) = ContinuousMap.id Circle := by
    ext x
    exact congrArg _ (e.apply_symm_apply x)
  rw [h3] at h2
  have : ContractibleSpace Circle := (contractible_iff_id_nullhomotopic _).2 h2
  exact Circle.not_simplyConnectedSpace inferInstance

/-- The point `-1` of the circle is not `1`. -/
theorem neg_one_ne_one : (-1 : Circle) ≠ 1 := fun h => by
  have h' := congrArg (fun z : Circle => (z : ℂ)) h
  norm_num at h'

/-- A circle of the first factor of the torus with one point removed is not a simple closed curve
of any subspace of the torus that contains it: it is not compact. -/
theorem not_isSimpleClosedCurve_of_image_val {U : Set (Circle × Circle)} (S : Set U) (w : Circle)
    (h : Subtype.val '' S = {x : Circle × Circle | x.2 = w ∧ x.1 ≠ 1}) :
    ¬ Surface.IsSimpleClosedCurve S := by
  rintro ⟨γ, hγ, hrange⟩
  have hcomp : IsCompact S := hrange ▸ isCompact_range hγ.continuous
  have hcl : IsClosed (Subtype.val '' S) := (hcomp.image continuous_subtype_val).isClosed
  have hone : ((1, w) : Circle × Circle) ∈ closure (Subtype.val '' S) := by
    rw [h]
    have hmap : Continuous fun z : Circle => ((z, w) : Circle × Circle) := by fun_prop
    have hd : (1 : Circle) ∈ closure {z : Circle | z ≠ 1} := by
      have hset : {z : Circle | z ≠ 1} = {1}ᶜ := by
        ext
        simp
      rw [hset]
      have : Nontrivial Circle := ⟨⟨1, -1, fun h => neg_one_ne_one h.symm⟩⟩
      exact (dense_compl_singleton (1 : Circle)) 1
    refine closure_mono ?_ (mem_closure_image (f := fun z : Circle => ((z, w) : Circle × Circle))
      hmap.continuousAt hd)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨rfl, hz⟩
  rw [hcl.closure_eq, h] at hone
  exact hone.2 rfl

end Torus
