/-
The round sphere of a real normed space: its radial collar and its two complementary sides.
-/
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.RatLemmas

/-!
# The round sphere and its sides

Lemmas over Mathlib alone about the unit sphere of a real normed space `E`:

* `Manifold3.RoundSphere.exists_homeomorph_radial`: polar coordinates `(x, t) ↦ exp t • x` give a
  homeomorphism of `S × ℝ` onto the complement of the origin;
* `Manifold3.RoundSphere.exists_isOpenEmbedding_radial`: the same map as an open embedding into `E`;
* `Manifold3.RoundSphere.isPreconnected_puncturedBall`, `isPreconnected_exteriorBall`: in
  dimension at least two the two sides of the sphere in the punctured space are preconnected;
* `Manifold3.RoundSphere.zero_mem_range_of_image_eq_sphere`: a compact set bounded by the unit
  sphere, with open connected interior, contains the origin;
* `Manifold3.RoundSphere.isPreconnected_setOf_norm_lt_one`: the open unit ball is preconnected
  inside the closed unit ball;
* `Manifold3.RoundSphere.not_isPreconnected_of_isOpen_prod_rat`: a product with the rationals has
  no non-empty preconnected open subset.
-/

open Topology Metric Set

namespace Manifold3

namespace RoundSphere

/-- Polar coordinates: `(x, t) ↦ exp t • x` is a homeomorphism from `S × ℝ`, `S` the unit sphere
of a real normed space, onto the complement of the origin. -/
theorem exists_homeomorph_radial (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ h : sphere (0 : E) 1 × ℝ ≃ₜ ({0}ᶜ : Set E), ∀ x t, (h (x, t) : E) = Real.exp t • (x : E) := by
  refine ⟨((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).trans
      (homeomorphUnitSphereProd E).symm, fun x t => ?_⟩
  simp [homeomorphUnitSphereProd]

/-- The radial collar of the unit sphere of a real normed space: `(x, t) ↦ exp t • x` is an open
embedding of `S × ℝ` into the space, whose image is the complement of the origin. -/
theorem exists_isOpenEmbedding_radial (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ c : sphere (0 : E) 1 × ℝ → E, IsOpenEmbedding c ∧
      (∀ x t, c (x, t) = Real.exp t • (x : E)) ∧ range c = {0}ᶜ := by
  obtain ⟨h, hh⟩ := exists_homeomorph_radial E
  refine ⟨fun p => (h p : E), ?_, fun x t => hh x t, ?_⟩
  · exact (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp h.isOpenEmbedding
  · ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact (h p).2
    · intro hy
      exact ⟨h.symm ⟨y, hy⟩, by simp⟩

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The punctured open unit ball of a real normed space of dimension at least two is
preconnected. -/
theorem isPreconnected_puncturedBall (hE : 1 < Module.rank ℝ E) :
    IsPreconnected {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1} := by
  have h1 : IsPreconnected ((sphere (0 : E) 1) ×ˢ (Ioo (0 : ℝ) 1)) :=
    (isConnected_sphere hE 0 zero_le_one).isPreconnected.prod isPreconnected_Ioo
  have h2 : {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1} = (fun p : E × ℝ => p.2 • p.1) ''
      ((sphere (0 : E) 1) ×ˢ (Ioo (0 : ℝ) 1)) := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_prod, mem_sphere_iff_norm, sub_zero, mem_Ioo,
      Prod.exists]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨‖x‖⁻¹ • x, ‖x‖, ⟨?_, h0, h1⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
      · rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    · rintro ⟨y, r, ⟨hy, hr0, hr1⟩, rfl⟩
      rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hr0.le]
      exact ⟨hr0, hr1⟩
  rw [h2]
  exact h1.image _ (by fun_prop)

/-- The exterior of the closed unit ball of a real normed space of dimension at least two is
preconnected. -/
theorem isPreconnected_exteriorBall (hE : 1 < Module.rank ℝ E) :
    IsPreconnected {x : E | 1 < ‖x‖} := by
  have h1 : IsPreconnected ((sphere (0 : E) 1) ×ˢ (Ioi (1 : ℝ))) :=
    (isConnected_sphere hE 0 zero_le_one).isPreconnected.prod isPreconnected_Ioi
  have h2 : {x : E | 1 < ‖x‖} = (fun p : E × ℝ => p.2 • p.1) ''
      ((sphere (0 : E) 1) ×ˢ (Ioi (1 : ℝ))) := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_prod, mem_sphere_iff_norm, sub_zero, mem_Ioi,
      Prod.exists]
    constructor
    · intro h1
      have h0 : 0 < ‖x‖ := zero_lt_one.trans h1
      refine ⟨‖x‖⁻¹ • x, ‖x‖, ⟨?_, h1⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
      · rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    · rintro ⟨y, r, ⟨hy, hr1⟩, rfl⟩
      rw [norm_smul, hy, mul_one, Real.norm_of_nonneg (zero_le_one.trans hr1.le)]
      exact hr1
  rw [h2]
  exact h1.image _ (by fun_prop)

/-- No compact set `g '' D` avoiding the origin of a real normed space of dimension at least two
is bounded by the unit sphere: if `D` is compact, `D = I ∪ ∂` with `I` preconnected and nonempty,
and `g : D → E` is continuous and injective with `g '' I` open and `g '' ∂` the unit sphere, then
the origin lies in the image of `g`. -/
theorem zero_mem_range_of_image_eq_sphere (hE : 1 < Module.rank ℝ E)
    {D : Type*} [TopologicalSpace D] [CompactSpace D] {I B : Set D} (hIB : I ∪ B = univ)
    (hI : IsPreconnected I) (hIne : I.Nonempty) {g : D → E} (hg : Continuous g)
    (hinj : Function.Injective g) (hopen : IsOpen (g '' I)) (hB : g '' B = sphere (0 : E) 1)
    (hdisj : Disjoint I B) : (0 : E) ∈ range g := by
  by_contra h0
  -- the image of `g` is compact
  have hK : IsCompact (range g) := isCompact_range hg
  have hrange : range g = g '' I ∪ sphere (0 : E) 1 := by
    rw [← hB, ← image_union, hIB, image_univ]
  -- `g '' I` avoids the sphere
  have hIS : Disjoint (g '' I) (sphere (0 : E) 1) := by
    rw [← hB]
    exact (disjoint_image_iff hinj).mpr hdisj
  have hU0 : ∀ y ∈ g '' I, 0 < ‖y‖ := by
    rintro y ⟨x, -, rfl⟩
    rw [norm_pos_iff]
    rintro h
    exact h0 ⟨x, h⟩
  have hUpre : IsPreconnected (g '' I) := hI.image g hg.continuousOn
  -- the two sides of the sphere
  have hV1 : IsOpen {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hV2 : IsOpen {x : E | 1 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hsub : g '' I ⊆ {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1} ∪ {x : E | 1 < ‖x‖} := by
    intro y hy
    have h1 : ‖y‖ ≠ 1 := fun h => hIS.le_bot ⟨hy, by simpa using h⟩
    rcases lt_or_gt_of_ne h1 with h | h
    · exact Or.inl ⟨hU0 y hy, h⟩
    · exact Or.inr h
  have hdis : Disjoint {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1} {x : E | 1 < ‖x‖} := by
    rw [Set.disjoint_left]
    rintro x ⟨-, h1⟩ h2
    exact lt_asymm h1 h2
  obtain ⟨y0, hy0⟩ := hIne.image g
  rcases hUpre.subset_or_subset hV1 hV2 hdis hsub with h | h
  · -- the inner side: the whole punctured ball lies in the compact image, which is absurd
    have key : {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1} ⊆ range g := by
      by_contra hne
      obtain ⟨z, hz, hzr⟩ := not_subset.mp hne
      have := isPreconnected_puncturedBall hE (g '' I) (range g)ᶜ hopen hK.isClosed.isOpen_compl
        (by
          intro x hx
          by_cases hxr : x ∈ range g
          · rw [hrange] at hxr
            rcases hxr with hxr | hxr
            · exact Or.inl hxr
            · exact absurd (mem_sphere_zero_iff_norm.mp hxr) hx.2.ne
          · exact Or.inr hxr)
        ⟨y0, h hy0, hy0⟩ ⟨z, hz, hzr⟩
      obtain ⟨w, -, hw1, hw2⟩ := this
      exact hw2 (image_subset_range g I hw1)
    -- a sequence in the punctured ball tending to `0`
    obtain ⟨e, he⟩ : ∃ e : E, e ≠ 0 := by
      have : Nontrivial E := by
        by_contra hnt
        rw [not_nontrivial_iff_subsingleton] at hnt
        have : Module.rank ℝ E = 0 := rank_subsingleton' ℝ E
        rw [this] at hE
        exact not_lt_of_gt hE zero_lt_one |>.elim
      exact exists_ne 0
    have hcl : (0 : E) ∈ closure (range g) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hepos : 0 < ‖e‖ := norm_pos_iff.mpr he
      set t : ℝ := min (ε / 2) (1 / 2) with ht
      have htpos : 0 < t := lt_min (by positivity) (by norm_num)
      refine ⟨(t * ‖e‖⁻¹) • e, key ⟨?_, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hepos.ne',
          mul_one]
        exact htpos
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hepos.ne',
          mul_one]
        exact (min_le_right _ _).trans_lt (by norm_num)
      · rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
          inv_mul_cancel₀ hepos.ne', mul_one]
        exact (min_le_left _ _).trans_lt (by linarith)
    rw [hK.isClosed.closure_eq] at hcl
    exact h0 hcl
  · -- the outer side: the whole exterior lies in the compact image, which is unbounded
    have key : {x : E | 1 < ‖x‖} ⊆ range g := by
      by_contra hne
      obtain ⟨z, hz, hzr⟩ := not_subset.mp hne
      have := isPreconnected_exteriorBall hE (g '' I) (range g)ᶜ hopen hK.isClosed.isOpen_compl
        (by
          intro x hx
          by_cases hxr : x ∈ range g
          · rw [hrange] at hxr
            rcases hxr with hxr | hxr
            · exact Or.inl hxr
            · exact absurd (mem_sphere_zero_iff_norm.mp hxr) (ne_of_gt hx)
          · exact Or.inr hxr)
        ⟨y0, h hy0, hy0⟩ ⟨z, hz, hzr⟩
      obtain ⟨w, -, hw1, hw2⟩ := this
      exact hw2 (image_subset_range g I hw1)
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨e, he⟩ : ∃ e : E, e ≠ 0 := by
      have : Nontrivial E := by
        by_contra hnt
        rw [not_nontrivial_iff_subsingleton] at hnt
        have : Module.rank ℝ E = 0 := rank_subsingleton' ℝ E
        rw [this] at hE
        exact not_lt_of_gt hE zero_lt_one |>.elim
      exact exists_ne 0
    have hepos : 0 < ‖e‖ := norm_pos_iff.mpr he
    set t : ℝ := max R 1 + 1 with ht
    have htpos : 0 < t := by have := le_max_right R 1; linarith
    have hmem : (t * ‖e‖⁻¹) • e ∈ {x : E | 1 < ‖x‖} := by
      show 1 < ‖(t * ‖e‖⁻¹) • e‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hepos.ne',
        mul_one]
      have := le_max_right R 1
      linarith
    have := hR _ (key hmem)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hepos.ne',
      mul_one] at this
    have := le_max_left R 1
    linarith

end

/-- The open unit ball of a real normed space is preconnected as a subset of the closed unit
ball. -/
theorem isPreconnected_setOf_norm_lt_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsPreconnected {x : closedBall (0 : E) 1 | ‖(x : E)‖ < 1} := by
  have h1 : IsPreconnected (ball (0 : E) 1) := (convex_ball _ _).isPreconnected
  have h2 : (Subtype.val '' {x : closedBall (0 : E) 1 | ‖(x : E)‖ < 1}) = ball (0 : E) 1 := by
    ext y
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_closedBall, dist_zero_right,
      exists_and_left, exists_prop, exists_eq_right_right, mem_ball]
    exact ⟨fun h => h.1, fun h => ⟨h, h.le⟩⟩
  exact (IsInducing.subtypeVal.isPreconnected_image).mp (h2 ▸ h1)

/-- A non-empty open subset of a product `X × ℚ` is not preconnected: it contains two points
with distinct rational coordinates. -/
theorem not_isPreconnected_of_isOpen_prod_rat {X : Type*} [TopologicalSpace X] {U : Set (X × ℚ)}
    (hU : IsOpen U) (hne : U.Nonempty) : ¬ IsPreconnected U := by
  intro hpre
  obtain ⟨⟨p, q⟩, hpq⟩ := hne
  obtain ⟨u, v, -, hv, hpu, hqv, huv⟩ := isOpen_prod_iff.mp hU p q hpq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hv q hqv
  obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn hε
  have hr0' : 0 < r := by exact_mod_cast hr0
  have hmem : q + r ∈ v := by
    apply hball
    rw [mem_ball, Rat.dist_eq]
    have : ((q + r : ℚ) : ℝ) - q = r := by push_cast; ring
    rw [this, abs_of_pos hr0]
    exact hrε
  have h1 : q ∈ Prod.snd '' U := ⟨(p, q), hpq, rfl⟩
  have h2 : q + r ∈ Prod.snd '' U := ⟨(p, q + r), huv ⟨hpu, hmem⟩, rfl⟩
  have h3 := (hpre.image Prod.snd continuous_snd.continuousOn).subsingleton h1 h2
  have : r = 0 := by linarith
  exact hr0'.ne' this

end RoundSphere

end Manifold3
