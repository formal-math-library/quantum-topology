import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.UnitInterval

/-!
# Disc and arc neighbourhoods

Tests about surfaces and about products of a surface with the circle need to know that every
point of a concrete space (a torus, an annulus, an open subset of these) has a neighbourhood that
is a closed disc.  This file provides that, over Mathlib alone.

* `Manifold3.nonempty_homeomorph_closedBall_of_convex`: a closed bounded convex set with
  nonempty interior is homeomorphic to the closed unit ball.
* `Manifold3.HasArcNhds X`, `Manifold3.HasDiscNhds F`: every point has a neighbourhood that is an
  embedded closed arc, respectively an embedded closed disc.
* `Manifold3.HasArcNhds.prod`: the product of two spaces with arc neighbourhoods has disc
  neighbourhoods; `Manifold3.HasDiscNhds.of_isOpen`: so does an open subset of a space with disc
  neighbourhoods.
* `Manifold3.HasDiscNhds.locallyConnectedSpace`: a space with disc neighbourhoods is locally
  connected.
* The circle and the intervals of the real line with more than one point have arc
  neighbourhoods, hence the torus `S¹ × S¹` and the annuli `S¹ × J` have disc neighbourhoods.
-/

open Topology Set Metric

namespace Manifold3

/-- A closed bounded convex subset with nonempty interior of a real normed space is homeomorphic
to the closed unit ball. -/
theorem nonempty_homeomorph_closedBall_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hc : Convex ℝ s) (hcl : IsClosed s)
    (hb : Bornology.IsBounded s) (hi : (interior s).Nonempty) :
    Nonempty (s ≃ₜ closedBall (0 : E) 1) := by
  obtain ⟨e, -, h, -⟩ := exists_homeomorph_image_eq hc hi (NormedSpace.isVonNBounded_iff ℝ |>.mpr hb)
    (convex_closedBall (0 : E) 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
    (NormedSpace.isVonNBounded_iff ℝ |>.mpr isBounded_closedBall)
  rw [hcl.closure_eq, isClosed_closedBall.closure_eq] at h
  exact ⟨(e.image s).trans (Homeomorph.setCongr h)⟩

/-- The closed unit square is homeomorphic to the closed unit disc. -/
theorem nonempty_homeomorph_Icc_prod_Icc_closedBall :
    Nonempty (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ≃ₜ closedBall (0 : ℂ) 1) := by
  have hc : Convex ℝ (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  have hcl : IsClosed (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) := isClosed_Icc.reProdIm isClosed_Icc
  have hb : Bornology.IsBounded (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :=
    (isBounded_Icc 0 1).reProdIm (isBounded_Icc 0 1)
  have hi : (interior (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1)).Nonempty := by
    rw [Complex.interior_reProdIm, interior_Icc]
    exact ⟨⟨1 / 2, 1 / 2⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨e⟩ := nonempty_homeomorph_closedBall_of_convex hc hcl hb hi
  have e1 : (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) ≃ₜ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    (Complex.equivRealProdCLM.toHomeomorph.image _).trans (Homeomorph.setCongr (by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hp
        refine ⟨Complex.equivRealProdCLM.symm p, ?_, by simp⟩
        rw [Complex.mem_reProdIm]
        exact ⟨by simpa using hp.1, by simpa using hp.2⟩))
  exact ⟨(Homeomorph.Set.prod _ _).symm.trans (e1.symm.trans e)⟩

/-- Every point of the space `X` has a neighbourhood that is an embedded closed arc: the space is
a `1`-manifold, possibly with boundary (nothing is assumed of its global topology). -/
def HasArcNhds (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ γ : Icc (0 : ℝ) 1 → X, IsEmbedding γ ∧ range γ ∈ 𝓝 x

/-- Every point of the space `F` has a neighbourhood that is an embedded closed disc: the space
is a surface, possibly with boundary (nothing is assumed of its global topology). -/
def HasDiscNhds (F : Type*) [TopologicalSpace F] : Prop :=
  ∀ x : F, ∃ g : closedBall (0 : ℂ) 1 → F, IsEmbedding g ∧ range g ∈ 𝓝 x

variable {X Y F F' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
  [TopologicalSpace F']

/-- The product of two spaces with arc neighbourhoods has disc neighbourhoods: the product of
two `1`-manifolds is a surface. -/
theorem HasArcNhds.prod (hX : HasArcNhds X) (hY : HasArcNhds Y) : HasDiscNhds (X × Y) := by
  rintro ⟨x, y⟩
  obtain ⟨γ, hγ, hγx⟩ := hX x
  obtain ⟨δ, hδ, hδy⟩ := hY y
  obtain ⟨e⟩ := nonempty_homeomorph_Icc_prod_Icc_closedBall
  refine ⟨Prod.map γ δ ∘ e.symm, (hγ.prodMap hδ).comp e.symm.isEmbedding, ?_⟩
  rw [range_comp, EquivLike.range_eq_univ, image_univ, range_prodMap]
  exact prod_mem_nhds hγx hδy

/-- A space homeomorphic to one with disc neighbourhoods has disc neighbourhoods. -/
theorem HasDiscNhds.homeomorph (hF : HasDiscNhds F) (e : F ≃ₜ F') : HasDiscNhds F' := by
  intro x
  obtain ⟨g, hg, hgx⟩ := hF (e.symm x)
  refine ⟨e ∘ g, e.isEmbedding.comp hg, ?_⟩
  rw [range_comp]
  have := e.symm.continuous.continuousAt.preimage_mem_nhds hgx
  rwa [← e.image_eq_preimage_symm] at this

/-- A space homeomorphic to one with arc neighbourhoods has arc neighbourhoods. -/
theorem HasArcNhds.homeomorph (hX : HasArcNhds X) (e : X ≃ₜ Y) : HasArcNhds Y := by
  intro x
  obtain ⟨g, hg, hgx⟩ := hX (e.symm x)
  refine ⟨e ∘ g, e.isEmbedding.comp hg, ?_⟩
  rw [range_comp]
  have := e.symm.continuous.continuousAt.preimage_mem_nhds hgx
  rwa [← e.image_eq_preimage_symm] at this

/-- The circle has arc neighbourhoods: around `exp t` take the image of `[t - 1, t + 1]`. -/
theorem hasArcNhds_circle : HasArcNhds Circle := by
  intro x
  set t : ℝ := Complex.arg x with ht
  have hx : Circle.exp t = x := Circle.exp_arg x
  let γ : Icc (0 : ℝ) 1 → Circle := fun s => Circle.exp (t - 1 + 2 * s)
  have hγc : Continuous γ :=
    Circle.exp.continuous.comp (by fun_prop)
  have hγi : Function.Injective γ := by
    intro a b hab
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hab
    have h1 : (2 : ℝ) * (a - b) = m * (2 * Real.pi) := by linarith
    have ha := a.2
    have hb := b.2
    have h2 : |(m : ℝ) * (2 * Real.pi)| ≤ 2 := by
      rw [← h1, abs_le]
      constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
    have h3 : m = 0 := by
      by_contra hne
      have h4 : (1 : ℝ) ≤ |(m : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hne
      have h5 : |(m : ℝ) * (2 * Real.pi)| = |(m : ℝ)| * (2 * Real.pi) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have h6 := Real.two_le_pi
      nlinarith
    rw [h3] at h1
    apply Subtype.ext
    simp only [Int.cast_zero, zero_mul] at h1
    linarith
  refine ⟨γ, (hγc.isClosedEmbedding hγi).isEmbedding, ?_⟩
  have hopen : IsOpen (Circle.exp '' Ioo (t - 1) (t + 1)) :=
    isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨t, ⟨by linarith, by linarith⟩, hx⟩) ?_
  rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
  exact ⟨⟨(u - t + 1) / 2, by constructor <;> linarith⟩, by simp only [γ]; congr 1; ring⟩

/-- An interval of the real line with more than one point has arc neighbourhoods (it is a
`1`-manifold, with boundary if it contains an end point). -/
theorem hasArcNhds_of_ordConnected {s : Set ℝ} (hs : s.OrdConnected)
    (h : ∀ x ∈ s, ∃ y ∈ s, y ≠ x) : HasArcNhds s := by
  rintro ⟨x, hx⟩
  -- a point `a ≤ x` of `s`, equal to `x` only if `x` is the least point of `s`
  obtain ⟨a, ha, hax, ha'⟩ : ∃ a ∈ s, a ≤ x ∧ (a < x ∨ ∀ y ∈ s, x ≤ y) := by
    by_cases hex : ∃ a ∈ s, a < x
    · obtain ⟨a, ha, hax⟩ := hex
      exact ⟨a, ha, hax.le, Or.inl hax⟩
    · exact ⟨x, hx, le_rfl, Or.inr fun y hy => not_lt.mp fun hyx => hex ⟨y, hy, hyx⟩⟩
  -- a point `b ≥ x` of `s`, equal to `x` only if `x` is the greatest point of `s`
  obtain ⟨b, hb, hxb, hb'⟩ : ∃ b ∈ s, x ≤ b ∧ (x < b ∨ ∀ y ∈ s, y ≤ x) := by
    by_cases hex : ∃ b ∈ s, x < b
    · obtain ⟨b, hb, hxb⟩ := hex
      exact ⟨b, hb, hxb.le, Or.inl hxb⟩
    · exact ⟨x, hx, le_rfl, Or.inr fun y hy => not_lt.mp fun hyx => hex ⟨y, hy, hyx⟩⟩
  have hab : a < b := by
    obtain ⟨y, hy, hyx⟩ := h x hx
    rcases ha' with ha' | ha'
    · exact lt_of_lt_of_le ha' hxb
    · rcases hb' with hb' | hb'
      · exact lt_of_le_of_lt hax hb'
      · exact absurd (le_antisymm (hb' y hy) (ha' y hy)) hyx
  have hsub : Icc a b ⊆ s := hs.out ha hb
  refine ⟨Set.inclusion hsub ∘ (iccHomeoI a b hab).symm,
    (IsEmbedding.inclusion hsub).comp (iccHomeoI a b hab).symm.isEmbedding, ?_⟩
  rw [range_comp, EquivLike.range_eq_univ, image_univ, range_inclusion, mem_nhds_subtype]
  refine ⟨Ioo (if a < x then a else x - 1) (if x < b then b else x + 1),
    isOpen_Ioo.mem_nhds ⟨by split_ifs <;> linarith, by split_ifs <;> linarith⟩, ?_⟩
  rintro ⟨y, hy⟩ ⟨hy1, hy2⟩
  constructor
  · rcases ha' with ha' | ha'
    · rw [if_pos ha'] at hy1
      exact hy1.le
    · exact hax.trans (ha' y hy)
  · rcases hb' with hb' | hb'
    · rw [if_pos hb'] at hy2
      exact hy2.le
    · exact (hb' y hy).trans hxb

/-- A neighbourhood of a point that is an embedded closed disc contains arbitrarily small
neighbourhoods of that point that are embedded closed discs. -/
theorem exists_isEmbedding_closedBall_subset {x : F} {g : closedBall (0 : ℂ) 1 → F}
    (hg : IsEmbedding g) (hgx : range g ∈ 𝓝 x) {U : Set F} (hU : U ∈ 𝓝 x) :
    ∃ g' : closedBall (0 : ℂ) 1 → F, IsEmbedding g' ∧ range g' ∈ 𝓝 x ∧ range g' ⊆ U := by
  obtain ⟨z, rfl⟩ : x ∈ range g := mem_of_mem_nhds hgx
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hg.continuous.continuousAt.preimage_mem_nhds hU)
  set K : Set ℂ := closedBall (z : ℂ) (ε / 2) ∩ closedBall 0 1 with hK
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
  have hKi : (interior K).Nonempty := by
    set δ : ℝ := min (1 / 2) (ε / 4) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ2 : δ ≤ ε / 4 := min_le_right _ _
    refine ⟨(1 - δ) • (z : ℂ), interior_maximal ?_ (isOpen_ball.inter isOpen_ball)
      (⟨?_, ?_⟩ : (1 - δ) • (z : ℂ) ∈ ball (z : ℂ) (ε / 2) ∩ ball 0 1)⟩
    · exact inter_subset_inter ball_subset_closedBall ball_subset_closedBall
    · rw [mem_ball, dist_eq_norm]
      have : (1 - δ) • (z : ℂ) - z = (-δ) • (z : ℂ) := by
        rw [sub_smul, one_smul, neg_smul]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0]
      nlinarith [norm_nonneg (z : ℂ)]
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      nlinarith [norm_nonneg (z : ℂ)]
  obtain ⟨k⟩ := nonempty_homeomorph_closedBall_of_convex
    ((convex_closedBall (z : ℂ) (ε / 2)).inter (convex_closedBall 0 1))
    (isClosed_closedBall.inter isClosed_closedBall)
    (isBounded_closedBall.subset inter_subset_right) hKi
  have hι : IsEmbedding (Set.inclusion (inter_subset_right : K ⊆ closedBall 0 1)) :=
    IsEmbedding.inclusion _
  have hrange : range (g ∘ Set.inclusion (inter_subset_right : K ⊆ closedBall 0 1) ∘ k.symm)
      = g '' closedBall z (ε / 2) := by
    rw [range_comp, range_comp, EquivLike.range_eq_univ, image_univ, range_inclusion]
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_closedBall, Subtype.dist_eq]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, mem_closedBall.mp w.2⟩
  refine ⟨g ∘ Set.inclusion (inter_subset_right : K ⊆ closedBall 0 1) ∘ k.symm,
    hg.comp (hι.comp k.symm.isEmbedding), ?_, ?_⟩
  · rw [hrange, ← hg.map_nhds_of_mem z hgx]
    exact Filter.image_mem_map (closedBall_mem_nhds z (by linarith))
  · rw [hrange]
    rintro _ ⟨w, hw, rfl⟩
    exact hεU (lt_of_le_of_lt (mem_closedBall.mp hw) (by linarith))

/-- An open subset of a space with disc neighbourhoods has disc neighbourhoods. -/
theorem HasDiscNhds.of_isOpen (hF : HasDiscNhds F) {U : Set F} (hU : IsOpen U) :
    HasDiscNhds U := by
  rintro ⟨x, hx⟩
  obtain ⟨g, hg, hgx⟩ := hF x
  obtain ⟨g', hg', hg'x, hsub⟩ := exists_isEmbedding_closedBall_subset hg hgx (hU.mem_nhds hx)
  refine ⟨Set.codRestrict g' U fun w => hsub ⟨w, rfl⟩, hg'.codRestrict U _, ?_⟩
  refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hg'x) ?_
  rintro ⟨y, hy⟩ ⟨w, hw⟩
  exact ⟨w, Subtype.ext hw⟩

/-- A space in which every point has a closed disc neighbourhood is locally connected. -/
theorem HasDiscNhds.locallyConnectedSpace (hF : HasDiscNhds F) : LocallyConnectedSpace F := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨g, hg, hgx⟩ := hF x
  obtain ⟨z₀, rfl⟩ := mem_of_mem_nhds hgx
  have h1 : g ⁻¹' U ∈ 𝓝 z₀ := hg.continuous.continuousAt.preimage_mem_nhds hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h1
  have hpre : IsPreconnected (ball z₀ ε) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have h2 : Subtype.val '' ball z₀ ε = ball (z₀ : ℂ) ε ∩ closedBall (0 : ℂ) 1 := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, z.2⟩
      · rintro ⟨h3, h4⟩
        exact ⟨⟨w, h4⟩, h3, rfl⟩
    rw [h2]
    exact ((convex_ball _ _).inter (convex_closedBall _ _)).isPreconnected
  refine ⟨g '' ball z₀ ε, ?_, hpre.image g hg.continuous.continuousOn, ?_⟩
  · have h2 : ball z₀ ε ∈ 𝓝 z₀ := ball_mem_nhds z₀ hε
    rw [hg.nhds_eq_comap] at h2
    obtain ⟨O, hO, hOs⟩ := h2
    refine Filter.mem_of_superset (Filter.inter_mem hO hgx) ?_
    rintro y ⟨hyO, ⟨z, rfl⟩⟩
    exact ⟨z, hOs hyO, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hball hz

/-- The closed unit disc has disc neighbourhoods. -/
theorem hasDiscNhds_closedBall : HasDiscNhds (closedBall (0 : ℂ) 1) := fun _ =>
  ⟨id, IsEmbedding.id, by simp⟩

/-- The torus `S¹ × S¹` has disc neighbourhoods. -/
theorem hasDiscNhds_circle_prod_circle : HasDiscNhds (Circle × Circle) :=
  hasArcNhds_circle.prod hasArcNhds_circle

/-- The annulus `S¹ × J`, for an interval `J` of the real line with more than one point, has
disc neighbourhoods (half discs at the boundary, if `J` contains an end point). -/
theorem hasDiscNhds_circle_prod_of_ordConnected {s : Set ℝ} (hs : s.OrdConnected)
    (h : ∀ x ∈ s, ∃ y ∈ s, y ≠ x) : HasDiscNhds (Circle × s) :=
  hasArcNhds_circle.prod (hasArcNhds_of_ordConnected hs h)

end Manifold3
