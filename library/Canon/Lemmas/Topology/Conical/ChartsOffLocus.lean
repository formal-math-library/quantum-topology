/-
Embeddings of basics that miss the cone-locus, judged by the charts of the link alone.
-/
import Canon.Lemmas.Topology.Conical.AtlasOfBasics
import Canon.Lemmas.Topology.Conical.GlobalChart
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Embeddings that miss the cone-locus

Let `f : ℝⁱ × C(Y) → ℝʲ × C(Z)` be an open embedding of basics which misses the cone-locus. It is
conically smooth if it belongs to the atlas of the complement `ℝʲ × (0, ∞) × Z`. Ayala, Francis and
Tanaka (p. 7) write this only for the composites of `f` with the charts of `Y`, which leave out the
cone-locus of the source: if `Y` is empty, nothing is asked of `f`. Taken by the letter this does
not define conically smooth structures: on the half-line `[0, ∞)` the smooth structure of `(0, ∞)`
would have nothing to do with the charts at `0`.

## Main definitions

* `Topology.IsTransitionByLinkCharts Y Z f`, `Topology.IsAtlasByLinkCharts X A`: the conditions
  `IsConicallySmoothTransition` and `IsAtlasOfBasics` by the letter.

## Main results

* `Topology.IsConicallySmoothTransition.byLinkCharts`: they are weaker.
* `Topology.exists_maximal_isAtlasByLinkCharts`: on the cone of a finite set some maximal collection
  that satisfies them is not the set of charts of a conically smooth structure.

## See more

* D. Ayala, J. Francis, H. L. Tanaka, *Factorization homology of stratified spaces*, section 1.1
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

/-- The condition `IsConicallySmoothTransition` on an open embedding `f` of basics by the letter:
even if `f` misses the cone-locus, only its composites with the charts of the link have to belong to
the atlas of the complement of the cone-locus. -/
def IsTransitionByLinkCharts {i j : ℕ} (Y Z : ConicallySmoothStratifiedSpace)
    (f : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier →
      EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier) : Prop :=
  (∀ ψ ∈ Y.charts, ∀ (k : ℕ) (l : EuclideanSpace ℝ (Fin k) ≃L[ℝ]
      EuclideanSpace ℝ (Fin i) × ℝ × EuclideanSpace ℝ (Fin ψ.dim)),
    IsChartOffLocus ⟨ψ.link, ψ.str⟩ Z fun z => f (ψ.coneChart _ (l z.1, z.2))) ∧
  ((∃ x, (f x).2 = OpenCone.apex) →
    (∀ k, HasConicalDerivatives k (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin j)) univ f) ∧
    ∀ h, Function.LeftInverse h f → ∀ k, HasConicalDerivatives k (EuclideanSpace ℝ (Fin j))
      (EuclideanSpace ℝ (Fin i)) (range f) h)

/-- The conditions `IsAtlasOfBasics` on a collection of basics with these transition maps. -/
def IsAtlasByLinkCharts (X : StratifiedSpace.{0})
    (A : Set (BasicChart ConicallySmoothStructure X)) : Prop :=
  (∀ φ ∈ A, CompactSpace φ.link.carrier ∧ (∃ c : LTSeries X.poset, c.length = φ.str.1) ∧
    IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link) X.strat φ.map) ∧
  TopologicalSpace.IsTopologicalBasis ((fun φ => range φ.map) '' A) ∧
  ∀ φ ∈ A, ∀ ψ ∈ A, ∀ f, ψ.map ∘ f = φ.map →
    IsTransitionByLinkCharts ⟨φ.link, φ.str⟩ ⟨ψ.link, ψ.str⟩ f

/-- The composites of a member of the atlas of the complement of the cone-locus with the charts of
its link are members. -/
theorem IsChartOffLocus.comp_coneChart {m j : ℕ} {W Z : ConicallySmoothStratifiedSpace}
    [CompactSpace W.carrier] {τ : EuclideanSpace ℝ (Fin m) × OpenCone W.carrier →
      EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier} (h : IsChartOffLocus W Z τ)
    {ψ : BasicChart ConicallySmoothStructure W.toStratifiedSpace} (hψ : ψ ∈ W.charts) {k : ℕ}
    (l : EuclideanSpace ℝ (Fin k) ≃L[ℝ]
      EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) :
    IsChartOffLocus ⟨ψ.link, ψ.str⟩ Z fun z => τ (ψ.coneChart _ (l z.1, z.2)) := by
  obtain ⟨T, e, he, τ', hτ, hτ'⟩ := h
  obtain ⟨hσ, hσs⟩ := W.str.isSmoothOpenEmbedding_coneChart_comp hψ l
  exact ⟨T, e, he, _, fun z => hτ _, T.str.comp_mem_charts hτ' k ψ.str (W.str.compactSpace_link hψ)
    ((W.str.rank_lt_of_mem hψ).trans (T.str.rank_lt_of_mem hτ')) _
    ((T.str.isStratifiedOpenEmbedding_map hτ').comp hσs) hσ⟩

/-- Conically smooth transition maps satisfy the condition by the letter. -/
theorem IsConicallySmoothTransition.byLinkCharts {i j : ℕ} {Y Z : ConicallySmoothStratifiedSpace}
    [CompactSpace Y.carrier] {f : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier →
      EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier} (h : IsConicallySmoothTransition Y Z f) :
    IsTransitionByLinkCharts Y Z f := by
  refine ⟨fun ψ hψ k l => ?_, fun hl => (h.2 hl).2⟩
  by_cases hl : ∃ x, (f x).2 = OpenCone.apex
  · exact (h.2 hl).1 ψ hψ k l
  · exact (h.1 fun x hx => hl ⟨x, hx⟩).comp_coneChart hψ l

/-- A collection of basics that forms a basis of the topology, with a condition on its members and
one on pairs of them, lies in a maximal collection of this kind. -/
theorem exists_maximal_basics {X : StratifiedSpace.{0}}
    {P : BasicChart ConicallySmoothStructure X → Prop}
    {T : BasicChart ConicallySmoothStructure X → BasicChart ConicallySmoothStructure X → Prop}
    (hP : ∀ φ, P φ → IsOpen (range φ.map)) {A₀ : Set (BasicChart ConicallySmoothStructure X)}
    (h₀ : (∀ φ ∈ A₀, P φ) ∧ TopologicalSpace.IsTopologicalBasis ((fun φ => range φ.map) '' A₀) ∧
      ∀ φ ∈ A₀, ∀ ψ ∈ A₀, T φ ψ) :
    ∃ A, A₀ ⊆ A ∧ Maximal (fun A => (∀ φ ∈ A, P φ) ∧
      TopologicalSpace.IsTopologicalBasis ((fun φ => range φ.map) '' A) ∧
      ∀ φ ∈ A, ∀ ψ ∈ A, T φ ψ) A := by
  refine zorn_subset_nonempty {A | (∀ φ ∈ A, P φ) ∧
    TopologicalSpace.IsTopologicalBasis ((fun φ => range φ.map) '' A) ∧ ∀ φ ∈ A, ∀ ψ ∈ A, T φ ψ}
    (fun c h hc hne => ⟨⋃₀ c, ⟨fun φ ⟨A, hA, hφ⟩ => (h hA).1 φ hφ,
      TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hx hu => ?_,
      fun φ ⟨A, hA, hφ⟩ ψ ⟨B, hB, hψ⟩ => ?_⟩, fun _ => subset_sUnion_of_mem⟩) _ h₀
  · rintro _ ⟨φ, ⟨A, hA, hφ⟩, rfl⟩
    exact hP φ ((h hA).1 φ hφ)
  · obtain ⟨A, hA⟩ := hne
    obtain ⟨_, ⟨φ, hφ, rfl⟩, hxφ, hφu⟩ := (h hA).2.1.exists_subset_of_mem_open hx hu
    exact ⟨_, ⟨φ, ⟨A, hA, hφ⟩, rfl⟩, hxφ, hφu⟩
  · rcases hc.total hA hB with hAB | hBA
    · exact (h hB).2.2 φ (hAB hφ) ψ hψ
    · exact (h hA).2.2 φ hφ ψ (hBA hψ)

namespace Conical

section Bend

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- The homeomorphism of a cone that squares the radii above `1`. -/
def bend : OpenCone X ≃ₜ OpenCone X where
  toFun c := OpenCone.scale (max 1 (OpenCone.radius c)) c
  invFun c := OpenCone.scale (max 1 (NNReal.sqrt (OpenCone.radius c)))⁻¹ c
  left_inv c := by
    beta_reduce
    rw [OpenCone.radius_scale, OpenCone.scale_scale]
    suffices (max 1 (NNReal.sqrt (max 1 (OpenCone.radius c) * OpenCone.radius c)))⁻¹ *
        max 1 (OpenCone.radius c) = 1 by rw [this, OpenCone.scale_one]
    rcases le_total (OpenCone.radius c) 1 with h | h
    · rw [max_eq_left h, one_mul, max_eq_left (NNReal.sqrt_le_one.2 h), inv_one, one_mul]
    · rw [max_eq_right h, NNReal.sqrt_mul_self, max_eq_right h,
        inv_mul_cancel₀ (one_pos.trans_le h).ne']
  right_inv c := by
    beta_reduce
    rw [OpenCone.radius_scale, OpenCone.scale_scale]
    suffices max 1 ((max 1 (NNReal.sqrt (OpenCone.radius c)))⁻¹ * OpenCone.radius c) *
        (max 1 (NNReal.sqrt (OpenCone.radius c)))⁻¹ = 1 by rw [this, OpenCone.scale_one]
    rcases le_total (OpenCone.radius c) 1 with h | h
    · rw [max_eq_left (NNReal.sqrt_le_one.2 h), inv_one, one_mul, max_eq_left h, one_mul]
    · have h' : 1 ≤ NNReal.sqrt (OpenCone.radius c) := NNReal.one_le_sqrt.2 h
      have h0 := (one_pos.trans_le h').ne'
      rw [max_eq_right h']
      nth_rw 2 [← NNReal.mul_self_sqrt (OpenCone.radius c)]
      rw [inv_mul_cancel_left₀ h0, max_eq_right h', mul_inv_cancel₀ h0]
  continuous_toFun := continuous_scale₂.comp
    ((continuous_const.max OpenCone.continuous_radius).prodMk continuous_id)
  continuous_invFun := continuous_scale₂.comp
    (((continuous_const.max (NNReal.continuous_sqrt.comp OpenCone.continuous_radius)).inv₀
      fun c => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').prodMk continuous_id)

theorem bend_eq_apex_iff {c : OpenCone X} : bend c = OpenCone.apex ↔ c = OpenCone.apex :=
  OpenCone.scale_eq_apex_iff (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

end Bend

variable {K : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]

/-- This homeomorphism keeps the strata. -/
theorem openConeStrat_bend (c : OpenCone K) :
    (finiteStratifiedSpace K).openConeStrat (bend c) =
      (finiteStratifiedSpace K).openConeStrat c := by
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, k, ht, rfl⟩
  · rw [bend_eq_apex_iff.2 rfl]
  · change (if max 1 (OpenCone.radius (OpenCone.mk t k)) * t = 0 then _ else _) =
      if t = 0 then _ else _
    rw [if_neg (mul_ne_zero (one_pos.trans_le (le_max_left _ _)).ne' ht.ne'), if_neg ht.ne']

theorem isStratifiedOpenEmbedding_bend :
    IsStratifiedOpenEmbedding (finiteStratifiedSpace K).openCone.strat
      (finiteStratifiedSpace K).openCone.strat (bend : OpenCone K → OpenCone K) :=
  ⟨bend.isOpenEmbedding, ⟨⟨_, bend.continuous⟩, ContinuousMap.id _, openConeStrat_bend⟩, rfl,
    Function.injective_id.injOn⟩

/-- The charts of the cone that go through the cone point, and the bent charts off it. -/
def bentCharts (K : Type) [TopologicalSpace K] [DiscreteTopology K] [Finite K] :
    Set (BasicChart ConicallySmoothStructure (coneFiniteSet K).toStratifiedSpace) :=
  {φ | φ ∈ (coneFiniteSet K).charts ∧ ∀ z, φ.map z = OpenCone.apex ↔ z.2 = OpenCone.apex} ∪
    {φ' | ∃ φ ∈ (coneFiniteSet K).charts, IsEmpty φ.link.carrier ∧
      (∀ z, φ.map z ≠ OpenCone.apex) ∧ φ' = ⟨φ.dim, φ.link, φ.str, fun z => bend (φ.map z)⟩}

theorem isAtlasByLinkCharts_bentCharts :
    IsAtlasByLinkCharts (coneFiniteSet K).toStratifiedSpace (bentCharts K) := by
  have h := (isConicallySmoothAtlas_iff.1
    (coneFiniteSet K).str.isConicallySmoothAtlas_charts).2.1
  refine ⟨?_, ?_, ?_⟩
  · rintro _ (⟨hφ, -⟩ | ⟨φ, hφ, -, -, rfl⟩)
    · exact h.1 _ hφ
    · exact ⟨(h.1 φ hφ).1, (h.1 φ hφ).2.1, isStratifiedOpenEmbedding_bend.comp (h.1 φ hφ).2.2⟩
  · have hS {φ : BasicChart (ConicalLevel.upTo 2).Str (finiteStratifiedSpace K).openCone}
        (hφ : φ ∈ coneCharts K) : BasicChart.mapStr (fun _ => ConicalLevel.toStructure 2) φ ∈
          (coneFiniteSet K).charts :=
      mem_image_of_mem _ ((exists_coneFiniteSet K).choose_spec hφ)
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hx hu => ?_
    · rintro _ ⟨_, ⟨hφ, -⟩ | ⟨φ, hφ, -, -, rfl⟩, rfl⟩
      · exact (h.1 _ hφ).2.2.1.isOpen_range
      · exact (bend.isOpenEmbedding.comp (h.1 _ hφ).2.2.1).isOpen_range
    · have hleg (k : K) (c r z) : (legChart k c r).map z ≠ OpenCone.apex := fun hz =>
        (Real.toNNReal_pos.2 (Real.exp_pos _)).ne' (congrArg OpenCone.radius hz)
      have hball {ε : ℝ} (hε : 0 < ε) (z) :
          (coneBallChart K ε).map z = OpenCone.apex ↔ z.2 = OpenCone.apex :=
        OpenCone.scale_eq_apex_iff (Real.toNNReal_pos.2 (by positivity)).ne'
      by_cases hx0 : x = (OpenCone.apex : OpenCone K)
      · obtain ⟨_, ⟨φ, hφ, rfl⟩, ⟨y, hy⟩, hφu⟩ :=
          isPreAtlas_coneCharts.isTopologicalBasis.exists_subset_of_mem_open hx hu
        obtain ⟨ε, hε, rfl⟩ | ⟨k, c, r, hr, rfl⟩ := id hφ
        · exact ⟨_, ⟨_, Or.inl ⟨hS hφ, hball hε⟩, rfl⟩, ⟨y, hy⟩, hφu⟩
        · exact absurd (hy.trans hx0) (hleg k c r y)
      · obtain ⟨_, ⟨φ, hφ, rfl⟩, ⟨y, hy⟩, hφu⟩ :=
          isPreAtlas_coneCharts.isTopologicalBasis.exists_subset_of_mem_open
            (a := (bend.symm x : OpenCone K)) (u := bend ⁻¹' (u ∩ {OpenCone.apex}ᶜ))
            (mem_preimage.2 ((bend.apply_symm_apply x).symm ▸ ⟨hx, hx0⟩))
            ((hu.inter isOpen_compl_singleton).preimage bend.continuous)
        obtain ⟨ε, hε, rfl⟩ | ⟨k, c, r, hr, rfl⟩ := id hφ
        · refine absurd (bend_eq_apex_iff.2 ((hball hε (0, OpenCone.apex)).2 rfl)) ?_
          exact (hφu (mem_range_self _)).2
        · refine ⟨_, ⟨_, Or.inr ⟨_, hS hφ, inferInstanceAs (IsEmpty PEmpty), hleg k c r, rfl⟩, rfl⟩,
            ⟨y, ?_⟩, ?_⟩
          · exact (congrArg bend hy).trans (bend.apply_symm_apply x)
          · rintro _ ⟨z, rfl⟩
            exact (hφu (mem_range_self z)).1
  · rintro φ (⟨hφ, hφa⟩ | ⟨φ, hφ, hφe, hφa, rfl⟩) ψ (⟨hψ, hψa⟩ | ⟨ψ, hψ, hψe, hψa, rfl⟩) f hf
    · have := (h.1 φ hφ).1
      exact (h.2.2 φ hφ ψ hψ f hf).byLinkCharts
    · have e := congrFun hf (0, OpenCone.apex)
      exact absurd (bend_eq_apex_iff.1 (e.trans ((hφa _).2 rfl))) (hψa _)
    · refine ⟨fun χ hχ => ?_, fun ⟨x, hx⟩ => ?_⟩
      · rw [show (⟨φ.link, φ.str⟩ : ConicallySmoothStratifiedSpace).charts = ∅ from
          φ.str.charts_eq_empty] at hχ
        exact hχ.elim
      · exact absurd (bend_eq_apex_iff.1 ((congrFun hf x).symm.trans ((hψa _).2 hx))) (hφa x)
    · have := (h.1 φ hφ).1
      exact (h.2.2 φ hφ ψ hψ f (funext fun z => bend.injective (congrFun hf z))).byLinkCharts

end Conical

open Conical ConicalLevel

/-- **The charts of the links alone do not define conically smooth structures.** On the cone of a
non-empty finite set, for one point the half-line `[0, ∞)`, there is a collection of basics which is
maximal with the conditions by the letter, but is not the set of charts of any conically smooth
structure: off the cone point the charts are bent. -/
theorem exists_maximal_isAtlasByLinkCharts (K : Type) [TopologicalSpace K] [DiscreteTopology K]
    [Finite K] [Nonempty K] :
    ∃ A, Maximal (IsAtlasByLinkCharts (coneFiniteSet K).toStratifiedSpace) A ∧
      ∀ a : ConicallySmoothStructure (coneFiniteSet K).toStratifiedSpace, a.charts ≠ A := by
  obtain ⟨A, hA, hmax⟩ := exists_maximal_basics (fun φ hφ => hφ.2.2.1.isOpen_range)
    (isAtlasByLinkCharts_bentCharts (K := K))
  refine ⟨A, hmax, ?_⟩
  rintro a rfl
  obtain ⟨k⟩ := ‹Nonempty K›
  let τ : BasicChart ConicallySmoothStructure (coneFiniteSet K).toStratifiedSpace :=
    ⟨0, finiteStratifiedSpace K, toStructure 2 (finiteLink₂ K), fun z => z.2⟩
  have hτ : τ ∈ (coneFiniteSet K).charts := identityChart_mem_coneFiniteSet K
  let η : BasicChart ConicallySmoothStructure (finiteStratifiedSpace K) :=
    BasicChart.mapStr (fun _ => toStructure 1) (pointChart k)
  have hη : η ∈ τ.str.charts := mem_image_of_mem _ ((exists_finiteSet K).choose_spec ⟨k, rfl⟩)
  have : IsEmpty η.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have : CompactSpace τ.link.carrier := inferInstanceAs (CompactSpace K)
  let l : EuclideanSpace ℝ (Fin 1) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 0) × ℝ × EuclideanSpace ℝ (Fin 0) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨hσ, hσs⟩ := τ.str.isSmoothOpenEmbedding_coneChart_comp hη l
  let γ : BasicChart ConicallySmoothStructure (coneFiniteSet K).toStratifiedSpace :=
    ⟨1, η.link, η.str, fun z => (η.coneChart _ (l z.1, z.2)).2⟩
  have hmem (b : ConicallySmoothStructure (coneFiniteSet K).toStratifiedSpace)
      (hb : τ ∈ b.charts) : γ ∈ b.charts :=
    b.comp_mem_charts hb 1 η.str (inferInstanceAs (CompactSpace PEmpty))
      ((τ.str.rank_lt_of_mem hη).trans (b.rank_lt_of_mem hb)) _
      ((b.isStratifiedOpenEmbedding_map hb).comp hσs) hσ
  let s (p : EuclideanSpace ℝ (Fin 1)) : ℝ := (l p).2.1
  have hγ : ∀ z, γ.map z = OpenCone.mk (Real.toNNReal (Real.exp (s z.1))) k := fun z => rfl
  have hγ' : (⟨1, η.link, η.str, fun z => bend (γ.map z)⟩ :
      BasicChart ConicallySmoothStructure (coneFiniteSet K).toStratifiedSpace) ∈ a.charts :=
    hA (Or.inr ⟨γ, hmem _ hτ, inferInstanceAs (IsEmpty PEmpty), fun z hz =>
      (Real.toNNReal_pos.2 (Real.exp_pos _)).ne' (congrArg OpenCone.radius hz), rfl⟩)
  have h := contDiffOn_of_smoothOn isOpen_univ (smoothOn_transition a hγ'
    (hmem a (hA (Or.inl ⟨hτ, fun _ => Iff.rfl⟩)))
    (fun z => (l.symm (0, s z.1 + max 0 (s z.1), 0), OpenCone.apex)) univ fun z _ => ?_)
  · have h1 : ContDiff ℝ (⊤ : ℕ∞) fun u : ℝ => u + max 0 u := by
      have h2 := (contDiff_snd.fst.comp l.contDiff).comp ((contDiffOn_univ.1 h).comp
        (l.symm.contDiff.comp ((contDiff_const (c := 0)).prodMk
          (contDiff_id.prodMk (contDiff_const (c := 0))))))
      refine Eq.subst (funext fun u => ?_) h2
      simp [s]
    have h2 : (fun u : ℝ => 2 * (u + max 0 u) - 3 * u) = abs := funext fun u => by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu, max_eq_right hu]
        ring
      · rw [abs_of_nonpos hu, max_eq_left hu]
        ring
    exact not_differentiableAt_abs_zero (h2 ▸ ((h1.differentiable (by simp)).const_mul 2).sub
      (differentiable_id.const_mul 3) 0)
  · refine (hγ _).trans (Eq.trans ?_ (congrArg bend (hγ z).symm))
    change _ = OpenCone.mk (max 1 (Real.toNNReal (Real.exp (s z.1))) *
      Real.toNNReal (Real.exp (s z.1))) k
    rw [show s (l.symm (0, s z.1 + max 0 (s z.1), 0)) = s z.1 + max 0 (s z.1) by simp [s]]
    rcases le_total 0 (s z.1) with hz | hz
    · rw [max_eq_right hz, max_eq_right (by simpa using hz), Real.exp_add,
        Real.toNNReal_mul (Real.exp_pos _).le]
    · rw [max_eq_left hz, max_eq_left (by simpa using hz), add_zero, one_mul]

end Topology
