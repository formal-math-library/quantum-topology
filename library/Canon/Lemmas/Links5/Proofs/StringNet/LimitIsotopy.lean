/-
Isotopic topological graphs have nearby piecewise-linear graphs with one value.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Density
import Canon.Lemmas.Links5.Proofs.StringNet.LocalClass
import Canon.Lemmas.Links5.Proofs.StringNet.Occurs

/-!
# Limits along an isotopy

The value of a local function at the piecewise-linear graphs near a topological one does not change
along an isotopy: what holds near the graph at one time holds near the graphs at near times, and
near every graph there are piecewise-linear ones, so the value is unique and locally constant in the
time.

## Main results

* `Links5.StringNet.IsPLIn.of_sameIn`: piecewise-linear parts of graphs that coincide there.
* `Links5.StringNet.IsLimit.unique`: a function has at most one limit.
* `Links5.StringNet.IsLocal.isLimit_of_isIsotopicRel`: isotopic graphs have one limit.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation GraphData ColouredGraph)
open BordismPresentation.StringNets (IsUnitCentral occursOutside_of_change isPLMap_congr)

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U F O W : Set S} {D D' : GraphData C S}
  {G G' : Canon.StringNet.ColouredGraph (topOrientation σ) U
    (∅ : Canon.StringNet.BoundaryValue S C)} {X : Type*} {f : ColouredGraph C σ U → X} {c c' : X}

/-- A graph that coincides in an open set with one that is piecewise linear there is so as well. -/
theorem IsPLIn.of_sameIn (h : IsPLIn σ U O D) (hO : IsOpen O)
    {p : (Fin D.numVertices → S) × (Fin D.numEdges → ℝ → S)} (hp : SameIn O (D.vertex, D.edge) p)
    (hG : G.toGraphData = topData (placed D p)) : IsPLIn σ U O (placed D p) := by
  have := σ.t2Space
  have hc : ∀ e, ContinuousOn (p.2 e) (Icc 0 1) := continuousOn_edge hG
  have hi : Injective p.1 := by
    have := G.vertex_injective
    rwa [hG] at this
  have he : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, p.2 e t ∈ O → p.2 e t = D.edge e t := fun e t ht h =>
    hp.2 e t ht (.inr h)
  have hgerm : ∀ (a : Fin D.numEdges × Bool) w, a ∈ D.halfEdges w → p.1 w ∈ O →
      ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), p.2 a.1 (cond a.2 t (1 - t)) ∈ O := fun ⟨e, b⟩ w ha hw => by
    have h1 := G.mem_halfEdges
    rw [hG] at h1
    have h2 := (h1 w (e, b)).1 ha
    cases b with
    | true =>
      have h3 : p.2 e 0 = p.1 w := (edge_zero hG e).trans (congrArg p.1 h2)
      exact hc e 0 (left_mem_Icc.2 zero_le_one) (hO.mem_nhds (h3 ▸ hw))
    | false =>
      have h3 : p.2 e 1 = p.1 w := (edge_one hG e).trans (congrArg p.1 (Sum.inl_injective h2))
      have h4 : Tendsto (fun t : ℝ => 1 - t) (𝓝[Icc 0 1] 0) (𝓝[Icc 0 1] 1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
          (Continuous.tendsto' (by fun_prop) _ _ (by simp)), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht using ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
      exact h4.eventually (hc e 1 (right_mem_Icc.2 zero_le_one) (hO.mem_nhds (h3 ▸ hw)))
  refine ⟨fun v hv => hasPLStar_of_occursOutside (D := placed D p) hO.isClosed_compl
    (occursOutside_of_change D (vx' := D.vertex) (ed' := D.edge) (fun w => ?_) (fun e t ht => ?_)
      fun a w ha hw => (hgerm a w ha (not_not.1 hw)).mono fun t ht h => h ht)
    (fun w hw => h.star w (not_not.1 hw)) hi hc fun h' => h' hv,
    fun e a b hab hm => isPLMap_congr (h.edge e a b hab fun t ht => he e t (hab ht) (hm ht) ▸ hm ht)
      fun t ht => he e t (hab ht) (hm ht)⟩
  · by_cases h' : D.vertex w ∈ O ∨ p.1 w ∈ O
    exacts [.inl (hp.1 w h').symm, .inr (not_or.1 h')]
  · by_cases h' : D.edge e t ∈ O ∨ p.2 e t ∈ O
    exacts [.inl (hp.2 e t ht h').symm, .inr (not_or.1 h')]

/-- Isotopies that change nothing in an open set keep graphs piecewise linear there. -/
theorem IsPLIn.of_isIsotopicRel (h : IsPLIn σ U O D) (hO : IsOpen O)
    (hD : G.toGraphData = topData D) (hD' : G'.toGraphData = topData D')
    (hG : IsIsotopicRel O G G') : IsPLIn σ U O D' := by
  obtain ⟨p, γ, -, -, -, h1, rfl⟩ := hG.exists_placed hD hD'
  exact h.of_sameIn hO (h1 1 (right_mem_Icc.2 zero_le_one)).1 hD'

/-- A function has at most one limit at a topological graph. -/
theorem IsLimit.unique (hU : IsOpen U) (hD : G.toGraphData = topData D) (hF : IsClosed F)
    (hO : IsOpen O) (hFO : F ⊆ O) (hDO : IsPLIn σ U O D) (hc : IsLimit F f D c)
    (hc' : IsLimit F f D c') : c = c' := by
  obtain ⟨p, ⟨Γ, -, hΓ, -⟩, h1, h2⟩ := ((frequently_nearby hU hD hF hO hFO hDO).and_eventually
    (hc.and hc')).exists
  exact (h1 Γ hΓ).symm.trans (h2 Γ hΓ)

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C] [AddCommGroup X]
  [Module k X]

/-- **A local function has one limit at isotopic graphs**, when the isotopy changes nothing in an
open set where the graphs are piecewise linear. -/
theorem IsLocal.isLimit_of_isIsotopicRel (hC : IsUnitCentral C) (hf : IsLocal k W f) (hU : IsOpen U)
    (hW : IsOpen W) (hF : IsClosed F) (hUF : U ⊆ W ∪ interior F) (hO : IsOpen O) (hFO : F ⊆ O)
    (hD : G.toGraphData = topData D) (hD' : G'.toGraphData = topData D') (hDO : IsPLIn σ U O D)
    (h : IsIsotopicRel O G G') (hc : IsLimit F f D c) : IsLimit F f D' c := by
  have := σ.t2Space
  obtain ⟨p, γ, hp, hγ, h0, hH, h1⟩ := h.exists_placed hD hD'
  let P : ℝ → X → Prop := fun t c => IsLimit F f (placed D (p t, γ t)) c
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, P t c → ∀ᶠ r in 𝓝[Icc 0 1] t, P r c := fun t ht c hc => by
    have h2 : Tendsto (fun r => (p r, γ r)) (𝓝[Icc 0 1] t) (nearby F (p t, γ t)) := by
      refine tendsto_inf.2 ⟨(tendsto_pi_nhds.2 fun v => hp v t ht).prodMk
        (tendsto_pi.2 fun e => tendsto_closeOn (F := fun r => γ r e) isCompact_Icc (hγ e) ht),
        tendsto_principal.2 ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr using
        ((hH t ht).1.symm.trans (hH r hr).1).mono hFO
    exact h2.eventually (eventually_eventually_nearby hc)
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c, P t c := fun t ht =>
    let ⟨H, hH⟩ := (hH t ht).2
    hf.exists_isLimit hC hU hW hUF hH
  have huniq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c c', P t c → P t c' → c = c' := fun t ht c c' hc hc' =>
    let ⟨h1, H, hH⟩ := hH t ht
    IsLimit.unique hU hH hF hO hFO (hDO.of_sameIn hO h1 hH) hc hc'
  obtain ⟨c', h2, h3⟩ := isPreconnected_Icc.induction₂ (fun t r => ∃ c, P t c ∧ P r c)
    (fun t ht => (hex t ht).elim fun c hc => (hloc t ht c hc).mono fun r hr => ⟨c, hc, hr⟩)
    (fun t r q ht hr hq ⟨c, h1, h2⟩ ⟨c', h3, h4⟩ => ⟨c, h1, huniq r hr c' c h3 h2 ▸ h4⟩)
    (fun t r ht hr ⟨c, h1, h2⟩ => ⟨c, h2, h1⟩) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  rw [h1, huniq 0 (left_mem_Icc.2 zero_le_one) c c' (by simpa only [P, h0] using hc) h2]
  exact h3

end Links5.StringNet
