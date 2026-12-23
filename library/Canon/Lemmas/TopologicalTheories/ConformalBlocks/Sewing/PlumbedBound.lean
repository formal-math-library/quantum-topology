/-
The dimension of the vacua of a curve whose functions agree across a node.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.SewingTensors
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Iso
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.PlumbedFunctions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.SlSpan
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Pointed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Vacua

/-!
# Vacua near a node

Let the functions of a pointed curve on the glued surface be, by their expansions, the functions on
the curve at the node which agree across `ξ η = t`.  For small `t` its vacua are at most as many as
those of the curve at the node, summed over the labels there.

## Main results

* `FarTopology.ConformalBlocks.isMatched_reindex_iff`.
* `FarTopology.ConformalBlocks.eventually_finrank_vacua_le_of_matched`.
* `FarTopology.ConformalBlocks.mem_expansions_iff_isMatched`.
* `FarTopology.ConformalBlocks.eventually_finrank_vacua_le`: the bound for plumbed curves.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear ModularFunctor QuantumGroup
  Filter Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

attribute [local instance] parameterCommRing

section Relabel

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {κ κ' : Type*}
  (P : InsertionData X κ) (e : κ' ≃ κ)

/-- Relabelling keeps the radii of disjoint discs. -/
theorem IsDiscRadius.reindex {P : InsertionData X κ} {r : ℝ} (hr : IsDiscRadius P r) :
    IsDiscRadius (P.reindex e) r :=
  ⟨hr.pos, fun j => hr.subset_target (e j), fun i j h => hr.disjoint (e i) (e j) (e.injective.ne h)⟩

/-- Functions agree across the node of relabelled points when they do across that of the points. -/
theorem isMatched_reindex_iff {a b : κ'} {r : ℝ} {z : ℂ} {f : X → ℂ} :
    IsMatched (P.reindex e) a b r z f ↔ IsMatched P (e a) (e b) r z f := by
  have hrange : Set.range (P.reindex e).point = Set.range P.point :=
    e.surjective.range_comp P.point
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun y hy => h1 y (hrange ▸ hy), fun i hia hib => ?_, h3⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact h2 j (fun h => hia (congrArg e h)) fun h => hib (congrArg e h)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun y hy => h1 y (hrange ▸ hy),
      fun j hja hjb => h2 (e j) (e.injective.ne hja) (e.injective.ne hjb), h3⟩

end Relabel

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- The vacua of a pointed curve are counted by its coinvariants at relabelled points. -/
theorem finrank_vacua_eq_slCoinvariants {n : ℕ} {hN : 2 ≤ n + 2} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (c : PointedCurve S m) (l : S.points → Weight (n + 2) K)
    (e : κ ≃ PointIndex S m) :
    finrank ℂ (vacua hN c l) =
      finrank ℂ (slCoinvariants hN (c.insertion.reindex e) fun k => pointWeight hN l (e k)) := by
  let := Classical.decEq (PointIndex S m)
  have : Module.Finite ℂ ((⨂[ℂ] i, slModule hN (pointWeight hN l i)) ⧸
      conformalRelations c.insertion fun i => slRep hN (pointWeight hN l i)) :=
    finite_quotient_conformalRelations_sl hN c.insertion (pointWeight hN l)
  refine (finrank_dualAnnihilator_eq
    (conformalRelations c.insertion fun i => slRep hN (pointWeight hN l i))).trans ?_
  rw [finrank_slCoinvariants_eq, finrank_slCoinvariants_eq]
  exact (Submodule.Quotient.equiv _ _
    (PiTensorProduct.reindex ℂ (fun i => slModule hN (pointWeight hN l i)) e.symm)
    (map_reindex_tupleRelations (fun i => slRep hN (pointWeight hN l i)) e
      fun d => c.insertion.mem_expansions_reindex e)).finrank_eq

/-- The vacua at the node are counted by the coinvariants with a label and its dual at the
branches. -/
theorem finrank_nodeVacua_eq {n : ℕ} {hN : 2 ≤ n + 2} (G : S.Glueing p q g S')
    (c : PointedCurve S m) (l : S'.points → LevelLabel hN K) [DecidableEq (PointIndex S' m)]
    [Fintype {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}] :
    finrank ℂ (NodeVacua G l c) =
      ∑ μ, finrank ℂ (slCoinvariants hN (c.insertion.reindex (branchPointEquiv (m := m) G))
        (branchLabels (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l))) μ)) := by
  let : Fintype (LevelLabel hN K) :=
    ‹Fintype {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}›
  have : ∀ μ, Module.Finite ℂ
      (vacua hN c (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))) := fun μ =>
    finiteDimensional_vacua hN c _
  refine (finrank_pi_fintype ℂ).trans (Fintype.sum_equiv (Equiv.refl _) _ _ fun μ => ?_)
  refine (finrank_vacua_eq_slCoinvariants c _ (branchPointEquiv G)).trans ?_
  refine finrank_slCoinvariants_congr hN _ fun j => ?_
  rcases j with _ | _ | i
  · exact (branchWeight_none G l μ).trans (Subtype.ext rfl)
  · exact branchWeight_some_none G l μ
  · exact branchWeight_some_some G l μ i

/-- **At most the vacua at the node.**  For small `t`, a curve on the glued surface whose
functions are those which agree across the node at `t` has at most as many vacua as the curve at
the node for all the labels there. -/
theorem eventually_finrank_vacua_le_of_matched (G : S.Glueing p q g S') (c : PointedCurve S m)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x) {r : ℝ}
    (hr : IsDiscRadius c.insertion r) (l : S'.points → LevelLabel hN K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ c' : PointedCurve S' m,
      (∀ d, d ∈ c'.insertion.expansions ↔
        ∃ f : c.complexStructure.Curve → ℂ,
          IsMatched c.insertion (Sum.inl p) (Sum.inl q) r (t : ℂ) f ∧
          ∀ i, (d i).IsExpansionAtZero
            (f ∘ (c.insertion.coord (glueingPointIndex G i)).symm)) →
      finrank ℂ (vacua hN c' (labelWeight (MarkedSurface.Labeled.mk S' l))) ≤
        finrank ℂ (NodeVacua G l c) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have : Finite {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K} :=
    Finite.of_equiv (LevelLabel hN K) (Equiv.refl _)
  let := Fintype.ofFinite {w // w ∈ (CartanDatum.typeA (n + 2 - 1)).levelWeights K}
  set Q := c.insertion.reindex (branchPointEquiv (m := m) G)
  have hx : ∀ y : c.complexStructure.Curve, ∃ i, Q.point (some (some i)) ∈ connectedComponent y :=
    fun y => let ⟨k, hk⟩ := hp y; ⟨Sum.inr k, hk⟩
  have hrQ : IsDiscRadius Q r := hr.reindex (branchPointEquiv G)
  obtain ⟨s, t₀, n₀, -, ht₀, -, hE, hext, hval⟩ := exists_nodalFamilies Q hx hrQ
  set lab := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l))
  have hbound := eventually_finrank_familyRelations_le hN Q hx ht₀ hE hext lab
  have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).trans (by simp)
  filter_upwards [htend.eventually (hbound.and (Metric.ball_mem_nhds (0 : ℂ) ht₀)),
    self_mem_nhdsWithin] with t ⟨⟨hfin, hle⟩, ht⟩ htpos c' hc'
  have hrel : tupleRelations (fun i => slRep hN (lab i)) c'.insertion.expansions =
      familyRelations (fun i => slRep hN (lab i)) (nodalFamilies Q r s t₀) (t : ℂ) := by
    refine congrArg (Submodule.span ℂ) (Set.ext fun w => ?_)
    have hiff : ∀ d, (∃ F ∈ nodalFamilies Q r s t₀, F.1 (t : ℂ) = d) ↔
        d ∈ c'.insertion.expansions := fun d => by
      rw [hval _ ht (Complex.ofReal_ne_zero.2 (ne_of_gt htpos)) d, hc' d]
      exact exists_congr fun f => and_congr (isMatched_reindex_iff _ _) Iff.rfl
    constructor
    · rintro ⟨d, hd, x, v, rfl⟩
      obtain ⟨F, hF, rfl⟩ := (hiff d).2 hd
      exact ⟨F, hF, x, v, rfl⟩
    · rintro ⟨F, hF, x, v, rfl⟩
      exact ⟨_, (hiff _).1 ⟨F, hF, rfl⟩, x, v, rfl⟩
  exact ((finrank_vacua_eq_quotient c').trans_le
    ((Submodule.quotEquivOfEq _ _ hrel).finrank_eq.trans_le hle)).trans_eq
    (finrank_nodeVacua_eq G c l).symm

/-- **The functions of a plumbed curve are the matched ones.** -/
theorem mem_expansions_iff_isMatched {G : S.Glueing p q g S'} {c : PointedCurve S m} {t r : ℝ}
    {c' : PointedCurve S' m} (hpl : PointedCurve.IsPlumbed G c t c')
    (hr : IsDiscRadius c.insertion r) (htr : t < r * r) (d : PointIndex S' m → LaurentSeries ℂ) :
    d ∈ c'.insertion.expansions ↔
      ∃ f : c.complexStructure.Curve → ℂ,
        IsMatched c.insertion (Sum.inl p) (Sum.inl q) r (t : ℂ) f ∧
        ∀ i, (d i).IsExpansionAtZero
          (f ∘ (c.insertion.coord (glueingPointIndex G i)).symm) := by
  classical
  refine ⟨fun hd => exists_isMatched_of_isPlumbed hpl hr hd, ?_⟩
  rintro ⟨f, hf, hd⟩
  choose cs hcs using fun i (h : i ≠ Sum.inl p ∧ i ≠ Sum.inl q) => hf.expansion i h.1 h.2
  have hmem := hf.mem_expansions_of_isPlumbed hpl hr htr
    (cs := fun i => if h : i ≠ Sum.inl p ∧ i ≠ Sum.inl q then cs i h else 0)
    fun i hip hiq => by
      rw [dif_pos ⟨hip, hiq⟩]
      exact hcs i ⟨hip, hiq⟩
  convert hmem using 1
  funext i
  rw [dif_pos (PointedCurve.glueingPointIndex_ne G i)]
  exact (hd i).eq_series (hcs _ _)

/-- **At most the vacua at the node**, on the plumbed curves: for small parameters the vacua of a
plumbed curve are at most those of the normalisation, summed over the labels at the node. -/
theorem eventually_finrank_vacua_le (G : S.Glueing p q g S') (c : PointedCurve S m)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (l : S'.points → LevelLabel hN K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ c' : PointedCurve S' m, PointedCurve.IsPlumbed G c t c' →
      finrank ℂ (vacua hN c' (labelWeight (MarkedSurface.Labeled.mk S' l))) ≤
        finrank ℂ (NodeVacua G l c) := by
  obtain ⟨r, hr⟩ := exists_isDiscRadius c.insertion
  filter_upwards [eventually_finrank_vacua_le_of_matched G c hp hr l,
    nhdsWithin_le_nhds (eventually_lt_nhds (mul_pos hr.pos hr.pos))] with t hle htr c' hpl
  exact hle c' (mem_expansions_iff_isMatched hpl hr htr)

end FarTopology.ConformalBlocks

end
