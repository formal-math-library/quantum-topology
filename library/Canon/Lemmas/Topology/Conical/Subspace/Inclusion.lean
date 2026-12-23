/-
Standard inclusions of basics.
-/
import Canon.Lemmas.Topology.Conical.Composition
import Canon.Lemmas.Topology.OpenConeMap

/-!
# Standard inclusions of basics

An injective linear map `ℓ : E → F` and a closed embedding `j : Y → Z` of compact spaces give the
standard inclusion `ℓ × C(j)` of the basic `E × C(Y)` in `F × C(Z)`.  A map into `E × C(Y)` is `C^k`
along the cone-locus exactly when it is so as a map into `F × C(Z)`.

## Main results

* `Topology.ConicallyContDiffAlong.inclusion_comp`
* `Topology.ConicallyContDiffAlong.of_inclusion_comp`
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

variable {X Y Z : Type}

/-- The standard inclusion commutes with the difference quotients along the cone-locus. -/
theorem coneQuotient_inclusion_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (l : E →L[ℝ] F) (j : Y → Z) (g : G × OpenCone X → E × OpenCone Y)
    (q : ℝ≥0 × ((G × G) × OpenCone X)) :
    coneQuotient (Prod.map l (OpenCone.map j) ∘ g) q =
      Prod.map l (OpenCone.map j) (coneQuotient g q) := by
  simp [coneQuotient, OpenCone.map_scale]

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {j : Y → Z}

namespace ConicallyContDiffAlong

/-- A map that is `C^k` along the cone-locus is so after a standard inclusion. -/
theorem inclusion_comp (hj : Continuous j) {k : ℕ} : ∀ {E F G : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (l : E →L[ℝ] F) {U : Set (G × OpenCone X)}
    {g : G × OpenCone X → E × OpenCone Y}, ConicallyContDiffAlong k G E U g →
      ConicallyContDiffAlong k G F U (Prod.map l (OpenCone.map j) ∘ g) := by
  induction k with
  | zero =>
    intro E F G _ _ _ _ _ _ l U g hg
    exact (l.continuous.prodMap (OpenCone.continuous_map hj)).comp_continuousOn hg
  | succ k ih =>
    intro E F G _ _ _ _ _ _ l U g ⟨hc, ha, Dg, hD, h⟩
    refine ⟨(l.continuous.prodMap (OpenCone.continuous_map hj)).comp_continuousOn hc,
      fun p hp => congrArg (OpenCone.map j) (ha p hp), _, ih (l.prodMap l) hD, fun x hx =>
        ⟨congrArg l (h x hx).1, ?_⟩⟩
    exact (((l.continuous.prodMap (OpenCone.continuous_map hj)).tendsto _).comp (h x hx).2).congr
      fun q => (coneQuotient_inclusion_comp l j g q).symm

/-- A map whose composite with the standard inclusion of a closed part is `C^k` along the
cone-locus is so itself: the limits of the difference quotients stay in the closed part. -/
theorem of_inclusion_comp [CompactSpace X] (hj : IsClosedEmbedding j) {k : ℕ} :
    ∀ {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (l : E →L[ℝ] F)
      (_ : IsClosedEmbedding l) {U : Set (G × OpenCone X)} (_ : IsOpen U)
      {g : G × OpenCone X → E × OpenCone Y},
      ConicallyContDiffAlong k G F U (Prod.map l (OpenCone.map j) ∘ g) →
        ConicallyContDiffAlong k G E U g := by
  induction k with
  | zero =>
    intro E F G _ _ _ _ _ _ l hl U _ g hg
    exact (hl.prodMap (OpenCone.isClosedEmbedding_map hj)).isEmbedding.continuousOn_iff.2 hg
  | succ k ih =>
    intro E F G _ _ _ _ _ _ l hl U hU g ⟨hc, ha, D, hD, h⟩
    have he := hl.prodMap (OpenCone.isClosedEmbedding_map hj)
    have he₂ : IsClosedEmbedding (Prod.map (l.prodMap l) (OpenCone.map j)) :=
      (hl.prodMap hl).prodMap (OpenCone.isClosedEmbedding_map hj)
    have hmem : ∀ x : (G × G) × OpenCone X, (x.1.1, OpenCone.apex) ∈ U →
        ∃ y, Prod.map (l.prodMap l) (OpenCone.map j) y = D x := fun x hx => by
      have := neBot_quotientDomain hU hx
      obtain ⟨z, hz⟩ := he.isClosed_range.mem_of_tendsto (h x hx).2
        (.of_forall fun q => ⟨coneQuotient g q, (coneQuotient_inclusion_comp l j g q).symm⟩)
      refine ⟨(((g (x.1.1, OpenCone.apex)).1, z.1), z.2), ?_⟩
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj hz
      exact Prod.ext (Prod.ext (h x hx).1.symm h₁) h₂
    classical
    let Dg : (G × G) × OpenCone X → (E × E) × OpenCone Y := fun x =>
      if hx : (x.1.1, OpenCone.apex) ∈ U then (hmem x hx).choose else ((0, 0), OpenCone.apex)
    have hDg : ∀ x, (x.1.1, OpenCone.apex) ∈ U →
        Prod.map (l.prodMap l) (OpenCone.map j) (Dg x) = D x := fun x hx => by
      simp only [Dg, dif_pos hx]
      exact (hmem x hx).choose_spec
    refine ⟨he.isEmbedding.continuousOn_iff.2 hc,
      fun p hp => (OpenCone.map_eq_apex_iff j).1 (ha p hp), Dg, ih (l.prodMap l) (hl.prodMap hl) ?_ (hD.congr fun x hx => hDg x hx), fun x hx => ⟨?_, ?_⟩⟩
    · exact hU.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_const)
    · exact hl.injective ((congrArg (fun y => y.1.1) (hDg x hx)).trans (h x hx).1)
    · refine he.isEmbedding.tendsto_nhds_iff.2 ?_
      have h₁ := congrArg (fun y => (y.1.2, y.2)) (hDg x hx)
      refine ((h x hx).2.congr fun q => coneQuotient_inclusion_comp l j g q).trans_eq ?_
      exact congrArg 𝓝 h₁.symm

end ConicallyContDiffAlong

end Topology
