/-
The links with standard ends span the skein module of a marked surface.
-/
import Canon.Lemmas.MixedLemmas.Skein.Proofs.LinkClassMap
import Canon.Lemmas.MixedLemmas.Skein.Proofs.MarkedClass

/-!
# The links with standard ends span the skein module of a marked surface

The ends of a link of a marked surface can be brought into the position of the standard ends over a
list of marked points, at the price of cutting the link down to sub-bands and changing the heights
of its ends.  So the class of the link comes from the relative skein module of these standard ends.

## Main results

* `MixedLemmas.Skein.exists_linearMap_fibreEnds`: from relative links with standard ends to links of
  the marked surface.
* `MixedLemmas.Skein.exists_linearMap_fibreEnds_eq`: the links with standard ends span.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function _root_.Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {r k n m : ℕ}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- **From relative links to links of the marked surface.**  There is a linear map from the relative
skein module of the standard ends over the marked points to the skein module of the marked surface
which takes the class of a link to its class. -/
theorem exists_linearMap_fibreEnds (hκ : IsEndCharts o B κ) (β : Fin k → Fin r) (R : Type*)
    [CommRing R] (A : Rˣ) :
    ∃ f : Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A →ₗ[R]
      MarkedSkeinModule o B R A,
        ∀ L, Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (fibreEnds κ β) L →
        f (Directed.RelSkeinModule.mk _ univ _ R A L) = linkClass o B R A L :=
  exists_linearMap_linkClass hκ (fun e => isMarkedEnd_endArc hκ (fun e => (e : ℝ) + 1)
    (θ := fun _ t => t) (e := e) isSubArcParam_id ⟨0, by norm_num, rfl⟩) R A

omit [T2Space F] in
/-- The horizontal sub-arc of an end contains the marked point. -/
theorem IsEnd.exists_eq_zero {i : Fin r} {h : ℝ} {ζ : ℝ → F × ℝ} {ψ θ : ℝ → ℝ}
    (hκ : IsEndCharts o B κ) (he : IsEnd B κ i h ζ ψ θ) : ∃ t ∈ Icc (-1 : ℝ) 1, θ t = 0 := by
  obtain ⟨p, hp, hpζ, h₀, h₁, -⟩ := he.exists_mark
  obtain ⟨t, ht, htp⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    he.isSubArcParam.1.continuousOn (show p ∈ Icc (ψ (-1)) (ψ 1) from
      ⟨h₀.elim le_of_lt fun h => h.trans_le hp.1, h₁.elim le_of_lt fun h => hp.2.trans h.ge⟩)
  have h2 := he.eq_arc t ht
  rw [htp, hpζ] at h2
  exact ⟨t, ht, (hκ.eq_of_symm_eq (congrArg Prod.fst h2)).2.symm⟩

/-- **The links with standard ends span.**  The class of a link of a marked surface is the image of
an element of the relative skein module of the standard ends over a list of marked points, in their
order, under every linear map which takes the class of a link to its class. -/
theorem exists_linearMap_fibreEnds_eq [SigmaCompactSpace F] (hκ : IsEndCharts o B κ) (R : Type*)
    [CommRing R] (A : Rˣ) (L : MarkedLink (𝓡∂ 2) B) :
    ∃ (k : ℕ) (β : Fin k → Fin r), Monotone β ∧
      ∃ x : Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A,
        ∀ f : Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A →ₗ[R]
          MarkedSkeinModule o B R A,
          (∀ K, Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (fibreEnds κ β) K →
            f (Directed.RelSkeinModule.mk _ univ _ R A K) = linkClass o B R A K) →
          f x = MarkedSkeinModule.mk o R A L := by
  obtain ⟨c, hc, hc1⟩ := hκ.exists_number
  rw [← linkClass_eq]
  obtain ⟨L, n, m, b, a, hp, rfl⟩ := L
  -- the ends of the link
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨g, hg, hd⟩ := exists_hasDirectedEnds hκ hp
  have hfam := (IsEndFamily.of_isMarkedLinkParam (TangleStack.isSmoothBandDeformation_const hp.1)
    fun _ _ => hp).comp_sign hg
  obtain ⟨k, σ, β, ψ, ε, hε, -, hF⟩ := hfam.exists_isEndFrame hκ h0 hd
  obtain ⟨H, θ, hF⟩ : ∃ H θ, IsEndFrame B κ β H
      (fun e => bandEnd (fun j q => a j (q.1, g j * q.2)) (σ e)) ψ θ :=
    ⟨_, _, hF 0 (Metric.mem_ball_self hε) h0⟩
  have hp' := isRelLinkParam_bandEnd (hfam.isBandSystem 0 h0) σ
  have hend : ∀ e, IsMarkedEnd B κ (bandEnd (fun j q => a j (q.1, g j * q.2)) (σ e)) := fun e =>
    ⟨fun t ht => (hfam.isMovingEnd (σ e)).snd_eq 0 h0 t ht,
      (hfam.isMovingEnd (σ e)).existsUnique 0 h0, hd (σ e)⟩
  have hzero := fun e => (hF.isEnd e).exists_eq_zero hκ
  have hmem : ∀ i, (κ i).symm (halfPoint 0 0) ∈ B := fun i => hκ.range_eq ▸ mem_range_self i
  obtain ⟨ν, hν, hL⟩ := exists_linkClass_subRect_eq hκ hF.isFramedPoints hend hp' hF.isSubArcParam
    (fun e => by
      obtain ⟨t, ht, ht0⟩ := hzero e
      refine ⟨t, ht, ?_⟩
      rw [hF.eq_endArc e ht, endArc, ht0]
      exact hmem _) R A
  have hν' : IsSubBandParam (fun e => bandEnd (fun j q => a j (q.1, g j * q.2)) (σ e))
      (endArc κ β H θ) (fun j q => a j (q.1, g j * q.2)) ν :=
    isSubBandParam_comp_left Function.injective_id (fun _ _ _ => rfl)
      (fun e t ht => hF.eq_endArc e ht) hν
  have hp₁ := hν'.isRelLinkParam hp' hF.isFramedPoints
  obtain ⟨hθ, hx⟩ := hF.isEndClass_linearMap hκ hc hc1 (R := R) (A := A) hp' hν'
  refine ⟨k, β, hF.monotone, hF.linearMap hκ hc hc1 R A (Directed.RelSkeinModule.mk _ univ _ R A
    (bandSet b ∪ arcSet fun j q => a j (q.1, g j * q.2))), fun f hf => ?_⟩
  -- the map on the relative skein module of the sub-arcs
  obtain ⟨f', hf'⟩ := exists_linearMap_linkClass hκ (fun e => isMarkedEnd_endArc hκ (β := β)
    (fun e => (e : ℝ) + 1) (hθ e) (hzero e)) R A
  have hcomp := eq_of_forall_mk (subArcEquiv (thickenedOrientation o)
    (isFramedPoints_fibreEnds hκ β) hθ R A) (f := f) (f' := f') fun K hK => by
    rw [hf K hK]
    obtain ⟨n₁, m₁, b₁, a₁, hp₂, rfl⟩ := hK
    obtain ⟨ν₁, hν₁, h₁⟩ := exists_linkClass_subRect_eq (o := o) hκ (isFramedPoints_fibreEnds hκ β)
      (fun e => isMarkedEnd_endArc hκ (fun e => (e : ℝ) + 1) (θ := fun _ t => t) (e := e)
        isSubArcParam_id ⟨0, by norm_num, rfl⟩) hp₂ hθ (fun e => by
          obtain ⟨t, ht, ht0⟩ := hzero e
          refine ⟨t, ht, ?_⟩
          rw [ht0]
          exact hmem _) R A
    rw [← h₁, subArcEquiv_mk _ _ hθ R A hp₂ hν₁]
    exact (hf' _ ⟨_, _, _, _, hν₁.isRelLinkParam hp₂ (isFramedPoints_fibreEnds hκ β), rfl⟩).symm
  rw [hcomp, hx]
  obtain ⟨Θ, hΘ, -⟩ := exists_diffeomorph_standardHeights o hF.monotone hc hF.increasing
  have hL₁ : Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ _ _ := ⟨_, _, _, _, hp₁, rfl⟩
  have hrel := hL₁.image_diffeomorph Θ (ξ' := endArc κ β (fun e => (e : ℝ) + 1) θ) fun e t ht => by
    rw [hΘ]
    exact standardHeights_apply hF.monotone hc1 hF.increasing e ((hθ e).2.2 ht)
  rw [hΘ] at hrel
  refine (hf' _ hrel).trans ?_
  rw [linkClass_image_standardHeights hκ hF.monotone hc hc1 hF.increasing hθ hzero hp₁, hL,
    arcSet_comp_sign _ hg]
  exact congrArg (linkClass o B R A) (bandSystemSet_eq_bandSet_union_arcSet _ _).symm

end MixedLemmas.Skein
