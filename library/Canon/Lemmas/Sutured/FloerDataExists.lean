/-
Every balanced diagram has data for nearly symmetric almost complex structures.
-/
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.LevelNearBoundary
import Canon.Sutured.Floer
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Floer data exist on balanced diagrams

The surface of a balanced diagram is not compact, but the zero level of the height is, and near
each of its points the surface without the circles has finitely many pieces.  So the diagram has
finitely many regions.  A marked point in each, a Hermitian metric and an open set around the
diagonal, the divisors of the marked points and the ends of the surface, with closure off the
two compact tori, are data for nearly symmetric structures (Juhász, Section 6, after Ozsváth and
Szabó, Section 3.1).

## Main results

* `Sutured.BalancedDiagram.exists_finite_meetsEveryRegion`: finitely many points off the circles
  meet every region.
* `Sutured.BalancedDiagram.nonempty_surfaceFloerData`: data exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The surface of a balanced diagram is Hausdorff. -/
theorem t2Space_surface : T2Space D.Surface :=
  D.isEmbedding.t2Space

/-- The surface of a balanced diagram is second countable. -/
theorem secondCountableTopology_surface : SecondCountableTopology D.Surface := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology
      {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  exact D.isEmbedding.isInducing.secondCountableTopology

/-- The points of the circles of a balanced diagram form a compact set. -/
theorem isCompact_circles : IsCompact (⋃ k, range (D.lower k) ∪ range (D.upper k)) :=
  isCompact_iUnion fun k => (isCompact_range (D.isCurveFamily_lower.continuous k)).union
    (isCompact_range (D.isCurveFamily_upper.continuous k))

/-- Near every point of level zero the surface without the circles lies in four preconnected
sets that avoid the circles. -/
theorem exists_preconnected_cover_level {q : M} (hq : D.height q = 0) :
    ∃ U ∈ 𝓝 q, ∃ P : Bool × Bool → Set D.Surface,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ (⋃ k, range (D.lower k) ∪ range (D.upper k))ᶜ) ∧
        (D.inclusion ⁻¹' U) \ (⋃ k, range (D.lower k) ∪ range (D.upper k)) ⊆ ⋃ σ, P σ := by
  by_cases hqb : q ∈ (𝓡∂ 3).boundary M
  · set K := D.inclusion '' ⋃ k, range (D.lower k) ∪ range (D.upper k)
    have hK : IsClosed K := (D.isCompact_circles.image D.isEmbedding.continuous).isClosed
    have hqK : q ∉ K := fun h => by
      have hi := (D.range_inclusion.subset (image_subset_range _ _ h)).1
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 hi hqb
    obtain ⟨U', hU', hU'K, hU'c⟩ :=
      D.exists_nhds_isPreconnected_surface hqb hq (hK.isOpen_compl.mem_nhds hqK)
    refine ⟨U', hU', fun _ => D.inclusion ⁻¹' U', fun σ => ⟨?_, ?_⟩, fun x hx => ?_⟩
    · rw [← D.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_inter_range]
      exact hU'c
    · exact fun x hx hxC => hU'K hx (mem_image_of_mem _ hxC)
    · exact mem_iUnion.2 ⟨(true, true), hx.1⟩
  · obtain ⟨p, rfl⟩ := D.range_inclusion.symm.subset (show q ∈ {q | _ ∧ _} from
      ⟨((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).2 hqb, hq⟩)
    obtain ⟨U, hU, P, hP, hcov⟩ := FloerAnalysis.Diag.exists_preconnected_cover
      D.isCurveFamily_lower D.isCurveFamily_upper D.transverse p
    rw [← iUnion_union_distrib] at hcov
    obtain ⟨W, hW, hWU⟩ := mem_comap.1 (D.isEmbedding.isInducing.nhds_eq_comap p ▸ hU)
    refine ⟨W, hW, P, fun σ => ⟨(hP σ).1, ?_⟩, fun x hx => hcov ⟨hWU hx.1, hx.2⟩⟩
    rw [iUnion_union_distrib]
    exact (hP σ).2

/-- A balanced diagram has a finite set of points off the circles that meets every region. -/
theorem exists_finite_meetsEveryRegion :
    ∃ B : Set D.Surface, B.Finite ∧ Disjoint B (⋃ k, range (D.lower k) ∪ range (D.upper k)) ∧
      MeetsEveryRegion (range ∘ D.lower) (range ∘ D.upper) B := by
  classical
  have hL : IsCompact {q | D.height q = 0} :=
    (isClosed_eq D.isGradientLike.2.1.continuous continuous_const).isCompact
  choose! U hU P hP hcov using fun q (hq : D.height q = 0) => D.exists_preconnected_cover_level hq
  obtain ⟨s, hs, hsL⟩ := hL.elim_nhds_subcover U fun q hq => hU q hq
  set pick : M × (Bool × Bool) → Set D.Surface := fun x =>
    if h : (P x.1 x.2).Nonempty then {h.some} else ∅ with hpick
  have hsub : ∀ x, pick x ⊆ P x.1 x.2 := fun x => by
    simp only [hpick]
    split_ifs with h
    · exact singleton_subset_iff.2 h.some_mem
    · exact empty_subset _
  refine ⟨⋃ x ∈ (s ×ˢ (Finset.univ : Finset (Bool × Bool)) : Finset _), pick x,
    (Finset.finite_toSet _).biUnion fun x _ => ?_, ?_, fun x hx => ?_⟩
  · simp only [hpick]
    split_ifs <;> simp
  · refine disjoint_iUnion₂_left.2 fun x hx => disjoint_left.2 fun y hy => ?_
    exact (hP x.1 (hs _ (Finset.mem_product.1 hx).1) x.2).2 (hsub x hy)
  · simp only [Function.comp_apply] at hx ⊢
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1
      (hsL (show D.height (D.inclusion x) = 0 from (D.range_inclusion.subset (mem_range_self x)).2))
    obtain ⟨σ, hxσ⟩ := mem_iUnion.1 (hcov q (hs q hq) ⟨hxq, hx⟩)
    have hne : (P q σ).Nonempty := ⟨x, hxσ⟩
    refine ⟨hne.some, mem_iUnion₂.2 ⟨(q, σ), by simp [hq], by simp [hpick, hne]⟩, ?_⟩
    exact (hP q (hs q hq) σ).1.subset_connectedComponentIn hxσ (hP q (hs q hq) σ).2 hne.some_mem

/-- A tuple with one entry on each circle of a family has no repeated entry, no entry among
points off the circles and all entries on the circles, in whatever order. -/
theorem not_mem_of_mem_torus {S : Type*} [TopologicalSpace S] {d : ℕ} {γ : Fin d → Set S}
    (hdis : Pairwise (Function.onFun Disjoint γ)) {B K : Set S} (hB : Disjoint B (⋃ k, γ k))
    (hK : ⋃ k, γ k ⊆ K) {p : Fin d → S} (hp : SymmetricProductSpace.mk p ∈ torus γ) :
    Injective p ∧ ∀ k, p k ∉ B ∧ p k ∈ K := by
  obtain ⟨q, hq, he⟩ := hp
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 he
  refine ⟨Injective.comp (fun i j hij => ?_) σ.injective, fun k =>
    ⟨fun h => disjoint_left.1 hB h (mem_iUnion.2 ⟨σ k, hq (σ k)⟩),
      hK (mem_iUnion.2 ⟨σ k, hq (σ k)⟩)⟩⟩
  by_contra hne
  exact disjoint_left.1 (hdis hne) (hq i) (hij ▸ hq j)

/-- Every balanced diagram with a point on its surface has data for nearly symmetric
structures. -/
theorem nonempty_surfaceFloerData [Nonempty D.Surface] :
    Nonempty (SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) := by
  have := D.t2Space_surface
  have := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  obtain ⟨B, hB, hBd, hmeet⟩ := D.exists_finite_meetsEveryRegion
  obtain ⟨g, hg⟩ := FloerAnalysis.Diag.exists_hermitianMetric (S := D.Surface)
  obtain ⟨K, hK, hCK⟩ := exists_compact_superset D.isCompact_circles
  set F : Set (Fin D.size → D.Surface) :=
    {p | ¬ Injective p} ∪ {p | ∃ k, p k ∈ B} ∪ {p | ∃ k, p k ∉ interior K}
  have hF : IsClosed (SymmetricProductSpace.mk '' F) := by
    have hsym : SymmetricProductSpace.mk ⁻¹' (SymmetricProductSpace.mk '' F) = F := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro p ⟨q, hq, he⟩
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 he
      rcases hq with (hq | ⟨k, hk⟩) | ⟨k, hk⟩
      · exact Or.inl (Or.inl fun h => hq ((Injective.of_comp_iff' q σ.bijective).1 h))
      · exact Or.inl (Or.inr ⟨σ.symm k, by simpa using hk⟩)
      · exact Or.inr ⟨σ.symm k, by simpa using hk⟩
    rw [← SymmetricProductSpace.isQuotientMap_mk.isClosed_preimage, hsym]
    refine IsClosed.union (IsClosed.union ?_ ?_) ?_
    · have : {p : Fin D.size → D.Surface | ¬ Injective p} =
          ⋃ (i : Fin D.size) (j : Fin D.size) (_ : i ≠ j), {p | p i = p j} := by
        ext p
        simp only [Injective, not_forall, mem_ofPred_eq, mem_iUnion, exists_prop]
        exact exists_congr fun i => exists_congr fun j => and_comm
      rw [this]
      exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
        isClosed_iUnion_of_finite fun _ => isClosed_eq (continuous_apply i) (continuous_apply j)
    · rw [ofPred_exists]
      exact isClosed_iUnion_of_finite fun k => hB.isClosed.preimage (continuous_apply k)
    · rw [ofPred_exists]
      exact isClosed_iUnion_of_finite fun k =>
        isOpen_interior.isClosed_compl.preimage (continuous_apply k)
  have htorus : ∀ {c : Fin D.size → Circle → D.Surface}, (∀ k, Continuous (c k)) →
      IsCompact (torus (range ∘ c)) := fun hc => by
    have h := (isCompact_univ_pi fun k => isCompact_range (hc k)).image
      (SymmetricProductSpace.mk : C(Fin D.size → D.Surface, _)).continuous
    convert h using 1
    rw [torus, torus.model]
    congr 1
    ext p
    simp
  have hT := (htorus D.isCurveFamily_lower.continuous).union
    (htorus D.isCurveFamily_upper.continuous)
  have hsep : torus (range ∘ D.lower) ∪ torus (range ∘ D.upper) ⊆
      (SymmetricProductSpace.mk '' F)ᶜ := by
    have key : ∀ {γ' : Fin D.size → Set D.Surface}, Pairwise (Function.onFun Disjoint γ') →
        (∀ k, γ' k ⊆ range (D.lower k) ∪ range (D.upper k)) →
        ∀ x ∈ torus γ', x ∉ SymmetricProductSpace.mk '' F := by
      rintro γ' hd hsub _ hx ⟨p, hp, rfl⟩
      obtain ⟨hinj, hpk⟩ := not_mem_of_mem_torus hd (hBd.mono_right (iUnion_mono hsub))
        ((iUnion_mono hsub).trans hCK) hx
      rcases hp with (hp | ⟨k, hk⟩) | ⟨k, hk⟩
      · exact hp hinj
      · exact (hpk k).1 hk
      · exact hk (hpk k).2
    rintro x (hx | hx)
    · exact key D.isCurveFamily_lower.disjoint (fun k => subset_union_left) x hx
    · exact key D.isCurveFamily_upper.disjoint (fun k => subset_union_right) x hx
  have : LocallyCompactSpace (SymmetricProductSpace D.Surface D.size) :=
    ChartedSpace.locallyCompactSpace (Fin D.size → ℂ) _
  obtain ⟨W, hW, hTW, hWF, -⟩ :=
    exists_open_between_and_isCompact_closure hT hF.isOpen_compl hsep
  have hFV : SymmetricProductSpace.mk '' F ⊆ (closure W)ᶜ := fun x hx h => hWF h hx
  have hdis : Disjoint (closure (closure W)ᶜ)
      (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) := by
    refine disjoint_left.2 fun x hx hxT => ?_
    have : closure (closure W)ᶜ ⊆ Wᶜ :=
      closure_minimal (compl_subset_compl.2 subset_closure) hW.isClosed_compl
    exact this hx (hTW hxT)
  refine ⟨⟨B, (closure W)ᶜ, g, ⟨_, ⟨⟨hB, hBd, isClosed_closure.isOpen_compl,
      (image_mono (subset_union_left.trans subset_union_left)).trans hFV,
      (image_mono (subset_union_right.trans subset_union_left)).trans hFV,
      hdis.mono_left subset_closure, hg⟩,
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I
      ((image_mono (subset_union_left.trans subset_union_left)).trans hFV) g⟩⟩,
    hmeet, ⟨K, hK, fun p ⟨k, hk⟩ => hFV ?_⟩, hdis⟩⟩
  exact mem_image_of_mem _ (Or.inr ⟨k, fun h => hk (interior_subset h)⟩)

end Sutured.BalancedDiagram
