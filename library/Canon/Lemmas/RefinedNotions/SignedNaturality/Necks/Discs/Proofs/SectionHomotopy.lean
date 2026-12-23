/-
The path of a long neck on a triple and the complex structure, joined along a section.
-/
import Canon.HeegaardFloer.Invariance.Proofs.NeckHomotopy
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.PairSection
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NeckFamilies
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TriangleCounts

/-!
# Scaling a long neck along a section

The tuples of a long neck with a crossing of the circles of the torus are a section of its map on
pairs.  The path of the neck is scaled to the complex structure near the tori such that along the
section the path of the triple is scaled: not at all where two points of a tuple are inside the unit
circle of the neck, and like the path of the triple where at most one is inside the circle of radius
three.  In between the path of the triple is the complex structure.

## Main results

* `RefinedNotions.SignedNecks.exists_isSectionHomotopy`: the scaled paths.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.Orientation FarFloer.Signs FurtherProofs.NeckTriangles
open HeegaardFloer.NeckSigns (exists_sideCutoff continuous_scaledPath_cutoff)
open FloerTheory.TorusTwist (pointDiffeo)
open scoped Manifold ContDiff NNReal

noncomputable section

namespace RefinedNotions.SignedNecks

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  {G : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d ×
    SymmetricProductSpace AngleTorus 1) (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hsrc : ∀ r, r ∈ G.source ↔ sumTuple r.1 (pointDiffeo r.2) ∈ Θ.source)
  (hval : ∀ r, G r = Θ (sumTuple r.1 (pointDiffeo r.2)))
  (hG : ContMDiffOn ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ G
    G.source)
  (hG' : ContMDiffOn 𝓘(ℝ, Fin (D.d + 1) → ℂ) ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) ∞ G.symm
    G.target)
  {q : SymmetricProductSpace AngleTorus 1} {A A₂ : Set (SymmetricProductSpace D.Surface D.d)}
  {A' A₂' : Set (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {P' : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hP : IsTamedPath A A₂ P) (hP' : IsTamedPath A' A₂' P')
  (hI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace D.Surface D.d,
    (∃ a ∈ points x, a ∈ (S.coord.coord 0).source) →
      Scaling.modelMap (P s x) = Scaling.mulI (Fin D.d → ℂ))
  (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (x, q) ∈ G.source → ∀ (v : Fin D.d → ℂ) (b : Fin 1 → ℂ),
    Scaling.modelMap (P' s (G (x, q))) (pairDeriv G (x, q) (v, b)) =
      pairDeriv G (x, q) (Scaling.modelMap (P s x) v, Complex.I • b))

include h hsrc hval hG hG' hP hP' hI hJ

open Classical in
/-- **The scaled path of a neck** scales the path of the triple along the section. -/
theorem scaleToI_pairDeriv {ν : SymmetricProductSpace (ModelSurface c) (D.d + 1) → ℝ}
    (hν : ∀ y, ν y ∈ Icc (0 : ℝ) 1)
    (hν1 : ∀ y, 2 ≤ (points y).countP (· ∈ innerSide c S.coord 1) → ν y = 1)
    (hν0 : ∀ y, (points y).countP (· ∈ innerSide c S.coord 3) ≤ 1 → ν y = 0) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {x : SymmetricProductSpace D.Surface D.d} (hx : (x, q) ∈ G.source) (v : Fin D.d → ℂ)
    (b : Fin 1 → ℂ) :
    Scaling.scaleToI (θ + (1 - θ) * ν (G (x, q))) (Scaling.modelMap (P' s (G (x, q))))
        (pairDeriv G (x, q) (v, b)) =
      pairDeriv G (x, q) (Scaling.scaleToI θ (Scaling.modelMap (P s x)) v, Complex.I • b) := by
  have hxs := (hsrc (x, q)).1 hx
  have hq := h.mem_crossNbhd hxs
  have hone := congrFun (scaledPath_one_of_tamed hP' hs) (G (x, q))
  by_cases hxo : x ∈ outerTuples S.coord (t ^ 5)
  · obtain ⟨h1, h2⟩ := hθ
    obtain ⟨h3, h4⟩ := hν (G (x, q))
    have hr : θ + (1 - θ) * ν (G (x, q)) ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨hu, hu'⟩ := hP.isUnit_flatPath hs hr x
    have hb : Function.Bijective (pairDeriv (m := D.d + 1) (d := D.d) (n := 1) G (x, q)) :=
      ((Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn G hG hG' hx
        ).mfderivToContinuousLinearEquiv (by simp)).bijective
    refine (scaleToI_product (J := Scaling.modelMap (P s x)) hb
      (isComplexAt_outer h hval hxo hq).2 (hJ s hs x hx) hu hu' v b).trans ?_
    by_cases hsx : ∃ a ∈ points x, a ∈ (S.coord.coord 0).source
    · rw [hI s hs x hsx, Scaling.scaleToI_mulI, Scaling.scaleToI_mulI]
    · rw [hν0 _ ?_, mul_zero, add_zero]
      rw [hval, h.apply_outer x hxo _ hq, points_gluePoint, Multiset.countP_cons]
      have h0 : ((points x).map (oldMap c)).countP (· ∈ innerSide c S.coord 3) = 0 := by
        rw [Multiset.countP_eq_zero]
        intro z hz
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
        exact fun hz => hsx ⟨a, ha, ((h.shrunk.oldMap_mem_innerSide_iff
          (h.four_mul_le_cube.trans (by linarith [h.radii.2.2.2.2]))
            (h.shrunk.mem_oldMap_source fun h' => hsx ⟨a, ha, h'.1⟩)).1 hz).1⟩
      rw [h0]
      split_ifs <;> omega
  · have hsx : ∃ a ∈ points x, a ∈ (S.coord.coord 0).source := by
      simp only [outerTuples, mem_ofPred_eq, not_forall, not_not] at hxo
      obtain ⟨a, ha, w, hw, rfl⟩ := hxo
      exact ⟨_, ha, (S.coord.coord 0).map_target
        (h.shrunk.target₀ ▸ closedBall_subset_ball h.two_mul_lt hw)⟩
    rw [hν1 _ ?_, mul_one, add_sub_cancel, hI s hs x hsx, Scaling.scaleToI_mulI]
    · refine (DFunLike.congr_fun hone (pairDeriv (m := D.d + 1) G (x, q) (v, b))).trans ?_
      refine (hJ s hs x hx v b).trans ?_
      rw [hI s hs x hsx]
    · rw [hval]
      exact (h.countP_eq_two x hxo _ hxs).ge

omit hP hP' in
/-- **The path of a neck is joined to the complex structure** near the tori, such that the pairs
with a crossing of the torus are a crossed section of scaled paths. -/
theorem exists_isSectionHomotopy {i j : Fin 3} (hij : i ≠ j)
    (hP : (Δ.pairData i j hij).IsPath P) (hP' : (Δ'.pairData i j hij).IsPath P')
    {F : FramedTori (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {F' : FramedTori (d := D.d + 1)
      (torus (S := ModelSurface c) (d := D.d + 1)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (S := ModelSurface c) (d := D.d + 1)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))} {ϑ : ℝ} {η : ℂ}
    (hq : IsPairFrame G q ϑ η F F') :
    ∃ Q, IsSectionHomotopy ϑ (pairSection G q) (pairNormal G q η) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (S := ModelSurface c) (d := D.d + 1)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (S := ModelSurface c) (d := D.d + 1)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) P P' Q := by
  classical
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : CompactSpace (ModelSurface c) :=
    (modelMultiDiagram D c hc hdis T.isTorusSystem).isOfType.compactSpace
  have hT := isTamedPath_of_isPath hP
  have hT' := isTamedPath_of_isPath hP'
  have ht : 4 * t ^ 20 ≤ 1 := h.four_mul_le_cube.trans (by linarith [h.radii.2.2.2.2])
  obtain ⟨ν, hν, hνI, hν1, hν0, hνE⟩ := exists_sideCutoff h.shrunk ht
    (E := torus (S := ModelSurface c) (d := D.d + 1)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i) ∪
      torus (S := ModelSurface c) (d := D.d + 1)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) fun y hy => by
      rcases hy with hy | hy <;> exact ((S.isEdgeTuple hy).countP_innerSide h.toIsNeckCoordinate
        (ht.trans (by norm_num))).le
  set A := (Δ'.pairData i j hij).toNearlySymmetricData
  set θ := Real.smoothTransition
  have hθ : ∀ τ, θ τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hρI : ∀ τ y, θ τ + (1 - θ τ) * ν y ∈ Icc (0 : ℝ) 1 := fun τ y => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hθ τ, hνI y
    constructor <;> nlinarith
  refine ⟨fun τ => Scaling.scaledPath (fun _ y => θ τ + (1 - θ τ) * ν y) P', fun τ _ =>
    isTamedPath_of_isPath (A := Δ'.pairData i j hij)
      (Scaling.isNearlySymmetricPathFor_scaledPath A.diagonal_subset
      A.metric_mul_I hP' ?_ fun s _ y => hρI τ y),
    (continuous_scaledPath_cutoff hT' hν hνI).continuousOn, ?_, ?_, fun τ hτ => ?_⟩
  · exact (contMDiff_const.add ((contMDiff_const.mul hν).comp contMDiff_snd)).contMDiffOn
  · simp only [show θ 1 = 1 from Real.smoothTransition.one, sub_self, zero_mul, add_zero]
    rfl
  · filter_upwards [hνE] with y (hy : ν y = 0) s v
    show Scaling.scaleToI (θ 0 + (1 - θ 0) * ν y) (Scaling.modelMap (P' s y)) v = _
    simp only [show θ 0 = 0 from Real.smoothTransition.zero, hy, mul_zero, add_zero,
      Scaling.scaleToI_zero]
    rfl
  · exact hq.isCrossedSection hG hG' fun s hs x hx v b =>
      scaleToI_pairDeriv h hsrc hval hG hG' hT hT' hI hJ hνI hν1 hν0 (hθ τ) hs hx v b

end RefinedNotions.SignedNecks
