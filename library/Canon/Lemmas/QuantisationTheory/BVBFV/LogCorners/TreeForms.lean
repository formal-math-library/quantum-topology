/-
Propagators and forms with logarithmic corners in the coordinates of a model tree.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Lift
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTreePair
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTreeScale
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.TreeLogarithms

/-!
# Forms in the coordinates of a model tree

A form smooth on the blown-up two-point space, pulled back by two of the positions, is smooth at
admissible coordinates, scales zero included: it has no logarithm.  A form with logarithmic
corners of selected points placed in a Euclidean space is smooth up to the logarithms of the
relative scales of the tree.

## Main results

* `QuantisationTheory.BVBFV.contDiffOn_pairPull`: an edge between distinct points.
* `QuantisationTheory.BVBFV.ModelTree.exists_edge_extension`: an edge.
* `QuantisationTheory.BVBFV.ModelTree.isLogSmoothOn_log_clusterScale`: the logarithm of a scale.
* `QuantisationTheory.BVBFV.ModelTree.isLogSmoothOn_corners`: a form with logarithmic corners.
-/

open Set Filter Function
open FieldTheoryResults.BVBFV BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Distinct

variable {n q : ℕ} {P : PolarisedManifold n} {η : P.PairForm q}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U s : Set X} {z : X → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}

/-- Along pairs of distinct points, in any two charts, the pull-back of a form smooth on the
two-point space is smooth. -/
theorem contDiffOn_pairPull (hη : IsSmoothOnTwoPoints P η) (x₀ : P.M × P.M) (hU : IsOpen U)
    (hsU : s ⊆ U) (hz : ContDiffOn ℝ ∞ z U)
    (hoff : ∀ x ∈ s, z x ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀).target ∧
      ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀).symm (z x)).1 ≠
        ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀).symm (z x)).2) :
    ContDiffOn ℝ ∞ (fun x => (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀ η
      (z x)).compContinuousLinearMap (fderiv ℝ z x)) s :=
  Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    (((hη.1 x₀).comp (hz.mono hsU) hoff).prodMk
      ((hz.fderiv_of_isOpen hU (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).mono hsU))

end Distinct

namespace ModelTree

variable {P : Type*} [DecidableEq P] [Fintype P] {wall : Finset P} (𝒯 : ModelTree P wall) {n : ℕ}

/-- The logarithm of the relative scale of a cluster of the tree. -/
def scaleLog (B : {B // B ∈ 𝒯.nodes}) (c : TreeCoords P n) : ℝ :=
  Real.log (c.1 B.1)

omit [Fintype P] in
/-- Near coordinates with positive scales the scales are positive. -/
theorem eventually_scales_pos {c : TreeCoords P n} (ht : ∀ B ∈ 𝒯.nodes, 0 < c.1 B) :
    ∀ᶠ c' in 𝓝 c, ∀ B ∈ 𝒯.nodes, 0 < c'.1 B :=
  (Finset.eventually_all _).2 fun B hB =>
    (((continuous_apply B).comp continuous_fst).tendsto c).eventually (lt_mem_nhds (ht B hB))

/-- **An edge**: a form smooth on the two-point space pulled back by two positions in a chart,
translated horizontally, is smooth at admissible coordinates, scales zero included. -/
theorem exists_edge_extension {Q : PolarisedManifold n} {q : ℕ} {η : Q.PairForm q}
    (hη : IsSmoothOnTwoPoints Q η) (x₀ : Q.M) {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v 0 = 0)
    {i j : P} (hij : i ≠ j) :
    ∃ φ : TreeCoords P n → TreeCoords P n [⋀^Fin q]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ φ {c | 𝒯.IsAdmissible c ∧
        𝒯.position c i - v ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
        𝒯.position c j - v ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target} ∧
      ∀ c, 𝒯.IsAdmissible c → 𝒯.position c i - v ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target →
        𝒯.position c j - v ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target →
        (∀ B ∈ 𝒯.nodes, 0 < c.1 B) → φ c =
          (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η
            (𝒯.position c i - v, 𝒯.position c j - v)).compContinuousLinearMap
              (fderiv ℝ (fun c' => (𝒯.position c' i - v, 𝒯.position c' j - v)) c) := by
  obtain ⟨F, hF⟩ := hη.2 x₀
  let C : TreeCoords P n → NearbyPair n := fun c =>
    ((𝒯.pairCoords i j c).1 - horizontalPart v, (𝒯.pairCoords i j c).2)
  have hC : ContDiff ℝ ∞ C :=
    ((𝒯.contDiff_pairCoords i j).fst.sub contDiff_const).prodMk (𝒯.contDiff_pairCoords i j).snd
  have hmap : ∀ c, nearbyPairMap (C c) = (𝒯.position c i - v, 𝒯.position c j - v) := fun c => by
    have h : (WithLp.toLp 2 (Fin.cons 0 fun a => ((𝒯.pairCoords i j c).1 - horizontalPart v) a) :
          EuclideanSpace ℝ (Fin (n + 1))) =
        (WithLp.toLp 2 (Fin.cons 0 fun a => (𝒯.pairCoords i j c).1 a) :
          EuclideanSpace ℝ (Fin (n + 1))) - v := by
      ext l
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [hv]
      · simp [horizontalPart]
    have e := 𝒯.nearbyPairMap_pairCoords (n := n) i j c
    simp only [nearbyPairMap, Prod.mk.injEq] at e
    simp only [nearbyPairMap, C, h, ← e.1, ← e.2, Prod.mk.injEq]
    constructor <;> abel
  have hdom : ∀ c, 𝒯.IsAdmissible c → 𝒯.position c i - v ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target →
      𝒯.position c j - v ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target → C c ∈ nearbyPairDomain Q x₀ :=
    fun c hc hi hj => by
      refine ⟨𝒯.ratio_nonneg hc.1, 𝒯.ratio_nonneg hc.1, hc.2.2 i j hij,
        𝒯.offset_apply_zero_nonneg hc (by simp) rfl, ?_, 𝒯.pairCoords_height_or_scale hc i j,
        ?_, ?_⟩
      · show (0 : ℝ) ≤ ((𝒯.pairCoords i j c).2.2.1 +
          (𝒯.pairCoords i j c).2.2.2.1 • (𝒯.pairCoords i j c).2.2.2.2) 0
        rw [𝒯.pairCoords_second]
        exact 𝒯.offset_apply_zero_nonneg hc (by simp) rfl
      · rwa [hmap]
      · rwa [hmap]
  refine ⟨nearbyPull F C, ?_, fun c hc hi hj ht => ?_⟩
  · exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hF.1.comp hC.contDiffOn fun c hc => hdom c hc.1 hc.2.1 hc.2.2).prodMk
        (hC.fderiv_right (m := ∞) (by simp)).contDiffOn)
  · rw [nearbyPull_eq_of_pos hF (hC.differentiable (by simp) c) (hdom c hc hi hj)
        (𝒯.pairCoords_scales_pos i j ht).1 (𝒯.pairCoords_scales_pos i j ht).2, hmap c,
      show nearbyPairMap ∘ C = fun c' => (𝒯.position c' i - v, 𝒯.position c' j - v) from
        funext hmap]

variable {D m : ℕ} {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin D)} {g : Fin m → P}

/-- The logarithm of the scale of selected points is smooth up to the logarithms of the relative
scales. -/
theorem isLogSmoothOn_log_clusterScale (hf : ContDiff ℝ ∞ f) (hg : Injective g)
    {S : Finset (Fin m)} (hS : 2 ≤ S.card) :
    IsLogSmoothOn 𝒯.scaleLog {c | 𝒯.IsAdmissible c ∧ 𝒯.Separates f g c}
      {c : TreeCoords P n | (𝒯.IsAdmissible c ∧ 𝒯.Separates f g c) ∧ ∀ B ∈ 𝒯.nodes, 0 < c.1 B}
      fun c => Real.log (clusterScale (𝒯.placedPoints f g c) S) := by
  refine (isLogSmoothOn_sum_add (Finset.univ.filter fun B : {B // B ∈ 𝒯.nodes} =>
    hullCluster wall g S ≤ B.1) (g := fun c => Real.log (clusterScale (𝒯.hullShape f g S c) S))
    fun c hc => (𝒯.contDiffAt_log_clusterScale_hullShape hf hc.1 hg hc.2 hS).contDiffWithinAt).congr
    fun c hc => ?_
  rw [𝒯.log_clusterScale_eq hf hc.1.1 hc.2 hg hc.1.2 hS]
  congr 1
  refine (Finset.sum_bij (fun B _ => B.1) (fun B hB => ?_) (fun B _ B' _ h => Subtype.ext h)
    (fun B hB => ?_) fun B _ => rfl).symm
  · exact Finset.mem_filter.2 ⟨B.2, (Finset.mem_filter.1 hB).2⟩
  · exact ⟨⟨B, (Finset.mem_filter.1 hB).1⟩, by simpa using (Finset.mem_filter.1 hB).2, rfl⟩

/-- **A form with logarithmic corners in tree coordinates**: a sum of monomials in the logarithms
of the scales times smooth forms pulled back along the blow-up map is smooth up to the logarithms
of the relative scales. -/
theorem isLogSmoothOn_corners (hf : ContDiff ℝ ∞ f) (hg : Injective g) {q J : ℕ}
    (p : Fin J → Finset (Fin m) → ℕ)
    (Θ : Fin J → BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ)
    (hΘ : ∀ k, ContDiff ℝ ∞ (Θ k)) :
    IsLogSmoothOn 𝒯.scaleLog {c | 𝒯.IsAdmissible c ∧ 𝒯.Separates f g c}
      {c : TreeCoords P n | (𝒯.IsAdmissible c ∧ 𝒯.Separates f g c) ∧ ∀ B ∈ 𝒯.nodes, 0 < c.1 B}
      fun c => ∑ k, logarithmicMonomial (𝒯.placedPoints f g c) (p k) •
        (Θ k (blowupMap (𝒯.placedPoints f g c))).compContinuousLinearMap
          ((fderiv ℝ blowupMap (𝒯.placedPoints f g c)).comp
            (fderiv ℝ (𝒯.placedPoints f g) c)) := by
  refine IsLogSmoothOn.finsetSum _ fun k _ => (isLogSmoothOn_logarithmicMonomial
    (fun S hS => 𝒯.isLogSmoothOn_log_clusterScale hf hg hS) (p k)).smul
      ((isLogSmoothOn_of_contDiffOn (F := fun c => (Θ k (𝒯.treeBlowup f g c)).compContinuousLinearMap
        (fderiv ℝ (𝒯.treeBlowup f g) c)) fun c hc => ?_).congr fun c hc => ?_)
  · have hB := 𝒯.contDiffAt_treeBlowup hf hc.1 hg hc.2
    exact (Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp c
      (((hΘ k).contDiffAt.comp c hB).prodMk (hB.fderiv_right (m := ∞) (by simp)))).contDiffWithinAt
  · obtain ⟨⟨hadm, hsep⟩, ht⟩ := hc
    have hev : 𝒯.treeBlowup f g =ᶠ[𝓝 c] blowupMap ∘ 𝒯.placedPoints f g :=
      (𝒯.eventually_scales_pos ht).mono fun c' hc' => (𝒯.blowupMap_eq_treeBlowup hf hc').symm
    have hinj : Injective (𝒯.placedPoints f g c) := fun a b hab => by
      by_contra hne
      exact (hsep a b hne).1 (fun h => hne (hg (𝒯.position_injective hadm ht h))) hab
    have hpl : DifferentiableAt ℝ (𝒯.placedPoints f g) c :=
      (contDiff_pi.2 fun a => hf.comp (𝒯.contDiff_position (g a))).differentiable (by simp) c
    rw [← fderiv_comp c ((contDiffAt_blowupMap hinj).differentiableAt (by simp)) hpl, hev.fderiv_eq,
      ← 𝒯.blowupMap_eq_treeBlowup hf ht]

end ModelTree

end QuantisationTheory.BVBFV

end
