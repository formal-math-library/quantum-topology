/-
Curves with boundary on a brane have shifts along `Jν`.
-/
import Canon.Lemmas.Manifold.BoundaryExtension
import Canon.Lemmas.Manifold.ImmersionComposite
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.SkeinCount.Invariance.Linking
import Canon.Lemmas.SkeinCount.Shift.Velocity

/-!
# Shifts exist

The linking numbers of a curve with a brane are found by a shift of the curve along `Jν` near its
boundary.  The vectors `Jν` along the boundary are combinations of vector fields of the ambient
manifold, with coefficients that extend to the surface.  The flows of the fields shift the curve.

## Main results

* `SkeinsOnBranes.NodalMap.exists_isShift`: shifts of curves with boundary on a brane.
-/

open Filter Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes

section Boundary

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]

/-- A smooth function on the boundary of a compact bordered Riemann surface is the restriction of a
smooth function which vanishes off a given neighbourhood of the boundary. -/
theorem exists_boundary_extension {K : Set S} (hK : K ∈ 𝓝ˢ ((𝓡∂ 2).boundary S))
    {g : (𝓡∂ 2).boundary S → ℝ}
    (hg : letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
        Manifold.BoundaryChart.boundaryChartedSpace 2 S
      ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g) :
    ∃ G : S → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ G ∧ (∀ y : (𝓡∂ 2).boundary S, G y = g y) ∧
      ∀ p ∉ K, G p = 0 := by
  have : IsManifold (𝓡∂ 2) ∞ S := inferInstance
  obtain ⟨G, hG, hGg⟩ := Manifold.exists_contMDiff_boundary_extension (m := 1) hg
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 2) (n := ⊤)
    isOpen_interior.isClosed_compl
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp))
    (disjoint_compl_left_iff_subset.2 (subset_interior_iff_mem_nhdsSet.2 hK))
  refine ⟨fun p => χ p * G p, χ.contMDiff.mul hG, fun y => ?_, fun p hp => ?_⟩
  · exact (congrArg₂ (· * ·) (hχ1 y.2) (hGg y)).trans (one_mul _)
  · exact mul_eq_zero_of_left (hχ0 fun h => hp (interior_subset h)) _

/-- The boundary of a compact bordered Riemann surface has a smooth tangent vector field which runs
along it with the surface on the left. -/
theorem exists_boundary_vectorField
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S)}
    [IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S)]
    (hcs : Manifold.BoundaryStatement.ChartsRestrict (n := 2) cs)
    (o : Manifold.Orientation (𝓡∂ 2) S) (ho : ∀ p, o.toFun p = halfPlaneFrame.orientation) :
    ∃ e : ∀ y : (𝓡∂ 2).boundary S, TangentSpace (𝓡 1) y,
      ContMDiff (𝓡 1) (𝓡 1).tangent ∞
        (fun y => (⟨y, e y⟩ : TangentBundle (𝓡 1) ((𝓡∂ 2).boundary S))) ∧
      ∀ y, ∃ k : ℝ, 0 < k ∧
        mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).boundary S → S) y (e y) =
          k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have : CompactSpace ((𝓡∂ 2).boundary S) := Manifold.compactSpace_boundary
  have h1 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
  set w' := ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex (finCongr h1.symm)).orientation
    with hw'
  obtain ⟨oM, hoM⟩ := Manifold.exists_orientation_boundary_of_sign hcs o
    halfPlaneFrame.orientation (-w')
  obtain ⟨e, he, hpos⟩ := oM.exists_contMDiff_positive_vectorField h1
  refine ⟨e, he, fun y => ?_⟩
  obtain ⟨b, hb, hbo⟩ := hpos y
  let b' : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) := b
  have h2 : w' = (b'.reindex (finCongr h1.symm)).orientation :=
    (hbo.symm.trans (((hoM y).1 (ho y.1)).trans (neg_neg w'))).symm
  refine ⟨b' 0 0, ?_, ?_⟩
  · rw [hw', Basis.orientation_eq_iff_det_pos, Basis.det_reindex, Basis.coe_reindex,
      Function.comp_assoc] at h2
    simpa [Basis.det_apply, Basis.toMatrix_apply] using h2
  · rw [← hb]
    refine (Manifold.BoundaryChart.mfderiv_subtypeVal cs hcs y (b' 0)).trans (PiLp.ext fun k => ?_)
    fin_cases k <;> simp [Manifold.BoundaryStatement.insertZero]

end Boundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M} {s : P} {u : NodalMap E X}

/-- **Curves with boundary on the Lagrangian of a brane have shifts along `Jν`**, in each
neighbourhood of the boundary, if the boundary is nowhere tangent to the vector field. -/
theorem NodalMap.exists_isShift (hL : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s)))
    (hξ : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∀ m, B.map s m = u.toFun p →
      LinearIndependent ℝ ![u.partialDeriv p 1,
        (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))])
    {K : Set u.carrier} (hK : K ∈ 𝓝ˢ ((𝓡∂ 2).boundary u.carrier)) :
    ∃ Φ, u.IsShift B s K Φ := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary u.carrier) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 u.carrier
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary u.carrier) :=
    Manifold.BoundaryChart.isManifold_boundary 2 u.carrier
  have : CompactSpace ((𝓡∂ 2).boundary u.carrier) := Manifold.compactSpace_boundary
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 u.carrier
  have hval : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (Subtype.val : (𝓡∂ 2).boundary u.carrier → u.carrier) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := 2) cs hcs
  obtain ⟨e, he, hpos⟩ := exists_boundary_vectorField hcs u.orientation u.orientation_eq
  choose k hk hek using hpos
  -- the boundary as a curve in the Lagrangian
  choose c hc using fun y : (𝓡∂ 2).boundary u.carrier => hL y.2
  have hi := (B.isLagrangian s).1
  have hic : B.map s ∘ c = u.toFun ∘ Subtype.val := funext hc
  have huv : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ (u.toFun ∘ Subtype.val) := u.contMDiff_toFun.comp hval
  have hcm : ContMDiff (𝓡 1) IM ∞ c := Manifold.contMDiff_of_comp_immersion hi.contMDiff
    hi.injective_mfderiv (hi.isEmbedding.continuous_iff.2 (hic ▸ huv.continuous)) (hic ▸ huv)
  let a (y : (𝓡∂ 2).boundary u.carrier) : TangentSpace IM (c y) := mfderiv (𝓡 1) IM c y (e y)
  have ha : ContMDiff (𝓡 1) IM.tangent ∞ fun y => (⟨c y, a y⟩ : TangentBundle IM M) :=
    (hcm.contMDiff_tangentMap (m := ∞) le_rfl).comp he
  have hda (y : (𝓡∂ 2).boundary u.carrier) :
      (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) (c y) (a y)) = k y • u.partialDeriv y 1 := by
    have h1 := mfderiv_comp y (hi.contMDiff.mdifferentiableAt (by simp))
      (hcm.mdifferentiableAt (by simp))
    rw [hic, mfderiv_comp y (u.contMDiff_toFun.mdifferentiableAt (by simp))
      (hval.mdifferentiableAt (by simp))] at h1
    refine (DFunLike.congr_fun h1 (e y)).symm.trans ?_
    exact (congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun y) (hek y)).trans (map_smul _ _ _)
  have hli (y) : LinearIndependent ℝ ![a y, B.vectorField s (c y)] := by
    refine LinearIndependent.pair_iff.2 fun l m h => ?_
    have h1 := congrArg (mfderiv IM 𝓘(ℝ, E) (B.map s) (c y)) h
    rw [map_add, map_smul, map_smul, map_zero] at h1
    obtain ⟨h2, h3⟩ := LinearIndependent.pair_iff.1 (hξ y y.2 _ (hc y)) (l * k y) m (by
      rw [mul_smul, ← hda]
      exact h1)
    exact ⟨(mul_eq_zero.1 h2).resolve_right (hk y).ne', h3⟩
  obtain ⟨t, Y, β, hY, hYc, hβ, h⟩ := B.exists_velocity s ha hli
  choose G hG hGβ hGK using fun i => exists_boundary_extension hK (hβ i)
  obtain ⟨Φ, hΦ, hΦ0, hΦs, hΦ'⟩ :=
    Manifold.exists_motion_of_fields hY hYc u.contMDiff_toFun hG Finset.univ
  refine ⟨Φ, hΦ, hΦ0, fun t p hp => hΦs t p fun i _ => hGK i p hp, fun p hp => ?_⟩
  · obtain ⟨y, rfl⟩ : ∃ y : (𝓡∂ 2).boundary u.carrier, y.1 = p := ⟨⟨p, hp⟩, rfl⟩
    obtain ⟨ν, hν⟩ := B.exists_isUnitNormal s (hli y)
    refine ⟨c y, (k y)⁻¹ • a y, ν, hc y, ?_, hν.smul (inv_pos.2 (hk y)), fun w => ?_⟩
    · refine (map_smul (mfderiv IM 𝓘(ℝ, E) (B.map s) (c y)) _ _).trans ?_
      exact (congrArg ((k y)⁻¹ • ·) (hda y)).trans (inv_smul_smul₀ (hk y).ne' _)
    · refine Eq.trans ?_ (h y ν hν w)
      refine congrArg (fun V : E => (σ s).toFun (B.map s (c y)) ![_, V]) ((hΦ' y).trans ?_)
      exact Finset.sum_congr rfl fun i _ => by rw [hGβ, hc]

end SkeinsOnBranes
