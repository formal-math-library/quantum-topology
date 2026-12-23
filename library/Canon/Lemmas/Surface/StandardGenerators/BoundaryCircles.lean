/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.BoundaryDirection
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.CircleMaps
import Canon.Surface.CompactOriented
import Canon.Surface.StandardGenerators

/-!
# The boundary circles of a compact oriented surface, positively parametrised

Every component of the boundary of a compact oriented smooth surface is the range of a smooth
injective map of the circle, counterclockwise running in the direction of the boundary
orientation: an outward vector followed by the velocity is a positive basis.

## Main statements

* `Surface.CompactOriented.exists_positive_boundaryCircles`: `r` such circles for a surface with
  `r` boundary circles.
-/

open Set Function Metric Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- The boundary of a surface of type `(g, n, p)`, as `n` pairwise disjoint embedded circles. -/
theorem IsOfType.exists_boundary_curves_cover {S : Type*} [TopologicalSpace S] {g n p : ℕ}
    (hS : IsOfType S g n p) :
    ∃ b : Fin n → C(Circle, S), (∀ i, Injective (b i)) ∧
      (Pairwise fun i j => Disjoint (range (b i)) (range (b j))) ∧
      (⋃ i, range (b i)) = {x | ¬ IsPlanarAt x} := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := hS
  have hsph : ∀ z : Circle, circlePlane z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (norm_circlePlane z)
  have hmem : ∀ j z, D j (circlePlane z) ∈
      ((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard g)))ᶜ := fun j z =>
    circles_subset_compl_discs D P (fun j => (hD j).injective) hdisj hDP
      (mem_iUnion.2 ⟨j, circlePlane z, hsph z, rfl⟩)
  have hT2 : T2Space (standard g) := inferInstance
  have hiff : ∀ x, ¬ IsPlanarAt x ↔ (e x : standard g) ∈ ⋃ j, D j '' sphere 0 1 := fun x => by
    rw [← isPlanarAt_homeomorph_iff e]
    exact @not_isPlanarAt_compl_discs_iff (standard g) _ hT2 _ D (P : Set (standard g)) (fun y => StandardModel.exists_chart g y)
      (fun j => (hD j).continuous) P.finite_toSet (e x)
  have hcircle : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 = range circlePlane :=
    range_circlePlane.symm
  refine ⟨fun j => ⟨fun z => e.symm ⟨D j (circlePlane z), hmem j z⟩,
    e.symm.continuous.comp (((hD j).continuous.comp continuous_circlePlane).subtype_mk _)⟩,
    fun i z w h => ?_, fun i j hij => ?_, ?_⟩
  · exact injective_circlePlane ((hD i).injective (congrArg Subtype.val (e.symm.injective h)))
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have h1 : D j (circlePlane w) = D i (circlePlane z) :=
      congrArg Subtype.val (e.symm.injective hw)
    exact disjoint_left.1 (hdisj hij) ⟨_, sphere_subset_closedBall (hsph z), rfl⟩
      ⟨_, sphere_subset_closedBall (hsph w), h1⟩
  · ext x
    simp only [mem_iUnion, mem_range, ContinuousMap.coe_mk, mem_ofPred_eq]
    rw [hiff, mem_iUnion]
    constructor
    · rintro ⟨j, z, rfl⟩
      exact ⟨j, circlePlane z, hsph z, by rw [e.apply_symm_apply]⟩
    · rintro ⟨j, u, hu, hux⟩
      rw [hcircle] at hu
      obtain ⟨z, rfl⟩ := hu
      exact ⟨j, z, (e.symm_apply_eq).2 (Subtype.ext hux)⟩

/-- A vector tangent to the edge of the half-plane and an orientation of the plane: if the vector
points in the positive direction for the outward normal first, then an outward vector followed by
it is a positive basis. -/
theorem exists_outward_basis {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {x : S} (hx : (𝓡∂ 2).IsBoundaryPoint x) {a : ℝ}
    (ha : a ≠ 0)
    (τ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (hτ : τ = ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation ↔ a < 0) :
    ∃ e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      Manifold.IsOutwardPointing (𝓡∂ 2) x (e ⟨0, by simp⟩) ∧
        e ⟨1, by simp⟩ = a • EuclideanSpace.single 1 1 ∧ e.orientation = τ := by
  set hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  set w := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr hn.symm) with hw
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![-EuclideanSpace.single 0 1, a • EuclideanSpace.single 1 1]
  have hv : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det v = -a := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, v]
  obtain ⟨hli, hspan⟩ := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.is_basis_iff_det (v := v)).2
    (by rw [hv]; exact isUnit_iff_ne_zero.2 (neg_ne_zero.2 ha))
  set B := Basis.mk hli hspan.ge with hB
  refine ⟨B.reindex (finCongr hn.symm), ?_, ?_, ?_⟩
  · rw [Basis.reindex_apply, Manifold.isOutwardPointing_iff_apply_zero_neg]
    refine ⟨hx, ?_⟩
    have h0 : (finCongr hn.symm).symm ⟨0, by simp⟩ = (0 : Fin 2) := rfl
    rw [h0, hB, Basis.mk_apply]
    simp [v]
  · have h1 : (finCongr hn.symm).symm ⟨1, by simp⟩ = (1 : Fin 2) := rfl
    rw [Basis.reindex_apply, h1, hB, Basis.mk_apply]
    simp [v]
  · have hdet : w.det (B.reindex (finCongr hn.symm)) = -a := by
      rw [hw, Basis.det_reindex, Basis.coe_reindex, comp_assoc, Equiv.symm_comp_self, comp_id,
        hB, Basis.coe_mk, hv]
    rcases _root_.Orientation.eq_or_eq_neg τ w.orientation (Fintype.card_fin _) with h | h
    · rw [h, eq_comm, Basis.orientation_eq_iff_det_pos, hdet]
      exact neg_pos.2 (hτ.1 h)
    · rw [h]
      refine (w.orientation_ne_iff_eq_neg _).1 fun hh => ?_
      rw [eq_comm, Basis.orientation_eq_iff_det_pos] at hh
      rw [hdet, neg_pos] at hh
      exact Module.Ray.ne_neg_self w.orientation ((hτ.2 hh).symm.trans h)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **The positively parametrised boundary circles.**  A compact oriented surface with `r`
boundary circles has `r` injective maps of the circle onto its boundary components such that the
curves `t ↦ c (exp (2π i t))` are positive boundary circles. -/
theorem CompactOriented.exists_positive_boundaryCircles {g r : ℕ} (σ : CompactOriented S g r) :
    ∃ c : Fin r → C(Circle, S), (∀ j, Injective (c j)) ∧
      (∀ j z, ¬ IsPlanarAt (c j z)) ∧
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (⋃ j, range (c j)) = (𝓡∂ 2).boundary S ∧
      ∀ j, IsPositiveBoundaryCircle σ.orientation
        fun t : ℝ => c j (Circle.exp (2 * Real.pi * t)) := by
  classical
  have := σ.isOfType.t2Space
  have := σ.isOfType.compactSpace
  obtain ⟨b, hbi, hbd, hbcov⟩ := σ.isOfType.exists_boundary_curves_cover
  have hbdry : (𝓡∂ 2).boundary S = {x | ¬ IsPlanarAt x} := by
    ext x
    show (𝓡∂ 2).IsBoundaryPoint x ↔ ¬ IsPlanarAt x
    rw [isPlanarAt_iff_isInteriorPoint (I := 𝓡∂ 2) finrank_euclideanSpace_fin,
      ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, not_not]
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := Manifold.BoundaryChart.isManifold_boundary 2 S
  have : CompactSpace ((𝓡∂ 2).boundary S) := Manifold.compactSpace_boundary
  have : LocallyConnectedSpace ((𝓡∂ 2).boundary S) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S
  set w' := ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation with hw'
  set w := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation with hw
  obtain ⟨oM, hoM⟩ := Manifold.exists_orientation_boundary_of_sign hcs σ.orientation w w'
  have hbB : ∀ j z, b j z ∈ (𝓡∂ 2).boundary S := fun j z => by
    rw [hbdry, ← hbcov]
    exact mem_iUnion.2 ⟨j, z, rfl⟩
  -- the component of the circle `b j`
  let p : Fin r → (𝓡∂ 2).boundary S := fun j => ⟨b j 1, hbB j 1⟩
  let U : Fin r → TopologicalSpace.Opens ((𝓡∂ 2).boundary S) := fun j =>
    ⟨connectedComponent (p j), isOpen_connectedComponent⟩
  have : ∀ j, CompactSpace (U j) := fun j =>
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ∀ j, ConnectedSpace (U j) := fun j =>
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hφ : ∀ j, ∃ φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ U j,
      circleOrientation.Preserves (oM.restrictOpens (U j)) φ := fun j =>
    Manifold.exists_diffeomorph_circle_preserves finrank_euclideanSpace_fin _
  choose φ hφ using hφ
  let c : Fin r → C(Circle, S) := fun j =>
    ⟨fun z => ((φ j z : (𝓡∂ 2).boundary S) : S),
      continuous_subtype_val.comp (continuous_subtype_val.comp (φ j).continuous)⟩
  have hrange : ∀ j, range (c j) = range (b j) ∧
      range (c j) = connectedComponentIn ((𝓡∂ 2).boundary S) (b j 1) := by
    intro j
    have h1 : range (c j) = connectedComponentIn ((𝓡∂ 2).boundary S) (b j 1) := by
      rw [connectedComponentIn_eq_image (hbB j 1)]
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨(φ j z).1, (φ j z).2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(φ j).symm ⟨y, hy⟩,
          congrArg (fun u : U j => ((u : (𝓡∂ 2).boundary S) : S)) ((φ j).apply_symm_apply _)⟩
    refine ⟨?_, h1⟩
    have hsub : range (b j) ⊆ range (c j) := by
      rw [h1]
      exact (isConnected_range (b j).continuous).isPreconnected.subset_connectedComponentIn
        ⟨1, rfl⟩ (range_subset_iff.2 (hbB j))
    -- an injective map of the circle into a circle is onto
    refine Subset.antisymm ?_ hsub
    have hmemU : ∀ z, (⟨b j z, hbB j z⟩ : (𝓡∂ 2).boundary S) ∈ U j := fun z => by
      have hz : b j z ∈ connectedComponentIn ((𝓡∂ 2).boundary S) (b j 1) := by
        rw [← h1]; exact hsub ⟨z, rfl⟩
      rw [connectedComponentIn_eq_image (hbB j 1)] at hz
      obtain ⟨y, hy, hyz⟩ := hz
      exact (show y = ⟨b j z, hbB j z⟩ from Subtype.ext hyz) ▸ hy
    let u : C(Circle, Circle) := ⟨fun z => (φ j).symm ⟨⟨b j z, hbB j z⟩, hmemU z⟩,
      (φ j).symm.continuous.comp (((b j).continuous.subtype_mk _).subtype_mk _)⟩
    have hu : Surjective u := Circle.surjective_of_continuous_of_injective u.continuous fun z z' h =>
      hbi j (congrArg (fun v : U j => ((v : (𝓡∂ 2).boundary S) : S)) ((φ j).symm.injective h))
    rintro _ ⟨z, rfl⟩
    obtain ⟨z', hz'⟩ := hu z
    refine ⟨z', ?_⟩
    have := congrArg (fun v : U j => ((v : (𝓡∂ 2).boundary S) : S)) (congrArg (φ j) hz')
    simpa [u, c] using this
  refine ⟨c, fun j z z' h => (φ j).injective (Subtype.ext (Subtype.ext h)),
    fun j z => hbdry.le (φ j z).1.2, fun i j hij => ?_, ?_, fun j => ?_⟩
  · show Disjoint (range (c i)) (range (c j))
    rw [(hrange i).1, (hrange j).1]
    exact hbd hij
  · rw [hbdry, ← hbcov]
    exact iUnion_congr fun j => (hrange j).1
  · -- the curve and its velocity
    set f : ℝ → (𝓡∂ 2).boundary S := fun t => (φ j (Circle.exp (2 * Real.pi * t))).1 with hf
    have hexp : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (2 * Real.pi * t) :=
      contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
    have hfs : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ f :=
      contMDiff_subtype_val.comp ((φ j).contMDiff.comp hexp)
    have hγ : (fun t : ℝ => c j (Circle.exp (2 * Real.pi * t))) = Subtype.val ∘ f := rfl
    refine ⟨hγ ▸ (Manifold.BoundaryChart.contMDiff_subtypeVal cs hcs).comp hfs,
      fun t => by
        show c j (Circle.exp (2 * Real.pi * (t + 1))) = _
        rw [mul_add, mul_one, Circle.exp_add_two_pi],
      ?_, (f 0).2, ?_, fun t => ?_⟩
    · intro s hs t ht hst
      have h1 : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) :=
        (φ j).injective (Subtype.ext (Subtype.ext hst))
      rcases FundamentalGroup.eq_or_of_exp_eq (t := ⟨s, hs.1, hs.2.le⟩)
        (t' := ⟨t, ht.1, ht.2.le⟩) h1 with h | ⟨-, h⟩ | ⟨h, -⟩
      · exact congrArg Subtype.val h
      · exact absurd (congrArg Subtype.val h) ht.2.ne
      · exact absurd (congrArg Subtype.val h) hs.2.ne
    · show range (fun t : ℝ => c j (Circle.exp (2 * Real.pi * t))) =
        connectedComponentIn _ (c j (Circle.exp (2 * Real.pi * 0)))
      have hsurj : Surjective fun t : ℝ => Circle.exp (2 * Real.pi * t) := fun z => by
        obtain ⟨s, hs⟩ := Circle.exp_surjective z
        exact ⟨s / (2 * Real.pi), by
          show Circle.exp _ = z
          rw [mul_div_cancel₀ _ (by positivity), hs]⟩
      rw [show range (fun t : ℝ => c j (Circle.exp (2 * Real.pi * t))) = range (c j) from
        hsurj.range_comp (c j), (hrange j).2]
      exact connectedComponentIn_eq ((hrange j).2 ▸ ⟨_, rfl⟩)
    · -- the velocity along the boundary
      set z := Circle.exp (2 * Real.pi * t) with hz
      set v : EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ) (𝓡 1) f t (1 : ℝ) with hv
      have hvel : (mfderiv 𝓘(ℝ) (𝓡∂ 2) (Subtype.val ∘ f) t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
          (v 0) • EuclideanSpace.single 1 1 := by
        rw [mfderiv_comp t
          ((Manifold.BoundaryChart.contMDiff_subtypeVal cs hcs).mdifferentiableAt (by simp))
          (hfs.mdifferentiableAt (by simp))]
        refine (Manifold.BoundaryChart.mfderiv_subtypeVal cs hcs (f t) v).trans ?_
        refine PiLp.ext fun i => ?_
        show (Manifold.BoundaryStatement.insertZero 2 v : EuclideanSpace ℝ (Fin 2)) i =
          (v 0 • EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) i
        fin_cases i <;> simp [Manifold.BoundaryStatement.insertZero]
      -- it is a positive multiple of the image of the counterclockwise vector
      obtain ⟨A, hA, hAo⟩ := hφ j z
      set A' : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := A with hA'
      have hvA : v = (2 * Real.pi) • A' (circleTangent z) := by
        have h1 := mfderiv_comp t ((φ j).contMDiff.mdifferentiableAt (x := z) (by simp))
          (hexp.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ) (𝓡 1)
            (fun t : ℝ => Circle.exp (2 * Real.pi * t)) t)
        have h2 := mfderiv_comp t
          ((contMDiff_subtype_val (n := ∞) (U := U j)).mdifferentiableAt (by simp))
          (((φ j).contMDiff.comp hexp).mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ) (𝓡 1)
            (φ j ∘ fun t : ℝ => Circle.exp (2 * Real.pi * t)) t)
        have h3 : (mfderiv 𝓘(ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * Real.pi * t)) t (1 : ℝ) :
            EuclideanSpace ℝ (Fin 1)) = (2 * Real.pi) • Manifold.circleExpVelocity
              (2 * Real.pi * t) := by
          have hlin' : HasFDerivAt (fun s : ℝ => 2 * Real.pi * s)
              (ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.pi)) t := by
            refine HasDerivAt.hasFDerivAt ?_
            simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
          have hlin := hlin'.hasMFDerivAt
          rw [show (fun t : ℝ => Circle.exp (2 * Real.pi * t)) =
              Circle.exp ∘ fun s : ℝ => 2 * Real.pi * s from rfl,
            ((Manifold.mdifferentiableAt_circleExp _).hasMFDerivAt.comp t hlin).mfderiv]
          refine Eq.trans ?_ (Manifold.mfderiv_circleExp_apply _ (2 * Real.pi))
          show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp _
            (ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.pi) (1 : ℝ)) = _
          rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        have h4 : (circleTangent z : EuclideanSpace ℝ (Fin 1)) =
            Manifold.circleExpVelocity (2 * Real.pi * t) :=
          (circleTangent_exp _).trans (one_smul _ _)
        rw [hv, show f = Subtype.val ∘ (φ j ∘ fun t : ℝ => Circle.exp (2 * Real.pi * t)) from rfl,
          h2, h1, Manifold.mfderiv_opens_subtype_val]
        refine Eq.trans ?_ (map_smul A' (2 * Real.pi) _)
        rw [h4, ← h3]
        exact (hA _).symm
      -- the sign of the counterclockwise vector
      have hpos : (oM.toFun (f t) = w' ↔ 0 < (A' (circleTangent z)) 0) := by
        have hb : @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
            (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))) (oM.toFun (f t))
            (((circleFrame z).map A').reindex
              (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation := by
          refine (hAo.symm.trans ?_)
          simp [circleOrientation, hA']
          rfl
        rw [hb, hw']
        refine eq_comm.trans ((Basis.orientation_eq_iff_det_pos _ _).trans ?_)
        rw [Basis.det_reindex, Basis.coe_reindex, comp_assoc]
        simp [Basis.det_apply, Basis.toMatrix_apply]
        rw [show ((circleFrame z).map A') 0 = A' (circleTangent z) from
          congrArg A' (circleFrame_apply z 0)]
      have hne : v 0 ≠ 0 := by
        intro h0
        have : v = 0 := by ext i; fin_cases i; simpa using h0
        rw [hvA, smul_eq_zero] at this
        exact this.elim (by positivity) fun h =>
          circleTangent_ne_zero z (A'.map_eq_zero_iff.1 h)
      have hτ : (σ.orientation.toFun (f t).1 : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) = w ↔ v 0 < 0 := by
        have hv0 : v 0 = 2 * Real.pi * (A' (circleTangent z)) 0 := by rw [hvA]; simp
        constructor
        · intro h
          refine lt_of_le_of_ne (not_lt.1 fun hgt => ?_) hne
          have h1 : oM.toFun (f t) = w' := hpos.2 (by
            rw [hv0] at hgt
            exact (pos_iff_pos_of_mul_pos hgt).1 (by positivity))
          exact Module.Ray.ne_neg_self w' (h1.symm.trans ((hoM (f t)).1 h))
        · intro h
          by_contra hne'
          have h1 := hpos.1 ((hoM (f t)).2 hne')
          have : 0 < v 0 := by rw [hv0]; positivity
          linarith
      obtain ⟨e, he0, he1, heo⟩ := exists_outward_basis (x := (f t).1) (f t).2 hne _ hτ
      exact ⟨e, he0, he1.trans hvel.symm, heo⟩

end Surface
