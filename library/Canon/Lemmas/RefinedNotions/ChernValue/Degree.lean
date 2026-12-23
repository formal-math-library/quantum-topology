/-
Twice the degree of a vector field is the value of the first Chern class on a fibre.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernRecursion
import Canon.Lemmas.Manifold.CircleLattice.SphereMap
import Canon.Lemmas.RefinedNotions.ChernValue.FibreIntegral
import Canon.Lemmas.RefinedNotions.ChernValue.PlaneField
import Canon.Lemmas.RefinedNotions.ChernValue.SphereNumber
import Canon.Lemmas.RefinedNotions.ChernValue.SurfaceValue
import Canon.SeibergWitten.TuraevClass

/-!
# The degree of a vector field and the first Chern class

Let `V` be a field of planes transverse to a vector field `u` of a framed three-manifold.  The value
of its first Chern class on the fibre of a map `θ` to the circle is twice the degree of the map
`(θ, u / |u|)` to `S¹ × S²`.

## Main results

* `RefinedNotions.two_mul_degree_eq`.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Bundle Manifold Module Set
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {V : Y → Type} [∀ y, AddCommGroup (V y)] [∀ y, Module ℂ (V y)] [∀ y, TopologicalSpace (V y)]
  [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
  {o : Manifold.Orientation (𝓡 3) Y} {oS : Manifold.Orientation (𝓡 2) S}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {Φ : ∀ y, V y →ₗ[ℝ] TangentSpace (𝓡 3) y}
  {φ : singularCocyclesB ℤ Y ℤ 2} {θ : Y → ℂ} {ζ : ℂ} {j : C(S, Y)} {z : singularChain S 2}

/-- Twice the degree is the value of the first Chern class on the fibre. -/
theorem two_mul_degree_eq {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ y, u y ≠ 0) (hΦ : IsPlaneField o u Φ)
    (hφ : IsChernClass ℂ V 1 (Submodule.Quotient.mk φ))
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ y, ‖θ y‖ = 1)
    (hj : IsOrientedFibre o oS θ ζ j) (hz : IsFundamentalCycle oS z) :
    2 * SeibergWitten.IsTuraevClass.degree o he θ u =
      Finsupp.linearCombination ℤ φ.1 (singularChainPush 2 j z) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  obtain ⟨c', hc', -⟩ := existsUnique_isChernClass (F := ℂ) (V := sphereTangent.Fiber)
    .of_compactSpace 1
  obtain ⟨φ₀, rfl⟩ := Submodule.Quotient.mk_surjective _ c'
  obtain ⟨y, hy⟩ := exists_isFundamentalCycle_of_compactSpace (sphereOrientation 2)
    finrank_euclideanSpace_fin
  set n := directionMap he hu hu0
  have hns : ContMDiff (𝓡 3) (𝓡 2) ∞ n := contMDiff_directionMap he hu hu0
  have hs := CircleLattice.contMDiff_ofLp_coe
  -- the form on the sphere with the value of the class
  have e1 : ((Finsupp.linearCombination ℤ φ₀.1 y : ℤ) : ℝ) = Manifold.integral (𝓡 2)
      (sphereOrientation 2) ((2 * Real.pi)⁻¹ • CircleLattice.areaForm) := by
    rw [linearCombination_sphereTangent hy hc',
      LocalCohomology.integral_smul_form _ _ _ finrank_euclideanSpace_fin.symm,
      CircleLattice.integral_areaForm]
    field_simp
    norm_num
  -- its pull-back is the form of the field
  have e2 : pullback (𝓡 3) (𝓡 2) n ((2 * Real.pi)⁻¹ • CircleLattice.areaForm) =
      SeibergWitten.detChernForm he u := by
    rw [SeibergWitten.detChernForm_eq_pullback he u
      ((SeibergWitten.contMDiff_direction he u hu hu0).mdifferentiable (by simp)), pullback_smul,
      CircleLattice.areaForm, ← pullback_comp (hs.mdifferentiable (by simp))
        (hns.mdifferentiable (by simp))]
    rfl
  have e3 : pullback (𝓡 2) (𝓡 2) (n.comp j) ((2 * Real.pi)⁻¹ • CircleLattice.areaForm) =
      pullback (𝓡 2) (𝓡 3) j (SeibergWitten.detChernForm he u) := by
    rw [← e2, ← pullback_comp (hns.mdifferentiable (by simp))
      (hj.contMDiff.mdifferentiable (by simp))]
    rfl
  have hd := SeibergWitten.contMDiff_direction he u hu hu0
  have e4 := ((linearCombination_push_eq_integral (sphereOrientation 2) oS
    ((SeibergWitten.isSmoothForm_solidAngle.pullback hs).const_smul _) hy e1 hz (g := n.comp j)
      (hns.comp hj.contMDiff)).trans (congrArg _ e3)).trans (integral_wedgeOne_angularForm_eq hj hθ
        h1 (SeibergWitten.isSmoothForm_detChernForm he u hd)
          (SeibergWitten.extDeriv_detChernForm he u hu0 hd)).symm
  -- the two classes are the same
  have e5 := hΦ.isChernClass_eq_map he hu hu0 ho hφ hc'
  rw [singularCohomologyB.map_mk] at e5
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_mk_iff.1 e5)
  have e6 : Finsupp.linearCombination ℤ (singularCoboundary ℤ Y ℤ 1 η)
      (singularChainPush 2 j z) = 0 := by
    rw [linearCombination_singularCoboundary_eq (R := ℤ), singularChainBoundary_singularChainPush,
      hz.boundary_eq_zero, map_zero, map_zero]
  rw [hη, linearCombination_sub_cochain, sub_eq_zero] at e6
  have e7 : SeibergWitten.IsHalfChernClass.halfChernForm he u =
      (2 : ℝ)⁻¹ • SeibergWitten.detChernForm he u := rfl
  rw [SeibergWitten.IsTuraevClass.degree, e7, wedgeOne_smul_right,
    LocalCohomology.integral_smul_form _ _ _ finrank_euclideanSpace_fin.symm,
    mul_inv_cancel_left₀ two_ne_zero, ← e4, singularChainPush_comp, e6]
  exact congrArg _ (linearCombination_singularCochainMap_eq (R := ℤ) 2 n φ₀.1 _).symm

end RefinedNotions
