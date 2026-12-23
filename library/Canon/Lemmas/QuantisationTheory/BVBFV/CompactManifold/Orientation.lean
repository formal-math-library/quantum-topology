/-
The orientation of the compactified configuration space of an oriented closed manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.CompactifiedIntegral
import Canon.Lemmas.Manifold.Integral.RealLinear
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.Manifold.Orientation.InteriorSign
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Main

/-!
# The orientation of the compactified configuration space

The compactified configuration space of an oriented closed manifold `N` is oriented as the power
`N^m`, whose open part of distinct points is its interior.  The integral of a smooth form over this
manifold with corners is the integral over the configurations of distinct points.

## Main definitions

* `QuantisationTheory.BVBFV.CompactifiedConfigurations.orientation`: the orientation.

## Main results

* `QuantisationTheory.BVBFV.CompactifiedConfigurations.existsUnique_orientation`
* `QuantisationTheory.BVBFV.CompactifiedConfigurations.configurationIntegral_eq`: the integrals.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function Module Set
open scoped Manifold ContDiff Topology
open Manifold.LocalCohomology (castForm castForm_apply integral_castForm)
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N] {e : EuclideanEmbedding n N}

namespace CompactifiedConfigurations

/-- The standard basis of the model space. -/
def modelBasis (n : ℕ) : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
    (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)

theorem modelBasis_apply (n : ℕ) (a : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    modelBasis n a = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 := by
  simp [modelBasis]

omit [CompactSpace N] [T2Space N] in
/-- The sign of the coordinate frame at a configuration is the product of those at its points. -/
theorem configurationSign_self (oN : Manifold.Orientation (𝓡 n) N) (x : Fin 0 → Empty)
    (y : Fin m → N) : configurationSign (emptyOrientation n) oN x x y y =
      ∏ i, oN.sign (modelBasis n).orientation (y i) := by
  rw [configurationSign, Fin.prod_univ_zero, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : (fun a => (tangentCoordChange (𝓡 n) (y i) (y i) (y i)
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1) :
        TangentSpace (𝓡 n) (y i))) =
      ⇑(show Basis _ ℝ (TangentSpace (𝓡 n) (y i)) from modelBasis n) :=
    funext fun a => (tangentCoordChange_self (mem_extChartAt_source (y i))).trans
      (modelBasis_apply n a).symm
  rw [h]
  by_cases ho : (modelBasis n).orientation = oN.toFun (y i)
  · exact (Manifold.frameSign_basis_of_eq ho).trans (Manifold.Orientation.sign_of_eq ho.symm).symm
  · exact (Manifold.frameSign_basis_of_ne ho).trans
      (Manifold.Orientation.sign_of_ne fun h => ho h.symm).symm

/-- The derivative of the points in the coordinates of the model space. -/
def rowDeriv (z : CompactifiedConfigurations e m) :
    EuclideanSpace ℝ (Fin (m * n)) →L[ℝ] EuclideanSpace ℝ (Fin (m * n)) :=
  (flatten n m : PowerVector n m →L[ℝ] EuclideanSpace ℝ (Fin (m * n))).comp (pointsDeriv z)

/-- The derivative of a point in the charts at another configuration. -/
def chartDeriv (z₀ z : CompactifiedConfigurations e m) (i : Fin m) :
    EuclideanSpace ℝ (Fin (m * n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  inTangentCoordinates (modelWithCornersEuclideanQuadrant (m * n)) (𝓡 n) id (points · i)
    (fun z => (show EuclideanSpace ℝ (Fin (m * n)) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderiv (modelWithCornersEuclideanQuadrant (m * n)) (𝓡 n) (points · i) z)) z₀ z

theorem chartDeriv_apply {z₀ z : CompactifiedConfigurations e m}
    (hz : z ∈ (chartAt (EuclideanQuadrant (m * n)) z₀).source) {i : Fin m}
    (hp : points z i ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (points z₀ i)).source)
    (v : EuclideanSpace ℝ (Fin (m * n))) : chartDeriv z₀ z i v =
      tangentCoordChange (𝓡 n) (points z i) (points z₀ i) (points z i) (pointsDeriv z
        (tangentCoordChange (modelWithCornersEuclideanQuadrant (m * n)) z₀ z z v) i) := by
  rw [chartDeriv, inTangentCoordinates_eq _ _ _ hz hp]
  rfl

/-- The derivative of the points in the charts at another configuration. -/
def chartRowDeriv (z₀ z : CompactifiedConfigurations e m) :
    EuclideanSpace ℝ (Fin (m * n)) →L[ℝ] EuclideanSpace ℝ (Fin (m * n)) :=
  (flatten n m : PowerVector n m →L[ℝ] EuclideanSpace ℝ (Fin (m * n))).comp
    (ContinuousLinearMap.pi (chartDeriv z₀ z))

theorem continuousAt_chartRowDeriv (z₀ : CompactifiedConfigurations e m) :
    ContinuousAt (chartRowDeriv z₀) z₀ :=
  continuousAt_const.clm_comp (continuousAt_clm_apply.2 fun _ => continuousAt_pi.2 fun i =>
    (((contMDiff_points i z₀).mfderiv_const (m := 0) (by simp)).continuousAt).clm_apply
      continuousAt_const)

theorem det_chartRowDeriv {z₀ z : CompactifiedConfigurations e m}
    (hz : z ∈ (chartAt (EuclideanQuadrant (m * n)) z₀).source)
    (hp : ∀ i, points z i ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (points z₀ i)).source) :
    (chartRowDeriv z₀ z).det = (∏ i, (tangentCoordChange (𝓡 n) (points z i) (points z₀ i)
      (points z i)).det) * ((rowDeriv z).det *
        (tangentCoordChange (modelWithCornersEuclideanQuadrant (m * n)) z₀ z z).det) := by
  have h : (chartRowDeriv z₀ z).toLinearMap = ((flatten n m).toLinearEquiv.toLinearMap ∘ₗ
      (LinearMap.pi fun i => (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        tangentCoordChange (𝓡 n) (points z i) (points z₀ i) (points z i)).toLinearMap ∘ₗ
          LinearMap.proj i) ∘ₗ (flatten n m).toLinearEquiv.symm.toLinearMap) ∘ₗ
      (rowDeriv z).toLinearMap ∘ₗ
        (tangentCoordChange (modelWithCornersEuclideanQuadrant (m * n)) z₀ z z).toLinearMap := by
    refine LinearMap.ext fun v => congrArg (flatten n m) (funext fun i => ?_)
    refine (chartDeriv_apply hz (hp i) v).trans ?_
    have h1 (x : EuclideanSpace ℝ (Fin (m * n))) : (flatten n m).toLinearEquiv.symm.toLinearMap
        ((rowDeriv z).toLinearMap x) = pointsDeriv z x := (flatten n m).symm_apply_apply _
    simp only [LinearMap.comp_apply, h1]
    rfl
  refine (congrArg LinearMap.det h).trans ?_
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_conj, LinearMap.det_pi]

theorem chartRowDeriv_self (z : CompactifiedConfigurations e m) :
    chartRowDeriv z z = rowDeriv z := by
  refine ContinuousLinearMap.ext fun v => congrArg (flatten n m) (funext fun i => ?_)
  refine (chartDeriv_apply (mem_chart_source _ z) (mem_chart_source _ _) v).trans ?_
  rw [tangentCoordChange_self (mem_extChartAt_source z)]
  exact tangentCoordChange_self (mem_extChartAt_source (points z i))

/-- At distinct points the derivative is invertible. -/
theorem det_rowDeriv_ne_zero {z : CompactifiedConfigurations e m} (hz : Injective (points z)) :
    (rowDeriv z).det ≠ 0 := by
  have h : Surjective (rowDeriv z) := (flatten n m).surjective.comp (surjective_pointsDeriv hz)
  exact (LinearEquiv.ofBijective (rowDeriv z).toLinearMap
    ⟨LinearMap.injective_iff_surjective.2 h, h⟩).isUnit_det'.ne_zero

/-- The sign at a configuration of distinct points of the orientation as a power, in the
coordinates of the model space. -/
def powerSign (oN : Manifold.Orientation (𝓡 n) N) (z : CompactifiedConfigurations e m) : ℝ :=
  (rowDeriv z).det * ∏ i, oN.sign (modelBasis n).orientation (points z i)

theorem eventually_powerSign (oN : Manifold.Orientation (𝓡 n) N)
    {z₀ : CompactifiedConfigurations e m} (hz₀ : Injective (points z₀)) :
    ∀ᶠ z in 𝓝 z₀, 0 < powerSign oN z * powerSign oN z₀ *
      (tangentCoordChange (modelWithCornersEuclideanQuadrant (m * n)) z z₀ z).det := by
  have hcont (i : Fin m) : ContinuousAt (fun z : CompactifiedConfigurations e m => points z i) z₀ :=
    (contMDiff_points i).continuous.continuousAt
  have hdet : ∀ᶠ z in 𝓝 z₀, 0 < (chartRowDeriv z₀ z).det * (rowDeriv z₀).det := by
    refine ((ContinuousLinearMap.continuous_det.continuousAt.comp
      (continuousAt_chartRowDeriv z₀)).mul continuousAt_const).eventually (lt_mem_nhds ?_)
    show 0 < (chartRowDeriv z₀ z₀).det * _
    rw [chartRowDeriv_self]
    exact mul_self_pos.2 (det_rowDeriv_ne_zero hz₀)
  filter_upwards [(chartAt (EuclideanQuadrant (m * n)) z₀).open_source.mem_nhds
    (mem_chart_source _ z₀), eventually_all.2 fun i => (hcont i).eventually
      ((chartAt (EuclideanSpace ℝ (Fin n)) (points z₀ i)).open_source.mem_nhds
        (mem_chart_source _ _)), eventually_all.2 fun i => (hcont i).eventually
          (oN.eventually_sign_mul_det_pos (modelBasis n).orientation (points z₀ i)), hdet]
    with z hz hp hs hd
  have h1 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => hs i
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at h1
  rw [det_chartRowDeriv hz hp] at hd
  have h2 := (mul_pos hd h1).trans_eq (mul_one _).symm
  rw [← Manifold.det_tangentCoordChange_mul_det (I := modelWithCornersEuclideanQuadrant (m * n))
    (mem_chart_source _ z) hz] at h2
  refine pos_of_mul_pos_left (b := ((∏ i, (tangentCoordChange (𝓡 n) (points z i) (points z₀ i)
    (points z i)).det) *
      (tangentCoordChange (modelWithCornersEuclideanQuadrant (m * n)) z₀ z z).det) ^ 2) ?_
    (sq_nonneg _)
  refine h2.trans_eq ?_
  unfold powerSign
  ring

/-- The dimension of the compactified configuration space. -/
theorem finrank_eq (n m : ℕ) :
    0 * (n + 1) + m * n = finrank ℝ (EuclideanSpace ℝ (Fin (m * n))) := by
  rw [finrank_euclideanSpace_fin, zero_mul, zero_add]

/-- Orientations are equal if a basis has the same sign for them. -/
theorem eq_of_frameSign_eq {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) {o o' : _root_.Orientation ℝ V ι}
    (h : Manifold.frameSign o b = Manifold.frameSign o' b) : o = o' := by
  by_cases ho : b.orientation = o <;> by_cases ho' : b.orientation = o'
  · exact ho.symm.trans ho'
  · rw [Manifold.frameSign_basis_of_eq ho, Manifold.frameSign_basis_of_ne ho'] at h
    norm_num at h
  · rw [Manifold.frameSign_basis_of_ne ho, Manifold.frameSign_basis_of_eq ho'] at h
    norm_num at h
  · exact ((b.orientation_eq_or_eq_neg o).resolve_left fun h => ho h.symm).trans
      ((b.orientation_eq_or_eq_neg o').resolve_left fun h => ho' h.symm).symm

/-- The standard basis of the power in the coordinates of the model space. -/
theorem flatten_configurationBasis (i : Fin (0 * (n + 1) + m * n)) :
    flatten n m (configurationBasis n 0 m i).2 =
      modelBasis (m * n) (Fin.cast (finrank_eq n m) i) := by
  rw [configurationBasis_apply, modelBasis_apply]
  rcases h : coordinateIndex n 0 m i with ⟨v, a⟩ | ⟨v, a⟩
  · exact v.elim0
  · have hi : Fin.cast finrank_euclideanSpace_fin (Fin.cast (finrank_eq n m) i) =
        finProdFinEquiv (v, a) := by
      rw [← Equiv.eq_symm_apply] at h
      ext
      simp [h, coordinateIndex]
    rw [hi]
    refine PiLp.ext fun l => ?_
    obtain ⟨⟨v', a'⟩, rfl⟩ := finProdFinEquiv.surjective l
    rw [flatten_apply]
    by_cases hv : v' = v
    · subst hv
      simp
    · simp [hv]

/-- At distinct points the frame of the power of the manifold comes from a basis. -/
theorem exists_basis {z : CompactifiedConfigurations e m} (hz : Injective (points z)) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m * n))))) ℝ
        (EuclideanSpace ℝ (Fin (m * n))),
      (∀ i, configurationDeriv (n := n) (modelWithCornersEuclideanQuadrant (m * n))
        (fun _ => (Fin.elim0 : Fin 0 → Empty)) points z (b (Fin.cast (finrank_eq n m) i)) =
          configurationBasis n 0 m i) ∧
      ∀ o, Manifold.frameSign o b = SignType.sign (rowDeriv z).det *
        Manifold.frameSign o (modelBasis (m * n)) := by
  have hs : Surjective (rowDeriv z) := (flatten n m).surjective.comp (surjective_pointsDeriv hz)
  let L := LinearEquiv.ofBijective (rowDeriv z).toLinearMap
    ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩
  refine ⟨(modelBasis (m * n)).map L.symm, fun i => Prod.ext (funext fun v => v.elim0)
    ((flatten n m).injective ?_), fun o => ?_⟩
  · rw [flatten_configurationBasis]
    exact L.apply_symm_apply _
  · have h1 : LinearMap.det (L.symm : EuclideanSpace ℝ (Fin (m * n)) →ₗ[ℝ] _) * (rowDeriv z).det =
        1 := L.det_symm_mul_det
    have h2 : ∀ a b : SignType, a * b = 1 → a = b := by decide
    have h3 : SignType.sign (LinearMap.det (L.symm : EuclideanSpace ℝ (Fin (m * n)) →ₗ[ℝ] _)) =
        SignType.sign (rowDeriv z).det := h2 _ _ (by rw [← sign_mul, h1, sign_one])
    rw [← h3]
    exact Manifold.frameSign_comp_basis o (modelBasis (m * n)) L.symm
      (left_ne_zero_of_mul_eq_one h1)

/-- **The orientation**: the compactified configuration space of an oriented closed manifold has
exactly one orientation which is that of the power of the manifold at distinct points. -/
theorem existsUnique_orientation (e : EuclideanEmbedding n N) (oN : Manifold.Orientation (𝓡 n) N)
    (m : ℕ) : ∃! o : Manifold.Orientation (modelWithCornersEuclideanQuadrant (m * n))
        (CompactifiedConfigurations e m),
      IsCompactification (finrank_eq n m) (emptyOrientation n) oN univ o (fun _ => Fin.elim0)
        points := by
  set I := modelWithCornersEuclideanQuadrant (m * n)
  set θ := (modelBasis (m * n)).orientation with hθ
  obtain ⟨o, ho⟩ := Manifold.Orientation.exists_of_interior_sign (I := I) θ
    (powerSign (e := e) (m := m) oN)
    fun z hz => eventually_powerSign oN ((isInteriorPoint_iff z).1 hz)
  refine existsUnique_of_exists_of_unique
    ⟨o, isOpen_univ, fun v => v.elim0, contMDiff_points, ⟨?_, ?_, ?_⟩, fun z hz => ?_⟩
    fun o₁ o₂ h₁ h₂ => Manifold.Orientation.eq_of_interior fun z hz => ?_
  · exact fun z hz => ⟨⟨fun v => v.elim0, (isInteriorPoint_iff z).1 hz, fun v => v.elim0⟩,
      mem_univ _⟩
  · exact fun z hz z' hz' h => (existsUnique_points_eq ((isInteriorPoint_iff z').1 hz')).unique
      (congrArg Prod.snd h) rfl
  · rintro ⟨x, y⟩ ⟨⟨-, hy, -⟩, -⟩
    obtain ⟨z, rfl, -⟩ := existsUnique_points_eq (e := e) hy
    exact ⟨z, (isInteriorPoint_iff z).2 hy, Prod.ext (Subsingleton.elim _ _) rfl⟩
  · have hp := (isInteriorPoint_iff z).1 hz
    obtain ⟨b, hb, hs⟩ := exists_basis hp
    refine ⟨fun i => b (Fin.cast (finrank_eq n m) i), fun i => (hb i).trans
      (configurationFrame_self_eq _ _ i).symm, ?_⟩
    have hprod : (∏ i, oN.sign (modelBasis n).orientation (points z i)) = 1 ∨
        (∏ i, oN.sign (modelBasis n).orientation (points z i)) = -1 :=
      Finset.prod_induction _ (fun x : ℝ => x = 1 ∨ x = -1)
        (by rintro _ _ (rfl | rfl) (rfl | rfl) <;> norm_num) (Or.inl rfl) fun i _ => by
          unfold Manifold.Orientation.sign
          split_ifs <;> simp
    refine (hs (o.toFun z)).trans ?_
    rw [configurationSign_self, ho z hz, powerSign]
    have h1 : Manifold.frameSign θ (modelBasis (m * n)) = 1 := Manifold.frameSign_basis_of_eq rfl
    have h2 : Manifold.frameSign (-θ) (modelBasis (m * n)) = -1 :=
      Manifold.frameSign_basis_of_ne (Module.Ray.ne_neg_self _)
    rcases hprod with h | h <;> rcases lt_or_gt_of_ne (det_rowDeriv_ne_zero hp) with hd | hd <;>
      simp [h, hd, hd.not_gt, h1, h2]
  · obtain ⟨b, hb, -⟩ := exists_basis ((isInteriorPoint_iff z).1 hz)
    obtain ⟨w₁, hw₁, hs₁⟩ := h₁.exists_frame z hz
    obtain ⟨w₂, hw₂, hs₂⟩ := h₂.exists_frame z hz
    obtain rfl : w₁ = w₂ := funext fun i => (h₁.bijective hz).1 ((hw₁ i).trans (hw₂ i).symm)
    obtain rfl : w₁ = fun i => b (Fin.cast (finrank_eq n m) i) := funext fun i =>
      (h₁.bijective hz).1 ((hw₁ i).trans ((configurationFrame_self_eq _ _ i).trans (hb i).symm))
    exact eq_of_frameSign_eq b (hs₁.trans hs₂.symm)

/-- **The orientation** of the compactified configuration space as the power of the manifold. -/
def orientation (oN : Manifold.Orientation (𝓡 n) N) :
    Manifold.Orientation (modelWithCornersEuclideanQuadrant (m * n))
      (CompactifiedConfigurations e m) :=
  (existsUnique_orientation e oN m).choose

theorem isCompactification (e : EuclideanEmbedding n N) (oN : Manifold.Orientation (𝓡 n) N) :
    IsCompactification (finrank_eq n m) (emptyOrientation n) oN univ (orientation (e := e) oN)
      (fun _ => Fin.elim0) points :=
  (existsUnique_orientation e oN m).choose_spec.1

/-- **The integral over the compactified configuration space** of a smooth form is the integral over
the configurations of distinct points. -/
theorem configurationIntegral_eq (e : EuclideanEmbedding n N) (oN : Manifold.Orientation (𝓡 n) N)
    {θ : (z : CompactifiedConfigurations e m) →
      TangentSpace (modelWithCornersEuclideanQuadrant (m * n)) z [⋀^Fin (m * n)]→L[ℝ] ℝ}
    (hθ : Manifold.IsSmoothForm (modelWithCornersEuclideanQuadrant (m * n)) θ)
    {G : (Fin m → N) → (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℝ}
    (hG : ∀ z, Injective (points z) → ∀ v, θ z v = G (points z) fun r =>
      (0, pointsDeriv z (v (Fin.cast (by rw [zero_mul, zero_add]) r)))) :
    configurationIntegral (emptyOrientation n) oN (fun _ y w => (G y w : ℂ)) =
      (Manifold.integral (modelWithCornersEuclideanQuadrant (m * n)) (orientation oN) θ : ℝ) := by
  have h : m * n = 0 * (n + 1) + m * n := by rw [zero_mul, zero_add]
  refine ((isCompactification e oN).configurationIntegral_eq
    (α := fun z => Complex.ofRealCLM.compContinuousAlternatingMap (castForm h θ z)) (fun c v => ?_)
    (fun z hz v => ?_) fun _ _ h => absurd (mem_univ _) h).2.trans ?_
  · exact Complex.continuous_ofReal.comp_continuousOn
      ((hθ.continuousInCharts _ c (v ∘ Fin.cast h)).congr fun z _ => castForm_apply h θ z _)
  · exact congrArg Complex.ofReal ((castForm_apply h θ z v).trans
      ((hG z ((isInteriorPoint_iff z).1 hz) _).trans
        (congrArg (G (points z)) (funext fun r => Prod.ext (funext fun v => v.elim0) rfl))))
  · rw [Manifold.integral_compReal, integral_castForm]
    rfl

end CompactifiedConfigurations

end QuantisationTheory.BVBFV

end
