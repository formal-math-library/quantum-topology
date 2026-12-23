/-
Isomorphic curves have the same chain hits.
-/
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism
import Canon.Lemmas.SkeinCount.Stability.Transfer

/-!
# Isomorphisms and chain hits

A biholomorphism keeps the complex orientation at interior points, as a complex linear map of
the line has positive determinant.  So isomorphic curves have equal counts of chain hits.

## Main results

* `SkeinsOnBranes.NodalMap.preservesAt_of_isBiholomorphism`: the orientation is kept.
* `SkeinsOnBranes.NodalMap.Isomorphic.chainHits_eq`: the counts agree.
-/

open scoped Manifold Topology ContDiff
open Set Filter Function Manifold Module EuclideanHalfSpace

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

namespace NodalMap

/-- The complex coordinate of the model plane of a surface with boundary. -/
private def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ⟨v 1, v 0⟩
      invFun := fun z => WithLp.toLp 2 ![z.im, z.re]
      map_add' := fun v w => by apply Complex.ext <;> simp
      map_smul' := fun r v => by apply Complex.ext <;> simp
      left_inv := fun v => PiLp.ext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩
      right_inv := fun z => by apply Complex.ext <;> simp })

/-- A complex linear map of the line, not zero, has positive real determinant. -/
private theorem det_restrictScalars_pos {g : ℂ →L[ℂ] ℂ} (hg : g 1 ≠ 0) :
    0 < LinearMap.det (g.restrictScalars ℝ).toLinearMap := by
  have hmul : ∀ z, g z = z * g 1 := fun z => by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_restrictScalars']
  rw [hmul Complex.I]
  have := Complex.normSq_pos.2 hg
  rw [Complex.normSq_apply] at this
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  linarith

variable (u v : NodalMap E X)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A biholomorphism keeps the orientation at interior points. -/
theorem preservesAt_of_isBiholomorphism {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier}
    (he : BorderedRiemannSurface.IsBiholomorphism e) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).interior u.carrier) :
    u.orientation.PreservesAt v.orientation e p := by
  set c := chartAt (EuclideanHalfSpace 2) p with hc
  set d := chartAt (EuclideanHalfSpace 2) (e p) with hd
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) e p with hD
  set z₀ := extChartAt (𝓡∂ 2) p p with hz₀
  have hmd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e p := e.mdifferentiable (by simp) p
  have hF : HasFDerivAt (writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p e) D z₀ :=
    hmd.hasMFDerivAt.2.hasFDerivAt (mem_interior_iff_mem_nhds.1 hp)
  set g : ℂ → ℂ := toComplex ∘ (d ∘ e ∘ c.symm) ∘ ofComplex with hg
  have hgF : g = planeEquiv ∘ writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p e ∘ planeEquiv.symm :=
    funext fun z => by apply Complex.ext <;> rfl
  have hgd : HasFDerivAt g (((planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp D).comp
      (planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) (planeEquiv z₀) := by
    rw [hgF]
    exact HasFDerivAt.comp (g := planeEquiv ∘ writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p e) (planeEquiv z₀)
      ((planeEquiv.symm_apply_apply z₀).symm ▸ planeEquiv.hasFDerivAt.comp z₀ hF)
      planeEquiv.symm.hasFDerivAt
  have hS : {z : ℂ | 0 < z.im ∧ ofComplex z ∈ c.target ∩ c.symm ⁻¹' (e ⁻¹' d.source)} ∈
      𝓝 (planeEquiv z₀) := by
    have hpos : 0 < (planeEquiv z₀).im := by
      have h1 := mem_interior_iff_mem_nhds.2 (mem_interior_iff_mem_nhds.1 hp)
      rw [interior_range_modelWithCornersEuclideanHalfSpace] at h1
      exact h1
    have hopen : IsOpen (c.target ∩ c.symm ⁻¹' (e ⁻¹' d.source)) :=
      c.isOpen_inter_preimage_symm (d.open_source.preimage e.continuous)
    refine inter_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos)
      ((hopen.preimage continuous_ofComplex).mem_nhds ?_)
    have h0 : ofComplex (planeEquiv z₀) = c p := ofComplex_toComplex (c p)
    rw [mem_preimage, h0]
    refine ⟨c.map_source (mem_chart_source _ p), ?_⟩
    rw [mem_preimage, mem_preimage, c.left_inv (mem_chart_source _ p)]
    exact mem_chart_source _ (e p)
  have hgC : DifferentiableAt ℂ g (planeEquiv z₀) :=
    (he.1.2 c (chart_mem_atlas _ p) d (chart_mem_atlas _ (e p))).differentiableAt hS
  obtain ⟨g', hg'⟩ := hgC
  have heq := hgd.unique (hg'.restrictScalars ℝ)
  let T := (e.mfderivToContinuousLinearEquiv (by simp) p).toLinearEquiv
  have hbij : Bijective D := (e.mfderivToContinuousLinearEquiv (by simp) p).bijective
  have hne : g' 1 ≠ 0 := fun h0 => by
    have h1 : D (planeEquiv.symm 1) = 0 := by
      have := DFunLike.congr_fun heq 1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.coe_restrictScalars', h0] at this
      exact planeEquiv.injective (this.trans (map_zero planeEquiv).symm)
    have h2 := hbij.1 (h1.trans (map_zero D).symm)
    exact one_ne_zero (planeEquiv.symm.injective (h2.trans (map_zero planeEquiv.symm).symm))
  have hdet : 0 < LinearMap.det D.toLinearMap := by
    have h1 := det_restrictScalars_pos hne
    rw [← heq] at h1
    rwa [← LinearMap.det_conj D.toLinearMap planeEquiv.toLinearEquiv]
  let TA : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective D.toLinearMap hbij
  refine ⟨TA, fun w => rfl, ?_⟩
  rw [u.orientation_eq, v.orientation_eq]
  exact (Orientation.reindex_finCongr_self TA.finrank_eq _).trans
    ((_root_.Orientation.map_eq_iff_det_pos _ TA (Fintype.card_fin _)).2 hdet)

variable {u v} (B : BraneFamily σ IM M)

/-- Isomorphic curves have the same count of chain hits off a set. -/
theorem Isomorphic.chainHits_eq (h : u.Isomorphic v) (s : ℝ) (O : Set X) :
    chainHits u B u.toFun s univ O = chainHits v B v.toFun s univ O := by
  obtain ⟨e, he, huv, -⟩ := h
  have hcomp : u.toFun = v.toFun ∘ e := funext fun p => (huv p).symm
  refine finsum_mem_eq_of_bijOn (fun x : u.carrier × B.Chain => (e x.1, x.2)) ⟨?_, ?_, ?_⟩
    fun x hx => ?_
  · rintro ⟨p, w⟩ ⟨hi, -, hO⟩
    exact ⟨(BorderedRiemannSurface.apply_mem_interior_iff e p).2 hi, trivial, by rwa [huv]⟩
  · rintro ⟨p, w⟩ - ⟨q, w'⟩ - h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (e.injective h1) h2
  · rintro ⟨y, w⟩ ⟨hi, -, hO⟩
    obtain ⟨p, rfl⟩ := e.surjective y
    exact ⟨(p, w), ⟨(BorderedRiemannSurface.apply_mem_interior_iff e p).1 hi, trivial,
      by rwa [← huv]⟩, rfl⟩
  · rw [hcomp, intersectionSign_comp_of_preservesAt (e.mdifferentiable (by simp) _)
      ((v.contMDiff_toFun _).mdifferentiableAt (by simp))
      (preservesAt_of_isBiholomorphism u v he hx.1)]

end NodalMap

end SkeinsOnBranes
