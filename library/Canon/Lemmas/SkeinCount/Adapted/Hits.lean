/-
The points of a model piece of a curve on the chain of a brane, with their signs.
-/
import Canon.Lemmas.SkeinCount.Adapted.Chain
import Canon.Lemmas.SkeinCount.Adapted.Sign
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Points of a model piece on the chain

In an adapted chart a transverse curve which is a model `f` meets the chain in its interior
exactly at the parameters with `y₁ = y₂ = 0 ≠ y₃`, once each.  The sign there is the sign of the
Jacobian of `(y₁, y₂)` times `-sgn y₃`.

## Main statements

* `SkeinsOnBranes.NodalMap.finsum_chain_hits_eq_zero`: no such parameter, no contribution.
* `SkeinsOnBranes.NodalMap.exists_chain_hit`: one hit of the chain by a map of the curve.
* `SkeinsOnBranes.NodalMap.existsUnique_chain_hit`, `SkeinsOnBranes.NodalMap.finsum_chain_hits_eq`:
  one parameter, one pair of points, with this sign.
-/

open Set Module Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ} {U : Set X}
  {Φ : X → Fin 3 → ℂ} {u : NodalMap E X} {ι : Type} {D : Set ℂ} {f : ι → ℂ → Fin 3 → ℂ}

/-- The Jacobian of `(y₁, y₂)` on a plane. -/
theorem det_normalPart_comp (T : ℂ →L[ℝ] (Fin 3 → ℂ)) :
    (normalPart.comp T).det =
      (T 1 0).im * (T Complex.I 1).im - (T Complex.I 0).im * (T 1 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    normalPart_apply]

namespace NodalMap

/-- The value of the chart of a half-plane surface as a complex number. -/
private def halfPlaneCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (0 : Fin 2)).smulRight Complex.I

private theorem toComplex_eq (v : EuclideanHalfSpace 2) :
    EuclideanHalfSpace.toComplex v = halfPlaneCLM v.val := by
  apply Complex.ext <;> simp [EuclideanHalfSpace.toComplex, halfPlaneCLM]

private theorem mfderiv_extChartAt_center {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) p) p v = v := by
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt
      (mem_chart_source (EuclideanHalfSpace 2) p),
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
      (mem_chart_source (EuclideanHalfSpace 2) p)]
  exact (tangentBundleCore (𝓡∂ 2) S).coordChange_self (achart (EuclideanHalfSpace 2) p) p
    (mem_chart_source (EuclideanHalfSpace 2) p) v

/-- An interior point of a transverse curve over an adapted chart which lies on the chain is off
the Lagrangian: there the height is not zero. -/
theorem im_two_ne_zero (h : B.IsAdaptedChart s U Φ) (hu : u.IsTransverse B s) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).interior u.carrier) (hpU : u.toFun p ∈ U) {w : B.Chain}
    (hw : u.toFun p = B.chainMap s w) :
    (Φ (u.toFun p) 0).im = 0 ∧ (Φ (u.toFun p) 1).im = 0 ∧ (Φ (u.toFun p) 2).im ≠ 0 := by
  have hcl := h.2.2.2.2.2.2.1 w (hw ▸ hpU)
  rw [← hw] at hcl
  refine ⟨hcl.1, hcl.2.1, fun h2 => (hu.2.2 p ⟨hp, notMem_empty _⟩).1 ?_⟩
  refine (h.2.2.2.2.1 _ hpU).2 fun i => ?_
  fin_cases i
  exacts [hcl.1, hcl.2.1, h2]

/-- Without a parameter off `ℝ³` on `{y₁ = y₂ = 0}` the model piece does not meet the chain in
the interior. -/
theorem ne_chainMap_of_model (h : B.IsAdaptedChart s U Φ) (hu : u.IsTransverse B s)
    (hD : u.IsModelPiece U Φ D f)
    (hf : ∀ i, ∀ z ∈ D, (f i z 0).im = 0 → (f i z 1).im = 0 → (f i z 2).im = 0)
    (p : u.carrier) (hp : p ∈ (𝓡∂ 2).interior u.carrier) (hpU : u.toFun p ∈ U) (w : B.Chain) :
    u.toFun p ≠ B.chainMap s w := by
  intro hw
  obtain ⟨h0, h1, h2⟩ := im_two_ne_zero h hu hp hpU hw
  obtain ⟨ψ, -, hcov, hψ⟩ := hD
  obtain ⟨i, z, hz, rfl⟩ : ∃ i, p ∈ ψ i '' D := mem_iUnion.1 (hcov.symm ▸ hpU)
  rw [(hψ i).2.1 z hz] at h0 h1 h2
  exact h2 (hf i z hz h0 h1)

open scoped Classical in
/-- Without a parameter off `ℝ³` on `{y₁ = y₂ = 0}` the model piece adds nothing to the
intersection with the chain. -/
theorem finsum_chain_hits_eq_zero (h : B.IsAdaptedChart s U Φ) (hu : u.IsTransverse B s)
    (hD : u.IsModelPiece U Φ D f)
    (hf : ∀ i, ∀ z ∈ D, (f i z 0).im = 0 → (f i z 1).im = 0 → (f i z 2).im = 0) :
    (∑ᶠ q ∈ {q : u.carrier × B.Chain | u.toFun q.1 ∈ U},
      if q.1 ∈ (𝓡∂ 2).interior u.carrier then
        B.chainWeight q.2 * Manifold.intersectionSign u.orientation B.chainOrientation
          B.ambientOrientation u.toFun (B.chainMap s) q.1 q.2
      else 0) = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero fun q hq => ?_
  split_ifs with hp
  · rw [Manifold.intersectionSign_of_ne (ne_chainMap_of_model h hu hD hf q.1 hp hq q.2), mul_zero]
  · rfl

/-- **One hit of the chain.**  A map `v` of the surface of `u` hits the chain at the points of the
chart with `y₁ = y₂ = 0 ≠ y₃`, with the sign of the Jacobian of `(y₁, y₂)` in a positive
parametrisation `θ` times `-sgn y₃`. -/
theorem exists_chain_hit (h : B.IsAdaptedChart s U Φ) {v : u.carrier → X} {θ : ℂ → u.carrier}
    {z₀ : ℂ} (hθ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ θ z₀)
    (hdet : 0 < LinearMap.det ((fderiv ℝ (EuclideanHalfSpace.toComplex ∘
      chartAt (EuclideanHalfSpace 2) (θ z₀) ∘ θ) z₀ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
    (hv : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) v (θ z₀)) (hU : v (θ z₀) ∈ U)
    (h0 : normalPart (Φ (v (θ z₀))) = 0) (h2 : (Φ (v (θ z₀)) 2).im ≠ 0) :
    ∃ w, v (θ z₀) = B.chainMap s w ∧ (∀ w', v (θ z₀) = B.chainMap s w' → w' = w) ∧
      B.chainWeight w * Manifold.intersectionSign u.orientation B.chainOrientation
          B.ambientOrientation v (B.chainMap s) (θ z₀) w =
        ((SignType.sign (fderiv ℝ (fun z => normalPart (Φ (v (θ z)))) z₀).det *
          -SignType.sign (Φ (v (θ z₀)) 2).im : SignType) : ℤ) := by
  classical
  rw [normalPart_apply] at h0
  set p := θ z₀
  obtain ⟨w, hw, hwu⟩ := h.isPointChart.existsUnique_chainMap hU (congrArg Complex.re h0)
    (congrArg Complex.im h0) h2
  refine ⟨w, hw.symm, fun w' hw' => hwu w' hw'.symm, ?_⟩
  have hcU : B.chainMap s w ∈ U := hw.symm ▸ hU
  rw [(h.2.2.2.2.2.2.1 w hcU).2.2.1, one_mul]
  -- the linear maps at the pair
  obtain ⟨L, hL, hLo⟩ := h.isPointChart.exists_linearEquiv hU
  have hθd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) θ z₀ := hθ.mdifferentiableAt (by simp)
  let Dθ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) θ z₀
  have hG := ((h.isPointChart.mdifferentiableAt hU).comp p hv).comp z₀ hθd
  have hdf : ∀ x : ℂ, L (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v p (Dθ x)) =
      fderiv ℝ ((Φ ∘ v) ∘ θ) z₀ x := by
    intro x
    rw [← mfderiv_eq_fderiv, mfderiv_comp z₀ ((h.isPointChart.mdifferentiableAt hU).comp p hv) hθd,
      mfderiv_comp p (h.isPointChart.mdifferentiableAt hU) hv]
    exact hL _
  have hdn : fderiv ℝ (fun z => normalPart (Φ (v (θ z)))) z₀ =
      normalPart.comp (fderiv ℝ ((Φ ∘ v) ∘ θ) z₀) :=
    (normalPart.hasFDerivAt.comp z₀ hG.differentiableAt.hasFDerivAt).fderiv
  have hχ : ∀ x : ℂ, fderiv ℝ (EuclideanHalfSpace.toComplex ∘
      chartAt (EuclideanHalfSpace 2) p ∘ θ) z₀ x = halfPlaneCLM (Dθ x) := by
    intro x
    have heq : EuclideanHalfSpace.toComplex ∘ chartAt (EuclideanHalfSpace 2) p ∘ θ =
        halfPlaneCLM ∘ extChartAt (𝓡∂ 2) p ∘ θ := funext fun z => toComplex_eq _
    rw [heq, ← mfderiv_eq_fderiv]
    have hed : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (extChartAt (𝓡∂ 2) p) (θ z₀) := mdifferentiableAt_extChartAt (mem_chart_source _ _)
    rw [mfderiv_comp z₀ halfPlaneCLM.mdifferentiableAt (hed.comp z₀ hθd),
      mfderiv_comp z₀ hed hθd, ContinuousLinearMap.mfderiv_eq]
    exact congrArg halfPlaneCLM (mfderiv_extChartAt_center p (Dθ x))
  -- a positive frame of the surface
  let e₂ : Fin 2 → ℂ := ![1, Complex.I]
  let c₂ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (Equiv.swap 0 1)
  have hpos : 0 < c₂.det fun i => Dθ (e₂ i) := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI] at hdet
    refine lt_of_lt_of_eq hdet ?_
    rw [Matrix.det_fin_two, Basis.det_apply, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Basis.toMatrix_apply, c₂, e₂, Complex.coe_basisOneI,
      Complex.coe_basisOneI_repr, hχ, halfPlaneCLM]
  obtain ⟨hli, hsp⟩ := c₂.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hpos.ne')
  let bA : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := Basis.mk hli hsp.ge
  have hna : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hnb : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hV : 2 + 4 = finrank ℝ (Fin 3 → ℂ) := by
    rw [finrank_real_of_complex, finrank_fin_fun]
  have hA : (bA.reindex (finCongr hna.symm)).orientation = u.orientation.toFun p := by
    refine Eq.trans ?_ (u.orientation_eq p).symm
    have hc : halfPlaneFrame = c₂.reindex (finCongr hna.symm) := by
      apply Basis.eq_of_apply_eq
      intro i
      simp [halfPlaneFrame, c₂, Basis.reindex_apply]
    rw [hc, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
    refine lt_of_lt_of_eq hpos (congrArg c₂.det (funext fun i => ?_))
    simp [bA]
  let oB : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) := B.chainOrientation.toFun w
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) := ⟨⟨0, by omega⟩⟩
  let bB' := (finBasis ℝ (EuclideanSpace ℝ (Fin 4))).adjustToOrientation oB
  let bB : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := bB'.reindex (finCongr hnb)
  have hB : (bB.reindex (finCongr hnb.symm)).orientation = B.chainOrientation.toFun w := by
    change _ = oB
    rw [← (finBasis ℝ (EuclideanSpace ℝ (Fin 4))).orientation_adjustToOrientation oB]
    refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
    simp [bB, bB', Basis.reindex_apply]
  let q : Fin 4 → Fin 3 → ℂ := fun j => L (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) w (bB j))
  let Dc : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ) :=
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (chainCoord ∘ Φ ∘ B.chainMap s) w
  have hq : ∀ j, q j = chainSection (Dc (bB j)) := fun j => by
    refine (hL _).trans (Eq.trans ?_
      (h.isPointChart.chainSection_mfderiv_chainCoord hcU (bB j)).symm)
    have key : ∀ x : X, x = B.chainMap s w → ∀ e : E,
        (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ x e) =
          (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.chainMap s w) e) := by
      rintro x rfl e
      rfl
    exact key _ hw.symm _
  rw [Manifold.intersectionSign_eq_sign_det hna hnb hV bA bB hA hB complexFrame L hLo hw.symm,
    hdn, det_normalPart_comp]
  congr 1
  rw [det_complexFrame_eq_mul hV (fun i => L (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v p (bA i))) q
    (fun j => by rw [hq j]; exact chainSection_im_zero _)
    (fun j => by rw [hq j]; exact chainSection_im_one _), sign_mul]
  have hmat : (Matrix.of fun i j : Fin 4 => ![(q j 2).im, (q j 0).re, (q j 1).re, (q j 2).re] i) =
      (Pi.basisFun ℝ (Fin 4)).toMatrix fun j => Dc (bB j) := by
    ext i j
    rw [Matrix.of_apply, Basis.toMatrix_apply, Pi.basisFun_repr, ← chainCoord_apply, hq j,
      chainCoord_chainSection]
  congr 1
  · rw [Matrix.det_fin_two]
    simp [bA, hdf, e₂]
  · rw [hmat, ← Basis.det_apply]
    refine (h.sign_det_chainCoord hcU ?_ bB hB).trans ?_
    · rwa [hw]
    · rw [hw]

/-- One parameter off `ℝ³` on `{y₁ = y₂ = 0}`: the model piece meets the chain in its interior in
one pair of points, of weight times sign the sign of the Jacobian of `(y₁, y₂)` times `-sgn y₃`. -/
theorem existsUnique_chain_hit (h : B.IsAdaptedChart s U Φ) (hu : u.IsTransverse B s)
    (hD : u.IsModelPiece U Φ D f) {i₀ : ι} {z₀ : ℂ} (hz₀ : z₀ ∈ interior D)
    (h0 : (f i₀ z₀ 0).im = 0) (h1 : (f i₀ z₀ 1).im = 0) (h2 : (f i₀ z₀ 2).im ≠ 0)
    (huniq : ∀ i, ∀ z ∈ D, (f i z 0).im = 0 → (f i z 1).im = 0 → (f i z 2).im ≠ 0 →
      i = i₀ ∧ z = z₀) :
    ∃ q : u.carrier × B.Chain, q.1 ∈ (𝓡∂ 2).interior u.carrier ∧ u.toFun q.1 ∈ U ∧
      u.toFun q.1 = B.chainMap s q.2 ∧
      (B.chainWeight q.2 * Manifold.intersectionSign u.orientation B.chainOrientation
          B.ambientOrientation u.toFun (B.chainMap s) q.1 q.2 =
        ((SignType.sign ((fderiv ℝ (f i₀) z₀ 1 0).im * (fderiv ℝ (f i₀) z₀ Complex.I 1).im -
            (fderiv ℝ (f i₀) z₀ Complex.I 0).im * (fderiv ℝ (f i₀) z₀ 1 1).im) *
          -SignType.sign (f i₀ z₀ 2).im : SignType) : ℤ)) ∧
      ∀ q' : u.carrier × B.Chain, q'.1 ∈ (𝓡∂ 2).interior u.carrier → u.toFun q'.1 ∈ U →
        u.toFun q'.1 = B.chainMap s q'.2 → q' = q := by
  classical
  obtain ⟨ψ, -, hcov, hψ⟩ := hD
  have hz : z₀ ∈ D := interior_subset hz₀
  set p := ψ i₀ z₀ with hpdef
  have hpU : u.toFun p ∈ U := show p ∈ u.toFun ⁻¹' U from
    hcov ▸ mem_iUnion.2 ⟨i₀, z₀, hz, rfl⟩
  have hΦp : Φ (u.toFun p) = f i₀ z₀ := (hψ i₀).2.1 z₀ hz
  have hp : p ∈ (𝓡∂ 2).interior u.carrier := by
    refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p).resolve_right fun hb => h2 ?_
    rw [← hΦp]
    exact (h.2.2.2.2.1 _ hpU).1 (hu.1 hb) 2
  have hev : (fun z => normalPart (Φ (u.toFun (ψ i₀ z)))) =ᶠ[𝓝 z₀] normalPart ∘ f i₀ := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hz₀] with z hz
    exact congrArg normalPart ((hψ i₀).2.1 z hz)
  have hev' : Φ ∘ u.toFun ∘ ψ i₀ =ᶠ[𝓝 z₀] f i₀ := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hz₀] with z hz
    exact (hψ i₀).2.1 z hz
  have hψs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (ψ i₀) z₀ :=
    (hψ i₀).1.contMDiffAt (mem_interior_iff_mem_nhds.1 hz₀)
  have hud : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p :=
    u.contMDiff_toFun.contMDiffAt.mdifferentiableAt (by simp)
  have hfd : DifferentiableAt ℝ (f i₀) z₀ := hev'.differentiableAt_iff.1
    (((h.isPointChart.mdifferentiableAt hpU).comp p hud).comp z₀
      (hψs.mdifferentiableAt (by simp))).differentiableAt
  obtain ⟨w, hw, hwu, hsign⟩ := exists_chain_hit h hψs ((hψ i₀).2.2 z₀ hz₀) hud hpU
    (by rw [normalPart_apply, ← hpdef, hΦp]; exact Complex.ext h0 h1) (by rwa [← hpdef, hΦp])
  refine ⟨(p, w), hp, hpU, hw, ?_, ?_⟩
  · rw [hev.fderiv_eq, (normalPart.hasFDerivAt.comp z₀ hfd.hasFDerivAt).fderiv,
      det_normalPart_comp, ← hpdef, hΦp] at hsign
    exact hsign
  · rintro ⟨p', w'⟩ hp' hpU' hw'
    obtain ⟨h0', h1', h2'⟩ := im_two_ne_zero h hu hp' hpU' hw'
    obtain ⟨i, z, hzD, rfl⟩ : ∃ i, p' ∈ ψ i '' D := mem_iUnion.1 (hcov.symm ▸ hpU')
    rw [(hψ i).2.1 z hzD] at h0' h1' h2'
    obtain ⟨rfl, rfl⟩ := huniq i z hzD h0' h1' h2'
    exact Prod.ext rfl (hwu w' hw')

open scoped Classical in
/-- One parameter off `ℝ³` on `{y₁ = y₂ = 0}`: the intersection of the model piece with the chain
is the sign of the Jacobian of `(y₁, y₂)` there times `-sgn y₃`. -/
theorem finsum_chain_hits_eq (h : B.IsAdaptedChart s U Φ) (hu : u.IsTransverse B s)
    (hD : u.IsModelPiece U Φ D f) {i₀ : ι} {z₀ : ℂ} (hz₀ : z₀ ∈ interior D)
    (h0 : (f i₀ z₀ 0).im = 0) (h1 : (f i₀ z₀ 1).im = 0) (h2 : (f i₀ z₀ 2).im ≠ 0)
    (huniq : ∀ i, ∀ z ∈ D, (f i z 0).im = 0 → (f i z 1).im = 0 → (f i z 2).im ≠ 0 →
      i = i₀ ∧ z = z₀) :
    (∑ᶠ q ∈ {q : u.carrier × B.Chain | u.toFun q.1 ∈ U},
      if q.1 ∈ (𝓡∂ 2).interior u.carrier then
        B.chainWeight q.2 * Manifold.intersectionSign u.orientation B.chainOrientation
          B.ambientOrientation u.toFun (B.chainMap s) q.1 q.2
      else 0) =
      ((SignType.sign ((fderiv ℝ (f i₀) z₀ 1 0).im * (fderiv ℝ (f i₀) z₀ Complex.I 1).im -
          (fderiv ℝ (f i₀) z₀ Complex.I 0).im * (fderiv ℝ (f i₀) z₀ 1 1).im) *
        -SignType.sign (f i₀ z₀ 2).im : SignType) : ℤ) := by
  classical
  obtain ⟨q₀, hq₀, hq₀U, -, hval, hall⟩ := existsUnique_chain_hit h hu hD hz₀ h0 h1 h2 huniq
  rw [← hval, finsum_eq_single _ q₀ fun q hq => ?_, finsum_eq_if,
    if_pos (show q₀ ∈ {q : u.carrier × B.Chain | u.toFun q.1 ∈ U} from hq₀U), if_pos hq₀]
  rw [finsum_eq_if]
  split_ifs with hqU hp
  · rw [Manifold.intersectionSign_of_ne fun he => hq (hall q hp hqU he), mul_zero]
  · rfl
  · rfl

end NodalMap

end SkeinsOnBranes
