/-
Invariance of the value of the Thom form under changes of the frame and isometries of the target.
-/
import Canon.Lemmas.Manifold.AngularForm.Forms

/-!
# Invariance of the Thom form

The value of the Thom form depends on the differential of the immersion through its range and
orientation alone, and it is carried along by an isometry of the target that fixes the bump.

## Main results

* `QuantisationTheory.BVBFV.thomValue_comp_range`: another frame of the same range.
* `QuantisationTheory.BVBFV.thomValue_comp_isometry`: an isometry of the target.
* `QuantisationTheory.BVBFV.radialValue_comp_equiv`: linear changes commute with the integration
  along rays.
-/

open MeasureTheory Module Set Function Filter AngularForm
open scoped ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- An invertible linear change of the arguments commutes with the integral of alternating maps. -/
theorem integral_compContinuousLinearMap {X E E' : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {k : ℕ}
    (e : E ≃L[ℝ] E') (G : X → E' [⋀^Fin k]→L[ℝ] ℝ) :
    ∫ x, (G x).compContinuousLinearMap (e : E →L[ℝ] E') ∂μ =
      (∫ x, G x ∂μ).compContinuousLinearMap (e : E →L[ℝ] E') :=
  (ContinuousLinearEquiv.equivOfInverse
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℝ) (ι := Fin k)
      (e : E →L[ℝ] E'))
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℝ) (ι := Fin k)
      (e.symm : E' →L[ℝ] E))
    (fun a => by ext v; simp [Function.comp_def])
    fun a => by ext v; simp [Function.comp_def]).integral_comp_comm G

variable {d N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ} {ε : ℝ}

/-- Another frame of the same range changes the value by the sign of its determinant. -/
theorem thomValue_comp_range (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) {δ : Jet d N}
    (hδ : δ.1 ∈ immersive) (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin N)) :
    thomValue g (δ.1 ∘L (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)), δ.2) u =
      (|LinearMap.det (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearMap| /
          LinearMap.det (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearMap) •
        thomValue g δ u := by
  set S := (T.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  set δ' : Jet d N := (δ.1, δ.2.1 ∘L S, δ.2.2.1, δ.2.2.2 ∘L S) with hδ'
  have h : δ'.precomp T =
      (δ.1 ∘L (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)), δ.2) := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_)) <;>
      exact ContinuousLinearMap.ext fun v => by simp [hδ', Jet.precomp, S]
  rw [← h, thomValue_precomp hg hε (δ := δ') hδ T u]
  congr 1
  set T' := T.prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N)))
  have hi : ∀ x, (integrand g δ' u x).compContinuousLinearMap
      (T' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) →L[ℝ] _) = integrand g δ u x :=
    fun x => by
      ext v
      simp only [integrand, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.smul_apply]
      refine congrArg (weight g δ u x * ·) (congrArg (detForm (stdBasis d)) (funext fun i => ?_))
      simp [slot, hδ', normalPart, S, T']
  calc (thomValue g δ' u).compContinuousLinearMap _
      = (thomValue g δ' u).compContinuousLinearMap
          (T' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) →L[ℝ] _) := rfl
    _ = ∫ x, (integrand g δ' u x).compContinuousLinearMap
          (T' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) →L[ℝ] _) :=
        (integral_compContinuousLinearMap T' _).symm
    _ = thomValue g δ u := by simp only [hi, thomValue]

/-- The left inverse after an isometry of the target. -/
theorem leftInv_isometry_comp (R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    leftInv ((R.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin
        N)) ∘L A) =
      leftInv A ∘L (R.symm.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) := by
  have h : adjointCLM ((R.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace
      ℝ (Fin N)) ∘L A) =
      adjointCLM A ∘L (R.symm.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) := by
    rw [adjointCLM_apply, adjointCLM_apply, ContinuousLinearMap.adjoint_comp]
    exact congrArg _ R.adjoint_eq_symm
  have hg : gramMap ((R.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ
      (Fin N)) ∘L A) =
      gramMap A := by
    rw [gramMap, h]
    ext v
    simp [gramMap]
  rw [leftInv, leftInv, hg, h, ContinuousLinearMap.comp_assoc]

/-- The value is carried along by an isometry of the target fixing the bump. -/
theorem thomValue_comp_isometry
    (R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) (hgR : ∀ x, g (R x) = g x)
    {δ δ' : Jet d N} (h1 : ∀ v, δ'.1 v = R (δ.1 v))
    (h2 : ∀ v x, δ'.2.1 v (R x) = R (δ.2.1 v x)) (h3 : δ'.2.2.1 = R δ.2.2.1)
    (h4 : ∀ v, δ'.2.2.2 v = R (δ.2.2.2 v)) (u : EuclideanSpace ℝ (Fin N)) :
    (thomValue g δ' (R u)).compContinuousLinearMap
        (((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))).prodCongr
          R.toContinuousLinearEquiv) :
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) →L[ℝ] _) =
      thomValue g δ u := by
  set L := (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))).prodCongr
    R.toContinuousLinearEquiv
  have hl : ∀ x, leftInv δ'.1 (R x) = leftInv δ.1 x := fun x => by
    rw [show δ'.1 = (R.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ
        (Fin N)) ∘L δ.1 from
      ContinuousLinearMap.ext h1, leftInv_isometry_comp]
    simp
  have hn : ∀ x, normalPart δ' (R x) = R (normalPart δ x) := fun x => by
    simp [normalPart, rangeProj_apply, hl, h1, map_sub]
  have hi : ∀ x, (integrand g δ' (R u) (R x)).compContinuousLinearMap
      (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) →L[ℝ] _) = integrand g δ u x :=
    fun x => by
      ext v
      simp only [integrand, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have hw : weight g δ' (R u) (R x) = weight g δ u x := by
        rw [weight, weight, hl, hn, h3, ← map_sub, ← map_add, hgR]
      rw [hw]
      refine congrArg (weight g δ u x * ·) (congrArg (detForm (stdBasis d)) (funext fun i => ?_))
      simp [slot, L, hn, h2, h4, ← map_add, ← map_sub, hl]
  calc (thomValue g δ' (R u)).compContinuousLinearMap _
      = (∫ x, integrand g δ' (R u) (R x)).compContinuousLinearMap
          (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) →L[ℝ] _) := by
        rw [R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
        rfl
    _ = ∫ x, (integrand g δ' (R u) (R x)).compContinuousLinearMap
          (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) →L[ℝ] _) :=
        (integral_compContinuousLinearMap L _).symm
    _ = thomValue g δ u := by simp only [hi, thomValue]

/-- Linear changes of both factors commute with the integration along rays. -/
theorem radialValue_comp_equiv {E E' V V' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {k : ℕ}
    (a : V' → (E' × V') [⋀^Fin (k + 1)]→L[ℝ] ℝ) (r c : ℝ) (S : E ≃L[ℝ] E') (L : V ≃L[ℝ] V')
    (u : V) :
    radialValue (fun v => c • (a (L v)).compContinuousLinearMap
        (S.prodCongr L : E × V →L[ℝ] E' × V')) r u =
      c • (radialValue a r (L u)).compContinuousLinearMap
        (S.prodCongr L : E × V →L[ℝ] E' × V') := by
  have hker : ∀ ρ, radialKernel (fun v => c • (a (L v)).compContinuousLinearMap
      (S.prodCongr L : E × V →L[ℝ] E' × V')) u ρ =
      c • (radialKernel a (L u) ρ).compContinuousLinearMap
        (S.prodCongr L : E × V →L[ℝ] E' × V') := fun ρ => by
    ext ξ
    simp only [radialKernel_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, map_smul]
    refine congrArg (fun w => c • a (ρ • L u) w) (funext fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  simp only [radialValue, hker, integral_smul]
  rw [integral_compContinuousLinearMap]

end QuantisationTheory.BVBFV
