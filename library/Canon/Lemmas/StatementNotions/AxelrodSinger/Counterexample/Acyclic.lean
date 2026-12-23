/-
Acyclic developed flat bundles.
-/
import Canon.Lemmas.Manifold.Integral.PreservesPullback
import Canon.Lemmas.Manifold3.SphereQuotientOrientation
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.DevelopedForms
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.SimplyConnectedForms

/-!
# Acyclic developed flat bundles

A flat bundle developed over the sphere by a finite group is acyclic if its holonomy fixes no
vector of the Lie algebra: a closed form with values in the adjoint bundle lifts to a closed form
on the sphere, which has a primitive, and the mean of the primitive over the group descends.

* `StatementNotions.Berger.meanForm`: the mean.
* `StatementNotions.Berger.IsDevelopment.isAcyclic`: the result.
-/

open Metric Module Set MulOpposite Filter Gauge Gauge.AxelrodSinger
open scoped Quaternion Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle S3 M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) (𝓡 3) I'} {Θ : P.flatConnections (𝓡 3) I' hP} {Γ : Subgroup S3}
  {ρ : S3 → S3} {π : S3 → M} {σ : S3 → P.E} {k : ℕ}

/-- The holonomy is multiplicative. -/
theorem IsDevelopment.map_mul (hd : IsDevelopment Θ Γ ρ π σ) {γ γ' : S3} (hγ : γ ∈ Γ)
    (hγ' : γ' ∈ Γ) : ρ (γ * γ') = ρ γ * ρ γ' := by
  have h := hd.smul _ (Γ.mul_mem hγ hγ') 1
  rw [mul_assoc, hd.smul γ hγ, hd.smul γ' hγ'] at h
  exact inv_mul_eq_iff_eq_mul.1 (eq_mul_inv_iff_mul_eq.1 (eq_mul_of_smul_eq P h))

/-- The lift of a family of forms is equivariant. -/
theorem IsDevelopment.isEquivariantForm_liftForm (hd : IsDevelopment Θ Γ ρ π σ)
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hη : IsEquivariantFamily (𝓡 3) η) : IsEquivariantForm Γ ρ (liftForm π σ η) := by
  intro γ hγ x v
  show η (σ (γ * x)) (fun i => mfderiv (𝓡 3) (𝓡 3) π (γ * x)
    (mfderiv (𝓡 3) (𝓡 3) (fun y => γ * y) x (v i))) = _
  simp only [hd.mfderiv_mul hγ]
  rw [hd.smul γ hγ]
  exact (hη (ρ γ)⁻¹ (σ x) _).trans (by rw [inv_inv]; rfl)

variable {α β : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- The form `x ↦ Ad (ρ γ)⁻¹ (γ^* β)`. -/
def turnForm (ρ : S3 → S3) (γ : S3)
    (β : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  fun x => (adjointMap (𝓡 3) (ρ γ)⁻¹).compContinuousAlternatingMap
    (Manifold.pullback (𝓡 3) (𝓡 3) (fun y => γ * y) β x)

theorem isSmoothForm_turnForm (hβ : Manifold.IsSmoothForm (𝓡 3) β) (γ : S3) :
    Manifold.IsSmoothForm (𝓡 3) (turnForm ρ γ β) :=
  Manifold.IsSmoothForm.clm_comp contMDiff_const
    (hβ.pullback (contMDiff_mul_left (I := 𝓡 3) (n := ∞) (a := γ)))

theorem extDeriv_turnForm (hβ : Manifold.IsSmoothForm (𝓡 3) β) (γ : S3) :
    Manifold.extDeriv (𝓡 3) (turnForm ρ γ β) = turnForm ρ γ (Manifold.extDeriv (𝓡 3) β) :=
  funext fun x => (Manifold.extDeriv_comp_continuousLinearMap _
    (hβ.pullback (contMDiff_mul_left (I := 𝓡 3) (n := ∞) (a := γ))) x).trans (by
      rw [Manifold.extDeriv_pullback hβ (contMDiff_mul_left (I := 𝓡 3) (n := ∞) (a := γ))]
      rfl)

/-- An equivariant form is not changed. -/
theorem turnForm_eq (hα : IsEquivariantForm Γ ρ α) {γ : S3} (hγ : γ ∈ Γ) : turnForm ρ γ α = α := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (congrArg (adjointMap (𝓡 3) (ρ γ)⁻¹) (hα γ hγ x v)).trans ?_
  refine (LieGroup.adjoint_mul_apply (𝓡 3) (ρ γ)⁻¹ (ρ γ) _).symm.trans ?_
  rw [inv_mul_cancel]
  exact adjointMap_one_apply (𝓡 3) _

/-- The mean of the forms `Ad (ρ γ)⁻¹ (γ^* β)` over the group. -/
def meanForm (Γ : Subgroup S3) [Fintype Γ] (ρ : S3 → S3)
    (β : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Fintype.card Γ : ℝ)⁻¹ • ∑ γ : Γ, turnForm ρ γ β

theorem turnForm_mul (hρ : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, ρ (γ * γ') = ρ γ * ρ γ') {γ γ₀ : S3} (hγ : γ ∈ Γ)
    (hγ₀ : γ₀ ∈ Γ) (x : S3) (v : Fin k → TangentSpace (𝓡 3) x) :
    turnForm ρ γ β (γ₀ * x) (fun i => mfderiv (𝓡 3) (𝓡 3) (fun y => γ₀ * y) x (v i)) =
      LieGroup.adjoint (𝓡 3) S3 (ρ γ₀) (turnForm ρ (γ * γ₀) β x v) := by
  have hL : ∀ a : S3, MDifferentiable (𝓡 3) (𝓡 3) fun y : S3 => a * y := fun a =>
    (contMDiff_mul_left (I := 𝓡 3) (n := ∞) (a := a)).mdifferentiable (by simp)
  have h1 : Manifold.pullback (𝓡 3) (𝓡 3) (fun y : S3 => γ₀ * y)
      (Manifold.pullback (𝓡 3) (𝓡 3) (fun y : S3 => γ * y) β) =
        Manifold.pullback (𝓡 3) (𝓡 3) (fun y : S3 => γ * γ₀ * y) β := by
    rw [← Manifold.pullback_comp (hL γ) (hL γ₀)]
    exact congrArg (fun f : S3 → S3 => Manifold.pullback (𝓡 3) (𝓡 3) f β)
      (funext fun y => (mul_assoc γ γ₀ y).symm)
  refine (congrArg (fun ζ => adjointMap (𝓡 3) (ρ γ)⁻¹ (ζ x v)) h1).trans ?_
  have h2 : (ρ γ)⁻¹ = ρ γ₀ * (ρ (γ * γ₀))⁻¹ := by rw [hρ γ hγ γ₀ hγ₀]; group
  rw [h2]
  exact LieGroup.adjoint_mul_apply (𝓡 3) (ρ γ₀) (ρ (γ * γ₀))⁻¹ _

theorem meanForm_apply [Fintype Γ] (x : S3) (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    meanForm Γ ρ β x v = (Fintype.card Γ : ℝ)⁻¹ • ∑ γ : Γ, turnForm ρ γ β x v := by
  rw [meanForm, Pi.smul_apply, Finset.sum_apply]
  refine (ContinuousAlternatingMap.smul_apply _ _ _).trans (congrArg (_ • ·) ?_)
  exact ContinuousAlternatingMap.sum_apply _ _

/-- **The mean is equivariant.** -/
theorem isEquivariantForm_meanForm [Fintype Γ]
    (hρ : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, ρ (γ * γ') = ρ γ * ρ γ') : IsEquivariantForm Γ ρ (meanForm Γ ρ β) := by
  intro γ₀ hγ₀ x v
  refine (meanForm_apply _ _).trans (Eq.trans ?_
    (congrArg (adjointMap (𝓡 3) (ρ γ₀)) (meanForm_apply x v)).symm)
  rw [map_smul, map_sum]
  refine congrArg (_ • ·) ?_
  let f : Γ → EuclideanSpace ℝ (Fin 3) := fun γ =>
    adjointMap (𝓡 3) (ρ γ₀) (turnForm ρ γ β x v)
  refine Eq.trans (Finset.sum_congr rfl fun γ _ => ?_)
    (Equiv.sum_comp (Equiv.mulRight (⟨γ₀, hγ₀⟩ : Γ)) f)
  exact turnForm_mul hρ γ.2 hγ₀ x v

/-- **The mean of a primitive** of an equivariant form is a primitive. -/
theorem isSmoothForm_meanForm [Fintype Γ] (hβ : Manifold.IsSmoothForm (𝓡 3) β)
    (hα : IsEquivariantForm Γ ρ (Manifold.extDeriv (𝓡 3) β)) :
    Manifold.IsSmoothForm (𝓡 3) (meanForm Γ ρ β) ∧
      Manifold.extDeriv (𝓡 3) (meanForm Γ ρ β) = Manifold.extDeriv (𝓡 3) β := by
  have h := Finset.sum_induction
    (fun γ : Γ => (turnForm ρ γ β, turnForm ρ γ (Manifold.extDeriv (𝓡 3) β)))
    (fun p => Manifold.IsSmoothForm (𝓡 3) p.1 ∧ Manifold.extDeriv (𝓡 3) p.1 = p.2)
    (fun p q hp hq => ⟨hp.1.add hq.1, by
      rw [Prod.fst_add, Manifold.extDeriv_add hp.1 hq.1, hp.2, hq.2, Prod.snd_add]⟩)
    ⟨Manifold.isSmoothForm_zero, by
      simpa using Manifold.extDeriv_smul (I := 𝓡 3) (0 : ℝ)
        (0 : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3))⟩
    (s := Finset.univ) fun γ _ => ⟨isSmoothForm_turnForm hβ γ, extDeriv_turnForm hβ γ⟩
  rw [Prod.fst_sum, Prod.snd_sum] at h
  refine ⟨h.1.const_smul _, ?_⟩
  rw [meanForm, Manifold.extDeriv_smul, h.2, Finset.sum_congr rfl fun γ _ => turnForm_eq hα γ.2,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by simp), one_smul]

/-- **The components of an equivariant form have integral zero** when the holonomy fixes no
vector. -/
theorem integral_comp_eq_zero (o : Manifold.Orientation (𝓡 3) S3) (hα : IsEquivariantForm Γ ρ α)
    (hs : Manifold.IsSmoothForm (𝓡 3) α)
    (h : ∀ a : EuclideanSpace ℝ (Fin 3), (∀ γ ∈ Γ, adjointMap (𝓡 3) (ρ γ) a = a) → a = 0)
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    Manifold.integral (𝓡 3) o (fun x => ℓ.compContinuousAlternatingMap (α x)) = 0 := by
  by_cases hk : k = finrank ℝ (EuclideanSpace ℝ (Fin 3))
  swap
  · exact dif_neg hk
  have hℓ : ∀ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 3) fun x => ℓ.compContinuousAlternatingMap (α x) := fun ℓ =>
    Manifold.IsSmoothForm.clm_comp contMDiff_const hs
  let J : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ℓ => Manifold.integral (𝓡 3) o fun x => ℓ.compContinuousAlternatingMap (α x)
      map_add' := fun ℓ ℓ' => Manifold.integral_add_of_continuousInCharts (𝓡 3) o
        (hℓ ℓ).continuousInCharts (hℓ ℓ').continuousInCharts hk
      map_smul' := fun c ℓ => Manifold.LocalCohomology.integral_smul_form o c
        (fun x => ℓ.compContinuousAlternatingMap (α x)) hk }
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => J (EuclideanSpace.proj i)
  have hc : ∀ ℓ, J ℓ = ℓ c := fun ℓ => by
    have h1 : ℓ = ∑ i, ℓ (EuclideanSpace.single i 1) • EuclideanSpace.proj (𝕜 := ℝ) i :=
      ContinuousLinearMap.ext fun v => by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
        simp [mul_comm]
    conv_lhs => rw [h1]
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr c]
    simp [c, mul_comm]
  have h0 : c = 0 := h c fun γ hγ => by
    ext i
    refine (hc ((EuclideanSpace.proj i).comp (adjointMap (𝓡 3) (ρ γ)))).symm.trans ?_
    have h1 : (fun x => ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (adjointMap (𝓡 3) (ρ γ))).compContinuousAlternatingMap (α x)) =
        Manifold.pullback (𝓡 3) (𝓡 3) (fun y : S3 => γ * y) fun x =>
          (EuclideanSpace.proj (𝕜 := ℝ) i).compContinuousAlternatingMap (α x) :=
      funext fun x => ContinuousAlternatingMap.ext fun v =>
        congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) (hα γ hγ x v).symm
    refine (congrArg (Manifold.integral (𝓡 3) o) h1).trans ?_
    let Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
      { toEquiv := Equiv.mulLeft γ
        contMDiff_toFun := contMDiff_mul_left (I := 𝓡 3) (n := ∞) (a := γ)
        contMDiff_invFun := contMDiff_mul_left (I := 𝓡 3) (n := ∞) (a := γ⁻¹) }
    exact Manifold.integral_pullback_of_preserves (𝓡 3).range_eq_univ Φ
      (Quaternion.preserves_mul_left o γ) (hℓ _)
  exact (hc ℓ).trans (by rw [h0, map_zero])

/-- **A developed flat connection is acyclic** when the holonomy fixes no vector. -/
theorem IsDevelopment.isAcyclic [Finite Γ] (hd : IsDevelopment Θ Γ ρ π σ)
    (h : ∀ a, (∀ γ ∈ Γ, turn (ρ γ) a = a) → a = 0) : IsAcyclic Θ := by
  have := Fintype.ofFinite Γ
  have := Quaternion.simplyConnectedSpace_sphere
  have hfix : ∀ a : EuclideanSpace ℝ (Fin 3), (∀ γ ∈ Γ, adjointMap (𝓡 3) (ρ γ) a = a) → a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := (rightFrame (1 : S3)).surjective a
    rw [h b fun γ hγ => (rightFrame (1 : S3)).injective ((adjoint_rightFrame (ρ γ) b).symm.trans
      (ha γ hγ))]
    exact map_zero (rightFrame (1 : S3))
  have hclosed : ∀ {j : ℕ}
      {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin j]→L[ℝ] EuclideanSpace ℝ (Fin 3)},
      IsAdjointForm Θ η → IsTwistedDeriv Θ η 0 →
        Manifold.extDeriv (𝓡 3) (liftForm π σ η) = 0 := fun hη hc => by
    rw [← hd.liftForm_twistedDeriv hη, ← eq_twistedDeriv hη hc]
    rfl
  refine ⟨fun η hη hc => ?_, fun k η hη hc => ?_⟩
  · have hconst := Manifold.eq_of_extDeriv_eq_zero (hd.isSmoothForm_liftForm hη) (hclosed hη hc)
    have h0 := hfix (liftForm π σ η 1 ![]) fun γ hγ => by
      refine (hd.isEquivariantForm_liftForm hη.1 γ hγ 1 ![]).symm.trans (Eq.trans ?_
        (hconst (γ * 1) 1))
      exact congrArg (liftForm π σ η (γ * 1)) (Subsingleton.elim _ _)
    refine hd.eq_of_liftForm_eq hη.1 (isAdjointForm_zero (Θ := Θ)).1 (funext fun x => ?_)
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Subsingleton.elim v ![], hconst x 1, h0]
    rfl
  · have hs := hd.isSmoothForm_liftForm hη
    have he := hd.isEquivariantForm_liftForm hη.1
    obtain ⟨β, hβ, hβd⟩ := exists_extDeriv_eq_of_integral_comp_eq_zero
      Quaternion.sphereOrientation hs (hclosed hη hc)
      (integral_comp_eq_zero Quaternion.sphereOrientation he hs hfix)
    have hm := isSmoothForm_meanForm hβ (hβd ▸ he)
    have hme : IsEquivariantForm Γ ρ (meanForm Γ ρ β) :=
      isEquivariantForm_meanForm fun γ hγ γ' hγ' => hd.map_mul hγ hγ'
    have hζ := hd.isAdjointForm_descend hme hm.1
    refine ⟨hd.descend (meanForm Γ ρ β), hζ, ?_⟩
    have h1 : twistedDeriv Θ (hd.descend (meanForm Γ ρ β)) = η :=
      hd.eq_of_liftForm_eq (isAdjointForm_twistedDeriv hζ).1 hη.1 (by
        rw [hd.liftForm_twistedDeriv hζ, hd.liftForm_descend hme, hm.2, hβd])
    exact h1 ▸ isTwistedDeriv_twistedDeriv hζ

end StatementNotions.Berger

end
