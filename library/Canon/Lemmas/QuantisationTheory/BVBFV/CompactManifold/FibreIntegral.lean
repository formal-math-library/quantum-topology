/-
Points can be integrated out of smooth forms on compactified configuration spaces.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ChartPullback
import Canon.Lemmas.Manifold.Integral.OverFibres
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.ProductFunctional
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.Projection

/-!
# Points integrated out on compactified configuration spaces

The products of the compactified configuration spaces of two parts of a closed manifold are
manifolds with corners.  A smooth form on such a product can be integrated over the fibres of a map
that forgets some of the points.  The integral is smooth in the interior and has logarithmic poles
at the corners.

## Main results

* `QuantisationTheory.BVBFV.exists_isIntegralOverFibres`: **points can be integrated out.**
-/

open Function Module TopologicalSpace
open scoped Manifold ContDiff
open Manifold.LocalCohomology (castForm castForm_apply integral_castForm)
open FieldTheoryResults.BVBFV _root_.BVBFV Manifold Published3 Published3.DeRhamForms

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

open CompactifiedConfigurations

variable {n m₁ m₂ r s d : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {e : EuclideanEmbedding n N} {oN : Manifold.Orientation (𝓡 n) N} {U V : Opens N} [CompactSpace U]
  [CompactSpace V]

/-- **The integral of a product** of two forms over the product of compactified configuration
spaces, for forms that have logarithmic corners, is that over the configurations of distinct
points. -/
theorem integral_wedgeForms_eq (hUV : Disjoint (U : Set N) V)
    {α : (z : JoinedConfigurations e U V m₁ m₂) →
      TangentSpace (joinedModel n m₁ m₂) z [⋀^Fin r]→L[ℝ] ℝ}
    {β : (z : JoinedConfigurations e U V m₁ m₂) →
      TangentSpace (joinedModel n m₁ m₂) z [⋀^Fin s]→L[ℝ] ℝ}
    {α' : (Fin (m₁ + m₂) → N) → PowerVector n (m₁ + m₂) [⋀^Fin r]→L[ℝ] ℝ}
    {β' : (Fin (m₁ + m₂) → N) → PowerVector n (m₁ + m₂) [⋀^Fin s]→L[ℝ] ℝ}
    (hα' : IsLogForm α') (hβ' : IsLogForm β')
    (hα : ∀ z, Injective (joinedPoints z) → ∀ v, α z v = α' (joinedPoints z) (joinedDeriv z ∘ v))
    (hβ : ∀ z, Injective (joinedPoints z) → ∀ v, β z v = β' (joinedPoints z) (joinedDeriv z ∘ v))
    (h0 : ∀ y, ¬((∀ i, y (Fin.castAdd m₂ i) ∈ U) ∧ ∀ i, y (Fin.natAdd m₁ i) ∈ V) →
      α' y = 0 ∨ β' y = 0) :
    ((integral (joinedModel n m₁ m₂) (joinedOrientation oN) (wedgeForms α β) : ℝ) : ℂ) =
      productIntegral oN α' β' := by
  by_cases hd : r + s = (m₁ + m₂) * n
  swap
  · rw [productIntegral_eq_zero oN hd, integral, dif_neg, Complex.ofReal_zero]
    rw [← finrank_prod_eq, zero_mul, zero_add]
    exact hd
  have h : r + s = 0 * (n + 1) + (m₁ + m₂) * n := by rw [zero_mul, zero_add, hd]
  refine Eq.trans ?_ ((isCompactification_prod e hUV oN m₁ m₂).integral_eq
    (α := fun z => Complex.ofRealCLM.compContinuousAlternatingMap (castForm h (wedgeForms α β) z))
    (fun z hz v => ?_) (fun _ y hy w => ?_) ?_)
  · rw [Manifold.integral_compReal, integral_castForm]
    rfl
  · have hi : Injective (joinedPoints z) :=
      ((isCompactification_prod e hUV oN m₁ m₂).bijOn.mapsTo hz).1.2.1
    have h1 : α z = (α' (joinedPoints z)).compContinuousLinearMap (joinedDeriv z) :=
      ContinuousAlternatingMap.ext (hα z hi)
    have h2 : β z = (β' (joinedPoints z)).compContinuousLinearMap (joinedDeriv z) :=
      ContinuousAlternatingMap.ext (hβ z hi)
    refine congrArg Complex.ofReal ((castForm_apply h _ z v).trans (Eq.trans ?_
      ((wedgeValue_congr_cast _ h _).trans ((wedgeValue_wedgeAt_cons ⟨r, α' (joinedPoints z)⟩
        ⟨s, β' (joinedPoints z)⟩ [] _).symm.trans (wedgeValue_singleton_apply _ _))).symm))
    refine (congrArg₂ (fun a b => wedgeAt a b (v ∘ finCongr h)) h1 h2).trans ?_
    rw [WedgeAlgebra.wedgeAt_compContinuousLinearMap]
    rfl
  · refine Complex.ofReal_eq_zero.2 ?_
    rcases h0 y hy with h0 | h0
    · exact wedgeValue_eq_zero_of_mem (q := r) (by rw [h0]; exact List.mem_cons_self) _
    · exact wedgeValue_eq_zero_of_mem (q := s)
        (by rw [h0]; exact List.mem_cons_of_mem _ List.mem_cons_self) _
  · exact isConfigurationIntegrable_wedgeValue oN [⟨r, α'⟩, ⟨s, β'⟩] (by simp [hα', hβ'])

/-- **A smooth form on the product** of compactified configuration spaces is a form on
configurations of distinct points, extended by zero to the configurations whose points lie in other
parts. -/
theorem exists_isLogForm_eq (hUV : (V : Set N) = (U : Set N)ᶜ)
    (θ : smoothForms (joinedModel n m₁ m₂) (JoinedConfigurations e U V m₁ m₂) d) :
    ∃ κ : (Fin (m₁ + m₂) → N) → PowerVector n (m₁ + m₂) [⋀^Fin d]→L[ℝ] ℝ, IsLogForm κ ∧
      (∀ z, Injective (joinedPoints z) → ∀ v, θ.1 z v = κ (joinedPoints z) (joinedDeriv z ∘ v)) ∧
        ∀ y, ¬((∀ i, y (Fin.castAdd m₂ i) ∈ U) ∧ ∀ i, y (Fin.natAdd m₁ i) ∈ V) → κ y = 0 := by
  have hU : IsClopen (U : Set N) :=
    ⟨(isCompact_iff_compactSpace.2 ‹CompactSpace U›).isClosed, U.isOpen⟩
  have hi : ∀ z : JoinedConfigurations e U V m₁ m₂, Injective (joinedPoints z) →
      Injective (points z.1) ∧ Injective (points z.2) := fun z hz =>
    ⟨fun i j h => Fin.castAdd_injective m₁ m₂ (hz (by simp [joinedPoints, h])),
      fun i j h => Fin.natAdd_injective m₂ m₁ (hz (by simp [joinedPoints, h]))⟩
  obtain ⟨κ, hκ⟩ := exists_kernel θ.1
  refine ⟨joinedForm (U : Set N) κ, isLogForm_of_isSmoothOnCompactification
    ((isSmoothOnProduct_iff hU).1 ((isSmoothOnProduct_iff_exists_compactified e hUV).2
      ⟨θ.1, θ.2, hκ⟩)), fun z hz v => ?_, fun y hy => ?_⟩
  · exact (hκ z (hi z hz).1 (hi z hz).2 v).trans (joinedForm_joinedPoints hUV z v).symm
  · rw [joinedForm, if_neg fun h => hy ⟨fun i => (h _).2 (by simp), fun i => ?_⟩]
    exact hUV.superset (mt (h _).1 (by simp))

omit [CompactSpace N] in
/-- **A form with logarithmic corners is smooth in the interior** of the product of compactified
configuration spaces. -/
theorem isSmoothFormOn_interior
    {γ : (Fin (m₁ + m₂) → N) → PowerVector n (m₁ + m₂) [⋀^Fin r]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    (hUV : Disjoint (U : Set N) V) (oN : Manifold.Orientation (𝓡 n) N) :
    IsSmoothFormOn (joinedModel n m₁ m₂)
      ((joinedModel n m₁ m₂).interior (JoinedConfigurations e U V m₁ m₂))
      fun z => (γ (joinedPoints z)).compContinuousLinearMap (joinedDeriv z) := by
  obtain ⟨J, p, Θ, hΘ, hv⟩ := hγ.2 e.dim e.toFun e.contMDiff e.isEmbedding e.injective_mfderiv
  have hW : IsOpen ((joinedModel n m₁ m₂).interior (JoinedConfigurations e U V m₁ m₂)) :=
    ModelWithCorners.isOpen_interior (n := ∞) (by simp)
  have hs (z : JoinedConfigurations e U V m₁ m₂) : ContMDiffAt (joinedModel n m₁ m₂)
      𝓘(ℝ, Fin (m₁ + m₂) → EuclideanSpace ℝ (Fin e.dim)) ∞
      (fun z i => e.toFun (joinedPoints z i)) z :=
    contMDiffAt_pi_space.2 fun i => (e.contMDiff.comp (contMDiff_joinedPoints i)) z
  have hinj : ∀ z ∈ (joinedModel n m₁ m₂).interior (JoinedConfigurations e U V m₁ m₂),
      Injective (joinedPoints z) := fun z hz =>
    ((isCompactification_prod e hUV oN m₁ m₂).bijOn.mapsTo hz).1.2.1
  refine (isSmoothFormOn_pullback_of_contDiffOn hW (fun z _ => hs z)
    (S := {x | Injective x}) (fun z hz => e.isEmbedding.injective.comp (hinj z hz))
    (F := fun x => ∑ j, logarithmicMonomial x (p j) •
      (Θ j (blowupMap x)).compContinuousLinearMap (fderiv ℝ blowupMap x)) fun x hx => ?_).congr hW
        fun z hz => ContinuousAlternatingMap.ext fun v => ?_
  · refine ContDiffAt.contDiffWithinAt (ContDiffAt.sum fun j _ =>
      (contDiffAt_logarithmicMonomial (p j) hx).smul
        (Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp x
          (((hΘ j).contDiffAt.comp x (contDiffAt_blowupMap hx)).prodMk
            ((contDiffAt_blowupMap hx).fderiv_right (m := ∞) (by simp)))))
  · have hd (v : EuclideanSpace ℝ (Fin (m₁ * n)) × EuclideanSpace ℝ (Fin (m₂ * n))) :
        (fun i => (show EuclideanSpace ℝ (Fin e.dim) from mfderiv (𝓡 n)
          𝓘(ℝ, EuclideanSpace ℝ (Fin e.dim)) e.toFun (joinedPoints z i) (joinedDeriv z v i))) =
        mfderiv (joinedModel n m₁ m₂) 𝓘(ℝ, Fin (m₁ + m₂) → EuclideanSpace ℝ (Fin e.dim))
          (fun (z : JoinedConfigurations e U V m₁ m₂) i => e.toFun (joinedPoints z i)) z v := by
      funext i
      have h1 := HasMFDerivAt.comp z
        ((e.contMDiff (joinedPoints z i)).mdifferentiableAt (by simp)).hasMFDerivAt
        ((contMDiff_joinedPoints (e := e) (U := U) (V := V) i z).mdifferentiableAt
          (by simp)).hasMFDerivAt
      have h2 := HasMFDerivAt.comp z (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (m₁ + m₂) => EuclideanSpace ℝ (Fin e.dim)) i).hasMFDerivAt
        ((hs z).mdifferentiableAt (by simp)).hasMFDerivAt
      exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v
    refine (hv (joinedPoints z) (hinj z hz) (joinedDeriv z ∘ v)).trans
      ((Finset.sum_congr rfl fun j _ => congrArg (_ * Θ j _ ·) (funext fun a =>
        congrArg (fderiv ℝ blowupMap _) (hd (v a)))).trans
          (ContinuousAlternatingMap.sum_apply (fun j =>
            logarithmicMonomial (e.toFun ∘ joinedPoints z) (p j) •
              (Θ j (blowupMap (e.toFun ∘ joinedPoints z))).compContinuousLinearMap
                (fderiv ℝ blowupMap (e.toFun ∘ joinedPoints z))) _).symm)

variable {M₁ M₂ : ℕ} {σ : Fin (m₁ + m₂) → Fin (M₁ + M₂)}
  {f : C^∞⟮joinedModel n M₁ M₂, JoinedConfigurations e U V M₁ M₂;
    joinedModel n m₁ m₂, JoinedConfigurations e U V m₁ m₂⟯}

omit [CompactSpace N] in
/-- The derivative of the points that a map keeps. -/
theorem joinedDeriv_mfderiv (hf : ∀ z i, joinedPoints (f z) i = joinedPoints z (σ i))
    (z : JoinedConfigurations e U V M₁ M₂)
    (v : EuclideanSpace ℝ (Fin (M₁ * n)) × EuclideanSpace ℝ (Fin (M₂ * n))) :
    joinedDeriv (f z) (mfderiv (joinedModel n M₁ M₂) (joinedModel n m₁ m₂) f z v) =
      joinedDeriv z v ∘ σ := by
  funext i
  have h1 := HasMFDerivAt.comp z ((contMDiff_joinedPoints (e := e) (U := U) (V := V) i
    (f z)).mdifferentiableAt (by simp)).hasMFDerivAt
      ((f.contMDiff z).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((contMDiff_joinedPoints (e := e) (U := U) (V := V) (σ i) z).mdifferentiableAt
    (by simp)).hasMFDerivAt.congr_of_eventuallyEq (.of_forall fun z => hf z i)
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v

/-- **Points can be integrated out** of a smooth form on the product of compactified configuration
spaces. -/
theorem exists_isIntegralOverFibres (hUV : (V : Set N) = (U : Set N)ᶜ) (hσ : Injective σ)
    (hf : ∀ z i, joinedPoints (f z) i = joinedPoints z (σ i))
    (θ : smoothForms (joinedModel n M₁ M₂) (JoinedConfigurations e U V M₁ M₂) d) :
    ∃ (r : ℕ) (L : (z : JoinedConfigurations e U V m₁ m₂) →
        TangentSpace (joinedModel n m₁ m₂) z [⋀^Fin r]→L[ℝ] ℝ),
      IsIntegralOverFibres (joinedOrientation oN) (joinedOrientation oN) f θ.1 L := by
  have hd : Disjoint (U : Set N) V := hUV ▸ disjoint_compl_right
  obtain ⟨κ, hκ, hκθ, hκ0⟩ := exists_isLogForm_eq hUV θ
  obtain ⟨r, γ, hγ, h⟩ := exists_productIntegral_pointsPullback oN hσ hκ
  refine ⟨r, fun z => (γ (joinedPoints z)).compContinuousLinearMap (joinedDeriv z),
    isSmoothFormOn_interior hγ hd oN, fun {s η} hη => Complex.ofReal_injective ?_⟩
  obtain ⟨β, hβ, hβη, hβ0⟩ := exists_isLogForm_eq hUV ⟨η, hη⟩
  refine (integral_wedgeForms_eq hd hγ hβ (fun z _ v => rfl) hβη fun y hy =>
    Or.inr (hβ0 y hy)).trans ((h hβ).symm.trans (integral_wedgeForms_eq hd hκ (hβ.pointsPullback hσ)
      hκθ (fun z hz v => ?_) fun y hy => Or.inl (hκ0 y hy)).symm)
  have hp : joinedPoints (f z) = joinedPoints z ∘ σ := funext (hf z)
  refine (hβη (f z) (hp ▸ hz.comp hσ) _).trans ?_
  rw [hp]
  exact congrArg (β _) (funext fun a => joinedDeriv_mfderiv hf z (v a))

end QuantisationTheory.BVBFV

end
