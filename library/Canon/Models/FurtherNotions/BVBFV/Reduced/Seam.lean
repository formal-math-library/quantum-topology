/-
Classes of the pieces of a gluing on the seam.
-/
import Canon.Models.FurtherNotions.BVBFV.Reduced.Restriction
import Canon.Manifold.DeRham

/-!
# Classes on the seam

The classes of `H(M₁, ∂₁M₁)` and those of `H(M₂, ∂₂M₂)` restrict to the seam `Σ` of a gluing.
A class of the first kind comes from the glued manifold if and only if its restriction is
orthogonal, for the Poincaré pairing of `Σ`, to the restrictions from the second piece, and the
same with the pieces exchanged.

## Main definitions

* `FurtherNotions.ReducedSpace.seamA`, `seamB`: restriction to the seam.
* `FurtherNotions.ReducedSpace.poincare`: the Poincaré pairing of the seam.

## Main results

* `FurtherNotions.ReducedSpace.exists_restrictA_eq_iff`, `exists_restrictB_eq_iff`
-/

open scoped Manifold ContDiff
open Manifold Module Set Function BVBFV FurtherNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.ReducedSpace

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {p q : ℕ}

/-- The class on the seam of a closed form. -/
def seamClass (p : ℕ) :
    LinearMap.ker (extDerivLinear (𝓡 n) G.S p) →ₗ[ℝ] deRhamCohomology (𝓡 n) G.S p :=
  Submodule.mkQ _

/-- Every class on the seam is the class of a closed form. -/
theorem seamClass_surjective (p : ℕ) : Surjective (seamClass G p) :=
  Submodule.mkQ_surjective _

/-- The restriction to the seam of a closed form on the first piece. -/
def seamFormA (p : ℕ) : P₁.closedA p →ₗ[ℝ] LinearMap.ker (extDerivLinear (𝓡 n) G.S p) where
  toFun α := ⟨⟨pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1,
    α.1.2.1.pullback G.contMDiff_incl_seam₁⟩, LinearMap.mem_ker.2 (by
      show Manifold.extDeriv (𝓡 n) _ = 0
      rw [extDeriv_pullback α.1.2.1 G.contMDiff_incl_seam₁, P₁.extDeriv_eq_zero α, pullback_zero])⟩
  map_add' α α' := Subtype.ext (Subtype.ext (pullback_add _ α.1.1 α'.1.1))
  map_smul' c α := Subtype.ext (Subtype.ext (pullback_smul _ c α.1.1))

/-- The restriction to the seam of a closed form on the second piece. -/
def seamFormB (q : ℕ) : P₂.closedB q →ₗ[ℝ] LinearMap.ker (extDerivLinear (𝓡 n) G.S q) where
  toFun β := ⟨⟨pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β.1.1,
    β.1.2.1.pullback G.contMDiff_incl_seam₂⟩, LinearMap.mem_ker.2 (by
      show Manifold.extDeriv (𝓡 n) _ = 0
      rw [extDeriv_pullback β.1.2.1 G.contMDiff_incl_seam₂, P₂.extDeriv_eq_zero β, pullback_zero])⟩
  map_add' β β' := Subtype.ext (Subtype.ext (pullback_add _ β.1.1 β'.1.1))
  map_smul' c β := Subtype.ext (Subtype.ext (pullback_smul _ c β.1.1))

/-- The restriction `τ₁ : H(M₁, ∂₁M₁) → H(Σ)` of classes to the seam. -/
def seamA (p : ℕ) : P₁.cohomologyA p →ₗ[ℝ] deRhamCohomology (𝓡 n) G.S p :=
  Submodule.mapQ _ _ (seamFormA G p) fun α hα => by
    cases p with
    | zero =>
      show pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1 ∈ exactForms (𝓡 n) G.S 0
      rw [show α.1.1 = 0 from (Submodule.mem_bot ℝ).1 hα, pullback_zero]
      exact zero_mem _
    | succ p =>
      obtain ⟨⟨mu, hmu⟩, hd⟩ := hα
      exact ⟨⟨_, hmu.1.pullback G.contMDiff_incl_seam₁⟩,
        (extDeriv_pullback hmu.1 G.contMDiff_incl_seam₁).trans (congrArg _ hd)⟩

/-- The restriction `τ₂ : H(M₂, ∂₂M₂) → H(Σ)` of classes to the seam. -/
def seamB (q : ℕ) : P₂.cohomologyB q →ₗ[ℝ] deRhamCohomology (𝓡 n) G.S q :=
  Submodule.mapQ _ _ (seamFormB G q) fun β hβ => by
    cases q with
    | zero =>
      show pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β.1.1 ∈ exactForms (𝓡 n) G.S 0
      rw [show β.1.1 = 0 from (Submodule.mem_bot ℝ).1 hβ, pullback_zero]
      exact zero_mem _
    | succ q =>
      obtain ⟨⟨mu, hmu⟩, hd⟩ := hβ
      exact ⟨⟨_, hmu.1.pullback G.contMDiff_incl_seam₂⟩,
        (extDeriv_pullback hmu.1 G.contMDiff_incl_seam₂).trans (congrArg _ hd)⟩

/-- The integral of the wedge product over the seam depends only on the classes of the forms. -/
theorem exists_poincare (q p : ℕ) :
    ∃ S : deRhamCohomology (𝓡 n) G.S q →ₗ[ℝ] deRhamCohomology (𝓡 n) G.S p →ₗ[ℝ] ℝ,
      ∀ β α, S (seamClass G q β) (seamClass G p α) =
        integral (𝓡 n) G.seamOrientation (wedgeForms β.1.1 α.1.1) := by
  by_cases hpq : q + p = n
  swap
  · refine ⟨0, fun β α => ?_⟩
    rw [integral, dif_neg (by rw [finrank_euclideanSpace_fin]; omega)]
    rfl
  have hdim : q + p = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hpq
  have hd : ∀ {m} (α : LinearMap.ker (extDerivLinear (𝓡 n) G.S m)),
      Manifold.extDeriv (𝓡 n) α.1.1 = 0 := fun α => LinearMap.mem_ker.1 α.2
  let F : LinearMap.ker (extDerivLinear (𝓡 n) G.S q) →ₗ[ℝ]
      LinearMap.ker (extDerivLinear (𝓡 n) G.S p) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun β α => LocalCohomology.pairing G.seamOrientation β.1.1 α.1.1)
    (fun β β' α => integral_wedgeForms_add_left _ β.1.2 β'.1.2 α.1.2)
    (fun c β α => LocalCohomology.pairing_smul_left G.seamOrientation hdim c _ _)
    (fun β α α' => integral_wedgeForms_add_right _ β.1.2 α.1.2 α'.1.2)
    (fun c β α => LocalCohomology.pairing_smul_right G.seamOrientation hdim c _ _)
  refine PolarisedManifold.exists_descend (seamClass_surjective G q) (seamClass_surjective G p) F
    (fun β hβ α => ?_) fun α hα β => ?_
  · have hβ' := (Submodule.Quotient.mk_eq_zero _ (x := β)).1 hβ
    cases q with
    | zero =>
      refine BoundaryKernel.integral_eq_zero _ fun x => BoundaryKernel.wedgeForms_eq_zero_left ?_
      rw [show β.1.1 = 0 from (Submodule.mem_bot ℝ).1 hβ']
      rfl
    | succ l =>
      obtain ⟨lam, hlam⟩ := hβ'
      have h := G.seam_stokes (L' := β.1.1) (N' := 0) (show l + p + 1 = n by omega) lam.2 α.1.2
        hlam (hd α)
      rw [BoundaryKernel.integral_eq_zero G.seamOrientation
        (α := wedgeForms _ (0 : (x : G.S) → TangentSpace (𝓡 n) x [⋀^Fin (p + 1)]→L[ℝ] ℝ))
        fun x => BoundaryKernel.wedgeForms_eq_zero_right rfl, mul_zero, add_zero] at h
      exact h
  · have hα' := (Submodule.Quotient.mk_eq_zero _ (x := α)).1 hα
    cases p with
    | zero =>
      refine BoundaryKernel.integral_eq_zero _ fun x => BoundaryKernel.wedgeForms_eq_zero_right ?_
      rw [show α.1.1 = 0 from (Submodule.mem_bot ℝ).1 hα']
      rfl
    | succ m =>
      obtain ⟨mu, hmu⟩ := hα'
      have h := G.seam_stokes (L' := 0) (N' := α.1.1) (show q + m + 1 = n by omega) β.1.2 mu.2
        (hd β) hmu
      rw [BoundaryKernel.integral_eq_zero G.seamOrientation
        (α := wedgeForms (0 : (x : G.S) → TangentSpace (𝓡 n) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) _)
        fun x => BoundaryKernel.wedgeForms_eq_zero_left rfl, zero_add, mul_eq_zero] at h
      exact h.resolve_left (pow_ne_zero _ (by norm_num))

/-- The Poincaré pairing `∫_Σ β ∧ α` of the seam, zero unless the degrees add up to its
dimension. -/
def poincare (q p : ℕ) :
    deRhamCohomology (𝓡 n) G.S q →ₗ[ℝ] deRhamCohomology (𝓡 n) G.S p →ₗ[ℝ] ℝ :=
  Classical.epsilon fun b => ∀ β α, b (seamClass G q β) (seamClass G p α) =
    integral (𝓡 n) G.seamOrientation (wedgeForms β.1.1 α.1.1)

/-- The Poincaré pairing of the classes of two forms is the integral of their wedge product. -/
theorem poincare_class (β : LinearMap.ker (extDerivLinear (𝓡 n) G.S q))
    (α : LinearMap.ker (extDerivLinear (𝓡 n) G.S p)) :
    poincare G q p (seamClass G q β) (seamClass G p α) =
      integral (𝓡 n) G.seamOrientation (wedgeForms β.1.1 α.1.1) :=
  Classical.epsilon_spec (exists_poincare G q p) β α

/-- The Poincaré pairing of the restrictions of two classes is the integral over the seam of the
wedge product of their forms. -/
theorem poincare_seam (β : P₂.closedB q) (α : P₁.closedA p) :
    poincare G q p (seamB G q (P₂.classB q β)) (seamA G p (P₁.classA p α)) =
      integral (𝓡 n) G.seamOrientation
        (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β.1.1)
          (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1)) :=
  poincare_class G (seamFormB G q β) (seamFormA G p α)

/-- A class on the first piece comes from the glued manifold if and only if its restriction to the
seam is orthogonal to those of the classes on the second piece. -/
theorem exists_restrictA_eq_iff (x : P₁.cohomologyA p) : (∃ x', restrictA G p x' = x) ↔
    ∀ q y, poincare G q p (seamB G q y) (seamA G p x) = 0 := by
  obtain ⟨α, rfl⟩ := classA_surjective P₁ _ x
  refine Iff.trans ⟨?_, ?_⟩ ((exists_restriction_eq_iffA G α).trans ⟨fun h q y => ?_,
    fun h q _ β => (poincare_seam G β α).symm.trans (h q _)⟩)
  · rintro ⟨x, hx⟩
    obtain ⟨α', rfl⟩ := classA_surjective P _ x
    obtain ⟨α₁, hα₁⟩ := exists_restrictA G α'
    exact ⟨α', α₁, hα₁, (restrictA_class G α' α₁ hα₁).symm.trans hx⟩
  · rintro ⟨α', α₁, hα₁, h⟩
    exact ⟨_, (restrictA_class G α' α₁ hα₁).trans h⟩
  · obtain ⟨β, rfl⟩ := classB_surjective P₂ _ y
    by_cases hpq : q + p = n
    · exact (poincare_seam G β α).trans (h q hpq β)
    · rw [poincare_seam, integral, dif_neg (by rw [finrank_euclideanSpace_fin]; omega)]

/-- A class on the second piece comes from the glued manifold if and only if its restriction to
the seam is orthogonal to those of the classes on the first piece. -/
theorem exists_restrictB_eq_iff (y : P₂.cohomologyB q) : (∃ y', restrictB G q y' = y) ↔
    ∀ p x, poincare G q p (seamB G q y) (seamA G p x) = 0 := by
  obtain ⟨β, rfl⟩ := classB_surjective P₂ _ y
  refine Iff.trans ⟨?_, ?_⟩ ((exists_restriction_eq_iffB G β).trans ⟨fun h p x => ?_,
    fun h p _ α => (poincare_seam G β α).symm.trans (h p _)⟩)
  · rintro ⟨y, hy⟩
    obtain ⟨β', rfl⟩ := classB_surjective P _ y
    obtain ⟨β₂, hβ₂⟩ := exists_restrictB G β'
    exact ⟨β', β₂, hβ₂, (restrictB_class G β' β₂ hβ₂).symm.trans hy⟩
  · rintro ⟨β', β₂, hβ₂, h⟩
    exact ⟨_, (restrictB_class G β' β₂ hβ₂).trans h⟩
  · obtain ⟨α, rfl⟩ := classA_surjective P₁ _ x
    by_cases hpq : q + p = n
    · exact (poincare_seam G β α).trans (h p hpq α)
    · rw [poincare_seam, integral, dif_neg (by rw [finrank_euclideanSpace_fin]; omega)]

end FurtherNotions.ReducedSpace
