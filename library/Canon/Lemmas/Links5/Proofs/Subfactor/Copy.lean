import Canon.Bridge.Proofs.Subfactor.Algebra
import Canon.Lemmas.Links5.Proofs.Subfactor.StandardForm
import Canon.Other.Proofs.Lemmas.Subfactor.FrameIndex

/-!
# Subfactors of a factor and of its space-free copy

Let `M` be a von Neumann algebra with a trace and `θ` a trace-preserving isomorphism of a
space-free II₁ factor `M'` onto it. The subfactors of `M'` correspond to the von Neumann subalgebras
of `M` that are factors of type II₁.

## Main definitions

* `Links5.IsCopy τ θ`: `θ` carries the trace of `M'` to `τ`.
* `Links5.Corresponds θ R R'`: `θ` carries the subfactor `R'` onto `R`.
-/

universe u v

namespace Links5

open VonNeumannAlgebra
open Canon.FiniteVonNeumannAlgebra (tr)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {M' : Type v} [CStarAlgebra M'] [Canon.FiniteVonNeumannAlgebra M']
  [Canon.IIOneFactor M'] {τ : (H →L[ℂ] H) → ℂ} {θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra}
  {R Q : VonNeumannAlgebra H} {R' Q' : Canon.Subfactor M'}

/-- The isomorphism `θ` carries the trace of the space-free factor to the trace `τ` of `M`. -/
def IsCopy (τ : (H →L[ℂ] H) → ℂ) (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) : Prop :=
  M.IsTrace τ ∧ ∀ x, tr x = τ (θ x)

/-- The isomorphism `θ` carries the subfactor `R'` onto the von Neumann subalgebra `R` of `M`. -/
def Corresponds (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) (R : VonNeumannAlgebra H)
    (R' : Canon.Subfactor M') : Prop :=
  R ≤ M ∧ ∀ x, (θ x : H →L[ℂ] H) ∈ R ↔ x ∈ R'

namespace Corresponds

theorem exists_eq (h : Corresponds θ R R') {x : H →L[ℂ] H} (hx : x ∈ R) :
    ∃ x' ∈ R', (θ x' : H →L[ℂ] H) = x := by
  have h1 : (θ (θ.symm ⟨x, h.1 hx⟩) : H →L[ℂ] H) = x :=
    congrArg Subtype.val (θ.apply_symm_apply ⟨x, h.1 hx⟩)
  exact ⟨θ.symm ⟨x, h.1 hx⟩, (h.2 _).1 (h1.symm ▸ hx), h1⟩

theorem subset_iff (hQ : Corresponds θ Q Q') (hR : Corresponds θ R R') :
    (Q' : Set M') ⊆ R' ↔ Q ≤ R := by
  constructor
  · intro h x hx
    obtain ⟨x', hx', rfl⟩ := hQ.exists_eq hx
    exact (hR.2 x').2 (h hx')
  · exact fun h x hx => (hR.2 x).1 (h ((hQ.2 x).2 hx))

/-- What corresponds to a subfactor is a factor of type II₁. -/
theorem isIIOneFactor (h : Corresponds θ R R') (hτ : IsCopy τ θ) : R.IsIIOneFactor := by
  refine ⟨fun z hz hc => ?_, fun hfin => R'.not_finiteDimensional' ?_, τ, hτ.1.of_le h.1⟩
  · obtain ⟨z, hz', rfl⟩ := h.exists_eq hz
    have hzc : (⟨z, hz'⟩ : R'.toStarSubalgebra) ∈ Set.center R'.toStarSubalgebra := by
      refine Semigroup.mem_center_iff.2 fun g => Subtype.ext (θ.injective (Subtype.ext ?_))
      show (θ ((g : M') * z) : H →L[ℂ] H) = θ (z * g)
      rw [map_mul, map_mul]
      exact mem_commutant_iff.1 hc _ ((h.2 g).2 g.2)
    rw [R'.center_eq'] at hzc
    obtain ⟨c, hc'⟩ := hzc
    have h1 : z = c • (1 : M') := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (congrArg Subtype.val hc').symm
    exact ⟨c, by rw [h1, map_smul, map_one]; rfl⟩
  · let f : R'.toStarSubalgebra →ₗ[ℂ] R.toStarSubalgebra :=
      { toFun := fun x => ⟨θ (x : M'), (h.2 x).2 x.2⟩
        map_add' := fun x y => Subtype.ext
          (congrArg (fun z : M.toStarSubalgebra => (z : H →L[ℂ] H)) (map_add θ (x : M') y))
        map_smul' := fun c x => Subtype.ext
          (congrArg (fun z : M.toStarSubalgebra => (z : H →L[ℂ] H)) (map_smul θ c (x : M'))) }
    exact FiniteDimensional.of_injective f fun x y hxy => Subtype.ext (θ.injective
      (Subtype.ext (congrArg (fun z : R.toStarSubalgebra => (z : H →L[ℂ] H)) hxy)))

end Corresponds

/-- Every von Neumann subalgebra of `M` that is a factor of type II₁ corresponds to a subfactor. -/
theorem exists_corresponds (hτ : IsCopy τ θ) (hM : M.IsIIOneFactor) (hR : R.IsIIOneFactor)
    (hRM : R ≤ M) : ∃ R' : Canon.Subfactor M', Corresponds θ R R' := by
  obtain ⟨M₁, _, _, _, θ₁, P, htr, hP⟩ := exists_other_model hR hM hRM hτ.1
  let j : P →⋆ₐ[ℂ] M' := ((θ₁.trans θ.symm : M₁ ≃⋆ₐ[ℂ] M') : M₁ →⋆ₐ[ℂ] M').comp
    P.toStarSubalgebra.subtype
  have hj : ∀ x : P, (θ (j x) : H →L[ℂ] H) = θ₁ (x : M₁) := fun x =>
    congrArg Subtype.val (θ.apply_symm_apply (θ₁ (x : M₁)))
  have hjtr : ∀ x, tr (j x) = tr x := fun x => by
    rw [hτ.2, hj]
    exact (htr x).symm
  refine ⟨Canon.Subfactor.ofRange j hjtr, hRM, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have h1 : θ₁ (θ₁.symm (θ x)) = θ x := θ₁.apply_symm_apply (θ x)
    have h2 : θ₁.symm (θ x) ∈ P := (hP _).1 (by rwa [h1])
    refine ⟨⟨_, h2⟩, θ.injective (Subtype.ext ?_)⟩
    exact (hj ⟨_, h2⟩).trans (congrArg Subtype.val h1)
  · rintro ⟨y, rfl⟩
    exact (hj y).symm ▸ (hP y).2 y.2

/-- The left multiplications on `L²(M')` are a copy of `M'`. -/
theorem isCopy_standardEquiv : IsCopy (vacuumTrace M') (standardEquiv M') :=
  ⟨isTrace_vacuumTrace _, fun x => (vacuumTrace_leftMul x).symm⟩

theorem corresponds_standardEquiv (R' : Canon.Subfactor M') :
    Corresponds (standardEquiv M') (standardForm R') R' :=
  ⟨fun _ ⟨x, _, h⟩ => ⟨x, Canon.Subfactor.mem_self x, h⟩, fun _ => leftMul_mem_standardForm⟩

end Links5
