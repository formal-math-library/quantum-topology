/-
Representations with finite image: unitary matrices, and failure of density.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.Topology.Instances.Matrix
import Canon.Lemmas.JonesRep.SpecialUnitary

/-!
# Representations of a group with finite image

A finite-dimensional complex representation with finite image is unitary in some basis, and in
no basis is its closure large enough to contain `SU(n)`, `n ≥ 2`.

## Main results

* `Subrepresentation.finite_range_toRepresentation`: finiteness passes to subrepresentations.
* `Representation.exists_basis_toMatrix_mem_unitaryGroup`: unitarity by averaging.
* `Representation.finite_closure_range_toMatrix`: the closure of the image is finite and does
  not contain the special unitary group.
-/

open Module

/-- A subrepresentation of a representation with finite image has finite image. -/
theorem Subrepresentation.finite_range_toRepresentation {k G W : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid W] [Module k W] {ρ : Representation k G W} (h : (Set.range ρ).Finite)
    (V : Subrepresentation ρ) : (Set.range V.toRepresentation).Finite := by
  refine Set.Finite.of_finite_image (f := fun f => V.toSubmodule.subtype.comp f) ?_
    fun f _ g _ hfg => LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hfg v)
  refine (h.image fun f => f.comp V.toSubmodule.subtype).subset ?_
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact ⟨ρ g, ⟨g, rfl⟩, LinearMap.ext fun v => rfl⟩

namespace Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}

/-- A finite-dimensional complex representation with finite image is unitary in some basis. -/
theorem exists_basis_toMatrix_mem_unitaryGroup [FiniteDimensional ℂ V] (h : (Set.range ρ).Finite) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V,
      ∀ g, LinearMap.toMatrix b b (ρ g) ∈ Matrix.unitaryGroup (Fin (finrank ℂ V)) ℂ := by
  classical
  have := h.fintype
  let φ : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
    (Module.finBasis ℂ V).equivFun ≪≫ₗ (WithLp.linearEquiv 2 ℂ (Fin (finrank ℂ V) → ℂ)).symm
  let Φ : V →ₗ[ℂ] PiLp 2 fun _ : Set.range ρ => EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ
      LinearMap.pi fun f : Set.range ρ => φ.toLinearMap ∘ₗ (f : V →ₗ[ℂ] V)
  have hΦ : ∀ x f, Φ x f = φ ((f : V →ₗ[ℂ] V) x) := fun x f => rfl
  have hinner : ∀ g x y, inner ℂ (Φ (ρ g x)) (Φ (ρ g y)) = inner ℂ (Φ x) (Φ y) := by
    intro g x y
    rw [PiLp.inner_apply, PiLp.inner_apply]
    have hmem : ∀ f : Set.range ρ, (f : V →ₗ[ℂ] V) * ρ g ∈ Set.range ρ := by
      rintro ⟨_, a, rfl⟩
      exact ⟨a * g, map_mul ρ a g⟩
    have hinj : Function.Injective fun f : Set.range ρ => (⟨_, hmem f⟩ : Set.range ρ) := by
      intro f₁ f₂ e
      have e' := congrArg (fun f : Set.range ρ => (f : V →ₗ[ℂ] V) * ρ g⁻¹) e
      simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at e'
      exact Subtype.ext e'
    refine Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 hinj) _ _ fun f => ?_
    simp only [hΦ, Module.End.mul_apply]
  have hker : Function.Injective Φ := fun x y e => by
    have e' := congrArg (fun z => z ⟨1, 1, map_one ρ⟩) e
    simpa [hΦ] using e'
  let e : V ≃ₗ[ℂ] LinearMap.range Φ := LinearEquiv.ofInjective Φ hker
  let o := (stdOrthonormalBasis ℂ (LinearMap.range Φ)).reindex (finCongr e.finrank_eq.symm)
  refine ⟨o.toBasis.map e.symm, fun g => ?_⟩
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  have hrepr : ∀ x k, (o.toBasis.map e.symm).repr x k = inner ℂ (o k) (e x) := fun x k => by
    rw [Basis.map_repr, LinearEquiv.trans_apply, e.symm_symm, ← o.repr_apply_apply]
    exact o.coe_toBasis_repr_apply (e x) k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply, hrepr,
    RCLike.star_def, inner_conj_symm, Basis.map_apply, OrthonormalBasis.coe_toBasis]
  rw [o.sum_inner_mul_inner, Matrix.one_apply, ← o.inner_eq_ite]
  refine (hinner g _ _).trans ?_
  have hΦe : ∀ k, Φ (e.symm (o k)) = (o k : PiLp 2 fun _ : Set.range ρ => _) :=
    fun k => congrArg Subtype.val (e.apply_symm_apply (o k))
  rw [hΦe, hΦe]
  rfl

/-- In every basis the image of a representation with finite image has a finite closure, which,
in dimension at least two, does not contain the special unitary group. -/
theorem finite_closure_range_toMatrix (h : (Set.range ρ).Finite)
    (hd : 2 ≤ finrank ℂ V) (b : Basis (Fin (finrank ℂ V)) ℂ V) :
    (closure (Set.range fun g => LinearMap.toMatrix b b (ρ g))).Finite ∧
      ¬ (Matrix.specialUnitaryGroup (Fin (finrank ℂ V)) ℂ :
          Set (Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ)) ⊆
        closure (Set.range fun g => LinearMap.toMatrix b b (ρ g)) := by
  have hfin : (Set.range fun g => LinearMap.toMatrix b b (ρ g)).Finite := by
    rw [Set.range_comp' (LinearMap.toMatrix b b) ρ]
    exact h.image _
  rw [hfin.isClosed.closure_eq]
  refine ⟨hfin, fun hsub => ?_⟩
  have h01 : (⟨0, by omega⟩ : Fin (finrank ℂ V)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  exact JonesRep.infinite_specialUnitary h01 (hfin.subset hsub)

end Representation
