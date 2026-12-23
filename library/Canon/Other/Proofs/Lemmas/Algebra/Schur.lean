import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Irreducible

/-!
# Central elements in irreducible representations of algebras

Over an algebraically closed field a central element acts by a scalar in every finite-dimensional
irreducible representation, and that scalar is unique.
-/

namespace Canon

variable {k A V : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]

/-- The space of an irreducible representation is nonzero. -/
theorem nontrivial_of_isIrreducible {ρ : A →ₐ[k] Module.End k V}
    (hρ : Representation.IsIrreducible (ρ : A →* Module.End k V)) : Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  obtain ⟨W₁, W₂, hne⟩ := hρ.toNontrivial
  exact hne (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))

/-- An endomorphism commuting with an irreducible representation is a scalar. -/
theorem exists_scalar_of_commute [IsAlgClosed k] [FiniteDimensional k V]
    {ρ : A →ₐ[k] Module.End k V} (hρ : Representation.IsIrreducible (ρ : A →* Module.End k V))
    {f : Module.End k V} (hf : ∀ a, f * ρ a = ρ a * f) :
    ∃ c : k, f = algebraMap k (Module.End k V) c := by
  have := hρ
  have : Nontrivial V := nontrivial_of_isIrreducible hρ
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  let W : Subrepresentation (ρ : A →* Module.End k V) :=
    ⟨f.eigenspace c, fun a v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have h := LinearMap.congr_fun (hf a) v
      simp only [Module.End.mul_apply] at h
      simpa [h] using congrArg (ρ a) hv⟩
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  rcases eq_bot_or_eq_top W with hW | hW
  · exact absurd (congrArg Subrepresentation.toSubmodule hW) hc
  · have : v ∈ W.toSubmodule := by rw [hW]; exact Submodule.mem_top
    simpa [Module.algebraMap_end_apply] using Module.End.mem_eigenspace_iff.1 this

/-- The centre acts on a finite-dimensional irreducible representation through an algebra map to
the field. -/
theorem exists_algHom_center [IsAlgClosed k] [FiniteDimensional k V]
    {ρ : A →ₐ[k] Module.End k V} (hρ : Representation.IsIrreducible (ρ : A →* Module.End k V)) :
    ∃ τ : Subalgebra.center k A →ₐ[k] k,
      ∀ z : Subalgebra.center k A, ρ (z : A) = algebraMap k (Module.End k V) (τ z) := by
  have := nontrivial_of_isIrreducible hρ
  have hinj := (algebraMap k (Module.End k V)).injective
  have h (z : Subalgebra.center k A) : ∃ c : k, ρ (z : A) = algebraMap k _ c :=
    exists_scalar_of_commute hρ fun a => by
      rw [← map_mul, ← map_mul, (Subalgebra.mem_center_iff.1 z.2 a)]
  choose c hc using h
  exact ⟨{ toFun := c
           map_one' := hinj (by rw [← hc]; simp)
           map_mul' := fun x y => hinj (by rw [← hc, map_mul, ← hc, ← hc]; simp)
           map_zero' := hinj (by rw [← hc]; simp)
           map_add' := fun x y => hinj (by rw [← hc, map_add, ← hc, ← hc]; simp)
           commutes' := fun r => hinj (by rw [← hc]; simp) }, hc⟩

/-- Two maps by which the centre acts on equivalent representations, the second irreducible, are
equal. -/
theorem algHom_center_eq_of_equiv {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : A →ₐ[k] Module.End k V} {σ : A →ₐ[k] Module.End k W}
    (hσ : Representation.IsIrreducible (σ : A →* Module.End k W))
    (e : Representation.Equiv (ρ : A →* Module.End k V) (σ : A →* Module.End k W))
    {τ τ' : Subalgebra.center k A →ₐ[k] k}
    (h : ∀ z : Subalgebra.center k A, ρ (z : A) = algebraMap k (Module.End k V) (τ z))
    (h' : ∀ z : Subalgebra.center k A, σ (z : A) = algebraMap k (Module.End k W) (τ' z)) :
    τ = τ' := by
  have := nontrivial_of_isIrreducible hσ
  refine AlgHom.ext fun z => (algebraMap k (Module.End k W)).injective
    (Eq.trans ?_ (h' z))
  refine LinearMap.ext fun w => ?_
  have := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' (z : A))
    (e.toLinearEquiv.symm w)
  have h2 : e.toLinearEquiv (e.toLinearEquiv.symm w) = w := e.toLinearEquiv.apply_symm_apply w
  simp_all [Module.algebraMap_end_apply]

end Canon
