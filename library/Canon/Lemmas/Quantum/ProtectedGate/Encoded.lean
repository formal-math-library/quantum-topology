import Canon.Quantum.QubitSpace
import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Encoded operators

Let `V` be an isometry of a register of logical qubits onto a subspace `C` of a register of
physical qubits. A unitary `U` that maps `C` into itself induces the unitary `V† U V` on the
logical register, and this is a homomorphism from the group of these unitaries.

## Main definitions

* `Quantum.preserverSubgroup`: the unitaries that map a subspace into itself.
* `Quantum.encodeHom`: the homomorphism `U ↦ V† U V`.
-/

namespace Quantum

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The group of the unitaries that map the subspace `C` into itself; as the space is finite
dimensional they map it onto itself. -/
def preserverSubgroup (C : Submodule ℂ (QubitSpace ι)) :
    Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) where
  carrier := {U | ∀ ψ ∈ C, (U : QubitSpace ι →L[ℂ] QubitSpace ι) ψ ∈ C}
  one_mem' := fun ψ hψ => by simpa using hψ
  mul_mem' := fun {U U'} hU hU' ψ hψ => by
    simpa using hU _ (hU' ψ hψ)
  inv_mem' := fun {U} hU ψ hψ => by
    have hid : ∀ φ, ((U⁻¹ : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
        QubitSpace ι →L[ℂ] QubitSpace ι) ((U : QubitSpace ι →L[ℂ] QubitSpace ι) φ) = φ := fun φ =>
      congrArg (fun W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) =>
        (W : QubitSpace ι →L[ℂ] QubitSpace ι) φ) (inv_mul_cancel U)
    set f := ((U : QubitSpace ι →L[ℂ] QubitSpace ι) : QubitSpace ι →ₗ[ℂ] QubitSpace ι)
    have hinj : Function.Injective f := Function.LeftInverse.injective hid
    have hmap : C.map f = C := Submodule.eq_of_le_of_finrank_le
      (Submodule.map_le_iff_le_comap.mpr hU)
      (Submodule.equivMapOfInjective f hinj C).finrank_eq.le
    rw [← hmap] at hψ
    obtain ⟨φ, hφ, rfl⟩ := hψ
    change ((U⁻¹ : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
      QubitSpace ι →L[ℂ] QubitSpace ι) ((U : QubitSpace ι →L[ℂ] QubitSpace ι) φ) ∈ C
    rwa [hid]

variable {C : Submodule ℂ (QubitSpace ι)} (V : QubitSpace κ →ₗᵢ[ℂ] QubitSpace ι)
  (hV : V.toLinearMap.range = C)

include hV in
/-- The encoded operator `V† A V` is intertwined with `A` by `V` when `A` preserves the image. -/
theorem apply_adjoint_comp {A : QubitSpace ι →L[ℂ] QubitSpace ι} (hA : ∀ ψ ∈ C, A ψ ∈ C)
    (x : QubitSpace κ) :
    V ((V.toContinuousLinearMap.adjoint ∘L A ∘L V.toContinuousLinearMap) x) = A (V x) := by
  obtain ⟨y, hy⟩ : A (V x) ∈ V.toLinearMap.range := hV ▸ hA _ (hV ▸ LinearMap.mem_range_self _ x)
  change V y = A (V x) at hy
  change V (V.toContinuousLinearMap.adjoint (A (V x))) = A (V x)
  rw [← hy]
  congr 1
  refine ext_inner_right ℂ fun z => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact V.inner_map_map y z

/-- The homomorphism sending a unitary that preserves the image `C` of an isometry `V` to the
encoded unitary `V† U V`. -/
noncomputable def encodeHom :
    preserverSubgroup C →* unitary (QubitSpace κ →L[ℂ] QubitSpace κ) :=
  have key : ∀ U : preserverSubgroup C,
      ∀ x, V ((V.toContinuousLinearMap.adjoint ∘L
        ((U.1 : QubitSpace ι →L[ℂ] QubitSpace ι) ∘L V.toContinuousLinearMap)) x) =
          (U.1 : QubitSpace ι →L[ℂ] QubitSpace ι) (V x) := fun U => apply_adjoint_comp V hV U.2
  let f : preserverSubgroup C → (QubitSpace κ →L[ℂ] QubitSpace κ) := fun U =>
    V.toContinuousLinearMap.adjoint ∘L
      ((U.1 : QubitSpace ι →L[ℂ] QubitSpace ι) ∘L V.toContinuousLinearMap)
  have hmul : ∀ U U', f (U * U') = f U * f U' := fun U U' => by
    ext1 x
    apply V.injective
    rw [key, mul_apply_eq_comp, key, key]
    rfl
  have hone : f 1 = 1 := by
    ext1 x
    apply V.injective
    rw [key]
    rfl
  have hstar : ∀ U, star (f U) = f U⁻¹ := fun U => by
    simp only [f, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, Subgroup.coe_inv, ← Unitary.star_eq_inv,
      Unitary.coe_star, ContinuousLinearMap.comp_assoc]
  { toFun := fun U => ⟨f U, by
      rw [Unitary.mem_iff, hstar, ← hmul, ← hmul, inv_mul_cancel, mul_inv_cancel, hone]
      exact ⟨rfl, rfl⟩⟩
    map_one' := Subtype.ext hone
    map_mul' := fun U U' => Subtype.ext (hmul U U') }

/-- The encoded unitary is `V† U V`. -/
theorem coe_encodeHom (U : preserverSubgroup C) :
    (encodeHom V hV U : QubitSpace κ →L[ℂ] QubitSpace κ) =
      V.toContinuousLinearMap.adjoint ∘L
        ((U.1 : QubitSpace ι →L[ℂ] QubitSpace ι) ∘L V.toContinuousLinearMap) := rfl

/-- The isometry intertwines a unitary with its encoded unitary. -/
theorem apply_encodeHom (U : preserverSubgroup C) (x : QubitSpace κ) :
    V ((encodeHom V hV U : QubitSpace κ →L[ℂ] QubitSpace κ) x) =
      (U.1 : QubitSpace ι →L[ℂ] QubitSpace ι) (V x) :=
  apply_adjoint_comp V hV U.2 x

/-- A unitary that agrees on the image with an operator intertwined with `W` encodes to `W`. -/
theorem encodeHom_eq_of_apply {U : preserverSubgroup C} {W : QubitSpace κ →L[ℂ] QubitSpace κ}
    (h : ∀ x, (U.1 : QubitSpace ι →L[ℂ] QubitSpace ι) (V x) = V (W x)) :
    (encodeHom V hV U : QubitSpace κ →L[ℂ] QubitSpace κ) = W := by
  ext1 x
  exact V.injective (by rw [apply_encodeHom, h])

end Quantum
