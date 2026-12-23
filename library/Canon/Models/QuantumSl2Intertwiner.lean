import Canon.RingTheory.HopfAlgebra.Spherical
import Mathlib.Data.Complex.Basic

namespace QuantumSl2Intertwiner

open QuantumSl2

/-- A linear map `f : V → W` that commutes with the images of the generators `E, F, K, K⁻¹, H`
under two algebra maps `ρV`, `ρW` from `U_q sl(2)` commutes with the image of every element. -/
theorem comm_of_gen {q : ℂˣ} {r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρV : Restricted ℂ q r →ₐ[ℂ] Module.End ℂ V)
    (ρW : Restricted ℂ q r →ₐ[ℂ] Module.End ℂ W) (f : V →ₗ[ℂ] W)
    (h : ∀ g : GeneratorH, f ∘ₗ ρV (Restricted.gen g) = ρW (Restricted.gen g) ∘ₗ f) :
    ∀ a, f ∘ₗ ρV a = ρW a ∘ₗ f := by
  intro a
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (RestrictedRel ℂ q r) a
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    ext v
    simp [Module.algebraMap_end_apply]
  | grade1 g => exact h g
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

end QuantumSl2Intertwiner
