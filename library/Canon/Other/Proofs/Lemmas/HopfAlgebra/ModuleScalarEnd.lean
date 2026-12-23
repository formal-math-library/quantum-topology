import Canon.Other.Proofs.Lemmas.HopfAlgebra.Involutory.Modules
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Endomorphisms of simple modules over an algebraically closed field

A simple finite-dimensional module over an algebraically closed field has only the scalars as
endomorphisms.
-/

open CategoryTheory

namespace Canon.InvolutoryHopf

universe u v

/-- Over an algebraically closed field a simple module has scalar endomorphisms. -/
theorem hasScalarEnd_of_simple {k : Type u} [Field k] [IsAlgClosed k] {A : Type v} [Ring A]
    [HopfAlgebra k A] (X : FinDimModule k A) (hX : Simple X) : HasScalarEnd_o k X := by
  have hs := isSimpleModule_of_simple X
  have : Nontrivial X := IsSimpleModule.nontrivial A X
  refine ⟨⟨smul_left_injective k (id_nonzero X), fun f => ?_⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.hom.hom.hom : Module.End k X)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  let L : X →ₗ[A] X := FinDimModule.homEquiv X X (f - c • 𝟙 X)
  have hLx : L x = 0 := sub_eq_zero.2 hx.apply_eq_smul
  rcases LinearMap.bijective_or_eq_zero L with h | h
  · exact absurd (h.1 (hLx.trans (map_zero L).symm)) hx.2
  · exact (sub_eq_zero.1 ((FinDimModule.homEquiv X X).injective
      (h.trans (LinearMap.ext fun _ => rfl)))).symm

end Canon.InvolutoryHopf
