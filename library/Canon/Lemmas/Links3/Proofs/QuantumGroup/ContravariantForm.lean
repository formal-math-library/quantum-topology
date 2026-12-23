import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.ContravariantForm
import Canon.Published3.Hopf.BraidedForm

/-!
# Contravariant forms at a parameter on the unit circle

`Canon.LusztigSpecialisation.IsContravariantForm` asks of a form on a module over the quantum group
at a parameter `ζ` of absolute value one that the star of every element of the integral form is
adjoint to it. The same is then true of every element of the quantum group: the form is an official
contravariant form.
-/

open Canon ComplexConjugate

namespace Published3.Links.ContravariantForm

variable {I : Type*} {D : CartanDatum I} {ζ : ℂˣ} (hζ : conj (ζ : ℂ) = ((ζ⁻¹ : ℂˣ) : ℂ))
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower ℂ (LusztigSpecialisation D ζ) V]

/-- The contravariant forms of the proofs are the official ones for the star of the quantum group at
`ζ`. -/
theorem isContravariantForm_iff {G : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} :
    LusztigSpecialisation.IsContravariantForm D ζ G ↔
      IsContravariant (LusztigSpecialisation.star hζ)
        (Algebra.lsmul ℂ ℂ V : LusztigSpecialisation D ζ →ₐ[ℂ] _) (Algebra.lsmul ℂ ℂ V) G :=
  ⟨fun hG => hG.apply_smul hζ, fun hG u x y => by
    rw [← LusztigSpecialisation.star_ofForm hζ]
    exact hG _ x y⟩

end Published3.Links.ContravariantForm
