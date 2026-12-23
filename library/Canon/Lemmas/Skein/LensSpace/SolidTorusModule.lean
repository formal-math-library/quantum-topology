/-
The skein module of the solid torus with the gluing action of the skein algebra of the torus.
-/
import Canon.Lemmas.Skein.LensSpace.ShellCollar
import Canon.Lemmas.Skein.LensSpace.ShellKernel

/-!
# The skein module of the solid torus as a module

The quotient `Skein.SolidTorusSkein` of the skein algebra of the torus is the skein module of the
solid torus, on which links in a collar of the boundary torus act by gluing.

## Main results

* `Skein.Lens.exists_linearEquiv_collarAction`
-/

noncomputable section

namespace Skein.Lens

/-- **The module of the solid torus.** The quotient of the skein algebra of the torus is isomorphic
to the Kauffman bracket skein module of the solid torus.  The isomorphism takes the class of an
element to its image in the solid torus, and the multiplication by elements of the skein algebra to
the gluing of links along a collar of the boundary. -/
theorem exists_linearEquiv_collarAction (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ Φ : SolidTorusSkein R A ≃ₗ[R] SkeinModule (thickenedOrientation annulusOrientation) R A,
      (∀ x, Φ (SolidTorusSkein.mk R A (torusIdentification R A x)) = solidTorusPush R A x) ∧
      ∀ x z, Φ (torusIdentification R A x • z) = collarAction isCollarOfEnd_shell R A x (Φ z) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_solidTorusSkein R A (torusIdentification R A)
    (torusIdentification_torusThreaded R A)
  refine ⟨Φ, hΦ, fun x z => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, SolidTorusSkein.mk R A (torusIdentification R A y) = z := by
    obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ z
    exact ⟨(torusIdentification R A).symm k, by rw [AlgEquiv.apply_symm_apply]; rfl⟩
  rw [← map_smul, smul_eq_mul, ← map_mul, hΦ, hΦ, map_shell_mul]

end Skein.Lens
