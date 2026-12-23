/-
The evaluation of polynomials at the classes kappa and psi.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.DegreePart
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Facts
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Stable.Evaluation
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaDegree

/-!
# Polynomials in the classes `κ` and `ψ`

The polynomials in weighted variables are evaluated at the classes `κ_1, κ_2, …, ψ_1, …, ψ_m` of
the moduli spaces and, by restriction, of the smooth curves.

## Main definitions

* `StableMappingClass.Recon.tautEval M g m`: evaluation at `κ_1, κ_2, …, ψ_1, …, ψ_m`.
* `StableMappingClass.Recon.smoothEval M g m`: its restriction to the smooth curves.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli MvPolynomial

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1})

/-- The weights of `κ_1, κ_2, …, ψ_1, …, ψ_m`. -/
def tautWeight (m : ℕ) : ℕ ⊕ Fin m → ℕ :=
  Sum.elim (fun i => i + 1) fun _ => 1

/-- The classes `κ_1, κ_2, …, ψ_1, …, ψ_m`. -/
def tautClass (g m : ℕ) : ℕ ⊕ Fin m → ComplexCohomology (M.space g m) :=
  Sum.elim (fun i => degreePart (M.space g m) (2 * (i + 1)) (kappaClass M (i + 1) g m))
    fun a => M.psiClass a

/-- The degrees of the classes. -/
theorem isPureDegree_tautClass (g m : ℕ) (s : ℕ ⊕ Fin m) :
    IsPureDegree (2 * tautWeight m s) (tautClass M g m s) := by
  rcases s with i | a
  · exact isPureDegree_degreePart _ _
  · exact ⟨M.psi a, rfl⟩

/-- Evaluation at the classes `κ` and `ψ`. -/
def tautEval (g m : ℕ) : MvPolynomial (ℕ ⊕ Fin m) ℂ →ₐ[ℂ] ComplexCohomology (M.space g m) :=
  evenAeval (tautClass M g m) (isPureDegree_tautClass M g m)

/-- Evaluation at the classes `κ` and `ψ` on the smooth curves. -/
def smoothEval (g m : ℕ) : MvPolynomial (ℕ ⊕ Fin m) ℂ →ₐ[ℂ]
    ComplexCohomology ((M.toModularGluingData.boundary g m)ᶜ : Set (M.space g m)) :=
  (ComplexCohomology.pullback (smoothInclusion M g m)).comp (tautEval M g m)

end StableMappingClass.Recon
