import Canon.Bridge.Proofs.Alexander.ModuleOrder
import Canon.Bridge.Proofs.Lescop.Exponents
import Canon.Lemmas.Alexander.Multivariable
import Canon.Lemmas.RingTheory.GroupRingPi
import Canon.Lemmas.RingTheory.ModuleOrderTransport

/-!
# The two definitions of a multivariable Alexander polynomial agree

For a group with a homomorphism `φ` onto `ℤⁿ` the one definition takes an order of the first
homology of the group with coefficients in the Laurent polynomials, on which the group acts through
`φ`, the other an order of the abelianised kernel of `φ`, on which `ℤⁿ` acts by conjugation.  The
two modules are isomorphic up to the inversion of all variables.

## Main results

* `SharedLemmasB.MultivariableAlexander.isMultivariableAlexanderPolynomial_iff`: for a group.
* `SharedLemmasB.MultivariableAlexander.isMultivariableAlexanderPolynomial_link_iff`: for a link.
-/

open AddMonoidAlgebra Metric
open scoped Manifold

namespace SharedLemmasB.MultivariableAlexander

variable {n : ℕ}

section Group

variable {π : Type} [Group π] (φ : π →* Multiplicative (Fin n → ℤ)) (hφ : Function.Surjective φ)

/-- The abelianised kernel of a homomorphism `φ` onto `ℤⁿ` is the first homology of the group with
coefficients in the Laurent polynomials, with all variables inverted. -/
theorem exists_equiv_H1 :
    ∃ f : Alexander.MultiModule φ hφ ≃+ groupHomology.H1 (Rep.of (Canon.exponentRepresentation φ)),
      ∀ (p : AddMonoidAlgebra ℤ (Fin n → ℤ)) (x : Alexander.MultiModule φ hφ),
        f (p • x) = mapDomainRingEquiv ℤ (AddEquiv.neg (Fin n → ℤ)) p • f x := by
  obtain ⟨f, hf⟩ := Canon.exists_kernelAbelianizationEquiv_H1 φ hφ
  refine ⟨f, Alexander.MultiModule.map_smul_of_single φ hφ
    (mapDomainRingEquiv ℤ (AddEquiv.neg (Fin n → ℤ))).toRingHom f.toAddMonoidHom fun a k => ?_⟩
  obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd a)
  have h1 := Alexander.single_smul_mk φ hφ g k
  have h2 := hf g k ⟨g * k * g⁻¹, (MonoidHom.normal_ker φ).conj_mem k k.2 g⟩ rfl
  rw [hg, toAdd_ofAdd] at h1 h2
  rw [h1]
  refine h2.trans ?_
  exact congrArg (· • _) (mapDomainRingEquiv_single (AddEquiv.neg (Fin n → ℤ)) 1 a).symm

/-- The Laurent polynomial `Δ` is a multivariable Alexander polynomial of the group in the sense of
the first definition exactly when it is one in the sense of the second after all variables are
inverted. -/
theorem isMultivariableAlexanderPolynomial_iff (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    Canon.IsMultivariableAlexanderPolynomial φ Δ ↔ Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ))
      (Alexander.MultiModule φ hφ) (mapDomain (fun v => -v) Δ) := by
  have := isNoetherianRing_int_pi n
  obtain ⟨f, hf⟩ := exists_equiv_H1 φ hφ
  have hΔ : mapDomainRingEquiv ℤ (AddEquiv.neg (Fin n → ℤ)) (mapDomain (fun v => -v) Δ) = Δ := by
    ext v
    simpa using Finsupp.mapDomain_apply neg_injective Δ.coeff v
  rw [← Module.isOrder_ringEquiv_iff _ f hf, hΔ]
  exact Canon.isModuleOrder_iff_isOrderB _ Δ

end Group

/-- The multivariable Alexander polynomials of a link with `n` components in the 3-sphere are those
of its group, for the homomorphism to `ℤⁿ` that counts the meridians, with all variables
inverted. -/
theorem isMultivariableAlexanderPolynomial_link_iff
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.IsMultivariableAlexanderPolynomial (mapDomain (fun v => -v) Δ) ↔
      ∃ (x : L.complement) (φ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ)),
        Function.Surjective φ ∧ φ.ker = commutator (FundamentalGroup L.complement x) ∧
          (∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
            φ g = Multiplicative.ofAdd (Pi.single i 1)) ∧
          Canon.IsMultivariableAlexanderPolynomial φ Δ :=
  exists_congr fun _ => exists_congr fun φ =>
    ⟨fun ⟨hφ, hker, hmer, h⟩ =>
        ⟨hφ, hker, hmer, (isMultivariableAlexanderPolynomial_iff φ hφ Δ).2 h⟩,
      fun ⟨hφ, hker, hmer, h⟩ =>
        ⟨hφ, hker, hmer, (isMultivariableAlexanderPolynomial_iff φ hφ Δ).1 h⟩⟩

end SharedLemmasB.MultivariableAlexander
