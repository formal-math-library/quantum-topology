import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning
import Canon.MainEquivalence.ParabolicStack

/-!
# Levi subgroups of reductive groups

The Levi subgroup of a one-parameter group of a maximal torus in a connected reductive group is
connected and reductive.

## Main results

* `MainEquivalence.IsLeviDatum.nonempty_bialgEquiv`: the functions on the Levi subgroup.
* `MainEquivalence.IsLeviDatum.isReductive`: Levi subgroups are reductive.
-/

universe u

open HopfAlgebra SatakeTheory.Parabolic

namespace MainEquivalence.IsLeviDatum

variable {k H Λ A B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {l : Λ →+ ℤ} {π : H →ₐc[k] A}
  {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

section

variable {φ : H →ₐc[k] AddMonoidAlgebra k Λ} (hD : IsLeviDatum φ l π ι ρ ζ)

include hD

/-- The restriction of functions to the Levi subgroup is surjective. -/
theorem surjective_comp : Function.Surjective (ι.comp π) :=
  have h : Function.Surjective ι := fun b => ⟨ρ b, DFunLike.congr_fun hD.comp_eq b⟩
  h.comp hD.surjective

/-- The functions on the Levi subgroup are those on the fixed points. -/
theorem nonempty_bialgEquiv : Nonempty ((H ⧸ fixedIdeal (innerAction φ) l) ≃ₐc[k] B) := by
  have h : ∀ a ∈ fixedIdeal (innerAction φ) l, ι.comp π a = 0 := fun a ha => hD.ker_comp_eq.ge ha
  refine ⟨BialgEquiv.ofBijective (quotientHom (ι.comp π) h) ⟨?_, fun b => ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hD.ker_comp_eq.le hx)
  · obtain ⟨a, rfl⟩ := hD.surjective_comp b
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩

/-- Levi subgroups of algebraic groups are algebraic. -/
theorem finiteType [Algebra.FiniteType k H] : Algebra.FiniteType k B :=
  .of_surjective ((ι.comp π : H →ₐc[k] B) : H →ₐ[k] B) hD.surjective_comp

end

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- Levi subgroups of connected groups are connected. -/
theorem connectedSpace {φ : H →ₐc[k] AddMonoidAlgebra k Λ} (hD : IsLeviDatum φ l π ι ρ ζ) :
    ConnectedSpace (PrimeSpectrum B) := by
  obtain ⟨e⟩ := hD.nonempty_bialgEquiv
  let f := PrimeSpectrum.homeomorphOfRingEquiv (RingEquivClass.toRingEquiv e)
  exact f.surjective.connectedSpace f.continuous

/-- **Levi subgroups of reductive groups are reductive.** -/
theorem isReductive [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
    (hD : IsLeviDatum P.torus l π ι ρ ζ) (hH : HopfAlgebra.IsReductive k H) :
    HopfAlgebra.IsReductive k B := by
  obtain ⟨e⟩ := hD.nonempty_bialgEquiv
  obtain ⟨_, _, R, _, F, -⟩ := exists_leviDecomposition hH P l
  exact LanglandsSatake.isReductive_of_bialgEquiv e (isReductive_fixed F l)

end MainEquivalence.IsLeviDatum
