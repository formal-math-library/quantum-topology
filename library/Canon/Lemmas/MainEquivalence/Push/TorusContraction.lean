import Canon.Lemmas.MainEquivalence.Push.BorelContraction

/-!
# The contraction of a Borel subgroup onto its torus

Each cocharacter of a commutative group is central. So a dominant cocharacter contracts a Borel
subgroup, and this contraction is trivial on the torus.

## Main results

* `MainEquivalence.exists_contraction_borel`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra
  SatakeTheory.Parabolic

namespace MainEquivalence

/-- Each cocharacter of a commutative group is central. -/
theorem fixedIdeal_eq_bot_of_isCocomm {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] [AddCommGroup Λ] (φ : H →ₐc[k] AddMonoidAlgebra k Λ) (l : Λ →+ ℤ) :
    fixedIdeal (innerAction φ) l = ⊥ := by
  refine Ideal.span_eq_bot.2 fun a ⟨x, hx, ha⟩ => ?_
  have h : (innerAction φ).coaction a = AddMonoidAlgebra.single 0 a := by
    have e (R : Type u) [CommRing R] [Algebra k R] (t : Multiplicative Λ →* R) (g : Points k H R) :
        (innerAction φ).act t g = g := by
      refine (congrArg (· * _) (?_ : _ = g * _)).trans (mul_inv_cancel_right _ _)
      exact Units.ext (mul_comm _ _)
    exact DFunLike.congr_fun (congrArg pointHom (e _ _ _)) a
  have h₁ := congrArg (fun z => z.coeff x) (h.symm.trans ha)
  have hx₀ : 0 ≠ x := fun h => hx (h ▸ map_zero l)
  simpa [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hx₀] using h₁.symm

/-- **The contraction of a Borel subgroup** by a dominant cocharacter. -/
theorem exists_contraction_borel {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hH : IsReductive k H)
    {P : BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : P.IsDominant l)
    (r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel) :
    ∃ (c : Contraction P.borelGroup) (c' : Contraction P.torusGroup), c.cocharacter =
        groupMap ((AddMonoidAlgebra.mapDomainBialgHom k l).comp P.torusRestriction) ∧
      c'.act = snd _ _ ∧ c.IsCompatible c' (groupMap r) :=
  exists_contraction P.torusRestriction (attractorIdeal_torusRestriction hH P hl) r
    (fixedIdeal_eq_bot_of_isCocomm _ l)

end MainEquivalence
