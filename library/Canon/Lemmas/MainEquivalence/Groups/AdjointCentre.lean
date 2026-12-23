import Canon.LanglandsStatement.CentralTwist
import Canon.Lemmas.MainEquivalence.HighestParts.TorusFactors

/-!
# The centre of an adjoint group

A connected reductive group is adjoint if the roots generate the characters of the maximal torus.
Then its centre is trivial: a central point commutes with a regular cocharacter, so it lies in the
torus, and it commutes with the root subgroups, so all roots are trivial on it.

## Main result

* `MainEquivalence.points_eq_one_of_isCentreInclusion`
-/

universe u

open HopfAlgebra LanglandsStatement Multiplicative PositiveGradedBialgebra SatakeTheory.Parabolic
  WithConv

namespace MainEquivalence

/-- **The centre of an adjoint group is trivial.** -/
theorem points_eq_one_of_isCentreInclusion {k H Hz Λ : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [CommRing Hz] [HopfAlgebra k Hz] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hH : IsReductive k H) (B : BorelTorus k H Λ)
    (hB : AddSubgroup.closure B.simpleRoots = ⊤) {i : H →ₐc[k] Hz} (hi : IsCentreInclusion i)
    (R : CommAlgCat.{u} k) (z : Points k Hz R) : z = 1 := by
  have hinj : Function.Injective (restrictPoints k i R) := fun a b hab => by
    refine Units.ext (ofConv_injective (AlgHom.ext fun y => ?_))
    obtain ⟨x, rfl⟩ := hi.1 y
    exact congrArg (fun f : Points k H R => f.1.ofConv x) hab
  refine hinj ?_
  rw [map_one]
  have hcomm {S : Type u} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (h : Points k H S) :
      h * pointsMap k H φ (restrictPoints k i R z) * h⁻¹ =
        pointsMap k H φ (restrictPoints k i R z) :=
    mul_inv_eq_of_eq_mul (hi.commute (.of k S) (pointsMap k Hz φ z) h).eq.symm
  obtain ⟨l, -, hl⟩ := exists_ker_torus_le_fixedIdeal hH B
  have h₀ : orbit (innerAction B.torus) l (restrictPoints k i R z) =
      pointsMap k H (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) (restrictPoints k i R z) :=
    hcomm _ _
  obtain ⟨s, hs⟩ := exists_torusPoint_eq_of_forall B.torus_surjective
    (g := restrictPoints k i R z) fun a ha => (forall_fixedIdeal_iff (innerAction B.torus) l _).2
      (fun a => congrArg (pointHom · a) h₀) a (hl a ha)
  obtain ⟨J, _, D, b, F, hD, -, -, -, -, -, -, -, hb, -⟩ := B.exists_cellDatum hH
  have hs₁ : s = 1 := MonoidHom.ext fun x => by
    have h : AddSubgroup.closure B.simpleRoots ≤ s.ker.toAddSubgroup' := by
      rw [AddSubgroup.closure_le, ← hb.image_support]
      rintro _ ⟨j, -, rfl⟩
      have h := D.tor_x s j 1
      rw [CellDatum.tor, hD, hs, mul_inv_eq_of_eq_mul (hi.commute R z _).eq, mul_one] at h
      exact (D.x_injective j h).symm
    exact h (hB ▸ AddSubgroup.mem_top x.toAdd)
  rw [← hs, hs₁]
  exact torusPoint_one _

end MainEquivalence
