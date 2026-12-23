import Canon.Lemmas.QuantumTorus.RootOfUnity.Center
import Canon.Published3.QuantumTorus.CenterBasis

/-!
# The quantum torus over its centre

Some proofs use their own subgroup `Skein.QuantumTorus.centralExponents q ω` of central exponents
of a quantum torus and their own basis `Skein.QuantumTorus.centerBasis q ω` of the quantum torus
over its centre.  The subgroup is the official one, and the basis is the official basis of the
representatives that the proofs choose.

## Main results

* `Published3.Links.QuantumTorusCenter.centralExponents_eq`: the two subgroups are equal.
* `Published3.Links.QuantumTorusCenter.exists_centerBasis_eq`: the two bases have the same vectors,
  for a choice of representatives.
-/

namespace Published3.Links.QuantumTorusCenter

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ]

/-- **Central exponents.** The central exponents of the proofs are the official ones. -/
theorem centralExponents_eq (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) :
    Skein.QuantumTorus.centralExponents q ω =
      Published3.QuantumTorus.centralExponents q ω := by
  ext a
  refine forall_congr' fun b => ?_
  rw [zpow_sub, mul_inv_eq_one]

/-- **The basis over the centre.** The basis of the quantum torus over its centre in the proofs is
the official basis for a choice of representatives `s c` of the classes of the lattice modulo the
central exponents. -/
theorem exists_centerBasis_eq [IsDomain R] (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) :
    ∃ (s : Λ ⧸ Published3.QuantumTorus.centralExponents q ω → Λ)
      (hs : ∀ c, (s c : Λ ⧸ Published3.QuantumTorus.centralExponents q ω) = c), ∀ a : Λ,
        Skein.QuantumTorus.centerBasis q ω a = Published3.QuantumTorus.centerBasis s hs a := by
  let e := QuotientAddGroup.quotientAddEquivOfEq (centralExponents_eq q ω)
  refine ⟨fun c => Quotient.out (e.symm c), fun c => ?_, fun a => ?_⟩
  · have h : ((Quotient.out (e.symm c) : Λ) : Λ ⧸ Skein.QuantumTorus.centralExponents q ω) =
        e.symm c := QuotientAddGroup.out_eq' _
    exact (congrArg e h).trans (e.apply_symm_apply c)
  · unfold Skein.QuantumTorus.centerBasis Published3.QuantumTorus.centerBasis
    rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
    rfl

end Published3.Links.QuantumTorusCenter
