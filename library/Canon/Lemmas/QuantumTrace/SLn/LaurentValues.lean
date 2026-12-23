/-
The homomorphisms of the Fock–Goncharov torus at `q = 1`.
-/
import Canon.QuantumTrace.SLn.Monodromy

/-!
# The Fock–Goncharov torus at `q = 1`

At `q = 1` the Fock–Goncharov torus is the algebra of Laurent polynomials in the generators of the
small vertices: a homomorphism to a commutative algebra is the evaluation at units, and these units
are unique.

## Main results

* `Skein.FockGoncharovTorus.existsUnique_eval_eq`
-/

open Surface

namespace Skein.FockGoncharovTorus

variable {R A S F E : Type*} [CommRing R] [CommRing A] [Algebra R A] [TopologicalSpace S]
  [Fintype F] {lam : IdealTriangulation S F E} {n : ℕ}

/-- **Every homomorphism from the torus at `q = 1` is an evaluation**, at exactly one family of
units. -/
theorem existsUnique_eval_eq (f : FockGoncharovTorus R 1 lam n →ₐ[R] A) :
    ∃! x : lam.smallVertices n → Aˣ, eval x = f := by
  classical
  let φ : Multiplicative (lam.smallVertices n → ℤ) →* A :=
    { toFun k := f (QuantumTorus.e 1 (lam.nForm n) k.toAdd)
      map_one' := (congrArg f QuantumTorus.e_zero).trans (map_one f)
      map_mul' k l := by
        rw [← map_mul, QuantumTorus.e_mul_e, one_zpow, Units.val_one, one_smul, toAdd_mul] }
  have key (k : lam.smallVertices n → ℤ) :
      ∏ v, φ.toHomUnits (.ofAdd (Pi.single v 1)) ^ k v = φ.toHomUnits (.ofAdd k) := by
    simp_rw [← map_zpow, ← map_prod, ← ofAdd_zsmul, ← ofAdd_sum]
    congr 2
    ext v
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun v => φ.toHomUnits (.ofAdd (Pi.single v 1)), QuantumTorus.algHom_ext fun k => ?_,
    fun x hx => funext fun v => Units.ext ?_⟩
  · exact (QuantumTorus.lift_e _ _ _ k).trans (congrArg Units.val (key k))
  · have h := (QuantumTorus.lift_e _ _ _ _).symm.trans
      (AlgHom.congr_fun hx (QuantumTorus.e 1 (lam.nForm n) (Pi.single v 1)))
    refine Eq.trans ?_ h
    rw [Finset.prod_eq_single v (fun w _ hw => by simp [hw]) (by simp), Pi.single_eq_same, zpow_one]

end Skein.FockGoncharovTorus
