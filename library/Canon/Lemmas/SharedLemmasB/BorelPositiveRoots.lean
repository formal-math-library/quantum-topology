/-
The positive roots of a reductive group and of its Cartan datum.
-/
import Canon.Lemmas.SharedLemmasB.PositiveRoots
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum

/-!
# The positive roots of a reductive group and of its Cartan datum

A connected reductive group with a Borel subgroup and a maximal torus has a Cartan datum of finite
type, formed by the pairings of the simple roots with their coroots.  The roots and the positive
roots of the group are the combinations of the simple roots whose coefficients are the roots and
the positive roots of the Cartan datum.

## Main results

* `SharedLemmasB.PositiveRoots.exists_cartanDatum_borelTorus`: the two notions of positive roots
  agree.
-/

open QuantumGroup HopfAlgebra

universe u

namespace SharedLemmasB.PositiveRoots

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **The positive roots of a reductive group are those of its Cartan datum**, and so are the
roots. -/
theorem exists_cartanDatum_borelTorus (P : BorelTorus k H X) (hH : IsReductive k H) :
    ∃ (n : ℕ) (C : CartanDatum (Fin n)) (α : Fin n → X) (c : Fin n → X →+ ℤ), C.IsFiniteType ∧
      (∀ i, P.IsCoroot (α i) (c i)) ∧ (∀ i j, C.cartan i j = c i (α j)) ∧ LinearIndependent ℤ α ∧
      Fintype.linearCombination ℤ α '' C.roots = P.roots ∧
      Fintype.linearCombination ℤ α '' C.positiveRoots = P.positiveRoots := by
  obtain ⟨ι, _, D, b, -, -, -, -, _, -, -, -, -, hR, hpos⟩ := P.exists_cellDatum hH
  let e := b.support.equivFin.symm
  obtain ⟨C, hfin, hC⟩ := exists_cartanDatum e
  exact ⟨_, C, fun i => D.P.root (e i),
    fun i => (D.P.toLinearMap.flip (D.P.coroot (e i))).toAddMonoidHom, hfin,
    fun i => hR.isCoroot _, fun i j => (hC i j).symm, b.linearIndepOn_root.comp e e.injective,
    (image_roots hC).trans hR.range_root, (image_positiveRoots hC).trans hpos.symm⟩

end SharedLemmasB.PositiveRoots
