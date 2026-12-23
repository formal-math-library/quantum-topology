/-
The twist of the dual of a lattice base change is the transpose of the twist.
-/
import Canon.Lemmas.QuantumGroup.RestrictedTwistDual
import Canon.Lemmas.Tilting.Ribbon.LatticeClass

/-!
# The twist of the dual of a lattice base change

Let `k` be a field of characteristic zero, `s` a unit of `k` and `C` a Cartan datum of finite
type.  On a module of the restricted quantum group at `q = s ^ D` that is a base change of a
lattice module over `ℚ[T, T⁻¹]` (`QuantumGroup.RestrictedUq.IsLatticeBaseChange`), the twist of
the dual module is the transpose of the twist of the module
(`QuantumGroup.RestrictedUq.IsLatticeBaseChange.twist_dualRep`); `q` may be a root of unity.
-/

universe u

namespace QuantumGroup.RestrictedUq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [Algebra ℚ k] {s : kˣ} {U : Type*} [AddCommGroup U] [Module k U]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}

/-- On a lattice base change, the twist of the dual module is the transpose of the twist of the
module. -/
theorem IsLatticeBaseChange.twist_dualRep (hC : C.IsFiniteType)
    (hρ : IsLatticeBaseChange C s ρ) {w : List I} (hw : C.IsLongestWord w) :
    twist C s (Hopf.dualRep ρ) w = Module.Dual.transpose (R := k) (twist C s ρ w) := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  exact twist_dualRep_of_baseChange (laurentT_index_pow_ne_one C hC) hρ₀ (Pi.basisFun _ _)
    (laurentEvalAt s) (map_laurentT s) b hb hw

end QuantumGroup.RestrictedUq
