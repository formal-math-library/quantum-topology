/-
Twists of lattice base changes by the Chevalley involution.
-/
import Canon.Lemmas.Tilting.Ribbon.LatticeBaseChange
import Canon.Lemmas.QuantumGroup.RestrictedChevalley

/-!
# The twist of a lattice base change by the Chevalley involution

Let `k` be a field of characteristic zero and `s` a unit of `k`.  If a module `ρ` of the
restricted quantum group at `s ^ D` is the base change of a lattice module `ρ₀` over
`ℚ[T, T⁻¹]`, then the twist of `ρ` by the Chevalley involution is the base change of the twist
of `ρ₀`, in the same basis (`QuantumGroup.RestrictedUq.IsLatticeBaseChange.comp_chevalley`): the
involution is defined over `ℤ[X, X⁻¹]`, so it commutes with specialisation.
-/

namespace QuantumGroup.RestrictedUq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  [Algebra ℚ k] {s : kˣ} {U : Type*} [AddCommGroup U] [Module k U]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}

/-- The twist of a lattice base change by the Chevalley involution is a lattice base change. -/
theorem IsLatticeBaseChange.comp_chevalley (h : IsLatticeBaseChange C s ρ) :
    IsLatticeBaseChange C s
      (ρ.comp (chevalley (RootDatum.rootLattice C) k (s ^ C.index))) := by
  obtain ⟨n, ρ₀, b, h1, h2⟩ := h
  refine ⟨n, ρ₀.comp (chevalley _ _ _), b, h1.comp_chevalley, fun u => ?_⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, chevalley_ofLusztigForm, chevalley_ofLusztigForm]
  exact h2 _

end QuantumGroup.RestrictedUq
