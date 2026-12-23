import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Circle
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Potentials

In an acyclic pattern every functional that kills the cycles on single tetrahedra is, arc by arc,
the sum of the values of a potential at the two ends.
-/

namespace Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}

/-- A pattern is connected when only constants are constant along every arc. -/
def IsConnected (P : K.Pattern) : Prop :=
  P.pts.Nonempty ∧ ∀ f : Finset V × ℤ → ZMod 2,
    (∀ F x, P.IsIncidence F x → f (P.partner F x) = f x) → ∀ x ∈ P.pts, ∀ y ∈ P.pts, f x = f y

/-- In an acyclic pattern a functional killing all cycles on single tetrahedra has a potential. -/
theorem IsAcyclic.exists_potential (hP : P.IsAcyclic)
    (φ : Module.Dual (ZMod 2) (Finset V → Finset V × ℤ → ZMod 2))
    (hφ : ∀ s ∈ K.tets, ∀ c ∈ P.cyclesIn s, φ c = 0) :
    ∃ f : Finset V × ℤ → ZMod 2, ∀ F x, P.IsIncidence F x →
      φ (P.arcChain F x) = f x + f (P.partner F x) := by
  have hle : P.boundaries ≤ LinearMap.ker φ :=
    iSup₂_le fun s hs c hc => LinearMap.mem_ker.2 (hφ s hs c hc)
  let b := (boundary (K := K)).comp P.chains.subtype
  have hker : LinearMap.ker b ≤ LinearMap.ker (φ.comp P.chains.subtype) := fun c hc =>
    LinearMap.mem_ker.1 (hle (hP ⟨c.2, LinearMap.mem_ker.2 hc⟩))
  have hrange : φ.comp P.chains.subtype ∈ LinearMap.range b.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun c hc => LinearMap.mem_ker.1 (hker hc)
  obtain ⟨ψ, hψ⟩ := hrange
  classical
  refine ⟨fun x => ψ (Pi.single x 1), fun F x hi => ?_⟩
  have := LinearMap.congr_fun hψ ⟨_, (arcChain_spec hi).1⟩
  simp only [LinearMap.dualMap_apply, b, LinearMap.comp_apply, Submodule.coe_subtype,
    (arcChain_spec hi).2, map_add] at this
  exact this.symm

end Canon.TetraComplex.Pattern
