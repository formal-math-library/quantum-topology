import Canon.Lemmas.Quantum.ProtectedGate.Main
import Canon.Lemmas.Quantum.ProtectedGate.PauliLevels

/-!
# From iterated commutators to the Clifford hierarchy

The bound on iterated commutators of a unitary with a small light cone is specialised to any
sequence of levels that starts at the Pauli operators up to phases and continues by conjugation,
as the Clifford hierarchy does.
-/

namespace Quantum

open ProtectedGate

open scoped Classical in
/-- For a local stabilizer code on the `D`-dimensional torus whose nontrivial logical operators
have large enough weight, a unitary with a light cone of radius `t * w` that preserves the code
space encodes to an element of level `D` over the Pauli operators up to phases. -/
theorem encodeHom_mem_levels_of_torus (D r t w c : ℕ) (hD : 1 ≤ D) :
    ∃ d₀ : ℕ, ∀ (L : ℕ) [NeZero L] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
      [DecidableEq κ] (pos : ι → Fin D → ZMod L),
      (∀ x, (Finset.univ.filter fun a => pos a = x).card ≤ c) →
      ∀ {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}, IsStabilizerGroup S →
      ∀ (G : Set (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))), Subgroup.closure G = S →
      (∀ g ∈ G, ∀ a ∈ support (g : QubitSpace ι →L[ℂ] QubitSpace ι),
        ∀ b ∈ support (g : QubitSpace ι →L[ℂ] QubitSpace ι), ∀ i,
          (pos b i - pos a i).valMinAbs.natAbs ≤ r) →
      (∀ P, IsNontrivialLogical S P → d₀ ≤ weight (P : QubitSpace ι →L[ℂ] QubitSpace ι)) →
      ∀ (V : QubitSpace κ →ₗᵢ[ℂ] QubitSpace ι) (hV : V.toLinearMap.range = stabilizerCodeSpace S),
      (∀ P ∈ pauliGroup κ, ∃ Q ∈ pauliGroup ι, ∀ x,
        (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V x) =
          V ((P : QubitSpace κ →L[ℂ] QubitSpace κ) x)) →
      ∀ (U : preserverSubgroup (stabilizerCodeSpace S)),
      Spreads (fun a b => Finset.univ.sup fun i => (pos b i - pos a i).valMinAbs.natAbs) (t * w)
        (U.1 : QubitSpace ι →L[ℂ] QubitSpace ι) →
      ∀ (C : ℕ → Set (unitary (QubitSpace κ →L[ℂ] QubitSpace κ))),
      C 1 = phasePauliGroup κ →
      (∀ j, C (j + 2) = {W | ∀ Q ∈ phasePauliGroup κ, W * Q * W⁻¹ ∈ C (j + 1)}) →
      encodeHom V hV U ∈ C D := by
  obtain ⟨d₀, hd₀⟩ := encodeHom_mem_level_of_torus D r t w c
  refine ⟨d₀, fun L _ ι κ _ _ _ _ pos hfib S hS G hG hdiam hdist V hV henc U hU C h1 hsucc => ?_⟩
  let level : ℕ → Set (unitary (QubitSpace κ →L[ℂ] QubitSpace κ)) := fun m =>
    if m = 0 then {k | ∃ z : ℂ, (k : QubitSpace κ →L[ℂ] QubitSpace κ) = z • 1} else C m
  have key := hd₀ L pos hfib hS G hG hdiam hdist V hV henc U hU level (fun k hk => hk)
    fun m k hk => by
      change k ∈ C (m + 1)
      cases m with
      | zero => exact h1 ▸ mem_phasePauliGroup_of_commutator hk
      | succ j =>
        exact mem_level_succ h1 hsucc fun Q hQ => by
          obtain ⟨P, hP, hQP⟩ := exists_commutator_eq hQ k
          rw [hQP]
          exact hk P hP
  simpa only [level, if_neg (by omega : D ≠ 0)] using key

end Quantum
