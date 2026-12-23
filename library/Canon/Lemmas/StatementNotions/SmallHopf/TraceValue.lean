/-
A point functional that does not vanish at the quantum traces of a loop and its inverse.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.InverseTrace
import Canon.Lemmas.StatementNotions.SmallHopf.LoopAverage
import Canon.Lemmas.StatementNotions.SmallHopf.QuantumTrace

/-!
# Quantum traces of a loop and its inverse

Let `L` be an object on which only the scalars commute with the small quantum group.  The product of
the quantum traces of a loop and of its inverse on `L` is a multiple of the quantum trace of the
loop on `L* ⊗ L`, so there is a point functional that does not vanish at it.

* `StatementNotions.SmallHopf.exists_isPointFunctional_ne_zero`: the point functional.
-/

open TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ShortProofs.CharacterVariety.Model

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
  [hq : Fact (G.IsFrobeniusOrder q)]

omit hq in
/-- The quantum trace of `K_μ` is the dimension. -/
theorem quantumTrace_K (μ : Λ →+ ℤ) (V : FreeLusztigRep G ℂ q) :
    quantumTrace μ V (rep V (K G q μ)) = Module.finrank ℂ V.obj.V := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have h := K_mul_K_neg (G := G) (q := q) (-μ)
  rw [neg_neg] at h
  change LinearMap.trace ℂ _ (rep V (K G q (-μ)) * rep V (K G q μ)) = _
  rw [← map_mul, h, map_one, LinearMap.trace_one]

/-- **A point functional that does not vanish** at the quantum traces of a loop and its inverse. -/
theorem exists_isPointFunctional_ne_zero (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr) {μ : Λ →+ ℤ} (hμ : ∀ h : SmallHopf G q,
      HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ h) = K G q μ * h * K G q (-μ))
    (i : Fin g) {L : FreeLusztigRep G ℂ q} [Nontrivial L.obj.V]
    (hL : ∀ f : Module.End ℂ L.obj.V, (∀ h, Commute f (rep L h)) → ∃ c : ℂ, f = c • 1) :
    ∃ ψ : moduliAlgebra D g →ₗ[ℂ] ClassicalFunctions G, IsPointFunctional Fr (.inr i) ψ ∧
      ψ (entriesOf (loopMatrix D g (.aInv i) L) (quantumTrace μ L) *
        entriesOf (loopMatrix D g (.a i) L) (quantumTrace μ L)) ≠ 0 := by
  obtain ⟨c, hc, h1⟩ := exists_entriesOf_inv_quantumTrace (g := g) hD hμ
    (l := .a i) ⟨i, .inl rfl⟩ hL
  obtain ⟨ψ, hψ, hψ'⟩ := exists_isPointFunctional_counit hD hFr (.inr i) (K G q μ)
  refine ⟨ψ, hψ, fun h0 => ?_⟩
  have : Module.Finite ℂ L.obj.V := L.property.1
  have h2 := hψ' (ModuliGenerators.tensorObj (dualObj L) L)
    (quantumTrace μ (ModuliGenerators.tensorObj (dualObj L) L))
  rw [show entriesOf (loopMatrix D g (.aInv i) L) (quantumTrace μ L) = _ from h1, smul_mul_assoc,
    entriesOf_quantumTrace_mul hD hμ ⟨i, .inl rfl⟩, map_smul, smul_eq_zero_iff_right hc] at h0
  rw [show placeLoop (.inr i) = .a i from rfl, h0, map_zero] at h2
  have : Nontrivial (ModuliGenerators.tensorObj (dualObj L) L).obj.V :=
    inferInstanceAs (Nontrivial (Module.Dual ℂ L.obj.V ⊗[ℂ] L.obj.V))
  have : Module.Finite ℂ (ModuliGenerators.tensorObj (dualObj L) L).obj.V :=
    (ModuliGenerators.tensorObj (dualObj L) L).property.1
  rw [quantumTrace_K] at h2
  exact Module.finrank_pos.ne (Nat.cast_injective (R := ℂ) (Nat.cast_zero.trans h2))

end StatementNotions.SmallHopf
