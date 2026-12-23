/-
The quantum group over power series in the square root of `h`.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.SqrtBaseChange
import Canon.QuantumGroup.UhCore

/-!
# The quantum group `U_√h` as an extension of scalars

Habiro and Lê extend the scalars of `U_h(𝔤)` from power series in `h` to power series in `√h`.

## Main results

* `QuantumGroup.exists_bijOn_uhSqrt`: `U_√h` is the completed extension of scalars of `U_h(𝔤)`.
-/

namespace QuantumGroup

open PowerSeries UhB

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)

/-- **`U_√h` is `U_h(𝔤)` with its scalars extended to the power series in `√h` and completed.**
The quantum group `U_h(𝔤)` of Habiro and Lê, at `v = e^{h/2}`, has the parameter `1/2`.  There is a
ring homomorphism `Θ` from it to `U_√h` that preserves the generators, and the composition with `Θ`
is a bijection, for every complete algebra `B` over the power series in `√h`, from the homomorphisms
of algebras from `U_√h` to `B` to the ring homomorphisms from `U_h(𝔤)` to `B` that turn the
multiplication by `p(h)` into that by `p((√h)²)`. -/
theorem exists_bijOn_uhSqrt : ∃ Θ : UhB k C ((2⁻¹ : ℚ) • (1 : k⟦X⟧)) →+* UhSqrt k C,
    (∀ i, Θ (E k C _ i) = (E k C _ i : UhSqrt k C) ∧ Θ (F k C _ i) = (F k C _ i : UhSqrt k C) ∧
      Θ (H k C _ i) = (H k C _ i : UhSqrt k C)) ∧
    ∀ {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B],
      Set.BijOn (fun φ : UhSqrt k C →ₐ[k⟦X⟧] B => (φ : UhSqrt k C →+* B).comp Θ) Set.univ
        {Ψ | ∀ (r : k⟦X⟧) (u : UhB k C ((2⁻¹ : ℚ) • (1 : k⟦X⟧))),
          Ψ (r • u) = expand 2 two_ne_zero r • Ψ u} := by
  have ht : X * expand 2 two_ne_zero ((2⁻¹ : ℚ) • (1 : k⟦X⟧)) = UhSqrt.parameter k := by
    rw [UhSqrt.parameter, map_rat_smul, map_one, mul_smul_comm, mul_one]
  obtain ⟨Θ, hΘ, hE, hF, hH, hB⟩ := exists_ringHom_expand_universal C _ ht
  refine ⟨Θ, fun i => ⟨hE i, hF i, hH i⟩, fun {B} _ _ _ => ⟨fun φ _ r u => ?_, fun φ _ φ' _ h => ?_,
    fun Ψ hΨ => ?_⟩⟩
  · exact (congrArg φ (hΘ r u)).trans (map_smul φ _ _)
  · obtain ⟨ψ, -, hψ⟩ := hB ((φ : UhSqrt k C →+* B).comp Θ) fun r u =>
      (congrArg φ (hΘ r u)).trans (map_smul φ _ _)
    exact (hψ φ fun u => rfl).trans (hψ φ' fun u => (RingHom.congr_fun h u).symm).symm
  · obtain ⟨φ, hφ, -⟩ := hB Ψ hΨ
    exact ⟨φ, trivial, RingHom.ext hφ⟩

end QuantumGroup
