import Canon.Other.Proofs.Lemmas.QuantumGroup.CoordinateSL.TorusCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.RepresentationRingSL.ElementaryProduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Character
import Mathlib.Tactic.NormNum

/-!
# Weyl characters as torus traces

The representation ring of `SL(n)` embeds into the group algebra of the weight lattice over a
field of characteristic zero. A comodule over `O_q(SL(n))` whose torus trace is the image of the
irreducible character of `l` has highest weight `l`.

## Main results

* `Canon.CoordinateSL.toTorus`, `Canon.CoordinateSL.hasHighestWeight_of_torusTrace_eq`.
-/

noncomputable section

namespace Canon

open CartanDatum Finsupp

universe u

namespace CartanDatum.IsWeylCharacter

variable {I : Type} {D : CartanDatum I} {l : I → ℤ} {χ : AddMonoidAlgebra ℤ (I → ℤ)}

open QuantumGroup in
/-- A Weyl character has coefficient one at its weight, and its other weights lie below it. -/
theorem coeff_self_and_below (hχ : D.IsWeylCharacter l χ) :
    χ.coeff l = 1 ∧
      ∀ μ, χ.coeff μ ≠ 0 → ∃ η : I →₀ ℤ, 0 ≤ η ∧ μ = l - D.weightLattice.rootHom η := by
  have hq : ∀ n : ℕ, 0 < n → (Units.mk0 (2 : ℚ) two_ne_zero) ^ n ≠ 1 := fun n hn e => by
    have e' : (2 : ℚ) ^ n = 1 := by simpa [Units.ext_iff] using e
    exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn.ne').ne' e'
  have hD := hχ.1
  have hl := hχ.2.1
  rw [hχ.unique (isWeylCharacter_dominantModule hD hq hl)]
  obtain ⟨hv, hE, hgen⟩ :=
    generator_spec (D := D) (q := Units.mk0 (2 : ℚ) two_ne_zero) (l := l)
  have := finiteDimensional_dominantModule hl hq hD
  refine ⟨?_, fun μ hμ => hasWeightsBelow_of_generated hv hE hgen hq μ fun h => hμ ?_⟩
  · have e := le_antisymm
      (fun x hx => mem_span_of_mem_weightSpace hv hE hgen hD hq hx)
      ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
    rw [formalCharacter_coeff l hq, e, finrank_span_singleton (generator_ne_zero hl hq),
      Nat.cast_one]
  · rw [formalCharacter_coeff μ hq, h, finrank_bot, Nat.cast_zero]

end CartanDatum.IsWeylCharacter

namespace CoordinateSL

variable {k : Type u} [Field k] {n : ℕ} {q : kˣ}

variable (k n) in
/-- The representation ring of `SL(n)` in the group algebra of the weight lattice over `k`. -/
def toTorus : representationRingSL n →+* AddMonoidAlgebra k (Fin (n - 1) → ℤ) :=
  (AddMonoidAlgebra.mapRingHom _ (Int.castRingHom k)).comp (representationRingSL n).subtype

/-- The coefficients of the image in the torus algebra are those of the character. -/
theorem coeff_toTorus (x : representationRingSL n) (μ : Fin (n - 1) → ℤ) :
    (toTorus k n x).coeff μ = (x.1.coeff μ : k) :=
  AddMonoidAlgebra.coeff_mapRingHom _ _ _

/-- In characteristic zero the representation ring is embedded. -/
theorem toTorus_injective [CharZero k] : Function.Injective (toTorus k n) := fun x y h =>
  Subtype.ext <| AddMonoidAlgebra.coeff_injective <| Finsupp.ext fun μ =>
    Int.cast_injective (α := k) <| by rw [← coeff_toTorus, h, coeff_toTorus]

/-- A comodule whose torus trace is the irreducible character of `l` has highest weight `l`. -/
theorem hasHighestWeight_of_torusTrace_eq [CharZero k] (V : QuantumSLComodule n q)
    (l : DominantWeightSL n)
    (h : torusTrace V = toTorus k n (representationRingSL.basis n l)) :
    HasHighestWeight V l.1 := by
  obtain ⟨h1, h2⟩ := (representationRingSL.isWeylCharacter n l).coeff_self_and_below
  refine ⟨?_, fun μ hμ => ?_⟩
  · rw [isWeight_iff, h, coeff_toTorus, representationRingSL.basis_apply, h1]
    simp
  · rw [isWeight_iff, h, coeff_toTorus, representationRingSL.basis_apply, Int.cast_ne_zero] at hμ
    obtain ⟨η, hη, rfl⟩ := h2 μ hμ
    refine ⟨fun i => (η i).toNat, ?_⟩
    rw [sub_sub_cancel, RootDatum.rootHom, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype η (fun i (a : ℤ) => a • (typeA (n - 1)).weightLattice.root i)
        (fun i => zero_smul ℤ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← natCast_zsmul, Int.toNat_of_nonneg (show (0 : ℤ) ≤ η i from hη i)]

open CartanDatum.TypeA in
/-- The image of the character of a column of `j` boxes is the sum over sets of `j` coordinates. -/
theorem toTorus_basis_column {m j : ℕ} (hj : j ≤ m + 1) :
    toTorus k (m + 1) (representationRingSL.basis (m + 1)
        (BoundedShape.column (m + 1) j hj).dominantWeight) =
      ∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard j,
        AddMonoidAlgebra.single (∑ i ∈ S, coordinateWeight i) (1 : k) := by
  have e : ∀ i : Fin (m + 1), eps i = coordinateWeight i := fun i => by
    funext c
    simp [eps, proj_apply, coordinateWeight, Pi.single_apply, Fin.ext_iff]
  rw [representationRingSL.basis_apply, toTorus, RingHom.comp_apply, Subring.subtype_apply,
    representationRingSL.irreducibleCharacter_column j hj, representationRingSL.elementary, map_sum]
  simp [AddMonoidAlgebra.mapRingHom_single, e]

/-- The torus trace of the vector comodule is the character of one box. -/
theorem torusTrace_vectorComodule_eq {m : ℕ} (q : kˣ) :
    torusTrace (vectorComodule (m + 1) q) =
      toTorus k (m + 1) (representationRingSL.basis (m + 1)
        (BoundedShape.column (m + 1) 1 (Nat.le_add_left 1 m)).dominantWeight) := by
  rw [toTorus_basis_column, torusTrace_vectorComodule, Finset.powersetCard_one, Finset.sum_map]
  simp

end CoordinateSL

end Canon

end
