/-
Values of the weight system of a Lie algebra on formal sums of chord diagrams on strands.
-/
import Canon.Lemmas.Links3.StrandChord.LieWeightPull
import Canon.Lemmas.StrandChord.LieWeight.Braid
import Canon.Published3.StrandChord.LieWeightSeries

/-!
# Values of the weight system of a Lie algebra on formal sums

* `Published3.coeff_strandLieWeightSeries`: the coefficients are the values of the terms.
* `Published3.strandLieWeightSeries_eq_lieWeightSeries`: the weight system is the weight of the
  invariant family of the basis.
* `Published3.strandLieWeightSeries_pull`: it commutes with cabling the strands.
* `Published3.coeff_strandLieWeightSeries_rMatrix`, `Published3.strandLieWeightSeries_rMatrix`: the
  value of the exponential of half a chord.
* `Published3.map_tensorEnd_permute_mul`: on a tensor power of a representation, permuting the
  strands is conjugation by the move of the factors.
-/

namespace Published3

open StrandChord CompletedChordAlgebra
open scoped TensorProduct

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm K L} {hB : B.lieInvariant L}
  {b : Module.Basis κ K L} {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0}
  {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

/-- The coefficients of the value of a formal sum are the values of its terms. -/
theorem coeff_strandLieWeightSeries (X : CompletedChordAlgebra K ι) (d : ℕ) :
    PowerSeries.coeff d (strandLieWeightSeries B hB b hb ι X) =
      strandLieWeight B hB b hb ι
        (GradedCompletion.component (ChordAlgebra.degreePart K ι) d X) := by
  rw [strandLieWeightSeries, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  rfl

/-- The weight system of a Lie algebra on formal sums is the weight for the invariant family of the
basis. -/
theorem strandLieWeightSeries_eq_lieWeightSeries {n : ℕ} (e : κ ≃ Fin n)
    (hx : Raw.IsInvariantFamily K fun a => UniversalEnvelopingAlgebra.ι K (b (e.symm a))) :
    strandLieWeightSeries B hB b hb ι = lieWeightSeries K hx := by
  rw [strandLieWeightSeries, strandLieWeight_eq_lieWeight e hx, lieWeightSeries]

/-- The weight system of a Lie algebra on formal sums commutes with cabling the strands. -/
theorem strandLieWeightSeries_pull (f : μ → Option ι) (X : CompletedChordAlgebra K ι) :
    strandLieWeightSeries B hB b hb μ (pull K f X) =
      PowerSeries.map (UniversalEnvelopingAlgebra.pull K L f).toRingHom
        (strandLieWeightSeries B hB b hb ι X) := by
  ext d
  rw [coeff_strandLieWeightSeries, PowerSeries.coeff_map, coeff_strandLieWeightSeries, pull,
    GradedCompletion.component_map]
  exact strandLieWeight_pull f _

/-- The exponential of half the chord from the strand `i` to the strand `j` goes to `exp(h t / 2)`,
for the Casimir tensor `t` on these two strands. -/
theorem coeff_strandLieWeightSeries_rMatrix [Algebra ℚ K] {i j : ι} (d : ℕ) :
    PowerSeries.coeff d (strandLieWeightSeries B hB b hb ι (rMatrix K i j).val) =
      algebraMap ℚ K (2 ^ d * d.factorial)⁻¹ •
        (∑ k, PiTensorProduct.singleAlgHom i (UniversalEnvelopingAlgebra.ι K (b k)) *
          PiTensorProduct.singleAlgHom j (UniversalEnvelopingAlgebra.ι K (b k))) ^ d := by
  have hmem : algebraMap ℚ K 2⁻¹ • ChordAlgebra.of K ι (Diagram.chord i j) ∈
      ChordAlgebra.degreePart K ι 1 :=
    Submodule.smul_mem _ _ (ChordAlgebra.of_chord_mem_degreePart K _ _)
  have e : halfChord K i j =
      GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart K ι) 1 ⟨_, hmem⟩ := by
    apply GradedCompletion.ext
    intro d
    rw [component_halfChord, GradedCompletion.component_ofHomogeneous]
  rw [coeff_strandLieWeightSeries,
    show (rMatrix K i j).val = GradedCompletion.exp (halfChord K i j) from rfl,
    e, GradedCompletion.component_exp_ofHomogeneous_one, map_smul, smul_pow, map_smul, map_pow,
    smul_smul, ← map_pow, ← map_mul, strandLieWeight_chord, mul_inv, inv_pow, mul_comm]

/-- The exponential of half a chord between two strands goes to `exp(ℏ t / 2)`, for the Casimir
tensor `t`. -/
theorem strandLieWeightSeries_rMatrix [Algebra ℚ K] :
    strandLieWeightSeries B hB b hb (Fin 2) (rMatrix K 0 1).val =
      UniversalEnvelopingAlgebra.expHalf K L (∑ k, b k ⊗ₜ[K] b k) := by
  have hx := isInvariantFamily_equivFin hB hb
  rw [strandLieWeightSeries_eq_lieWeightSeries _ hx, lieWeightSeries_rMatrix,
    Equiv.sum_comp (Fintype.equivFin κ).symm fun k => b k ⊗ₜ[K] b k]

/-- On a tensor power of a representation, permuting the strands of a formal sum is conjugation by
the move of the factors. -/
theorem map_tensorEnd_permute_mul {V : Type*} [AddCommGroup V] [Module K V]
    (η : UniversalEnvelopingAlgebra K L →ₐ[K] Module.End K V) (s : Equiv.Perm ι)
    (X : CompletedChordAlgebra K ι) :
    PowerSeries.map (tensorEnd η).toRingHom (strandLieWeightSeries B hB b hb ι (permute K s X)) *
        PowerSeries.C (permEnd s) =
      PowerSeries.C (permEnd s) *
        PowerSeries.map (tensorEnd η).toRingHom (strandLieWeightSeries B hB b hb ι X) := by
  ext d : 1
  rw [permute, strandLieWeightSeries_pull, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
  change tensorEnd _ (UniversalEnvelopingAlgebra.pull K L _ _) * _ = _ * tensorEnd _ _
  rw [UniversalEnvelopingAlgebra.pull_perm_apply, permEnd_mul_tensorEnd]

end Published3
