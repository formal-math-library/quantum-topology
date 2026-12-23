/-
The weights of the value of a series at two chords and of the braid representation.
-/
import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.StrandChord.LieWeight.Completed
import Canon.Lemmas.StrandChord.LieWeight.Operator
import Canon.StrandChord.KZAssociator

/-!
# The weight of the braid representation

The weight of `φ (u₁₂, u₂₃)` is `φ (t₁₂, t₂₃)`
(`CompletedChordAlgebra.lieWeightSeries_evalChords`).  Followed by a representation of the
factors, and with a permutation acting by moving the factors of the tensor power, the weight is
multiplicative on the semidirect product of the units with the permutations
(`CompletedChordAlgebra.weightOperator`); on a generator of the braid representation it is the
conjugate of `exp (ℏ t / 2)` followed by the transposition.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace UniversalEnvelopingAlgebra

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cabling along a permutation moves the factors. -/
theorem pull_perm_apply (σ : Equiv.Perm ι) (x : ⨂[k] _ : ι, UniversalEnvelopingAlgebra k g) :
    pull k g (fun a => some (σ.symm a)) x =
      PiTensorProduct.reindex k (fun _ => UniversalEnvelopingAlgebra k g) σ x := by
  set f := (PiTensorProduct.reindex k (fun _ : ι => UniversalEnvelopingAlgebra k g) σ).toLinearMap
  have hmul : ∀ a b, f (a * b) = f a * f b := by
    intro a b
    induction a using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      induction b using PiTensorProduct.induction_on with
      | smul_tprod r' m' => simp [f, Pi.mul_def]
      | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']
  have h1 : f 1 = 1 := by
    simp only [f, LinearEquiv.coe_coe, PiTensorProduct.one_def, PiTensorProduct.reindex_tprod]
    rfl
  refine AlgHom.congr_fun (PiTensorProduct.algHom_ext (f := pull k g fun a => some (σ.symm a))
    (g := AlgHom.ofLinearMap f h1 hmul) fun j => hom_ext k (LieHom.ext fun y => ?_)) x
  show pull k g (fun a => some (σ.symm a))
    (PiTensorProduct.singleAlgHom j (UniversalEnvelopingAlgebra.ι k y)) =
    f (PiTensorProduct.singleAlgHom j (UniversalEnvelopingAlgebra.ι k y))
  rw [pull_single, lift_ι_apply, legSumOn_apply,
    show Finset.univ.filter (fun a => some (σ.symm a) = some j) = {σ j} by
      ext a; simp [Equiv.symm_apply_eq], Finset.sum_singleton, legAt_apply]
  simp only [f, LinearEquiv.coe_coe, PiTensorProduct.singleAlgHom_apply,
    MonoidHom.mulSingle_apply, PiTensorProduct.reindex_tprod]
  refine congrArg _ (funext fun a => ?_)
  simp [Pi.mulSingle_apply, Equiv.symm_apply_eq]

end UniversalEnvelopingAlgebra

namespace StrandChord

namespace CompletedChordAlgebra

open UniversalEnvelopingAlgebra

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {N : ℕ}
  {b : Fin N → g} (hx : Raw.IsInvariantFamily k fun a => UniversalEnvelopingAlgebra.ι k (b a))

/-- The weight of the value of a series at the chords of the first two and of the last two of
three strands is the value of the series at `t₁₂` and `t₂₃`. -/
theorem lieWeightSeries_evalChords (φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) :
    lieWeightSeries k hx (evalChords k 1 φ) =
      Associator.eval φ (legPair k g 3 0 1 (∑ a, b a ⊗ₜ[k] b a))
        (legPair k g 3 1 2 (∑ a, b a ⊗ₜ[k] b a)) := by
  ext d
  rw [coeff_lieWeightSeries, Associator.coeff_eval, evalChords, GradedCompletion.component_map]
  refine AlgHom.congr_fun (FreeAlgebra.hom_ext (f := (ChordAlgebra.lieWeight k hx).comp
    (FreeAlgebra.lift k ![(1 : k) • ChordAlgebra.of k (Fin 3) (Diagram.chord 0 1),
      (1 : k) • ChordAlgebra.of k (Fin 3) (Diagram.chord 1 2)])) (funext fun v => ?_)) _
  have key : ∀ {i j : Fin 3}, i ≠ j →
      ChordAlgebra.lieWeight k hx (ChordAlgebra.of k (Fin 3) (Diagram.chord i j)) =
        legPair k g 3 i j (∑ a, b a ⊗ₜ[k] b a) := by
    intro i j hij
    rw [ChordAlgebra.lieWeight_chord hx hij, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [legPair_tmul, ← legAt_fin, ← legAt_fin, legAt_apply, legAt_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
      MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, PiTensorProduct.tprod_mul_tprod]
    refine congrArg _ (funext fun s => ?_)
    simp only [Function.update_apply, Pi.mul_apply, Pi.mulSingle_apply]
    split_ifs with h1 h2 <;> simp_all
  fin_cases v
  · simpa [map_sum] using key (i := 0) (j := 1) (by decide)
  · simpa [map_sum] using key (i := 1) (j := 2) (by decide)

variable {V : Type*} [AddCommGroup V] [Module k V]
  (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k V) {n : ℕ}

/-- The operator on the tensor power of `V` of a pair of a formal sum of chord diagrams and a
permutation: the weight, acting factor by factor, after the move by the permutation. -/
def weightOperator :
    ((CompletedChordAlgebra k (Fin n))ˣ ⋊[permAut k (Fin n)] Equiv.Perm (Fin n)) →*
      PowerSeries (Module.End k (⨂[k] _ : Fin n, V)) where
  toFun p := PowerSeries.map (tensorEnd η).toRingHom (lieWeightSeries k hx p.left.val) *
    PowerSeries.C (permEnd p.right)
  map_one' := by simp
  map_mul' p q := by
    have key : ∀ (σ : Equiv.Perm (Fin n)) (X : CompletedChordAlgebra k (Fin n)),
        PowerSeries.map (tensorEnd η).toRingHom
            (lieWeightSeries k hx (pull k (fun a => some (σ.symm a)) X)) *
          PowerSeries.C (permEnd (V := V) σ) =
        PowerSeries.C (permEnd σ) *
          PowerSeries.map (tensorEnd η).toRingHom (lieWeightSeries k hx X) := by
      intro σ X
      ext d : 1
      rw [lieWeightSeries_pull, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
      show tensorEnd η (UniversalEnvelopingAlgebra.pull k g _ _) * _ = _ * tensorEnd η _
      rw [UniversalEnvelopingAlgebra.pull_perm_apply, permEnd_mul_tensorEnd]
    show PowerSeries.map (tensorEnd η).toRingHom (lieWeightSeries k hx
        (p.left.val * pull k (fun a => some (p.right.symm a)) q.left.val)) *
      PowerSeries.C (permEnd (p.right * q.right)) = _
    rw [map_mul (lieWeightSeries k hx), map_mul (PowerSeries.map _), map_mul permEnd,
      map_mul PowerSeries.C, mul_assoc, ← mul_assoc (PowerSeries.map _ _) (PowerSeries.C _), key]
    simp only [mul_assoc]

/-- The weight operator is the weight of the unit times the operator of the permutation. -/
theorem weightOperator_apply
    (p : (CompletedChordAlgebra k (Fin n))ˣ ⋊[permAut k (Fin n)] Equiv.Perm (Fin n)) :
    weightOperator hx η p =
      PowerSeries.map (tensorEnd η).toRingHom (lieWeightSeries k hx p.left.val) *
        PowerSeries.C (permEnd p.right) := rfl

end CompletedChordAlgebra

end StrandChord

end
