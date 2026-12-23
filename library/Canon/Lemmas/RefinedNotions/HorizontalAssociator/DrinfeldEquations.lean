import Canon.Associator.Hexagon
import Canon.Lemmas.Links3.StrandChord.HorizontalEmbedding
import Canon.Lemmas.FurtherTheorems.Furusho.Parameter
import Canon.Lemmas.RefinedNotions.DrinfeldSeries.Swap
import Canon.Lemmas.StrandChord.DrinfeldSeries

/-!
# The pentagon of chord diagrams makes a Drinfeld associator

Let `φ(A, B)` be a group-like series and `Φ = φ(t₁₂, t₂₃)` its value in the completed algebra of all
chord diagrams on three strands. The algebra of horizontal chord diagrams is a subalgebra, so a
pentagon relation of `Φ` is one of `φ`. By Furusho's theorem a group-like solution of the pentagon
equation satisfies the hexagon equations as well, with the parameter that its term of degree two
gives.

## Main results

* `RefinedNotions.pentagon_permute_iff`: the two orders in which the pentagon relation is written are
  exchanged by reversing the three strands.
* `RefinedNotions.isDrinfeldAssociator_of_pentagon`: a group-like `φ` in which the word `AB` has the
  coefficient `-1 / 24` is a Drinfeld associator in the convention of Alekseev and Torossian if `Φ`
  satisfies their pentagon relation.
-/

open PowerSeries StrandChord ChordDiagram Associator CompletedChordAlgebra
open Published3.HorizontalEmbedding

namespace RefinedNotions

section Ring

variable {R : Type*} [CommRing R]

/-- Reversing the order of the strands exchanges the two orders in which the pentagon relation is
written. -/
theorem pentagon_permute_iff {Φ Ψ : CompletedChordAlgebra R (Fin 3)}
    (h : Ψ = permute R (Equiv.swap 0 2) Φ) :
    addStrand R 0 Ψ * double R 1 Ψ * addStrand R 3 Ψ = double R 2 Ψ * double R 0 Ψ ↔
      addStrand R 3 Φ * double R 1 Φ * addStrand R 0 Φ = double R 0 Φ * double R 2 Φ := by
  have key : ∀ f g : Fin 4 → Option (Fin 3),
      (∀ a, (f a).bind (fun b => some ((Equiv.swap 0 2 : Equiv.Perm (Fin 3)).symm b)) =
        g (Fin.revPerm.symm a)) → pull R f Ψ = permute R Fin.revPerm (pull R g Φ) := by
    intro f g hfg
    rw [h, permute, permute, pull_pull, pull_pull]
    exact congrArg (pull R · Φ) (funext hfg)
  have hinj : Function.Injective (permute R (Fin.revPerm (n := 4))) :=
    Function.LeftInverse.injective (g := permute R Fin.revPerm.symm) fun x => by
      rw [permute_permute, ← Equiv.Perm.inv_def, inv_mul_cancel, permute_one]
  simp only [addStrand, double]
  rw [key _ (Fin.insertNth 3 none some) (by decide),
    key _ (fun a => some (Fin.predAbove 1 a)) (by decide),
    key _ (Fin.insertNth 0 none some) (by decide),
    key _ (fun a => some (Fin.predAbove 0 a)) (by decide),
    key _ (fun a => some (Fin.predAbove 2 a)) (by decide),
    ← map_mul, ← map_mul, ← map_mul, hinj.eq_iff]

/-- The pentagon relation in the algebra of all chord diagrams on four strands, for the value of a
series at the chords `t₁₂` and `t₂₃`, is the pentagon equation of the series in the algebra of
horizontal chord diagrams. -/
theorem pentagon_evalChords_iff (φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))) :
    addStrand R 0 (evalChords R 1 φ) * double R 1 (evalChords R 1 φ) *
        addStrand R 3 (evalChords R 1 φ) =
      double R 2 (evalChords R 1 φ) * double R 0 (evalChords R 1 φ) ↔ SatisfiesPentagon φ := by
  have key : ∀ (f : Fin 4 → Option (Fin 3)) {a b : HorizontalAlgebra R 4},
      ChordAlgebra.pull R f (ChordAlgebra.of R _ (Diagram.chord 0 1)) = toChords R 4 a →
      ChordAlgebra.pull R f (ChordAlgebra.of R _ (Diagram.chord 1 2)) = toChords R 4 b →
      ((pull R f (evalChords R 1 φ) : CompletedChordAlgebra R (Fin 4)) :
        PowerSeries (ChordAlgebra R (Fin 4))) =
          PowerSeries.map (toChords R 4).toRingHom (eval φ a b) := fun f a b ha hb => by
    rw [coe_pull_evalChords f ha hb, map_eval_pair]
  rw [SatisfiesPentagon,
    ← (PowerSeries.map_injective (toChords R 4).toRingHom (toChords_injective 4)).eq_iff,
    map_mul, map_mul, map_mul, eq_comm, Subtype.ext_iff]
  simp only [MulMemClass.coe_mul, addStrand, double]
  rw [key _ (a := .chord R 0 1 (by decide))
      (b := .chord R 1 2 (by decide) + .chord R 1 3 (by decide)),
    key _ (a := .chord R 0 2 (by decide) + .chord R 1 2 (by decide))
      (b := .chord R 2 3 (by decide)),
    key _ (a := .chord R 1 2 (by decide)) (b := .chord R 2 3 (by decide)),
    key _ (a := .chord R 0 1 (by decide) + .chord R 0 2 (by decide))
      (b := .chord R 1 3 (by decide) + .chord R 2 3 (by decide)),
    key _ (a := .chord R 0 1 (by decide)) (b := .chord R 1 2 (by decide))]
  all_goals
    simp only [map_add, toChords_chord]
    rw [ChordAlgebra.pull_of_chord R _ (by decide)]
    simp +decide [Finset.sum_filter, Fin.sum_univ_four]

end Ring

variable {K : Type*} [Field K]

/-- Reversing the three strands exchanges the two letters of a series. -/
theorem permute_evalChords (φ : KV.Ass K (Fin 2)) :
    permute K (Equiv.swap 0 2) (evalChords K 1 φ) =
      evalChords K 1 (KV.Ass.subst ![KV.Ass.gen 1, KV.Ass.gen 0] φ : KV.Ass K (Fin 2)) := by
  have e := KV.eval_subst_swap_smul 1 φ (ChordAlgebra.of K (Fin 3) (Diagram.chord 0 1))
    (ChordAlgebra.of K (Fin 3) (Diagram.chord 1 2))
  simp only [one_smul] at e
  refine Subtype.ext ?_
  rw [coe_evalChords, one_smul, one_smul, e, permute]
  refine coe_pull_evalChords _ ?_ ?_ <;>
    rw [ChordAlgebra.pull_symm_of_chord K _ (by decide), ChordAlgebra.of_chord_symm] <;> rfl

/-- A group-like solution of the pentagon equation in which the word `AB` has the coefficient
`1 / 24` is a Drinfeld associator with parameter `1`: by Furusho's theorem it satisfies the hexagon
equation too. -/
theorem isDrinfeldAssociator_of_satisfiesPentagon [Algebra ℚ K] [CharZero K]
    {φ : KV.Ass K (Fin 2)} (hG : Associator.IsGroupLike φ) (h5 : SatisfiesPentagon φ)
    (h2 : 24 * KV.Ass.coeff [0, 1] φ = 1) : IsDrinfeldAssociator (1 : K) φ := by
  obtain ⟨γ, hγ⟩ := exists_component_two_eq hG (component_one_eq_zero h5 hG)
  rw [FurtherTheorems.Furusho.coeff_eq_of_component_two hγ] at h2
  set c : K := (2⁻¹ : ℚ) • (1 : K) with hc
  have hc2 : c ^ 2 = 6 * γ := by
    rw [hc, Algebra.smul_def, mul_one, map_inv₀, map_ofNat]
    linear_combination (-1 / 4) * h2
  refine ⟨?_, h5, hG, eval_mul_eval_swap h5 hG _ _⟩
  have h := hexagonSide_free_eq h5 hG hγ hc2
  rw [hexagonSide, hc] at h
  simp only [expSeries_half] at h ⊢
  set A := FreeAlgebra.ι K (0 : Fin 2)
  set B := FreeAlgebra.ι K (1 : Fin 2)
  -- the inverse of the last three factors
  have hX : eval φ B A * halfExp K (-B) * eval φ (-A - B) B *
      (eval φ B (-A - B) * halfExp K B * eval φ A B) = 1 := by
    simp only [mul_assoc]
    rw [← mul_assoc (eval φ (-A - B) B), eval_mul_eval_swap h5 hG, one_mul,
      ← mul_assoc (halfExp K (-B)), halfExp_neg_mul, one_mul, eval_mul_eval_swap h5 hG]
  have hY : halfExp K A * eval φ (-A - B) A =
      eval φ B A * halfExp K (-B) * eval φ (-A - B) B * halfExp K (A + B) := by
    rw [← h, ← one_mul (halfExp K A * _), ← hX]
    simp only [mul_assoc]
  have hAB : -A - B = -(A + B) := by abel
  rw [hY, mul_assoc _ (halfExp K (A + B)), hAB, halfExp_mul_neg, mul_one, ← hAB]
  simpa only [mul_assoc] using hX

/-- A group-like series in which the word `AB` has the coefficient `-1 / 24`, and whose value at the
chords `t₁₂` and `t₂₃` satisfies the pentagon relation of Alekseev and Torossian in the algebra of
all chord diagrams on four strands, is a Drinfeld associator in their convention. -/
theorem isDrinfeldAssociator_of_pentagon [CharZero K] {φ : KV.Ass K (Fin 2)}
    (hG : Associator.IsGroupLike φ)
    (h5 : addStrand K 3 (evalChords K 1 φ) * double K 1 (evalChords K 1 φ) *
        addStrand K 0 (evalChords K 1 φ) =
      double K 0 (evalChords K 1 φ) * double K 2 (evalChords K 1 φ))
    (h2 : 24 * KV.Ass.coeff [0, 1] φ = -1) : KV.IsDrinfeldAssociator φ := by
  set ψ : KV.Ass K (Fin 2) := KV.Ass.subst ![KV.Ass.gen 1, KV.Ass.gen 0] φ with hψ
  have hφ : φ = KV.Ass.subst ![KV.Ass.gen 1, KV.Ass.gen 0] ψ := (DrinfeldSeries.swap_swap φ).symm
  have hGψ : Associator.IsGroupLike ψ := by
    have := KV.isGroupLike_subst_swap_smul 1 hG
    rwa [one_smul, one_smul] at this
  have h5ψ : SatisfiesPentagon ψ :=
    (pentagon_evalChords_iff ψ).1 ((pentagon_permute_iff (permute_evalChords φ).symm).2 h5)
  rw [hφ]
  refine isDrinfeldAssociator_swap_iff.2 (isDrinfeldAssociator_of_satisfiesPentagon hGψ h5ψ ?_)
  obtain ⟨γ, hγ⟩ := exists_component_two_eq hGψ (component_one_eq_zero h5ψ hGψ)
  rw [FurtherTheorems.Furusho.coeff_eq_of_component_two hγ]
  have e := congrArg (coeff 2) (KV.eval_subst_swap_smul 1 ψ (FreeAlgebra.ι K (0 : Fin 2))
    (FreeAlgebra.ι K (1 : Fin 2)))
  have hid : FreeAlgebra.lift K ![FreeAlgebra.ι K (0 : Fin 2), FreeAlgebra.ι K 1] =
      AlgHom.id K _ := FreeAlgebra.hom_ext (funext fun i => by fin_cases i <;> simp)
  rw [one_smul, one_smul, one_smul, one_smul, ← hφ, coeff_two_eval hγ, coeff_eval, hid,
    AlgHom.id_apply, ← neg_sub, smul_neg, ← neg_smul] at e
  rw [FurtherTheorems.Furusho.coeff_eq_of_component_two e] at h2
  linear_combination -h2

end RefinedNotions
