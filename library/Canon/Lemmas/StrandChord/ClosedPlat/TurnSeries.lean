/-
Turning all strands of the value of a group-like series.
-/
import Canon.Lemmas.Associator.NegParameter
import Canon.Lemmas.StrandChord.ClosuresChords
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.TurnLine
import Canon.Lemmas.StrandChord.ZigzagUnit
import Canon.Lemmas.StrandChord.DrinfeldSeries

/-!
# Turning all strands of a group-like series

Turning all strands of `φ(c t₁₂, c t₂₃)` reverses its words.  For a group-like series `φ` the
series with the words reversed and the letters negated is the inverse of `φ`
(`StrandChord.ChordAlgebra.turnAll_antipode`), so turning all strands sends the value at `c` to
the inverse of the value at `-c` (`StrandChord.glue_turnAll_evalChords`).  For a Drinfeld
associator with parameter `1` the value at `-1` is an associator too
(`StrandChord.isAssociator_evalChords_neg_one`).
-/

open scoped TensorProduct

namespace StrandChord

open Diagram

namespace ChordAlgebra

variable (R : Type*) [CommRing R] {ι X : Type*} [DecidableEq ι]

/-- Let `L'` send the letters to the negatives of the values of `L`, elements that turning all
strands fixes.  Then `L'` followed by turning all strands is a left inverse of `L` for the
convolution product. -/
theorem turnAll_antipode (L L' : FreeAlgebra R X →ₐ[R] ChordAlgebra R ι)
    (hL : ∀ x, glue R (fun a => (a, 0)) (fun _ => true) (L (FreeAlgebra.ι R x)) =
      L (FreeAlgebra.ι R x))
    (hneg : ∀ x, L' (FreeAlgebra.ι R x) = -L (FreeAlgebra.ι R x)) (a : FreeAlgebra R X) :
    LinearMap.mul' R (ChordAlgebra R ι) (TensorProduct.map
        (glue R (fun s => (s, 0)) (fun _ => true) ∘ₗ L'.toLinearMap)
        L.toLinearMap (Associator.freeComul R X a)) =
      algebraMap R (ChordAlgebra R ι) (FreeAlgebra.algebraMapInv a) := by
  set T : FreeAlgebra R X →ₗ[R] ChordAlgebra R ι := glue R (fun s => (s, 0)) (fun _ => true) ∘ₗ
    L'.toLinearMap with hT
  have hp : Function.Injective fun s : ι => (s, 0) := fun _ _ h => (Prod.mk.inj h).1
  have hmul : ∀ u v, T (u * v) = T v * T u := fun u v => by
    rw [hT]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    exact glue_mul_of_last_turned (S := Set.univ) hp
      (fun _ _ => ⟨rfl, fun _ hab h => absurd h hab⟩) _ (mem_supportedOn_univ _)
  have hone : T 1 = 1 := by
    rw [hT]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]
    exact glue_one hp _
  set G : FreeAlgebra R X ⊗[R] FreeAlgebra R X →ₗ[R] ChordAlgebra R ι :=
    LinearMap.mul' R (ChordAlgebra R ι) ∘ₗ TensorProduct.map T L.toLinearMap with hG
  have hG' : ∀ u v, G (u ⊗ₜ[R] v) = T u * L v := fun u v => rfl
  show G (Associator.freeComul R X a) = _
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      Algebra.TensorProduct.one_def, hG', hone, map_one, mul_one,
      Algebra.algebraMap_eq_smul_one]
    simp
  | grade1 x =>
    rw [Associator.freeComul, FreeAlgebra.lift_ι_apply, map_add, hG', hG', hone, map_one, mul_one,
      one_mul, hT]
    simp [FreeAlgebra.algebraMapInv, hL, hneg]
  | mul a b ha hb =>
    rw [map_mul (Associator.freeComul R X), map_mul FreeAlgebra.algebraMapInv]
    have h1 : ∀ (t : FreeAlgebra R X ⊗[R] FreeAlgebra R X) (u v : FreeAlgebra R X),
        G (t * (u ⊗ₜ[R] v)) = T u * G t * L v := by
      intro t u v
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hG', hG', hmul, map_mul]
        simp only [mul_assoc]
      | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, mul_add, add_mul]
    have h2 : ∀ u, G (Associator.freeComul R X a * u) =
        FreeAlgebra.algebraMapInv a • G u := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => rw [h1, ha, hG', ← Algebra.commutes, mul_assoc, Algebra.smul_def]
      | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, smul_add]
    rw [h2, hb, Algebra.smul_def, ← map_mul]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

end ChordAlgebra

open CompletedChordAlgebra

variable {R : Type*} [CommRing R]

/-- **Turning all strands of an associator series.** Turning all strands sends the value of a
group-like series in two letters at `c` times the chords of the first two and of the last two of
three strands to the inverse of its value at `-c` times these chords. -/
theorem glue_turnAll_evalChords (c : R)
    {φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))} (hφ : Associator.IsGroupLike φ) :
    glue R (fun a : Fin 3 => (a, 0)) (fun _ => true) (evalChords R c φ) =
      Ring.inverse (evalChords R (-c) φ) := by
  set L := FreeAlgebra.lift R ![-c • ChordAlgebra.of R (Fin 3) (chord 0 1),
    -c • ChordAlgebra.of R (Fin 3) (chord 1 2)] with hL
  set L' := FreeAlgebra.lift R ![c • ChordAlgebra.of R (Fin 3) (chord 0 1),
    c • ChordAlgebra.of R (Fin 3) (chord 1 2)] with hL'
  have hneg : ∀ x, L' (FreeAlgebra.ι R x) = -L (FreeAlgebra.ι R x) := fun x => by
    rw [hL, hL', FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    fin_cases x <;> simp
  have hfix : ∀ x, ChordAlgebra.glue R (fun a => (a, 0)) (fun _ => true)
      (L (FreeAlgebra.ι R x)) = L (FreeAlgebra.ι R x) := by
    have hc : ∀ {i j : Fin 3}, i ≠ j →
        ChordAlgebra.glue R (fun a => (a, 0)) (fun _ => true)
          (ChordAlgebra.of R (Fin 3) (chord i j)) = ChordAlgebra.of R (Fin 3) (chord i j) := by
      intro i j hij
      rw [ChordAlgebra.glue_of R (fun _ _ h => (Prod.mk.inj h).1), glueSign_chord_true hij,
        one_smul, glue_self_eq_ofRaw, chords_chord hij, Finset.image_singleton, Sym2.map_mk,
        if_pos rfl, if_pos rfl, count_chord hij, count_chord hij, if_pos (Or.inl rfl),
        if_pos (Or.inr rfl), chord_eq_ofRaw hij]
      rfl
    intro x
    rw [hL, FreeAlgebra.lift_ι_apply]
    fin_cases x <;> simp [map_smul, hc]
  have hcomp : ∀ e, GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) e
      (evalChords R (-c) φ) =
        L (GradedCompletion.component (FreeAlgebra.gradedPart R (Fin 2)) e φ) := fun e => by
    rw [evalChords, GradedCompletion.component_map]
  have hcomp' : ∀ e, GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) e
      (evalChords R c φ) =
        L' (GradedCompletion.component (FreeAlgebra.gradedPart R (Fin 2)) e φ) := fun e => by
    rw [evalChords, GradedCompletion.component_map]
  have hinv : glue R (fun a : Fin 3 => (a, 0)) (fun _ => true) (evalChords R c φ) *
      evalChords R (-c) φ = 1 := by
    refine GradedCompletion.ext fun d => ?_
    have key := ChordAlgebra.turnAll_antipode R L L' hfix hneg
      (GradedCompletion.component (FreeAlgebra.gradedPart R (Fin 2)) d φ)
    rw [hφ.comul_component, map_sum, map_sum] at key
    rw [GradedCompletion.component_mul, GradedCompletion.component_one]
    refine (Finset.sum_congr rfl fun p _ => ?_).trans (key.trans ?_)
    · rw [TensorProduct.map_tmul, LinearMap.mul'_apply, component_glue, hcomp, hcomp']
      rfl
    · split_ifs with hd
      · rw [hd, hφ.component_zero, map_one, map_one]
      · have : ∀ {e : ℕ} (p : FreeAlgebra R (Fin 2)), p ∈ FreeAlgebra.gradedPart R (Fin 2) e →
            e ≠ 0 → FreeAlgebra.algebraMapInv p = 0 := by
          intro e p hp he
          obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
          rw [FreeAlgebra.gradedPart, pow_succ] at hp
          induction hp using Submodule.mul_induction_on' with
          | mem_mul_mem m _ n hn =>
            rw [map_mul]
            refine mul_eq_zero_of_right _ ?_
            induction hn using Submodule.span_induction with
            | mem x hx =>
              obtain ⟨i, rfl⟩ := hx
              simp [FreeAlgebra.algebraMapInv]
            | zero => exact map_zero _
            | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
            | smul r x _ hx => rw [map_smul, hx, smul_zero]
          | add x _ y _ hx hy => rw [map_add, hx, hy, add_zero]
        rw [this _ (GradedCompletion.component_mem d φ) hd, map_zero]
  have hunit : IsUnit (evalChords R (-c) φ) :=
    GradedCompletion.isUnit_of_component_zero_eq_one _
      (component_zero_evalChords R (-c) hφ.component_zero)
  obtain ⟨u, hu⟩ := hunit
  rw [← hu] at hinv ⊢
  rw [Ring.inverse_unit]
  exact (Units.eq_inv_of_mul_eq_one_right hinv) ▸ rfl

/-- With a Drinfeld associator `φ` of parameter `1` also `φ(-t₁₂, -t₂₃)` is an associator. -/
theorem isAssociator_evalChords_neg_one [Algebra ℚ R]
    {φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}
    (h : Associator.IsDrinfeldAssociator (1 : R) φ) :
    IsAssociator R (evalChords R (-1) φ) := by
  have e : evalChords R 1 (Associator.rescale (-1 : R) (Fin 2) φ) = evalChords R (-1) φ := by
    apply Subtype.ext
    rw [coe_evalChords, coe_evalChords, Associator.eval_rescale]
    simp
  exact e ▸ isAssociator_evalChords h.rescale_neg_one

end StrandChord
