import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Slice
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change.WordAutomorphism
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.MeetingSystem
import Canon.Other.Proofs.Lemmas.Manifold.Casson.QuaternionExample
import Mathlib.Data.Sign.Basic

/-!
# The sign of the gauge and commutator of the first handle

At a tuple whose first handle is `(i, j)` the differential of the gauge and the commutator of that
handle, with the other members, is invertible. These tuples form a connected set, which contains
all tuples in gauge with commutator `-1`. So near commutator `-1` the Jacobian has one sign on the
tuples in gauge, and on all of those the map is injective.

## Main results

* `Canon.CassonHeegaard.exists_sign_det_handleMap`
* `Canon.CassonHeegaard.eq_of_handleMap_eq`
-/

noncomputable section

open Matrix Function
open scoped commutatorElement

namespace Canon.CassonHeegaard

open CharacterVariety (ofCoords toCoords toCoords_ofCoords star_mul_self_suTwo)
open QuaternionExample (unit coe_unit)

variable {g : ℕ}

/-- Tuples with first handle in gauge are determined by the gauge and commutator of that handle
and the other members. -/
theorem eq_of_handleMap_eq (hg : 0 < g) {x x' : SUTwoTuple (Fin g × Fin 2)}
    (hx : InGauge (x (⟨0, hg⟩, 0)) (x (⟨0, hg⟩, 1)))
    (hx' : InGauge (x' (⟨0, hg⟩, 0)) (x' (⟨0, hg⟩, 1))) (h : handleMap x = handleMap x') :
    x = x' := by
  have hC := congrFun h (⟨0, hg⟩, 1)
  simp [handleMap] at hC
  obtain ⟨ha, hb⟩ := hx.eq_of_commutator hx' hC
  funext ⟨i, b⟩
  by_cases hi : (i : ℕ) = 0
  · obtain rfl : i = ⟨0, hg⟩ := Fin.ext hi
    fin_cases b
    · exact ha
    · exact hb
  · simpa [handleMap, hi] using congrFun h (i, b)

/-- At a first handle `(i, j)` the differential of the gauge, the commutator and the other members
is injective. -/
theorem det_differentialMatrix_handleMap_ne_zero (hg : 0 < g)
    {x : SUTwoTuple (Fin g × Fin 2)} (h0 : x (⟨0, hg⟩, 0) = unit 0)
    (h1 : x (⟨0, hg⟩, 1) = unit 1) : (differentialMatrix handleMap x).det ≠ 0 := by
  set i₀ : Fin g := ⟨0, hg⟩
  have hi₀ : (i₀ : ℕ) = 0 := rfl
  have hI : gauge (unit 0) (unit 1) = 1 := (gauge_eq_one_iff _ _).2 (funext fun l => by
    fin_cases l <;> simp [gaugeVector, firstRow, suTwoUnit])
  have col : ∀ p : (Fin g × Fin 2) × Fin 3,
      (∀ m, differentialMatrix handleMap x ((i₀, 0), m) p =
        ![-(Pi.single p 1 : _ → ℝ) ((i₀, 0), 2), (Pi.single p 1 : _ → ℝ) ((i₀, 0), 1),
          -(Pi.single p 1 : _ → ℝ) ((i₀, 1), 0)] m) ∧
      (∀ m, differentialMatrix handleMap x ((i₀, 1), m) p =
        ![2 * (Pi.single p 1 : _ → ℝ) ((i₀, 0), 0), -2 * (Pi.single p 1 : _ → ℝ) ((i₀, 1), 1),
          -2 * (Pi.single p 1 : _ → ℝ) ((i₀, 0), 2) +
            2 * (Pi.single p 1 : _ → ℝ) ((i₀, 1), 2)] m) ∧
      ∀ j m, (j : Fin g × Fin 2).1.1 ≠ 0 →
        differentialMatrix handleMap x (j, m) p = (Pi.single p 1 : _ → ℝ) (j, m) := by
    intro p
    obtain ⟨k, l⟩ := p
    set c : ℝ → SUTwoTuple (Fin g × Fin 2) := fun t => update x k (x k * oneParameter l t)
    have hc : ∀ j, HasVelocity (fun t => c t j)
        fun m => (Pi.single (k, l) 1 : _ → ℝ) (j, m) := fun j => by
      by_cases hj : j = k
      · subst hj
        convert hasVelocity_mul_oneParameter (x j) l using 2 with t
        · simp [c]
        · simp [Pi.single_apply]
      · convert hasVelocity_const (x j) using 2 with t
        · simp [c, hj]
        · simp [hj]
    have hc0 : ∀ j, c 0 j = x j := fun j => by simp [c, oneParameter_zero]
    set α : Fin 3 → ℝ := fun m => (Pi.single (k, l) 1 : _ → ℝ) ((i₀, 0), m)
    set β : Fin 3 → ℝ := fun m => (Pi.single (k, l) 1 : _ → ℝ) ((i₀, 1), m)
    have ha : HasVelocity (fun t => c t (i₀, 0)) α := hc _
    have hb : HasVelocity (fun t => c t (i₀, 1)) β := hc _
    have hC := ((ha.mul hb).mul ha.inv).mul hb.inv
    simp only [hc0, h0, h1, inv_inv] at hC
    obtain ⟨F, hF, hFc⟩ := hasTangent_gauge ha hb (by simp [hc0, h0, h1, hI])
    choose D hD using (isSmoothFamily_handleMap (g := g)).hasTangents_comp 0
      (hasTangents_update x k l)
    have key : ∀ j (E : Matrix (Fin 2) (Fin 2) ℂ), HasTangent (fun t => handleMap (c t) j) E →
        ∀ m, differentialMatrix handleMap x (j, m) (k, l) =
          toCoords (star (handleMap x j : Matrix (Fin 2) (Fin 2) ℂ) * E) m := fun j E hE m => by
      rw [differentialMatrix, Matrix.of_apply, velocity_eq hD, oneParameter_zero, mul_one,
        update_eq_self, show D j = E from Matrix.ext fun a b => (hD j a b).unique (hE a b)]
    have key' : ∀ j (a : Fin 3 → ℝ), HasVelocity (fun t => handleMap (c t) j) a →
        ∀ m, differentialMatrix handleMap x (j, m) (k, l) = a m := fun j a h m => by
      have e : c 0 = x := funext hc0
      rw [key j _ h m]
      simp only [e, ← mul_assoc, star_mul_self_suTwo, one_mul, toCoords_ofCoords]
    refine ⟨fun m => ?_, fun m => ?_, fun j m hj => ?_⟩
    · rw [key _ F (by simpa [handleMap, hi₀] using hF)]
      simp only [handleMap, h0, h1, hI, if_pos hi₀, cons_val_zero, OneMemClass.coe_one, star_one,
        one_mul, hFc, hc0, coe_unit, α, β]
      fin_cases m <;> simp [ofCoords, suTwoUnit, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [key' _ _ (by simpa only [handleMap, if_pos hi₀, cons_val_one, cons_val_zero,
        commutatorElement_def] using hC)]
      simp only [map_add, map_neg, α, β, Pi.add_apply, Pi.neg_apply]
      fin_cases m <;> simp [QuaternionExample.adCoords_unit] <;> ring
    · exact key' j _ (by simpa only [handleMap, if_neg hj] using hc j) m
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have row : ∀ r, ∑ p, differentialMatrix handleMap x r p * v p = 0 := fun r => congrFun hv r
  have a0 := row ((i₀, 1), 0)
  have a1 := row ((i₀, 0), 1)
  have a2 := row ((i₀, 0), 0)
  have b0 := row ((i₀, 0), 2)
  have b1 := row ((i₀, 1), 1)
  have b2 := row ((i₀, 1), 2)
  simp [(col _).1, (col _).2.1, Pi.single_apply, add_mul, Finset.sum_add_distrib, mul_ite,
    ite_mul] at a0 a1 a2 b0 b1 b2
  refine hv0 (funext fun ⟨⟨i, b⟩, m⟩ => ?_)
  by_cases hi : (i : ℕ) = 0
  · obtain rfl : i = i₀ := Fin.ext hi
    fin_cases b <;> fin_cases m <;> simp <;> linarith
  · simpa [(col _).2.2 (i, b) m hi, Pi.single_apply] using row ((i, b), m)

/-- Near commutator `-1` the Jacobian of the gauge, the commutator and the other members has one
sign on the tuples with first handle in gauge. -/
theorem exists_sign_det_handleMap (hg : 0 < g) :
    ∃ d₀ : ℝ, (0 < d₀ ∧ d₀ ≤ 1) ∧ ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ x : SUTwoTuple (Fin g × Fin 2), InGauge (x (⟨0, hg⟩, 0)) (x (⟨0, hg⟩, 1)) →
        halfTrace ⁅x (⟨0, hg⟩, 0), x (⟨0, hg⟩, 1)⁆ < d₀ - 1 →
        (SignType.sign (differentialMatrix handleMap x).det : ℤ) = σ := by
  have := CharacterVariety.compactSpace_suTwo
  have := simplyConnectedSpace_suTwo
  have : PreconnectedSpace (SUTwoTuple (Fin g × Fin 2)) := inferInstance
  set i₀ : Fin g := ⟨0, hg⟩
  let J : SUTwoTuple (Fin g × Fin 2) → ℝ := fun x => (differentialMatrix handleMap x).det
  have hJ : Continuous J :=
    ((isSmoothFamily_handleMap (g := g)).continuous_differentialMatrix 0).matrix_det
  let p : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2) := fun x =>
    update (update x (i₀, 0) (unit 0)) (i₀, 1) (unit 1)
  have hp : Continuous p :=
    (continuous_id.update (i₀, 0) continuous_const).update (i₀, 1) continuous_const
  have hpne : ∀ x, J (p x) ≠ 0 := fun x =>
    det_differentialMatrix_handleMap_ne_zero hg (by simp [p, i₀]) (by simp [p, i₀])
  have hbase : ∀ x, 0 < J (p x) * J (p 1) :=
    pos_of_continuous_of_ne_zero ((hJ.comp hp).mul continuous_const)
      (fun x => mul_ne_zero (hpne x) (hpne 1)) (a := 1) (mul_self_pos.2 (hpne 1))
  have hH : ∀ j, Continuous fun x : SUTwoTuple (Fin g × Fin 2) => handleMap x j := fun j =>
    (continuous_apply j).comp ((isSmoothFamily_handleMap (g := g)).continuous_uncurry.comp
      ((continuous_const (y := (0 : ℝ))).prodMk continuous_id))
  have hrow : ∀ a b, Continuous fun A : SUTwoGroup => (A : Matrix (Fin 2) (Fin 2) ℂ) a b :=
    fun a b => continuous_subtype_val.matrix_elem a b
  let K : Set (SUTwoTuple (Fin g × Fin 2)) := {x | handleMap x (i₀, 0) = 1 ∧
    0 ≤ (firstRow (x (i₀, 0))).1.im ∧ 0 ≤ (firstRow (x (i₀, 1))).2.re ∧ J x * J (p 1) ≤ 0}
  have hK : IsCompact K := by
    refine IsClosed.isCompact (IsClosed.and (isClosed_eq (hH _) continuous_const)
      (IsClosed.and (isClosed_le continuous_const ?_)
        (IsClosed.and (isClosed_le continuous_const ?_)
          (isClosed_le (hJ.mul continuous_const) continuous_const))))
    · exact Complex.continuous_im.comp ((hrow 0 0).comp (continuous_apply _))
    · exact Complex.continuous_re.comp ((hrow 0 1).comp (continuous_apply _))
  have hunit : InGauge (unit 0) (unit 1) := ⟨(gauge_eq_one_iff _ _).2 (funext fun l => by
    fin_cases l <;> simp [gaugeVector, firstRow, suTwoUnit]), by simp [firstRow, suTwoUnit],
    by simp [firstRow, suTwoUnit]⟩
  have hpos : ∀ x ∈ K, 0 < halfTrace (handleMap x (i₀, 1)) + 1 := by
    rintro x ⟨h, ha, hb, hJx⟩
    simp only [handleMap, i₀, if_pos, cons_val_zero, cons_val_one] at h ⊢
    refine (show (0 : ℝ) ≤ _ by linarith [(halfTrace_mem_Icc
      ⁅x (i₀, 0), x (i₀, 1)⁆).1]).lt_of_ne fun e => ?_
    have hC : firstRow ⁅x (i₀, 0), x (i₀, 1)⁆ = (-1, 0) := by
      have hn := normSq_firstRow ⁅x (i₀, 0), x (i₀, 1)⁆
      rw [halfTrace_eq] at e
      simp only [Complex.normSq_apply] at hn
      refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp <;> nlinarith
    have hu : firstRow ⁅unit 0, unit 1⁆ = (-1, 0) := by
      rw [firstRow_commutator hunit.1]
      simp [firstRow, suTwoUnit]
    have hxg : InGauge (x (i₀, 0)) (x (i₀, 1)) := inGauge_of_nonneg h ha hb fun h1 => by
      rw [h1] at hC
      simp [firstRow] at hC
      norm_num at hC
    obtain ⟨e0, e1⟩ := hxg.eq_of_commutator hunit (firstRow_injective (hC.trans hu.symm))
    have hx : p x = x := by simp [p, ← e0, ← e1]
    have := hbase x
    rw [hx] at this
    linarith
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ x ∈ K, δ ≤ halfTrace (handleMap x (i₀, 1)) + 1 := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, hmin⟩ :=
        hK.exists_isMinOn h (f := fun x => halfTrace (handleMap x (i₀, 1)) + 1)
          ((Complex.continuous_re.comp ((hrow 0 0).comp (hH _))).add continuous_const).continuousOn
      exact ⟨_, hpos x hx, fun y hy => hmin hy⟩
  refine ⟨min δ 1, ⟨lt_min hδ0 one_pos, min_le_right _ _⟩,
    (SignType.sign (J (p 1)) : ℤ), ?_, fun x hx hC => ?_⟩
  · rcases lt_or_gt_of_ne (hpne 1) with h | h <;> simp [h]
  · by_cases hs : 0 < J x * J (p 1)
    · rcases mul_pos_iff.1 hs with ⟨a, b⟩ | ⟨a, b⟩
      · rw [sign_pos a, sign_pos b]
      · rw [sign_neg a, sign_neg b]
    · have := hδ x ⟨by simpa [handleMap, i₀] using hx.1, hx.2.1.le, hx.2.2.le, le_of_not_gt hs⟩
      simp [handleMap, i₀] at this
      linarith [min_le_left δ 1]

end Canon.CassonHeegaard

end
