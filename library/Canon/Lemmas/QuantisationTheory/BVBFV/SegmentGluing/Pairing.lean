/-
The pairing of the states of two segments along the point between them.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamPairingUnique
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.PointContraction
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.SegmentState
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.NoCoordinates

/-!
# Two segment states paired along a point

Only the order zero in the vertices occurs in the pairing.  On no fields it is one; on `𝔸` at the
left and `𝔹` at the right the contraction at the point between turns the two edges into one:
`-i/ħ` times the values, as for the whole segment.

## Main results

* `QuantisationTheory.BVBFV.SegmentGluing.exists_pairing_segments`
* `QuantisationTheory.BVBFV.SegmentGluing.coeff_pairing_pair`

This file contains lemmas and auxiliary definitions only.
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel IntervalPropagator

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SegmentGluing

/-- The mixed segment has no residual coordinates. -/
theorem isEmpty_res {gf : GaugeFixing (interval leftEnd)} (c : ResidualBases gf) :
    IsEmpty c.gaugeData.Res := by
  refine ⟨fun r => ?_⟩
  obtain ⟨p, j⟩ := r
  exact (c.basisA p).ne_zero j (@Subsingleton.elim _ (subsingleton_left (p : ℕ)).1 _ _)

/-- The state of the mixed segment in the variables of `c`. -/
def segmentSeries (c₀ : ResidualBases mixedGauge) {gf : GaugeFixing (interval leftEnd)}
    (c : ResidualBases gf) : List (c.gaugeData.variables Unit).Point → StateRing :=
  haveI := isEmpty_res c
  fun l => segmentState c₀ (l.map sameField)

variable (c₀ : ResidualBases mixedGauge) {gf₁ gf₂ : GaugeFixing (interval leftEnd)}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- It is a formal functional. -/
theorem segmentSeries_mem :
    segmentSeries c₀ c₁ ∈ formalFunctionals (c₁.gaugeData.variables Unit) StateRing := by
  have := isEmpty_res c₁
  exact comp_sameField_mem (segmentState_mem c₀)

/-- It has only the order zero in the vertices. -/
theorem coeff_segmentSeries_succ (l : List (c₁.gaugeData.variables Unit).Point) (K : ℕ) :
    PowerSeries.coeff (K + 1) (segmentSeries c₀ c₁ l) = 0 :=
  FreeModel.coeff_feynmanState_succ _ _ _ _ _ K

/-- On no fields it is one. -/
theorem segmentSeries_nil : segmentSeries c₀ c₁ [] = 1 := by
  refine PowerSeries.ext fun K => ?_
  rcases K with _ | K
  · rw [segmentSeries, segmentState]
    refine Eq.trans ?_ (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm
    rw [map_one]
    exact coeff_zero_feynmanState_empty _ _
  · rw [coeff_segmentSeries_succ]
    simp [PowerSeries.coeff_one]

variable {s : Set Ends} (G : BoundaryGluing (interval leftEnd) (interval leftEnd) (interval s))
  [Subsingleton G.S] (y : G.S)

/-- On one field it vanishes. -/
theorem segmentSeries_single (inA : Bool)
    (γ : sideForms 0 (interval leftEnd).N (bif inA then leftEnd else leftEndᶜ) 0) :
    segmentSeries c₀ c₁ [boundaryField c₁.gaugeData inA γ] = 0 :=
  segmentState_single c₀ inA γ

/-- The Koszul sign of a division is a constant series. -/
theorem exists_eq_C_of_mem_splits {W : GradedSpace.{0}} : ∀ (l : List W.Point),
    ∀ t ∈ splits StateRing l, ∃ z, t.2.2 = PowerSeries.C z
  | [], t, ht => ⟨1, by rw [List.mem_singleton.1 ht, map_one]⟩
  | x :: l, t, ht => by
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨z, hz⟩ := exists_eq_C_of_mem_splits l u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨z, hz⟩
    · exact ⟨((((W.degree x.1 * W.listDegree u.1).negOnePow : ℤˣ) : ℤ) : LaurentPolynomial ℂ) * z,
        by rw [map_mul, map_intCast, ← hz]; rfl⟩

/-- A seam field of the first segment as a field on its right end. -/
def seamSideB (β : formsOn (interval leftEnd) (range G.seam₁) 0) :
    sideForms 0 (interval leftEnd).N leftEndᶜ 0 :=
  ⟨β.1, β.2.1, fun z hz => β.2.2 z fun h => hz (G.seam₁_spec.2.2.2.2 h)⟩

/-- A seam field of the second segment as a field on its left end. -/
def seamSideA (α : formsOn (interval leftEnd) (range G.seam₂) 0) :
    sideForms 0 (interval leftEnd).N leftEnd 0 :=
  ⟨α.1, α.2.1, fun z hz => α.2.2 z fun h => hz (G.seam₂_spec.2.2.2.2 h)⟩

/-- A contraction of two series of order zero, in seam terms. -/
theorem coeff_contraction {f₁ : List (c₁.gaugeData.variables Unit).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables Unit).Point → StateRing}
    (hf₁ : f₁ ∈ formalFunctionals _ StateRing) (hf₂ : f₂ ∈ formalFunctionals _ StateRing)
    {a : List (c₁.gaugeData.variables Unit).Point} {c : List (c₂.gaugeData.variables Unit).Point}
    {w : StateRing} (hw : IsCompositeSeamContraction G f₁ f₂ a c w) (K : ℕ) (e : ℤ)
    (y : G.S) :
    (PowerSeries.coeff K w).coeff e = contractionCoeff G f₁ f₂ a c K e 1 := by
  refine coeff_eq_contractionCoeff (seamContractible_point G y hf₁ hf₂) hw
    (fun k hk K' _ i q β => ?_) e
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k from hk)
  obtain rfl : q = fun _ => 0 := funext fun r => Subsingleton.elim (α := Fin 1) _ _
  rw [List.ofFn_succ, List.ofFn_succ]
  have h0 := eq_zero_of_line_twice hf₁ (seamMapB G (c₁ := c₁)) (valueAt (G.seam₁ y))
    (eq_zero_of_valueAt y) (odd_degree_seamVariableB G 0) (β 0) (β 1)
    (List.ofFn (fun j : Fin k => seamVariableB G (i j.succ.succ) (β j.succ.succ)) ++ a)
  exact (congrArg (PowerSeries.coeff K') h0).trans (map_zero _)

include y in
/-- **The two segment states can be paired along the point.** -/
theorem exists_pairing_segments :
    ∃ F, IsCompositeSeamPairing G (segmentSeries c₀ c₁) (segmentSeries c₀ c₂) F :=
  exists_isCompositeSeamPairing_of_contractible
    (seamContractible_point G y (segmentSeries_mem c₀ c₁) (segmentSeries_mem c₀ c₂))
    (segmentSeries_mem c₀ c₁) (segmentSeries_mem c₀ c₂)

variable {F : List (gluedVariables c₁ c₂ G Unit).Point → StateRing}
  (hF : IsCompositeSeamPairing G (segmentSeries c₀ c₁) (segmentSeries c₀ c₂) F)
include hF y

/-- The pairing has only the order zero in the vertices. -/
theorem coeff_pairing_succ (l : List (gluedVariables c₁ c₂ G Unit).Point) (K : ℕ) :
    PowerSeries.coeff (K + 1) (F l) = 0 := by
  have hf₁ := segmentSeries_mem c₀ c₁
  have hf₂ := segmentSeries_mem c₀ c₂
  obtain ⟨-, r₁, r₂, -, hl⟩ := hF
  obtain ⟨w, hw, hw0, he⟩ := hl l
  rw [he, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
  show PowerSeries.coeff (K + 1) (t.2.2 * w t.1 t.2.1) = 0
  have hK : ∀ j ≤ K + 1, 0 < j → PowerSeries.coeff j (w t.1 t.2.1) = 0 := by
    intro j _ hj
    by_cases hd : (∀ x ∈ t.1, (r₁ x).isSome) ∧ ∀ x ∈ t.2.1, (r₂ x).isSome
    · refine LaurentPolynomial.ext (fun e => ?_)
      rw [coeff_contraction c₁ c₂ G hf₁ hf₂ (hw t ht hd) j e y, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply]
      refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun K' hK' => finsum_eq_zero_of_forall_eq_zero fun e₁ =>
          seamTerm_eq_zero_of_coeff G y hf₁ hf₂ i (Or.inr ?_))
      rcases K' with _ | K'
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
        exact Or.inr fun b => by
          rw [Nat.sub_zero, coeff_segmentSeries_succ c₀ c₂ b j]; rfl
      · exact Or.inl fun b => by rw [coeff_segmentSeries_succ c₀ c₁ b K']; rfl
    · rw [hw0 t ht hd, map_zero]
  have hsign : ∀ j, 0 < j → PowerSeries.coeff j t.2.2 = 0 := fun j hj => by
    obtain ⟨z, hz⟩ := exists_eq_C_of_mem_splits l t ht
    rw [hz, PowerSeries.coeff_C, if_neg hj.ne']
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rcases Nat.eq_zero_or_pos p.2 with h | h
  · rw [hsign p.1 (by omega), zero_mul]
  · rw [hK p.2 (by omega) h, mul_zero]

/-- **On no fields the pairing is one.** -/
theorem coeff_pairing_nil : PowerSeries.coeff 0 (F []) = 1 := by
  have hf₁ := segmentSeries_mem c₀ c₁
  have hf₂ := segmentSeries_mem c₀ c₂
  obtain ⟨-, r₁, r₂, -, hl⟩ := hF
  obtain ⟨w, hw, -, he⟩ := hl []
  have hc := hw ([], [], 1) (by simp [splits]) ⟨by simp, by simp⟩
  have hF0 : F [] = w [] [] := by rw [he]; simp [splits]
  rw [hF0]
  refine LaurentPolynomial.ext (fun e => ?_)
  have hone : (1 : LaurentPolynomial ℂ) = hbarMonomial 1 0 := by simp [hbarMonomial]
  have hp : ∀ e, (PowerSeries.coeff 0 (1 : StateRing)).coeff e = if e = 0 then 1 else 0 :=
      fun e => by
    rw [PowerSeries.coeff_one, if_pos rfl, hone, coeff_hbarMonomial]
  rw [coeff_contraction c₁ c₂ G hf₁ hf₂ hc 0 e y, hone, coeff_hbarMonomial, contractionCoeff,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : ∀ (i : Fin 1 → Unit) e₁ e₂,
      seamTerm G (segmentSeries c₀ c₁) (segmentSeries c₀ c₂) [] [] i 0 0 e₁ e₂ = 0 :=
        fun i e₁ e₂ => by
    rw [seamTerm_point_one G y i (z₁ := 0) (z₂ := 0)
      (fun β => (congrArg (fun z : StateRing => (PowerSeries.coeff 0 z).coeff e₁)
        (segmentSeries_single c₀ c₁ false (seamSideB G β))).trans (by simp))
      (fun α => (congrArg (fun z : StateRing => (PowerSeries.coeff 0 z).coeff e₂)
        (segmentSeries_single c₀ c₂ true (seamSideA G α))).trans (by simp)), zero_mul, mul_zero]
  rw [Fintype.sum_unique, Fintype.sum_unique]
  simp only [List.filterMap_nil, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, seamTerm_point_zero G y, h1, segmentSeries_nil, hp, finsum_zero, mul_zero,
    add_zero]
  rw [finsum_eq_single _ 0 fun e₁ h => by rw [if_neg h, zero_mul]]
  simp

end QuantisationTheory.BVBFV.SegmentGluing

end
