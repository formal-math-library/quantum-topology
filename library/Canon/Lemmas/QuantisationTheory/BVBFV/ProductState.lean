/-
The product of two states is a state.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.TermProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.PairingMirror
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorSquare
import Canon.Lemmas.FieldTheoryResults.BVBFV.FiniteTensor

/-!
# Products of functionals with logarithms at the corners

On a closed manifold of positive dimension the graded product of two functionals that are regular
up to logarithms is one, as a product of configuration integrals is one and the derivation of the
fields obeys the Leibniz rule.

## Main definitions

* `QuantisationTheory.BVBFV.IsRegularOnFields`: the condition on a functional itself.
* `QuantisationTheory.BVBFV.differentialMap`: the differential of the fields as a linear field.
* `QuantisationTheory.BVBFV.splitBlocks`: the interleaving given by a division of indices.

## Main results

* `QuantisationTheory.BVBFV.mul_ofFn`: a product as a sum over divisions of the fields.
* `QuantisationTheory.BVBFV.IsRegularOnFields.mul`: **products of such functionals**.
-/

open Module Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

/-! ### Divisions of a list -/

section Divisions

variable {k : ℕ}

/-- The indices on which `T` is true. -/
def leftIndices (T : Fin k → Bool) : List (Fin k) :=
  (List.finRange k).filter T

/-- The indices on which `T` is false. -/
def rightIndices (T : Fin k → Bool) : List (Fin k) :=
  (List.finRange k).filter fun a => !T a

/-- The interleaving given by a division of the indices, increasing on either part. -/
def splitBlocks (T : Fin k → Bool) :
    Fin (leftIndices T).length ⊕ Fin (rightIndices T).length ≃ Fin k :=
  Equiv.ofBijective (Sum.elim (leftIndices T).get (rightIndices T).get) (by
    have hl : ∀ x, T ((leftIndices T).get x) = true := fun x => by
      simpa [leftIndices] using List.get_mem (leftIndices T) x
    have hr : ∀ y, T ((rightIndices T).get y) = false := fun y => by
      simpa [rightIndices] using List.get_mem (rightIndices T) y
    refine ⟨?_, fun a => ?_⟩
    · rintro (x | x) (y | y) h
      · exact congrArg Sum.inl (((List.nodup_finRange k).filter _).injective_get h)
      · have := (hl x).symm.trans
          ((congrArg T (show (leftIndices T).get x = (rightIndices T).get y from h)).trans (hr y))
        simp at this
      · have := (hl y).symm.trans
          ((congrArg T (show (rightIndices T).get x = (leftIndices T).get y from h)).symm.trans (hr x))
        simp at this
      · exact congrArg Sum.inr (((List.nodup_finRange k).filter _).injective_get h)
    · by_cases h : T a = true
      · obtain ⟨x, hx⟩ := List.get_of_mem (show a ∈ leftIndices T by simp [leftIndices, h])
        exact ⟨Sum.inl x, hx⟩
      · obtain ⟨x, hx⟩ := List.get_of_mem (show a ∈ rightIndices T by simp [rightIndices, h])
        exact ⟨Sum.inr x, hx⟩)

/-- The interleaving is increasing on the first part. -/
theorem strictMono_splitBlocks_inl (T : Fin k → Bool) :
    StrictMono fun x => splitBlocks T (Sum.inl x) := fun _ _ h =>
  List.pairwise_iff_get.1 ((List.pairwise_lt_finRange k).filter _) _ _ h

/-- The interleaving is increasing on the second part. -/
theorem strictMono_splitBlocks_inr (T : Fin k → Bool) :
    StrictMono fun y => splitBlocks T (Sum.inr y) := fun _ _ h =>
  List.pairwise_iff_get.1 ((List.pairwise_lt_finRange k).filter _) _ _ h

/-- The exponent of the sign that moves the part where `T` is true to the front. -/
def divisionExponent (T : Fin k → Bool) (u : Fin k → ℤ) : ℤ :=
  ∑ a, ∑ b, if a < b ∧ T a = false ∧ T b = true then u a * u b else 0

/-- This exponent counts the exchanges of the interleaving. -/
theorem divisionExponent_eq_crossExponent (T : Fin k → Bool) (u : Fin k → ℤ) :
    divisionExponent T u =
      crossExponent (splitBlocks T) (fun x => u (splitBlocks T (Sum.inl x)))
        fun y => u (splitBlocks T (Sum.inr y)) := by
  have hl : ∀ x, T (splitBlocks T (Sum.inl x)) = true := fun x => by
    show T ((leftIndices T).get x) = true
    simpa [leftIndices] using List.get_mem (leftIndices T) x
  have hr : ∀ y, T (splitBlocks T (Sum.inr y)) = false := fun y => by
    show T ((rightIndices T).get y) = false
    simpa [rightIndices] using List.get_mem (rightIndices T) y
  rw [divisionExponent, ← (splitBlocks T).sum_comp]
  simp only [Fintype.sum_sum_type, ← (splitBlocks T).sum_comp fun b =>
    if _ < b ∧ _ ∧ T b = true then _ * u b else 0, hl, hr]
  simp only [Bool.true_eq_false, Bool.false_eq_true, and_false, and_true, if_false,
    Finset.sum_const_zero,
    zero_add, add_zero, crossExponent]
  rw [Finset.sum_comm]
  simp only [mul_comm]

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R]

/-- **A product as a sum over the divisions of the entries.** -/
theorem mul_ofFn (f g : List W.Point → R) (v : Fin k → W.Point) :
    mul f g (List.ofFn v) = ∑ T : Fin k → Bool,
      (((divisionExponent T fun a => W.degree (v a).1).negOnePow : ℤˣ) : ℤ) *
        (f ((leftIndices T).map v) * g ((rightIndices T).map v)) := by
  induction k generalizing f g with
  | zero => simp [leftIndices, rightIndices, divisionExponent]
  | succ k ih =>
    have hdeg : ∀ T : Fin k → Bool, W.listDegree (((List.finRange k).filter T).map fun a => v a.succ) =
        ∑ b, if T b = true then W.degree (v b.succ).1 else 0 := by
      intro T
      simp only [GradedSpace.listDegree, List.map_map, Function.comp_def]
      rw [← List.sum_toFinset _ ((List.nodup_finRange k).filter _), List.toFinset_filter,
        List.toFinset_finRange, Finset.sum_filter]
    rw [List.ofFn_succ, mul_cons, ih, ih, ← (Fin.consEquiv fun _ => Bool).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun T _ => ?_) (Finset.sum_congr rfl fun T _ => ?_)
    · simp [divisionExponent, Fin.sum_univ_succ, leftIndices, rightIndices, List.finRange_succ,
        List.filter_map, Function.comp_def, insertion]
    · simp [divisionExponent, Fin.sum_univ_succ, leftIndices, rightIndices, List.finRange_succ,
        List.filter_map, Function.comp_def, insertion, twist, koszulSign, hdeg,
        Int.negOnePow_add, Finset.mul_sum]
      ring_nf

end Divisions

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N}

/-- The differential of the fields, as a linear vector field. -/
def differentialMap (hA : IsClopen aPart) :
    GradedMap (boundarySpace n N ι aPart) (boundarySpace n N ι aPart) (-1) where
  components
    | Sum.inl r => r.2.2.elim
    | Sum.inr (inA, I, q) => [⟨Sum.inr (inA, I, q + 1),
        signedDerivativeLinear (s := bif inA then aPart else aPartᶜ)
          (by cases inA
              exacts [hA.compl.isClosed, hA.isClosed])
          (compositeDegree n inA I.1.length - q) q⟩]
  degree_eq
    | Sum.inl r, _, _ => r.2.2.elim
    | Sum.inr (inA, I, q), _, h => by
      obtain rfl := List.mem_singleton.1 h
      show compositeDegree n inA I.1.length - ((q + 1 : ℕ) : ℤ) = _ - (q : ℤ) + -1
      push_cast
      ring

/-- The derivation of the fields is that of this linear field. -/
theorem fieldDerivation_eq_derivation_differentialMap (hA : IsClopen aPart) {R : Type} [CommRing R]
    (F : List (boundarySpace n N ι aPart).Point → R) :
    fieldDerivation F = derivation (differentialMap hA) F := by
  suffices h : ∀ pre l, fieldDerivationAux F pre l = derivationAux (differentialMap hA) F pre l from
    funext fun l => h [] l
  intro pre l
  induction l generalizing pre with
  | nil => rfl
  | cons x l ih =>
    simp only [fieldDerivationAux, derivationAux, ih]
    rcases x with ⟨⟨_, _, r⟩ | ⟨inA, I, q⟩, α⟩
    · exact r.elim
    · rfl

variable [T2Space N] [CompactSpace N]

/-- The functional itself is regular on composite fields: orders bounded below, each a regular
functional of the fields. -/
def IsRegularOnFields (oN : Manifold.Orientation (𝓡 n) N)
    (F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ) : Prop :=
  ∀ (k : ℕ) (c : Fin k → WordKind ι), ∃ e₀ : ℤ, ∀ e : ℤ,
    (e < e₀ → ∀ q β, orderCoefficient F [] c e q β = 0) ∧
      IsLogSum oN c (orderCoefficient F [] c e)

variable {oN : Manifold.Orientation (𝓡 n) N}
  {F G : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}

/-- A state is regular on fields, and so is its derivative. -/
theorem isLogRegular_iff :
    IsLogRegular oN F ↔ IsRegularOnFields oN F ∧ IsRegularOnFields oN (fieldDerivation F) := by
  constructor
  · intro h
    constructor
    all_goals
      intro k c
      obtain ⟨e₀, he⟩ := h [] k c
      exact ⟨e₀, fun e => ⟨fun hlt q β => by simp [(he e).1 hlt q β],
        by first | exact (he e).2.1 | exact (he e).2.2⟩⟩
  · rintro ⟨h₁, h₂⟩ r k c
    rcases r with _ | ⟨x, r⟩
    · obtain ⟨a, ha⟩ := h₁ k c
      obtain ⟨b, hb⟩ := h₂ k c
      exact ⟨min a b, fun e => ⟨fun hlt q β => ⟨(ha e).1 (hlt.trans_le (min_le_left a b)) q β,
        (hb e).1 (hlt.trans_le (min_le_right a b)) q β⟩, (ha e).2, (hb e).2⟩⟩
    · exact x.1.2.2.elim

/-- Sums are regular on fields. -/
theorem IsRegularOnFields.add (hF : IsRegularOnFields oN F) (hG : IsRegularOnFields oN G) :
    IsRegularOnFields oN (F + G) := by
  intro k c
  obtain ⟨a, ha⟩ := hF k c
  obtain ⟨b, hb⟩ := hG k c
  refine ⟨min a b, fun e => ⟨fun hlt q β => ?_, (ha e).2.add (hb e).2⟩⟩
  show (F _ + G _).coeff e = 0
  have h₁ := (ha e).1 (hlt.trans_le (min_le_left a b)) q β
  have h₂ := (hb e).1 (hlt.trans_le (min_le_right a b)) q β
  simp only [orderCoefficient] at h₁ h₂
  rw [HahnSeries.coeff_add, h₁, h₂, add_zero]

/-- The twist by an integer keeps regularity on fields. -/
theorem IsRegularOnFields.twist (hF : IsRegularOnFields oN F) :
    IsRegularOnFields oN (_root_.BVBFV.twist (-1) F) := by
  intro k c
  obtain ⟨a, ha⟩ := hF k c
  have h : ∀ e, orderCoefficient (_root_.BVBFV.twist (-1) F) [] c e = fun q β =>
      (((∑ i, (compositeDegree n (c i).1 (c i).2.1.length - (q i : ℤ))).negOnePow : ℤˣ) : ℤ) *
        orderCoefficient F [] c e q β := by
    intro e
    funext q β
    simp only [orderCoefficient, _root_.BVBFV.twist, koszulSign, neg_one_mul, Int.negOnePow_neg]
    rw [← zsmul_eq_mul, HahnSeries.coeff_smul, zsmul_eq_mul]
    congr 4
    simp only [GradedSpace.listDegree, variableList, List.map_nil, List.nil_append, List.map_ofFn,
      List.sum_ofFn]
    rfl
  refine ⟨a, fun e => ⟨fun hlt q β => ?_, ?_⟩⟩
  · rw [h]
    simp [(ha e).1 hlt q β]
  · rw [h]
    exact isLogSum_twist (ha e).2

/-- **Products are regular on fields.** -/
theorem IsRegularOnFields.mul (hn : 1 ≤ n) (hF : IsRegularOnFields oN F)
    (hG : IsRegularOnFields oN G) : IsRegularOnFields oN (_root_.BVBFV.mul F G) := by
  classical
  intro k c
  choose a ha using fun T : Fin k → Bool => hF _ fun x => c (splitBlocks T (Sum.inl x))
  choose b hb using fun T : Fin k → Bool => hG _ fun y => c (splitBlocks T (Sum.inr y))
  let e₀ : ℤ := Finset.univ.inf' ⟨fun _ => true, Finset.mem_univ _⟩ fun T => a T + b T
  have key : ∀ e q β, orderCoefficient (_root_.BVBFV.mul F G) [] c e q β =
      ∑ T : Fin k → Bool, ∑ i ∈ Finset.Icc (a T) (e - b T),
        ((((crossExponent (splitBlocks T)
            (fun x => compositeDegree n (c (splitBlocks T (Sum.inl x))).1
              (c (splitBlocks T (Sum.inl x))).2.1.length - (q (splitBlocks T (Sum.inl x)) : ℤ))
            fun y => compositeDegree n (c (splitBlocks T (Sum.inr y))).1
              (c (splitBlocks T (Sum.inr y))).2.1.length -
                (q (splitBlocks T (Sum.inr y)) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) *
          (orderCoefficient F [] (fun x => c (splitBlocks T (Sum.inl x))) i
              (fun x => q (splitBlocks T (Sum.inl x))) (fun x => β (splitBlocks T (Sum.inl x))) *
            orderCoefficient G [] (fun y => c (splitBlocks T (Sum.inr y))) (e - i)
              (fun y => q (splitBlocks T (Sum.inr y))) fun y => β (splitBlocks T (Sum.inr y))) := by
    intro e q β
    have hmap : ∀ (L : List (Fin k)) (v : Fin k → (boundarySpace n N ι aPart).Point),
        L.map v = List.ofFn fun i => v (L.get i) := fun L v => by
      conv_lhs => rw [← List.ofFn_get L]
      rw [List.map_ofFn]
      rfl
    simp only [orderCoefficient, variableList, List.map_nil, List.nil_append, mul_ofFn,
      HahnSeries.coeff_sum, divisionExponent_eq_crossExponent, hmap]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← zsmul_eq_mul, HahnSeries.coeff_smul, zsmul_eq_mul]
    refine Eq.trans (congrArg (_ * ·) (coeff_mul_eq_sum_Icc
      (fun i hi => (ha T i).1 hi (fun x => q (splitBlocks T (Sum.inl x)))
        fun x => β (splitBlocks T (Sum.inl x)))
      (fun i hi => (hb T i).1 hi (fun y => q (splitBlocks T (Sum.inr y)))
        fun y => β (splitBlocks T (Sum.inr y))) e)) ?_
    rw [Finset.mul_sum]
    rfl
  refine ⟨e₀, fun e => ⟨fun hlt q β => ?_, ?_⟩⟩
  · rw [key]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [Finset.Icc_eq_empty, Finset.sum_empty]
    have := Finset.inf'_le (fun T => a T + b T) (Finset.mem_univ T)
    simp only [e₀] at hlt
    omega
  · rw [show orderCoefficient (_root_.BVBFV.mul F G) [] c e = _ from
      funext fun q => funext fun β => key e q β]
    exact isLogSum_finsetSum _ fun T _ => isLogSum_finsetSum _ fun i _ =>
      isLogSum_block_mul hn (splitBlocks T) (strictMono_splitBlocks_inl T)
        (strictMono_splitBlocks_inr T) c (ha T i).2 (hb T (e - i)).2

end QuantisationTheory.BVBFV

end
