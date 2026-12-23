/-
The field of a change of representatives on a complex with a differential.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Pairs
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.ComplexForms

/-!
# The field of a change of representatives

With a differential on the complex the change of the representatives made by test forms has two
parts: the differentials of the test forms aimed at a coordinate and the test forms aimed at its
images under the differential.  Together they are the composites of the field of the primitives
with the differential in the two orders.

## Main definitions

* `QuantisationTheory.BVBFV.flowField`: the sum of the two composites.
* `QuantisationTheory.BVBFV.flowMove`: the change of coordinates at a parameter.
* `QuantisationTheory.BVBFV.flowFormA`, `QuantisationTheory.BVBFV.flowFormB`: the values of the
  changes of the representatives.

## Main results

* `QuantisationTheory.BVBFV.sum_wedgeValue_flowField_true`, `sum_wedgeValue_flowField_false`: the
  forms of the images add up to the change.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  (target : T → W.Res)
  (htarget : ∀ t, cond (inA t) (n + 1 - W.deg (target t)) (W.deg (target t)) = p t + 1)
  {ι : Type}

/-- The two composites of the field of the primitives with the differential. -/
def flowField (ι : Type) :
    GradedMap ((withTests W inA hp β).variables ι) ((withTests W inA hp β).variables ι) 0 where
  components i :=
    (composeField (primitiveField W (β := β) (hp := hp) target htarget ι)
        (testsDifferential W inA hp β ι)).components i ++
      (composeField (testsDifferential W inA hp β ι)
        (primitiveField W (β := β) (hp := hp) target htarget ι)).components i
  degree_eq i e he := by
    rcases List.mem_append.1 he with he | he
    · simpa using (composeField (primitiveField W (β := β) (hp := hp) target htarget ι)
        (testsDifferential W inA hp β ι)).degree_eq i e he
    · simpa using (composeField (testsDifferential W inA hp β ι)
        (primitiveField W (β := β) (hp := hp) target htarget ι)).degree_eq i e he

/-- Its images. -/
theorem apply_flowField (x : ((withTests W inA hp β).variables ι).Point) :
    (flowField W (β := β) (hp := hp) target htarget ι).apply x =
      (composeField (primitiveField W (β := β) (hp := hp) target htarget ι)
          (testsDifferential W inA hp β ι)).apply x ++
        (composeField (testsDifferential W inA hp β ι)
          (primitiveField W (β := β) (hp := hp) target htarget ι)).apply x :=
  List.map_append

/-- The derivation by it is the sum of the derivations by the composites. -/
theorem derivation_flowField {f : List ((withTests W inA hp β).variables ι).Point → StateRing}
    (l : List ((withTests W inA hp β).variables ι).Point) :
    derivation (flowField W (β := β) (hp := hp) target htarget ι) f l =
      derivation (composeField (primitiveField W (β := β) (hp := hp) target htarget ι)
          (testsDifferential W inA hp β ι)) f l +
        derivation (composeField (testsDifferential W inA hp β ι)
          (primitiveField W (β := β) (hp := hp) target htarget ι)) f l := by
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    simp only [derivation_cons, apply_flowField, List.map_append, List.sum_append, ih]
    have h₁ : ∀ d, koszulSign StateRing (1 + -1 : ℤ) d = koszulSign StateRing 0 d := fun d => rfl
    have h₂ : ∀ d, koszulSign StateRing (-1 + 1 : ℤ) d = koszulSign StateRing 0 d := fun d => rfl
    rw [h₁, h₂]
    ring

/-- A coordinate of the space goes to itself and the scaled images of its field. -/
def flowMove (s : ℝ) :
    GradedMap (W.gaugeData.variables ι) ((withTests W inA hp β).variables ι) 0 where
  components
    | Sum.inl (b, j, r) =>
        ⟨Sum.inl (b, j, Sum.inl r), show ℝ →ₗ[ℝ] ℝ from LinearMap.id⟩ ::
          ((flowField W (β := β) (hp := hp) target htarget ι).components
            (Sum.inl (b, j, Sum.inl r))).map fun e => ⟨e.1, s • e.2⟩
    | Sum.inr c =>
        [⟨Sum.inr c, show sideForms n P.N (bif c.1 then P.aPart else P.aPartᶜ) c.2.2 →ₗ[ℝ]
          sideForms n P.N (bif c.1 then P.aPart else P.aPartᶜ) c.2.2 from LinearMap.id⟩]
  degree_eq := by
    rintro (⟨b, j, r⟩ | c) e he
    · rcases List.mem_cons.1 he with rfl | he
      · exact (add_zero _).symm
      · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        exact (flowField W (β := β) (hp := hp) target htarget ι).degree_eq _ e' he'
    · obtain rfl := List.mem_singleton.1 he
      exact (add_zero _).symm

/-- Its images are the coordinate and the scaled images under the field. -/
theorem apply_flowMove (s : ℝ) (x : (W.gaugeData.variables ι).Point) :
    (flowMove W (β := β) (hp := hp) target htarget s).apply x =
      includeResidual W inA hp β x ::
        ((flowField W (β := β) (hp := hp) target htarget ι).apply
          (includeResidual W inA hp β x)).map
          fun y => (⟨y.1, s • y.2⟩ : ((withTests W inA hp β).variables ι).Point) := by
  rcases x with ⟨⟨b, j, r⟩ | c, v⟩
  · simp only [GradedMap.apply, flowMove, List.map_cons, List.map_map]
    rfl
  · refine Eq.trans ?_ (congrArg (fun ys => _ :: List.map _ ys) (apply_flowField ..)).symm
    rw [apply_composeField, apply_composeField]
    rfl

open Classical in
/-- The value of the change of a representative of the `A`-fields. -/
def flowFormA (r : W.Res) (x : P.M) (w : Fin (W.deg r) → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (∑ t ∈ Finset.univ.filter fun t => target t = r ∧ true = !inA t,
      wedgeValue [⟨_, (withTests W inA hp β).chi (Sum.inr (t, true)) x⟩] w) +
    ∑ q, W.differential r q * ∑ t ∈ Finset.univ.filter fun t => target t = q ∧ true = !inA t,
      wedgeValue [⟨_, (withTests W inA hp β).chi (Sum.inr (t, false)) x⟩] w

open Classical in
/-- The value of the change of a representative of the `B`-fields. -/
def flowFormB (r : W.Res) (x : P.M)
    (w : Fin (n + 1 - W.deg r) → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (∑ t ∈ Finset.univ.filter fun t => target t = r ∧ false = !inA t,
      wedgeValue [⟨_, (withTests W inA hp β).chiDual (Sum.inr (t, true)) x⟩] w) +
    ∑ q, (-1) ^ (n + 1 + W.deg q) * W.differential q r *
      ∑ t ∈ Finset.univ.filter fun t => target t = q ∧ false = !inA t,
        wedgeValue [⟨_, (withTests W inA hp β).chiDual (Sum.inr (t, false)) x⟩] w

variable (η : P.PairForm n)
  (χ : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ)
  (χd : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ)

open Classical in
/-- **The images of an `A`-coordinate add up to the change of its representative.** -/
theorem sum_wedgeValue_flowField_true (j : ι) (r : W.Res) (v : ℝ) (x : P.M)
    (w : Fin (W.deg r) → EuclideanSpace ℝ (Fin (n + 1))) :
    (((flowField W (β := β) (hp := hp) target htarget ι).apply
        ⟨Sum.inl (true, j, Sum.inl r), v⟩).map fun y => wedgeValue
          [residualForm (G := complexTests W inA hp β η χ χd) (l := [y]) 0 x] w).sum =
      v * flowFormA W (β := β) (inA := inA) (hp := hp) target r x w := by
  have hw : ∀ (te : T × Bool) (c : ℝ), wedgeValue [residualForm
      (G := complexTests W inA hp β η χ χd)
      (l := [⟨Sum.inl (true, j, Sum.inr te), c⟩]) 0 x] w =
      c * wedgeValue [⟨_, (withTests W inA hp β).chi (Sum.inr te) x⟩] w :=
    fun te c => wedgeValue_smul [] [] c _ w
  rw [apply_flowField, List.map_append, List.sum_append, flowFormA, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [apply_composeField_primitiveField, List.map_map, Finset.mul_sum]
    simp only [Finset.sum_map_toList, Function.comp_def, hw]
  · have hres : (residualDifferential W ι).apply ⟨Sum.inl (true, j, r), v⟩ =
        (Finset.univ.filter fun q : W.Res => W.deg q = W.deg r + 1).toList.map fun q =>
          (⟨Sum.inl (true, j, q),
            ((((1 - (W.deg r : ℤ)).negOnePow : ℤ) : ℝ) * W.differential r q * v : ℝ)⟩ :
            (W.gaugeData.variables ι).Point) := List.map_map ..
    rw [apply_composeField, apply_testsDifferential_inl, hres, List.map_map, List.flatMap_map]
    simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
      Function.comp_def, Finset.sum_map_toList]
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun q hq => ?_).trans (Finset.sum_filter_of_ne fun q _ hne => ?_)
    · have hdeg : W.deg q = W.deg r + 1 := (Finset.mem_filter.1 hq).2
      have happ := apply_primitiveField_inl W (β := β) (hp := hp) target htarget true j q
        ((((1 - (W.deg r : ℤ)).negOnePow : ℤ) : ℝ) * W.differential r q * v)
      refine (congrArg (fun ys => (List.map _ ys).sum) happ).trans ?_
      simp only [List.map_map, Finset.sum_map_toList, Function.comp_def, hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨rfl, hb⟩ := (Finset.mem_filter.1 ht).2
      have := htarget t
      have hsign : ((((1 - (probeDegree n p inA (t, false) : ℤ))).negOnePow : ℤ) : ℝ) *
          (((1 - (W.deg r : ℤ)).negOnePow : ℤ) : ℝ) = 1 := by
        have hA : inA t = false := by simpa using hb
        rw [show probeDegree n p inA (t, false) = W.deg r by
            simp [probeDegree, hA] at this ⊢; omega,
          ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]
        simp
      show ((((1 - (probeDegree n p inA (t, false) : ℤ))).negOnePow : ℤ) : ℝ) *
        ((((1 - (W.deg r : ℤ)).negOnePow : ℤ) : ℝ) * W.differential r (target t) * v) * _ = _
      linear_combination (W.differential r (target t) * v *
        wedgeValue [⟨_, (withTests W inA hp β).chi (Sum.inr (t, false)) x⟩] w) * hsign
    · by_contra h
      exact hne (by simp [W.differential_eq_zero r q h])

open Classical in
/-- **The images of a `B`-coordinate add up to the change of its representative.** -/
theorem sum_wedgeValue_flowField_false (j : ι) (r : W.Res) (v : ℝ) (x : P.M)
    (w : Fin (n + 1 - W.deg r) → EuclideanSpace ℝ (Fin (n + 1))) :
    (((flowField W (β := β) (hp := hp) target htarget ι).apply
        ⟨Sum.inl (false, j, Sum.inl r), v⟩).map fun y => wedgeValue
          [residualForm (G := complexTests W inA hp β η χ χd) (l := [y]) 0 x] w).sum =
      v * flowFormB W (β := β) (inA := inA) (hp := hp) target r x w := by
  have hw : ∀ (te : T × Bool) (c : ℝ), wedgeValue [residualForm
      (G := complexTests W inA hp β η χ χd)
      (l := [⟨Sum.inl (false, j, Sum.inr te), c⟩]) 0 x] w =
      c * wedgeValue [⟨_, (withTests W inA hp β).chiDual (Sum.inr te) x⟩] w :=
    fun te c => wedgeValue_smul [] [] c _ w
  rw [apply_flowField, List.map_append, List.sum_append, flowFormB, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [apply_composeField_primitiveField, List.map_map, Finset.mul_sum]
    simp only [Finset.sum_map_toList, Function.comp_def, hw]
  · have hres : (residualDifferential W ι).apply ⟨Sum.inl (false, j, r), v⟩ =
        (Finset.univ.filter fun q : W.Res => W.deg q + 1 = W.deg r).toList.map fun q =>
          (⟨Sum.inl (false, j, q), (((((W.deg r : ℤ) - 2).negOnePow : ℤ) : ℝ) *
            ((-1) ^ (n + 1 + W.deg q) * W.differential q r) * v : ℝ)⟩ :
            (W.gaugeData.variables ι).Point) := List.map_map ..
    rw [apply_composeField, apply_testsDifferential_inl, hres, List.map_map, List.flatMap_map]
    simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
      Function.comp_def, Finset.sum_map_toList]
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun q hq => ?_).trans (Finset.sum_filter_of_ne fun q _ hne => ?_)
    · have hdeg : W.deg q + 1 = W.deg r := (Finset.mem_filter.1 hq).2
      have happ := apply_primitiveField_inl W (β := β) (hp := hp) target htarget false j q
        (((((W.deg r : ℤ) - 2).negOnePow : ℤ) : ℝ) *
          ((-1) ^ (n + 1 + W.deg q) * W.differential q r) * v)
      refine (congrArg (fun ys => (List.map _ ys).sum) happ).trans ?_
      simp only [List.map_map, Finset.sum_map_toList, Function.comp_def, hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨rfl, hb⟩ := (Finset.mem_filter.1 ht).2
      have := htarget t
      have := hp t
      have hsign : (((((probeDegree n p inA (t, false) : ℤ) - 2)).negOnePow : ℤ) : ℝ) *
          ((((W.deg r : ℤ) - 2).negOnePow : ℤ) : ℝ) = 1 := by
        have hA : inA t = true := by simpa using hb
        rw [show probeDegree n p inA (t, false) = W.deg r by simp [probeDegree, hA] at *; omega,
          ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]
        simp
      show (((((probeDegree n p inA (t, false) : ℤ) - 2)).negOnePow : ℤ) : ℝ) *
        (((((W.deg r : ℤ) - 2).negOnePow : ℤ) : ℝ) *
          ((-1) ^ (n + 1 + W.deg (target t)) * W.differential (target t) r) * v) * _ = _
      linear_combination ((-1) ^ (n + 1 + W.deg (target t)) * W.differential (target t) r * v *
        wedgeValue [⟨_, (withTests W inA hp β).chiDual (Sum.inr (t, false)) x⟩] w) * hsign
    · by_contra h
      exact hne (by simp [W.differential_eq_zero q r fun e => h e.symm])

end QuantisationTheory.BVBFV

end
