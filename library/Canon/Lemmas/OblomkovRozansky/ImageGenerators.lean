/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingSections
import Canon.Lemmas.OblomkovRozansky.EquationPresentations
import Canon.Lemmas.OblomkovRozansky.ImageFamily
import Canon.Lemmas.OblomkovRozansky.PairLoci

/-!
# Equations of a fibre product that are linear along the line

If equations present `Z` and the equation of a crossing presents the fibre product on the fibre
over `Z`, the functions vanishing on the fibre product are combinations of these equations on the
points with `u'` parabolic and `Y₂ = 0`. Along the line of the fibre the equation of the crossing
is linear, and so is every equation of `Z` that is linear in one column of `u` or in one row of
`u⁻¹`.

## Main results

* `OblomkovRozansky.exists_lineEquation_of_column`, `OblomkovRozansky.exists_lineEquation_of_row`.
* `OblomkovRozansky.exists_lineGenerators`.
* `OblomkovRozansky.exists_lineEquation_crossingRow`,
  `OblomkovRozansky.exists_lineEquation_ascendingPairRow`,
  `OblomkovRozansky.exists_lineEquation_descendingPairRow`: the equations of the images of one and
  of two crossings.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n : ℕ} (j : Fin (n - 1))

/-- `proj12` of a point of a chart has the frames `g₁` and `g₂ m⁻¹`. -/
theorem proj12_chartPoint (c : Fin 2) (w : (configurationSpace n 2).Point) (x : ℂ) :
    transition ((proj12 n).toFun (chartPoint j c w x)) =
        transition w * ((chartMatrix j c x)⁻¹).val ∧
      transitionInv ((proj12 n).toFun (chartPoint j c w x)) =
        (chartMatrix j c x).val * transitionInv w := by
  constructor
  · show ((w.g 0)⁻¹ * (w.g 1 * (chartMatrix j c x)⁻¹)).val = _
    simp [transition, Matrix.mul_assoc]
  · show (((w.g 0)⁻¹ * (w.g 1 * (chartMatrix j c x)⁻¹))⁻¹).val = _
    simp [transitionInv, mul_assoc]

/-- The first representative acts on rows by a transvection. -/
theorem chartMatrix_zero_mul_apply (x : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (p k : Fin n) :
    ((chartMatrix j 0 x).val * M) p k =
      M p k + if p = rightStrand j then x * M (leftStrand j) k else 0 := by
  rw [chartMatrix, if_pos rfl]
  show (transvection (rightStrand j) (leftStrand j) x * M) p k = _
  by_cases hp : p = rightStrand j
  · subst hp
    simp
  · simp [hp]

/-- The second representative at `0` puts the row `i` in the place of the row `i + 1`. -/
theorem chartMatrix_one_zero_mul_apply (M : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    ((chartMatrix j 1 0).val * M) (rightStrand j) k = M (leftStrand j) k := by
  have hne := (leftStrand_lt_rightStrand j).ne
  rw [chartMatrix, if_neg one_ne_zero]
  simp only [Units.val_mul]
  show ((transvection (leftStrand j) (rightStrand j) (-1) *
    transvection (rightStrand j) (leftStrand j) 1 *
    transvection (leftStrand j) (rightStrand j) (-1) *
    transvection (leftStrand j) (rightStrand j) 0 : Matrix (Fin n) (Fin n) ℂ) * M)
      (rightStrand j) k = _
  simp [Matrix.mul_assoc, hne.symm]

/-- An equation that is linear in a column of `u` is linear along the line. -/
theorem exists_lineEquation_of_column {row : (configurationSpace n 2).Point → ℂ} (q : Fin n)
    (a : Fin n → (configurationSpace n 2).leftInvariants)
    (hrow : ∀ w, row w = ∑ k, (a k).1 w * transition w k q)
    (ha : ∀ k, ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g 0 = w'.g 0 →
      (a k).1 w = (a k).1 w') :
    ∃ α β : (configurationSpace n 2).leftInvariants,
      (∀ w x, row ((proj12 n).toFun (chartPoint j 0 w x)) = α.1 w + x * β.1 w) ∧
        ∀ w, row ((proj12 n).toFun (chartPoint j 1 w 0)) = 0 → β.1 w = 0 := by
  have hne := (leftStrand_lt_rightStrand j).ne
  let u : Fin n → Fin n → (configurationSpace n 2).leftInvariants :=
    fun k l => ⟨_, transition_mem k l⟩
  have hval : ∀ c w x, row ((proj12 n).toFun (chartPoint j c w x)) =
      ∑ k, (a k).1 w * (transition w * ((chartMatrix j c x)⁻¹).val) k q := fun c w x => by
    rw [hrow, (proj12_chartPoint j c w x).1]
    exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (ha k rfl rfl)
  refine ⟨∑ k, a k * u k q, if q = leftStrand j then -∑ k, a k * u k (rightStrand j) else 0,
    fun w x => ?_, fun w h => ?_⟩
  · rw [hval]
    by_cases hq : q = leftStrand j
    · subst hq
      simp only [mul_chartMatrix_inv_apply, if_neg hne]
      simp [u, mul_add, Finset.sum_add_distrib, Finset.mul_sum, sub_eq_add_neg, mul_left_comm]
    · have e : ∀ k, (transition w * ((chartMatrix j 0 x)⁻¹).val) k q = transition w k q :=
          fun k => by
        rw [mul_chartMatrix_inv_apply]
        by_cases hr : q = rightStrand j <;> simp [hr, hq]
      simp only [e]
      simp [hq, u]
  · by_cases hq : q = leftStrand j
    · subst hq
      rw [hval] at h
      simp only [mul_chartMatrix_inv_apply, if_neg hne] at h
      simpa [u] using h
    · simp [hq]

/-- An equation that is linear in a row of `u⁻¹` is linear along the line. -/
theorem exists_lineEquation_of_row {row : (configurationSpace n 2).Point → ℂ} (p : Fin n)
    (a : Fin n → (configurationSpace n 2).leftInvariants)
    (hrow : ∀ w, row w = ∑ k, (a k).1 w * transitionInv w p k)
    (ha : ∀ k, ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g 0 = w'.g 0 →
      (a k).1 w = (a k).1 w') :
    ∃ α β : (configurationSpace n 2).leftInvariants,
      (∀ w x, row ((proj12 n).toFun (chartPoint j 0 w x)) = α.1 w + x * β.1 w) ∧
        ∀ w, row ((proj12 n).toFun (chartPoint j 1 w 0)) = 0 → β.1 w = 0 := by
  let v : Fin n → Fin n → (configurationSpace n 2).leftInvariants :=
    fun k l => ⟨_, transitionInv_mem k l⟩
  have hval : ∀ c w x, row ((proj12 n).toFun (chartPoint j c w x)) =
      ∑ k, (a k).1 w * ((chartMatrix j c x).val * transitionInv w) p k := fun c w x => by
    rw [hrow, (proj12_chartPoint j c w x).2]
    exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (ha k rfl rfl)
  refine ⟨∑ k, a k * v p k, if p = rightStrand j then ∑ k, a k * v (leftStrand j) k else 0,
    fun w x => ?_, fun w h => ?_⟩
  · rw [hval]
    by_cases hp : p = rightStrand j <;>
      simp [chartMatrix_zero_mul_apply, hp, v, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        mul_left_comm]
  · by_cases hp : p = rightStrand j
    · subst hp
      rw [hval] at h
      simpa [chartMatrix_one_zero_mul_apply, v] using h
    · simp [hp]

variable {j} {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}

/-- The equation of the crossing along the line. -/
theorem fibreEquation_chartPoint_zero (w : (configurationSpace n 2).Point) (x : ℂ) :
    (fibreEquation j).1 (chartPoint j 0 w x) =
      (middleDiff j).1 w + x * (-middleUpper j).1 w := by
  have hne := (leftStrand_lt_rightStrand j).ne
  have e₁ : transition ((proj23 n).toFun (chartPoint j 0 w x)) = (chartMatrix j 0 x).val :=
    rightTransition_chartPoint j 0 w x
  have e₂ : framedX ((proj23 n).toFun (chartPoint j 0 w x)) = (chartMatrix j 0 x).val *
      (((w.g 1)⁻¹).val * w.X * (w.g 1).val) * ((chartMatrix j 0 x)⁻¹).val := by
    show (((w.g 1 * (chartMatrix j 0 x)⁻¹)⁻¹)).val * w.X * (w.g 1 * (chartMatrix j 0 x)⁻¹).val = _
    simp [Matrix.mul_assoc]
  have hM : ∀ k l, (middleEntry k l).1 w = (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l :=
    fun k l => by
      show (framePoint 1 w).X k l = _
      rw [framePoint_X]
  have hm : (chartMatrix j 0 x).val (leftStrand j) (leftStrand j) = 1 ∧
      (chartMatrix j 0 x).val (rightStrand j) (leftStrand j) = x := by
    simp [chartMatrix, transvectionUnit, transvection, hne.symm]
  show crossingRow j (crossingRoot j) _ = _
  simp only [crossingRow, e₁, e₂, hm.1, hm.2, mul_chartMatrix_inv_apply,
    chartMatrix_zero_mul_apply, middleDiff, middleUpper, AddSubgroupClass.coe_sub,
    NegMemClass.coe_neg, Pi.sub_apply, Pi.neg_apply, hM, hne, hne.symm, if_false, if_true]
  simp only [cons_val_zero]
  ring

/-- At the end of the line the coefficient of the equation vanishes with the entries below the
diagonal of `X` in the middle frame. -/
theorem middleUpper_eq_zero
    (hX₁ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0)
    {w : (configurationSpace n 2).Point} (h : chartPoint j 1 w 0 ∈ equationLocus Z j) :
    (middleUpper j).1 w = 0 := by
  have hne := (leftStrand_lt_rightStrand j).ne
  have h0 := hX₁ _ h.1.1 _ _ (leftStrand_lt_rightStrand j)
  change ((((w.g 1 * (chartMatrix j 1 0)⁻¹)⁻¹)).val * w.X *
    (w.g 1 * (chartMatrix j 1 0)⁻¹).val) (rightStrand j) (leftStrand j) = 0 at h0
  rw [show (((w.g 1 * (chartMatrix j 1 0)⁻¹)⁻¹)).val * w.X * (w.g 1 * (chartMatrix j 1 0)⁻¹).val =
    (chartMatrix j 1 0).val * (((w.g 1)⁻¹).val * w.X * (w.g 1).val) *
      ((chartMatrix j 1 0)⁻¹).val by simp [Matrix.mul_assoc], mul_chartMatrix_inv_apply] at h0
  simp [hne, chartMatrix_one_zero_mul_apply] at h0
  show (framePoint 1 w).X _ _ = 0
  rw [framePoint_X]
  simpa [Matrix.mul_assoc] using h0

variable {ι : Type} [Fintype ι] [LinearOrder ι] {row : ι → (configurationSpace n 2).leftInvariants}

/-- **The functions vanishing on the fibre product are generated by equations linear along the
line.** -/
theorem exists_lineGenerators
    (hP : IsRelativePresentation (configurationSpace n 2) ⊤ Z row)
    (hrowY : ∀ a, ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g →
      (row a).1 w = (row a).1 w')
    (hZY : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g → w ∈ Z → w' ∈ Z)
    (hX₁ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0)
    (hPe : IsRelativePresentation (configurationSpace n 3) (fibreLocus Z j) (equationLocus Z j)
      fun _ : Fin 1 => fibreEquation j)
    (hline : ∀ a, ∃ α β : (configurationSpace n 2).leftInvariants,
      (∀ w x, (row a).1 ((proj12 n).toFun (chartPoint j 0 w x)) = α.1 w + x * β.1 w) ∧
        ∀ w, (row a).1 ((proj12 n).toFun (chartPoint j 1 w 0)) = 0 → β.1 w = 0) :
    ∃ (g : Option ι → (configurationSpace n 3).Point → ℂ)
      (α β : Option ι → (configurationSpace n 2).leftInvariants),
      (∀ G ∈ (configurationSpace n 3).leftInvariants, (∀ z ∈ equationLocus Z j, G z = 0) →
        ∃ co : Option ι → (configurationSpace n 3).leftInvariants,
          ∀ z ∈ fibreAmbient j, G z = ∑ i, (co i).1 z * g i z) ∧
      (∀ i, ∀ z ∈ equationLocus Z j, g i z = 0) ∧
      (∀ i w x, g i (chartPoint j 0 w x) = (α i).1 w + x * (β i).1 w) ∧
      ∀ i w y, chartPoint j 1 w y ∈ equationLocus Z j → (β i).1 w + y * (α i).1 w = 0 := by
  choose α₀ β₀ hlin₀ hend₀ using hline
  let g : Option ι → (configurationSpace n 3).Point → ℂ := fun i => i.elim (fibreEquation j).1
    fun a z => (row a).1 ((proj12 n).toFun z)
  let α : Option ι → (configurationSpace n 2).leftInvariants := fun i => i.elim (middleDiff j) α₀
  let β : Option ι → (configurationSpace n 2).leftInvariants :=
    fun i => i.elim (-middleUpper j) β₀
  have hzero : ∀ i, ∀ z ∈ equationLocus Z j, g i z = 0 := by
    rintro (_ | a) z hz
    · exact ((mem_equationLocus hX₁).1 hz).2
    · exact hP.vanishes a _ hz.1.1
  have hlin : ∀ i w x, g i (chartPoint j 0 w x) = (α i).1 w + x * (β i).1 w := by
    rintro (_ | a) w x
    · exact fibreEquation_chartPoint_zero w x
    · exact hlin₀ a w x
  refine ⟨g, α, β, fun G hG hvan => ?_, hzero, hlin, fun i w y hy => ?_⟩
  · obtain ⟨y, hy, hyz⟩ := hPe.exact 0
      (fun A => if A = ∅ then ⟨G, hG⟩ else 0)
      (fun A hA => if_neg fun e => hA (by simp [e])) (fun _ z hz => by simpa using hvan z hz)
      (fun h => absurd rfl h)
    have hfib : ∀ z ∈ fibreLocus Z j, G z = (fibreEquation j).1 z * (y {0}).1 z := fun z hz => by
      refine Eq.trans (by simp) ((hyz z hz ∅ rfl).symm.trans ?_)
      simp [KoszulForms.contraction_apply, KoszulForms.insertSign]
    have hres : (fun z => G z - (fibreEquation j).1 z * (y {0}).1 z) ∈
        (configurationSpace n 3).leftInvariants :=
      sub_mem hG (mul_mem (fibreEquation j).2 (y {0}).2)
    obtain ⟨q, -, hqz⟩ := (isRelativePresentation_leftFactor (F := parabolicLocus j) hP hrowY hZY
      fun v v' hg _ hv k l h h' => by simpa [transition, hg] using hv k l h h').exact 0
      (fun A => if A = ∅ then ⟨_, (eraseMiddle n).comp_mem_leftInvariants hres⟩ else 0)
      (fun A hA => if_neg fun e => hA (by simp [e]))
      (fun _ z hz => by
        have h := hfib ((eraseMiddle n).toFun z) ⟨hZY (w := (proj12 n).toFun z) rfl rfl hz.1, hz.2,
          show Function.update (ConfigPoint.Y z) 1 0 1 = 0 from Function.update_self _ _ _⟩
        simp [h])
      (fun h => absurd rfl h)
    refine ⟨fun i => i.elim (y {0}) fun a => q {a}, fun z hz => ?_⟩
    have herase : (eraseMiddle n).toFun z = z := by
      refine ConfigPoint.ext rfl rfl (funext fun m => ?_)
      show Function.update (ConfigPoint.Y z) 1 0 m = _
      rw [← hz.2, Function.update_eq_self]
    have h := hqz z hz.1 ∅ rfl
    simp [KoszulForms.contraction_apply, KoszulForms.insertSign, herase] at h
    rw [Fintype.sum_option]
    simp only [g, Option.elim_none, Option.elim_some]
    have e : ∑ a, (q {a}).1 z * (row a).1 ((proj12 n).toFun z) =
        G z - (fibreEquation j).1 z * (y {0}).1 z :=
      Eq.trans (Finset.sum_congr rfl fun a _ => mul_comm _ _) h
    rw [e]
    ring
  · rcases eq_or_ne y 0 with rfl | hy0
    · rw [zero_mul, add_zero]
      rcases i with _ | a
      · show (-middleUpper j).1 w = 0
        simp [middleUpper_eq_zero hX₁ hy]
      · exact hend₀ a w (hzero (some a) _ hy)
    · have hF : equationLocus Z j ≤ fibreAmbient j := fun z hz => hz.1.2
      have hs := chartScalar_chartPoint (j := j) 1 w y
      rw [show (1 : Fin 2).rev = 0 from rfl] at hs
      have hmem := chartPoint_mem_of_mem hF hy (e := 0) (by rw [hs.2]; exact hy0)
      rw [proj13_chartPoint] at hmem
      have h := hzero i _ hmem
      rw [hlin, chartRatio, show (0 : Fin 2).rev = 1 from rfl, hs.1, hs.2, one_div] at h
      field_simp at h
      linear_combination h

section Rows

variable {i k : Fin (n - 1)}

/-- The equations of the unit are linear along the line. -/
theorem exists_lineEquation_unitRow (a : Root n 2) :
    ∃ α β : (configurationSpace n 2).leftInvariants,
      (∀ w x, unitRow a ((proj12 n).toFun (chartPoint j 0 w x)) = α.1 w + x * β.1 w) ∧
        ∀ w, unitRow a ((proj12 n).toFun (chartPoint j 1 w 0)) = 0 → β.1 w = 0 := by
  by_cases h : a.copy = 0
  · refine ⟨invariantX n a.col a.row, 0, fun w x => ?_, fun w _ => rfl⟩
    simp only [unitRow, if_pos h, ZeroMemClass.coe_zero, Pi.zero_apply, mul_zero, add_zero]
    rfl
  · refine exists_lineEquation_of_column j a.row (Pi.single a.col 1) (fun w => ?_)
      fun k w w' hX hg => ?_
    · simp [unitRow, h, Pi.single_apply, apply_ite Subtype.val, ite_apply, ite_mul]
    · by_cases hk : k = a.col <;> simp [hk]

/-- The equations of a crossing are linear along the line. -/
theorem exists_lineEquation_crossingRow (a : Root n 2) :
    ∃ α β : (configurationSpace n 2).leftInvariants,
      (∀ w x, crossingRow i a ((proj12 n).toFun (chartPoint j 0 w x)) = α.1 w + x * β.1 w) ∧
        ∀ w, crossingRow i a ((proj12 n).toFun (chartPoint j 1 w 0)) = 0 → β.1 w = 0 := by
  by_cases h : a = crossingRoot i
  · subst h
    refine exists_lineEquation_of_column j (leftStrand i)
      (Pi.single (leftStrand i) (invariantX n (leftStrand i) (leftStrand i) -
          invariantX n (rightStrand i) (rightStrand i)) +
        Pi.single (rightStrand i) (invariantX n (leftStrand i) (rightStrand i))) (fun w => ?_)
      fun k w w' hX hg => ?_
    · simp [crossingRow, invariantX, Pi.single_apply, apply_ite Subtype.val, ite_apply, ite_mul,
        add_mul, Finset.sum_add_distrib]
      ring
    · simp [invariantX, Pi.single_apply, apply_ite Subtype.val, ite_apply, framedX, hX, hg]
  · rw [crossingRow_of_ne i h]
    exact exists_lineEquation_unitRow a

/-- The equations of the image of two ascending crossings are linear along the line. -/
theorem exists_lineEquation_ascendingPairRow (a : Root n 2) :
    ∃ α β : (configurationSpace n 2).leftInvariants,
      (∀ w x, ascendingPairRow i k a ((proj12 n).toFun (chartPoint j 0 w x)) =
        α.1 w + x * β.1 w) ∧
        ∀ w, ascendingPairRow i k a ((proj12 n).toFun (chartPoint j 1 w 0)) = 0 → β.1 w = 0 := by
  by_cases h : a = crossingRoot k
  · subst h
    refine exists_lineEquation_of_row j (rightStrand k)
      (Pi.single (rightStrand k) (invariantX n (rightStrand k) (rightStrand k) -
          invariantX n (leftStrand i) (leftStrand i)) +
        Pi.single (leftStrand k) (invariantX n (leftStrand k) (rightStrand k)) +
        Pi.single (leftStrand i) (invariantX n (leftStrand i) (rightStrand k))) (fun w => ?_)
      fun m w w' hX hg => ?_
    · simp [ascendingPairRow, invariantX, Pi.single_apply, apply_ite Subtype.val, ite_apply,
        ite_mul, add_mul, Finset.sum_add_distrib]
      ring
    · simp [invariantX, Pi.single_apply, apply_ite Subtype.val, ite_apply, framedX, hX, hg]
  · rw [show ascendingPairRow i k a = crossingRow i a from funext fun z => if_neg h]
    exact exists_lineEquation_crossingRow a

/-- The equations of the image of two descending crossings are linear along the line. -/
theorem exists_lineEquation_descendingPairRow (h : i.val + 1 = k.val) (a : Root n 2) :
    ∃ α β : (configurationSpace n 2).leftInvariants,
      (∀ w x, descendingPairRow h a ((proj12 n).toFun (chartPoint j 0 w x)) =
        α.1 w + x * β.1 w) ∧
        ∀ w, descendingPairRow h a ((proj12 n).toFun (chartPoint j 1 w 0)) = 0 → β.1 w = 0 := by
  by_cases h₁ : a = crossingRoot i
  · subst h₁
    refine exists_lineEquation_of_column j (leftStrand i)
      (Pi.single (leftStrand i) (invariantX n (leftStrand i) (leftStrand i) -
          invariantX n (rightStrand k) (rightStrand k)) +
        Pi.single (leftStrand k) (invariantX n (leftStrand i) (leftStrand k)) +
        Pi.single (rightStrand k) (invariantX n (leftStrand i) (rightStrand k))) (fun w => ?_)
      fun m w w' hX hg => ?_
    · simp [descendingPairRow, invariantX, Pi.single_apply, apply_ite Subtype.val, ite_apply,
        ite_mul, add_mul, Finset.sum_add_distrib]
      ring
    · simp [invariantX, Pi.single_apply, apply_ite Subtype.val, ite_apply, framedX, hX, hg]
  by_cases h₂ : a = crossingRoot k
  · subst h₂
    refine exists_lineEquation_of_row j (rightStrand k)
      (Pi.single (rightStrand k) (invariantX n (rightStrand k) (rightStrand k) -
          invariantX n (leftStrand k) (leftStrand k)) +
        Pi.single (leftStrand k) (invariantX n (leftStrand k) (rightStrand k))) (fun w => ?_)
      fun m w w' hX hg => ?_
    · simp [descendingPairRow, h₁, invariantX, Pi.single_apply, apply_ite Subtype.val, ite_apply,
        ite_mul, add_mul, Finset.sum_add_distrib]
      ring
    · simp [invariantX, Pi.single_apply, apply_ite Subtype.val, ite_apply, framedX, hX, hg]
  by_cases h₃ : a = outerRoot h
  · subst h₃
    refine exists_lineEquation_of_row j (rightStrand k) (Pi.single (leftStrand i) 1)
      (fun w => ?_) fun m w w' hX hg => ?_
    · simp [descendingPairRow, h₁, h₂, Pi.single_apply, apply_ite Subtype.val, ite_apply,
        ite_mul]
    · by_cases hm : m = leftStrand i <;> simp [hm]
  · rw [show descendingPairRow h a = unitRow a from
      funext fun z => by simp [descendingPairRow, h₁, h₂, h₃]]
    exact exists_lineEquation_unitRow a

end Rows

end OblomkovRozansky
