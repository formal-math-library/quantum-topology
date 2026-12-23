import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Marking
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Smoothing
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CodeInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowReflection
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ShiftFunctor
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ShiftedCopies
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.VariableExclusion

/-!
# The second move between opposite strands at `n = 1`

At `n = 1` the second entry of a wide edge is the unit `-2`, so a bigon of opposite strands is its
resolution without wide edges: two arcs and a circle. Reflections of the rows and the exclusion of
the circle identify it with the two arcs pulled apart.
-/

noncomputable section

open CategoryTheory Limits MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization VirtualTangleDiagram

/-- A row with a nonzero rational first entry contracts the factorization. -/
lemma isNullHomotopic_id_of_first_eq_C {ι σ : Type} {n m : ℕ}
    {w : MvPolynomial σ ℚ} {a b : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)} {shift : Fin m → ℤ}
    {offset : ℤ} {hw : ∑ r, a r * b r = C w}
    {ha : ∀ r, HasTotalDegree (a r) (n + 1 - shift r)}
    {hb : ∀ r, HasTotalDegree (b r) (n + 1 + shift r)} {i : Fin m} {q : ℚ} (hq : q ≠ 0)
    (hi : a i = C (C q)) (hs : shift i = n + 1) :
    IsNullHomotopic (𝟙 (koszulFactorization a b shift offset hw ha hb)) := by
  refine ⟨(rowGenerator (R := MvPolynomial ι (MvPolynomial σ ℚ)) 0 (C (C q⁻¹)) i).restrictScalars
      (MvPolynomial σ ℚ),
    isHomogeneousMap_rowGenerator (u := 0) (v := C (C q⁻¹)) offset (hasTotalDegree_zero _)
      ((hasTotalDegree_C q⁻¹).congr (by rw [hs]; ring)),
    LinearMap.ext fun (f : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) => ?_⟩
  show f = koszulDifferential a b (rowGenerator 0 (C (C q⁻¹)) i f) +
    rowGenerator 0 (C (C q⁻¹)) i (koszulDifferential a b f)
  have h := LinearMap.congr_fun (rowGenerator_koszulDifferential a b 0 (C (C q⁻¹)) i) f
  simp only [LinearMap.add_apply, LinearMap.comp_apply] at h
  rw [add_comm, h, hi, zero_mul, zero_add, ← map_mul, ← map_mul, mul_inv_cancel₀ hq, map_one,
    map_one, one_smul, LinearMap.id_apply]

/-- Koszul factorizations on equal data are equal. -/
lemma koszulFactorization_congr {ι σ : Type} {n m : ℕ}
    {w : MvPolynomial σ ℚ} {a b a' b' : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)}
    {shift shift' : Fin m → ℤ} {offset offset' : ℤ}
    {hw : ∑ r, a r * b r = C w} {hw' : ∑ r, a' r * b' r = C w}
    {ha : ∀ r, HasTotalDegree (a r) (n + 1 - shift r)}
    {hb : ∀ r, HasTotalDegree (b r) (n + 1 + shift r)}
    {ha' : ∀ r, HasTotalDegree (a' r) (n + 1 - shift' r)}
    {hb' : ∀ r, HasTotalDegree (b' r) (n + 1 + shift' r)}
    (h₁ : a = a') (h₂ : b = b') (h₃ : shift = shift') (h₄ : offset = offset') :
    koszulFactorization a b shift offset hw ha hb =
      koszulFactorization a' b' shift' offset' hw' ha' hb' := by
  subst h₁ h₂ h₃ h₄
  rfl

namespace AntiparallelBigon

variable (ρ : Bool)

/-- A column from the entries at the arcs of the ends and at the two halves of the circle. -/
def circleColumn {α : Type*} (arc circle : Fin 2 → α) : Fin (2 * 2 + 0) → α := fun r =>
  if ρ then ![circle 0, arc 0, circle 1, arc 1] r else ![arc 0, circle 0, arc 1, circle 1] r

/-- The degree of a column is that of its entries. -/
lemma hasTotalDegree_circleColumn {arc circle : Fin 2 → Ring} {d : ℤ}
    (ha : ∀ i, HasTotalDegree (arc i) d) (hc : ∀ i, HasTotalDegree (circle i) d)
    (r : Fin (2 * 2 + 0)) : HasTotalDegree (circleColumn ρ arc circle r) d := by
  cases ρ <;> fin_cases r <;> simp [circleColumn, ha, hc]

/-- The first entries at the ends pulled apart. -/
def apartFirst : Fin 2 → Ring :=
  ![endVariable ρ 0 + endVariable ρ 3, endVariable ρ 2 + endVariable ρ 1]

/-- The second entries at the ends pulled apart. -/
def apartSecond : Fin 2 → Ring :=
  ![endVariable ρ 0 - endVariable ρ 3, endVariable ρ 2 - endVariable ρ 1]

/-- Without wide edges all rows have degree `0` at `n = 1`. -/
lemma rowDegree_one_empty (r : Fin (2 * 2 + 0)) : rowDegree 1 ∅ r = 0 := by
  obtain ⟨c, t, rfl⟩ := exists_row r
  simp [rowDegree_row]

/-- The rows of the resolution without wide edges. -/
lemma rows_empty : first ρ 1 ∅ =
      circleColumn ρ ![endVariable ρ 0 + endVariable ρ 1, endVariable ρ 2 + endVariable ρ 3]
        ![side 0 + side 1, side 0 + side 1] ∧
    second ρ ∅ =
      circleColumn ρ ![endVariable ρ 0 - endVariable ρ 1, endVariable ρ 2 - endVariable ρ 3]
        ![side 0 - side 1, side 1 - side 0] := by
  constructor <;> funext r <;> obtain ⟨c, t, rfl⟩ := exists_row r <;>
    simp only [first_row, second_row, Finset.notMem_empty, if_false] <;>
    cases ρ <;> fin_cases c <;> fin_cases t <;>
    simp [circleColumn, PairMap.row, finProdFinEquiv, corners, arcPolynomial,
      Finset.sum_range_succ] <;> ring

/-- The ends are of degree two. -/
lemma hasTotalDegree_endVariable (i : Fin 4) : HasTotalDegree (endVariable ρ i) 2 :=
  hasTotalDegree_C_of_forall fun b hb => HasDegree.var (σ := Fin 4) (ends ρ i) b hb

lemma hasTotalDegree_apart (i : Fin 2) :
    HasTotalDegree (apartFirst ρ i) 2 ∧ HasTotalDegree (apartSecond ρ i) 2 := by
  fin_cases i <;> constructor <;>
    simp [apartFirst, apartSecond, HasTotalDegree.add, HasTotalDegree.sub,
      hasTotalDegree_endVariable]

/-- The rows of the arcs reflected: the circle and the arcs pulled apart. -/
def reflectedArcs : MatrixFactorization 1 (boundaryPotential 1 (inward ρ)) :=
  koszulFactorization (circleColumn ρ (apartFirst ρ) ![side 0 + side 1, side 0 + side 1])
    (circleColumn ρ (apartSecond ρ) ![side 0 - side 1, side 1 - side 0]) (rowDegree 1 ∅)
    (offset 1 ∅)
    (by
      cases ρ <;>
        simp [Fin.sum_univ_four, circleColumn, apartFirst, apartSecond, boundaryPotential, inward,
          endVariable, ends, map_pow] <;>
        ring)
    (fun r => (hasTotalDegree_circleColumn ρ (fun i => (hasTotalDegree_apart ρ i).1)
      (fun i => by
        fin_cases i <;> exact (hasTotalDegree_X _).add (hasTotalDegree_X _)) r).congr
      (by simp [rowDegree_one_empty]))
    (fun r => (hasTotalDegree_circleColumn ρ (fun i => (hasTotalDegree_apart ρ i).2)
      (fun i => by
        fin_cases i <;> exact (hasTotalDegree_X _).sub (hasTotalDegree_X _)) r).congr
      (by simp [rowDegree_one_empty]))

/-- Both reflections done: one half of the circle has `(u + v) / 2` in its second column. -/
def reflectedCircle : MatrixFactorization 1 (boundaryPotential 1 (inward ρ)) :=
  koszulFactorization (circleColumn ρ (apartFirst ρ) ![side 0 + side 1, 2 * (side 1 - side 0)])
    (circleColumn ρ (apartSecond ρ)
      ![side 0 - side 1, C (C (2⁻¹ : ℚ)) * (side 0 + side 1)]) (rowDegree 1 ∅)
    (offset 1 ∅)
    (by
      have h2 : (2 : Ring) * C (C (2⁻¹ : ℚ)) = 1 := by
        rw [← map_ofNat C 2, ← map_mul, ← map_ofNat C 2, ← map_mul]
        norm_num [← map_mul]
      cases ρ <;>
        simp [Fin.sum_univ_four, circleColumn, apartFirst, apartSecond, boundaryPotential, inward,
          endVariable, ends, map_pow] <;>
        linear_combination (side 1 - side 0) * (side 0 + side 1) * h2)
    (fun r => (hasTotalDegree_circleColumn ρ (fun i => (hasTotalDegree_apart ρ i).1)
      (fun i => by
        fin_cases i
        · exact (hasTotalDegree_X _).add (hasTotalDegree_X _)
        · exact ((hasTotalDegree_C 2).mul
            ((hasTotalDegree_X _).sub (hasTotalDegree_X _))).congr (zero_add _)) r).congr
      (by simp [rowDegree_one_empty]))
    (fun r => (hasTotalDegree_circleColumn ρ (fun i => (hasTotalDegree_apart ρ i).2)
      (fun i => by
        fin_cases i
        · exact (hasTotalDegree_X _).sub (hasTotalDegree_X _)
        · exact ((hasTotalDegree_C _).mul
            ((hasTotalDegree_X _).add (hasTotalDegree_X _))).congr (zero_add _)) r).congr
      (by simp [rowDegree_one_empty]))

/-- Reflecting at the arcs changes their pairing. -/
def stateShiftIso : (state ρ 1 ∅).shift 1 0 ≅ reflectedArcs ρ :=
  koszulReflectIso (u := circleColumn ρ ![-1, 1] ![0, 0]) (v := circleColumn ρ ![1, -1] ![0, 0])
    (q := -2) (c := endVariable ρ 1 - endVariable ρ 3)
    (fun r => by
      simpa [rowDegree_one_empty] using hasTotalDegree_circleColumn ρ
        (fun i => by
          fin_cases i
          all_goals first | exact hasTotalDegree_one | exact hasTotalDegree_one.neg)
        (fun i => by fin_cases i <;> simp [hasTotalDegree_zero]) r)
    (fun r => by
      simpa [rowDegree_one_empty] using hasTotalDegree_circleColumn ρ
        (fun i => by
          fin_cases i
          all_goals first | exact hasTotalDegree_one | exact hasTotalDegree_one.neg)
        (fun i => by fin_cases i <;> simp [hasTotalDegree_zero]) r)
    (by norm_num)
    (by cases ρ <;> simp [Fin.sum_univ_four, circleColumn, map_ofNat] <;> norm_num)
    (by
      rw [(rows_empty ρ).1, (rows_empty ρ).2]
      cases ρ <;> simp [Fin.sum_univ_four, circleColumn, map_ofNat] <;> ring)
    (by
      rw [(rows_empty ρ).1]
      funext r
      cases ρ <;> fin_cases r <;> simp [circleColumn, apartFirst] <;> ring)
    (by
      rw [(rows_empty ρ).2]
      funext r
      cases ρ <;> fin_cases r <;> simp [circleColumn, apartSecond] <;> ring)

/-- Reflecting at one half of the circle puts `(u + v) / 2` in its second column, ready for the
exclusion of both variables. -/
def circleShiftIso : (reflectedArcs ρ).shift 1 0 ≅ reflectedCircle ρ :=
  koszulReflectIso (u := circleColumn ρ ![0, 0] ![0, -2]) (v := circleColumn ρ ![0, 0] ![0, 1])
    (q := -2) (c := C (C (2⁻¹ : ℚ)) * (3 * side 0 - side 1))
    (fun r => by
      simpa [rowDegree_one_empty] using hasTotalDegree_circleColumn ρ
        (fun i => by fin_cases i <;> exact hasTotalDegree_zero _)
        (fun i => by
          fin_cases i
          exacts [hasTotalDegree_zero _, (hasTotalDegree_C 2).neg]) r)
    (fun r => by
      simpa [rowDegree_one_empty] using hasTotalDegree_circleColumn ρ
        (fun i => by fin_cases i <;> exact hasTotalDegree_zero _)
        (fun i => by
          fin_cases i
          exacts [hasTotalDegree_zero _, hasTotalDegree_one]) r)
    (by norm_num)
    (by cases ρ <;> simp [Fin.sum_univ_four, circleColumn, map_ofNat])
    (by
      have h2 : (2 : Ring) * C (C (2⁻¹ : ℚ)) = 1 := by
        rw [← map_ofNat C 2, ← map_mul, ← map_ofNat C 2, ← map_mul]
        norm_num
      cases ρ <;> simp [Fin.sum_univ_four, circleColumn, map_ofNat] <;>
        linear_combination (side 1 - 3 * side 0) * h2)
    (by
      have h2 : (2 : Ring) * C (C (2⁻¹ : ℚ)) = 1 := by
        rw [← map_ofNat C 2, ← map_mul, ← map_ofNat C 2, ← map_mul]
        norm_num
      funext r
      cases ρ <;> fin_cases r <;> simp [circleColumn] <;>
        linear_combination (3 * side 0 - side 1) * h2)
    (by
      have h2 : (2 : Ring) * C (C (2⁻¹ : ℚ)) = 1 := by
        rw [← map_ofNat C 2, ← map_mul, ← map_ofNat C 2, ← map_mul]
        norm_num
      funext r
      cases ρ <;> fin_cases r <;> simp [circleColumn] <;>
        linear_combination (side 1 - side 0) * h2)

/-- The first half of the circle. -/
def circleRow : Fin (3 + 1) := if ρ then 0 else 1

/-- The other half, among the remaining rows. -/
def circleRow' : Fin (2 + 1) := if ρ then 1 else 2

/-- The variable `u` over `v`. -/
abbrev sideSplit : Option (Fin 1) ≃ Fin 2 := (_root_.finSuccEquiv 1).symm

lemma second_circleRow :
    circleColumn ρ (apartSecond ρ) ![side 0 - side 1, C (C (2⁻¹ : ℚ)) * (side 0 + side 1)]
        (circleRow ρ) = exclusionForm sideSplit (X (0 : Fin 1)) := by
  cases ρ <;> simp [circleColumn, circleRow, exclusionForm, side]

lemma second_circleRow' :
    rowRest (substitution sideSplit (X (0 : Fin 1))) (circleRow ρ)
        (circleColumn ρ (apartSecond ρ) ![side 0 - side 1, C (C (2⁻¹ : ℚ)) * (side 0 + side 1)])
        (circleRow' ρ) =
      exclusionForm (Equiv.ofUnique (Option PEmpty.{1}) (Fin 1)) 0 := by
  have h2 : (2 : MvPolynomial (Fin 1) (MvPolynomial (Fin 4) ℚ)) * C (C (2⁻¹ : ℚ)) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, ← map_ofNat C 2, ← map_mul]
    norm_num
  cases ρ <;>
    simp [rowRest, circleColumn, circleRow, circleRow', exclusionForm, substitution, side,
      Fin.succAbove, show (_root_.finSuccEquiv 1) 1 = some 0 from rfl] <;>
    linear_combination (X 0) * h2

/-- Without wide edges the bigon is the two arcs pulled apart, up to homotopy. -/
def stateArcsIso :
    (CategoryTheory.Quotient.functor (homotopic 1 (boundaryPotential 1 (inward ρ)))).obj
        (state ρ 1 ∅) ≅
      (CategoryTheory.Quotient.functor _).obj (arcs ρ 1 true) :=
  (CategoryTheory.Quotient.functor _).mapIso
      (eqToIso (by
          rw [shift_shift_add, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero, shift_zero]) ≪≫
        shiftIso (stateShiftIso ρ) 1 0 ≪≫ circleShiftIso ρ) ≪≫
    exclusionIso (r := circleRow ρ) (Or.inl (second_circleRow ρ)) (hasTotalDegree_X _)
      (by simp [rowDegree_one_empty]) _ _ _ ≪≫
    exclusionIso (r := circleRow' ρ) (Or.inl (second_circleRow' ρ)) (hasTotalDegree_zero _)
      (by simp [rowDegree_one_empty]) _ _ _ ≪≫
    eqToIso (congrArg (CategoryTheory.Quotient.functor _).obj (by
      refine koszulFactorization_congr ?_ ?_ ?_ ?_
      · funext r
        cases ρ <;> fin_cases r <;>
          simp [rowRest, circleColumn, circleRow, circleRow', substitution, apartFirst,
            endVariable, endPoint, heads, tails, arcPolynomial, Finset.sum_range_succ,
            Fin.succAbove, add_comm]
      · funext r
        cases ρ <;> fin_cases r <;>
          simp [rowRest, circleColumn, circleRow, circleRow', substitution, apartSecond,
            endVariable, endPoint, heads, tails, Fin.succAbove]
      · funext r
        simp [rowDegree_one_empty]
      · rfl))

/-- A resolution with a wide edge vanishes. -/
lemma isZero_stateObj {s : Finset (Fin 2)} {c : Fin 2} (hc : c ∈ s)
    (hε : (bigon ρ).isInward = inward ρ) : IsZero ((marking ρ).stateObj 1 hε s) := by
  have h : IsNullHomotopic (𝟙 (state ρ 1 s)) :=
    isNullHomotopic_id_of_first_eq_C (i := PairMap.row c 1) (q := -2) (by norm_num)
      (by
        rw [first_row, if_pos hc]
        simp [wideEdgeSecond, powerSumDiffProd, powerSum, map_ofNat])
      (by rw [rowDegree_row, if_pos ⟨hc, rfl⟩]; norm_num)
  have h' : IsZero ((CategoryTheory.Quotient.functor
      (homotopic 1 (boundaryPotential 1 (inward ρ)))).obj (state ρ 1 s)) := by
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id]
    exact CategoryTheory.Quotient.sound _ (show IsNullHomotopic (𝟙 (state ρ 1 s) - 0) by
      rwa [sub_zero])
  rw [IsZero.iff_id_eq_zero]
  exact ObjectProperty.hom_ext _
    ((h'.of_iso ((CategoryTheory.Quotient.functor _).mapIso (stateIso ρ 1 s hε))).eq_of_src _ _)

/-- At `n = 1` the complexes of the marked bigon and of the two arcs are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_degreeOne (hε : (bigon ρ).isInward = inward ρ)
    (hε' : (arcsPair ρ (!ρ)).isInward = inward ρ) :
    Nonempty (HomotopyEquiv ((marking ρ).cubeComplex 1 hε)
      ((pairMarking ρ).cubeComplex 1 hε')) := by
  let P := (marking ρ).cubeStates 1 hε
  have h₀ : Marking.height (bigon ρ) ∅ = 0 := Finset.sum_empty
  have hz : ∀ i : ℤ, i ≠ 0 → IsZero (((marking ρ).cubeComplex 1 hε).X i) := fun i hi => by
    rw [IsZero.iff_id_eq_zero, ← P.total i]
    refine Finset.sum_eq_zero fun s _ => ?_
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 fun e : s.1 = ∅ =>
      hi (s.2.symm.trans ((congrArg _ e).trans h₀))
    rw [(isZero_stateObj ρ hc hε).eq_of_src (P.incl s.1 i s.2) 0, comp_zero]
  let e₀ : ((marking ρ).cubeComplex 1 hε).X 0 ≅ (marking ρ).stateObj 1 hε ∅ :=
    { hom := P.proj ∅ 0 h₀
      inv := P.incl ∅ 0 h₀
      hom_inv_id := by
        rw [← P.total 0, Finset.sum_eq_single ⟨∅, h₀⟩ (fun s _ hs => ?_) (by simp)]
        obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 fun e : s.1 = ∅ => hs (Subtype.ext e)
        rw [(isZero_stateObj ρ hc hε).eq_of_src (P.incl s.1 0 s.2) 0, comp_zero]
      inv_hom_id := P.incl_proj_self ∅ 0 h₀ }
  let e₁ : (marking ρ).stateObj 1 hε ∅ ≅ (pairMarking ρ).chainsObj 1 hε' 0 :=
    ObjectProperty.isoMk _ ((CategoryTheory.Quotient.functor _).mapIso (stateIso ρ 1 ∅ hε) ≪≫
      stateArcsIso ρ ≪≫ ((CategoryTheory.Quotient.functor _).mapIso (pairIso ρ 1 hε')).symm)
  exact ⟨HomotopyEquiv.ofIso (HomologicalComplex.Hom.isoOfComponents
    (fun i => if hi : i = 0 then eqToIso (by rw [hi]) ≪≫ (e₀ ≪≫ e₁) ≪≫ eqToIso (by rw [hi]; rfl)
      else (hz i hi).iso (isZero_pairMarking ρ 1 hε' hi))
    fun i j hij => by
      obtain rfl : i + 1 = j := hij
      by_cases hi : i = 0
      · exact (isZero_pairMarking ρ 1 hε' (i := i + 1) (by omega)).eq_of_tgt _ _
      · exact (hz i hi).eq_of_src _ _)⟩

end AntiparallelBigon

/-- At `n = 1` the complexes of a bigon of opposite strands in normal form are those of two
arcs. -/
theorem IsShiftedComplex.bigon_one (ρ : Bool) :
    IsShiftedComplex 1 (AntiparallelBigon.bigon ρ) (arcsPair ρ (!ρ)) := by
  intro ε hε
  obtain rfl : AntiparallelBigon.inward ρ = ε := (AntiparallelBigon.isInward_bigon ρ).symm.trans hε
  refine ⟨AntiparallelBigon.isInward_arcsPair ρ, fun μ μ' => ?_⟩
  obtain ⟨i⟩ := Marking.nonempty_tangleComplex_iso_marking 1 hε μ (AntiparallelBigon.marking ρ)
  obtain ⟨j⟩ := Marking.nonempty_tangleComplex_iso_marking 1
    (AntiparallelBigon.isInward_arcsPair ρ) (AntiparallelBigon.pairMarking ρ) μ'
  obtain ⟨e⟩ := AntiparallelBigon.nonempty_homotopyEquiv_degreeOne ρ hε
    (AntiparallelBigon.isInward_arcsPair ρ)
  exact ⟨i ≪≫ HomotopyCategory.isoOfHomotopyEquiv e ≪≫ j ≪≫
    (shiftComplexesZero 1 _ _ _).symm ≪≫
    shiftComplexesCongr 1 _ _ (by
      simp [AntiparallelBigon.bigon, bigonAt, arcsPair, ofSlotTable]; decide)
      rfl _⟩

end Canon.LinkHomology.KhovanovRozansky
