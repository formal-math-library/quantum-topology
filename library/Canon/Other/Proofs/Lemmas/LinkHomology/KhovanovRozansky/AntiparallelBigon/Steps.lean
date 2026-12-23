import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Copies

/-!
# The maps of an antiparallel bigon between copies of the arcs

The maps at the crossings carry the generators of one resolution to those of the next, the
powers of `v` being multiplied by the end at the first crossing minus `v`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon

open MatrixFactorization

variable (ρ : Bool) (k : ℕ)

/-- The sign that makes `x₁ - x₃` of the first crossing an end minus a side. -/
def stepSign : Ring := if ρ then -1 else 1

/-- The end of which `v` is subtracted. -/
def stepValue : MvPolynomial (Fin 4) ℚ := endCoeff ρ (if ρ then 1 else 0)

/-- The polynomial by which the generators are multiplied. -/
def stepPolynomial : OneMarkRing (Fin 4) := C (stepValue ρ) - X PUnit.unit

/-- Multiplication by the step polynomial, from `d` to `d + 1` coefficients. -/
def stepMatrix (d : ℕ) : (Fin d → MvPolynomial (Fin 4) ℚ) →ₗ[MvPolynomial (Fin 4) ℚ]
    (Fin (d + 1) → MvPolynomial (Fin 4) ℚ) :=
  (CurlData.smoothDivisor (d + 1)).mulMatrix (stepPolynomial ρ) d

lemma stepValue_degree : HasDegree (stepValue ρ) 2 := HasDegree.var _

lemma ofCoeffs_stepMatrix (d : ℕ) (x : Fin d → MvPolynomial (Fin 4) ℚ) :
    Divisor.ofCoeffs (Fin 4) (d + 1) (stepMatrix ρ d x) =
      stepPolynomial ρ * Divisor.ofCoeffs (Fin 4) d x := by
  have h : (toUnivariate ((linearDivisor (stepValue_degree ρ)).poly *
      Divisor.ofCoeffs (Fin 4) d x)).degree < ((d + 1 : ℕ) : WithBot ℕ) :=
    (degree_mul_linearDivisor_lt _ _).2 (Divisor.degree_ofCoeffs_lt x)
  show Divisor.ofCoeffs (Fin 4) (d + 1) ((CurlData.smoothDivisor (d + 1)).rem
    (stepPolynomial ρ * Divisor.ofCoeffs (Fin 4) d x)) = _
  exact (congrArg _ (Divisor.rem_eq_coeffs _ h)).trans (Divisor.ofCoeffs_coeffs h)

lemma hasShiftDegree_stepMatrix {κ κ' : ℤ} (h : κ = κ' + 2) (d : ℕ) :
    HasShiftDegree (copiesDegree κ d) (copiesDegree κ' (d + 1)) (stepMatrix ρ d) :=
  Divisor.hasShiftDegree_mulMatrix _ ((hasTotalDegree_C_of_forall (stepValue_degree ρ)).sub
    (hasTotalDegree_X _)) fun j i => by simp only [copiesDegree, h]; ring

/-- The copy at the constants among `d + 1`. -/
def constantMatrix (d : ℕ) : (Fin 1 → MvPolynomial (Fin 4) ℚ) →ₗ[MvPolynomial (Fin 4) ℚ]
    (Fin (d + 1) → MvPolynomial (Fin 4) ℚ) :=
  Divisor.coeffs (Fin 4) (d + 1) ∘ₗ Divisor.ofCoeffs (Fin 4) 1

lemma ofCoeffs_constantMatrix (d : ℕ) (x : Fin 1 → MvPolynomial (Fin 4) ℚ) :
    Divisor.ofCoeffs (Fin 4) (d + 1) (constantMatrix d x) =
      1 * Divisor.ofCoeffs (Fin 4) 1 x := by
  rw [one_mul]
  exact Divisor.ofCoeffs_coeffs
    ((Divisor.degree_ofCoeffs_lt x).trans_le (by exact_mod_cast Nat.le_add_left 1 d))

lemma hasShiftDegree_constantMatrix (κ : ℤ) (d : ℕ) :
    HasShiftDegree (copiesDegree κ 1) (copiesDegree κ (d + 1)) (constantMatrix d) := fun j i =>
  (Divisor.hasDegree_coeffs (Divisor.hasTotalDegree_ofCoeffs_single j) i).congr
    (by simp [copiesDegree])

/-- Maps at crossings in different resolutions that do the same there are equal. -/
lemma edge_congr {n : ℕ} {s t : Finset (Fin 2)} {c : Fin 2} (h : c ∈ s ↔ c ∈ t) :
    edge ρ n s c = edge ρ n t c := by
  simp only [edge, h]

/-- Maps at different crossings commute. -/
lemma edge_comm {n : ℕ} (s t : Finset (Fin 2)) (f : Finset (Fin (2 * 2 + 0)) → Ring) :
    edge ρ n s 0 (edge ρ n t 1 f) = edge ρ n t 1 (edge ρ n s 0 f) :=
  PairMap.map_comm (by decide) _ _ f

/-- The map that gives the resolution with the first crossing wide its generators. -/
def leftMap : (Finset (Fin (2 * 2 + 0)) → Ring) →ₗ[Ring] (Finset (Fin (2 * 2 + 0)) → Ring) :=
  stepSign ρ • edge ρ (k + 1) {0} 0

/-- The map that gives the resolution with both crossings wide its generators. -/
def bothMap : (Finset (Fin (2 * 2 + 0)) → Ring) →ₗ[Ring] (Finset (Fin (2 * 2 + 0)) → Ring) :=
  edge ρ (k + 1) Finset.univ 1 ∘ₗ leftMap ρ k

/-- The generators of a resolution, as a linear map. -/
def generators (F : (Finset (Fin (2 * 2 + 0)) → Ring) →ₗ[Ring] (Finset (Fin (2 * 2 + 0)) → Ring))
    (d : ℕ) : (Fin d → Finset (Fin 2) → EndRing) →ₗ[MvPolynomial (Fin 4) ℚ]
      (Finset (Fin (2 * 2 + 0)) → Ring) :=
  F.restrictScalars (MvPolynomial (Fin 4) ℚ) ∘ₗ powerLoop ρ d

lemma leftMap_koszulDifferential (f : Finset (Fin (2 * 2 + 0)) → Ring) :
    koszulDifferential (first ρ (k + 1) {0}) (second ρ {0}) (leftMap ρ k f) =
      leftMap ρ k (koszulDifferential (first ρ (k + 1) ∅) (second ρ ∅) f) := by
  rw [leftMap, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, edge_koszulDifferential,
    symmDiff_self, Finset.bot_eq_empty]

lemma bothMap_koszulDifferential (f : Finset (Fin (2 * 2 + 0)) → Ring) :
    koszulDifferential (first ρ (k + 1) Finset.univ) (second ρ Finset.univ) (bothMap ρ k f) =
      bothMap ρ k (koszulDifferential (first ρ (k + 1) ∅) (second ρ ∅) f) := by
  rw [bothMap, LinearMap.comp_apply, LinearMap.comp_apply, edge_koszulDifferential,
    show symmDiff (Finset.univ : Finset (Fin 2)) {1} = {0} by decide, leftMap_koszulDifferential]

lemma generators_comm {κ : ℤ} {s : Finset (Fin 2)}
    {F : (Finset (Fin (2 * 2 + 0)) → Ring) →ₗ[Ring] (Finset (Fin (2 * 2 + 0)) → Ring)}
    (hF : ∀ f, koszulDifferential (first ρ (k + 1) s) (second ρ s) (F f) =
      F (koszulDifferential (first ρ (k + 1) ∅) (second ρ ∅) f)) (d : ℕ) :
    (state ρ (k + 1) s).differential ∘ₗ generators ρ F d =
      generators ρ F d ∘ₗ (copies ρ (k + 1) κ d).differential :=
  LinearMap.ext fun (u : Fin d → Finset (Fin 2) → EndRing) =>
    (hF _).trans (congrArg F (koszulDifferential_powerLoop ρ (k + 1) u))

/-- The generators of two pairs of arcs. -/
def arcsHom (d : ℕ) : copies ρ (k + 1) (-(k : ℤ)) d ⟶ state ρ (k + 1) ∅ :=
  degreeZeroPart (generators ρ LinearMap.id d)
    (generators_comm ρ k (s := ∅) (F := LinearMap.id) (fun _ => rfl) d)

/-- The generators with the first crossing wide. -/
def leftHom (d : ℕ) : copies ρ (k + 1) (2 - (k : ℤ)) d ⟶ state ρ (k + 1) {0} :=
  degreeZeroPart (generators ρ (leftMap ρ k) d)
    (generators_comm ρ k (leftMap_koszulDifferential ρ k) d)

/-- The generators with the second crossing wide. -/
def rightHom (d : ℕ) : copies ρ (k + 1) (-(k : ℤ)) d ⟶ state ρ (k + 1) {1} :=
  degreeZeroPart (generators ρ (edge ρ (k + 1) {1} 1) d) (generators_comm ρ k
    (fun f => by rw [edge_koszulDifferential, symmDiff_self, Finset.bot_eq_empty]) d)

/-- The generators with both crossings wide. -/
def bothHom (d : ℕ) : copies ρ (k + 1) (2 - (k : ℤ)) d ⟶ state ρ (k + 1) Finset.univ :=
  degreeZeroPart (generators ρ (bothMap ρ k) d)
    (generators_comm ρ k (bothMap_koszulDifferential ρ k) d)

/-- The step between copies. -/
def stepHom {κ κ' : ℤ} (h : κ = κ' + 2) (d : ℕ) :
    copies ρ (k + 1) κ d ⟶ copies ρ (k + 1) κ' (d + 1) :=
  (arcs ρ (k + 1) false).tupleHom 1 _ _ (stepMatrix ρ d) (hasShiftDegree_stepMatrix ρ h d)

/-- The copy at the constants. -/
def constantHom (κ : ℤ) (d : ℕ) : copies ρ (k + 1) κ 1 ⟶ copies ρ (k + 1) κ (d + 1) :=
  (arcs ρ (k + 1) false).tupleHom 1 _ _ (constantMatrix d) (hasShiftDegree_constantMatrix κ d)

variable {ρ k}

lemma isIso_map_arcsHom : IsIso ((classFunctor ρ (k + 1)).map (arcsHom ρ k (k + 1))) := by
  choose e he hv using exists_loop_arcs (ρ := ρ) (k := k)
  refine (elimArcs (ρ := ρ) k).isIso_map_degreeZeroPart he (Polynomial.natDegree_X_pow _)
    (fun T => ?_) _ (LinearMap.ext fun (u : Fin _ → Finset (Fin 2) → EndRing) =>
      funext fun T => ?_)
  · have h₁ : ∀ ρ : Bool, ∀ i : Fin 2,
        (loopRow ρ 1).succAbove ((loopRest ρ).succAbove i) =
          (PairMap.row (K := 0) i (outerSlot ρ) :) := by decide +kernel
    show offset (k + 1) ∅ + rowDegree (k + 1) ∅ ((loopRow ρ 1).succAbove (loopRest ρ)) + _ = _
    simp only [show (elimArcs (ρ := ρ) k).firstRow = loopRow ρ 1 from rfl,
      show (elimArcs (ρ := ρ) k).lastRow = loopRest ρ from rfl, h₁, (succAbove_rows ρ).1,
      rowDegree_row, offset]
    simp
    ring
  · exact (elimArcs k).hom_powerLoop_of_value LinearMap.id (hv T) u

lemma isIso_map_leftHom : IsIso ((classFunctor ρ (k + 1)).map (leftHom ρ k k)) := by
  choose e he hv using exists_loop_left (ρ := ρ) (k := k)
  have hs : ∀ T, (elimLeft (ρ := ρ) k).evaluation (stepSign ρ) * e T = 1 ∨
      (elimLeft (ρ := ρ) k).evaluation (stepSign ρ) * e T = -1 := fun T => by
    rcases he T with h | h <;> cases ρ <;> simp [h, stepSign]
  refine (elimLeft (ρ := ρ) k).isIso_map_degreeZeroPart hs
    (monic_scaled_powerSumDiffProd _ _ _ _ _ k).2
    (fun T => ?_) _ (LinearMap.ext fun (u : Fin _ → Finset (Fin 2) → EndRing) =>
      funext fun T => ?_)
  · have h₁ : ∀ ρ : Bool, ∀ i : Fin 2, (loopRow ρ 1).succAbove ((1 : Fin 3).succAbove i) =
        (PairMap.row (K := 0) i (if i = 0 then 0 else outerSlot ρ) :) := by decide +kernel
    show offset (k + 1) {0} + rowDegree (k + 1) {0} ((loopRow ρ 1).succAbove 1) + _ = _
    simp only [show (elimLeft (ρ := ρ) k).firstRow = loopRow ρ 1 from rfl,
      show (elimLeft (ρ := ρ) k).lastRow = 1 from rfl, h₁, (succAbove_rows ρ).2.1,
      rowDegree_row, offset, Finset.mem_singleton]
    rcases finset_two T with rfl | rfl | rfl | rfl <;> simp <;> ring
  · exact (elimLeft k).hom_powerLoop_of_value (leftMap ρ k) (fun v =>
      ((elimLeft k).hom_smul _ _ T).trans ((congrArg _ (hv T v)).trans (mul_assoc _ _ _).symm)) u

lemma isIso_map_rightHom : IsIso ((classFunctor ρ (k + 1)).map (rightHom ρ k k)) := by
  choose e he hv using exists_loop_right (ρ := ρ) (k := k)
  refine (elimRight (ρ := ρ) k).isIso_map_degreeZeroPart he
    (monic_scaled_powerSumDiffProd _ _ _ _ _ k).2
    (fun T => ?_) _ (LinearMap.ext fun (u : Fin _ → Finset (Fin 2) → EndRing) =>
      funext fun T => ?_)
  · have h₁ : ∀ ρ : Bool, ∀ i : Fin 2, (loopRow ρ 0).succAbove ((2 : Fin 3).succAbove i) =
        (PairMap.row (K := 0) i (if i = 0 then outerSlot ρ else 0) :) := by decide +kernel
    show offset (k + 1) {1} + rowDegree (k + 1) {1} ((loopRow ρ 0).succAbove 2) + _ = _
    simp only [show (elimRight (ρ := ρ) k).firstRow = loopRow ρ 0 from rfl,
      show (elimRight (ρ := ρ) k).lastRow = 2 from rfl, h₁, (succAbove_rows ρ).2.2.1,
      rowDegree_row, offset, Finset.mem_singleton]
    rcases finset_two T with rfl | rfl | rfl | rfl <;> simp <;> ring
  · exact (elimRight k).hom_powerLoop_of_value (edge ρ (k + 1) {1} 1) (hv T) u

/-- The maps at the first crossing compose to the signed `x₁ - x₃`. -/
lemma edge_leftMap (f : Finset (Fin (2 * 2 + 0)) → Ring) :
    edge ρ (k + 1) ∅ 0 (leftMap ρ k f) =
      (stepSign ρ * (corners ρ 0 0 - corners ρ 0 2)) • f := by
  rw [leftMap, LinearMap.smul_apply, map_smul,
    show ({0} : Finset (Fin 2)) = symmDiff ∅ {0} by decide, edge_edge, smul_smul]

/-- The square of the maps at the crossings, on the generators. -/
lemma edge_bothMap (f : Finset (Fin (2 * 2 + 0)) → Ring) :
    edge ρ (k + 1) {1} 0 (bothMap ρ k f) =
      (stepSign ρ * (corners ρ 0 0 - corners ρ 0 2)) • edge ρ (k + 1) {1} 1 f := by
  rw [bothMap, LinearMap.comp_apply, edge_comm,
    edge_congr ρ (show (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) ↔ 0 ∈ (∅ : Finset (Fin 2)) by decide),
    edge_congr ρ (show (1 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) ↔ 1 ∈ ({1} : Finset (Fin 2))
      by decide), edge_leftMap, map_smul]

/-- Where `u = v`, the signed `x₁ - x₃` of the first crossing is an end minus the root. -/
lemma evaluation_step {n : ℕ} {s : Finset (Fin 2)} (E : Elimination ρ n s)
    (hE : E.value = X PUnit.unit) :
    E.evaluation (stepSign ρ * (corners ρ 0 0 - corners ρ 0 2)) =
      rootMap PUnit E.modulus (stepPolynomial ρ) := by
  have h0 : E.evaluation (side 0) = AdjoinRoot.root E.modulus := by
    rw [E.evaluation_side_zero, hE, rootMap, aeval_X]
  cases ρ <;>
    simp [stepSign, stepPolynomial, stepValue, endCoeff, corners, h0, E.evaluation_side_one,
      E.evaluation_endVariable, rootMap]

/-- The map into two pairs of arcs is the step. -/
lemma map_leftHom_comp (d : ℕ) (f : state ρ (k + 1) {0} ⟶ state ρ (k + 1) ∅)
    (hf : ∀ v, f.1 v = edge ρ (k + 1) ∅ 0 v) :
    (classFunctor ρ (k + 1)).map (leftHom ρ k d ≫ f) =
      (classFunctor ρ (k + 1)).map
        (stepHom ρ k (κ' := -(k : ℤ)) (by ring) d ≫ arcsHom ρ k (d + 1)) := by
  let E := elimArcs (ρ := ρ) k
  choose e he hv using exists_loop_arcs (ρ := ρ) (k := k)
  have : IsIso ((classFunctor ρ (k + 1)).map E.hom) :=
    isIso_map_of_isHomotopyEquiv E.isHomotopyEquiv_hom
  rw [← cancel_mono ((classFunctor ρ (k + 1)).map E.hom), ← Functor.map_comp,
    ← Functor.map_comp, Category.assoc, Category.assoc]
  refine congrArg _ (degreeZeroPart_comp_eq _ _ (f ≫ E.hom) _ E.hom
    (LinearMap.ext fun (u : Fin _ → Finset (Fin 2) → EndRing) => funext fun T => ?_))
  have hR : ∀ {j : ℕ} (w : Fin j → Finset (Fin 2) → EndRing),
      (E.hom.1 (powerLoop ρ j w) : Finset (Fin 2) → AdjoinRoot E.modulus) T =
        E.rootValues e j w T := fun w => E.hom_powerLoop_of_value LinearMap.id (hv T) w
  show (E.hom.1 (f.1 (leftMap ρ k (powerLoop ρ d u))) :
      Finset (Fin 2) → AdjoinRoot E.modulus) T =
    (E.hom.1 (powerLoop ρ (d + 1) (tupleMap _ (stepMatrix ρ d) u)) :
      Finset (Fin 2) → AdjoinRoot E.modulus) T
  refine ((congrFun (congrArg E.hom.1 ((hf _).trans (edge_leftMap _))) T).trans
    (E.hom_smul _ _ T)).trans ?_
  rw [hR, hR, E.rootValues_tupleMap e _ (ofCoeffs_stepMatrix ρ d), evaluation_step E rfl]

/-- The generator at the constants is the first of all the generators. -/
lemma map_constantHom_arcsHom (d : ℕ) :
    (classFunctor ρ (k + 1)).map (constantHom ρ k _ d ≫ arcsHom ρ k (d + 1)) =
      (classFunctor ρ (k + 1)).map (arcsHom ρ k 1) := by
  let E := elimArcs (ρ := ρ) k
  choose e he hv using exists_loop_arcs (ρ := ρ) (k := k)
  have : IsIso ((classFunctor ρ (k + 1)).map E.hom) :=
    isIso_map_of_isHomotopyEquiv E.isHomotopyEquiv_hom
  rw [← cancel_mono ((classFunctor ρ (k + 1)).map E.hom), ← Functor.map_comp, ← Functor.map_comp,
    Category.assoc]
  refine congrArg _ (degreeZeroPart_comp_eq _ _ E.hom _ E.hom
    (LinearMap.ext fun (u : Fin _ → Finset (Fin 2) → EndRing) => funext fun T => ?_)).symm
  have hR : ∀ {j : ℕ} (w : Fin j → Finset (Fin 2) → EndRing),
      (E.hom.1 (powerLoop ρ j w) : Finset (Fin 2) → AdjoinRoot E.modulus) T =
        E.rootValues e j w T := fun w => E.hom_powerLoop_of_value LinearMap.id (hv T) w
  show (E.hom.1 (powerLoop ρ 1 u) : Finset (Fin 2) → AdjoinRoot E.modulus) T =
    (E.hom.1 (powerLoop ρ (d + 1) (tupleMap _ (constantMatrix d) u)) :
      Finset (Fin 2) → AdjoinRoot E.modulus) T
  rw [hR, hR, E.rootValues_tupleMap e _ (ofCoeffs_constantMatrix d), map_one, one_mul]

/-- The constant generators of two pairs of arcs go to those with the second crossing wide. -/
lemma map_arcsHom_comp (d : ℕ) (f : state ρ (k + 1) ∅ ⟶ state ρ (k + 1) {1})
    (hf : ∀ v, f.1 v = edge ρ (k + 1) {1} 1 v) :
    (classFunctor ρ (k + 1)).map (arcsHom ρ k 1 ≫ f) =
      (classFunctor ρ (k + 1)).map (constantHom ρ k _ d ≫ rightHom ρ k (d + 1)) := by
  let E := elimRight (ρ := ρ) k
  choose e he hv using exists_loop_right (ρ := ρ) (k := k)
  have : IsIso ((classFunctor ρ (k + 1)).map E.hom) :=
    isIso_map_of_isHomotopyEquiv E.isHomotopyEquiv_hom
  rw [← cancel_mono ((classFunctor ρ (k + 1)).map E.hom), ← Functor.map_comp,
    ← Functor.map_comp, Category.assoc, Category.assoc]
  refine congrArg _ (degreeZeroPart_comp_eq _ _ (f ≫ E.hom) _ E.hom
    (LinearMap.ext fun (u : Fin _ → Finset (Fin 2) → EndRing) => funext fun T => ?_))
  have hR : ∀ {j : ℕ} (w : Fin j → Finset (Fin 2) → EndRing),
      (E.hom.1 (edge ρ (k + 1) {1} 1 (powerLoop ρ j w)) :
        Finset (Fin 2) → AdjoinRoot E.modulus) T = E.rootValues e j w T :=
    fun w => E.hom_powerLoop_of_value _ (hv T) w
  show (E.hom.1 (f.1 (powerLoop ρ 1 u)) : Finset (Fin 2) → AdjoinRoot E.modulus) T =
    (E.hom.1 (edge ρ (k + 1) {1} 1 (powerLoop ρ (d + 1) (tupleMap _ (constantMatrix d) u))) :
      Finset (Fin 2) → AdjoinRoot E.modulus) T
  refine (congrFun (congrArg E.hom.1 (hf _)) T).trans ?_
  rw [hR, hR, E.rootValues_tupleMap e _ (ofCoeffs_constantMatrix d), map_one, one_mul]

/-- The map out of two wide edges is the step. -/
lemma map_bothHom_comp (d : ℕ) (f : state ρ (k + 1) Finset.univ ⟶ state ρ (k + 1) {1})
    (hf : ∀ v, f.1 v = edge ρ (k + 1) {1} 0 v) :
    (classFunctor ρ (k + 1)).map (bothHom ρ k d ≫ f) =
      (classFunctor ρ (k + 1)).map
        (stepHom ρ k (κ' := -(k : ℤ)) (by ring) d ≫ rightHom ρ k (d + 1)) := by
  let E := elimRight (ρ := ρ) k
  choose e he hv using exists_loop_right (ρ := ρ) (k := k)
  have : IsIso ((classFunctor ρ (k + 1)).map E.hom) :=
    isIso_map_of_isHomotopyEquiv E.isHomotopyEquiv_hom
  rw [← cancel_mono ((classFunctor ρ (k + 1)).map E.hom), ← Functor.map_comp,
    ← Functor.map_comp, Category.assoc, Category.assoc]
  refine congrArg _ (degreeZeroPart_comp_eq _ _ (f ≫ E.hom) _ E.hom
    (LinearMap.ext fun (u : Fin _ → Finset (Fin 2) → EndRing) => funext fun T => ?_))
  have hR : ∀ {j : ℕ} (w : Fin j → Finset (Fin 2) → EndRing),
      (E.hom.1 (edge ρ (k + 1) {1} 1 (powerLoop ρ j w)) :
        Finset (Fin 2) → AdjoinRoot E.modulus) T = E.rootValues e j w T :=
    fun w => E.hom_powerLoop_of_value _ (hv T) w
  show (E.hom.1 (f.1 (bothMap ρ k (powerLoop ρ d u))) :
      Finset (Fin 2) → AdjoinRoot E.modulus) T =
    (E.hom.1 (edge ρ (k + 1) {1} 1 (powerLoop ρ (d + 1) (tupleMap _ (stepMatrix ρ d) u))) :
      Finset (Fin 2) → AdjoinRoot E.modulus) T
  refine ((congrFun (congrArg E.hom.1 ((hf _).trans (edge_bothMap _))) T).trans
    (E.hom_smul _ _ T)).trans ?_
  rw [hR, hR, E.rootValues_tupleMap e _ (ofCoeffs_stepMatrix ρ d), evaluation_step E rfl]

end Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon
