/-
The multiplication rules of the matrix units of the Hecke algebra.
-/
import Canon.Lemmas.Hecke.Seminormal.Bridge
import Canon.Lemmas.Hecke.Seminormal.MatUnitTower
import Canon.Lemmas.Hecke.Seminormal.YoungTower
import Canon.Lemmas.Published5.YoungBraids
import Canon.Published5.HeckeMatrixUnit

/-!
# The matrix units of the Hecke algebra

For a standard tableau `T` let `α_T` and `β_T` be the elements `toShape t T` and `ofShape t T` of
the Hecke algebra, and let `y_μ` be the Young idempotent of the shape of `T`. Then `β_T α_T = y_μ`,
`β_S α_T = 0` for `S ≠ T`, and `α_T β_T` is the diagonal matrix unit of `T` for the seminormal form,
the path idempotent of `T`. So the elements `α_S β_T` multiply as matrix units.

* `Published5.youngIdempotent_mul_self`: the Young idempotent is idempotent.
* `Published5.ofShape_mul_toShape`, `Published5.ofShape_mul_toShape_of_ne`: the products `β_S α_T`.
* `Published5.toShape_mul_ofShape`: the products `α_T β_T`.
* `Published5.matrixUnit_mul_matrixUnit`, `Published5.matrixUnit_mul_of_ne`,
  `Published5.matrixUnit_mul_of_shape_ne`, `Published5.sum_matrixUnit_self`: the rules for the
  matrix units at a generic parameter of a field.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

/-- A standard sequence of cells is determined by the sequence without its last cell and by its
shape. -/
theorem YoungDiagram.Std.ext_trunc_shape {m : ℕ} {U V : Std (m + 1)} (h : U.trunc = V.trunc)
    (h' : U.shape = V.shape) : U = V := by
  refine Std.ext_trunc_last h ?_
  obtain ⟨j, hj⟩ := Std.mem_shape.1 (h' ▸ Std.mem_shape.2 ⟨Fin.last m, rfl⟩ :
    U.box (Fin.last m) ∈ V.shape)
  induction j using Fin.lastCases with
  | last => exact hj.symm
  | cast j =>
    have h1 : V.box j.castSucc = U.box j.castSucc := congrArg (fun W : Std m => W.box j) h.symm
    exact absurd (U.isStdSeq.1 (h1.symm.trans hj)) (Fin.castSucc_lt_last j).ne

/-- A hook of a Young diagram has at most as many cells as the diagram. -/
theorem YoungDiagram.hookLength_le_card (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.hookLength c ≤ μ.card := by
  have h1 : (μ.row c.1 ∪ μ.col c.2).card ≤ μ.card := Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have h2 : (μ.row c.1 ∩ μ.col c.2).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [Finset.mem_inter, YoungDiagram.mem_row_iff, YoungDiagram.mem_col_iff] at ha hb
    exact Prod.ext (ha.1.2.trans hb.1.2.symm) (ha.2.2.trans hb.2.2.symm)
  have h3 := Finset.card_union_add_card_inter (μ.row c.1) (μ.col c.2)
  rw [← rowLen_eq_card, ← colLen_eq_card] at h3
  rw [hookLength]
  omega

namespace Published5

variable {R : Type*} [CommRing R] {t : Rˣ} {m : ℕ} {μ : YoungDiagram}

/-- The quantum integers `[1]`, …, `[m]` are units, so that the Young idempotents of all diagrams
with at most `m` cells exist. -/
def QuantumUnits (t : Rˣ) (m : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ m → IsUnit (qnum t (j : ℤ))

/-- At an admissible parameter all quantum integers are units. -/
theorem quantumUnits_of_admissible (ht : Admissible t) (m : ℕ) : QuantumUnits t m := fun j hj _ =>
  ht.isUnit_qnum (by omega)

/-- The scalar in the Young idempotent. -/
noncomputable def youngFactor (t : R) (μ : YoungDiagram) : R :=
  t ^ (∑ c ∈ μ.cells, c.1) *
    Ring.inverse (∏ c ∈ μ.cells, ∑ i ∈ Finset.range (μ.hookLength c), t ^ i)

/-- The scalar is the inverse of the one in the quasi-idempotent law. -/
theorem youngFactor_mul (h : QuantumUnits t m) (hμ : μ.card ≤ m) :
    youngFactor (t : R) μ * (((t⁻¹ : Rˣ) : R) ^ (∑ c ∈ μ.cells, c.1) *
      ∏ c ∈ μ.cells, qnum t (μ.hookLength c : ℤ)) = 1 := by
  have h1 : ∏ c ∈ μ.cells, qnum t (μ.hookLength c : ℤ) =
      ∏ c ∈ μ.cells, ∑ i ∈ Finset.range (μ.hookLength c), (t : R) ^ i :=
    Finset.prod_congr rfl fun c _ => qnum_natCast t _
  have h2 : IsUnit (∏ c ∈ μ.cells, qnum t (μ.hookLength c : ℤ)) := by
    refine IsUnit.prod_iff.2 fun c hc => h _ ?_ ((μ.hookLength_le_card c).trans hμ)
    have h1 := mem_iff_lt_rowLen.1 ((mem_cells (μ := μ) c).1 hc)
    have h2 := mem_iff_lt_colLen.1 ((mem_cells (μ := μ) c).1 hc)
    rw [hookLength]
    omega
  rw [youngFactor, ← h1, mul_mul_mul_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul,
    Ring.inverse_mul_cancel _ h2]

/-- The Young idempotent of the empty diagram is `1`. -/
theorem youngIdempotent_of_card_eq_zero (t : Rˣ) (hμ : μ.card = 0) :
    youngIdempotent (t : R) hμ = 1 := by
  classical
  have hr : ∀ (c : R) (ν : YoungDiagram) (hν : ν.cells.card = 0), Homfly.rowSum c ν hν = 1 := by
    intro c ν hν
    rw [Homfly.rowSum, Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))
      (fun π _ hπ => absurd (Subsingleton.elim π 1) hπ)
      (fun h1 => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, one_mem _⟩) h1)]
    simp [Hecke.positivePermBraid, MonoidAlgebra.one_def]
  rw [youngIdempotent, hr, hr, Finset.card_eq_zero.1 hμ]
  simp [Hecke.positivePermBraid, ← MonoidAlgebra.one_def]

/-- **The Young idempotent is idempotent.** -/
theorem youngIdempotent_mul_self (h : QuantumUnits t m) (hμ : μ.card = m) :
    youngIdempotent (t : R) hμ * youngIdempotent (t : R) hμ = youngIdempotent (t : R) hμ := by
  cases m with
  | zero => rw [youngIdempotent_of_card_eq_zero, mul_one]
  | succ m =>
    obtain ⟨P, Q, β, Y, rfl, hPQ, -, hP', hQ', hβ, hY, e⟩ := exists_youngElt_eq t hμ
    rw [youngIdempotent, ofBraids, e, smul_mul_smul_comm,
      youngElt_mul_self_hookLength t hP' hQ' hPQ hβ hY, smul_smul]
    exact congrArg (· • youngElt t P Q β Y)
      ((mul_assoc _ _ _).trans ((congrArg _ (youngFactor_mul h hμ.le)).trans (mul_one _)))

/-- **The Young idempotents of two nested diagrams.** The Young idempotent of a diagram absorbs the
one of the diagram without the last cell of a standard tableau. -/
theorem youngIdempotent_mul_incl_mul (h : QuantumUnits t (m + 1)) (T : Std (m + 1)) :
    youngIdempotent (t : R) T.card_shape *
      (braidHom ((t : R) - 1) (t : R) (m + 1) (moveLast T) *
        incl _ _ m.le_succ (youngIdempotent (t : R) T.trunc.card_shape) *
        braidHom ((t : R) - 1) (t : R) (m + 1) (moveLast T)⁻¹) *
      youngIdempotent (t : R) T.card_shape = youngIdempotent (t : R) T.card_shape := by
  cases m with
  | zero =>
    rw [youngIdempotent_of_card_eq_zero t T.trunc.card_shape, map_one, mul_one, ← map_mul,
      mul_inv_cancel, map_one, mul_one, youngIdempotent_mul_self h]
  | succ m =>
    obtain ⟨P, Q, β, Y, hP, hPQ, hPbox, hP', hQ', hβ, hY, e⟩ := exists_youngElt_eq t T.card_shape
    obtain ⟨P₁, Q₁, β₁, Y₁, hP₁, hPQ₁, -, hP₁', hQ₁', hβ₁, hY₁, e₁⟩ :=
      exists_youngElt_eq t T.trunc.card_shape
    obtain ⟨p, hp⟩ : ∃ p, p = (T.shape.readingEquiv T.card_shape).symm
      ⟨toLex (T.box (Fin.last (m + 1))), by simp [Std.mem_shape]⟩ := ⟨_, rfl⟩
    have hbox : P.box p = T.box (Fin.last (m + 1)) := by
      rw [hPbox, hp, Homfly.readingCell, OrderIso.apply_symm_apply]
      rfl
    have hle : P₁.shape ≤ P.shape := by
      rw [hP, hP₁]
      intro c hc
      obtain ⟨j, hj⟩ := Std.mem_shape.1 ((mem_cells c).1 hc)
      exact (mem_cells c).2 (Std.mem_shape.2 ⟨j.castSucc, hj⟩)
    have hpm : P.box p ∉ P₁.shape := by
      rw [hbox, hP₁]
      intro hc
      obtain ⟨j, hj⟩ := Std.mem_shape.1 hc
      exact (Fin.castSucc_lt_last j).ne (T.isStdSeq.1 hj)
    have hb : braidHom ((t : R) - 1) (t : R) (m + 1 + 1) (moveLast T) =
        permT t (Fin.cycleIcc p (Fin.last (m + 1))) := by
      rw [moveLast, ← hp, braidHom_positivePermBraid]
    have hZ : permT t (Fin.cycleIcc p (Fin.last (m + 1))) *
        braidHom ((t : R) - 1) (t : R) (m + 1 + 1) (moveLast T)⁻¹ = 1 := by
      rw [← hb, ← map_mul, mul_inv_cancel, map_one]
    have key := youngElt_mul_cycleIcc_mul hP' hQ' hP₁' hQ₁' hβ hβ₁ t hPQ hPQ₁ hle hpm hY hY₁ hZ
    have h1 := youngFactor_mul h T.card_shape.le
    have h2 := youngFactor_mul h (T.trunc.card_shape.le.trans (Nat.le_succ _))
    rw [hP, hP₁] at key
    rw [youngIdempotent, youngIdempotent, ofBraids, ofBraids, e, e₁, hb, map_smul]
    simp only [mul_smul_comm, smul_mul_assoc, key, smul_smul]
    have aux : ∀ c c' d d' : R, c * d = 1 → c' * d' = 1 → c * (c' * c * (d' * d)) = c :=
      fun c c' d d' h1 h2 => by linear_combination c * (c' * d') * h1 + c * h2
    exact congrArg (· • youngElt t P Q β Y) (aux _ _ _ _ h1 h2)

/-- The diagonal matrix unit of the row reading tableau fixes the Young idempotent. -/
theorem exists_matUnit_mul_youngIdempotent (ht : Admissible t) (hμ : μ.card = m) :
    ∃ P : Std m, P.shape = μ ∧
      matUnit ht P P * youngIdempotent (t : R) hμ = youngIdempotent (t : R) hμ := by
  classical
  cases m with
  | zero =>
    obtain ⟨P, hP, -⟩ := Homfly.exists_std_readingCell μ hμ
    have h1 := sum_matUnit_self ht 0
    rw [Fintype.sum_eq_single P fun V _ => absurd (Std.ext fun j => j.elim0) ‹V ≠ P›] at h1
    exact ⟨P, hP, by rw [h1, one_mul]⟩
  | succ m =>
    obtain ⟨P, Q, β, Y, hP, hPQ, -, hP', hQ', hβ, hY, e⟩ := exists_youngElt_eq t hμ
    refine ⟨P, hP, ?_⟩
    rw [youngIdempotent, ofBraids, e, mul_smul_comm]
    congr 1
    apply seminormalRep_injective ht
    rw [map_mul, seminormalRep_matUnit ht rfl]
    ext U V
    by_cases hU : U = P
    · subst hU
      rw [Matrix.single_mul_apply_same, one_mul]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hU,
        seminormalRep_youngElt_of_ne ht hP' hQ' hPQ β _ hU]

/-- A matrix unit of another shape annihilates the Young idempotent. -/
theorem matUnit_mul_mul_youngIdempotent (ht : Admissible t) (hμ : μ.card = m) {V : Std m}
    (hV : V.shape ≠ μ) (x : HeckeAlgebraB R ((t : R) - 1) t m) :
    matUnit ht V V * (x * youngIdempotent (t : R) hμ) = 0 := by
  obtain ⟨P, hP, h⟩ := exists_matUnit_mul_youngIdempotent ht hμ
  rw [← h, ← mul_assoc, ← mul_assoc, matUnit_mul_mul_matUnit ht rfl rfl,
    seminormalRep_apply_of_shape_ne ht x V P (hP.symm ▸ hV), zero_smul, zero_mul]

/-- A matrix unit of another shape annihilates the Young idempotent. -/
theorem youngIdempotent_mul_mul_matUnit (ht : Admissible t) (hμ : μ.card = m) {V : Std m}
    (hV : V.shape ≠ μ) (x : HeckeAlgebraB R ((t : R) - 1) t m) :
    youngIdempotent (t : R) hμ * x * matUnit ht V V = 0 := by
  obtain ⟨P, hP, h⟩ := exists_matUnit_mul_youngIdempotent ht hμ
  rw [← h, mul_assoc (matUnit ht P P), matUnit_mul_mul_matUnit ht rfl rfl,
    seminormalRep_apply_of_shape_ne ht _ P V (hP.trans_ne hV.symm), zero_smul]

/-- **The way back and forth is the Young idempotent.** -/
theorem ofShape_mul_toShape : ∀ {m : ℕ}, QuantumUnits t m → ∀ T : Std m,
    ofShape (t : R) T * toShape (t : R) T = youngIdempotent (t : R) T.card_shape
  | 0, _, T => by rw [ofShape, toShape, youngIdempotent_of_card_eq_zero, one_mul]
  | m + 1, h, T => by
    have h1 := youngIdempotent_mul_incl_mul h T
    rw [← ofShape_mul_toShape (fun j hj hm => h j hj (hm.trans m.le_succ)) T.trunc, map_mul] at h1
    rw [ofShape, toShape]
    simpa only [mul_assoc] using h1

/-- The elements start and end in the line of the tableau. -/
theorem matUnit_mul_toShape (ht : Admissible t) : ∀ {m : ℕ} (T : Std m),
    matUnit ht T T * toShape (t : R) T = toShape (t : R) T ∧
      ofShape (t : R) T * matUnit ht T T = ofShape (t : R) T
  | 0, T => by
    classical
    have h1 := sum_matUnit_self ht 0
    rw [Fintype.sum_eq_single T fun V _ => absurd (Std.ext fun j => j.elim0) ‹V ≠ T›] at h1
    rw [h1, one_mul, mul_one]
    exact ⟨rfl, rfl⟩
  | m + 1, T => by
    classical
    obtain ⟨h1, h2⟩ := matUnit_mul_toShape ht T.trunc
    have key : ∀ V : Std (m + 1), V ∈ Finset.univ.filter (fun V => V.trunc = T.trunc) → V ≠ T →
        V.shape ≠ T.shape := fun V hV hne h =>
      hne (Std.ext_trunc_shape (Finset.mem_filter.1 hV).2 h)
    have hT : T ∈ Finset.univ.filter fun V : Std (m + 1) => V.trunc = T.trunc :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    constructor
    · have h3 : incl _ _ m.le_succ (matUnit ht T.trunc T.trunc) * toShape (t : R) T =
          toShape (t : R) T := by
        conv_rhs => rw [toShape, ← h1, map_mul]
        rw [toShape]
        simp only [mul_assoc]
      rw [incl_matUnit_self, Finset.sum_mul, Finset.sum_eq_single_of_mem T hT] at h3
      · exact h3
      · intro V hV hne
        rw [toShape]
        exact matUnit_mul_mul_youngIdempotent ht _ (key V hV hne) _
    · have h3 : ofShape (t : R) T * incl _ _ m.le_succ (matUnit ht T.trunc T.trunc) =
          ofShape (t : R) T := by
        conv_rhs => rw [ofShape, ← h2, map_mul]
        rw [ofShape]
        simp only [mul_assoc]
      rw [incl_matUnit_self, Finset.mul_sum, Finset.sum_eq_single_of_mem T hT] at h3
      · exact h3
      · intro V hV hne
        rw [ofShape, mul_assoc (youngIdempotent _ _)]
        exact youngIdempotent_mul_mul_matUnit ht _ (key V hV hne) _

/-- Only the scalar `0` annihilates the Young idempotent. -/
theorem eq_zero_of_smul_youngIdempotent (h : QuantumUnits t (m + 1)) (hμ : μ.card = m + 1) {c : R}
    (hc : c • youngIdempotent (t : R) hμ = 0) : c = 0 := by
  obtain ⟨P, Q, β, Y, -, -, -, hP', hQ', hβ, hY, e⟩ := exists_youngElt_eq t hμ
  have h1 := congrArg (Induced.trGen (0 : R) m) hc
  rw [youngIdempotent, ofBraids, e, map_smul, map_smul, trGen_zero_youngElt hP' hQ' hβ hY, map_zero,
    smul_eq_mul, smul_eq_mul, mul_one] at h1
  exact (IsUnit.of_mul_eq_one _ (youngFactor_mul h hμ.le)).mul_left_eq_zero.1 h1

/-- **The way forth and back is the diagonal matrix unit**, the path idempotent of the tableau. -/
theorem toShape_mul_ofShape (ht : Admissible t) : ∀ {m : ℕ} (T : Std m),
    toShape (t : R) T * ofShape (t : R) T = matUnit ht T T
  | 0, T => by
    classical
    have h1 := sum_matUnit_self ht 0
    rw [Fintype.sum_eq_single T fun V _ => absurd (Std.ext fun j => j.elim0) ‹V ≠ T›] at h1
    rw [h1, toShape, ofShape, one_mul]
  | m + 1, T => by
    obtain ⟨h1, h2⟩ := matUnit_mul_toShape ht T
    obtain ⟨c, hc⟩ : ∃ c : R, toShape (t : R) T * ofShape (t : R) T = c • matUnit ht T T := by
      refine ⟨_, Eq.trans ?_ (matUnit_mul_mul_matUnit ht rfl rfl
        (toShape (t : R) T * ofShape (t : R) T))⟩
      rw [← mul_assoc, h1, mul_assoc, h2]
    have h := quantumUnits_of_admissible ht (m + 1)
    have h3 : ofShape (t : R) T * (toShape (t : R) T * ofShape (t : R) T) * toShape (t : R) T =
        youngIdempotent (t : R) T.card_shape := by
      rw [← mul_assoc, mul_assoc _ (ofShape _ _), ofShape_mul_toShape h, youngIdempotent_mul_self h]
    rw [hc, mul_smul_comm, h2, smul_mul_assoc, ofShape_mul_toShape h] at h3
    have h4 : (c - 1) • youngIdempotent (t : R) T.card_shape = 0 := by
      rw [sub_smul, h3, one_smul, sub_self]
    rw [hc, sub_eq_zero.1 (eq_zero_of_smul_youngIdempotent h _ h4), one_smul]

/-- The way back of a tableau and the way forth of another one compose to zero. -/
theorem ofShape_mul_toShape_of_ne (ht : Admissible t) {S T : Std m} (h : S ≠ T) :
    ofShape (t : R) S * toShape (t : R) T = 0 := by
  classical
  rw [← (matUnit_mul_toShape ht S).2, ← (matUnit_mul_toShape ht T).1, mul_assoc,
    ← mul_assoc (matUnit ht S S), matUnit_mul_matUnit ht rfl rfl, if_neg h, zero_mul, mul_zero]

/-- The way back begins with the Young idempotent. -/
theorem youngIdempotent_mul_ofShape : ∀ {m : ℕ}, QuantumUnits t m → ∀ T : Std m,
    youngIdempotent (t : R) T.card_shape * ofShape (t : R) T = ofShape (t : R) T
  | 0, _, T => by rw [youngIdempotent_of_card_eq_zero, one_mul]
  | m + 1, h, T => by rw [ofShape, mul_assoc, ← mul_assoc, youngIdempotent_mul_self h]

/-- The Young idempotents of equal diagrams are equal. -/
theorem youngIdempotent_congr {μ ν : YoungDiagram} (h : μ = ν) (hμ : μ.card = m)
    (hν : ν.card = m) : youngIdempotent (t : R) hμ = youngIdempotent (t : R) hν := by
  subst h
  rfl

/-- The cells in the sequence of a standard tableau form its shape. -/
theorem Tableau.shape_cellSeq (hμ : μ.card = m) (T : StandardYoungTableau μ) :
    (Tableau.cellSeq hμ T).shape = μ := by
  ext c
  rw [mem_cells, mem_cells, Std.mem_shape]
  exact ((Tableau.isStd_cell T hμ).mem_iff c).symm

/-- A standard tableau is determined by the sequence of its cells. -/
theorem Tableau.cellSeq_injective (hμ : μ.card = m) :
    Function.Injective (Tableau.cellSeq (μ := μ) hμ) := fun _ _ h =>
  (Tableau.fillingEquiv hμ).injective (Subtype.ext (congrArg Std.box h))

/-- Every standard sequence of cells is the one of a standard tableau. -/
theorem Tableau.exists_cellSeq_eq (U : Std m) :
    ∃ T : StandardYoungTableau U.shape, Tableau.cellSeq U.card_shape T = U :=
  ⟨(Tableau.fillingEquiv U.card_shape).symm ((Seminormal.stdEquiv U.shape m).symm ⟨U, rfl⟩),
    Std.ext fun j => congrFun (congrArg Subtype.val
      ((Tableau.fillingEquiv U.card_shape).apply_symm_apply
        ((Seminormal.stdEquiv U.shape m).symm ⟨U, rfl⟩))) j⟩

/-- The matrix unit at a unit of a ring. -/
theorem matrixUnit_eq (ht : IsUnit (t : R)) (hμ : μ.card = m) (S T : StandardYoungTableau μ) :
    matrixUnit ht hμ S T =
      toShape (t : R) (Tableau.cellSeq hμ S) * ofShape (t : R) (Tableau.cellSeq hμ T) := by
  rw [matrixUnit, Subsingleton.elim ht.invertible t.invertible]

/-- **The path idempotent** of a standard tableau is the diagonal matrix unit of its sequence of
cells. -/
theorem matrixUnit_self_eq (ha : Admissible t) (ht : IsUnit (t : R)) (hμ : μ.card = m)
    (T : StandardYoungTableau μ) :
    matrixUnit ht hμ T T = matUnit ha (Tableau.cellSeq hμ T) (Tableau.cellSeq hμ T) := by
  rw [matrixUnit_eq, toShape_mul_ofShape ha]

section Field

open Seminormal

variable {k : Type*} [Field k] {t : k}

/-- A generic parameter is a unit. -/
theorem _root_.HeckeAlgebraB.Seminormal.IsGeneric.isUnit (ht : IsGeneric t) : IsUnit t :=
  ht.1.isUnit

/-- A generic parameter is a unit. -/
theorem exists_unit_eq (ht : IsGeneric t) : ∃ u : kˣ, (u : k) = t := ⟨Units.mk0 t ht.1, rfl⟩

/-- The product of two matrix units with the same inner tableau. -/
theorem matrixUnit_mul_matrixUnit (ht : IsGeneric t) (hμ : μ.card = m)
    (S T U : StandardYoungTableau μ) :
    matrixUnit ht.isUnit hμ S T * matrixUnit ht.isUnit hμ T U = matrixUnit ht.isUnit hμ S U := by
  obtain ⟨t, rfl⟩ := exists_unit_eq ht
  have h := quantumUnits_of_admissible ((isGeneric_iff_admissible t).1 ht) m
  rw [matrixUnit_eq, matrixUnit_eq, matrixUnit_eq, mul_assoc, ← mul_assoc (ofShape _ _),
    ofShape_mul_toShape h, youngIdempotent_congr ((Tableau.shape_cellSeq hμ T).trans
      (Tableau.shape_cellSeq hμ U).symm) _ (Std.card_shape _), youngIdempotent_mul_ofShape h]

/-- The product of two matrix units with different inner tableaux of the same shape is zero. -/
theorem matrixUnit_mul_of_ne (ht : IsGeneric t) (hμ : μ.card = m) {T T' : StandardYoungTableau μ}
    (S U : StandardYoungTableau μ) (hT : T ≠ T') :
    matrixUnit ht.isUnit hμ S T * matrixUnit ht.isUnit hμ T' U = 0 := by
  obtain ⟨t, rfl⟩ := exists_unit_eq ht
  rw [matrixUnit_eq, matrixUnit_eq, mul_assoc, ← mul_assoc (ofShape _ _),
    ofShape_mul_toShape_of_ne ((isGeneric_iff_admissible t).1 ht)
      fun h => hT (Tableau.cellSeq_injective hμ h), zero_mul, mul_zero]

/-- The product of two matrix units of different shapes is zero. -/
theorem matrixUnit_mul_of_shape_ne (ht : IsGeneric t) (hμ : μ.card = m) {ν : YoungDiagram}
    (hν : ν.card = m) (S T : StandardYoungTableau μ) (S' T' : StandardYoungTableau ν)
    (h : μ ≠ ν) : matrixUnit ht.isUnit hμ S T * matrixUnit ht.isUnit hν S' T' = 0 := by
  obtain ⟨t, rfl⟩ := exists_unit_eq ht
  rw [matrixUnit_eq, matrixUnit_eq, mul_assoc, ← mul_assoc (ofShape _ _),
    ofShape_mul_toShape_of_ne ((isGeneric_iff_admissible t).1 ht) fun e =>
      h ((Tableau.shape_cellSeq hμ T).symm.trans
        ((congrArg _ e).trans (Tableau.shape_cellSeq hν S'))), zero_mul, mul_zero]

/-- The path idempotents of all standard tableaux with `m` cells add up to `1`. -/
theorem sum_matrixUnit_self (ht : IsGeneric t) [Fintype {μ : YoungDiagram // μ.card = m}]
    [∀ μ : YoungDiagram, Fintype (StandardYoungTableau μ)] :
    ∑ μ : {μ : YoungDiagram // μ.card = m}, ∑ T : StandardYoungTableau μ.1,
      matrixUnit ht.isUnit μ.2 T T = 1 := by
  obtain ⟨t, rfl⟩ := exists_unit_eq ht
  have ha := (isGeneric_iff_admissible t).1 ht
  rw [← sum_matUnit_self ha m, Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => Tableau.cellSeq x.1.2 x.2) (fun _ _ => Finset.mem_univ _)
    ?_ ?_ fun x _ => matrixUnit_self_eq ha _ _ _
  · rintro ⟨⟨μ, hμ⟩, T⟩ _ ⟨⟨ν, hν⟩, S⟩ _ h
    obtain rfl : μ = ν :=
      (Tableau.shape_cellSeq hμ T).symm.trans ((congrArg _ h).trans (Tableau.shape_cellSeq hν S))
    obtain rfl := Tableau.cellSeq_injective hμ h
    rfl
  · intro U _
    obtain ⟨T, hT⟩ := Tableau.exists_cellSeq_eq U
    exact ⟨⟨⟨U.shape, U.card_shape⟩, T⟩, Finset.mem_univ _, hT⟩

end Field

end Published5
