import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.LanglandsStatement.Satake.FrameChartPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellNilpotent
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The lines of root points in a big-cell chart

For a point derivation `ξ` of weight `α` with locally nilpotent invariant derivation and
`s ≤ l α`, the arcs `exp (c t^s ξ)` keep the big-cell chart of `t^l`, and on its closed points they
are the flow of the linear vector field of `t^s ξ`: the functions of the chart restrict to
polynomials in `c` whose derivative is the field.

## Main definitions

* `LanglandsStatement.MatrixRealisation.cellChartPoint`: the closed points of the chart.

## Main results

* `GrassmannianChart.exists_flow`: the flow of a nilpotent linear field.
* `LanglandsStatement.MatrixRealisation.map_jetMatrix_rootPoint`: the jets of a line of arcs.
* `LanglandsStatement.MatrixRealisation.exists_rootFlow`: the lines in the chart.
-/

universe u

noncomputable section

open scoped Matrix

namespace SatakePackage.GrassmannianChart

open _root_.GrassmannianChart

open Polynomial

variable {k : Type*} [Field k] {J : Type*} {ι κ : J → Type*} [∀ j, Fintype (ι j)]
  [∀ j, Fintype (κ j)] [∀ j, DecidableEq (ι j)] [∀ j, DecidableEq (κ j)]

/-- The truncated exponential of a matrix along a line. -/
def expLine {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n k) (E : ℕ) (c : k) :
    Matrix n n k :=
  ∑ e ∈ Finset.range E, ((e.factorial : k)⁻¹ * c ^ e) • A ^ e

variable [CharZero k]

/-- **The flow of a nilpotent linear field.** -/
theorem exists_flow (A : ∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k) (hA : ∀ j, (A j).toBlocks₂₁ = 0)
    (E : J → ℕ) (hE : ∀ j, A j ^ E j = 0) (y : (Σ j, ι j × κ j) → k) :
    ∃ Φ : MvPolynomial (Σ j, ι j × κ j) k →ₐ[k] k[X],
      (∀ f, (Φ f).eval 0 = MvPolynomial.eval y f) ∧
      (∀ f, derivative (Φ f) = Φ (blockField A f)) ∧
      ∀ (c : k) (j : J), (expLine (A j) (E j) c).toBlocks₂₁ = 0 ∧
        IsUnit (expLine (A j) (E j) c).toBlocks₁₁ ∧
        (expLine (A j) (E j) c).toBlocks₁₁ *
            Matrix.of (fun a b => (Φ (MvPolynomial.X ⟨j, a, b⟩)).eval c) =
          (expLine (A j) (E j) c).toBlocks₁₂ +
            Matrix.of (fun a b => y ⟨j, a, b⟩) * (expLine (A j) (E j) c).toBlocks₂₂ := by
  classical
  let G : ∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k[X] := fun j =>
    ∑ e ∈ Finset.range (E j), (C (e.factorial : k)⁻¹ * X ^ e) • (A j ^ e).map C
  have hev : ∀ (c : k) j, (G j).map (eval c) = expLine (A j) (E j) c := fun c j => by
    ext p q
    simp [G, expLine, Matrix.sum_apply, eval_finsetSum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∀ j, expLine (A j) (E j) 0 = 1 := fun j => by
    rcases Nat.eq_zero_or_pos (E j) with h | h
    · have h0 := hE j
      rw [h, pow_zero] at h0
      rw [expLine, h, Finset.range_zero, Finset.sum_empty, h0]
    · rw [expLine, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 h) fun e _ he => by
        simp [zero_pow he]]
      simp
  have hG : ∀ j, (G j).map derivative = G j * (A j).map C := by
    intro j
    have hsum : ∀ e, ((C (e.factorial : k)⁻¹ * X ^ e : k[X]) • (A j ^ e).map C) * (A j).map C =
        (C (e.factorial : k)⁻¹ * X ^ e : k[X]) • (A j ^ (e + 1)).map C := fun e => by
      rw [Matrix.smul_mul, ← Matrix.map_mul, ← pow_succ]
    have hd : ∀ e, ((C (e.factorial : k)⁻¹ * X ^ e : k[X]) • (A j ^ e).map C).map derivative =
        if e = 0 then 0 else (C ((e - 1).factorial : k)⁻¹ * X ^ (e - 1) : k[X]) •
          (A j ^ e).map C := fun e => by
      ext p q : 1
      rcases e with _ | e
      · by_cases h : p = q <;> simp [h]
      · simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Nat.add_one_sub_one,
          if_neg (Nat.succ_ne_zero e), derivative_mul, derivative_C, mul_zero, add_zero, zero_mul,
          zero_add, derivative_X_pow]
        rw [← mul_assoc (C _) (C _), ← map_mul]
        congr 3
        rw [Nat.factorial_succ, Nat.cast_mul]
        field_simp
    obtain ⟨p, hp⟩ | h := (Nat.eq_zero_or_pos (E j)).symm.imp_left Nat.exists_eq_add_of_le'
    · have hz := hE j
      simp only [G, hp, Finset.sum_mul, hsum]
      rw [show (∑ e ∈ Finset.range (p + 1), (C (e.factorial : k)⁻¹ * X ^ e : k[X]) •
          (A j ^ e).map C).map derivative = ∑ e ∈ Finset.range (p + 1),
          ((C (e.factorial : k)⁻¹ * X ^ e : k[X]) • (A j ^ e).map C).map derivative from
        map_sum (derivative (R := k)).toAddMonoidHom.mapMatrix _ _]
      simp only [hd]
      rw [Finset.sum_range_succ', if_pos rfl, add_zero, Finset.sum_range_succ, ← hp, hz]
      simp
    · ext a b : 1
      simp [G, h]
  have hblocks : ∀ j, (G j).toBlocks₂₁ = 0 ∧
      ∃ G' : Matrix (ι j) (ι j) k[X], G' * (G j).toBlocks₁₁ = 1 := by
    intro j
    have hG0 : (G j).map (eval 0) = 1 := by rw [hev, h1]
    have hb : Matrix.fromBlocks ((G j).toBlocks₁₁.map derivative) ((G j).toBlocks₁₂.map derivative)
          ((G j).toBlocks₂₁.map derivative) ((G j).toBlocks₂₂.map derivative) =
        Matrix.fromBlocks ((G j).toBlocks₁₁ * (A j).toBlocks₁₁.map C)
          ((G j).toBlocks₁₁ * (A j).toBlocks₁₂.map C + (G j).toBlocks₁₂ * (A j).toBlocks₂₂.map C)
          ((G j).toBlocks₂₁ * (A j).toBlocks₁₁.map C)
          ((G j).toBlocks₂₁ * (A j).toBlocks₁₂.map C +
            (G j).toBlocks₂₂ * (A j).toBlocks₂₂.map C) := by
      have h := hG j
      rw [← Matrix.fromBlocks_toBlocks (G j), ← Matrix.fromBlocks_toBlocks (A j), hA j] at h
      simpa [Matrix.fromBlocks_map, Matrix.fromBlocks_multiply] using h
    have e0 := hG0
    rw [← Matrix.fromBlocks_toBlocks (G j), Matrix.fromBlocks_map, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_inj] at e0
    obtain ⟨h11, -, h21, -⟩ := Matrix.fromBlocks_inj.1 hb
    exact ⟨matrix_eq_zero_of_derivative_eq_mul h21 e0.2.2.1,
      exists_leftInverse_of_derivative_eq_mul h11 e0.1⟩
  choose h21 G' hG' using hblocks
  let Y : ∀ j, Matrix (ι j) (κ j) k[X] := fun j =>
    G' j * ((G j).toBlocks₁₂ + (Matrix.of fun a b => y ⟨j, a, b⟩).map C * (G j).toBlocks₂₂)
  let Φ : MvPolynomial (Σ j, ι j × κ j) k →ₐ[k] k[X] :=
    MvPolynomial.aeval fun i => Y i.1 i.2.1 i.2.2
  have hΦ : ∀ j, (genericBlock k j).map Φ = Y j := fun j =>
    Matrix.ext fun a b => by simp [genericBlock, Φ]
  have hY : ∀ j, (G j).toBlocks₁₁ * Y j =
      (G j).toBlocks₁₂ + (Matrix.of fun a b => y ⟨j, a, b⟩).map C * (G j).toBlocks₂₂ := fun j => by
    rw [← Matrix.mul_assoc, mul_eq_one_comm.1 (hG' j), Matrix.one_mul]
  have hval : ∀ (c : k) j, (expLine (A j) (E j) c).toBlocks₂₁ = 0 ∧
      (G' j).map (eval c) * (expLine (A j) (E j) c).toBlocks₁₁ = 1 ∧
      (expLine (A j) (E j) c).toBlocks₁₁ * (Y j).map (eval c) =
        (expLine (A j) (E j) c).toBlocks₁₂ +
          (Matrix.of fun a b => y ⟨j, a, b⟩) * (expLine (A j) (E j) c).toBlocks₂₂ := by
    intro c j
    rw [← hev]
    refine ⟨?_, ?_, ?_⟩
    · exact (congrArg (fun M => Matrix.map M (eval c)) (h21 j)).trans
        (Matrix.map_zero _ eval_zero)
    · have h := congrArg (fun M => Matrix.map M (evalRingHom c)) (hG' j)
      simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
      exact h
    · have h := congrArg (fun M => Matrix.map M (evalRingHom c)) (hY j)
      simp only [Matrix.map_mul, Matrix.map_add _ (map_add (evalRingHom c))] at h
      simp only [Matrix.map_map, Function.comp_def, coe_evalRingHom, eval_C] at h
      exact h
  refine ⟨Φ, fun f => ?_, fun f => derivation_apply_algHom derivative' A hA Φ G h21 hG G' hG'
    (fun j => (Matrix.of fun a b => y ⟨j, a, b⟩).map C)
    (fun j => Matrix.ext fun a b => derivative_C) (fun j => by rw [hΦ]; exact hY j) f,
    fun c j => ⟨(hval c j).1, IsUnit.of_mul_eq_one_right _ (hval c j).2.1, ?_⟩⟩
  · have hh : (Polynomial.aeval (0 : k)).comp Φ = MvPolynomial.aeval y :=
      MvPolynomial.algHom_ext fun ⟨j, a, b⟩ => by
        have h := (hval 0 j).2.2
        rw [h1, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁,
          Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂, Matrix.one_mul,
          zero_add, Matrix.mul_one] at h
        simpa [Φ, coe_aeval_eq_eval] using congrFun (congrFun h a) b
    have := DFunLike.congr_fun hh f
    simpa [coe_aeval_eq_eval, MvPolynomial.aeval_eq_eval] using this
  · convert (hval c j).2.2 using 2
    ext a b
    simp [Φ]

end SatakePackage.GrassmannianChart

open AlgebraicGeometry CategoryTheory HopfAlgebra WithConv

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement _root_.LanglandsStatement.MatrixRealisation

attribute [local instance] DerivedGeometry.sectionsAlgebra

/-- Rows multiplied by an invertible matrix span the same subspace. -/
private theorem span_row_mul {k : Type*} [Field k] {m n : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m k} (hU : IsUnit U) (M : Matrix m n k) :
    Submodule.span k (Set.range (U * M).row) = Submodule.span k (Set.range M.row) := by
  have key : ∀ (V : Matrix m m k) (M : Matrix m n k),
      Submodule.span k (Set.range (V * M).row) ≤ Submodule.span k (Set.range M.row) := by
    intro V M
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    rw [show (V * M).row a = ∑ b, V a b • M.row b from funext fun q => by
      simp [Matrix.mul_apply, Finset.sum_apply]]
    exact sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  obtain ⟨U, rfl⟩ := hU
  refine le_antisymm (key _ _) ?_
  simpa [← Matrix.mul_assoc] using key (↑U⁻¹ : Matrix m m k) ((U : Matrix m m k) * M)

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

omit [CharZero k] in
/-- The matrices of the powers of a form are the powers of its matrix. -/
theorem formMatrix_convPow {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (φ : WithConv (H →ₗ[k] k)) (e : ℕ) :
    FDComod.formMatrix c (φ ^ e) = FDComod.formMatrix c φ ^ e := by
  induction e with
  | zero =>
    ext i j
    rw [pow_zero, pow_zero, FDComod.formMatrix_apply, LinearMap.convOne_apply, hc.2,
      Matrix.one_apply]
    split_ifs <;> simp
  | succ e ih => rw [pow_succ, pow_succ, FDComod.formMatrix_mul hc, ih]

variable (ρ : MatrixRealisation k H) (N : ℕ) {ξ : PointDerivation k H}
  (hξ : ∀ f, ∃ n, (invariantDerivation k H ξ)^[n] f = 0)

/-- **The jets of the line of arcs of a root vector.** -/
theorem map_jetMatrix_rootPoint (s : ℕ) (c : k) (j : Fin ρ.count) {E : ℕ}
    (hE : ∀ a b, (expCurve ξ hξ (ρ.coeff j a b)).natDegree < E) :
    (ρ.jetMatrix j N).map (ArcGroup.jetPoint
        (rootPoint (expCurve ξ hξ) (PowerSeries.C c * PowerSeries.X ^ s) : ArcGroup k H k)
        (2 * N)) =
      ∑ e ∈ Finset.range E, ((e.factorial : k)⁻¹ * c ^ e) •
        slotShift N (FDComod.formMatrix (ρ.coeff j)
          (toConv (PointDerivation.toForm k H ξ)) ^ e) (s * e) := by
  classical
  ext ⟨b, m⟩ ⟨a, m'⟩ : 1
  simp only [Matrix.map_apply, jetMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    slotShift, smul_eq_mul]
  by_cases h : m ≤ m'
  · have hle := Fin.le_def.1 h
    rw [if_pos h, ArcGroup.jetPoint_coordinate _ (by omega)]
    change PowerSeries.coeff _ (Polynomial.aeval
      (PowerSeries.C c * PowerSeries.X ^ s : PowerSeries k) (expCurve ξ hξ (ρ.coeff j a b))) = _
    rw [Polynomial.aeval_eq_sum_range' (hE a b), map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [PowerSeries.coeff_smul, mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, coeff_expCurve, ← formMatrix_convPow (ρ.isComatrix j),
      FDComod.formMatrix_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, mul_ite, mul_zero,
      mul_ite, mul_zero]
    exact if_congr (by omega) (by ring) rfl
  · rw [if_neg h, map_zero]
    refine (Finset.sum_eq_zero fun e _ => ?_).symm
    have hlt := Fin.lt_def.1 (not_le.1 h)
    rw [if_neg (by omega), mul_zero]

variable {ρ N} [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (l : X →+ ℤ) (N)

/-- The closed point of the chart of `t^l` with given coordinates. -/
def cellChartPoint (y : (Σ j, LatticeSlot F l N j × OtherSlot F l N j) → k) :
    (ρ.latticeAmbient N k).left :=
  ρ.frameChart N k (cellColumns_injective F l N) (cellFrame F N)
    (MvPolynomial.pointToPoint (y ∘ cellVariables F l N))

/-- The rows of the chart of `t^l`, numbered. -/
def cellRows (j : Fin ρ.count) : LatticeSlot F l N j ≃ Fin (cellDim F l N j) :=
  Fintype.equivFin _

omit [CharZero k] in
/-- The numbering of the rows undone. -/
theorem equivFin_symm_cellRows (j : Fin ρ.count) (a : LatticeSlot F l N j) :
    (Fintype.equivFin (LatticeSlot F l N j)).symm (cellRows N F l j a) = a :=
  (Fintype.equivFin (LatticeSlot F l N j)).symm_apply_apply a

variable {N}

omit [CharZero k] in
/-- The generic matrix of the chart at a point is the identity and the coordinates. -/
theorem submatrix_pointMatrix_cellColumns
    (y : (Σ j, LatticeSlot F l N j × OtherSlot F l N j) → k) (j : Fin ρ.count) :
    (ρ.pointMatrix (cellColumns F l N) (y ∘ cellVariables F l N) j).submatrix
        (cellRows N F l j)
        (Equiv.sumCompl (InLatticeSlot l (F j).weight N)) =
      Matrix.fromCols (1 : Matrix (LatticeSlot F l N j) (LatticeSlot F l N j) k)
        (Matrix.of fun a b => y ⟨j, a, b⟩) := by
  classical
  ext a (p | q)
  · simp only [Matrix.submatrix_apply, Equiv.sumCompl_apply_inl, MatrixRealisation.pointMatrix,
      Matrix.map_apply, productNormal_cellColumns, equivFin_symm_cellRows,
      Matrix.fromCols_apply_inl, Matrix.one_apply]
    split_ifs <;> simp
  · simp only [Matrix.submatrix_apply, Equiv.sumCompl_apply_inr, MatrixRealisation.pointMatrix,
      Matrix.map_apply, Matrix.fromCols_apply_inr, Matrix.of_apply]
    rw [← MvPolynomial.eval_rename, rename_productNormal_cellColumns, MvPolynomial.eval_X,
      equivFin_symm_cellRows]

variable [Algebra.FiniteType k H]

/-- **The lines of root points are flows of the fields on the chart.** -/
theorem exists_rootFlow {α : X} (hξα : ξ ∈ P.weightSpace α) {s : ℕ} (hs : (s : ℤ) ≤ l α)
    {g : LoopGroup k H k} (hg : ∀ j, ρ.HasNoPolesBelow N j g)
    {y : (Σ j, LatticeSlot F l N j × OtherSlot F l N j) → k}
    (hy : ρ.loopClosedPoint N g = cellChartPoint N F l y) :
    ∃ Φ : MvPolynomial (Σ j, LatticeSlot F l N j × OtherSlot F l N j) k →ₐ[k] Polynomial k,
      (∀ f, (Φ f).eval 0 = MvPolynomial.eval y f) ∧
      (∀ f, Polynomial.derivative (Φ f) =
        Φ (GrassmannianChart.blockField (cellBlock F l N ξ s) f)) ∧
      ∀ c, ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k
          (rootPoint (expCurve ξ hξ) (PowerSeries.C c * PowerSeries.X ^ s)) * g) =
        cellChartPoint N F l fun i => (Φ (MvPolynomial.X i)).eval c := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : Fin ρ.count → ℕ,
      ∀ j a b, (expCurve ξ hξ (ρ.coeff j a b)).natDegree < E j := by
    choose E hE using fun j => (Set.finite_range fun p : Fin (ρ.size j) × Fin (ρ.size j) =>
      (expCurve ξ hξ (ρ.coeff j p.1 p.2)).natDegree).bddAbove
    exact ⟨fun j => E j + 1, fun j a b => Nat.lt_succ_of_le (hE j ⟨(a, b), rfl⟩)⟩
  let A : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) k := fun j =>
    slotShift N ((F j).lieMatrix ξ) s
  have hpow : ∀ j e, A j ^ e = slotShift N (F j).basis 0 *
      slotShift N (FDComod.formMatrix (ρ.coeff j) (toConv (PointDerivation.toForm k H ξ)) ^ e)
        (s * e) * slotShift N (F j).inv 0 := by
    intro j e
    induction e with
    | zero =>
      rw [pow_zero, pow_zero, mul_zero, slotShift_one, mul_one, slotShift_mul_slotShift,
        (F j).inv_mul, zero_add, slotShift_one]
    | succ e ih =>
      rw [pow_succ, ih, show A j = _ from slotShift_lieMatrix F N ξ s j]
      simp only [slotShift_mul_slotShift]
      rw [pow_succ']
      congr 1
      · simp only [← mul_assoc]
        rw [mul_assoc _ (F j).basis (F j).inv, (F j).mul_inv, mul_one]
      · ring
  have hnil : ∀ j, A j ^ E j = 0 := fun j => by
    have h0 : FDComod.formMatrix (ρ.coeff j) (toConv (PointDerivation.toForm k H ξ)) ^ E j = 0 := by
      ext a b
      have h := Polynomial.coeff_eq_zero_of_natDegree_lt (hE j a b)
      rw [coeff_expCurve, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at h
      rw [← formMatrix_convPow (ρ.isComatrix j)]
      exact h.resolve_left (Nat.factorial_ne_zero _)
    rw [hpow, h0]
    simp [show slotShift N (0 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k) (s * E j) = 0 from
      Matrix.ext fun p q => by simp [slotShift]]
  have hblock : ∀ j e, cellBlock F l N ξ s j ^ e =
      (A j ^ e).submatrix (Equiv.sumCompl (InLatticeSlot l (F j).weight N))
          (Equiv.sumCompl (InLatticeSlot l (F j).weight N)) := fun j e => by
    induction e with
    | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
    | succ e ih => rw [pow_succ, pow_succ, ih, cellBlock, Matrix.submatrix_mul_equiv]
  obtain ⟨Φ, h0, hd, hc⟩ := GrassmannianChart.exists_flow (cellBlock F l N ξ s)
    (cellBlock_toBlocks₂₁ F l N hξα hs) E
    (fun j => by rw [hblock, hnil]; rfl) y
  refine ⟨Φ, h0, hd, fun c => ?_⟩
  set h : ArcGroup k H k :=
    rootPoint (expCurve ξ hξ) (PowerSeries.C c * PowerSeries.X ^ s)
  refine (ρ.loopClosedPoint_eq_frameChart_iff _ _ _ _).2 fun j => ?_
  obtain ⟨h21, hunit, hY⟩ := hc c j
  have hwin := (ρ.loopClosedPoint_eq_frameChart_iff _ _ g _).1 hy j
  set My := ρ.pointMatrix (cellColumns F l N) (y ∘ cellVariables F l N) j with hMy
  set MY := ρ.pointMatrix (cellColumns F l N)
    ((fun i => (Φ (MvPolynomial.X i)).eval c) ∘ cellVariables F l N) j with hMY
  set S : Matrix (ρ.Slots j N) (ρ.Slots j N) k := slotShift N (F j).basis 0 with hS
  change ρ.window N (ArcGroup.toLoopGroup k H k h * g) j =
    Submodule.span k (Set.range (MY * S).row)
  change ρ.window N g j = Submodule.span k (Set.range (My * S).row) at hwin
  set Gf := GrassmannianChart.expLine (A j) (E j) c with hGf
  have hjet : S * (ρ.jetMatrix j N).map (ArcGroup.jetPoint h (2 * N)) = Gf * S := by
    rw [map_jetMatrix_rootPoint ρ N hξ s c j (hE j), hGf, GrassmannianChart.expLine,
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hpow, Matrix.mul_assoc _ (slotShift N (F j).inv 0),
      show slotShift N (F j).inv 0 * S = 1 by
        rw [hS, slotShift_mul_slotShift, (F j).mul_inv, zero_add, slotShift_one],
      Matrix.mul_one]
  have hGblock : Gf.submatrix (Equiv.sumCompl (InLatticeSlot l (F j).weight N))
      (Equiv.sumCompl (InLatticeSlot l (F j).weight N)) =
      GrassmannianChart.expLine (cellBlock F l N ξ s j) (E j) c := by
    ext p q
    simp [hGf, GrassmannianChart.expLine, Matrix.sum_apply, hblock]
  let σ := cellRows N F l j
  set G := GrassmannianChart.expLine (cellBlock F l N ξ s j) (E j) c
  have hprod : My * Gf = G.toBlocks₁₁.submatrix σ.symm σ.symm * MY := by
    have h1 : (My * Gf).submatrix σ (Equiv.sumCompl (InLatticeSlot l (F j).weight N)) =
        G.toBlocks₁₁ * MY.submatrix σ (Equiv.sumCompl (InLatticeSlot l (F j).weight N)) := by
      rw [← Matrix.submatrix_mul_equiv My Gf σ (Equiv.sumCompl (InLatticeSlot l (F j).weight N))
          (Equiv.sumCompl (InLatticeSlot l (F j).weight N)), hGblock,
        hMy, hMY, submatrix_pointMatrix_cellColumns, submatrix_pointMatrix_cellColumns]
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks G]
      rw [Matrix.fromCols_mul_fromBlocks, h21, Matrix.mul_zero, add_zero, Matrix.one_mul,
        Matrix.one_mul, Matrix.mul_fromCols, Matrix.mul_one, hY]
    have h2 := congrArg (fun M =>
        Matrix.submatrix M σ.symm (Equiv.sumCompl (InLatticeSlot l (F j).weight N)).symm) h1
    simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h2
    rw [h2, ← Matrix.submatrix_mul_equiv _ _ σ.symm σ.symm, Matrix.submatrix_submatrix,
      Equiv.self_comp_symm, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rw [ρ.window_arc_mul N j (hg j) h, hwin, Submodule.map_span, ← Set.range_comp,
    show (((ρ.jetMatrix j N).map (ArcGroup.jetPoint h (2 * N))).vecMulLinear ∘ (My * S).row) =
      (My * S * (ρ.jetMatrix j N).map (ArcGroup.jetPoint h (2 * N))).row from rfl,
    Matrix.mul_assoc, hjet, ← Matrix.mul_assoc, hprod, Matrix.mul_assoc]
  exact span_row_mul ((Matrix.isUnit_submatrix_equiv σ.symm σ.symm).2 hunit) _

end SatakePackage.LanglandsStatement.MatrixRealisation
