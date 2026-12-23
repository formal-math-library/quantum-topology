import Canon.Lemmas.LanglandsSatake.Fibre.FrameIndependence
import Canon.Lemmas.LanglandsSatake.Fibre.PolynomialLoop
import Canon.Lemmas.LanglandsStatement.Satake.CellChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ChartFrame
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.SectionCoefficients
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellAttractor

/-!
# The charts at the translations

In a basis of weights the classes of `t ^ l t⁻¹ k[t⁻¹]ⁿ` are the slots below the weights, so the
big-cell chart at `t ^ l` has a polynomial frame whose row `b`, in these coordinates, has degree
at most `e b = l χ_b + N` with leading coefficient the unit vector, identically on the chart.  So
the rows near frames are independent over the whole chart times the line, and every point of a
loop of level `N` lies in one of these finitely many charts.

## Main definitions

* `LanglandsSatake.weightDegree`, `LanglandsSatake.weightPolynomial`: degrees and frame.

## Main results

* `LanglandsSatake.mem_oppositeClasses_loopPoint_iff`: the complement in weight coordinates.
* `LanglandsSatake.coeff_weightPolynomial`: the leading coefficients.
* `LanglandsSatake.chartFrame_mul_weightColumns`: the columns of the chart.
* `LanglandsSatake.exists_loop_weightPolynomial`: the values of the frame.
* `LanglandsSatake.exists_cellOpen_of_isBounded`, `LanglandsSatake.exists_cellOpen_of_mem_closure`:
  the charts cover.
-/

noncomputable section

open Matrix LaurentSeries LanglandsStatement SatakePackage.LanglandsStatement HopfAlgebra

open AlgebraicGeometry (LoopGroup ArcGroup)

open LanglandsStatement.MatrixRealisation (cellColumns cellFrame cellDim cellOpen weight_bounds
  cellColumns_injective)

universe u

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Constant

variable {k : Type u} [Field k] {n : ℕ}

/-- Coefficients of a constant multiple. -/
theorem coeff_algebraMap_mul (c : k) (x : LaurentSeries k) (m : ℤ) :
    (algebraMap k (LaurentSeries k) c * x).coeff m = c * x.coeff m := by
  rw [show algebraMap k (LaurentSeries k) c = HahnSeries.single 0 c by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
    simp]
  simp

/-- Coefficients after a constant change of coordinates. -/
theorem coeff_map_algebraMap_mulVec (A : Matrix (Fin n) (Fin n) k)
    (v : Fin n → LaurentSeries k) (b : Fin n) (m : ℤ) :
    ((A.map (algebraMap k (LaurentSeries k)) *ᵥ v) b).coeff m = ∑ a, A b a * (v a).coeff m := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, HahnSeries.coeff_sum,
    coeff_algebraMap_mul]

/-- A constant invertible change of coordinates keeps the vanishing of coefficients. -/
theorem coeff_eq_zero_iff_map_mulVec {S S' : Matrix (Fin n) (Fin n) k} (h : S * S' = 1)
    (v : Fin n → LaurentSeries k) (m : ℤ) :
    (∀ a, (v a).coeff m = 0) ↔
      ∀ b, ((S'.map (algebraMap k (LaurentSeries k)) *ᵥ v) b).coeff m = 0 := by
  refine ⟨fun h0 b => ?_, fun h0 a => ?_⟩
  · rw [coeff_map_algebraMap_mulVec]
    exact Finset.sum_eq_zero fun a _ => by rw [h0, mul_zero]
  · have hv : v = S.map (algebraMap k (LaurentSeries k)) *ᵥ
        (S'.map (algebraMap k (LaurentSeries k)) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
    rw [hv, coeff_map_algebraMap_mulVec]
    exact Finset.sum_eq_zero fun b _ => by rw [h0, mul_zero]

end Constant

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  (ρ : MatrixRealisation k H) (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))
  {N : ℕ} {l : X →+ ℤ} {j : Fin ρ.count}

/-- Translations in a basis of weights. -/
theorem inv_map_mul_matrix_loopPoint (l : X →+ ℤ) :
    (F j).inv.map (algebraMap k (LaurentSeries k)) * ρ.matrix (P.loopPoint l) j =
      (Matrix.diagonal fun a => HahnSeries.single (l ((F j).weight a)) (1 : k)) *
        (F j).inv.map (algebraMap k (LaurentSeries k)) := by
  rw [← (F j).pointMatrix_loopPoint, FDComod.WeightFrame.pointMatrix, Matrix.mul_assoc,
    FDComod.WeightFrame.mul_inv_map, Matrix.mul_one]
  rfl

include F in
/-- A polynomial loop: translations. -/
theorem matrix_loopPoint_mem_laurentPolynomials (l : X →+ ℤ) (a c : Fin (ρ.size j)) :
    ρ.matrix (P.loopPoint l) j a c ∈ laurentPolynomials k := by
  have e := congrArg ((F j).basis.map (algebraMap k (LaurentSeries k)) * ·)
    (inv_map_mul_matrix_loopPoint ρ F l)
  rw [← Matrix.mul_assoc, (F j).mul_inv_map, Matrix.one_mul] at e
  rw [e, Matrix.mul_apply]
  refine Subalgebra.sum_mem _ fun b _ =>
    Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  rw [Matrix.diagonal_mul]
  exact Subalgebra.mul_mem _ (single_mem_laurentPolynomials _ _) (Subalgebra.algebraMap_mem _ _)

/-- **The opposite classes at a translation**: the slots below the weight. -/
theorem mem_oppositeClasses_loopPoint_iff (hl : ρ.IsBounded N (P.loopPoint l))
    {w : ρ.Slots j N → k} :
    w ∈ oppositeClasses ρ (P.loopPoint l) N j ↔
      ∀ p, InLatticeSlot l (F j).weight N p → (w ᵥ* LanglandsStatement.slotShift N (F j).inv 0) p =
          0 := by
  have hcoord : ∀ (v : Fin (ρ.size j) → LaurentSeries k) (p : ρ.Slots j N),
      (windowClass ρ N j v ᵥ* LanglandsStatement.slotShift N (F j).inv 0) p =
        (((F j).inv.map (algebraMap k (LaurentSeries k)) *ᵥ v) p.down.1).coeff
          ((p.down.2.1 : ℤ) - N) := by
    intro v p
    rw [coeff_map_algebraMap_mulVec, Matrix.vecMul, dotProduct, ← Equiv.ulift.symm.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single p.down.2 (fun q _ hq => ?_) (by simp)]
    · simp [windowClass_apply, LanglandsStatement.slotShift, mul_comm]
    · simp [LanglandsStatement.slotShift, Fin.val_inj, Ne.symm hq]
  have hpolar : ∀ v : Fin (ρ.size j) → LaurentSeries k,
      (∀ a (m : ℤ), 0 ≤ m → ((ρ.matrix (P.loopPoint l)⁻¹ j *ᵥ v) a).coeff m = 0) ↔
        ∀ b (m : ℤ), l ((F j).weight b) ≤ m →
          (((F j).inv.map (algebraMap k (LaurentSeries k)) *ᵥ v) b).coeff m = 0 := by
    intro v
    have hd : ∀ b (m : ℤ), (((F j).inv.map (algebraMap k (LaurentSeries k)) *ᵥ
        (ρ.matrix (P.loopPoint l)⁻¹ j *ᵥ v)) b).coeff m =
        (((F j).inv.map (algebraMap k (LaurentSeries k)) *ᵥ v) b).coeff
            (m + l ((F j).weight b)) := by
      intro b m
      rw [← P.loopPoint_neg, Matrix.mulVec_mulVec, inv_map_mul_matrix_loopPoint,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      have e := HahnSeries.coeff_single_mul_add (r := (1 : k))
        (x := ((F j).inv.map (algebraMap k (LaurentSeries k)) *ᵥ v) b)
        (a := m + l ((F j).weight b)) (b := -l ((F j).weight b))
      rwa [add_neg_cancel_right, one_mul] at e
    constructor
    · intro h b m hm
      have := (coeff_eq_zero_iff_map_mulVec (F j).mul_inv _ (m - l ((F j).weight b))).1
        (fun a => h a _ (by omega)) b
      rwa [hd, sub_add_cancel] at this
    · intro h a m hm
      refine (coeff_eq_zero_iff_map_mulVec (F j).mul_inv _ m).2 (fun b => ?_) a
      rw [hd]
      exact h b _ (by omega)
  constructor
  · rintro ⟨v, hv, rfl⟩ p hp
    rw [hcoord]
    have hp' : l ((F j).weight p.down.1) + N ≤ (p.down.2 : ℕ) := hp
    exact (hpolar v).1 hv.2 _ _ (by omega)
  · intro h
    refine ⟨windowVec N fun q => w ⟨q⟩, ⟨windowVec_mem_bound _, (hpolar _).2 fun b m hm => ?_⟩,
      funext fun p => congrFun (truncate_windowVec fun q => w ⟨q⟩) p.down⟩
    by_cases hm' : m < (N : ℤ)
    · have hlo := (weight_bounds F l hl j b).1
      have hs : (m + N).toNat < 2 * N := by omega
      have := h ⟨b, ⟨(m + N).toNat, hs⟩⟩
          (show l ((F j).weight b) + N ≤ ((m + N).toNat : ℕ) by omega)
      rw [← show windowClass ρ N j (windowVec N fun q => w ⟨q⟩) = w from
        funext fun p => congrFun (truncate_windowVec fun q => w ⟨q⟩) p.down, hcoord] at this
      rwa [show (((m + N).toNat : ℕ) : ℤ) - N = m by omega] at this
    · rw [coeff_map_algebraMap_mulVec]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [coeff_windowVec_of_not_mem _ _ (Or.inr (not_lt.1 hm')), mul_zero]

variable {d : ρ.AmbientDim N} (J : ∀ i, Fin (d i) → ρ.Slots i N)
  (G : ∀ i, Matrix.GeneralLinearGroup (ρ.Slots i N) k)

/-- **In weight coordinates the leading coefficient of the chart is constant.** -/
theorem sum_inv_mul_columnCoefficient (hl : ρ.IsBounded N (P.loopPoint l))
    (b c : Fin (ρ.size j)) {m : ℤ} (hm : l ((F j).weight b) ≤ m) :
    ∑ a, MvPolynomial.C ((F j).inv b a) * columnCoefficient ρ J G j hl le_rfl a c m =
      MvPolynomial.C (if m = l ((F j).weight b) then (F j).inv b c else 0) := by
  classical
  have hg : ∑ a, (F j).inv b a * (ρ.matrix (P.loopPoint l) j a c).coeff m =
      if m = l ((F j).weight b) then (F j).inv b c else 0 := by
    have h := congrArg (HahnSeries.coeff · m) (congrFun (congrFun
      (inv_map_mul_matrix_loopPoint ρ F l) b) c)
    rw [Matrix.mul_apply, HahnSeries.coeff_sum, Matrix.diagonal_mul, Matrix.map_apply] at h
    simp only [Matrix.map_apply, coeff_algebraMap_mul] at h
    rw [h, mul_comm, coeff_algebraMap_mul, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hlift : ∀ z, ∑ a, (F j).inv b a *
      ((oppositeLift ρ (P.loopPoint l) N j hl le_rfl z) a).coeff m = 0 := by
    intro z
    rw [← coeff_map_algebraMap_mulVec]
    have hv := oppositeLift_mem ρ j hl le_rfl z
    by_cases hm' : m < (N : ℤ)
    · have hlo := (weight_bounds F l hl j b).1
      have hs : (m + N).toNat < 2 * N := by omega
      have := (mem_oppositeClasses_loopPoint_iff ρ F hl).1 ⟨_, hv, rfl⟩
        ⟨b, ⟨(m + N).toNat, hs⟩⟩ (show l ((F j).weight b) + N ≤ ((m + N).toNat : ℕ) by omega)
      rw [Matrix.vecMul, dotProduct, ← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type] at this
      rw [coeff_map_algebraMap_mulVec, ← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single ⟨(m + N).toNat, hs⟩ (fun q _ hq => ?_) (by simp)]
      · have hmN : (((m + N).toNat : ℕ) : ℤ) - N = m := by omega
        simp only [windowClass_apply, LanglandsStatement.slotShift, Matrix.of_apply, add_zero,
          Equiv.ulift_symm_apply, if_true, hmN]
        exact mul_comm _ _
      · simp [LanglandsStatement.slotShift, Fin.val_inj, Ne.symm hq]
    · have hd : ∀ b', (((F j).inv.map (algebraMap k (LaurentSeries k)) *ᵥ
          (ρ.matrix (P.loopPoint l)⁻¹ j *ᵥ oppositeLift ρ (P.loopPoint l) N j hl le_rfl z))
            b').coeff (m - l ((F j).weight b)) = 0 :=
        (coeff_eq_zero_iff_map_mulVec (F j).mul_inv _ _).1 fun a => hv.2 a _ (by omega)
      have := hd b
      rw [← P.loopPoint_neg, Matrix.mulVec_mulVec, inv_map_mul_matrix_loopPoint,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at this
      have e := HahnSeries.coeff_single_mul_add (r := (1 : k))
        (x := ((F j).inv.map (algebraMap k (LaurentSeries k)) *ᵥ
          oppositeLift ρ (P.loopPoint l) N j hl le_rfl z) b)
        (a := m) (b := -l ((F j).weight b))
      rw [← sub_eq_add_neg, one_mul] at e
      rw [← e]
      exact this
  simp only [columnCoefficient, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [← hg, map_sum, Finset.sum_comm]
  simp only [← map_mul]
  refine sub_eq_self.2 (Finset.sum_eq_zero fun p _ => ?_)
  simp only [mul_left_comm (MvPolynomial.C ((F j).inv b _)), ← map_mul]
  rw [← Finset.mul_sum, ← map_sum, hlift, map_zero, mul_zero]

include F in
/-- Above the level the coefficients of the chart vanish. -/
theorem columnCoefficient_eq_zero (hl : ρ.IsBounded N (P.loopPoint l))
    (a c : Fin (ρ.size j)) {m : ℤ} (hm : (N : ℤ) < m) :
    columnCoefficient ρ J G j hl le_rfl a c m = 0 := by
  classical
  have h0 : ∀ b, ∑ a', MvPolynomial.C ((F j).inv b a') *
      columnCoefficient ρ J G j hl le_rfl a' c m = 0 := fun b => by
    have := (weight_bounds F l hl j b).2
    rw [sum_inv_mul_columnCoefficient ρ F J G hl b c (by omega), if_neg (by omega), map_zero]
  calc columnCoefficient ρ J G j hl le_rfl a c m
      = ∑ a', MvPolynomial.C (((F j).basis * (F j).inv) a a') *
          columnCoefficient ρ J G j hl le_rfl a' c m := by
        simp [(F j).mul_inv, Matrix.one_apply]
    _ = ∑ b, MvPolynomial.C ((F j).basis a b) * ∑ a', MvPolynomial.C ((F j).inv b a') *
          columnCoefficient ρ J G j hl le_rfl a' c m := by
        simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
    _ = 0 := Finset.sum_eq_zero fun b _ => by rw [h0, mul_zero]

/-- The degrees of the frame at a translation. -/
def weightDegree (N : ℕ) (l : X →+ ℤ) (j : Fin ρ.count) (b : Fin (ρ.size j)) : ℕ :=
  (l ((F j).weight b) + N).toNat

/-- The polynomial frame of the chart at a translation. -/
def weightPolynomial (hl : ρ.IsBounded N (P.loopPoint l)) (j : Fin ρ.count) :
    Matrix (Fin (ρ.size j)) (Fin (ρ.size j))
      (Polynomial (ChartRing ρ (cellColumns F l N))) :=
  Matrix.of fun a c => ∑ i ∈ Finset.range (2 * N + 1), Polynomial.monomial i
    (columnCoefficient ρ (cellColumns F l N) (cellFrame F N) j hl le_rfl a c ((i : ℤ) - N))

theorem natCast_weightDegree (hl : ρ.IsBounded N (P.loopPoint l)) (b : Fin (ρ.size j)) :
    (weightDegree ρ F N l j b : ℤ) = l ((F j).weight b) + N :=
  Int.toNat_of_nonneg (by have := (weight_bounds F l hl j b).1; omega)

theorem weightDegree_le (hl : ρ.IsBounded N (P.loopPoint l)) (b : Fin (ρ.size j)) :
    weightDegree ρ F N l j b ≤ 2 * N := by
  have := natCast_weightDegree ρ F hl b
  have := (weight_bounds F l hl j b).2
  omega

/-- The slots of degree at least the weight are columns. -/
theorem mem_range_cellColumns_of_le (hl : ρ.IsBounded N (P.loopPoint l)) {b : Fin (ρ.size j)}
    {i : Fin (2 * N)} (hi : weightDegree ρ F N l j b ≤ i) :
    (b, i) ∈ Set.range fun r => (cellColumns F l N j r).down := by
  have := natCast_weightDegree ρ F hl b
  obtain ⟨r, hr⟩ : (⟨b, i⟩ : ρ.Slots j N) ∈ Set.range (cellColumns F l N j) := by
    by_contra h
    exact (MatrixRealisation.not_mem_range_cellColumns_iff F l N).1 h
      (show l ((F j).weight b) + N ≤ ((i : ℕ) : ℤ) by omega)
  exact ⟨r, by simp [hr]⟩

/-- The columns are such slots. -/
theorem weightDegree_le_cellColumns (hl : ρ.IsBounded N (P.loopPoint l))
    (r : Fin (cellDim F l N j)) :
    weightDegree ρ F N l j (cellColumns F l N j r).down.1 ≤ (cellColumns F l N j r).down.2 := by
  have h : InLatticeSlot l (F j).weight N (cellColumns F l N j r) := by
    by_contra h
    exact (MatrixRealisation.not_mem_range_cellColumns_iff F l N).2 h ⟨r, rfl⟩
  have := natCast_weightDegree ρ F hl (cellColumns F l N j r).down.1
  change l _ + N ≤ _ at h
  omega

/-- The complement cuts out the columns. -/
theorem mem_oppositeClasses_iff_cellColumns (hl : ρ.IsBounded N (P.loopPoint l))
    (w : ρ.Slots j N → k) :
    w ∈ oppositeClasses ρ (P.loopPoint l) N j ↔ ∀ i, (w ᵥ*
      (↑(cellFrame F N j)⁻¹ : Matrix (ρ.Slots j N) (ρ.Slots j N) k)) (cellColumns F l N j i) =
          0 := by
  rw [mem_oppositeClasses_loopPoint_iff ρ F hl]
  refine ⟨fun h i => h _ ?_, fun h p hp => ?_⟩
  · by_contra h'
    exact (MatrixRealisation.not_mem_range_cellColumns_iff F l N).2 h' ⟨i, rfl⟩
  · obtain ⟨i, rfl⟩ : p ∈ Set.range (cellColumns F l N j) := by
      by_contra h'
      exact (MatrixRealisation.not_mem_range_cellColumns_iff F l N).1 h' hp
    exact h i

/-- The coefficients of the frame. -/
theorem coeff_weightPolynomial_apply (hl : ρ.IsBounded N (P.loopPoint l))
    (a c : Fin (ρ.size j)) (i : ℕ) :
    (weightPolynomial ρ F hl j a c).coeff i =
      columnCoefficient ρ (cellColumns F l N) (cellFrame F N) j hl le_rfl a c ((i : ℤ) - N) := by
  classical
  simp only [weightPolynomial, Matrix.of_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (columnCoefficient_eq_zero ρ F _ _ hl a c (by omega)).symm

/-- **The leading coefficients of the frame are the unit vectors on the whole chart.** -/
theorem coeff_weightPolynomial (hl : ρ.IsBounded N (P.loopPoint l))
    (b c : Fin (ρ.size j)) (i : ℕ) (hi : weightDegree ρ F N l j b ≤ i) :
    ((((F j).inv.map (MvPolynomial.C : k →+* ChartRing ρ (cellColumns F l N))).map Polynomial.C *
      weightPolynomial ρ F hl j *
      ((F j).basis.map (MvPolynomial.C : k →+* ChartRing ρ (cellColumns F l N))).map
        Polynomial.C) b c).coeff i =
      if i = weightDegree ρ F N l j b ∧ b = c then 1 else 0 := by
  classical
  have hb := natCast_weightDegree ρ F hl b
  have h1 : ∑ u, (F j).inv b u * (F j).basis u c = if b = c then 1 else 0 := by
    rw [← Matrix.mul_apply, (F j).inv_mul, Matrix.one_apply]
  have h2 : ∑ u, (MvPolynomial.C ((F j).inv b u) : ChartRing ρ (cellColumns F l N)) *
      MvPolynomial.C ((F j).basis u c) = if b = c then 1 else 0 := by
    rw [← map_one (MvPolynomial.C : k →+* ChartRing ρ (cellColumns F l N)),
      ← map_zero (MvPolynomial.C : k →+* ChartRing ρ (cellColumns F l N)), ← apply_ite, ← h1,
      map_sum]
    simp only [map_mul]
  simp only [Matrix.mul_apply, Matrix.map_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Finset.sum_mul, coeff_weightPolynomial_apply]
  rw [Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm,
    Finset.sum_congr rfl fun u _ => congrArg (· * _) (sum_inv_mul_columnCoefficient ρ F
      (cellColumns F l N) (cellFrame F N) hl b u (show l _ ≤ (i : ℤ) - N by omega))]
  by_cases hie : i = weightDegree ρ F N l j b
  · rw [Finset.sum_congr rfl fun u _ => by
      rw [if_pos (show (i : ℤ) - N = l ((F j).weight b) by omega)], h2]
    simp [hie]
  · rw [Finset.sum_eq_zero fun u _ => by
      rw [if_neg (show ¬(i : ℤ) - N = l ((F j).weight b) by omega), map_zero, zero_mul]]
    simp [hie]

/-- The constant change of coordinates on the chart. -/
theorem map_basis_mul_map_inv :
    (F j).basis.map (MvPolynomial.C : k →+* ChartRing ρ (cellColumns F l N)) *
      (F j).inv.map (MvPolynomial.C : k →+* ChartRing ρ (cellColumns F l N)) = 1 := by
  rw [← Matrix.map_mul, (F j).mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **The weight columns invert the universal matrix of the chart.** -/
theorem chartFrame_mul_weightColumns :
    (chartFrame ρ (cellColumns F l N) (cellFrame F N) j).submatrix id ULift.up *
      weightColumns ((F j).inv.map (MvPolynomial.C : k →+* ChartRing ρ (cellColumns F l N)))
        (fun i => (cellColumns F l N j i).down) = 1 := by
  classical
  set J := cellColumns F l N
  have e : weightColumns ((F j).inv.map (MvPolynomial.C : k →+* ChartRing ρ J))
      (fun i => (J j i).down) =
      (((↑(cellFrame F N j)⁻¹ : Matrix (ρ.Slots j N) (ρ.Slots j N) k).map
        (MvPolynomial.C : k →+* ChartRing ρ J)).submatrix id (J j)).submatrix ULift.up id := by
    ext q i
    simp only [weightColumns, Matrix.of_apply, Matrix.submatrix_apply, Matrix.map_apply, id,
      cellFrame, Units.inv_mk, LanglandsStatement.slotShift, Nat.add_zero, Fin.val_inj]
    by_cases h : q.2 = (J j i).down.2
    · simp [h]
    · simp [h, Ne.symm h]
  rw [e, ← Matrix.submatrix_mul _ _ id ULift.up id ⟨ULift.up_injective, ULift.up_surjective⟩,
    Matrix.submatrix_id_id, chartFrame, ← Matrix.submatrix_id_id
      (Grassmannian.productNormal J k j * _),
    ← Matrix.submatrix_mul _ _ id id (J j) Function.bijective_id, Matrix.mul_assoc,
    ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  exact Grassmannian.productNormal_submatrix (cellColumns_injective F l N) j

/-- **The slice rows of the chart have a right inverse over every algebra of the chart**, for
all moduli. -/
theorem exists_rightInverse_weightSliceRows (hl : ρ.IsBounded N (P.loopPoint l)) {A : Type u}
    [CommRing A] (φ : ChartRing ρ (cellColumns F l N) →+* A) {h f : Polynomial A} {a : ℕ}
    (hh : h.Monic) (hN : h.natDegree = N) (hf : f.Monic) (ha : f.natDegree = a) :
    ∃ E : Matrix (Fin (ρ.size j) × Fin (2 * (N + a)))
        (Fin (ρ.size j) × Fin (2 * a) ⊕ Fin (cellDim F l N j)) A,
      Matrix.fromRows
        (sliceRows hh hf N a ((weightPolynomial ρ F hl j).map (Polynomial.map φ))
          (((chartFrame ρ (cellColumns F l N) (cellFrame F N) j).submatrix id ULift.up).map φ)
          (weightColumns (((F j).inv.map MvPolynomial.C).map φ)
            (fun i => (cellColumns F l N j i).down)))
        (sliceUpper hh f N a
          (((chartFrame ρ (cellColumns F l N) (cellFrame F N) j).submatrix id ULift.up).map φ)
          (weightColumns (((F j).inv.map MvPolynomial.C).map φ)
            (fun i => (cellColumns F l N j i).down))) * E = 1 := by
  have e : ∀ T : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (ChartRing ρ (cellColumns F l N)),
      (T.map φ).map Polynomial.C = (T.map Polynomial.C).map (Polynomial.mapRingHom φ) := fun T => by
    ext u v : 1
    simp
  refine exists_rightInverse_sliceRows (S := ((F j).basis.map MvPolynomial.C).map φ)
    (e := weightDegree ρ F N l j) hh hN hf ha ?_ (fun b => weightDegree_le ρ F hl b)
    (fun b i hi => mem_range_cellColumns_of_le ρ F hl hi)
    (fun r => weightDegree_le_cellColumns ρ F hl r) (fun b c i hi => ?_) ?_
  · rw [← Matrix.map_mul, map_basis_mul_map_inv ρ F, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [e, e, ← Polynomial.coe_mapRingHom, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply,
      Polynomial.coe_mapRingHom, Polynomial.coeff_map, coeff_weightPolynomial ρ F hl b c i hi,
      apply_ite φ, map_one, map_zero]
  · rw [← map_weightColumns, ← Matrix.map_mul, chartFrame_mul_weightColumns ρ F,
      Matrix.map_one _ (map_zero _) (map_one _)]

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG in
/-- **The frame at the points of loops is that of polynomial loops with the same class.** -/
theorem exists_loop_weightPolynomial (hl : ρ.IsBounded N (P.loopPoint l))
    (x : Grassmannian.ProductVariables (cellColumns F l N) → k) {γ : LoopGroup k H k}
    (hγ : ρ.IsBounded N γ)
    (hx : ρ.loopClosedPoint N γ = ρ.frameChart N k (cellColumns_injective F l N) (cellFrame F N)
      (MvPolynomial.pointToPoint x)) :
    ∃ y ∈ polynomialLoops k H, ρ.IsBounded N y ∧
      (∃ η : ArcGroup k H k, γ = y * ArcGroup.toLoopGroup k H k η) ∧
      ∀ j, scaledFrame N ((weightPolynomial ρ F hl j).map (Polynomial.map (MvPolynomial.eval x))) =
          ρ.matrix y j ∧
        frameWindow (((Polynomial.X : Polynomial k) ^ N) ^ 2) (2 * N)
            ((weightPolynomial ρ F hl j).map (Polynomial.map (MvPolynomial.eval x))) =
          Submodule.span k (Set.range ((ρ.pointMatrix (cellColumns F l N) x j *
            (cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)).submatrix id
                ULift.up).row) := by
  classical
  obtain ⟨-, -, -, -, -, n, -, -, μ, -, -, -, -, -, -, -, -, -, -, -, hμ⟩ :=
    P.exists_latticeModel hG
  rw [ρ.loopClosedPoint_eq_frameChart_iff (cellColumns_injective F l N)] at hx
  obtain ⟨y, ⟨η, hη⟩, hyN, hpol, hwy, hcoef, -⟩ :=
    exists_loop_sectionRow ρ (cellColumns F l N) (cellFrame F N) hl le_rfl hμ
      (cellColumns_injective F l N)
      (fun j w => mem_oppositeClasses_iff_cellColumns ρ F hl w) x hγ hx
  have hpoly : polarSubalgebra k ≤ laurentPolynomials k := fun r hr => ⟨0, hr⟩
  have hygp : (P.loopPoint l)⁻¹ * y ∈ polynomialLoops k H := mem_polynomialLoops_of_matrix ρ
    (fun j a c => hpoly (hpol j a c).1) fun j a c => hpoly (hpol j a c).2
  have hlp : P.loopPoint l ∈ polynomialLoops k H := mem_polynomialLoops_of_matrix ρ
    (fun _ => matrix_loopPoint_mem_laurentPolynomials ρ F l) fun _ a c => by
      rw [← P.loopPoint_neg]
      exact matrix_loopPoint_mem_laurentPolynomials ρ F (-l) a c
  have hy : y ∈ polynomialLoops k H :=
    mul_inv_cancel_left (P.loopPoint l) y ▸ mul_mem hlp hygp
  refine ⟨y, hy, hyN, ⟨η⁻¹, by rw [map_inv, hη]; group⟩, fun j => ?_⟩
  have hBx : scaledFrame N ((weightPolynomial ρ F hl j).map
      (Polynomial.map (MvPolynomial.eval x))) = ρ.matrix y j := by
    refine Matrix.ext fun a c => HahnSeries.ext (funext fun i => ?_)
    simp only [scaledFrame, Matrix.map_apply, scaledSeries_coeff, Polynomial.coeff_map,
      coeff_weightPolynomial_apply, hcoef]
    split_ifs with h1
    · rw [show ((i - -(N : ℤ)).toNat : ℤ) - N = i by omega]
    · exact (((ρ.isBounded_iff N).1 hyN j).1 a c i (by omega)).symm
  refine ⟨hBx, (frameWindow_eq_window ρ hyN j hBx).trans ?_⟩
  rw [hwy, hx, Submodule.map_span, ← Set.range_comp]
  rfl

include hG in
/-- **The charts at the translations of level `N` cover the points of level `N`.** -/
theorem exists_cellOpen_of_isBounded {γ : LoopGroup k H k} (hγ : ρ.IsBounded N γ) :
    ∃ l : X →+ ℤ, ρ.IsBounded N (P.loopPoint l) ∧
      ρ.loopClosedPoint N γ ∈ cellOpen F l N := by
  obtain ⟨γ₀, hγ₀, -⟩ := P.exists_separating_cocharacter hG (S := ∅) Set.finite_empty
  obtain ⟨ν, u, hu, hgu⟩ :=
    P.exists_mem_semiInfiniteOrbit hG
        (AlgebraicGeometry.loopQuotientPoint k H (CommAlgCat.of k k) γ)
  have hraise := fun j => (F j).isRaising_pointMatrix hG (ρ.isComatrix j) hγ₀ hu
  have hb : ρ.IsBounded N (u * P.loopPoint ν) := ρ.isBounded_of_class_eq hG P hgu.symm hγ
  choose B h1 h0 _ hspan using fun j => MatrixRealisation.exists_cellMatrix F hraise hb j
  refine ⟨ν, MatrixRealisation.isBounded_loopPoint_of_isRaising F hraise hb, ?_⟩
  rw [(ρ.loopClosedPoint_eq_iff_class hG P hγ hb).2 hgu.symm]
  exact ⟨_, (MatrixRealisation.loopClosedPoint_eq_chart_of_cellMatrix F
    (cellColumns_injective F ν N)
    (fun j p => ⟨fun h => by_contra fun h' =>
      (MatrixRealisation.not_mem_range_cellColumns_iff F ν N).2 h' h,
      fun h => by_contra fun h' =>
      (MatrixRealisation.not_mem_range_cellColumns_iff F ν N).1 h' h⟩) B h1 h0 hspan).symm⟩

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints in
include hG in
/-- They cover the closure of the points of level `N`. -/
theorem exists_cellOpen_of_mem_closure {v : (ρ.latticeAmbient N k).left}
    (hv : v ∈ closure (ρ.levelPoints N Set.univ)) :
    ∃ l : X →+ ℤ, ρ.IsBounded N (P.loopPoint l) ∧ v ∈ cellOpen F l N := by
  classical
  by_contra hne
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  let U : Set (ρ.latticeAmbient N k).left :=
    ⋃ l ∈ {l : X →+ ℤ | ρ.IsBounded N (P.loopPoint l)},
      (cellOpen F l N : Set (ρ.latticeAmbient N k).left)
  have hU : IsOpen U := isOpen_biUnion fun l _ => (cellOpen F l N).2
  obtain ⟨x, ⟨hxc, hxU⟩, hx⟩ := nonempty_inter_closedPoints
    (Z := closure (ρ.levelPoints N Set.univ) ∩ Uᶜ)
    ⟨v, hv, fun h => by
      obtain ⟨l, hl, hvl⟩ := Set.mem_iUnion₂.1 h
      exact hne ⟨l, hl, hvl⟩⟩
    (isClosed_closure.inter hU.isClosed_compl).isLocallyClosed
  obtain ⟨γ, ⟨hγ, -⟩, rfl⟩ :=
    (ρ.closure_levelPoints_inter_closedPoints_eq hG P isClosed_univ).subset ⟨hxc, hx⟩
  obtain ⟨l, hl, hmem⟩ := exists_cellOpen_of_isBounded ρ F hG hγ
  exact hxU (Set.mem_biUnion hl hmem)

end SatakePackage.LanglandsSatake

end
