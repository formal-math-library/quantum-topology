/-
The equivariant edges and faces of generic tuples of cosets.
-/
import Canon.Lemmas.Ptolemy.DecorationIndependenceMoves
import Canon.Lemmas.Ptolemy.Hexagon.Faces
import Canon.Lemmas.Ptolemy.TupleTarget

/-!
# Edges and faces of generic cosets

Two cosets in general position have a frame and, with the principal logarithms of their
coordinates, a long edge. Three have the translate of the model triangle with the principal
logarithms. Both are equivariant, the edge joins the two cosets, and relative to cosets the
triangle is bounded by the three edges.

## Main definitions

* `Ptolemy.cosetEdge`, `Ptolemy.cosetFace`.

## Main results

* `Ptolemy.cosetEdge_smul`, `Ptolemy.boundary_cosetEdge`.
* `Ptolemy.cosetFace_smul`, `Ptolemy.boundary_cosetFace`.
-/

noncomputable section

open Matrix SingularSubdivision CubeTriangulation
open scoped ContDiff Matrix.Norms.L2Operator

namespace Ptolemy

open Jet

variable {n : ℕ}


/-- Representatives of one coset differ by a unitriangular matrix. -/
theorem sameCoset_out {g : SpecialLinearGroup (Fin n) ℂ} {x : Coset n}
    (h : (g : Coset n) = x) :
    SameCoset x.out.1 g :=
  sameCoset_of_sub_mem_span x.out.2 g.2 fun j hj =>
    coset_eq_iff.1 ((QuotientGroup.out_eq' x).trans h.symm) j hj

/-- The representatives of a translate. -/
theorem sameCoset_out_smul (a : SpecialLinearGroup (Fin n) ℂ) (x : Coset n) :
    SameCoset (((a • x).out : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      ((a : Matrix (Fin n) (Fin n) ℂ) * x.out.1) := by
  have h := sameCoset_out (g := a * x.out) (x := a • x) (by
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    rfl)
  rwa [Matrix.SpecialLinearGroup.coe_mul] at h

/-- Translated chains go to translated classes. -/
theorem CosetChains.ofChain_translateChain (a : SpecialLinearGroup (Fin n) ℂ) (k : ℕ)
    (c : SChain (SpecialLinearGroup (Fin n) ℂ) k) :
    CosetChains.ofChain n k (translateChain n a k c) = a • CosetChains.ofChain n k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv, smul_add]
  | single τ m =>
    rw [translateChain_single, ← Finsupp.smul_single_one, map_zsmul, CosetChains.ofChain_smul,
      ← Finsupp.smul_single_one τ m, map_zsmul, smul_comm]

/-! ### Pairs -/

/-- The minor of two cosets. -/
def cosetPairDet (x y : Coset n) (a b : ℕ) : ℂ :=
  pairDet x.out.1 y.out.1 a b

/-- The frame of two cosets. -/
def cosetFrame (x y : Coset n) : SpecialLinearGroup (Fin n) ℂ :=
  ⟨pairFrame x.out.1 y.out.1,
    (det_pairFrame _ _).trans x.out.2⟩

/-- The differences of the principal logarithms of consecutive coordinates of two cosets. -/
def cosetPairLog (x y : Coset n) (k : Fin n) : ℂ :=
  Complex.log (cosetPairDet x y (n - k - 1) ((k : ℕ) + 1)) -
    Complex.log (cosetPairDet x y (n - k) k)

theorem cosetPairDet_left (x y : Coset n) : cosetPairDet x y n 0 = 1 := by
  rw [cosetPairDet, pairDet, tripleDet_all_left, seqDet_colSeq]
  exact x.out.2

theorem cosetPairDet_right (x y : Coset n) : cosetPairDet x y 0 n = 1 := by
  rw [cosetPairDet, pairDet, tripleDet_all_middle, seqDet_colSeq]
  exact y.out.2

theorem sum_cosetPairLog (x y : Coset n) : ∑ k, cosetPairLog x y k = 0 := by
  let f : ℕ → ℂ := fun k => Complex.log (cosetPairDet x y (n - k) k)
  have : ∑ k, cosetPairLog x y k = ∑ k ∈ Finset.range n, (f (k + 1) - f k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by simp only [cosetPairLog, f, Nat.sub_sub]
  rw [this, Finset.sum_range_sub]
  simp [f, cosetPairDet_left, cosetPairDet_right]

theorem cosetPairDet_smul (a : SpecialLinearGroup (Fin n) ℂ) (x y : Coset n) {i j : ℕ}
    (h : i + j = n) : cosetPairDet (a • x) (a • y) i j = cosetPairDet x y i j := by
  have e := pairDet_mul (A := x.out.1)
    (B := y.out.1) (a : Matrix (Fin n) (Fin n) ℂ) h
  rw [Matrix.SpecialLinearGroup.det_coe, one_mul] at e
  refine Eq.trans ?_ e
  have hz : colSeq (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    funext k r
    by_cases hk : k < n <;> simp [colSeq, hk]
  simp only [cosetPairDet, pairDet, ← hz]
  exact blockDet_colSeq_congr (sameCoset_out_smul a x).symm (sameCoset_out_smul a y).symm
    (sameCoset_refl _) (by omega)

theorem cosetPairLog_smul (a : SpecialLinearGroup (Fin n) ℂ) (x y : Coset n) :
    cosetPairLog (a • x) (a • y) = cosetPairLog x y := funext fun k => by
  rw [cosetPairLog, cosetPairLog, cosetPairDet_smul a x y (by omega),
    cosetPairDet_smul a x y (by omega)]

theorem cosetFrame_smul (a : SpecialLinearGroup (Fin n) ℂ) {x y : Coset n}
    (h : ∀ i j, i + j = n → cosetPairDet x y i j ≠ 0) :
    cosetFrame (a • x) (a • y) = a * cosetFrame x y := by
  refine Subtype.ext ?_
  show pairFrame _ _ = (a : Matrix (Fin n) (Fin n) ℂ) * pairFrame _ _
  rw [← pairFrame_mul h (P := (a : Matrix (Fin n) (Fin n) ℂ))
    (by rw [Matrix.SpecialLinearGroup.det_coe]; exact one_ne_zero)]
  refine pairFrame_congr ?_ (sameCoset_out_smul a x).symm (sameCoset_out_smul a y).symm
  intro i j hij
  rw [pairDet_mul _ hij, Matrix.SpecialLinearGroup.det_coe, one_mul]
  exact h i j hij

/-- The long edge of two cosets with principal logarithms. -/
def cosetEdgeFamily (x y : Coset n) : Family n 1 :=
  Family.ofFun
    (fun u => (cosetFrame x y : Matrix (Fin n) (Fin n) ℂ) * longSeg n (cosetPairLog x y) (u 0))
    (contDiff_const.mul (Family.contDiff_of_entries
      (contDiff_longSeg contDiff_const (contDiff_apply ℝ ℝ 0))))
    fun u => by
      rw [det_mul, Matrix.SpecialLinearGroup.det_coe, det_longSeg _ (sum_cosetPairLog x y),
        one_mul]

/-- The edge of two cosets, relative to cosets. -/
def cosetEdge (x y : Coset n) : CosetChains n 1 :=
  CosetChains.ofChain n 1 (cubeChain (cosetEdgeFamily x y).toMap)

theorem cosetEdge_smul (a : SpecialLinearGroup (Fin n) ℂ) {x y : Coset n}
    (h : ∀ i j, i + j = n → cosetPairDet x y i j ≠ 0) :
    cosetEdge (a • x) (a • y) = a • cosetEdge x y := by
  rw [cosetEdge, cosetEdge, ← CosetChains.ofChain_translateChain, translateChain_cubeChain]
  refine congrArg _ (congrArg cubeChain (ContinuousMap.ext fun u => Subtype.ext ?_))
  show (cosetFrame (a • x) (a • y) : Matrix (Fin n) (Fin n) ℂ) * _ =
    (a : Matrix (Fin n) (Fin n) ℂ) * ((cosetFrame x y : Matrix (Fin n) (Fin n) ℂ) * _)
  rw [cosetFrame_smul a h, cosetPairLog_smul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

/-- The end of a long edge with any logarithms. -/
theorem longSeg_apply_one (l : Fin n → ℂ) :
    longSeg n l 1 = antiDiag fun k : Fin n => (-1) ^ (k : ℕ) * Complex.exp (l k) := by
  ext r c
  rw [longSeg, flipPath_one, mul_diagonal, antiDiag, antiDiag, submatrix_apply, submatrix_apply,
    diagonal_apply, diagonal_apply, id_eq]
  split_ifs with h <;> simp [h]

/-- The edge joins the two cosets. -/
theorem boundary_cosetEdge {x y : Coset n}
    (h : ∀ i j, i + j = n → cosetPairDet x y i j ≠ 0) :
    CosetChains.boundary n 0 (cosetEdge x y) = CosetChains.point n y - CosetChains.point n x := by
  have h0 : ∀ u : Fin 1 → ℝ, u 0 = 0 →
      ((cosetEdgeFamily x y).toMap u : Coset n) = x := by
    intro u hu
    have e : ((cosetEdgeFamily x y).toMap u : Matrix (Fin n) (Fin n) ℂ) = cosetFrame x y := by
      show _ * longSeg n _ (u 0) = _
      rw [hu, longSeg_zero, Matrix.mul_one]
    rw [Subtype.ext e]
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    exact (coset_eq_of_sameCoset (pairFrame_sameCoset _ _)).symm
  have h1 : ∀ u : Fin 1 → ℝ, u 0 = 1 →
      ((cosetEdgeFamily x y).toMap u : Coset n) = y := by
    intro u hu
    have e : ((cosetEdgeFamily x y).toMap u : Matrix (Fin n) (Fin n) ℂ) = cosetFrame y x := by
      show (cosetFrame x y : Matrix (Fin n) (Fin n) ℂ) * longSeg n _ (u 0) = pairFrame _ _
      rw [hu, longSeg_apply_one, pairFrame_swap h]
      congr 2
      funext k
      rw [cosetPairLog, Complex.exp_sub, Complex.exp_log (h _ _ (by omega)),
        Complex.exp_log (h _ _ (by omega)), mul_div_assoc']
      rfl
    rw [Subtype.ext e]
    conv_rhs => rw [← QuotientGroup.out_eq' y]
    exact (coset_eq_of_sameCoset (pairFrame_sameCoset _ _)).symm
  rw [cosetEdge, CosetChains.boundary_ofChain_apply, sbdry_cubeChain, Fin.sum_univ_one,
    Fin.val_zero, pow_zero, one_smul, map_sub]
  have hpoint : ∀ (c : ℝ) (z : Coset n),
      (∀ u : Fin 1 → ℝ, u 0 = c →
        ((cosetEdgeFamily x y).toMap u : Coset n) = z) →
      CosetChains.ofChain n 0 (cubeChain ((cosetEdgeFamily x y).toMap.comp (side 0 c))) =
        CosetChains.point n z := fun c z hz => by
    rw [cubeChain, Fintype.sum_unique, map_zsmul, CosetChains.ofChain_zero_single]
    simp only [Equiv.Perm.default_eq, Equiv.Perm.sign_one, Units.val_one, one_smul]
    exact congrArg _ (hz _ (by simp [side]))
  rw [hpoint 1 y h1, hpoint 0 x h0]

/-! ### Triples -/

/-- The principal logarithms of the coordinates of three cosets. -/
def cosetTripleLog (x : Fin 3 → Coset n) (t : FaceIndex n) : ℂ :=
  Complex.log (tripleDet (colSeq (x 0).out.1) (colSeq (x 1).out.1)
    (colSeq (x 2).out.1) (t.val 0) (t.val 1) (t.val 2))

theorem faceLog_cosetTripleLog (x : Fin 3 → Coset n) {t : Fin 3 → ℕ}
    (ht : ∑ i, t i = n) :
    faceLog (cosetTripleLog x) t = Complex.log (tripleDet (colSeq (x 0).out.1)
      (colSeq (x 1).out.1) (colSeq (x 2).out.1) (t 0) (t 1) (t 2)) := by
  by_cases hv : ∀ i, t i ≠ n
  · rw [faceLog, dif_pos ⟨ht, hv⟩]
    rfl
  · rw [faceLog, dif_neg fun hh => hv hh.2]
    push Not at hv
    obtain ⟨i, hi⟩ := hv
    rw [Fin.sum_univ_three] at ht
    fin_cases i <;> simp only [Fin.reduceFinMk] at hi
    · rw [hi, show t 1 = 0 by omega, show t 2 = 0 by omega, tripleDet_all_left, seqDet_colSeq,
        Matrix.SpecialLinearGroup.det_coe, Complex.log_one]
    · rw [hi, show t 0 = 0 by omega, show t 2 = 0 by omega, tripleDet_all_middle, seqDet_colSeq,
        Matrix.SpecialLinearGroup.det_coe, Complex.log_one]
    · rw [hi, show t 0 = 0 by omega, show t 1 = 0 by omega, tripleDet_all_right, seqDet_colSeq,
        Matrix.SpecialLinearGroup.det_coe, Complex.log_one]

theorem tripleDet_out_ne_zero {x : Fin 3 → Coset n} (hx : IsGeneralPosition x)
    {t : Fin 3 → ℕ} (ht : ∑ i, t i = n) :
    tripleDet (colSeq (x 0).out.1) (colSeq (x 1).out.1)
      (colSeq (x 2).out.1) (t 0) (t 1) (t 2) ≠ 0 := by
  have hsum : t 0 + t 1 + t 2 = n := by rw [← ht, Fin.sum_univ_three]
  have e := tripleDet_cosetCols (q := ![x 0, x 1, x 2, x 2]) (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) hsum
  have htot : ∑ i, (Pi.single 0 (t 0) + Pi.single 1 (t 1) + Pi.single 2 (t 2) : Fin 4 → ℕ) i = n :=
    by simp [Fin.sum_univ_four, hsum]
  refine e.trans_ne ((cosetDet_ne_zero_iff _ htot).2 (top_le_iff.1 ?_))
  refine (hx t ht).ge.trans (iSup_le fun i => ?_)
  fin_cases i
  · exact le_trans (le_of_eq (by simp)) (le_iSup _ (0 : Fin 4))
  · exact le_trans (le_of_eq (by simp)) (le_iSup _ (1 : Fin 4))
  · exact le_trans (le_of_eq (by simp)) (le_iSup _ (2 : Fin 4))

theorem hasLogMinors_cosetTripleLog {x : Fin 3 → Coset n}
    (hx : IsGeneralPosition x) :
    HasLogMinors (fun i => ((x i).out.1 : Matrix (Fin n) (Fin n) ℂ)) (cosetTripleLog x) :=
  fun t ht => by
    rw [faceLog_cosetTripleLog x ht, Complex.exp_log (tripleDet_out_ne_zero hx ht)]

/-- Two members of three cosets in general position form a generic pair. -/
theorem cosetPairDet_ne_zero {x : Fin 3 → Coset n} (hx : IsGeneralPosition x)
    {i j : Fin 3} (hij : i ≠ j) {a b : ℕ} (hab : a + b = n) :
    cosetPairDet (x i) (x j) a b ≠ 0 :=
  (hasLogMinors_cosetTripleLog hx).pairDet_ne_zero hij hab

theorem cosetTripleLog_smul (a : SpecialLinearGroup (Fin n) ℂ) (x : Fin 3 → Coset n) :
    cosetTripleLog (fun i => a • x i) = cosetTripleLog x := funext fun t => by
  refine congrArg Complex.log ?_
  have hsum : t.val 0 + t.val 1 + t.val 2 = n := (Fin.sum_univ_three t.val).symm.trans t.property.1
  refine (blockDet_colSeq_congr (sameCoset_out_smul a (x 0)).symm
    (sameCoset_out_smul a (x 1)).symm (sameCoset_out_smul a (x 2)).symm hsum).trans ?_
  unfold tripleDet
  refine Eq.trans ?_ ((blockDet_map (a : Matrix (Fin n) (Fin n) ℂ) _
    (by simp [Fin.sum_univ_four]; omega)).trans ((congrArg (· * _) a.2).trans (one_mul _)))
  refine blockDet_congr (by simp [Fin.sum_univ_four]; omega) fun i k hk => ?_
  fin_cases i <;> simp_all [colSeq_mul]

/-- The face of three cosets, relative to cosets. -/
def cosetFace (x : Fin 3 → Coset n) : CosetChains n 2 :=
  CosetChains.ofChain n 2
    (translateChain n (cosetFrame (x 0) (x 1)) 2 (faceModel (cosetTripleLog x)))

theorem cosetFace_smul (a : SpecialLinearGroup (Fin n) ℂ) {x : Fin 3 → Coset n}
    (hx : IsGeneralPosition x) : cosetFace (fun i => a • x i) = a • cosetFace x := by
  rw [cosetFace, cosetFace, cosetTripleLog_smul,
    cosetFrame_smul a fun i j hij => cosetPairDet_ne_zero hx (by decide) hij,
    CosetChains.ofChain_translateChain, CosetChains.ofChain_translateChain, mul_smul]

/-- **The face is bounded by the three edges.** -/
theorem boundary_cosetFace {x : Fin 3 → Coset n} (hx : IsGeneralPosition x) :
    CosetChains.boundary n 1 (cosetFace x) = ∑ k : Fin 3, (-1 : ℤ) ^ (k : ℕ) •
      cosetEdge (x (k.succAbove (0 : Fin 2))) (x (k.succAbove (1 : Fin 2))) := by
  set l := cosetTripleLog x
  set g := cosetFrame (x 0) (x 1)
  have hA := hasLogMinors_cosetTripleLog hx
  have hshort : ∀ k, CosetChains.ofChain n 1
      (translateChain n g 1 (cubeChain (segmentFamily l (k, false)).toMap)) = 0 := fun k => by
    have hco : ∀ u, ((segmentFamily l (k, false)).toMap u : Coset n) =
        (faceFrameSL l k (k.succAbove (0 : Fin 2)) : Coset n) := fun u => by
      refine (coset_eq_of_sameCoset ?_).symm
      refine ⟨_, isUnitriangular_edgeFactor_short l k (u 0), ?_⟩
      rfl
    rw [CosetChains.ofChain_translateChain, cubeChain_eq_single_simplex,
      CosetChains.ofChain_succ_single_eq_zero, smul_zero]
    intro s t
    exact (hco _).trans (hco _).symm
  have hlong : ∀ k, CosetChains.ofChain n 1
      (translateChain n g 1 (cubeChain (segmentFamily l (k, true)).toMap)) =
        cosetEdge (x (k.succAbove (0 : Fin 2))) (x (k.succAbove (1 : Fin 2))) := fun k => by
    have hlt : k.succAbove (0 : Fin 2) < k.succAbove (1 : Fin 2) :=
      Fin.strictMono_succAbove k (by decide)
    set i := k.succAbove (0 : Fin 2)
    set j := k.succAbove (1 : Fin 2)
    have hlog : cosetPairLog (x i) (x j) = sideLog l i j := funext fun m => by
      have e : ∀ a b, a + b = n → Complex.log (cosetPairDet (x i) (x j) a b) =
          faceLog l (Pi.single i a + Pi.single j b) := fun a b hab => by
        have ht : ∑ r, (Pi.single i a + Pi.single j b : Fin 3 → ℕ) r = n := by
          simp [Finset.sum_add_distrib, hab]
        rw [faceLog_cosetTripleLog x ht]
        exact congrArg Complex.log ((hA.pairDet_eq hlt hab).trans (hA _ ht).symm)
      rw [cosetPairLog, sideLog, e _ _ (by omega), e _ _ (by omega)]
    have hframe : (cosetFrame (x i) (x j) : Matrix (Fin n) (Fin n) ℂ) =
        (g : Matrix (Fin n) (Fin n) ℂ) * faceFrame l i j :=
      pairFrame_eq_mul_faceFrame hA hlt.ne
    rw [translateChain_cubeChain, cosetEdge]
    refine congrArg _ (congrArg cubeChain (ContinuousMap.ext fun u => Subtype.ext ?_))
    show (g : Matrix (Fin n) (Fin n) ℂ) * (faceFrame l i j * longSeg n (sideLog l i j) (u 0)) =
      (cosetFrame (x i) (x j) : Matrix (Fin n) (Fin n) ℂ) *
        longSeg n (cosetPairLog (x i) (x j)) (u 0)
    rw [hframe, hlog, Matrix.mul_assoc]
  have htr : sbdry _ 1 (translateChain n g 2 (faceModel l)) =
      translateChain n g 1 (faceHexagon l) := by
    rw [sbdry_translateChain, sbdry_faceModel]
  rw [cosetFace, CosetChains.boundary_ofChain_apply, htr, faceHexagon]
  simp only [map_sum, map_add, map_smul, map_zsmul, Fintype.sum_prod_type, Fintype.sum_bool,
    hshort, hlong, smul_zero, add_zero]
  rfl

end Ptolemy

end
