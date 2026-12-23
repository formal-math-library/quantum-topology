import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KinkModel
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KinkSplitting

/-!
# The resolutions of a curl as copies of the arc

The rows of the two resolutions of a crossing, read at the corners of a curl with its loop on the
left or on the right, give factorizations isomorphic to the normal forms, hence copies of the arc;
in these copies `χ₀` and `χ₁` have the matrices of multiplication by `± 1` and by `c - z`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

variable {σ : Type} {n k : ℕ} {w : MvPolynomial σ ℚ}

namespace ArcData

variable (L : ArcData n w) {d d' : ℕ}

/-- The degrees by which the copies of the arc are moved. -/
def copiesShift (n d : ℕ) (o : ℤ) (i : Fin d) : ℤ := o + ((n : ℤ) + 1 - 2 * d) + 2 * (i : ℕ)

/-- Between the copies of the arc, a map that multiplies by `v` on the sets of rows with the
divisor's row has the matrix of multiplication by `v`. -/
lemma projectionMap_comp_inclusionMap (P : Divisor σ d') {v : OneMarkRing σ}
    (Y : (Finset (Fin 2) → OneMarkRing σ) → (Finset (Fin 2) → OneMarkRing σ))
    (hY : ∀ u, u ∅ = 0 → u {0} = 0 → ∀ S, Y u (upperSet S) = v * u (upperSet S))
    (y : Fin d → Finset (Fin 1) → MvPolynomial PEmpty (MvPolynomial σ ℚ)) :
    projectionMap P (Y (inclusionMap σ d y)) =
      tupleMap _ (P.mulMatrix v d) y := by
  funext i S
  rw [tupleMap_apply, Finset.sum_apply, projectionMap_apply,
    hY _ (by rw [inclusionMap_apply, if_neg (by decide)])
      (by rw [inclusionMap_apply, if_neg (by decide)]),
    inclusionMap_apply, if_pos (show (1 : Fin 2) ∈ upperSet S by
      rcases finset_fin_one S with rfl | rfl <;> decide), lowerSet_upperSet,
    ← Divisor.mulMatrix_apply, apply_eq_sum_single, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_C_mul, map_mul]
  exact congrArg _ (eq_C_of_isEmpty _).symm

end ArcData

lemma MatrixFactorization.inv_apply_eq {M N : MatrixFactorization n w} (e : M ≅ N) {u : M.Carrier}
    {v : N.Carrier} (h : e.hom.1 u = v) : e.inv.1 v = u :=
  h ▸ LinearMap.congr_fun (congrArg Subtype.val e.hom_inv_id) u

lemma relabel_renameEquiv_refl {ι : Type} {m m' : ℕ} (e : Fin m ≃ Fin m')
    (v : Finset (Fin m) → MvPolynomial ι (MvPolynomial σ ℚ)) (T : Finset (Fin m')) :
    relabel (renameEquiv (MvPolynomial σ ℚ) (Equiv.refl ι)) e v T =
      orderSign e (T.map e.symm.toEmbedding) * v (T.map e.symm.toEmbedding) := by
  simp [relabel]

lemma relabel_refl (v : Finset (Fin 2) → OneMarkRing σ) :
    relabel (renameEquiv (MvPolynomial σ ℚ) (Equiv.refl PUnit)) (Equiv.refl (Fin 2)) v = v :=
  funext fun T => by
    rw [relabel_renameEquiv_refl, ← intCast_orderSign,
      show (orderSign (Equiv.refl (Fin 2)) (T.map (Equiv.refl (Fin 2)).symm.toEmbedding) : ℤ) = 1 by
        revert T; decide]
    simp

lemma relabel_swap (v : Finset (Fin 2) → OneMarkRing σ) :
    relabel (renameEquiv (MvPolynomial σ ℚ) (Equiv.refl PUnit)) (Equiv.swap 0 1) v = exchange v :=
  funext fun T => by
    rw [relabel_renameEquiv_refl, ← intCast_orderSign,
      show (orderSign (Equiv.swap 0 1) (T.map (Equiv.swap (0 : Fin 2) 1).symm.toEmbedding) : ℤ) =
        if T = {0, 1} then -1 else 1 by revert T; decide, Equiv.symm_swap]
    show _ = (if T = {0, 1} then (-1 : OneMarkRing σ) else 1) * _
    congr 1
    split <;> simp

lemma exchange_exchange (v : Finset (Fin 2) → OneMarkRing σ) : exchange (exchange v) = v := by
  obtain ⟨a₀, a₁, a₂, a₃⟩ := exchange_apply v
  obtain ⟨b₀, b₁, b₂, b₃⟩ := exchange_apply (exchange v)
  funext T
  rcases ArcData.finset_fin_two T with rfl | rfl | rfl | rfl
  · rw [b₀, a₀]
  · rw [b₁, a₂]
  · rw [b₂, a₁]
  · rw [b₃, a₃, neg_neg]

namespace CurlData

variable (K : CurlData σ)

/-- The corners of a curl whose loop is on the left, or else on the right. -/
def corners (left : Bool) : Fin 4 → OneMarkRing σ :=
  if left then ![loop, C K.out, C K.inc, loop] else ![C K.out, loop, loop, C K.inc]

lemma hasTotalDegree_cornersAt (left : Bool) (i : Fin 4) :
    HasTotalDegree (K.corners left i) 2 := by
  have ha : HasTotalDegree (C K.out : OneMarkRing σ) 2 := hasTotalDegree_C_of_forall K.out_degree
  have hb : HasTotalDegree (C K.inc : OneMarkRing σ) 2 := hasTotalDegree_C_of_forall K.inc_degree
  have hz : HasTotalDegree (loop : OneMarkRing σ) 2 := hasTotalDegree_X _
  cases left <;> fin_cases i <;> simp [corners, ha, hb, hz]

variable (left : Bool) (hw : K.out ^ (k + 1 + 1) - K.inc ^ (k + 1 + 1) = w)

include hw in
lemma corners_potential :
    K.corners left 0 ^ (k + 1 + 1) + K.corners left 1 ^ (k + 1 + 1) -
      K.corners left 2 ^ (k + 1 + 1) - K.corners left 3 ^ (k + 1 + 1) = C w := by
  rw [← hw, map_sub, map_pow, map_pow]
  cases left <;> simp [corners]
  ring

/-- The smoothed resolution of a curl, its rows read at the corners. -/
def smoothResolution (o : ℤ) : MatrixFactorization (k + 1) w :=
  koszulFactorization (ι := PUnit)
    ![arcPolynomial (k + 1) (K.corners left 0) (K.corners left 3),
      arcPolynomial (k + 1) (K.corners left 1) (K.corners left 2)]
    ![K.corners left 0 - K.corners left 3, K.corners left 1 - K.corners left 2]
    (fun _ => 1 - ((k + 1 : ℕ) : ℤ)) o
    (by
      rw [← K.corners_potential left hw, ← arcPolynomial_potential, Fin.sum_univ_two]
      rfl)
    (fun r => by
      fin_cases r
      · exact (hasTotalDegree_arcPolynomial (K.hasTotalDegree_cornersAt left) (k + 1) 0 3).congr
          (by simp; ring)
      · exact (hasTotalDegree_arcPolynomial (K.hasTotalDegree_cornersAt left) (k + 1) 1 2).congr
          (by simp; ring))
    (fun r => by
      fin_cases r
      · exact ((K.hasTotalDegree_cornersAt left 0).sub (K.hasTotalDegree_cornersAt left 3)).congr
          (by simp; ring)
      · exact ((K.hasTotalDegree_cornersAt left 1).sub (K.hasTotalDegree_cornersAt left 2)).congr
          (by simp; ring))

/-- The wide edge of a curl, its rows read at the corners. -/
def wideResolution (o : ℤ) : MatrixFactorization (k + 1) w :=
  koszulFactorization (ι := PUnit)
    ![wideEdgeFirst (k + 1) (K.corners left 0) (K.corners left 1) (K.corners left 2)
        (K.corners left 3),
      wideEdgeSecond (k + 1) (K.corners left 0) (K.corners left 1) (K.corners left 2)
        (K.corners left 3)]
    ![K.corners left 0 + K.corners left 1 - K.corners left 2 - K.corners left 3,
      K.corners left 0 * K.corners left 1 - K.corners left 2 * K.corners left 3]
    ![1 - ((k + 1 : ℕ) : ℤ), 3 - ((k + 1 : ℕ) : ℤ)] o
    (by
      rw [← K.corners_potential left hw, ← wideEdge_potential, Fin.sum_univ_two]
      rfl)
    (fun r => by
      fin_cases r
      · exact (hasTotalDegree_wideEdgeFirst (K.hasTotalDegree_cornersAt left) (k + 1)).congr
          (by simp; ring)
      · exact (hasTotalDegree_wideEdgeSecond (K.hasTotalDegree_cornersAt left) (k + 1)).congr
          (by simp; ring))
    (fun r => by
      fin_cases r
      · exact ((((K.hasTotalDegree_cornersAt left 0).add (K.hasTotalDegree_cornersAt left 1)).sub
          (K.hasTotalDegree_cornersAt left 2)).sub (K.hasTotalDegree_cornersAt left 3)).congr
          (by simp; ring)
      · exact (((K.hasTotalDegree_cornersAt left 0).mul (K.hasTotalDegree_cornersAt left 1)).sub
          ((K.hasTotalDegree_cornersAt left 2).mul (K.hasTotalDegree_cornersAt left 3))).congr
          (by simp; ring))

/-- The smoothed resolution is the arc beside the row `(π(z, z), 0)`. -/
def smoothIso (o : ℤ) :
    K.smoothResolution left hw o ≅ (K.arc hw).withDivisor (smoothDivisor (k + 1)) o :=
  (shiftZeroIso _).symm ≪≫
    koszulRelabelIso (Equiv.refl PUnit) (if left then Equiv.swap 0 1 else Equiv.refl (Fin 2))
      (fun r => by cases left <;> fin_cases r <;> simp [corners, smoothDivisor, arc,
        map_arcPolynomial])
      (fun r => by cases left <;> fin_cases r <;> simp [corners, arc])
      (fun r => by cases left <;> fin_cases r <;> simp <;> omega)
      rfl rfl ≪≫
    shiftZeroIso _

lemma smoothIso_hom (o : ℤ) (v : Finset (Fin 2) → OneMarkRing σ) :
    (K.smoothIso left hw o).hom.1 v = if left then exchange v else v := by
  show relabel (renameEquiv (MvPolynomial σ ℚ) (Equiv.refl PUnit))
    (if left then Equiv.swap 0 1 else Equiv.refl (Fin 2)) v = _
  cases left
  · exact relabel_refl v
  · exact relabel_swap v

lemma smoothIso_inv (o : ℤ) (v : Finset (Fin 2) → OneMarkRing σ) :
    (K.smoothIso left hw o).inv.1 v = if left then exchange v else v :=
  inv_apply_eq (K.smoothIso left hw o) ((K.smoothIso_hom left hw o _).trans (by
    cases left
    · rfl
    · exact exchange_exchange v))

/-- The wide edge is the arc beside the row `(u₂, 0)`. -/
def wideResolutionIso (o : ℤ) :
    K.wideResolution left hw o ≅ (K.arc hw).withDivisor (K.wideDivisor k) o :=
  (shiftZeroIso _).symm ≪≫
    koszulRelabelIso (Equiv.refl PUnit) (Equiv.refl (Fin 2))
      (a' := K.wideColumn (k + 1)) (b' := K.wideBottom)
      (deg' := ![1 - ((k + 1 : ℕ) : ℤ), 3 - ((k + 1 : ℕ) : ℤ)]) (offset' := o)
      (hw' := K.wideColumn_mul_wideBottom hw)
      (ha' := fun r => by
        fin_cases r
        · exact (hasTotalDegree_wideEdgeFirst K.hasTotalDegree_corners _).congr (by simp; ring)
        · exact (hasTotalDegree_wideEdgeSecond K.hasTotalDegree_corners _).congr (by simp; ring))
      (hb' := fun r => by
        fin_cases r
        · exact (hasTotalDegree_C_of_forall (K.out_degree.sub K.inc_degree)).congr
            (by simp; ring)
        · exact ((hasTotalDegree_X _).mul
            (hasTotalDegree_C_of_forall (K.out_degree.sub K.inc_degree))).congr (by simp; ring))
      (fun r => by
        cases left <;> fin_cases r
        all_goals simp [corners, wideColumn, K.wideEdgeFirst_right, K.wideEdgeSecond_right,
          wideFirst, wideSecond])
      (fun r => by
        cases left <;> fin_cases r
        all_goals simp [corners, wideBottom]
        all_goals ring)
      (fun r => rfl) rfl rfl ≪≫
    shiftZeroIso (K.wideFactorization hw o) ≪≫ K.wideIso hw o

lemma wideResolutionIso_hom (o : ℤ) (v : Finset (Fin 2) → OneMarkRing σ) :
    (K.wideResolutionIso left hw o).hom.1 v = shear loop v := by
  change (K.wideIso hw o).hom.1 (relabel (renameEquiv (MvPolynomial σ ℚ) (Equiv.refl PUnit))
    (Equiv.refl (Fin 2)) v) = _
  rw [relabel_refl]
  rfl

lemma wideResolutionIso_inv (o : ℤ) (v : Finset (Fin 2) → OneMarkRing σ) :
    (K.wideResolutionIso left hw o).inv.1 v = shear (-loop) v :=
  inv_apply_eq (K.wideResolutionIso left hw o) ((K.wideResolutionIso_hom left hw o _).trans
    ((shear_shear _ _ v).trans (by rw [neg_add_cancel, shear_zero])))

/-- `χ₀` on the copies of the arc: the matrix of `± 1`. -/
lemma projectionMap_chiZero {d : ℕ} (o o' : ℤ) (P : Divisor σ k)
    (y : Fin d → Finset (Fin 1) → MvPolynomial PEmpty (MvPolynomial σ ℚ)) :
    ArcData.projectionMap P ((K.wideResolutionIso left hw o').hom.1
      (PairMap.map (N := 1) (K := 0) 0
        (chiZero (k + 1) (K.corners left 0) (K.corners left 1) (K.corners left 2)
          (K.corners left 3))
        ((K.smoothIso left hw o).inv.1 (ArcData.inclusionMap σ d y)))) =
      tupleMap _ (P.mulMatrix (C (C (if left then -1 else 1))) d) y := by
  refine ArcData.projectionMap_comp_inclusionMap P (fun u => (K.wideResolutionIso left hw o').hom.1
      (PairMap.map (N := 1) (K := 0) 0 _ ((K.smoothIso left hw o).inv.1 u))) (fun u h₀ h₁ S => ?_) y
  simp only [K.wideResolutionIso_hom left hw o', K.smoothIso_inv left hw o]
  cases left
  · simpa [corners] using K.chiZero_right (k := k) u h₀ h₁ S
  · simpa [corners] using K.chiZero_left (k := k) u h₀ h₁ S

/-- `χ₁` on the copies of the arc: the matrix of multiplication by `c - z`. -/
lemma projectionMap_chiOne {d : ℕ} (o o' : ℤ) (P : Divisor σ (k + 1))
    (y : Fin d → Finset (Fin 1) → MvPolynomial PEmpty (MvPolynomial σ ℚ)) :
    ArcData.projectionMap P ((K.smoothIso left hw o').hom.1
      (PairMap.map (N := 1) (K := 0) 0
        (chiOne (k + 1) (K.corners left 0) (K.corners left 1) (K.corners left 2)
          (K.corners left 3))
        ((K.wideResolutionIso left hw o).inv.1 (ArcData.inclusionMap σ d y)))) =
      tupleMap _ (P.mulMatrix (C (if left then K.inc else K.out) - X PUnit.unit) d) y := by
  refine ArcData.projectionMap_comp_inclusionMap P (fun u => (K.smoothIso left hw o').hom.1
      (PairMap.map (N := 1) (K := 0) 0 _ ((K.wideResolutionIso left hw o).inv.1 u)))
      (fun u h₀ h₁ S => ?_) y
  simp only [K.smoothIso_hom left hw o', K.wideResolutionIso_inv left hw o]
  cases left
  · simpa [corners] using K.chiOne_right (k := k) u h₀ h₁ S
  · simpa [corners] using K.chiOne_left (k := k) u h₀ h₁ S

end CurlData

end Canon.LinkHomology.KhovanovRozansky
