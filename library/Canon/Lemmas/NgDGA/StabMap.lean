import Canon.Lemmas.NgDGA.Basic
import Canon.Lemmas.NgDGA.Extend

/-!
# The cord map of a stabilisation

For a twist `t` on `ι`, a strand `p` and units `lam`, the stabilised twist is the extension of
`t` followed by the crossing of `p` with the new strand and the scaling by `lam`. The cord map
sends the cords to and from the new strand to multiples of `L A` and `Â R` in the row and the
column `p`; here the images of the two matrices and of the endomorphism of the stabilised twist
are computed.
-/

namespace NgDGA

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The constants of a stabilisation at the strand `p`: the weights of the row and of the column
of `p`, repeated on the new strand. -/
structure Stab (w : Weight R ι) (p : ι) where
  /-- The weight of `A` in the row of `p`. -/
  αr : R
  /-- The weight of `A` in the column of `p`. -/
  αc : Rˣ
  /-- The weight of `Â` in the row of `p`. -/
  βr : Rˣ
  /-- The weight of `Â` in the column of `p`. -/
  βc : R
  /-- The row of `p` in `A`. -/
  hαr : ∀ j, p ≠ j → w.α p j = αr
  /-- The column of `p` in `A`. -/
  hαc : ∀ i, i ≠ p → w.α i p = αc
  /-- The row of `p` in `Â`. -/
  hβr : ∀ j, p ≠ j → w.β p j = βr
  /-- The column of `p` in `Â`. -/
  hβc : ∀ i, i ≠ p → w.β i p = βc
  /-- The diagonal of `A`. -/
  hδ : αr + αc = w.δ
  /-- The diagonal of `Â`. -/
  hγ : βr + βc = w.γ

/-- A matrix on the strands with one more, by its four blocks. -/
def optBlock {S : Type*} (M : Matrix ι ι S) (col row : ι → S) (z : S) :
    Matrix (Option ι) (Option ι) S
  | some i, some j => M i j
  | some i, none => col i
  | none, some j => row j
  | none, none => z

namespace Stab

variable [DecidableEq ι] {w : Weight R ι} {p : ι} (σ : Stab w p) (lam : Option ι → Rˣ)

/-- The weights on the strands with one more. -/
def weight : Weight R (Option ι) := w.extend σ.αr σ.αc σ.βr σ.βc

/-- The factor of the new row. -/
def kr : Rˣ := lam none * σ.βr⁻¹

/-- The factor of the new column. -/
def kc : Rˣ := (lam none * σ.αc)⁻¹

/-- The scaling of the smaller algebra. -/
def scale (i : ι) : Rˣ :=
  if i = p then -(lam (some p) * σ.αc * σ.kr lam) else lam (some i)

variable [Fintype ι]

/-- The stabilised twist. -/
noncomputable def twist (t : Twist R ι) : Twist R (Option ι) :=
  t.extend * swapTwist R (Option.some_ne_none p) * scaleTwist lam

/-- The twist of the smaller algebra. -/
noncomputable def small (t : Twist R ι) : Twist R ι := t * scaleTwist (σ.scale lam)

/-- The values of the cord map. -/
noncomputable def cordVal (t : Twist R ι) : OffDiag (Option ι) → CordAlg R ι
  | ⟨(some i, some j), h⟩ => FreeAlgebra.ι R ⟨(i, j), fun e => h (congrArg some e)⟩
  | ⟨(none, some j), _⟩ => (σ.kr lam : R) • (t.L * w.mA) p j
  | ⟨(some i, none), _⟩ => (σ.kc lam : R) • (w.mH * t.R') i p
  | ⟨(none, none), _⟩ => 0

/-- The cord map of a stabilisation. -/
noncomputable def cordMap (t : Twist R ι) : CordAlg R (Option ι) →ₐ[R] CordAlg R ι :=
  FreeAlgebra.lift R (σ.cordVal lam t)

variable {t : Twist R ι}

/-- The cord map is the identity on the old cords. -/
@[simp]
theorem cordMap_rename (x : CordAlg R ι) : σ.cordMap lam t (rename R somePair x) = x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp [cordMap, cordVal, somePair]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The cord map on a cord from the new strand. -/
theorem cordMap_newRow (j : ι) :
    σ.cordMap lam t (newRow R j) = (σ.kr lam : R) • (t.L * w.mA) p j := by
  simp [cordMap, cordVal, newRow]

/-- The cord map on a cord to the new strand. -/
theorem cordMap_newCol (i : ι) :
    σ.cordMap lam t (newCol R i) = (σ.kc lam : R) • (w.mH * t.R') i p := by
  simp [cordMap, cordVal, newCol]

variable (ht : t.IsValid w)
include ht

/-- The extended twist, on a cord from the new strand. -/
theorem cordMap_extend_newRow (j : ι) :
    σ.cordMap lam t (t.extend.φ (newRow R j)) = (σ.kr lam : R) • t.φ (w.mA p j) := by
  rw [← Matrix.map_apply (f := t.φ) (M := w.mA), ht.mapA, t.extend_φ_newRow, map_sum,
    Matrix.mul_apply, Finset.smul_sum]
  simp [cordMap_newRow]

/-- The extended twist, on a cord to the new strand. -/
theorem cordMap_extend_newCol (i : ι) :
    σ.cordMap lam t (t.extend.φ (newCol R i)) = (σ.kc lam : R) • t.φ (w.mH i p) := by
  rw [← Matrix.map_apply (f := t.φ) (M := w.mH), ht.mapH, t.extend_φ_newCol, map_sum,
    Matrix.mul_assoc, Matrix.mul_apply, Finset.smul_sum]
  simp [cordMap_newCol]

/-- The cord map carries the left matrix of the stabilised twist to a swap matrix, a scaling and
the extended left matrix. -/
theorem map_twist_L :
    (twist lam t (p := p)).L.map (σ.cordMap lam t) =
      Matrix.diagonal (fun a => algebraMap R _ (lam a : R)) *
        (swapMat (some p) none (algebraMap R _ ((σ.kr lam : R) * w.δ)) * optOne t.L) := by
  have h := σ.cordMap_extend_newRow lam ht p
  have hA : w.mA p p = algebraMap R _ w.δ := weighted_self _ _ _ _
  simp only [twist, Twist.mul_L, scaleTwist, swapTwist, swapMat_map,
    Matrix.diagonal_map (map_zero _), AlgHom.commutes, Matrix.map_mul]
  change _ * (swapMat _ _ (σ.cordMap lam t (t.extend.φ (newRow R p))) * _) = _
  rw [h, hA, AlgHom.commutes, Algebra.smul_def, ← map_mul]
  congr 2
  simp only [Twist.extend, optOne_map _ _ (map_zero _) (map_one _), Matrix.map_map]
  congr 1
  ext i j
  simp

/-- The cord map carries the right matrix of the stabilised twist to the extended right matrix,
a swap matrix and a scaling. -/
theorem map_twist_R' :
    (twist lam t (p := p)).R'.map (σ.cordMap lam t) =
      optOne t.R' * swapMat (some p) none (algebraMap R _ ((σ.kc lam : R) * w.γ)) *
        Matrix.diagonal (fun a => algebraMap R _ ((lam a)⁻¹ : Rˣ)) := by
  have h := σ.cordMap_extend_newCol lam ht p
  have hH : w.mH p p = algebraMap R _ w.γ := weighted_self _ _ _ _
  simp only [twist, Twist.mul_R', scaleTwist, swapTwist, swapMat_map,
    Matrix.diagonal_map (map_zero _), AlgHom.commutes, Matrix.map_mul]
  change _ * swapMat _ _ (σ.cordMap lam t (t.extend.φ (newCol R p))) * _ = _
  rw [h, hH, AlgHom.commutes, Algebra.smul_def, ← map_mul]
  congr 2
  simp only [Twist.extend, optOne_map _ _ (map_zero _) (map_one _), Matrix.map_map]
  congr 1
  ext i j
  simp

omit ht in
/-- The endomorphism of the stabilised twist on a cord. -/
theorem twist_φ_ι (x : OffDiag (Option ι)) :
    (twist lam t (p := p)).φ (FreeAlgebra.ι R x) = ((lam x.1.1 * (lam x.1.2)⁻¹ : Rˣ) : R) •
      t.extend.φ (swapVal R (Option.some_ne_none p) x) := by
  simp [twist, scaleTwist, swapTwist]

omit ht in
/-- The endomorphism of the smaller twist on a cord. -/
theorem small_φ_ι (x : OffDiag ι) :
    (σ.small lam t).φ (FreeAlgebra.ι R x) =
      ((σ.scale lam x.1.1 * (σ.scale lam x.1.2)⁻¹ : Rˣ) : R) • t.φ (FreeAlgebra.ι R x) := by
  simp [small, scaleTwist]

/-- The cord map intertwines the two endomorphisms on the old cords. -/
theorem cordMap_twist_φ_old {i j : ι} (h : i ≠ j) :
    σ.cordMap lam t ((twist lam t (p := p)).φ
        (FreeAlgebra.ι R ⟨(some i, some j), (Option.some_injective ι).ne h⟩)) =
      (σ.small lam t).φ (FreeAlgebra.ι R ⟨(i, j), h⟩) := by
  rw [twist_φ_ι, small_φ_ι, map_smul]
  have hj' : (none : Option ι) ≠ some j := nofun
  have hi' : some i ≠ (none : Option ι) := nofun
  have hold : ∀ (k l : ι) (hkl : some k ≠ some l),
      σ.cordMap lam t (t.extend.φ
        (FreeAlgebra.ι R (⟨(some k, some l), hkl⟩ : OffDiag (Option ι)))) =
        t.φ (FreeAlgebra.ι R (⟨(k, l), fun e => hkl (congrArg some e)⟩ : OffDiag ι)) :=
    fun k l hkl => by
      have e : (FreeAlgebra.ι R (⟨(some k, some l), hkl⟩ : OffDiag (Option ι))) =
          rename R somePair (FreeAlgebra.ι R ⟨(k, l), fun e => hkl (congrArg some e)⟩) := by
        simp [somePair]
      rw [e, t.extend_φ_rename, cordMap_rename]
  by_cases hip : i = p
  · subst hip
    rw [swapVal_left_p _ _ hj', map_sub, map_sub, map_mul, map_mul, hold]
    change _ • (σ.cordMap lam t (t.extend.φ (newRow R j)) -
      σ.cordMap lam t (t.extend.φ (newRow R i)) * _) = _
    rw [σ.cordMap_extend_newRow lam ht, σ.cordMap_extend_newRow lam ht, Weight.mA,
      weighted_self, weighted_ne _ _ _ h, σ.hαr j h, map_smul, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, smul_smul,
      smul_smul, smul_sub, smul_smul, smul_smul, ← sub_smul]
    congr 1
    simp only [scale, if_neg h.symm, if_true, Units.val_mul, Units.val_neg, ← σ.hδ]
    ring
  · by_cases hjp : j = p
    · subst hjp
      rw [swapVal_right_p _ _ hi', map_sub, map_sub, map_mul, map_mul, hold]
      change _ • (σ.cordMap lam t (t.extend.φ (newCol R i)) -
        _ * σ.cordMap lam t (t.extend.φ (newCol R j))) = _
      rw [σ.cordMap_extend_newCol lam ht, σ.cordMap_extend_newCol lam ht, Weight.mH,
        weighted_self, weighted_ne _ _ _ h, σ.hβc i h, map_smul, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_smul_comm, mul_one, smul_smul,
        smul_smul, smul_sub, smul_smul, smul_smul, ← sub_smul]
      congr 1
      simp only [scale, if_neg h, if_true, Units.val_mul, ← σ.hγ, mul_inv, inv_neg,
        Units.val_neg, kr, kc, inv_inv]
      ring
    · rw [swapVal_away (Option.some_ne_none p) ((Option.some_injective ι).ne h)
        ((Option.some_injective ι).ne hip) hi' ((Option.some_injective ι).ne hjp)
        (Option.some_ne_none j), hold]
      simp [scale, hip, hjp]

/-- The cord map after the endomorphism, on a cord from the new strand. -/
theorem cordMap_twist_φ_row (j : ι) :
    σ.cordMap lam t ((twist lam t (p := p)).φ
        (FreeAlgebra.ι R ⟨(none, some j), nofun⟩)) =
      ((σ.kr lam * (σ.scale lam j)⁻¹ : Rˣ) : R) • t.φ (w.mH p j) := by
  rw [twist_φ_ι, map_smul]
  by_cases hjp : j = p
  · subst hjp
    rw [swapVal_qp, map_neg, map_neg]
    change _ • -σ.cordMap lam t (t.extend.φ (newCol R j)) = _
    rw [σ.cordMap_extend_newCol lam ht, smul_neg, smul_smul, ← neg_smul]
    congr 1
    simp only [scale, if_true, mul_inv, inv_neg, Units.val_neg, Units.val_mul, kr, kc, inv_inv,
      mul_neg]
    linear_combination ((lam none : R) * ((lam (some j))⁻¹ : Rˣ) * ((lam none)⁻¹ : Rˣ) *
        ((σ.αc)⁻¹ : Rˣ)) * (Units.mul_inv σ.βr)
  · have h : p ≠ j := Ne.symm hjp
    rw [swapVal_left_q _ _ ((Option.some_injective ι).ne h), Weight.mH, weighted_ne _ _ _ h,
      σ.hβr j h, map_smul, smul_smul]
    have e : (FreeAlgebra.ι R (⟨(some p, some j), (Option.some_injective ι).ne h⟩ :
        OffDiag (Option ι))) = rename R somePair (FreeAlgebra.ι R ⟨(p, j), h⟩) := by
      simp [somePair]
    rw [e, t.extend_φ_rename, cordMap_rename]
    congr 1
    simp only [scale, if_neg hjp, Units.val_mul, kr]
    linear_combination (-((lam none : R) * ((lam (some j))⁻¹ : Rˣ))) * (Units.inv_mul σ.βr)

/-- The cord map after the endomorphism, on a cord to the new strand. -/
theorem cordMap_twist_φ_col (i : ι) :
    σ.cordMap lam t ((twist lam t (p := p)).φ
        (FreeAlgebra.ι R ⟨(some i, none), nofun⟩)) =
      ((σ.kc lam * σ.scale lam i : Rˣ) : R) • t.φ (w.mA i p) := by
  rw [twist_φ_ι, map_smul]
  by_cases hip : i = p
  · subst hip
    rw [swapVal_pq, map_neg, map_neg]
    change _ • -σ.cordMap lam t (t.extend.φ (newRow R i)) = _
    rw [σ.cordMap_extend_newRow lam ht, smul_neg, smul_smul, ← neg_smul]
    congr 1
    simp only [scale, if_true, mul_inv, Units.val_neg, Units.val_mul, kr, kc, mul_neg]
    linear_combination ((lam (some i) : R) * (lam none : R) * ((σ.βr)⁻¹ : Rˣ) *
      ((lam none)⁻¹ : Rˣ)) * (Units.inv_mul σ.αc)
  · rw [swapVal_right_q _ _ ((Option.some_injective ι).ne hip), Weight.mA,
      weighted_ne _ _ _ hip, σ.hαc i hip, map_smul, smul_smul]
    have e : (FreeAlgebra.ι R (⟨(some i, some p), (Option.some_injective ι).ne hip⟩ :
        OffDiag (Option ι))) = rename R somePair (FreeAlgebra.ι R ⟨(i, p), hip⟩) := by
      simp [somePair]
    rw [e, t.extend_φ_rename, cordMap_rename]
    congr 1
    simp only [scale, if_neg hip, Units.val_mul, kc, mul_inv]
    linear_combination (-((lam (some i) : R) * ((lam none)⁻¹ : Rˣ))) * (Units.inv_mul σ.αc)

end Stab

end NgDGA
