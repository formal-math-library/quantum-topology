import Canon.Lemmas.OblomkovRozansky.FreeHilbertCover
import Canon.Lemmas.OblomkovRozansky.FreeHilbertDerivation
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The valuative criterion for the free flag Hilbert scheme

Let `V` be a valuation ring of a field `K`, and `(Z, v)` a cyclic upper triangular triple over `K`
whose diagonal entries lie in `V`.  Choosing the new word of a chart at each size so that its
minor has the largest value gives a chart whose normalised word vectors all lie in `V`
(`exists_integral_chart`): the triple extends to a triple over `V`, so the scheme is proper over
the diagonal entries.  In a chart whose minor product has the largest value the normalised triple
is therefore integral (`normalised_mem`).
-/

open Matrix

namespace OblomkovRozansky

/-- An upper triangular invertible matrix making a matrix lower unitriangular is its
normaliser. -/
theorem eq_upperNormaliser {R : Type*} [CommRing R] {n : ℕ} {M b : Matrix (Fin n) (Fin n) R}
    (h : IsUnit (cornerMinors M)) (hb : b.BlockTriangular id) (hdet : IsUnit b.det)
    (hM : IsLowerUnitriangular (b * M)) : b = upperNormaliser M :=
  congrArg (fun g : GL (Fin n) R => (g : Matrix (Fin n) (Fin n) R))
    ((existsUnique_mul_isLowerUnitriangular h).unique
      (y₁ := GeneralLinearGroup.mk'' b hdet)
      (y₂ := GeneralLinearGroup.mk'' _ (isUnit_det_upperNormaliser h)) ⟨hb, hM⟩
      ⟨blockTriangular_upperNormaliser M, isLowerUnitriangular_upperNormaliser_mul h⟩)

/-- The normaliser without its first row and column is that of the matrix without them. -/
theorem upperNormaliser_submatrix_succ {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : IsUnit (cornerMinors M)) :
    (upperNormaliser M).submatrix Fin.succ Fin.succ =
      upperNormaliser (M.submatrix Fin.succ Fin.succ) := by
  set β := upperNormaliser M
  have hβ : β.BlockTriangular id := blockTriangular_upperNormaliser M
  have h' : IsUnit (cornerMinors (M.submatrix Fin.succ Fin.succ)) := by
    rw [cornerMinors_succ] at h
    exact isUnit_of_mul_isUnit_right h
  have hsub : (β.submatrix Fin.succ Fin.succ).BlockTriangular id := fun i j hij =>
    hβ (Fin.succ_lt_succ_iff.2 hij)
  refine eq_upperNormaliser h' hsub ?_ fun i j hij => ?_
  · have hdet := isUnit_det_upperNormaliser h
    rw [det_of_isUpperTriangular hβ, IsUnit.prod_univ_iff] at hdet
    rw [det_of_isUpperTriangular hsub, IsUnit.prod_univ_iff]
    exact fun i => hdet i.succ
  · have e := isLowerUnitriangular_upperNormaliser_mul h (Fin.succ_le_succ_iff.2 hij)
    rw [mul_apply, Fin.sum_univ_succ,
      show upperNormaliser M i.succ 0 = 0 from hβ (Fin.succ_pos i), zero_mul, zero_add,
      one_apply] at e
    rw [mul_apply, one_apply]
    simpa only [submatrix_apply, Fin.succ_inj] using e

/-- The first row of the normaliser is that of the inverse. -/
theorem upperNormaliser_mulVec_zero {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : IsUnit (cornerMinors M))
    (x : Fin (n + 1) → R) : (upperNormaliser M *ᵥ x) 0 = (M⁻¹ *ᵥ x) 0 := by
  have hdet := isUnit_det_of_cornerMinors h
  have e : upperNormaliser M *ᵥ x = (upperNormaliser M * M) *ᵥ (M⁻¹ *ᵥ x) := by
    rw [mulVec_mulVec, mul_assoc, mul_nonsing_inv _ hdet, mul_one]
  rw [e, mulVec, dotProduct, Finset.sum_eq_single 0]
  · rw [isLowerUnitriangular_upperNormaliser_mul h le_rfl, one_apply_eq, one_mul]
  · intro j _ hj
    rw [isLowerUnitriangular_upperNormaliser_mul h (Fin.zero_le j), one_apply_ne hj.symm,
      zero_mul]
  · simp

variable {K : Type*} [Field K] {ι : Type*}

/-- The first coordinate of a word vector in a frame of word vectors is a ratio of minors. -/
theorem inv_mulVec_wordVec_zero {n : ℕ} (Z : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (v : Fin (n + 1) → K) (w₀ l : List ι) (w : Fin n → List ι) :
    ((wordMatrix Z v (Fin.cons w₀ w))⁻¹ *ᵥ wordVec Z v l) 0 =
      (wordMatrix Z v (Fin.cons l w)).det / (wordMatrix Z v (Fin.cons w₀ w)).det := by
  have e : (wordMatrix Z v (Fin.cons w₀ w)).updateCol 0 (wordVec Z v l) =
      wordMatrix Z v (Fin.cons l w) := by
    ext r i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [wordMatrix_apply, Fin.succ_ne_zero]
  rw [inv_def, smul_mulVec, ← cramer_eq_adjugate_mulVec, Pi.smul_apply, cramer_apply, e,
    Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]

variable [Finite ι] (V : ValuationSubring K)

/-- **The valuative criterion.**  Some chart of a cyclic triple with diagonal entries in a
valuation ring has all normalised word vectors in the valuation ring. -/
theorem exists_integral_chart :
    ∀ {n : ℕ} {Z : ι → Matrix (Fin (n + 1)) (Fin (n + 1)) K} {v : Fin (n + 1) → K},
      (∀ a, (Z a).BlockTriangular id) → (∀ a i, Z a i i ∈ V) → IsCyclic Z v →
      ∃ w ∈ chartWords ι n, cornerMinors (wordMatrix Z v w) ≠ 0 ∧
        ∀ l i, (upperNormaliser (wordMatrix Z v w) *ᵥ wordVec Z v l) i ∈ V
  | 0, Z, v, hZ, hdiag, h => by
    obtain ⟨w, hw, hne⟩ := h.exists_mem_chartWords hZ
    obtain rfl : w = fun _ => [] := hw
    refine ⟨_, rfl, hne, fun l i => ?_⟩
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    induction l with
    | nil =>
      rw [show (upperNormaliser (wordMatrix Z v fun _ => []) *ᵥ wordVec Z v []) 0 =
        (upperNormaliser (wordMatrix Z v fun _ => []) * wordMatrix Z v fun _ => []) 0 0 from rfl,
        isLowerUnitriangular_upperNormaliser_mul hne.isUnit le_rfl, one_apply_eq]
      exact V.one_mem
    | cons a l ih =>
      have e : wordVec Z v (a :: l) = Z a 0 0 • wordVec Z v l := by
        funext r
        obtain rfl : r = 0 := Fin.fin_one_eq_zero r
        simp [wordVec, mulVec, dotProduct]
      rw [e, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact V.mul_mem _ _ (hdiag a 0) ih
  | n + 1, Z, v, hZ, hdiag, h => by
    classical
    have := Fintype.ofFinite ι
    have hZ' : ∀ a i, Z a (Fin.succ i) 0 = 0 := fun a i => hZ a (Fin.succ_pos i)
    obtain ⟨w, hw, hne, hint⟩ := exists_integral_chart (Z := dropFirst Z) (v := v ∘ Fin.succ)
      (fun a r s hrs => hZ a (Fin.succ_lt_succ_iff.mpr hrs)) (fun a i => hdiag a i.succ)
      (h.dropFirst hZ')
    have hdet := isUnit_det_of_cornerMinors hne.isUnit
    have hnil := (isSuffixClosed_of_mem_chartWords hw).nil
    set y : List ι → K := fun l => reducedCoord Z v w (wordVec Z v l) with hy
    have hdety : ∀ l, (wordMatrix Z v (Fin.cons l w)).det =
        (wordMatrix (dropFirst Z) (v ∘ Fin.succ) w).det * y l :=
      det_wordMatrix_cons hZ' hdet
    have hspan := (isCyclic_iff_span_det_eq_top hZ' hdet hnil).mp h
    have : Nonempty (ι × Fin (n + 1)) := by
      by_contra hempty
      have := not_nonempty_iff.1 hempty
      exact top_ne_bot (hspan.symm.trans (Ideal.span_eq_bot.2 fun x hx => by
        obtain ⟨p, -⟩ := hx
        exact isEmptyElim p))
    obtain ⟨⟨a₀, j₀⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : ι × Fin (n + 1) => V.valuation (y (p.1 :: w p.2))) Finset.univ_nonempty
    set c := y (a₀ :: w j₀) with hc
    have hc0 : c ≠ 0 := by
      intro h0
      have hbot : Ideal.span (Set.range fun p : ι × Fin (n + 1) =>
          (wordMatrix Z v (Fin.cons (p.1 :: w p.2) w)).det) = ⊥ := by
        refine Ideal.span_eq_bot.2 ?_
        rintro _ ⟨p, rfl⟩
        have hp := hmax p (Finset.mem_univ p)
        rw [h0, map_zero, le_zero_iff, map_eq_zero] at hp
        show (wordMatrix Z v (Fin.cons (p.1 :: w p.2) w)).det = 0
        rw [hdety, hp, mul_zero]
      exact top_ne_bot (hspan.symm.trans hbot)
    have hW : cornerMinors (wordMatrix Z v (Fin.cons (a₀ :: w j₀) w)) ≠ 0 := by
      rw [cornerMinors_wordMatrix_cons hZ', hdety]
      exact mul_ne_zero (mul_ne_zero hdet.ne_zero hc0) hne
    refine ⟨_, cons_mem_chartWords hw a₀ j₀, hW, fun l => ?_⟩
    have hsub : (wordMatrix Z v (Fin.cons (a₀ :: w j₀) w)).submatrix Fin.succ Fin.succ =
        wordMatrix (dropFirst Z) (v ∘ Fin.succ) w := by
      ext r i
      simp [wordMatrix_apply, ← wordVec_comp_succ hZ']
    refine Fin.cases ?_ (fun i => ?_)
    · rw [upperNormaliser_mulVec_zero hW.isUnit, inv_mulVec_wordVec_zero, hdety, hdety,
        mul_div_mul_left _ _ hdet.ne_zero, ← hc]
      have hcol : ∀ i, y (w i) = 0 := fun i => by
        have hz : (wordMatrix Z v (Fin.cons (w i) w)).det = 0 :=
          det_zero_of_column_eq (Fin.succ_ne_zero i).symm fun r => by simp [wordMatrix_apply]
        rwa [hdety, mul_eq_zero, or_iff_right hdet.ne_zero] at hz
      induction l with
      | nil =>
        obtain ⟨j, hj⟩ := hnil
        rw [show y [] = 0 from hj ▸ hcol j, zero_div]
        exact V.zero_mem
      | cons a l ih =>
        set d := (wordMatrix (dropFirst Z) (v ∘ Fin.succ) w)⁻¹ *ᵥ (wordVec Z v l ∘ Fin.succ)
        let T : (Fin (n + 1 + 1) → K) →ₗ[K] K :=
          LinearMap.proj 0 - ∑ i, wordVec Z v (w i) 0 •
            (LinearMap.proj i ∘ₗ ((wordMatrix (dropFirst Z) (v ∘ Fin.succ) w)⁻¹).mulVecLin ∘ₗ
              LinearMap.funLeft K K Fin.succ)
        have hT : ∀ x, T x = reducedCoord Z v w x := fun x => by
          simp [T, reducedCoord, LinearMap.funLeft, Function.comp_def, mul_comm]
        have he : T (Z a *ᵥ Pi.single 0 1) = Z a 0 0 := by
          have e : (Z a *ᵥ Pi.single 0 1) ∘ Fin.succ = 0 := by
            funext i
            simp [hZ']
          rw [hT, reducedCoord, e]
          simp
        have hya : y (a :: l) = Z a 0 0 * y l + ∑ i, d i * y (a :: w i) := by
          show reducedCoord Z v w (Z a *ᵥ wordVec Z v l) = _
          rw [← hT]
          conv_lhs => rw [eq_reducedCoord_add_sum hZ' hdet (wordVec Z v l)]
          simp only [mulVec_add, mulVec_smul, mulVec_sum, map_add, map_smul, map_sum, he,
            smul_eq_mul, mul_comm (Z a 0 0)]
          simp only [hT]
          rfl
        rw [hya, add_div, mul_div_assoc, div_eq_mul_inv (∑ i, _), Finset.sum_mul]
        refine V.add_mem _ _ (V.mul_mem _ _ (hdiag a 0) ih) (V.toSubring.sum_mem fun i _ => ?_)
        rw [← div_eq_mul_inv, mul_div_assoc]
        refine V.mul_mem _ _ ?_ ?_
        · -- the coordinates in the frame of `w` are integral
          set M := wordMatrix (dropFirst Z) (v ∘ Fin.succ) w
          set N := upperNormaliser M * M
          have hN : IsLowerUnitriangular N :=
            isLowerUnitriangular_upperNormaliser_mul hne.isUnit
          let N' : Matrix (Fin (n + 1)) (Fin (n + 1)) V := Matrix.of fun r s =>
            ⟨N r s, hint (w s) r⟩
          have hN' : N'.map (algebraMap V K) = N := rfl
          have hdetN : N'.det = 1 := by
            refine Subtype.val_injective ?_
            show algebraMap V K N'.det = 1
            rw [RingHom.map_det, RingHom.mapMatrix_apply, hN',
              det_of_isLowerTriangular _ fun r s hrs => ?_]
            · exact Finset.prod_eq_one fun r _ => (hN le_rfl).trans (one_apply_eq r)
            · exact (hN (OrderDual.toDual_lt_toDual.mp hrs).le).trans
                (one_apply_ne (OrderDual.toDual_lt_toDual.mp hrs).ne)
          let u : Fin (n + 1) → V := fun r => ⟨_, hint l r⟩
          have hu : algebraMap V K ∘ u =
              upperNormaliser M *ᵥ wordVec (dropFirst Z) (v ∘ Fin.succ) l := rfl
          have hd : d = algebraMap V K ∘ (N'.adjugate *ᵥ u) := by
            have h1 : N *ᵥ (algebraMap V K ∘ (N'.adjugate *ᵥ u)) = algebraMap V K ∘ u := by
              funext r
              rw [← hN', Function.comp_apply, ← RingHom.map_mulVec, mulVec_mulVec, mul_adjugate,
                hdetN, one_smul, one_mulVec]
            rw [hu] at h1
            have h2 := congrArg (fun x => (upperNormaliser M)⁻¹ *ᵥ x) h1
            simp only [mulVec_mulVec, N, nonsing_inv_mul_cancel_left _ _
              (isUnit_det_upperNormaliser hne.isUnit), nonsing_inv_mul _
              (isUnit_det_upperNormaliser hne.isUnit), one_mulVec] at h2
            show M⁻¹ *ᵥ (wordVec Z v l ∘ Fin.succ) = _
            rw [wordVec_comp_succ hZ', ← h2, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
          rw [hd]
          exact Subtype.prop _
        · rw [← ValuationSubring.valuation_le_one_iff, map_div₀,
            div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hc0))]
          exact hmax (a, i) (Finset.mem_univ _)
    · have htri := blockTriangular_upperNormaliser
        (wordMatrix Z v (Fin.cons (a₀ :: w j₀) w))
      have e : (upperNormaliser (wordMatrix Z v (Fin.cons (a₀ :: w j₀) w)) *ᵥ wordVec Z v l)
          i.succ = (upperNormaliser (wordMatrix (dropFirst Z) (v ∘ Fin.succ) w) *ᵥ
            wordVec (dropFirst Z) (v ∘ Fin.succ) l) i := by
        rw [← hsub, ← upperNormaliser_submatrix_succ hW.isUnit, ← wordVec_comp_succ hZ', mulVec,
          mulVec, dotProduct, dotProduct, Fin.sum_univ_succ, show upperNormaliser
            (wordMatrix Z v (Fin.cons (a₀ :: w j₀) w)) i.succ 0 = 0 from htri (Fin.succ_pos i),
          zero_mul, zero_add]
        rfl
      rw [e]
      exact hint l i

variable {n : ℕ} {Z : ι → Matrix (Fin n) (Fin n) K} {v : Fin n → K} {w w₀ : Fin n → List ι}

omit [Finite ι] in
/-- The word vectors normalised by a chart are integral if those of another chart are and the
ratio of the minor products is. -/
theorem upperNormaliser_mulVec_mem_of_ratio (hw : cornerMinors (wordMatrix Z v w) ≠ 0)
    (hw₀ : cornerMinors (wordMatrix Z v w₀) ≠ 0)
    (hint : ∀ l i, (upperNormaliser (wordMatrix Z v w₀) *ᵥ wordVec Z v l) i ∈ V)
    (hr : cornerMinors (wordMatrix Z v w₀) / cornerMinors (wordMatrix Z v w) ∈ V)
    (l : List ι) (i : Fin n) :
    (upperNormaliser (wordMatrix Z v w) *ᵥ wordVec Z v l) i ∈ V := by
  set β₀ := upperNormaliser (wordMatrix Z v w₀)
  let G : Matrix (Fin n) (Fin n) V := Matrix.of fun r s => ⟨_, hint (w s) r⟩
  have hG : G.map (algebraMap V K) = β₀ * wordMatrix Z v w := rfl
  have hβ₀ := blockTriangular_upperNormaliser (wordMatrix Z v w₀)
  have hdet₀ := isUnit_det_upperNormaliser hw₀.isUnit
  have hGu : IsUnit (cornerMinors G) := by
    refine IsUnit.of_mul_eq_one ⟨_, hr⟩ (Subtype.val_injective ?_)
    show algebraMap V K (cornerMinors G) *
      (cornerMinors (wordMatrix Z v w₀) / cornerMinors (wordMatrix Z v w)) = 1
    rw [← cornerMinors_map, hG, cornerMinors_mul hβ₀, mul_assoc, mul_div_cancel₀ _ hw,
      ← cornerMinors_mul hβ₀, cornerMinors]
    exact Finset.prod_eq_one fun j _ =>
      (isLowerUnitriangular_upperNormaliser_mul hw₀.isUnit).cornerMinor j
  have e : upperNormaliser (wordMatrix Z v w) =
      (upperNormaliser G).map (algebraMap V K) * β₀ := by
    have ht : ((upperNormaliser G).map (algebraMap V K)).BlockTriangular id := fun r s h => by
      simp [blockTriangular_upperNormaliser G h]
    refine (eq_upperNormaliser hw.isUnit (ht.mul hβ₀) ?_ fun r s h => ?_).symm
    · rw [det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact ((isUnit_det_upperNormaliser hGu).map _).mul hdet₀
    · rw [mul_assoc, ← hG, ← Matrix.map_mul, map_apply,
        isLowerUnitriangular_upperNormaliser_mul hGu h, one_apply, one_apply]
      split_ifs <;> simp
  rw [e, ← mulVec_mulVec, mulVec, dotProduct]
  exact V.toSubring.sum_mem fun j _ => V.mul_mem _ _ (Subtype.prop _) (hint l j)

omit [Finite ι] in
/-- If the normalised word vectors are integral, so is the normalised triple. -/
theorem normalised_mem (hw : cornerMinors (wordMatrix Z v w) ≠ 0)
    (hint : ∀ l i, (upperNormaliser (wordMatrix Z v w) *ᵥ wordVec Z v l) i ∈ V)
    {x : K} (hx : x ∈ normalisedEntries Z v w) : x ∈ V := by
  set β := upperNormaliser (wordMatrix Z v w)
  set N := β * wordMatrix Z v w
  rcases hx with ⟨⟨a, r, s⟩, rfl⟩ | ⟨r, rfl⟩
  · have hN : IsLowerUnitriangular N := isLowerUnitriangular_upperNormaliser_mul hw.isUnit
    let N' : Matrix (Fin n) (Fin n) V := Matrix.of fun r s => ⟨N r s, hint (w s) r⟩
    have hN' : N'.map (algebraMap V K) = N := rfl
    let A : Matrix (Fin n) (Fin n) V := Matrix.of fun r s => ⟨_, hint (a :: w s) r⟩
    have hA : A.map (algebraMap V K) = β * Z a * wordMatrix Z v w := by
      ext r s
      show (β *ᵥ (Z a *ᵥ wordVec Z v (w s))) r = _
      rw [mulVec_mulVec]
      rfl
    have hdetN : N'.det = 1 := by
      refine Subtype.val_injective ?_
      show algebraMap V K N'.det = 1
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hN',
        det_of_isLowerTriangular _ fun r s hrs => ?_]
      · exact Finset.prod_eq_one fun r _ => (hN le_rfl).trans (one_apply_eq r)
      · exact (hN (OrderDual.toDual_lt_toDual.mp hrs).le).trans
          (one_apply_ne (OrderDual.toDual_lt_toDual.mp hrs).ne)
    have e : β * Z a * β⁻¹ = (A * N'.adjugate).map (algebraMap V K) := by
      have hinv : N'.adjugate.map (algebraMap V K) = N⁻¹ := by
        refine (inv_eq_right_inv ?_).symm
        rw [← hN', ← Matrix.map_mul, mul_adjugate, hdetN, one_smul,
          Matrix.map_one _ (map_zero _) (map_one _)]
      rw [Matrix.map_mul, hA, hinv, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc (β * Z a),
        mul_nonsing_inv _ (isUnit_det_of_cornerMinors hw.isUnit), mul_one]
    show (β * Z a * β⁻¹) r s ∈ V
    rw [e]
    exact Subtype.prop _
  · exact hint [] r

end OblomkovRozansky
