/-
The traces weighted by the letters on the tensor powers of the vector module are Schur
polynomials on the matrix units.
-/
import Canon.Lemmas.QuantumInvariant.TypeACabling.SymmetricWords
import Canon.Lemmas.QuantumInvariant.TypeACabling.VectorTrace
import Canon.Lemmas.QuantumInvariant.TypeACabling.WordTrace
import Canon.Lemmas.Hecke.TensorShapes
import Canon.Lemmas.SymmetricFunction.MonotoneWords

/-!
# The character of an idempotent on words

The Hecke algebra acts on the words in `n + 1` letters by the crossing of the vector module.  The
idempotent of one row projects onto the deformed symmetric tensors, so for the traces weighted by
`y` its value is the complete function of `y`; by `HeckeAlgebraB.ContentRep.IsTraceFamily` the
value at the matrix unit of a tableau of shape `λ` is the Schur polynomial of `λ` in `y`.

## Main results

* `QuantumInvariant.isTraceFamily_vectorWeightTrace`: the family.
* `QuantumInvariant.rowValue_vectorWeightTrace`: its values on the rows.
* `QuantumInvariant.vectorWeightTrace_matUnit`: its values on the matrix units.
-/

open Finset

namespace QuantumInvariant

open IsLinkValue HeckeAlgebraB HeckeAlgebraB.ContentRep JacobiTrudi YoungDiagram

variable {K : Type*} [Field K] {n : ℕ} (t : Kˣ)

/-- An entry of the crossing joins a pair of letters to itself or to its swap. -/
theorem vectorCrossing_support (p q : Fin (n + 1) × Fin (n + 1))
    (h : vectorCrossing t p q ≠ 0) : q = p ∨ q = p.swap := by
  by_contra hne
  rw [not_or] at hne
  apply h
  rw [vectorCrossing, Matrix.of_apply, if_neg (fun e => hne.1 e.symm),
    if_neg fun e => hne.2 (Prod.ext e.2.symm e.1.symm)]

/-- The crossing at two slots of a word involves the word and the word with the two exchanged. -/
theorem siteOp_vectorCrossing_mulVec {m : ℕ} (i : Fin (m - 1)) (v : (Fin m → Fin (n + 1)) → K)
    (g : Fin m → Fin (n + 1)) :
    (siteOp i (vectorCrossing t)).mulVec v g =
      (if g (leftPlace i) = g (rightPlace i) then (t : K) ^ n
        else if g (leftPlace i) < g (rightPlace i) then
          (t : K)⁻¹ * ((t : K) ^ (n + 1) - ((t : K) ^ (n + 1))⁻¹) else 0) * v g +
      (if g (leftPlace i) = g (rightPlace i) then 0
        else (t : K)⁻¹ * v (g ∘ Equiv.swap (leftPlace i) (rightPlace i))) := by
  classical
  set σ := Equiv.swap (leftPlace i) (rightPlace i) with hσ
  have hzero : ∀ h, h ≠ g → h ≠ g ∘ σ → siteOp i (vectorCrossing t) g h = 0 := by
    intro h h1 h2
    rw [siteOp, Matrix.of_apply]
    split_ifs with hag
    · by_contra h0
      rcases vectorCrossing_support t _ _ h0 with e | e <;>
        simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap] at e
      · refine h1 (funext fun j => ?_)
        by_cases hj : j = leftPlace i
        · rw [hj]; exact e.1
        by_cases hj' : j = rightPlace i
        · rw [hj']; exact e.2
        exact (hag j (fun e => hj (Fin.ext e)) fun e => hj' (Fin.ext e)).symm
      · refine h2 (funext fun j => ?_)
        rw [Function.comp_apply, hσ, Equiv.swap_apply_def]
        split_ifs with hj hj'
        · rw [hj]; exact e.1
        · rw [hj']; exact e.2
        · exact (hag j (fun e => hj (Fin.ext e)) fun e => hj' (Fin.ext e)).symm
    · rfl
  have hgg : siteOp i (vectorCrossing t) g g =
      if g (leftPlace i) = g (rightPlace i) then (t : K) ^ n
        else if g (leftPlace i) < g (rightPlace i) then
          (t : K)⁻¹ * ((t : K) ^ (n + 1) - ((t : K) ^ (n + 1))⁻¹) else 0 := by
    rw [siteOp, Matrix.of_apply, if_pos fun _ _ _ => rfl, vectorCrossing, Matrix.of_apply,
      if_pos rfl]
  by_cases he : g (leftPlace i) = g (rightPlace i)
  · have hgσ : g ∘ σ = g := funext fun j => by
      rw [Function.comp_apply, hσ, Equiv.swap_apply_def]
      split_ifs with hj hj' <;> first | rfl | (subst j; simp [he])
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single g (fun h hh => by
      rw [hzero h hh (hgσ.symm ▸ hh), zero_mul]), hgg, if_pos he, if_pos he, add_zero]
  · have hgσ : g ≠ g ∘ σ := fun e => he (by
      simpa [hσ] using congrFun e (leftPlace i))
    have hswap : siteOp i (vectorCrossing t) g (g ∘ σ) = (t : K)⁻¹ := by
      rw [siteOp, Matrix.of_apply, if_pos fun j hj hj' => by
        rw [Function.comp_apply, hσ, Equiv.swap_apply_of_ne_of_ne (fun e => hj (by rw [e]))
          (fun e => hj' (by rw [e]))], vectorCrossing, Matrix.of_apply]
      show (if ((g (leftPlace i), g (rightPlace i)) : Fin (n + 1) × Fin (n + 1)) =
          (g (σ (leftPlace i)), g (σ (rightPlace i))) then _ else
          if g (leftPlace i) = g (σ (rightPlace i)) ∧ g (rightPlace i) = g (σ (leftPlace i))
          then _ else _) = _
      rw [hσ, Equiv.swap_apply_left, Equiv.swap_apply_right, if_neg (by simp [he]), if_pos ⟨rfl, rfl⟩]
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_add g (g ∘ σ) hgσ
      (fun h _ hh => by rw [hzero h hh.1 hh.2, zero_mul])
      (fun h => absurd (mem_univ _) h) (fun h => absurd (mem_univ _) h), hgg, hswap, if_neg he,
      if_neg he]

/-- **The eigenvectors of a crossing** for `t ^ n` are the functions multiplied by `t ^ -(n + 1)`
when two neighbouring letters in increasing order are exchanged. -/
theorem siteOp_mulVec_eq_smul_iff {m : ℕ} (v : (Fin m → Fin (n + 1)) → K) :
    (∀ i : Fin (m - 1), (siteOp i (vectorCrossing t)).mulVec v = (t : K) ^ n • v) ↔
      IsWordSymmetric ((t : K) ^ (n + 1))⁻¹ v := by
  have ht : (t : K) ≠ 0 := t.ne_zero
  have hN : (t : K) ^ (n + 1) = t * (t : K) ^ n := pow_succ' _ _
  constructor
  · intro h i g hg
    have h1 := congrFun (h i) g
    rw [siteOp_vectorCrossing_mulVec, if_neg hg.ne, if_pos hg, if_neg hg.ne, Pi.smul_apply,
      smul_eq_mul] at h1
    refine mul_left_cancel₀ (inv_ne_zero ht) ?_
    rw [hN] at h1 ⊢
    field_simp at h1 ⊢
    linear_combination h1
  · intro h i
    funext g
    rw [siteOp_vectorCrossing_mulVec, Pi.smul_apply, smul_eq_mul]
    rcases lt_trichotomy (g (leftPlace i)) (g (rightPlace i)) with hg | hg | hg
    · rw [if_neg hg.ne, if_pos hg, if_neg hg.ne, h i g hg, hN]
      field_simp
      ring
    · rw [if_pos hg, if_pos hg, add_zero]
    · rw [if_neg hg.ne', if_neg hg.not_gt, if_neg hg.ne', zero_mul, zero_add]
      have h' := h i (g ∘ Equiv.swap (leftPlace i) (rightPlace i)) (by simpa using hg)
      rw [show (g ∘ Equiv.swap (leftPlace i) (rightPlace i)) ∘
          Equiv.swap (leftPlace i) (rightPlace i) = g from funext fun j => by simp] at h'
      rw [h', hN]
      field_simp

variable (hybe : siteOp (n := 3) 0 (vectorCrossing t (n := n)) *
      siteOp (n := 3) 1 (vectorCrossing t) * siteOp (n := 3) 0 (vectorCrossing t) =
    siteOp (n := 3) 1 (vectorCrossing t) * siteOp (n := 3) 0 (vectorCrossing t) *
      siteOp (n := 3) 1 (vectorCrossing t))
  {S : Type*} [CommRing S] [Algebra K S] (y : Fin (n + 1) → S)

/-- The action of the Hecke algebra on the words in `n + 1` letters. -/
noncomputable abbrev vectorAct (m : ℕ) :=
  heckeAct (vectorCrossing t (n := n)) (isUnit_det_vectorCrossing t) hybe
    (vectorCrossing_skein t) m

/-- The traces weighted by `y`. -/
noncomputable abbrev vectorWeightTrace (m : ℕ) :=
  wordWeightTrace (vectorCrossing t (n := n)) (isUnit_det_vectorCrossing t) hybe
    (vectorCrossing_skein t) y m

/-- The weighted traces form a multiplicative family. -/
theorem isTraceFamily_vectorWeightTrace :
    IsTraceFamily (hS t n * hS t n) (vectorWeightTrace t hybe y) :=
  isTraceFamily_wordWeightTrace _ _ _ _ y (vectorCrossing_support t)

variable (ht : Admissible (hS t n * hS t n))

/-- The row value is the complete function. -/
theorem rowValue_vectorWeightTrace (k : ℕ) :
    rowValue (vectorWeightTrace t hybe y) ht k = completeHom y k := by
  classical
  have hscal : ((hX t)⁻¹ * hS t n : Kˣ) * (t : K) ^ n = ((hS t n * hS t n : Kˣ) : K) := by
    simp only [hX, hS, Units.val_mul, inv_inv, Units.val_pow_eq_pow_val]
    ring
  have heig : ∀ (v : (Fin k → Fin (n + 1)) → K), IsWordSymmetric ((t : K) ^ (n + 1))⁻¹ v →
      ∀ u, ∃ r : K, (vectorAct t hybe k u).mulVec v = r • v ∧
        ∀ V, seminormalRep ht k u V (Std.row k) = r * if V = Std.row k then 1 else 0 := by
    intro v hv u
    induction u using HeckeAlgebraB.induction_on with
    | scalar r =>
      refine ⟨r, ?_, fun V => ?_⟩
      · rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
      · rw [AlgHom.commutes, Matrix.algebraMap_matrix_apply]
        simp
    | gen i =>
      refine ⟨((hS t n * hS t n : Kˣ) : K), ?_, fun V => ?_⟩
      · rw [vectorAct, heckeAct_T, Matrix.smul_mulVec,
          (siteOp_mulVec_eq_smul_iff t v).2 hv i, smul_smul, hscal]
      · rw [seminormalRep_T_apply_of_right ht i (Std.row k) V rfl]
        split_ifs <;> simp_all
    | add a b ha hb =>
      obtain ⟨r, h1, h2⟩ := ha
      obtain ⟨r', h1', h2'⟩ := hb
      exact ⟨r + r', by rw [map_add, Matrix.add_mulVec, h1, h1', add_smul],
        fun V => by rw [map_add, Matrix.add_apply, h2, h2', add_mul]⟩
    | mul a b ha hb =>
      obtain ⟨r, h1, h2⟩ := ha
      obtain ⟨r', h1', h2'⟩ := hb
      refine ⟨r * r', by rw [map_mul, ← Matrix.mulVec_mulVec, h1', Matrix.mulVec_smul, h1,
        smul_smul, mul_comm], fun V => ?_⟩
      rw [map_mul, Matrix.mul_apply, Fintype.sum_eq_single (Std.row k) fun W hW => by
        rw [h2' W, if_neg hW, mul_zero, mul_zero], h2', h2 V, if_pos rfl]
      ring
  rw [rowValue, wordWeightTrace_apply, completeHom_eq_sum_monotone]
  refine (sum_smul_prod_of_isWordSymmetric y (a := ((t : K) ^ (n + 1))⁻¹) _ (fun v => ?_)
    fun v hv => ?_).trans (by congr 1)
  · refine (siteOp_mulVec_eq_smul_iff t _).1 fun i => ?_
    have h : vectorAct t hybe k (T _ _ i * matUnit ht (Std.row k) (Std.row k)) =
        ((hS t n * hS t n : Kˣ) : K) • vectorAct t hybe k (matUnit ht (Std.row k) (Std.row k)) := by
      rw [T_mul_matUnit_row ht i, map_smul]
    rw [map_mul, vectorAct, heckeAct_T, smul_mul_assoc] at h
    have h' := congrArg (fun M => M.mulVec v) h
    simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at h'
    exact smul_right_injective _ (Units.ne_zero _) (h'.trans (by dsimp only; rw [smul_smul, hscal]))
  · obtain ⟨r, h1, h2⟩ := heig v hv (matUnit ht (Std.row k) (Std.row k))
    have h3 := h2 (Std.row k)
    rw [seminormalRep_matUnit ht rfl, Matrix.single_apply_same, if_pos rfl, mul_one] at h3
    rw [h1, ← h3, one_smul]

/-- **The weighted trace of a matrix unit is the Schur polynomial of its shape.** -/
theorem vectorWeightTrace_matUnit [CharZero K] {m : ℕ} (U : Std m) {N : ℕ}
    (hN : U.shape.colLen 0 ≤ N) :
    vectorWeightTrace t hybe y m (matUnit ht U U) =
      jtDet (completeHom y) (U.shape.rowSeq N) := by
  rw [(isTraceFamily_vectorWeightTrace t hybe y).apply_matUnit_eq_jtDet ht N U hN]
  exact congrArg (fun h => jtDet h (U.shape.rowSeq N))
    (funext (rowValue_vectorWeightTrace t hybe y ht))

end QuantumInvariant
