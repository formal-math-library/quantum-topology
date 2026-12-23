/-
Determinants of transfer matrices along the successor permutation of a finite set of passages.
-/
import Canon.Lemmas.Reidemeister.GaussMoves
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.List.Nodup

/-!
# Transfer determinants

A finite set `H` of passages with a successor permutation `σ` and a matrix `Λ` that gives the
values that leave the passages in terms of the values that enter them gives a linear system for
the values `x` on the edges that leave the passages: `x p = ∑ r, Λ p r * x (σ⁻¹ r)`.  Its
determinant is `Reidemeister.transferDet σ Λ`.

## Main results

* `Reidemeister.transferDet_skipList`: passages that copy their value can be skipped; a component
  of such passages alone makes the determinant vanish.
* `Reidemeister.transferDet_of_embedding`: passages with zero rows can be left out.
* `Reidemeister.transferDet_mul_det_of_exits`: two systems that send, along a set `I` of inner
  edges, the same values to the other edges have determinants in the ratio of their inner
  determinants.
-/

open Matrix

namespace Reidemeister

variable {H : Type*} [Fintype H] [DecidableEq H] {R : Type*} [CommRing R]

/-- The determinant of the system `x p = ∑ r, Λ p r * x (σ⁻¹ r)` on the values of the edges that
leave the passages. -/
def transferDet (σ : Equiv.Perm H) (Λ : Matrix H H R) : R :=
  (1 - Λ.submatrix id σ).det

/-- A conjugation of the successor permutation is a renaming of the rows and columns. -/
theorem transferDet_conj (σ τ : Equiv.Perm H) (Λ : Matrix H H R) :
    transferDet (τ * σ * τ⁻¹) Λ = transferDet σ (Λ.submatrix τ τ) := by
  unfold transferDet
  rw [← det_submatrix_equiv_self τ (1 - Λ.submatrix id (τ * σ * τ⁻¹))]
  congr 1
  ext p k
  simp [one_apply]

/-! ### Passages that copy their value -/

/-- The matrix with the rows of a list of passages erased. -/
def eraseRows (l : List H) (Λ : Matrix H H R) : Matrix H H R :=
  Matrix.of fun p r => if p ∈ l then 0 else Λ p r

/-- A passage that copies its value can be skipped; if it is alone on its component the
determinant vanishes. -/
theorem transferDet_skipPoint (σ : Equiv.Perm H) {Λ : Matrix H H R} {q : H}
    (hrow : ∀ r, Λ q r = if r = q then 1 else 0) (hcol : ∀ p, Λ p q = if p = q then 1 else 0) :
    transferDet σ Λ =
      if σ q = q then 0 else transferDet (skipPoint σ q) (eraseRows [q] Λ) := by
  split_ifs with hq
  · refine det_eq_zero_of_row_eq_zero q fun k => ?_
    have hk : σ k = q ↔ q = k := ⟨fun h => σ.injective (hq.trans h.symm), fun h => h ▸ hq⟩
    simp [hrow, one_apply, hk]
  set p := σ.symm q with hp
  have hσp : σ p = q := σ.apply_symm_apply q
  have hpq : p ≠ q := fun h => hq (by rw [← h]; exact hσp.trans h.symm)
  unfold transferDet
  rw [← det_updateCol_add_self (1 - Λ.submatrix id σ) hpq]
  refine det_eq_of_forall_row_eq_smul_add_const
    (fun i => if i = q then 0 else -Λ i (σ q)) q (if_pos rfl) fun i k => ?_
  have hrow' : ∀ k, eraseRows [q] Λ q k = 0 := fun k => by simp [eraseRows]
  rcases eq_or_ne k p with rfl | hkp
  · rw [updateCol_self]
    rcases eq_or_ne i q with rfl | hiq
    · simp [hrow, hrow', one_apply, hσp, hq, Ne.symm hpq]
    · simp [one_apply, eraseRows, skipPoint_apply_of_eq σ hσp, hσp, hcol, hiq, Ne.symm hpq]
      ring
  rw [updateCol_ne hkp]
  rcases eq_or_ne k q with rfl | hkq
  · rcases eq_or_ne i k with rfl | hiq
    · simp [hrow, hrow', one_apply, hq]
    · have h0 : eraseRows [k] Λ i (skipPoint σ k k) = 0 := by
        simp [eraseRows, skipPoint_self, hcol, hiq]
      simp [one_apply, hiq, h0, hrow']
  have hσk : σ k ≠ q := fun h => hkp (σ.injective (h.trans hσp.symm))
  rcases eq_or_ne i q with rfl | hiq
  · simp [hrow, hrow', one_apply, hσk, Ne.symm hkq]
  · simp [one_apply, eraseRows, skipPoint_apply_of_ne σ hσk hkq, hiq, Ne.symm hkq]

/-- A list of passages that copy their value can be skipped; a component of such passages alone
makes the determinant vanish. -/
theorem transferDet_skipList (σ : Equiv.Perm H) {Λ : Matrix H H R} {l : List H} (hnd : l.Nodup)
    (hrow : ∀ q ∈ l, ∀ r, Λ q r = if r = q then 1 else 0)
    (hcol : ∀ q ∈ l, ∀ p, Λ p q = if p = q then 1 else 0) :
    transferDet σ Λ =
      if skipCount σ l = 0 then transferDet (skipList σ l) (eraseRows l Λ) else 0 := by
  induction l with
  | nil =>
    have h : eraseRows [] Λ = Λ := by ext p r; simp [eraseRows]
    simp [skipCount, skipList, h]
  | cons q l ih =>
    obtain ⟨hq, hnd⟩ := List.nodup_cons.1 hnd
    rw [ih hnd (fun a ha => hrow a (List.mem_cons_of_mem q ha))
      (fun a ha => hcol a (List.mem_cons_of_mem q ha))]
    have hr : ∀ r, eraseRows l Λ q r = if r = q then 1 else 0 := fun r => by
      simp [eraseRows, hq, hrow q List.mem_cons_self]
    have hc : ∀ p, eraseRows l Λ p q = if p = q then 1 else 0 := fun p => by
      by_cases hp : p ∈ l
      · simp [eraseRows, hp, show p ≠ q from fun h => hq (h ▸ hp)]
      · simp [eraseRows, hp, hcol q List.mem_cons_self]
    rw [transferDet_skipPoint (skipList σ l) hr hc]
    have he : eraseRows [q] (eraseRows l Λ) = eraseRows (q :: l) Λ := by
      ext p r
      by_cases hp : p = q <;> simp [eraseRows, hp]
    rw [he]
    simp only [skipCount, skipList]
    split_ifs <;> simp_all

/-- Passages with zero rows can be left out. -/
theorem transferDet_of_embedding {H₀ : Type*} [Fintype H₀] [DecidableEq H₀] {f : H₀ → H}
    (hf : Function.Injective f) {σ₀ : Equiv.Perm H₀} {σ : Equiv.Perm H}
    (hσ : ∀ p, σ (f p) = f (σ₀ p)) {Λ : Matrix H H R}
    (hzero : ∀ p, p ∉ Set.range f → ∀ r, Λ p r = 0) :
    transferDet σ Λ = transferDet σ₀ (Λ.submatrix f f) := by
  classical
  unfold transferDet
  rw [twoBlockTriangular_det (1 - Λ.submatrix id σ) fun a => ∃ p, f p = a]
  · have h1 : (toSquareBlockProp (1 - Λ.submatrix id σ) fun i => ¬ ∃ p, f p = i) = 1 := by
      ext i j
      simp [toSquareBlockProp_def, one_apply, hzero _ i.2, Subtype.ext_iff]
    rw [h1, det_one, mul_one]
    let e : H₀ ≃ {a // ∃ p, f p = a} :=
      Equiv.ofBijective (fun p => ⟨f p, p, rfl⟩)
        ⟨fun p q h => hf (congrArg Subtype.val h), fun ⟨a, p, h⟩ => ⟨p, Subtype.ext h⟩⟩
    rw [← det_submatrix_equiv_self e]
    congr 1
    ext p k
    have he : ∀ p, (e p).1 = f p := fun _ => rfl
    simp [toSquareBlockProp_def, one_apply, he, hσ, hf.eq_iff]
  · intro i hi j hj
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [one_apply, hij, hzero i hi]

/-! ### Comparing two systems along inner edges -/

/-- The part of the transfer matrix that lies on the edges that leave the passages of `I`. -/
def innerMatrix (σ : Equiv.Perm H) (I : Finset H) (Λ : Matrix H H R) : Matrix H H R :=
  Matrix.of fun p k => if k ∈ I then Λ p (σ k) else 0

/-- The inner system is triangular for a height that falls along the inner edges. -/
theorem det_one_sub_innerMatrix_eq_one {σ : Equiv.Perm H} {I : Finset H} {Λ : Matrix H H R}
    (b : H → ℕ) (h : ∀ p, ∀ k ∈ I, Λ p (σ k) ≠ 0 → b p < b k) :
    (1 - innerMatrix σ I Λ).det = 1 := by
  have hle : ∀ p k, b k ≤ b p → innerMatrix σ I Λ p k = 0 := fun p k hb => by
    unfold innerMatrix
    rw [of_apply, ite_eq_right_iff]
    exact fun hk => by_contra fun hne => absurd (h p k hk hne) (not_lt.2 hb)
  have hT : BlockTriangular (1 - innerMatrix σ I Λ) b := fun p k hb => by
    rw [Matrix.sub_apply, hle p k hb.le, sub_zero, one_apply_ne]
    rintro rfl
    exact lt_irrefl _ hb
  rw [hT.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have h1 : (1 - innerMatrix σ I Λ).toSquareBlock b a = 1 := by
    ext i j
    simp [toSquareBlock_def, one_apply, hle i j (by rw [i.2, j.2]), Subtype.ext_iff]
  rw [h1, det_one]

/-- The inner determinant of a single inner edge. -/
theorem det_one_sub_innerMatrix_singleton (σ : Equiv.Perm H) (k : H) (Λ : Matrix H H R) :
    (1 - innerMatrix σ {k} Λ).det = 1 - Λ k (σ k) := by
  have h : 1 - innerMatrix σ {k} Λ =
      updateCol (1 : Matrix H H R) k (fun i => (1 - innerMatrix σ {k} Λ) i k) := by
    ext i j
    rcases eq_or_ne j k with rfl | hj <;> simp [innerMatrix, *]
  rw [h, ← cramer_apply, cramer_one]
  simp [innerMatrix]

/-- The values that enter the passages, when the edges of `I` carry `v` and the others `u`. -/
def innerInput (σ : Equiv.Perm H) (I : Finset H) (v u : H → R) (r : H) : R :=
  if σ.symm r ∈ I then v (σ.symm r) else u r

omit [Fintype H] [CommRing R] in
/-- The value at the head of an inner edge. -/
theorem innerInput_head (σ : Equiv.Perm H) {I : Finset H} {k r : H} (v u : H → R) (hk : k ∈ I)
    (h : σ k = r) : innerInput σ I v u r = v k := by
  subst h
  simp [innerInput, hk]

omit [Fintype H] [CommRing R] in
/-- The value at a passage that is not the head of an inner edge. -/
theorem innerInput_free (σ : Equiv.Perm H) {I : Finset H} {r : H} (v u : H → R)
    (h : ∀ k ∈ I, σ k ≠ r) : innerInput σ I v u r = u r :=
  if_neg fun hr => h _ hr (σ.apply_symm_apply r)

/-- Two systems that send, for any values on the entering edges, the same values to the edges
outside `I` have transfer determinants in the ratio of their inner determinants. -/
theorem transferDet_mul_det_of_exits {σ : Equiv.Perm H} (I : Finset H) {Λ Λ' : Matrix H H R}
    (hN : IsUnit (1 - innerMatrix σ I Λ).det) (hN' : IsUnit (1 - innerMatrix σ I Λ').det)
    (hexit : ∀ u v v' : H → R, v = Λ *ᵥ innerInput σ I v u → v' = Λ' *ᵥ innerInput σ I v' u →
      ∀ p ∉ I, v p = v' p) :
    transferDet σ Λ * (1 - innerMatrix σ I Λ').det =
      transferDet σ Λ' * (1 - innerMatrix σ I Λ).det := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : Matrix H H R → Matrix H H R,
      ∀ M p k, E M p k = if k ∈ I then 0 else M p (σ k) :=
    ⟨fun M => Matrix.of fun p k => if k ∈ I then 0 else M p (σ k), fun _ _ _ => rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Matrix H H R → Matrix H H R,
      ∀ M, K M = (1 - innerMatrix σ I M)⁻¹ * E M := ⟨_, fun _ => rfl⟩
  have hfac : ∀ M, IsUnit (1 - innerMatrix σ I M).det →
      transferDet σ M = (1 - innerMatrix σ I M).det * (1 - K M).det := by
    intro M hM
    rw [← det_mul, Matrix.mul_sub, Matrix.mul_one, hK, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hM, Matrix.one_mul]
    unfold transferDet
    congr 1
    ext p k
    by_cases hk : k ∈ I <;> simp [hE, innerMatrix, hk]
  have hcol : ∀ M p, ∀ k ∈ I, K M p k = 0 := fun M p k hk => by
    simp [hK, hE, Matrix.mul_apply, hk]
  have hred : ∀ M, (1 - K M).det = (toSquareBlockProp (1 - K M) fun i => ¬ i ∈ I).det := by
    intro M
    have h1 : toSquareBlockProp (1 - K M) (· ∈ I) = 1 := by
      ext i j
      rw [toSquareBlockProp_def, of_apply, Matrix.sub_apply, hcol M i.1 j.1 j.2, sub_zero]
      by_cases h : i = j
      · subst h; simp
      · rw [one_apply_ne h, one_apply_ne fun hv => h (Subtype.ext hv)]
    rw [twoBlockTriangular_det (1 - K M) (· ∈ I), h1]
    · simp
    intro i hi j hj
    simp [hcol M i j hj, one_apply_ne (fun h => hi (h ▸ hj) : i ≠ j)]
  have hsol : ∀ M, IsUnit (1 - innerMatrix σ I M).det → ∀ k ∉ I,
      (fun p => K M p k) = M *ᵥ innerInput σ I (fun p => K M p k) (Pi.single (σ k) 1) := by
    intro M hM k hk
    have hmul : (1 - innerMatrix σ I M) * K M = E M := by
      rw [hK, ← Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.one_mul]
    funext p
    have h := congrFun (congrFun hmul p) k
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, sub_eq_iff_eq_add] at h
    rw [h, mulVec, dotProduct, Matrix.mul_apply, ← Equiv.sum_comp σ fun r => M p r * _]
    have hterm : ∀ j, M p (σ j) * innerInput σ I (fun q => K M q k) (Pi.single (σ k) 1) (σ j) =
        innerMatrix σ I M p j * K M j k + (if j = k then M p (σ k) else 0) := by
      intro j
      by_cases hj : j ∈ I
      · simp [innerInput, innerMatrix, hj, show j ≠ k from fun h => hk (h ▸ hj)]
      · by_cases hjk : j = k
        · subst hjk
          simp [innerInput, innerMatrix, hj]
        · simp [innerInput, innerMatrix, hj, hjk]
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k), add_comm]
    simp [hE, hk]
  have hblock : (toSquareBlockProp (1 - K Λ) fun i => ¬ i ∈ I) =
      toSquareBlockProp (1 - K Λ') fun i => ¬ i ∈ I := by
    ext i j
    have h := hexit _ _ _ (hsol Λ hN j j.2) (hsol Λ' hN' j j.2) i i.2
    simp [toSquareBlockProp_def, h]
  rw [hfac Λ hN, hfac Λ' hN', hred, hred, hblock]
  ring

end Reidemeister
