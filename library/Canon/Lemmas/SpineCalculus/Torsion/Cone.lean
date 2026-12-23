/-
The torsion of mapping cones of chain maps given by matrices.
-/
import Canon.Lemmas.SpineCalculus.Torsion.Blocks

/-!
# Mapping cones of matrices and their torsion

For matrices `M`, `M'` of two complexes and `f` of a chain map from the second to the first,
`coneMat M M' f` are the matrices of the mapping cone, on the index types
`ι n ⊕ shiftIdx ι' n`.  The torsion of the cone

* is multiplied by a sign under renamings of the indices (`exists_matTorsion_coneMat_submatrix`)
  and by determinants under changes of bases (`matTorsion_coneMat_conj`);
* is multiplicative for block triangular chain maps (`exists_matTorsion_coneMat_fromBlocks`);
* is the same for homotopic chain maps (`matTorsion_coneMat_eq_of_homotopy`);
* is a sign for the identity (`exists_matTorsion_coneMat_one`).

All signs depend only on the index types.
-/

open Matrix

namespace SpineCalculus.Torsion

/-! ### Shifted index types -/

/-- The index types of the shift: none in degree `0`, and those of degree `n` in degree
`n + 1`. -/
abbrev shiftIdx (ι : ℕ → Type) : ℕ → Type
  | 0 => Empty
  | n + 1 => ι n

instance shiftIdxFintype (ι : ℕ → Type) [∀ n, Fintype (ι n)] : ∀ n, Fintype (shiftIdx ι n)
  | 0 => inferInstanceAs (Fintype Empty)
  | n + 1 => inferInstanceAs (Fintype (ι n))

instance shiftIdxDecidableEq (ι : ℕ → Type) [∀ n, DecidableEq (ι n)] :
    ∀ n, DecidableEq (shiftIdx ι n)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | n + 1 => inferInstanceAs (DecidableEq (ι n))

/-- Renamings of the indices give renamings of the shifted indices. -/
def shiftEquiv {ι κ : ℕ → Type} (e : ∀ n, ι n ≃ κ n) : ∀ n, shiftIdx ι n ≃ shiftIdx κ n
  | 0 => Equiv.refl _
  | n + 1 => e n

/-- The shift of a sum of index types is the sum of the shifts. -/
def shiftSumEquiv (ι κ : ℕ → Type) :
    ∀ n, shiftIdx ι n ⊕ shiftIdx κ n ≃ shiftIdx (fun n => ι n ⊕ κ n) n
  | 0 => Equiv.equivOfIsEmpty (Empty ⊕ Empty) Empty
  | n + 1 => Equiv.refl (ι n ⊕ κ n)

variable {ι ι' : ℕ → Type}

/-- The index types of a cone of bounded complexes are bounded. -/
theorem isEmpty_sum_shiftIdx {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i))
    (hι' : ∀ i, m < i → IsEmpty (ι' i)) (i : ℕ) (hi : m + 1 < i) :
    IsEmpty (ι i ⊕ shiftIdx ι' i) := by
  cases i with
  | zero => omega
  | succ i => exact ⟨fun p => p.elim (hι _ (by omega)).elim (hι' i (by omega)).elim⟩

/-! ### The matrices of the cone -/

section Mat

variable {R : Type} [CommRing R]

/-- The matrices of the shift. -/
def shiftMat (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) R) :
    ∀ n, Matrix (shiftIdx ι' n) (shiftIdx ι' (n + 1)) R
  | 0 => 0
  | n + 1 => M' n

/-- The matrices of the mapping cone: `(x, y) ↦ (∂x + (-1)^n f y, ∂y)`. -/
def coneMat (M : ∀ n, Matrix (ι n) (ι (n + 1)) R) (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) R)
    (f : ∀ n, Matrix (ι n) (ι' n) R) (n : ℕ) :
    Matrix (ι n ⊕ shiftIdx ι' n) (ι (n + 1) ⊕ shiftIdx ι' (n + 1)) R :=
  fromBlocks (M n) ((-1 : R) ^ n • f n) 0 (shiftMat M' n)

variable (M : ∀ n, Matrix (ι n) (ι (n + 1)) R) (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) R)
  (f : ∀ n, Matrix (ι n) (ι' n) R)

/-- A ring homomorphism carries the cone to the cone of the images. -/
theorem coneMat_map {S : Type} [CommRing S] (φ : R →+* S) (n : ℕ) :
    (coneMat M M' f n).map φ =
      coneMat (fun i => (M i).map φ) (fun i => (M' i).map φ) (fun i => (f i).map φ) n := by
  cases n <;> ext (i | i) (j | j) <;>
    simp [coneMat, shiftMat, map_pow, map_neg, map_mul]

variable [∀ n, Fintype (ι n)] [∀ n, Fintype (ι' n)]

/-- The cone of a chain map is a complex. -/
theorem coneMat_mul_eq_zero (hM : ∀ n, M n * M (n + 1) = 0) (hM' : ∀ n, M' n * M' (n + 1) = 0)
    (hf : ∀ n, M n * f (n + 1) = f n * M' n) (n : ℕ) :
    coneMat M M' f n * coneMat M M' f (n + 1) = 0 := by
  have hs : shiftMat M' n * shiftMat M' (n + 1) = 0 := by
    cases n with
    | zero => exact Matrix.zero_mul _
    | succ n => exact hM' n
  have h : M n * ((-1 : R) ^ (n + 1) • f (n + 1)) +
      ((-1 : R) ^ n • f n) * shiftMat M' (n + 1) = 0 := by
    rw [show shiftMat M' (n + 1) = M' n from rfl, Matrix.mul_smul, Matrix.smul_mul, hf n,
      pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  unfold coneMat
  rw [fromBlocks_multiply, hM n, hs, h]
  simp

/-- A cone that is a complex is the cone of a chain map of complexes. -/
theorem chainMap_of_coneMat_mul_eq_zero
    (h : ∀ n, coneMat M M' f n * coneMat M M' f (n + 1) = 0) :
    (∀ n, M n * M (n + 1) = 0) ∧ (∀ n, M' n * M' (n + 1) = 0) ∧
      ∀ n, M n * f (n + 1) = f n * M' n := by
  have h' : ∀ n, M n * M (n + 1) = 0 ∧
      M n * ((-1 : R) ^ (n + 1) • f (n + 1)) + ((-1 : R) ^ n • f n) * M' n = 0 ∧
      shiftMat M' n * shiftMat M' (n + 1) = 0 := fun n => by
    have hn := h n
    unfold coneMat at hn
    rw [fromBlocks_multiply, ← fromBlocks_zero, fromBlocks_inj] at hn
    obtain ⟨h1, h2, -, h4⟩ := hn
    rw [Matrix.mul_zero, add_zero] at h1
    rw [Matrix.zero_mul, zero_add] at h4
    exact ⟨h1, h2, h4⟩
  refine ⟨fun n => (h' n).1, fun n => (h' (n + 1)).2.2, fun n => ?_⟩
  have h2 := (h' n).2.1
  rw [Matrix.mul_smul, Matrix.smul_mul, pow_succ, mul_neg_one, neg_smul, neg_add_eq_zero] at h2
  have h3 := congrArg (fun A => (-1 : R) ^ n • A) h2
  simpa [smul_smul, ← mul_pow] using h3

end Mat

/-! ### Torsion -/

variable {F : Type} [Field F] [∀ n, Fintype (ι n)] [∀ n, Fintype (ι' n)]
  [∀ n, DecidableEq (ι n)] [∀ n, DecidableEq (ι' n)]

/-- Renaming the indices multiplies the torsion of a cone by a sign that only depends on the
renamings. -/
theorem exists_matTorsion_coneMat_submatrix {κ κ' : ℕ → Type} [∀ n, Fintype (κ n)]
    [∀ n, Fintype (κ' n)] [∀ n, DecidableEq (κ n)] [∀ n, DecidableEq (κ' n)]
    (e : ∀ n, κ n ≃ ι n) (e' : ∀ n, κ' n ≃ ι' n) {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i))
    (hι' : ∀ i, m < i → IsEmpty (ι' i)) :
    ∃ s : ℤˣ, ∀ (M : ∀ n, Matrix (ι n) (ι (n + 1)) F)
      (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F) (f : ∀ n, Matrix (ι n) (ι' n) F),
      matTorsion (coneMat (fun n => (M n).submatrix (e n) (e (n + 1)))
          (fun n => (M' n).submatrix (e' n) (e' (n + 1)))
          (fun n => (f n).submatrix (e n) (e' n))) =
        ((s : ℤ) : F) * matTorsion (coneMat M M' f) := by
  obtain ⟨s, hs⟩ := exists_matTorsion_submatrix (F := F)
    (fun n => Equiv.sumCongr (e n) (shiftEquiv e' n)) (isEmpty_sum_shiftIdx hι hι')
  refine ⟨s, fun M M' f => ?_⟩
  rw [← hs]
  congr 1
  funext n
  cases n <;> ext (i | i) (j | j) <;> first | exact i.elim | rfl

/-- Changes of the bases multiply the torsion of a cone by the alternating products of their
determinants. -/
theorem matTorsion_coneMat_conj {M M₂ : ∀ n, Matrix (ι n) (ι (n + 1)) F}
    {M' M'₂ : ∀ n, Matrix (ι' n) (ι' (n + 1)) F} {f f₂ : ∀ n, Matrix (ι n) (ι' n) F}
    {D : ∀ n, Matrix (ι n) (ι n) F} {D' : ∀ n, Matrix (ι' n) (ι' n) F}
    (hD : ∀ n, IsUnit (D n).det) (hD' : ∀ n, IsUnit (D' n).det)
    (hM : ∀ n, D n * M₂ n = M n * D (n + 1)) (hM' : ∀ n, D' n * M'₂ n = M' n * D' (n + 1))
    (hf : ∀ n, D n * f₂ n = f n * D' n) {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i))
    (hι' : ∀ i, m < i → IsEmpty (ι' i)) :
    matTorsion (coneMat M₂ M'₂ f₂) =
      ((∏ i ∈ Finset.range (m + 1), (D i).det ^ ((-1 : ℤ) ^ i)) *
        ∏ i ∈ Finset.range (m + 1), (D' i).det ^ ((-1 : ℤ) ^ (i + 1))) *
        matTorsion (coneMat M M' f) := by
  let S : ∀ n, Matrix (shiftIdx ι' n) (shiftIdx ι' n) F
    | 0 => 1
    | n + 1 => D' n
  have hS : ∀ n, IsUnit (S n).det
    | 0 => by rw [show S 0 = 1 from rfl, det_one]; exact isUnit_one
    | n + 1 => hD' n
  have hSM : ∀ n, S n * shiftMat M'₂ n = shiftMat M' n * S (n + 1)
    | 0 => by
      ext i
      exact (i : Empty).elim
    | n + 1 => hM' n
  rw [matTorsion_conj (M := coneMat M M' f) (D := fun n => fromBlocks (D n) 0 0 (S n))
    (fun n => by rw [det_fromBlocks_zero₂₁]; exact (hD n).mul (hS n))
    (fun n => ?_) (isEmpty_sum_shiftIdx hι hι')]
  · congr 1
    rw [Finset.prod_congr rfl fun i _ => by rw [det_fromBlocks_zero₂₁, mul_zpow],
      Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_range_succ]
      have := hι (m + 1) (Nat.lt_succ_self m)
      rw [det_isEmpty, _root_.one_zpow, mul_one]
    · rw [Finset.prod_range_succ', show S 0 = 1 from rfl, det_one, _root_.one_zpow, mul_one]
  · unfold coneMat
    rw [fromBlocks_multiply, fromBlocks_multiply]
    congr 1
    · simp [hM n]
    · rw [show S (n + 1) = D' n from rfl]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul,
        Matrix.smul_mul]
      rw [hf n]
    · simp
    · simp [hSM n]

/-- **Block triangular chain maps.**  The torsion of the cone of a block upper triangular chain
map of block upper triangular complexes, whose first diagonal block has acyclic cone, is the
product of the torsions of the cones of the diagonal blocks, up to a sign that only depends on
the index types. -/
theorem exists_matTorsion_coneMat_fromBlocks {κ κ' : ℕ → Type} [∀ n, Fintype (κ n)]
    [∀ n, Fintype (κ' n)] [∀ n, DecidableEq (κ n)] [∀ n, DecidableEq (κ' n)] {m : ℕ}
    (hι : ∀ i, m < i → IsEmpty (ι i)) (hι' : ∀ i, m < i → IsEmpty (ι' i))
    (hκ : ∀ i, m < i → IsEmpty (κ i)) (hκ' : ∀ i, m < i → IsEmpty (κ' i)) :
    ∃ s : ℤˣ, ∀ (A : ∀ n, Matrix (ι n) (ι (n + 1)) F)
      (A' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F) (fA : ∀ n, Matrix (ι n) (ι' n) F)
      (B : ∀ n, Matrix (κ n) (κ (n + 1)) F) (B' : ∀ n, Matrix (κ' n) (κ' (n + 1)) F)
      (fB : ∀ n, Matrix (κ n) (κ' n) F) (C : ∀ n, Matrix (ι n) (κ (n + 1)) F)
      (C' : ∀ n, Matrix (ι' n) (κ' (n + 1)) F) (x : ∀ n, Matrix (ι n) (κ' n) F),
      (∀ n, coneMat (fun n => fromBlocks (A n) (C n) 0 (B n))
            (fun n => fromBlocks (A' n) (C' n) 0 (B' n))
            (fun n => fromBlocks (fA n) (x n) 0 (fB n)) n *
          coneMat (fun n => fromBlocks (A n) (C n) 0 (B n))
            (fun n => fromBlocks (A' n) (C' n) 0 (B' n))
            (fun n => fromBlocks (fA n) (x n) 0 (fB n)) (n + 1) = 0) →
      matTorsion (coneMat A A' fA) ≠ 0 →
      matTorsion (coneMat (fun n => fromBlocks (A n) (C n) 0 (B n))
          (fun n => fromBlocks (A' n) (C' n) 0 (B' n))
          (fun n => fromBlocks (fA n) (x n) 0 (fB n))) =
        ((s : ℤ) : F) * (matTorsion (coneMat A A' fA) * matTorsion (coneMat B B' fB)) := by
  let E : ∀ n, (ι n ⊕ shiftIdx ι' n) ⊕ (κ n ⊕ shiftIdx κ' n) ≃
      (ι n ⊕ κ n) ⊕ shiftIdx (fun n => ι' n ⊕ κ' n) n := fun n =>
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (shiftSumEquiv ι' κ' n))
  have hsum : ∀ {α β : ℕ → Type}, (∀ i, m < i → IsEmpty (α i)) →
      (∀ i, m < i → IsEmpty (β i)) → ∀ i, m < i → IsEmpty (α i ⊕ β i) := fun ha hb i hi =>
    ⟨fun p => p.elim (ha i hi).elim (hb i hi).elim⟩
  obtain ⟨s₁, hs₁⟩ := exists_matTorsion_submatrix (F := F) E
    (isEmpty_sum_shiftIdx (hsum hι hκ) (hsum hι' hκ'))
  obtain ⟨s₂, hs₂⟩ := exists_matTorsion_fromBlocks (F := F) (isEmpty_sum_shiftIdx hι hι')
    (isEmpty_sum_shiftIdx hκ hκ')
  refine ⟨s₁ * s₂, fun A A' fA B B' fB C C' x h hA => ?_⟩
  generalize hbig : coneMat (fun n => fromBlocks (A n) (C n) 0 (B n))
    (fun n => fromBlocks (A' n) (C' n) 0 (B' n))
    (fun n => fromBlocks (fA n) (x n) 0 (fB n)) = big at h ⊢
  have hblock : (fun n => (big n).submatrix (E n) (E (n + 1))) = fun n =>
      fromBlocks (coneMat A A' fA n)
        ((big n).submatrix (E n ∘ Sum.inl) (E (n + 1) ∘ Sum.inr)) 0 (coneMat B B' fB n) := by
    funext n
    subst hbig
    cases n <;> ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      first | exact i.elim | rfl | simp [E, coneMat, shiftMat, shiftSumEquiv]
  have h' : ∀ n, (big n).submatrix (E n) (E (n + 1)) *
      (big (n + 1)).submatrix (E (n + 1)) (E (n + 1 + 1)) = 0 := fun n => by
    rw [submatrix_mul_equiv, h n, submatrix_zero, Pi.zero_apply, Pi.zero_apply]
  have h1 := hs₁ big
  rw [hblock] at h1
  rw [hs₂ _ _ _ (fun n => by rw [← congrFun hblock n, ← congrFun hblock (n + 1)]; exact h' n) hA]
    at h1
  rw [eq_intUnit_cast_mul h1, intUnit_cast_mul, mul_assoc]

/-- **Homotopic chain maps** have cones with the same torsion. -/
theorem matTorsion_coneMat_eq_of_homotopy {M : ∀ n, Matrix (ι n) (ι (n + 1)) F}
    {M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F} {f g : ∀ n, Matrix (ι n) (ι' n) F}
    (h : ∀ n, Matrix (ι (n + 1)) (ι' n) F) (h0 : g 0 = f 0 + M 0 * h 0)
    (hs : ∀ n, g (n + 1) = f (n + 1) + M (n + 1) * h (n + 1) + h n * M' n) {m : ℕ}
    (hι : ∀ i, m < i → IsEmpty (ι i)) (hι' : ∀ i, m < i → IsEmpty (ι' i)) :
    matTorsion (coneMat M M' g) = matTorsion (coneMat M M' f) := by
  let U : ∀ n, Matrix (ι n) (shiftIdx ι' n) F
    | 0 => 0
    | n + 1 => (-1 : F) ^ n • h n
  refine matTorsion_conj_of_det_eq_one (D := fun n => fromBlocks 1 (U n) 0 1)
    (fun n => by rw [det_fromBlocks_zero₂₁, det_one, det_one, one_mul]) (fun n => ?_)
    (isEmpty_sum_shiftIdx hι hι')
  unfold coneMat
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero,
    zero_add]
  congr 1
  rw [show U (n + 1) = (-1 : F) ^ n • h n from rfl, Matrix.mul_smul]
  cases n with
  | zero =>
    rw [show U 0 = 0 from rfl, Matrix.zero_mul, add_zero, h0, smul_add]
    exact add_comm _ _
  | succ n =>
    rw [show U (n + 1) = (-1 : F) ^ n • h n from rfl,
      show shiftMat M' (n + 1) = M' n from rfl, Matrix.smul_mul, hs n, pow_succ, mul_neg_one,
      neg_smul, neg_smul, neg_smul, smul_add, smul_add]
    abel

/-- The cone of the negative chain map has the same torsion up to a sign that only depends on
the index types. -/
theorem exists_matTorsion_coneMat_neg {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i))
    (hι' : ∀ i, m < i → IsEmpty (ι' i)) :
    ∃ s : ℤˣ, ∀ (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F)
      (f : ∀ n, Matrix (ι n) (ι' n) F),
      matTorsion (coneMat M M' fun n => -f n) = ((s : ℤ) : F) * matTorsion (coneMat M M' f) := by
  refine ⟨∏ i ∈ Finset.range (m + 1), (-1 : ℤˣ) ^ Fintype.card (ι' i), fun M M' f => ?_⟩
  rw [matTorsion_coneMat_conj (M := M) (M' := M') (f := f) (D := fun n => 1)
    (D' := fun n => -1) (fun n => by rw [det_one]; exact isUnit_one)
    (fun n => by rw [det_neg, det_one, mul_one]; exact (isUnit_one.neg).pow _)
    (fun n => by rw [Matrix.one_mul, Matrix.mul_one]) (fun n => by simp) (fun n => by simp)
    hι hι']
  congr 1
  rw [Finset.prod_eq_one (s := Finset.range (m + 1)) fun i _ => by rw [det_one, _root_.one_zpow],
    one_mul, Units.coe_prod, Int.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← _root_.Torsion.intUnits_cast_zpow_neg_one_pow _ (i + 1), det_neg, det_one, mul_one]
  simp

/-- The cone of the identity has torsion a sign that only depends on the index types. -/
theorem exists_matTorsion_coneMat_one {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i)) :
    ∃ s : ℤˣ, ∀ M : ∀ n, Matrix (ι n) (ι (n + 1)) F, (∀ n, M n * M (n + 1) = 0) →
      matTorsion (coneMat M M fun _ => 1) = ((s : ℤ) : F) := by
  obtain ⟨s, hs⟩ := exists_matTorsion_elementary (F := F) (ι := shiftIdx ι) (κ := ι)
    (fun n => (-1) ^ n) hι (inferInstanceAs (IsEmpty Empty)) (fun n => Equiv.refl (ι n))
  refine ⟨s, fun M hM => ?_⟩
  let G : ∀ n, Matrix (shiftIdx ι n) (ι n) F
    | 0 => 0
    | n + 1 => (-1 : F) ^ n • M n
  rw [← hs, matTorsion_conj_of_det_eq_one (D := fun n => fromBlocks 1 0 (G n) 1)
    (fun n => by rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]) (fun n => ?_)
    (isEmpty_sum_shiftIdx hι hι)]
  have hsq : (-1 : F) ^ n * (-1 : F) ^ n = 1 := by rw [← mul_pow]; simp
  unfold coneMat
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero,
    zero_add, Equiv.refl_symm, Equiv.coe_refl, submatrix_id_id]
  congr 1
  · rw [show G (n + 1) = (-1 : F) ^ n • M n from rfl, Matrix.smul_mul, Matrix.one_mul,
      smul_smul]
    simp [hsq]
  · simp
  · cases n with
    | zero => rw [show G 0 = 0 from rfl, Matrix.zero_mul]
    | succ n => rw [show G (n + 1) = (-1 : F) ^ n • M n from rfl, Matrix.smul_mul, hM n, smul_zero]
  · cases n with
    | zero =>
      ext i
      exact (i : Empty).elim
    | succ n =>
      rw [show G (n + 1) = (-1 : F) ^ n • M n from rfl, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, show shiftMat M (n + 1) = M n from rfl, smul_smul, pow_succ,
        ← mul_assoc, show (-1 : F) ^ n * (-1) ^ n = 1 by rw [← mul_pow]; simp, one_mul,
        neg_one_smul, neg_add_cancel]

end SpineCalculus.Torsion
