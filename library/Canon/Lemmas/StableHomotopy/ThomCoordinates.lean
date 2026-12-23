import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann

/-!
# Changes of coordinates for Thom spaces over Stiefel–Borel spaces

Three operations on families indexed by the coordinates of `ℝ^{q+n}`, the last `n` of which carry
the frames: `consLeft` puts a new coordinate in front of the first `q`; `splitLast` makes the last
coordinate of `ℝ^{q+(n+1)}` that first one; `extendZero` appends zero coordinates at the end. The
frames that these give, and the vectors, are computed here.

## Main definitions

* `StiefelThom.consLeft f z`, `StiefelThom.splitLast h f`, `StiefelThom.extendZero h f`.
* `StiefelThom.consLeftFrame`, `StiefelThom.splitFrame`,
  `StiefelThom.extendFrame`.
-/

open Matrix

namespace StiefelThom

variable {α : Type*} {q n N : ℕ}

/-- The family `(z, f)` indexed by the coordinates of `ℝ^{(q+1)+n}`, from a family `f` indexed by
those of `ℝ^{q+n}` and a value `z` at the new coordinate, the first of the first `q + 1`. -/
def consLeft (f : Fin q ⊕ Fin n → α) (z : α) : Fin (q + 1) ⊕ Fin n → α :=
  Sum.elim (Fin.cons (α := fun _ => α) z fun i => f (Sum.inl i)) fun j => f (Sum.inr j)

@[simp]
theorem consLeft_inl_zero (f : Fin q ⊕ Fin n → α) (z : α) : consLeft f z (Sum.inl 0) = z :=
  rfl

@[simp]
theorem consLeft_inl_succ (f : Fin q ⊕ Fin n → α) (z : α) (i : Fin q) :
    consLeft f z (Sum.inl i.succ) = f (Sum.inl i) :=
  rfl

@[simp]
theorem consLeft_inr (f : Fin q ⊕ Fin n → α) (z : α) (j : Fin n) :
    consLeft f z (Sum.inr j) = f (Sum.inr j) :=
  rfl

/-- Putting a coordinate in front of the first ones adds the product of the new entries to a dot
product. -/
theorem consLeft_dotProduct (f g : Fin q ⊕ Fin n → ℝ) (a b : ℝ) :
    consLeft f a ⬝ᵥ consLeft g b = f ⬝ᵥ g + a * b := by
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ, consLeft_inl_zero,
    consLeft_inl_succ, consLeft_inr]
  ring

/-- Putting a coordinate in front commutes with adding one after the first `q`. -/
theorem consLeft_snoc (f : Fin q ⊕ Fin n → α) (z a : α) :
    consLeft (snoc f a) z = snoc (consLeft f z) a := by
  funext i
  rcases i with i | j
  · induction i using Fin.cases with
    | zero =>
      rw [consLeft_inl_zero, show (0 : Fin (q + 1 + 1)) = (0 : Fin (q + 1)).castSucc from rfl,
        snoc_inl_castSucc, consLeft_inl_zero]
    | succ i =>
      induction i using Fin.lastCases with
      | last =>
        rw [consLeft_inl_succ, snoc_inl_last, Fin.succ_last]
        exact (snoc_inl_last (consLeft f z) a).symm
      | cast i => rw [consLeft_inl_succ, snoc_inl_castSucc, ← Fin.castSucc_succ,
          snoc_inl_castSucc, consLeft_inl_succ]
  · rfl

/-- Putting a coordinate in front commutes with putting one in front of the last `n`. -/
theorem consLeft_cons (f : Fin q ⊕ Fin n → α) (z a : α) :
    consLeft (cons f a) z = cons (consLeft f z) a := by
  funext i
  rcases i with i | j
  · induction i using Fin.cases <;> simp
  · induction j using Fin.cases <;> simp

theorem continuous_consLeft [TopologicalSpace α] {Y : Type*} [TopologicalSpace Y]
    {f : Y → Fin q ⊕ Fin n → α} {z : Y → α} (hf : Continuous f) (hz : Continuous z) :
    Continuous fun y => consLeft (f y) (z y) := by
  refine continuous_pi fun i => ?_
  rcases i with i | j
  · induction i using Fin.cases with
    | zero => simpa using hz
    | succ i => simpa using continuous_pi_iff.1 hf (Sum.inl i)
  · exact continuous_pi_iff.1 hf (Sum.inr j)

/-- For `N = n + 1`, the family indexed by the coordinates of `ℝ^{(q+1)+n}` with the same values
as a family indexed by those of `ℝ^{q+N}`, the last coordinate becoming the first. -/
def splitLast (h : N = n + 1) (f : Fin q ⊕ Fin N → α) : Fin (q + 1) ⊕ Fin n → α :=
  consLeft (fun i => f (Sum.map id (Fin.castLE (by omega)) i)) (f (Sum.inr ⟨n, by omega⟩))

/-- Moving the last coordinate preserves dot products. -/
theorem splitLast_dotProduct (h : N = n + 1) (f g : Fin q ⊕ Fin N → ℝ) :
    splitLast h f ⬝ᵥ splitLast h g = f ⬝ᵥ g := by
  subst h
  rw [splitLast, splitLast, consLeft_dotProduct]
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_castSucc, add_assoc]
  rfl

/-- Moving the last coordinate is linear. -/
theorem splitLast_add_smul (h : N = n + 1) (f g : Fin q ⊕ Fin N → ℝ) (c : ℝ) :
    splitLast h (f + c • g) = splitLast h f + c • splitLast h g := by
  funext i
  rcases i with i | j
  · induction i using Fin.cases <;> simp [splitLast]
  · simp [splitLast]

/-- Moving the last coordinate commutes with adding one after the first `q`. -/
theorem splitLast_snoc (h : N = n + 1) (f : Fin q ⊕ Fin N → α) (a : α) :
    splitLast h (snoc f a) = snoc (splitLast h f) a := by
  rw [splitLast, splitLast, ← consLeft_snoc, snoc_inr]
  congr 1
  funext i
  rcases i with i | j
  · induction i using Fin.lastCases <;> simp
  · rfl

/-- Moving the last coordinate commutes with putting one in front of the last ones. -/
theorem splitLast_cons (h : N = n + 1) (h' : N + 1 = n + 1 + 1) (f : Fin q ⊕ Fin N → α) (a : α) :
    splitLast h' (cons f a) = cons (splitLast h f) a := by
  rw [splitLast, splitLast, ← consLeft_cons]
  refine congrArg₂ consLeft (funext fun i => ?_) ?_
  · rcases i with i | j
    · rfl
    · induction j using Fin.cases with
      | zero => rfl
      | succ j => rfl
  · exact cons_inr_succ f a ⟨n, by omega⟩

theorem continuous_splitLast [TopologicalSpace α] {Y : Type*} [TopologicalSpace Y]
    (h : N = n + 1) {f : Y → Fin q ⊕ Fin N → α} (hf : Continuous f) :
    Continuous fun y => splitLast h (f y) :=
  continuous_consLeft (continuous_pi fun _ => continuous_pi_iff.1 hf _) (continuous_pi_iff.1 hf _)

/-- For `N = n + 1`, the coordinate of `ℝ^{q+N}` that a coordinate of `ℝ^{(q+1)+n}` comes from. -/
def splitIndex (h : N = n + 1) : Fin (q + 1) ⊕ Fin n → Fin q ⊕ Fin N :=
  splitLast h id

/-- Moving the last coordinate is a reindexing. -/
theorem splitLast_apply (h : N = n + 1) (f : Fin q ⊕ Fin N → α) (i : Fin (q + 1) ⊕ Fin n) :
    splitLast h f i = f (splitIndex h i) := by
  rcases i with i | j
  · induction i using Fin.cases <;> rfl
  · rfl

/-- For `n ≤ N`, the family indexed by the coordinates of `ℝ^{q+N}` with the values of a family
indexed by those of `ℝ^{q+n}` and zero at the appended coordinates. -/
def extendZero [Zero α] (_h : n ≤ N) (f : Fin q ⊕ Fin n → α) : Fin q ⊕ Fin N → α :=
  Sum.elim (fun i => f (Sum.inl i))
    fun b => if hb : (b : ℕ) < n then f (Sum.inr ⟨b, hb⟩) else 0

@[simp]
theorem extendZero_inl [Zero α] (h : n ≤ N) (f : Fin q ⊕ Fin n → α) (i : Fin q) :
    extendZero h f (Sum.inl i) = f (Sum.inl i) :=
  rfl

@[simp]
theorem extendZero_inr_castLE [Zero α] (h : n ≤ N) (f : Fin q ⊕ Fin n → α) (j : Fin n) :
    extendZero h f (Sum.inr (Fin.castLE h j)) = f (Sum.inr j) := by
  simp [extendZero]

/-- Appending zero coordinates preserves dot products. -/
theorem extendZero_dotProduct (h : n ≤ N) (f g : Fin q ⊕ Fin n → ℝ) :
    extendZero h f ⬝ᵥ extendZero h g = f ⬝ᵥ g := by
  simp only [dotProduct, Fintype.sum_sum_type, extendZero_inl]
  congr 1
  refine (Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun b hb => ?_)
    fun j => by simp).symm
  have : ¬ (b : ℕ) < n := fun hb' => hb ⟨⟨b, hb'⟩, rfl⟩
  simp [extendZero, dif_neg this]

/-- The appended coordinates see nothing of an extended family. -/
theorem extendZero_dotProduct_single (h : n ≤ N) (f : Fin q ⊕ Fin n → ℝ) (c : Fin N)
    (hc : n ≤ (c : ℕ)) : extendZero h f ⬝ᵥ Pi.single (Sum.inr c) 1 = 0 := by
  simp [extendZero, dif_neg (show ¬ (c : ℕ) < n by omega)]

/-- Appending zero coordinates commutes with adding a coordinate after the first `q`. -/
theorem extendZero_snoc [Zero α] (h : n ≤ N) (f : Fin q ⊕ Fin n → α) (a : α) :
    extendZero h (snoc f a) = snoc (extendZero h f) a := by
  funext i
  rcases i with i | j
  · induction i using Fin.lastCases <;> simp
  · rfl

/-- Appending zero coordinates commutes with putting one in front of the last ones. -/
theorem extendZero_cons [Zero α] (h : n ≤ N) (f : Fin q ⊕ Fin n → α) (a : α) :
    extendZero (Nat.succ_le_succ h) (cons f a) = cons (extendZero h f) a := by
  funext i
  rcases i with i | j
  · rfl
  · induction j using Fin.cases with
    | zero => rfl
    | succ j =>
      by_cases hj : (j : ℕ) < n
      · simp only [extendZero, cons_inr_succ, Sum.elim_inr]
        rw [dif_pos hj, dif_pos (by simpa using hj)]
        exact cons_inr_succ f a ⟨j, hj⟩
      · simp only [extendZero, cons_inr_succ, Sum.elim_inr]
        rw [dif_neg hj, dif_neg (by simpa using hj)]

theorem continuous_extendZero (h : n ≤ N) {Y : Type*} [TopologicalSpace Y]
    {f : Y → Fin q ⊕ Fin n → ℝ} (hf : Continuous f) : Continuous fun y => extendZero h (f y) := by
  refine continuous_pi fun i => ?_
  rcases i with i | b
  · exact continuous_pi_iff.1 hf (Sum.inl i)
  · by_cases hb : (b : ℕ) < n
    · simpa [extendZero, hb] using continuous_pi_iff.1 hf (Sum.inr ⟨b, hb⟩)
    · simpa [extendZero, hb] using continuous_const

/-! ### Frames -/

/-- The frame with the same vectors as a frame `A` of `ℝ^{q+n}`, in `ℝ^{(q+1)+n}`: a zero row at
the new coordinate. -/
def consLeftFrame (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) :
    Matrix (Fin (q + 1) ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => consLeft (Aᵀ j) 0 i

/-- For `N = n + 1`, the first `n` vectors of a frame of `ℝ^{q+N}`, in `ℝ^{(q+1)+n}`. -/
def splitFrame (h : N = n + 1) (A : Matrix (Fin q ⊕ Fin N) (Fin N) ℝ) :
    Matrix (Fin (q + 1) ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => splitLast h (Aᵀ (Fin.castLE (by omega) j)) i

/-- For `n ≤ N`, the frame of `N` vectors of `ℝ^{q+N}` formed by a frame of `n` vectors of
`ℝ^{q+n}` and the appended coordinate vectors. -/
def extendFrame (h : n ≤ N) (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) :
    Matrix (Fin q ⊕ Fin N) (Fin N) ℝ :=
  Matrix.of fun i c => if hc : (c : ℕ) < n then extendZero h (Aᵀ ⟨c, hc⟩) i
    else if i = Sum.inr c then 1 else 0

theorem transpose_consLeftFrame (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) (j : Fin n) :
    (consLeftFrame A)ᵀ j = consLeft (Aᵀ j) 0 :=
  rfl

theorem transpose_splitFrame (h : N = n + 1) (A : Matrix (Fin q ⊕ Fin N) (Fin N) ℝ)
    (j : Fin n) : (splitFrame h A)ᵀ j = splitLast h (Aᵀ (Fin.castLE (by omega) j)) :=
  rfl

theorem transpose_extendFrame_castLE (h : n ≤ N) (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ)
    (j : Fin n) : (extendFrame h A)ᵀ (Fin.castLE h j) = extendZero h (Aᵀ j) := by
  funext i
  simp [extendFrame]

theorem transpose_extendFrame_of_le (h : n ≤ N) (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ)
    (c : Fin N) (hc : n ≤ (c : ℕ)) : (extendFrame h A)ᵀ c = Pi.single (Sum.inr c) 1 := by
  funext i
  simp [extendFrame, dif_neg (show ¬ (c : ℕ) < n by omega), Pi.single_apply]

/-- The product `Aᵀ A` has the dot products of the vectors of the frame as entries. -/
theorem transpose_mul_self_apply {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (i j : κ) :
    (Aᵀ * A) i j = Aᵀ i ⬝ᵥ Aᵀ j :=
  rfl

theorem transpose_consLeftFrame_mul (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) :
    (consLeftFrame A)ᵀ * consLeftFrame A = Aᵀ * A := by
  ext i j
  rw [transpose_mul_self_apply, transpose_mul_self_apply, transpose_consLeftFrame,
    transpose_consLeftFrame, consLeft_dotProduct, mul_zero, add_zero]

theorem transpose_splitFrame_mul (h : N = n + 1) {A : Matrix (Fin q ⊕ Fin N) (Fin N) ℝ}
    (hA : Aᵀ * A = 1) : (splitFrame h A)ᵀ * splitFrame h A = 1 := by
  ext i j
  rw [transpose_mul_self_apply, transpose_splitFrame, transpose_splitFrame, splitLast_dotProduct,
    ← transpose_mul_self_apply, hA, one_apply, one_apply]
  simp [Fin.ext_iff]

theorem transpose_extendFrame_mul (h : n ≤ N) {A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ}
    (hA : Aᵀ * A = 1) : (extendFrame h A)ᵀ * extendFrame h A = 1 := by
  ext i j
  rw [transpose_mul_self_apply, one_apply]
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n
  · obtain ⟨a, rfl⟩ : ∃ a, Fin.castLE h a = i := ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b, Fin.castLE h b = j := ⟨⟨j, hj⟩, rfl⟩
    rw [transpose_extendFrame_castLE, transpose_extendFrame_castLE, extendZero_dotProduct,
      ← transpose_mul_self_apply, hA, one_apply]
    simp [Fin.ext_iff]
  · obtain ⟨a, rfl⟩ : ∃ a, Fin.castLE h a = i := ⟨⟨i, hi⟩, rfl⟩
    rw [transpose_extendFrame_castLE, transpose_extendFrame_of_le h A j (by omega),
      extendZero_dotProduct_single h _ j (by omega), if_neg (by simp [Fin.ext_iff]; omega)]
  · obtain ⟨b, rfl⟩ : ∃ b, Fin.castLE h b = j := ⟨⟨j, hj⟩, rfl⟩
    rw [transpose_extendFrame_castLE, transpose_extendFrame_of_le h A i (by omega), dotProduct_comm,
      extendZero_dotProduct_single h _ i (by omega), if_neg (by simp [Fin.ext_iff]; omega)]
  · rw [transpose_extendFrame_of_le h A i (by omega),
      transpose_extendFrame_of_le h A j (by omega)]
    simp [Pi.single_apply, eq_comm]

theorem continuous_consLeftFrame :
    Continuous (consLeftFrame : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ → _) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact continuous_pi_iff.1 (continuous_consLeft (α := ℝ)
    (f := fun A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ => Aᵀ j) (z := fun _ => 0)
    ((continuous_apply _).comp continuous_id.matrix_transpose) continuous_const) i

theorem continuous_splitFrame (h : N = n + 1) :
    Continuous (splitFrame h : Matrix (Fin q ⊕ Fin N) (Fin N) ℝ → _) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact continuous_pi_iff.1 (continuous_splitLast (α := ℝ) h
    (f := fun A : Matrix (Fin q ⊕ Fin N) (Fin N) ℝ => Aᵀ (Fin.castLE (by omega) j))
    ((continuous_apply _).comp continuous_id.matrix_transpose)) i

theorem continuous_extendFrame (h : n ≤ N) :
    Continuous (extendFrame h : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ → _) := by
  refine continuous_pi fun i => continuous_pi fun c => ?_
  by_cases hc : (c : ℕ) < n
  · simpa [extendFrame, hc] using continuous_pi_iff.1 (continuous_extendZero h
      (f := fun A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ => Aᵀ ⟨c, hc⟩)
      ((continuous_apply _).comp continuous_id.matrix_transpose)) i
  · simpa [extendFrame, hc] using continuous_const

/-- The vectors of a frame with a zero row added after the first `q`. -/
theorem transpose_snocRow {M : ℕ} (A : Matrix (Fin q ⊕ Fin n) (Fin M) ℝ) (j : Fin M) :
    (snocRow A)ᵀ j = snoc (Aᵀ j) 0 := by
  funext i
  rcases i with i | i
  · induction i using Fin.lastCases <;> simp
  · simp

/-- The first vector of a stabilized frame is the new coordinate vector. -/
theorem transpose_consFrame_zero (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) :
    (consFrame A)ᵀ 0 = cons (fun _ => 0) 1 := by
  funext i
  rcases i with i | j
  · simp
  · induction j using Fin.cases <;> simp

/-- The other vectors of a stabilized frame are those of the frame. -/
theorem transpose_consFrame_succ (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) (j : Fin n) :
    (consFrame A)ᵀ j.succ = cons (Aᵀ j) 0 := by
  funext i
  rcases i with i | k
  · simp
  · induction k using Fin.cases <;> simp

end StiefelThom
