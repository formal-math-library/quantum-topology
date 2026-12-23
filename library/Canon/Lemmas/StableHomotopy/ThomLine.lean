import Canon.Lemmas.StableHomotopy.ThomCoordinates

/-!
# Lines of Thom spaces as loop coordinates

A point of a disc bundle and a time `t` give a point of the disc bundle with one more line, at the
height `(2t - 1)√(1 - |v|²)` in it: the line is a new coordinate (`insertLine`) or the line of the
last vector of the frame, which is then dropped (`splitLine`). Both commute strictly with the
structure maps of the Thom spectra and with stabilization. Appending coordinate vectors to the
frame (`extend`) is the stabilization at the other end.

## Main definitions

* `StiefelThom.lineHeight`, `StiefelThom.Disc.insertLine`, `StiefelThom.Disc.splitLine`,
  `StiefelThom.Disc.extend`.
-/

open Matrix
open scoped unitInterval

noncomputable section

namespace StiefelThom

variable {ι : Type*} [Fintype ι]

/-- The height `(2t - 1)√(1 - |v|²)` over a vector `v` of the unit disc: it runs from the bottom to
the top of the disc of one dimension more. -/
def lineHeight (t : I) (v : ι → ℝ) : ℝ :=
  (2 * (t : ℝ) - 1) * √(1 - v ⬝ᵥ v)

theorem lineHeight_mul_self (t : I) {v : ι → ℝ} (hv : v ⬝ᵥ v ≤ 1) :
    lineHeight t v * lineHeight t v = (2 * (t : ℝ) - 1) ^ 2 * (1 - v ⬝ᵥ v) := by
  rw [lineHeight, mul_mul_mul_comm, Real.mul_self_sqrt (by linarith), sq]

/-- With the height added the vector is still in the disc. -/
theorem dotProduct_add_lineHeight_le (t : I) {v : ι → ℝ} (hv : v ⬝ᵥ v ≤ 1) :
    v ⬝ᵥ v + lineHeight t v * lineHeight t v ≤ 1 := by
  rw [lineHeight_mul_self t hv]
  have h : (2 * (t : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
  nlinarith [mul_le_of_le_one_left (sub_nonneg.2 hv) h]

/-- At the ends, and over the sphere, the height reaches the sphere. -/
theorem dotProduct_add_lineHeight_eq (t : I) {v : ι → ℝ} (hv : v ⬝ᵥ v ≤ 1)
    (h : t = 0 ∨ t = 1 ∨ v ⬝ᵥ v = 1) : v ⬝ᵥ v + lineHeight t v * lineHeight t v = 1 := by
  rw [lineHeight_mul_self t hv]
  rcases h with rfl | rfl | h
  · simp
  · norm_num
  · rw [h]; ring

theorem lineHeight_symm (t : I) (v : ι → ℝ) :
    lineHeight (unitInterval.symm t) v = -lineHeight t v := by
  simp only [lineHeight, unitInterval.coe_symm_eq]
  ring

theorem continuous_lineHeight {Y : Type*} [TopologicalSpace Y] {t : Y → I} {v : Y → ι → ℝ}
    (ht : Continuous t) (hv : Continuous v) : Continuous fun y => lineHeight (t y) (v y) := by
  unfold lineHeight dotProduct
  exact ((continuous_const.mul (continuous_subtype_val.comp ht)).sub continuous_const).mul
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_finsetSum _ fun i _ =>
      (continuous_pi_iff.1 hv i).mul (continuous_pi_iff.1 hv i))))

/-- A raised vector scales the height. -/
theorem lineHeight_snoc {q n : ℕ} (t u : I) (v : Fin q ⊕ Fin n → ℝ) :
    lineHeight t (snoc (fun i => √(1 - (2 * (u : ℝ) - 1) ^ 2) * v i) (2 * (u : ℝ) - 1)) =
      √(1 - (2 * (u : ℝ) - 1) ^ 2) * lineHeight t v := by
  have hu : 0 ≤ 1 - (2 * (u : ℝ) - 1) ^ 2 := by nlinarith [u.2.1, u.2.2]
  have h : (fun i => √(1 - (2 * (u : ℝ) - 1) ^ 2) * v i) =
      √(1 - (2 * (u : ℝ) - 1) ^ 2) • v := rfl
  rw [lineHeight, lineHeight, snoc_dotProduct, h, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, ← mul_assoc (√_), Real.mul_self_sqrt hu,
    show 1 - ((1 - (2 * (u : ℝ) - 1) ^ 2) * (v ⬝ᵥ v) + (2 * (u : ℝ) - 1) * (2 * (u : ℝ) - 1)) =
      (1 - (2 * (u : ℝ) - 1) ^ 2) * (1 - v ⬝ᵥ v) by ring, Real.sqrt_mul hu]
  ring

/-- A stabilized vector has the same height. -/
theorem lineHeight_cons {q n : ℕ} (t : I) (v : Fin q ⊕ Fin n → ℝ) :
    lineHeight t (cons v 0) = lineHeight t v := by
  rw [lineHeight, lineHeight, cons_dotProduct, mul_zero, add_zero]

variable {Γ Γ' P P' : Type} [Group Γ] [Group Γ'] {c : Bool} {q n N : ℕ}

/-! ### A new coordinate -/

/-- The point with a new coordinate in front of the first `q`, at the height of time `t`:
`(p, A, v) ↦ (p, (0, A), (h, v))`. -/
def Disc.insertLine (t : I) (x : Disc P c q n n) : Disc P c (q + 1) n n :=
  ⟨(x.1.1, consLeftFrame x.1.2.1, consLeft x.1.2.2 (lineHeight t x.1.2.2)), by
    refine ⟨?_, fun hc => ?_, ?_⟩
    · rw [transpose_consLeftFrame_mul]; exact x.2.1
    · funext j
      show (consLeftFrame x.1.2.1)ᵀ j ⬝ᵥ consLeft x.1.2.2 (lineHeight t x.1.2.2) = 0
      rw [transpose_consLeftFrame, consLeft_dotProduct, zero_mul, add_zero]
      exact congrFun (x.2.2.1 hc) j
    · show consLeft _ _ ⬝ᵥ consLeft _ _ ≤ 1
      rw [consLeft_dotProduct]
      exact dotProduct_add_lineHeight_le t x.2.2.2⟩

theorem Disc.insertLine_isCollapsed (t : I) (x : Disc P c q n n)
    (h : t = 0 ∨ t = 1 ∨ x.1.2.2 ⬝ᵥ x.1.2.2 = 1) :
    (Disc.insertLine t x).1.2.2 ⬝ᵥ (Disc.insertLine t x).1.2.2 = 1 :=
  (consLeft_dotProduct _ _ _ _).trans (dotProduct_add_lineHeight_eq t x.2.2.2 h)

theorem Disc.insertLine_smul [MulAction Γ P] (ρ : Γ →* orthogonalGroup (Fin n) ℝ) (t : I) (γ : Γ)
    (x : Disc P c q n n) :
    Disc.insertLine t (Disc.smul ρ γ x) = Disc.smul ρ γ (Disc.insertLine t x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
  show consLeftFrame (x.1.2.1 * (ρ γ⁻¹).1) = consLeftFrame x.1.2.1 * (ρ γ⁻¹).1
  generalize (ρ γ⁻¹).1 = R
  ext i j
  rcases i with i | k
  · induction i using Fin.cases <;> simp [consLeftFrame, Matrix.mul_apply, mul_comm]
  · simp [consLeftFrame, Matrix.mul_apply, mul_comm]

/-- A new coordinate commutes with the raising of the structure maps. -/
theorem Disc.insertLine_raise (t u : I) (x : Disc P c q n n) :
    Disc.insertLine t (Disc.raise u x) = Disc.raise u (Disc.insertLine t x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · show consLeftFrame (snocRow x.1.2.1) = snocRow (consLeftFrame x.1.2.1)
    refine Matrix.transpose_injective (funext fun j => ?_)
    rw [transpose_consLeftFrame, transpose_snocRow, transpose_snocRow, transpose_consLeftFrame,
      consLeft_snoc]
  · show consLeft (snoc (fun i => √(1 - (2 * (u : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (u : ℝ) - 1))
        (lineHeight t (snoc (fun i => √(1 - (2 * (u : ℝ) - 1) ^ 2) * x.1.2.2 i)
          (2 * (u : ℝ) - 1))) =
      snoc (fun i => √(1 - (2 * (u : ℝ) - 1) ^ 2) *
        consLeft x.1.2.2 (lineHeight t x.1.2.2) i) (2 * (u : ℝ) - 1)
    rw [lineHeight_snoc, consLeft_snoc]
    refine congrArg (snoc · _) (funext fun i => ?_)
    rcases i with i | j
    · induction i using Fin.cases <;> simp
    · rfl

/-- A new coordinate commutes with stabilization. -/
theorem Disc.insertLine_stab (f : P → P') (t : I) (x : Disc P c q n n) :
    Disc.insertLine t (Disc.stab f x) = Disc.stab f (Disc.insertLine t x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · show consLeftFrame (consFrame x.1.2.1) = consFrame (consLeftFrame x.1.2.1)
    refine Matrix.transpose_injective (funext fun j => ?_)
    induction j using Fin.cases with
    | zero =>
      rw [transpose_consLeftFrame, transpose_consFrame_zero, transpose_consFrame_zero,
        consLeft_cons]
      congr 1
      funext i
      rcases i with i | j
      · induction i using Fin.cases <;> simp
      · rfl
    | succ j =>
      rw [transpose_consLeftFrame, transpose_consFrame_succ, transpose_consFrame_succ,
        transpose_consLeftFrame, consLeft_cons]
  · show consLeft (cons _ _) (lineHeight t (cons _ _)) = cons (consLeft _ _) _
    rw [lineHeight_cons, consLeft_cons]

theorem Disc.continuous_insertLine [TopologicalSpace P] :
    Continuous fun p : I × Disc P c q n n => Disc.insertLine p.1 p.2 := by
  have hval : Continuous fun p : I × Disc P c q n n => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  exact Continuous.subtype_mk (hval.fst.prodMk
    ((continuous_consLeftFrame.comp hval.snd.fst).prodMk
      (continuous_consLeft hval.snd.snd (continuous_lineHeight continuous_fst hval.snd.snd)))) _

/-! ### The line of the last vector of the frame -/

/-- The representation `ρ` of `Γ` on `ℝ^{n+1}` is `ρ'` on the first `n` coordinates and the sign
`ε` on the last. -/
def IsSplitBlock (h : N = n + 1) (ρ : Γ →* orthogonalGroup (Fin N) ℝ)
    (ρ' : Γ' →* orthogonalGroup (Fin n) ℝ) (φ : Γ →* Γ') (ε : Γ →* ℤˣ) : Prop :=
  ∀ γ, (∀ i j : Fin n, (ρ γ).1 (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) =
      (ρ' (φ γ)).1 i j) ∧
    (∀ j : Fin n, (ρ γ).1 ⟨n, by omega⟩ (Fin.castLE (by omega) j) = 0 ∧
      (ρ γ).1 (Fin.castLE (by omega) j) ⟨n, by omega⟩ = 0) ∧
    (ρ γ).1 ⟨n, by omega⟩ ⟨n, by omega⟩ = ((ε γ : ℤ) : ℝ)

/-- The values of `Disc.splitLine` lie on the disc bundle of orthonormal frames of `n` vectors. -/
theorem Disc.splitLine_mem (h : N = n + 1) (sgn : P → ℤˣ) (t : I) (x : Disc P true q N N) :
    (splitFrame h x.1.2.1)ᵀ * splitFrame h x.1.2.1 = 1 ∧
      (true = true → (splitFrame h x.1.2.1)ᵀ *ᵥ
        splitLast h (x.1.2.2 + (((sgn x.1.1 : ℤ) : ℝ) * lineHeight t x.1.2.2) •
          x.1.2.1ᵀ ⟨n, by omega⟩) = 0) ∧
      splitLast h (x.1.2.2 + (((sgn x.1.1 : ℤ) : ℝ) * lineHeight t x.1.2.2) •
          x.1.2.1ᵀ ⟨n, by omega⟩) ⬝ᵥ
        splitLast h (x.1.2.2 + (((sgn x.1.1 : ℤ) : ℝ) * lineHeight t x.1.2.2) •
          x.1.2.1ᵀ ⟨n, by omega⟩) ≤ 1 := by
  have hv : ∀ j, x.1.2.1ᵀ j ⬝ᵥ x.1.2.2 = 0 := fun j => congrFun (x.2.2.1 rfl) j
  have hA : ∀ i j, x.1.2.1ᵀ i ⬝ᵥ x.1.2.1ᵀ j = if i = j then 1 else 0 := fun i j => by
    rw [← transpose_mul_self_apply, x.2.1, one_apply]
  refine ⟨transpose_splitFrame_mul h x.2.1, fun _ => funext fun j => ?_, ?_⟩
  · show (splitFrame h x.1.2.1)ᵀ j ⬝ᵥ splitLast h _ = 0
    rw [transpose_splitFrame, splitLast_dotProduct, dotProduct_add, dotProduct_smul, hv, hA,
      if_neg (by simp [Fin.ext_iff]; omega)]
    simp
  · show splitLast h _ ⬝ᵥ splitLast h _ ≤ 1
    rw [splitLast_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, hv, hA,
      (dotProduct_comm _ _).trans (hv ⟨n, by omega⟩), if_pos rfl]
    have hs : ((sgn x.1.1 : ℤ) : ℝ) * ((sgn x.1.1 : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (sgn x.1.1) with e | e <;> simp [e]
    simp only [smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
    rw [mul_mul_mul_comm, hs, one_mul]
    exact dotProduct_add_lineHeight_le t x.2.2.2

/-- The point with the first `n` vectors of a frame of `n + 1` and the height of time `t` on the
last one, of sign `sgn`: `(p, A, v) ↦ (f p, (a_j)_{j < n}, v ± h a_n)`, the coordinates reordered
so that the last becomes the first. -/
def Disc.splitLine (h : N = n + 1) (f : P → P') (sgn : P → ℤˣ) (t : I)
    (x : Disc P true q N N) : Disc P' true (q + 1) n n :=
  ⟨(f x.1.1, splitFrame h x.1.2.1,
    splitLast h (x.1.2.2 + (((sgn x.1.1 : ℤ) : ℝ) * lineHeight t x.1.2.2) •
      x.1.2.1ᵀ ⟨n, by omega⟩)), Disc.splitLine_mem h sgn t x⟩

theorem Disc.splitLine_isCollapsed (h : N = n + 1) (f : P → P') (sgn : P → ℤˣ) (t : I)
    (x : Disc P true q N N) (hx : t = 0 ∨ t = 1 ∨ x.1.2.2 ⬝ᵥ x.1.2.2 = 1) :
    (Disc.splitLine h f sgn t x).1.2.2 ⬝ᵥ (Disc.splitLine h f sgn t x).1.2.2 = 1 := by
  have hv : x.1.2.1ᵀ ⟨n, by omega⟩ ⬝ᵥ x.1.2.2 = 0 := congrFun (x.2.2.1 rfl) _
  have hA : x.1.2.1ᵀ ⟨n, by omega⟩ ⬝ᵥ x.1.2.1ᵀ ⟨n, by omega⟩ = 1 := by
    rw [← transpose_mul_self_apply, x.2.1, one_apply_eq]
  have hs : ((sgn x.1.1 : ℤ) : ℝ) * ((sgn x.1.1 : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (sgn x.1.1) with e | e <;> simp [e]
  show splitLast h _ ⬝ᵥ splitLast h _ = 1
  rw [splitLast_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, hv, hA, (dotProduct_comm _ _).trans hv]
  simp only [smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
  rw [mul_mul_mul_comm, hs, one_mul]
  exact dotProduct_add_lineHeight_eq t x.2.2.2 hx

theorem Disc.splitLine_smul [MulAction Γ P] [MulAction Γ' P'] (h : N = n + 1)
    {ρ : Γ →* orthogonalGroup (Fin N) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin n) ℝ} {φ : Γ →* Γ'}
    {ε : Γ →* ℤˣ} (hρ : IsSplitBlock h ρ ρ' φ ε) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) {sgn : P → ℤˣ} (hsgn : ∀ γ p, sgn (γ • p) = ε γ * sgn p)
    (t : I) (γ : Γ) (x : Disc P true q N N) :
    Disc.splitLine h f sgn t (Disc.smul ρ γ x) =
      Disc.smul ρ' (φ γ) (Disc.splitLine h f sgn t x) := by
  obtain ⟨hij, hj, hn⟩ := hρ γ⁻¹
  have hsum : ∀ (r : Fin q ⊕ Fin N) (c : Fin N), (x.1.2.1 * (ρ γ⁻¹).1) r c =
      (∑ i : Fin n, x.1.2.1 r (Fin.castLE (by omega) i) * (ρ γ⁻¹).1 (Fin.castLE (by omega) i) c) +
        x.1.2.1 r ⟨n, by omega⟩ * (ρ γ⁻¹).1 ⟨n, by omega⟩ c := fun r c => by
    subst h
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    rfl
  refine Subtype.ext (Prod.ext (hf γ _) (Prod.ext ?_ ?_))
  · show splitFrame h (x.1.2.1 * (ρ γ⁻¹).1) = splitFrame h x.1.2.1 * (ρ' (φ γ)⁻¹).1
    ext i j
    show splitLast h _ i = _
    rw [splitLast_apply, transpose_apply, hsum, (hj j).1, mul_zero, add_zero, ← map_inv,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hij]
    exact congrArg (· * _) (splitLast_apply h (x.1.2.1ᵀ (Fin.castLE (by omega) k)) i).symm
  · show splitLast h (x.1.2.2 + (((sgn (γ • x.1.1) : ℤ) : ℝ) * _) •
      (x.1.2.1 * (ρ γ⁻¹).1)ᵀ ⟨n, by omega⟩) = _
    have hlast : (x.1.2.1 * (ρ γ⁻¹).1)ᵀ ⟨n, by omega⟩ =
        ((ε γ : ℤ) : ℝ) • x.1.2.1ᵀ ⟨n, by omega⟩ := funext fun r => by
      rw [transpose_apply, hsum, Finset.sum_eq_zero fun i _ => by rw [(hj i).2, mul_zero], hn,
        map_inv, Int.units_inv_eq_self, zero_add, Pi.smul_apply, smul_eq_mul, transpose_apply,
        mul_comm]
    rw [hlast, hsgn, smul_smul, Units.val_mul, Int.cast_mul]
    refine congrArg (fun k : ℝ => splitLast h (x.1.2.2 + k • _)) ?_
    rcases Int.units_eq_one_or (ε γ) with e | e <;> simp [e] <;> rfl

/-- Reflecting the sign reverses the time. -/
theorem Disc.splitLine_map (h : N = n + 1) (f : P → P') (sgn : P → ℤˣ) {g : P → P}
    (hfg : ∀ p, f (g p) = f p) (hg : ∀ p, sgn (g p) = -sgn p) (t : I) (x : Disc P true q N N) :
    Disc.splitLine h f sgn t (Disc.map g x) =
      Disc.splitLine h f sgn (unitInterval.symm t) x := by
  refine Subtype.ext (Prod.ext (hfg _) (Prod.ext rfl ?_))
  show splitLast h (x.1.2.2 + (((sgn (g x.1.1) : ℤ) : ℝ) * _) • _) = _
  rw [hg, Units.val_neg, Int.cast_neg, neg_mul, ← mul_neg, ← lineHeight_symm]
  rfl

/-- The line of the last vector commutes with the raising of the structure maps. -/
theorem Disc.splitLine_raise (h : N = n + 1) (f : P → P') (sgn : P → ℤˣ) (t u : I)
    (x : Disc P true q N N) :
    Disc.splitLine h f sgn t (Disc.raise u x) = Disc.raise u (Disc.splitLine h f sgn t x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · show splitFrame h (snocRow x.1.2.1) = snocRow (splitFrame h x.1.2.1)
    refine Matrix.transpose_injective (funext fun j => ?_)
    rw [transpose_splitFrame, transpose_snocRow, transpose_snocRow, transpose_splitFrame,
      splitLast_snoc]
  · show splitLast h (snoc (fun i => √(1 - (2 * (u : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (u : ℝ) - 1) +
        (((sgn x.1.1 : ℤ) : ℝ) * lineHeight t
          (snoc (fun i => √(1 - (2 * (u : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (u : ℝ) - 1))) •
          (snocRow x.1.2.1)ᵀ ⟨n, by omega⟩) =
      snoc (fun i => √(1 - (2 * (u : ℝ) - 1) ^ 2) *
        splitLast h (x.1.2.2 + (((sgn x.1.1 : ℤ) : ℝ) * lineHeight t x.1.2.2) •
          x.1.2.1ᵀ ⟨n, by omega⟩) i) (2 * (u : ℝ) - 1)
    rw [lineHeight_snoc, transpose_snocRow, splitLast_add_smul, splitLast_snoc, splitLast_snoc]
    funext i
    rcases i with i | j
    · induction i using Fin.lastCases with
      | last => simp
      | cast i =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, snoc_inl_castSucc, splitLast_apply]
        ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, snoc_inr, splitLast_apply]
      ring

/-- The line of the last vector commutes with stabilization. -/
theorem Disc.splitLine_stab (h : N = n + 1) (h' : N + 1 = n + 1 + 1) {P₁ P₁' : Type}
    {f : P → P'} {f₁ : P₁ → P₁'} {g : P → P₁} {g' : P' → P₁'} (hfg : ∀ p, f₁ (g p) = g' (f p))
    {sgn : P → ℤˣ} {sgn₁ : P₁ → ℤˣ} (hg : ∀ p, sgn₁ (g p) = sgn p) (t : I)
    (x : Disc P true q N N) :
    Disc.splitLine h' f₁ sgn₁ t (Disc.stab g x) = Disc.stab g' (Disc.splitLine h f sgn t x) := by
  refine Subtype.ext (Prod.ext (hfg _) (Prod.ext ?_ ?_))
  · show splitFrame h' (consFrame x.1.2.1) = consFrame (splitFrame h x.1.2.1)
    refine Matrix.transpose_injective (funext fun j => ?_)
    induction j using Fin.cases with
    | zero =>
      rw [transpose_splitFrame, transpose_consFrame_zero,
        show (Fin.castLE (by omega) (0 : Fin (n + 1)) : Fin (N + 1)) = 0 from rfl,
        transpose_consFrame_zero, splitLast_cons h]
      congr 1
      funext i
      rw [splitLast_apply]
    | succ j =>
      rw [transpose_splitFrame, transpose_consFrame_succ, transpose_splitFrame,
        show (Fin.castLE (by omega) j.succ : Fin (N + 1)) = (Fin.castLE (by omega) j).succ from rfl,
        transpose_consFrame_succ, splitLast_cons h]
  · show splitLast h' (cons _ _ + (((sgn₁ (g x.1.1) : ℤ) : ℝ) * lineHeight t (cons _ _)) •
      (consFrame x.1.2.1)ᵀ _) = cons (splitLast h _) _
    rw [hg, lineHeight_cons,
      show (⟨n + 1, by omega⟩ : Fin (N + 1)) = (⟨n, by omega⟩ : Fin N).succ from rfl,
      transpose_consFrame_succ, ← splitLast_cons h h']
    refine congrArg (splitLast h') (funext fun i => ?_)
    rcases i with i | j
    · simp
    · induction j using Fin.cases <;> simp

theorem Disc.continuous_splitLine [TopologicalSpace P] [TopologicalSpace P'] (h : N = n + 1)
    {f : P → P'} (hf : Continuous f) {sgn : P → ℤˣ} (hsgn : Continuous sgn) :
    Continuous fun p : I × Disc P true q N N => Disc.splitLine h f sgn p.1 p.2 := by
  have hval : Continuous fun p : I × Disc P true q N N => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.subtype_mk ((hf.comp hval.fst).prodMk
    (((continuous_splitFrame h).comp hval.snd.fst).prodMk (continuous_splitLast h ?_))) _
  exact hval.snd.snd.add (Continuous.smul
    (((continuous_of_discreteTopology (f := fun s : ℤˣ => ((s : ℤ) : ℝ))).comp
      (hsgn.comp hval.fst)).mul (continuous_lineHeight continuous_fst hval.snd.snd))
    ((continuous_apply _).comp hval.snd.fst.matrix_transpose))

/-! ### Appended coordinate vectors -/

/-- For `n ≤ N` the matrix `diag(R, 1)` of size `N` of a matrix `R` of size `n`. -/
def extendMatrix (_h : n ≤ N) (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if hi : (i : ℕ) < n then (if hj : (j : ℕ) < n then R ⟨i, hi⟩ ⟨j, hj⟩ else 0)
    else if i = j then 1 else 0

/-- The point with coordinate vectors appended to the frame: `(p, A, v) ↦ (f p, (A, e), (v, 0))`. -/
def Disc.extend (h : n ≤ N) (f : P → P') (x : Disc P c q n n) : Disc P' c q N N :=
  ⟨(f x.1.1, extendFrame h x.1.2.1, extendZero h x.1.2.2), by
    refine ⟨transpose_extendFrame_mul h x.2.1, fun hc => funext fun j => ?_, ?_⟩
    · show (extendFrame h x.1.2.1)ᵀ j ⬝ᵥ extendZero h x.1.2.2 = 0
      by_cases hj : (j : ℕ) < n
      · rw [show j = Fin.castLE h ⟨j, hj⟩ from rfl, transpose_extendFrame_castLE,
          extendZero_dotProduct]
        exact congrFun (x.2.2.1 hc) _
      · rw [transpose_extendFrame_of_le h _ _ (by omega), dotProduct_comm,
          extendZero_dotProduct_single h _ _ (by omega)]
    · show extendZero h _ ⬝ᵥ extendZero h _ ≤ 1
      rw [extendZero_dotProduct]
      exact x.2.2.2⟩

theorem Disc.extend_isCollapsed (h : n ≤ N) (f : P → P') (x : Disc P c q n n)
    (hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1) :
    (Disc.extend h f x).1.2.2 ⬝ᵥ (Disc.extend h f x).1.2.2 = 1 :=
  (extendZero_dotProduct h _ _).trans hx

theorem Disc.extend_smul [MulAction Γ P] [MulAction Γ' P'] (h : n ≤ N)
    {ρ : Γ →* orthogonalGroup (Fin n) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin N) ℝ} {φ : Γ →* Γ'}
    (hρ : ∀ γ, (ρ' (φ γ)).1 = extendMatrix h (ρ γ).1) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (γ : Γ) (x : Disc P c q n n) :
    Disc.extend h f (Disc.smul ρ γ x) = Disc.smul ρ' (φ γ) (Disc.extend h f x) := by
  refine Subtype.ext (Prod.ext (hf γ _) (Prod.ext ?_ rfl))
  show extendFrame h (x.1.2.1 * (ρ γ⁻¹).1) = extendFrame h x.1.2.1 * (ρ' (φ γ)⁻¹).1
  rw [← map_inv φ, hρ]
  ext i j
  rw [Matrix.mul_apply]
  by_cases hj : (j : ℕ) < n
  · show (extendFrame h (x.1.2.1 * (ρ γ⁻¹).1))ᵀ j i = _
    rw [show j = Fin.castLE h ⟨j, hj⟩ from rfl, transpose_extendFrame_castLE]
    refine Eq.trans ?_ (Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
      (fun a => extendZero h (x.1.2.1ᵀ a) i * (ρ γ⁻¹).1 a ⟨j, hj⟩) _ (fun b hb => ?_) fun a => ?_)
    · generalize (ρ γ⁻¹).1 = R
      rcases i with i | b
      · simp [Matrix.mul_apply, mul_comm]
      · by_cases hb : (b : ℕ) < n <;> simp [extendZero, hb, Matrix.mul_apply, mul_comm]
    · have hb' : ¬ (b : ℕ) < n := fun hb' => hb ⟨⟨b, hb'⟩, rfl⟩
      rw [extendMatrix, of_apply, dif_neg hb', if_neg (by simp [Fin.ext_iff]; omega), mul_zero]
    · rw [show extendFrame h x.1.2.1 i (Fin.castLE h a) = extendZero h (x.1.2.1ᵀ a) i from
        congrFun (transpose_extendFrame_castLE h x.1.2.1 a) i]
      simp [extendMatrix, hj]
  · rw [Finset.sum_eq_single j (fun b _ hb => by simp [extendMatrix, hb, hj]) (by simp)]
    simp [extendFrame, extendMatrix, hj]

/-- Appended vectors commute with the raising of the structure maps. -/
theorem Disc.extend_raise (h : n ≤ N) (f : P → P') (u : I) (x : Disc P c q n n) :
    Disc.extend h f (Disc.raise u x) = Disc.raise u (Disc.extend h f x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · show extendFrame h (snocRow x.1.2.1) = snocRow (extendFrame h x.1.2.1)
    refine Matrix.transpose_injective (funext fun j => ?_)
    by_cases hj : (j : ℕ) < n
    · obtain ⟨a, rfl⟩ : ∃ a, Fin.castLE h a = j := ⟨⟨j, hj⟩, rfl⟩
      rw [transpose_extendFrame_castLE, transpose_snocRow, transpose_snocRow,
        transpose_extendFrame_castLE, extendZero_snoc]
    · rw [transpose_extendFrame_of_le h _ _ (by omega), transpose_snocRow,
        transpose_extendFrame_of_le h _ _ (by omega)]
      funext i
      rcases i with i | k
      · induction i using Fin.lastCases <;> simp
      · simp [Pi.single_apply]
  · show extendZero h (snoc (fun i => √(1 - (2 * (u : ℝ) - 1) ^ 2) * x.1.2.2 i)
        (2 * (u : ℝ) - 1)) =
      snoc (fun i => √(1 - (2 * (u : ℝ) - 1) ^ 2) * extendZero h x.1.2.2 i) (2 * (u : ℝ) - 1)
    rw [extendZero_snoc]
    refine congrArg (snoc · _) (funext fun i => ?_)
    rcases i with i | b
    · rfl
    · by_cases hb : (b : ℕ) < n <;> simp [extendZero, hb]

/-- Appended vectors commute with stabilization. -/
theorem Disc.extend_stab (h : n ≤ N) {P₁ P₁' : Type} {f : P → P'} {f₁ : P₁ → P₁'} {g : P → P₁}
    {g' : P' → P₁'} (hfg : ∀ p, f₁ (g p) = g' (f p)) (x : Disc P c q n n) :
    Disc.extend (Nat.succ_le_succ h) f₁ (Disc.stab g x) = Disc.stab g' (Disc.extend h f x) := by
  refine Subtype.ext (Prod.ext (hfg _) (Prod.ext ?_ (extendZero_cons h _ _)))
  show extendFrame (Nat.succ_le_succ h) (consFrame x.1.2.1) = consFrame (extendFrame h x.1.2.1)
  refine Matrix.transpose_injective (funext fun j => ?_)
  induction j using Fin.cases with
  | zero =>
    rw [show (0 : Fin (N + 1)) = Fin.castLE (Nat.succ_le_succ h) 0 from rfl,
      transpose_extendFrame_castLE, transpose_consFrame_zero, extendZero_cons h,
      show (Fin.castLE (Nat.succ_le_succ h) 0 : Fin (N + 1)) = 0 from rfl, transpose_consFrame_zero]
    refine congrArg (cons · _) (funext fun i => ?_)
    rcases i with i | b
    · rfl
    · simp [extendZero]
  | succ j =>
    rw [transpose_consFrame_succ]
    by_cases hj : (j : ℕ) < n
    · obtain ⟨a, rfl⟩ : ∃ a, Fin.castLE h a = j := ⟨⟨j, hj⟩, rfl⟩
      rw [show (Fin.castLE h a).succ = Fin.castLE (Nat.succ_le_succ h) a.succ from rfl,
        transpose_extendFrame_castLE, transpose_consFrame_succ, extendZero_cons h,
        transpose_extendFrame_castLE]
    · rw [transpose_extendFrame_of_le _ _ _ (by simp; omega),
        transpose_extendFrame_of_le h _ _ (by omega)]
      funext i
      rcases i with i | k
      · simp
      · induction k using Fin.cases with
        | zero => simp [(Fin.succ_ne_zero j).symm]
        | succ k => simp [Pi.single_apply]

theorem Disc.continuous_extend [TopologicalSpace P] [TopologicalSpace P'] (h : n ≤ N)
    {f : P → P'} (hf : Continuous f) :
    Continuous (Disc.extend h f : Disc P c q n n → Disc P' c q N N) := by
  have hval : Continuous fun x : Disc P c q n n => x.1 := continuous_subtype_val
  exact Continuous.subtype_mk ((hf.comp hval.fst).prodMk
    (((continuous_extendFrame h).comp hval.snd.fst).prodMk
      (continuous_extendZero h hval.snd.snd))) _

end StiefelThom
