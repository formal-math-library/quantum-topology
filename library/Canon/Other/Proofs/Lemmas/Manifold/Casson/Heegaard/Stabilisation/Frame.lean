import Canon.Other.Proofs.Lemmas.Manifold.Casson.LocalSign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The frames of a meeting after a stabilisation

A stabilisation adds a generator to either handlebody and two to the surface. Where the
differentials of the two maps are block diagonal, the new blocks being inclusions of the first and
second new coordinate, the sign of the frame of a meeting changes by `(-1) ^ (g + 1)` in genus `g`.

## Main results

* `Canon.CassonHeegaard.IsFrameSign.stabilise`
-/

noncomputable section

open Matrix Equiv

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- A tuple on the old surface generators and one on the new pair, as one tuple. -/
def addHandle {α : Type*} (y : Fin g × Fin 2 → α) (a : Fin 2 → α) (j : Fin (g + 1) × Fin 2) : α :=
  Fin.lastCases (a j.2) (fun i => y (i, j.2)) j.1

@[simp]
theorem addHandle_castSucc {α : Type*} (y : Fin g × Fin 2 → α) (a : Fin 2 → α) (i : Fin g)
    (s : Fin 2) : addHandle y a (i.castSucc, s) = y (i, s) := by
  simp [addHandle]

@[simp]
theorem addHandle_last {α : Type*} (y : Fin g × Fin 2 → α) (a : Fin 2 → α) (s : Fin 2) :
    addHandle y a (Fin.last g, s) = a s := by
  simp [addHandle]

/-- An old surface slot among the slots of the stabilised surface. -/
def oldSlot (j : Fin g × Fin 2) : Fin (g + 1) × Fin 2 := (j.1.castSucc, j.2)

/-- The slots after a stabilisation are the old ones and the new pair. -/
def slotEquiv (g : ℕ) : (Fin g × Fin 2) ⊕ Fin 2 ≃ Fin (g + 1) × Fin 2 where
  toFun := Sum.elim oldSlot fun s => (Fin.last g, s)
  invFun := addHandle Sum.inl Sum.inr
  left_inv := by rintro (⟨i, s⟩ | s) <;> simp [oldSlot]
  right_inv := by
    rintro ⟨i, s⟩
    induction i using Fin.lastCases <;> simp [oldSlot]

/-- A map on the old slots times coordinates, extended by the given one on the new slots. -/
theorem sum_addHandle {M : Type*} [AddCommMonoid M] (f : (Fin (g + 1) × Fin 2) × Fin 3 → M) :
    ∑ j, f j = ∑ j : (Fin g × Fin 2) × Fin 3, f (oldSlot j.1, j.2) +
      ∑ j : Fin 2 × Fin 3, f ((Fin.last g, j.1), j.2) := by
  rw [← ((slotEquiv g).prodCongr (Equiv.refl (Fin 3))).sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type]
  rfl

/-- The differential of a stabilised map: the old one, and the inclusion of the new coordinate in
the member `s` of the new pair. -/
def stabiliseDifferential (D : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ) (s : Fin 2) :
    Matrix ((Fin (g + 1) × Fin 2) × Fin 3) (Fin (g + 1) × Fin 3) ℝ :=
  Matrix.of fun r c => addHandle
    (fun j => Fin.lastCases (0 : ℝ) (fun i => D (j, r.2) (i, c.2)) c.1)
    (fun s' => Fin.lastCases (if s' = s ∧ r.2 = c.2 then 1 else 0) (fun _ => 0) c.1) r.1

/-- A block of columns on the old slots, zero on the new ones. -/
def padRows (N : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ) :
    Matrix ((Fin (g + 1) × Fin 2) × Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r l => addHandle (fun j => N (j, r.2) l) (fun _ => 0) r.1

/-- A block of columns on the old generators, zero on the new one. -/
def padGenerator (J : Matrix (Fin g × Fin 3) (Fin 3) ℝ) :
    Matrix (Fin (g + 1) × Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r l => Fin.lastCases (motive := fun _ => ℝ) 0 (fun i => J (i, r.2) l) r.1

/-- A framing after stabilisation: the old one with the opposite of the new coordinate put before
the orbit. -/
def stabiliseFraming (A : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ)
    (J : Matrix (Fin g × Fin 3) (Fin 3) ℝ) :
    Matrix (Fin (g + 1) × Fin 3) (Fin (g + 1) × Fin 3) ℝ :=
  Matrix.of fun r c => Fin.lastCases (motive := fun _ => ℝ) (padGenerator J r c.2)
    (fun i => Fin.lastCases (motive := fun _ => ℝ)
      (if (i : ℕ) + 1 = g ∧ r.2 = c.2 then -1 else 0)
      (fun k => if (i : ℕ) + 1 = g then 0 else A (k, r.2) (i, c.2)) r.1) c.1

/-- The framing after stabilisation has the determinant of the old one. -/
theorem det_stabiliseFraming (hg : 0 < g) {A : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ}
    {J : Matrix (Fin g × Fin 3) (Fin 3) ℝ}
    (hA : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → A r (i, l) = J r l) :
    (stabiliseFraming A J).det = A.det := by
  let p : Fin g := ⟨g - 1, by omega⟩
  let σ : Perm (Fin (g + 1)) := Equiv.swap p.castSucc (Fin.last g)
  let τ : Perm (Fin (g + 1) × Fin 3) := Equiv.prodCongrLeft fun _ => σ
  let e : (Fin g × Fin 3) ⊕ Fin 3 ≃ Fin (g + 1) × Fin 3 :=
    { toFun := Sum.elim (fun x => (x.1.castSucc, x.2)) fun l => (Fin.last g, l)
      invFun := fun x => Fin.lastCases (Sum.inr x.2) (fun i => Sum.inl (i, x.2)) x.1
      left_inv := by rintro (⟨i, l⟩ | l) <;> simp
      right_inv := by
        rintro ⟨i, l⟩
        induction i using Fin.lastCases <;> simp }
  have hσ : (Equiv.Perm.sign τ : ℤ) = -1 := by
    rw [Equiv.Perm.sign_prodCongrLeft]
    simp [σ, Equiv.Perm.sign_swap (Fin.castSucc_lt_last p).ne]
  have hcol : ∀ i : Fin g, (i : ℕ) + 1 ≠ g → σ i.castSucc = i.castSucc := fun i hi =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hi (by
      have := congrArg Fin.val h
      simp [p] at this
      omega)) (Fin.castSucc_lt_last i).ne
  have key : ((stabiliseFraming A J).submatrix id τ).submatrix e e =
      fromBlocks A 0 0 (-1) := by
    have hp : σ (Fin.last g) = p.castSucc := Equiv.swap_apply_right _ _
    have hpg : (p : ℕ) + 1 = g := by simp [p]; omega
    ext (⟨k, a⟩ | a) (⟨i, l⟩ | l)
    · by_cases hi : (i : ℕ) + 1 = g
      · have hip : i = p := Fin.ext (by simp [p]; omega)
        subst hip
        simp [stabiliseFraming, e, τ, σ, padGenerator, hA _ _ p hi]
      · simp [stabiliseFraming, e, τ, hcol i hi, hi]
    · simp [stabiliseFraming, e, τ, hp, hpg]
    · by_cases hi : (i : ℕ) + 1 = g
      · have hip : i = p := Fin.ext (by simp [p]; omega)
        subst hip
        simp [stabiliseFraming, e, τ, σ, padGenerator]
      · simp [stabiliseFraming, e, τ, hcol i hi, hi]
    · simp [stabiliseFraming, e, τ, hp, hpg, Matrix.one_apply, neg_ite]
  have h := congrArg Matrix.det key
  rw [det_submatrix_equiv_self, det_permute', hσ, det_fromBlocks_zero₂₁, det_neg, det_one] at h
  norm_num at h
  linarith

/-- The columns of a stabilised differential times the stabilised framing before the orbit. -/
theorem stabiliseDifferential_mul_stabiliseFraming
    (D : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ) (s : Fin 2)
    (A : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ) (J : Matrix (Fin g × Fin 3) (Fin 3) ℝ)
    (r : (Fin (g + 1) × Fin 2) × Fin 3) (i : Fin g) (l : Fin 3) :
    (stabiliseDifferential D s * stabiliseFraming A J) r (i.castSucc, l) = addHandle
      (fun j => if (i : ℕ) + 1 = g then 0 else (D * A) (j, r.2) (i, l))
      (fun s' => if (i : ℕ) + 1 = g ∧ s' = s ∧ r.2 = l then -1 else 0) r.1 := by
  obtain ⟨⟨j, t⟩, a⟩ := r
  simp only [Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_castSucc (n := g)]
  induction j using Fin.lastCases with
  | last =>
    by_cases hi : (i : ℕ) + 1 = g <;> by_cases ht : t = s <;>
      simp [stabiliseDifferential, stabiliseFraming, hi, ht, neg_ite]
  | cast j =>
    by_cases hi : (i : ℕ) + 1 = g <;>
      simp [stabiliseDifferential, stabiliseFraming, hi]

/-- The sign of the permutation that sorts the slots after a stabilisation by their blocks in the
frame, and what it does to positions. -/
theorem exists_framePerm (hg : 0 < g) :
    ∃ σ : Perm (Fin (g + 1) × Fin 2), (Perm.sign σ : ℤ) = (-1) ^ (g + 1) ∧
      (∀ j : Fin g × Fin 2, ∀ l : Fin 3, position (σ (oldSlot j), l) =
        if position (j, l) + 1 < g then position (j, l)
        else if position (j, l) + 2 < 2 * g then position (j, l) + 1 else position (j, l) + 2) ∧
      ∀ s : Fin 2, ∀ l : Fin 3,
        position (σ (Fin.last g, s), l) = if s = 0 then g - 1 else 2 * g - 1 := by
  let P : Fin (g + 1) × Fin 2 ≃ Fin ((g + 1) * 2) := finProdFinEquiv
  have hP : ∀ x, (P x : ℕ) = 2 * (x.1 : ℕ) + x.2 := fun x => by
    simp [P, finProdFinEquiv]; omega
  let a : Fin ((g + 1) * 2) := ⟨g - 1, by omega⟩
  let b : Fin ((g + 1) * 2) := ⟨2 * g, by omega⟩
  let c : Fin ((g + 1) * 2) := ⟨2 * g - 1, by omega⟩
  let d : Fin ((g + 1) * 2) := ⟨2 * g + 1, by omega⟩
  let τ : Perm (Fin ((g + 1) * 2)) := Fin.cycleIcc c d * Fin.cycleIcc a b
  refine ⟨P.symm.permCongr τ, ?_, ?_⟩
  · rw [Perm.sign_permCongr, map_mul, Fin.sign_cycleIcc_of_le
      (Fin.le_def.2 (by simp [c, d]; omega)),
      Fin.sign_cycleIcc_of_le (Fin.le_def.2 (by simp [a, b]; omega))]
    simp only [c, d, a, b, show 2 * g + 1 - (2 * g - 1) = 2 by omega,
      show 2 * g - (g - 1) = g + 1 by omega]
    simp
  have key : ∀ x : Fin (g + 1) × Fin 2, ∀ l : Fin 3,
      position (P.symm.permCongr τ x, l) = (τ (P x) : ℕ) := fun x l => by
    rw [Equiv.permCongr_apply, Equiv.symm_symm, position, ← hP, Equiv.apply_symm_apply]
  have hτ : ∀ k, (τ k : ℕ) = (Fin.cycleIcc c d (Fin.cycleIcc a b k) : ℕ) := fun _ => rfl
  have hstep : ∀ (i j k : Fin ((g + 1) * 2)), i ≤ j → (Fin.cycleIcc i j k : ℕ) =
      if (k : ℕ) < i ∨ (j : ℕ) < k then (k : ℕ) else if (k : ℕ) = j then (i : ℕ) else k + 1 := by
    intro i j k hij
    rcases lt_or_ge (k : ℕ) i with h | h
    · rw [Fin.cycleIcc_of_lt h, if_pos (Or.inl h)]
    rcases lt_or_ge (j : ℕ) k with h' | h'
    · rw [Fin.cycleIcc_of_gt h', if_pos (Or.inr h')]
    rw [if_neg (by omega)]
    split_ifs with e
    · rw [Fin.ext e, Fin.cycleIcc_of_last hij]
    · rw [Fin.cycleIcc_of_ge_of_lt h (lt_of_le_of_ne h' fun he => e (congrArg Fin.val he)),
        Fin.val_add_one_of_lt' (by have := j.isLt; omega)]
  constructor
  · intro j l
    have hj : (P (oldSlot j) : ℕ) = position (j, l) := by rw [hP]; rfl
    have := position_lt (j, l)
    rw [key, hτ, hstep _ _ _ (Fin.le_def.2 (by simp [c, d]; omega)),
      hstep _ _ _ (Fin.le_def.2 (by simp [a, b]; omega)), hj]
    simp only [a, b, c, d]
    split_ifs <;> omega
  · intro s l
    have hs : (P (Fin.last g, s) : ℕ) = 2 * g + s := by rw [hP]; rfl
    rw [key, hτ, hstep _ _ _ (Fin.le_def.2 (by simp [c, d]; omega)),
      hstep _ _ _ (Fin.le_def.2 (by simp [a, b]; omega)), hs]
    simp only [a, b, c, d]
    fin_cases s <;> simp <;> (try intros) <;> (try split_ifs) <;> omega

variable {D E : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ}
  {Ju Jv : Matrix (Fin g × Fin 3) (Fin 3) ℝ} {J : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ}
  {R : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ}

/-- Stabilisation multiplies the sign of the frame of a meeting by `(-1) ^ (g + 1)`. -/
theorem IsFrameSign.stabilise (hg : 0 < g) {s : ℤ} (H : IsFrameSign D E Ju Jv J R s)
    {R' : Matrix (Fin 3) ((Fin (g + 1) × Fin 2) × Fin 3) ℝ}
    (hR : ∀ k j l, R' k (oldSlot j, l) = R k (j, l)) :
    IsFrameSign (stabiliseDifferential D 0) (stabiliseDifferential E 1) (padGenerator Ju)
      (padGenerator Jv) (padRows J) R' ((-1) ^ (g + 1) * s) := by
  obtain ⟨A, B, N, dA, dB, dN, hA, hB, hd⟩ := H
  refine ⟨stabiliseFraming A Ju, stabiliseFraming B Jv, padRows N,
    (det_stabiliseFraming hg hA).symm ▸ dA, (det_stabiliseFraming hg hB).symm ▸ dB, ?_, ?_, ?_, ?_⟩
  · have e : R' * padRows N = R * N := by
      ext k l
      simp only [oldSlot] at hR
      simp [Matrix.mul_apply, sum_addHandle, padRows, hR, oldSlot]
    rwa [e]
  · intro r l i hi
    obtain rfl : i = Fin.last g := Fin.ext (by simpa using hi)
    simp [stabiliseFraming]
  · intro r l i hi
    obtain rfl : i = Fin.last g := Fin.ext (by simpa using hi)
    simp [stabiliseFraming]
  obtain ⟨σ, hσ, hold, hnew⟩ := exists_framePerm hg
  set F := intersectionFrame (stabiliseDifferential D 0) (stabiliseDifferential E 1)
    (stabiliseFraming A Ju) (stabiliseFraming B Jv) (padRows J) (padRows N) with hF
  let e := ((Equiv.sumProdDistrib _ _ _).symm.trans ((slotEquiv g).prodCongr (Equiv.refl (Fin 3))))
  let τ : Perm ((Fin (g + 1) × Fin 2) × Fin 3) := Equiv.prodCongrLeft fun _ => σ
  have hτ : (Perm.sign τ : ℤ) = (-1) ^ (g + 1) := by
    rw [Perm.sign_prodCongrLeft, Fin.prod_univ_three, Units.val_mul, Units.val_mul, hσ]
    rcases neg_one_pow_eq_or ℤ (g + 1) with h | h <;> simp [h]
  have hcol : ∀ r (i : Fin (g + 1) × Fin 2) (l : Fin 3) (m : ℕ), position (σ i, l) = m →
      F r (τ (i, l)) =
        if h : m + 1 < g + 1 then (stabiliseDifferential D 0 * stabiliseFraming A Ju) r
          ((⟨m, by omega⟩ : Fin g).castSucc, l)
        else if h' : m + 2 < 2 * (g + 1) then
          (stabiliseDifferential E 1 * stabiliseFraming B Jv) r
            ((⟨m + 1 - (g + 1), by omega⟩ : Fin g).castSucc, l)
        else if m + 2 = 2 * (g + 1) then padRows J r l else padRows N r l := fun r i l m hm => by
    subst hm
    rw [hF, intersectionFrame_apply]
    rfl
  have key : (F.submatrix id τ).submatrix e e =
      fromBlocks (intersectionFrame D E A B J N) 0 0 (-1) := by
    ext (⟨j, k⟩ | ⟨t, k⟩) (⟨c, l⟩ | ⟨u, l⟩)
    · have hlt := position_lt (c, l)
      have hm := hold c l
      rw [submatrix_apply, submatrix_apply, fromBlocks_apply₁₁, intersectionFrame_apply]
      refine (hcol _ (oldSlot c) l _ hm).trans ?_
      simp only [e, id, Equiv.trans_apply, Equiv.sumProdDistrib_symm_apply_left,
        Equiv.prodCongr_apply, slotEquiv, Prod.map_apply, Equiv.coe_fn_mk, Sum.elim_inl,
        Equiv.refl_apply, oldSlot, padRows, Matrix.of_apply, addHandle_castSucc,
        stabiliseDifferential_mul_stabiliseFraming]
      split_ifs <;> first
        | omega
        | rfl
        | exact congrArg _ (Prod.ext (Fin.ext (by simp only; omega)) rfl)
    · have hm := hnew u l
      rw [submatrix_apply, submatrix_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
      refine (hcol _ (Fin.last g, u) l _ hm).trans ?_
      simp only [e, id, Equiv.trans_apply, Equiv.sumProdDistrib_symm_apply_left,
        Equiv.prodCongr_apply, slotEquiv, Prod.map_apply, Equiv.coe_fn_mk, Sum.elim_inl,
        Equiv.refl_apply, oldSlot, padRows, Matrix.of_apply, addHandle_castSucc,
        stabiliseDifferential_mul_stabiliseFraming]
      fin_cases u <;> simp <;> split_ifs <;> first | omega | rfl
    · have hlt := position_lt (c, l)
      have hm := hold c l
      rw [submatrix_apply, submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
      refine (hcol _ (oldSlot c) l _ hm).trans ?_
      simp only [e, id, Equiv.trans_apply, Equiv.sumProdDistrib_symm_apply_right,
        Equiv.prodCongr_apply, slotEquiv, Prod.map_apply, Equiv.coe_fn_mk, Sum.elim_inr,
        Equiv.refl_apply, padRows, Matrix.of_apply, addHandle_last,
        stabiliseDifferential_mul_stabiliseFraming]
      split_ifs <;> first | omega | rfl
    · have hm := hnew u l
      rw [submatrix_apply, submatrix_apply, fromBlocks_apply₂₂]
      refine (hcol _ (Fin.last g, u) l _ hm).trans ?_
      simp only [e, id, Equiv.trans_apply, Equiv.sumProdDistrib_symm_apply_right,
        Equiv.prodCongr_apply, slotEquiv, Prod.map_apply, Equiv.coe_fn_mk, Sum.elim_inr,
        Equiv.refl_apply, padRows, Matrix.of_apply, addHandle_last,
        stabiliseDifferential_mul_stabiliseFraming]
      fin_cases u <;> fin_cases t <;> simp [Matrix.one_apply] <;> (try intros) <;>
        (try split_ifs) <;> first | omega | rfl | simp_all
  have hdet := congrArg Matrix.det key
  rw [det_submatrix_equiv_self, det_permute', hτ, det_fromBlocks_zero₂₁, det_neg, det_one] at hdet
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, Fintype.card_prod, Fintype.card_fin,
    mul_one] at hdet
  norm_num at hdet
  intro d
  rcases neg_one_pow_eq_or ℤ (g + 1) with h | h
  · have h' : ((-1 : ℝ) ^ (g + 1)) = 1 := by exact_mod_cast h
    rw [h', one_mul] at hdet
    simpa [d, hdet, h] using hd
  · have h' : ((-1 : ℝ) ^ (g + 1)) = -1 := by exact_mod_cast h
    rw [h', neg_one_mul, neg_eq_iff_eq_neg] at hdet
    simp only [d, hdet, h, neg_one_mul, neg_pos, Left.neg_neg_iff]
    rcases hd with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inr ⟨p, by rw [q]⟩
    · exact Or.inl ⟨p, by rw [q]; rfl⟩

end Canon.CassonHeegaard

end
