import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.FrameChange
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef

/-!
# The sign of the equation of a meeting

In the frames of the quaternions at a meeting the differential of its equation, completed by the
conjugation orbit, is a fixed arrangement of the differentials of the two maps, the normals and the
orbit; its determinant has the local sign, up to one sign for each genus.

## Main results

* `Canon.CassonHeegaard.det_pairSystem`
* `Canon.CassonHeegaard.exists_sign_systemJacobian`
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- The completed differential of the equation at a meeting in the frames of the quaternions, from
the differentials `D`, `E` of the two maps, the normals `N` and the orbits `Ju`, `Jv`. -/
def systemJacobian (D E : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ)
    (N : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ) (Ju Jv : Matrix (Fin g × Fin 3) (Fin 3) ℝ) :
    Matrix (Equation g ⊕ Fin 3) (Unknown g) ℝ :=
  Matrix.of fun row col =>
    match row, col with
    | Sum.inl (Sum.inl (j, r)), Sum.inl (Sum.inl k, c) =>
      Fin.cases 0 (fun r' => Fin.cases 0 (fun c' => D (j, r') (k, c')) c) r
    | Sum.inl (Sum.inl (j, r)), Sum.inl (Sum.inr k, c) =>
      Fin.cases 0 (fun r' => Fin.cases 0 (fun c' => -E (j, r') (k, c')) c) r
    | Sum.inl (Sum.inl (j, r)), Sum.inr (Sum.inl j') => if r = 0 ∧ j' = j then -1 else 0
    | Sum.inl (Sum.inl (j, r)), Sum.inr (Sum.inr l) => Fin.cases 0 (fun r' => N (j, r') l) r
    | Sum.inl (Sum.inr i), Sum.inl (i', c) => if i = i' ∧ c = 0 then 2 else 0
    | Sum.inl (Sum.inr _), Sum.inr _ => 0
    | Sum.inr l, Sum.inl (Sum.inl k, c) => Fin.cases 0 (fun c' => Ju (k, c') l) c
    | Sum.inr l, Sum.inl (Sum.inr k, c) => Fin.cases 0 (fun c' => Jv (k, c') l) c
    | Sum.inr _, Sum.inr _ => 0

/-- The coordinates of pairs of tuples on the slots of the surface, in the order of the homology
matrix. -/
def pairSlot : (Fin g × Fin 2) × Fin 3 ≃ (Fin g × Fin 3) ⊕ (Fin g × Fin 3) :=
  ((sumSlot (g := g)).symm.prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)

/-- The rows of the equation as real parts, norms and the rest. -/
def equationSplit : ((Fin g × Fin 2) ⊕ (Fin g ⊕ Fin g)) ⊕ ((Fin g × Fin 2) × Fin 3 ⊕ Fin 3) ≃
    Equation g ⊕ Fin 3 where
  toFun := Sum.elim (Sum.elim (fun j => Sum.inl (Sum.inl (j, 0))) fun i => Sum.inl (Sum.inr i))
    (Sum.elim (fun r => Sum.inl (Sum.inl (r.1, r.2.succ))) Sum.inr)
  invFun := Sum.elim
    (Sum.elim
      (fun r => Fin.cases (Sum.inl (Sum.inl r.1)) (fun m => Sum.inr (Sum.inl (r.1, m))) r.2)
      fun i => Sum.inl (Sum.inr i))
    fun l => Sum.inr (Sum.inr l)
  left_inv := by rintro ((j | i) | (r | l)) <;> simp
  right_inv := by
    rintro ((⟨j, r⟩ | i) | l)
    · induction r using Fin.cases <;> simp
    all_goals simp

/-- The unknowns as scalars, real parts and the rest. -/
def unknownSplit : ((Fin g × Fin 2) ⊕ (Fin g ⊕ Fin g)) ⊕ ((Fin g × Fin 2) × Fin 3 ⊕ Fin 3) ≃
    Unknown g where
  toFun := Sum.elim (Sum.elim (fun j => Sum.inr (Sum.inl j)) fun i => Sum.inl (i, 0))
    (Sum.elim (fun r => Sum.inl (sumSlot.symm r.1, r.2.succ)) fun l => Sum.inr (Sum.inr l))
  invFun := Sum.elim
    (fun r => Fin.cases (Sum.inl (Sum.inr r.1))
      (fun m => Sum.inr (Sum.inl (sumSlot r.1, m))) r.2)
    (Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (Sum.inr l))
  left_inv := by rintro ((j | i) | (r | l)) <;> simp
  right_inv := by
    rintro (⟨i, r⟩ | (j | l))
    · induction r using Fin.cases <;> simp
    all_goals simp

/-- The essential block of the equation: the differentials and the normals over the orbit. -/
def pairSystem (D E : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ)
    (N : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ) (Ju Jv : Matrix (Fin g × Fin 3) (Fin 3) ℝ) :
    Matrix ((Fin g × Fin 2) × Fin 3 ⊕ Fin 3) ((Fin g × Fin 2) × Fin 3 ⊕ Fin 3) ℝ :=
  fromBlocks ((fromCols D (-E)).submatrix id pairSlot) N
    ((fromRows Ju Jv).submatrix pairSlot id)ᵀ 0

variable {D E : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ}
  {A B : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ}
  {J N : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ}
  {Ju Jv : Matrix (Fin g × Fin 3) (Fin 3) ℝ}

/-- The real parts and the norms split off from the equation. -/
theorem systemJacobian_submatrix :
    (systemJacobian D E N Ju Jv).submatrix equationSplit unknownSplit =
      fromBlocks (Matrix.diagonal (Sum.elim (fun _ => -1) fun _ => 2)) 0 0
        (pairSystem D E N Ju Jv) := by
  ext x y
  rcases x with (j | i) | (⟨j, r⟩ | l) <;> rcases y with (j' | (k | k)) | (⟨j', r'⟩ | l')
  all_goals try (obtain ⟨k | k, rfl⟩ := (sumSlot (g := g)).surjective j')
  all_goals simp [systemJacobian, equationSplit, unknownSplit, pairSystem, pairSlot,
    Matrix.diagonal_apply, fromBlocks, Prod.map, eq_comm]

/-- The entries of the differentials of a pair in their framings, on the slots. -/
theorem fromCols_mul_pairBasis_apply (r c : (Fin g × Fin 2) × Fin 3) :
    ((fromCols D (-E)).submatrix id pairSlot * pairBasis A B :
        Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ) r c =
      if h : position c < g then (D * A) r (⟨position c, h⟩, c.2)
      else -(E * B) r (⟨position c - g, by have := position_lt c; omega⟩, c.2) := by
  have hc' := position_lt c
  have hx : c.1 = slot (position c) hc' :=
    congrArg Prod.fst (eq_of_position (c := c) (c' := (slot (position c) hc', c.2))
      (by rw [position_slot]) rfl)
  have e : (fromCols D (-E)).submatrix id pairSlot * pairBasis A B =
      (fromCols (D * A) (-(E * B))).submatrix id pairSlot := by
    rw [pairBasis]
    refine (submatrix_mul_equiv _ _ id pairSlot pairSlot).trans ?_
    rw [fromCols_mul_fromBlocks]
    simp
  rw [e, submatrix_apply, id_eq]
  by_cases hc : position c < g
  · have hs : sumSlot.symm c.1 = Sum.inl ⟨position c, hc⟩ := by
      rw [Equiv.symm_apply_eq, sumSlot_inl]; exact hx
    rw [dif_pos hc]
    simp [pairSlot, Prod.map, hs]
  · have hs : sumSlot.symm c.1 = Sum.inr ⟨position c - g, by omega⟩ := by
      rw [Equiv.symm_apply_eq, sumSlot_inr]; exact hx.trans (by simp only []; congr 1; omega)
    rw [dif_neg hc]
    simp [pairSlot, Prod.map, hs]

/-- The framed pairs in the order of the frame have the orbit as their last block. -/
theorem pairBasis_mul_frameColumns_last
    (hA : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → A r (i, l) = Ju r l)
    (hB : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → B r (i, l) = Jv r l)
    {z : Fin g × Fin 2} (l : Fin 3) (hz : position (z, l) + 1 = 2 * g)
    (r : (Fin g × Fin 2) × Fin 3) :
    (pairBasis A B * (frameColumns ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
        Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ) r (z, l) =
      (fromRows Ju Jv).submatrix pairSlot id r l := by
  have hg : 0 < g := z.1.pos
  rw [mul_frameColumns_apply, if_neg (by omega), dif_neg (by omega), if_pos hz]
  have h1 : slot (g - 1) (by omega) = sumSlot (Sum.inl (⟨g - 1, by omega⟩ : Fin g)) := by
    rw [sumSlot_inl]
  have h2 : z = sumSlot (Sum.inr (⟨g - 1, by omega⟩ : Fin g)) := by
    rw [sumSlot_inr]
    exact congrArg Prod.fst (eq_of_position (c := (z, l))
      (c' := (slot (g + (g - 1)) (by omega), l)) (by rw [position_slot]; omega) rfl)
  obtain ⟨x, m⟩ := r
  obtain ⟨q, rfl⟩ := sumSlot.surjective x
  rw [h1, show (z, l) = (sumSlot (Sum.inr (⟨g - 1, by omega⟩ : Fin g)), l) by rw [← h2]]
  rcases q with k | k <;>
    simp [pairBasis, pairSlot, hA _ l ⟨g - 1, by omega⟩ (by simp only; omega),
      hB _ l ⟨g - 1, by omega⟩ (by simp only; omega)]

/-- Exchange of the last block of the frame with the new coordinates. -/
def lastSwap (z : Fin g × Fin 2) : Equiv.Perm ((Fin g × Fin 2) × Fin 3 ⊕ Fin 3) :=
  Function.Involutive.toPerm
    (Sum.elim (fun c => if c.1 = z then Sum.inr c.2 else Sum.inl c) fun l => Sum.inl (z, l))
    (by
      rintro (⟨j, m⟩ | l)
      · by_cases h : j = z <;> simp [h]
      · simp)

theorem lastSwap_inl (z : Fin g × Fin 2) (c : (Fin g × Fin 2) × Fin 3) :
    lastSwap z (Sum.inl c) = if c.1 = z then Sum.inr c.2 else Sum.inl c :=
  rfl

theorem lastSwap_inr (z : Fin g × Fin 2) (l : Fin 3) :
    lastSwap z (Sum.inr l) = Sum.inl (z, l) :=
  rfl

/-- The essential block in the framings is the frame beside the Gram matrix of the orbit. -/
theorem det_pairSystem {z : Fin g × Fin 2} (hz : ∀ l, position (z, l) + 1 = 2 * g)
    (hD : D * Ju = J) (hE : E * Jv = J)
    (hA : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → A r (i, l) = Ju r l)
    (hB : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → B r (i, l) = Jv r l) :
    (pairSystem D E N Ju Jv).det * (A.det * B.det) =
      (Equiv.Perm.sign (lastSwap z) : ℤ) * ((intersectionFrame D E A B J N).det *
        (((fromRows Ju Jv).submatrix pairSlot id)ᵀ *
          (fromRows Ju Jv).submatrix pairSlot id).det) := by
  classical
  set v := (fromRows Ju Jv).submatrix (pairSlot (g := g)) id with hv
  set F := intersectionFrame D E A B J N with hF
  let T : Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ :=
    pairBasis A B * (frameColumns ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ))
  have hT : T.det = A.det * B.det := by
    rw [det_mul, det_pairBasis, det_kronecker, det_frameColumns, det_one, one_pow, one_pow,
      mul_one, mul_one]
  let P : Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ :=
    Matrix.diagonal fun c => if c.1 = z then 0 else 1
  let Z : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r l => if r = (z, l) then 1 else 0
  let Y := fromBlocks P Z (vᵀ * T) 0
  have hlast : ∀ c : (Fin g × Fin 2) × Fin 3, c.1 = z ↔ position c + 1 = 2 * g := fun c =>
    ⟨fun h => by rw [show c = (z, c.2) from Prod.ext h rfl]; exact hz _,
      fun h => congrArg Prod.fst (eq_of_position (c := c) (c' := (z, c.2))
        (by have := hz c.2; omega) rfl)⟩
  have key : pairSystem D E N Ju Jv * fromBlocks T 0 0 1 = fromBlocks F 0 0 1 * Y := by
    have hZ : F * Z = N := by
      ext r l
      have := hz l
      rw [Matrix.mul_apply, Finset.sum_eq_single (z, l) (fun c _ hc => by simp [Z, hc]) (by simp),
        show Z (z, l) l = 1 by simp [Z], mul_one, hF, intersectionFrame_apply,
        dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]
    have hP : ((fromCols D (-E)).submatrix id pairSlot * T :
        Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ) = F * P := by
      ext r c
      have hlt := position_lt c
      rw [← Matrix.mul_assoc, mul_frameColumns_apply, Matrix.mul_diagonal, hF,
        intersectionFrame_apply]
      simp only [fromCols_mul_pairBasis_apply, position_slot, hlast c]
      by_cases h1 : position c + 1 < g
      · rw [if_pos h1, dif_pos (by omega), dif_pos h1, if_neg (by omega), mul_one]
      rw [if_neg h1, dif_neg h1]
      by_cases h2 : position c + 2 < 2 * g
      · rw [dif_pos h2, dif_neg (by omega), neg_neg, dif_pos h2, if_neg (by omega), mul_one]
      rw [dif_neg h2, dif_neg h2, dif_pos (by omega), mul_last_eq hA r c.2 _ (by simp only; omega),
        hD]
      by_cases h3 : position c + 1 = 2 * g
      · rw [if_pos h3, dif_neg (by omega), if_pos h3, mul_zero,
          mul_last_eq hB r c.2 _ (by simp only; omega), hE, add_neg_cancel]
      · rw [if_neg h3, add_zero, if_pos (by omega), if_neg h3, mul_one]
    simp [pairSystem, Y, fromBlocks_multiply, hZ, hP, ← hv]
  have hY : Y.det = (Equiv.Perm.sign (lastSwap z) : ℤ) * (vᵀ * v).det := by
    have hW : vᵀ * T * Z = vᵀ * v := by
      rw [Matrix.mul_assoc]
      congr 1
      ext r l
      rw [Matrix.mul_apply, Finset.sum_eq_single (z, l) (fun c _ hc => by simp [Z, hc]) (by simp),
        show Z (z, l) l = 1 by simp [Z], mul_one]
      exact pairBasis_mul_frameColumns_last hA hB l (hz l) r
    have h : Y.submatrix id (lastSwap z) =
        fromBlocks 1 0 (Matrix.of fun r c => if c.1 = z then 0 else (vᵀ * T) r c) (vᵀ * v) := by
      rw [← hW]
      ext (r | r) (⟨j, m⟩ | l)
      · by_cases hj : j = z
        · simp [Y, Z, lastSwap_inl, hj, Matrix.one_apply]
        · simp [Y, P, lastSwap_inl, hj, Matrix.diagonal_apply, Matrix.one_apply]
          exact ite_congr rfl (fun h => by simp [h, hj]) fun _ => rfl
      · by_cases hr : r = (z, l) <;> simp [Y, P, lastSwap_inr, hr]
      · by_cases hj : j = z <;> simp [Y, lastSwap_inl, hj]
      · simp [Y, Z, lastSwap_inr, Matrix.mul_apply]
    have h' := congrArg Matrix.det h
    rw [det_permute', det_fromBlocks_zero₁₂, det_one, one_mul] at h'
    rw [← h']
    rcases Int.units_eq_one_or (Equiv.Perm.sign (lastSwap z)) with e | e <;> simp [e]
  have := congrArg Matrix.det key
  rw [det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, mul_one, hT,
    mul_one, hY] at this
  linear_combination this

/-- The orbit in the framings is injective where the frame is not singular. -/
theorem injective_mulVec_orbit (hg : 0 < g) (hd : (intersectionFrame D E A B J N).det ≠ 0) :
    Function.Injective J.mulVec := by
  refine fun x y hxy => sub_eq_zero.1 ?_
  set u := x - y with hu
  have h0 : J *ᵥ u = 0 := by rw [hu, Matrix.mulVec_sub, hxy, sub_self]
  set z := slot (2 * g - 2) (by omega : 2 * g - 2 < 2 * g)
  let w : (Fin g × Fin 2) × Fin 3 → ℝ := fun c => if c.1 = z then u c.2 else 0
  have hw : intersectionFrame D E A B J N *ᵥ w = 0 := by
    funext r
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Finset.sum_eq_single z (fun j _ hj => by simp [w, hj]) (by simp)]
    refine Eq.trans (b := ∑ l, J r l * u l) (Finset.sum_congr rfl fun l _ => ?_) (congrFun h0 r)
    have := position_slot (g := g) (2 * g - 2) (by omega) l
    rw [intersectionFrame_apply, dif_neg (by rw [this]; omega), dif_neg (by rw [this]; omega),
      if_pos (by rw [this]; omega)]
    simp [w]
  funext l
  simpa [w] using congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd hw) (z, l)

/-- The sign of the equation of a transverse meeting is the local sign up to one sign for each
genus. -/
theorem exists_sign_systemJacobian (g : ℕ) : ∃ ε : ℤ, ε ≠ 0 ∧
    ∀ (D E : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ)
      (Ju Jv : Matrix (Fin g × Fin 3) (Fin 3) ℝ)
      (J : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ)
      (R : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ) (s : ℤ),
      D * Ju = J → E * Jv = J → R * D = 0 → R * E = 0 → R * J = 0 → 0 < (R * Rᵀ).det →
      IsFrameSign D E Ju Jv J R s →
      (SignType.sign ((systemJacobian D E Rᵀ Ju Jv).submatrix (systemFrame g).symm id).det : ℤ) =
        ε * s := by
  classical
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · refine ⟨1, one_ne_zero, fun D E Ju Jv J R s _ _ _ _ _ hR _ => absurd hR ?_⟩
    rw [show R * Rᵀ = 0 by ext; simp [Matrix.mul_apply], det_zero]
    exact lt_irrefl 0
  set z := slot (2 * g - 1) (by omega : 2 * g - 1 < 2 * g)
  have hz : ∀ l, position (z, l) + 1 = 2 * g := fun l => by rw [position_slot]; omega
  let τ : Equiv.Perm (((Fin g × Fin 2) ⊕ (Fin g ⊕ Fin g)) ⊕
      ((Fin g × Fin 2) × Fin 3 ⊕ Fin 3)) :=
    (unknownSplit.trans (systemFrame g).symm).trans equationSplit.symm
  let ε : ℤˣ := Equiv.Perm.sign τ * Equiv.Perm.sign (lastSwap z)
  refine ⟨ε, ε.ne_zero, fun D E Ju Jv J R s hD hE hRD hRE hRJ hR H => ?_⟩
  obtain ⟨A, B, N, dA, dB, dN, hA, hB, hd⟩ := H
  simp only at hd
  have hd0 : (intersectionFrame D E A B J N).det ≠ 0 := by
    rcases hd with ⟨h, -⟩ | ⟨h, -⟩
    exacts [h.ne', h.ne]
  obtain ⟨t, ht, hF⟩ := det_intersectionFrame_pos hg hA hA hB hB hD hE hRD hRE hRJ dA dA dB dB dN
    hR hd0
  set v := (fromRows Ju Jv).submatrix (pairSlot (g := g)) id with hv
  have hinj : Function.Injective v.mulVec := fun x y hxy => injective_mulVec_orbit hg hd0 <| by
    rw [← hD, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    funext p
    simpa [hv, Matrix.mulVec, dotProduct] using congrFun hxy (pairSlot.symm (Sum.inl p))
  have hgram : 0 < (vᵀ * v).det := by
    have h := (Matrix.PosDef.conjTranspose_mul_self v hinj).det_pos
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hk := det_pairSystem (N := Rᵀ) hz hD hE hA hB
  rw [← hv] at hk
  let c : ℝ := (-1) ^ (g * 2) * 2 ^ (g + g) * ((vᵀ * v).det * t / (A.det * B.det))
  have hc : 0 < c := by
    rw [show c = 2 ^ (g + g) * ((vᵀ * v).det * t / (A.det * B.det)) by simp [c, pow_mul']]
    positivity
  have hdet : ((systemJacobian D E Rᵀ Ju Jv).submatrix (systemFrame g).symm id).det =
      ((ε : ℤ) : ℝ) * c * (intersectionFrame D E A B J N).det := by
    have e : ((systemJacobian D E Rᵀ Ju Jv).submatrix equationSplit unknownSplit).submatrix τ id =
        ((systemJacobian D E Rᵀ Ju Jv).submatrix (systemFrame g).symm id).submatrix unknownSplit
          unknownSplit := by
      ext i j
      simp [τ]
    rw [← det_submatrix_equiv_self (unknownSplit (g := g)), ← e, det_permute,
      systemJacobian_submatrix, det_fromBlocks_zero₂₁, det_diagonal, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_sum, Fintype.card_fin]
    rw [hF] at hk
    have hAB : A.det * B.det ≠ 0 := by positivity
    rw [show (pairSystem D E Rᵀ Ju Jv).det = _ from (eq_div_iff hAB).2 hk]
    simp only [c, ε, Units.val_mul, Int.cast_mul]
    field_simp
  rw [hdet]
  rcases hd with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    rcases Int.units_eq_one_or ε with e | e <;>
      simp [e, hc, h, mul_neg_of_pos_of_neg]

end Canon.CassonHeegaard

end
