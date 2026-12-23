/-
The trace of the secant frame lift of a closed curve cut into pieces by developed faces.
-/
import Canon.Lemmas.QuantumTrace.Classical.PieceStep

/-!
# The trace of the frame lift along an itinerary of developed faces

A curve `c` of the upper half-plane, equivariant under a matrix `T` (`c (s + 1) = T • c s`), is
cut by the times `t 0 < t 1 < … < t m = t 0 + 1` into pieces, each of which runs in a developed
face; the Möbius coordinate `N j` makes the face of the piece `j` the standard ideal triangle
and its side of entry the imaginary axis, and consecutive coordinates differ by the transposed
turn matrix of the piece followed by the shear matrix of the edge crossed.  If the curve is
injective on every two consecutive pieces, the frame lift of its secant directions of a small
step over one period has the trace of the product of the shear and turn matrices of the
itinerary.

## Main statements

* `Teichmuller.trace_eq_trace_prod_of_pieces`: the trace of the frame lift is the trace of the
  product along the itinerary.
-/

open UpperHalfPlane Set
open scoped MatrixGroups Matrix

namespace Teichmuller

/-- Over an interval reduced to a point the frame lift is the identity. -/
theorem isFrameLiftOn_refl (c : ℝ → ℍ) (u : ℝ → ℂ) (a : ℝ) : IsFrameLiftOn c u a a 1 :=
  ⟨fun _ => 1, continuous_const, rfl, rfl, fun t ht => by
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    exact carriesFrame_one _ _⟩

/-- A sequence of elements of a monoid with `L (j + 1) = L j * G j` for `j < m` ends at `L 0`
times the product of `G 0`, ..., `G (m - 1)`, in this order. -/
theorem _root_.List.eq_mul_prod_ofFn {α : Type*} [Monoid α] {m : ℕ} (L : ℕ → α) (G : Fin m → α)
    (h : ∀ j : Fin m, L (j + 1) = L j * G j) : L m = L 0 * (List.ofFn G).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := h (Fin.last m)
    rw [Fin.val_last] at hm
    rw [hm, ih (fun j => G j.castSucc) fun j => h j.castSucc, List.ofFn_succ',
      List.concat_eq_append, List.prod_append, List.prod_singleton, mul_assoc]

/-- Regrouping an alternating product: `d 0 * (u 0 * d 1) * ⋯ * (u (m - 1) * d m)` is
`(d 0 * u 0) * ⋯ * (d (m - 1) * u (m - 1)) * d m`. -/
theorem _root_.List.mul_prod_ofFn_mul_succ {α : Type*} [Monoid α] (m : ℕ) (d u : ℕ → α) :
    d 0 * (List.ofFn fun i : Fin m => u i * d (i + 1)).prod =
      (List.ofFn fun i : Fin m => d i * u i).prod * d m := by
  induction m generalizing d u with
  | zero => simp
  | succ m ih =>
    have h := ih (fun i => d (i + 1)) (fun i => u (i + 1))
    rw [zero_add] at h
    simp only [List.ofFn_succ, List.prod_cons, Fin.val_zero, Fin.val_succ, zero_add]
    rw [mul_assoc (d 0) (u 0), mul_assoc (d 0), mul_assoc (u 0), h]
    simp only [mul_assoc]

/-- The inverse of a matrix of `SL(2, ℝ)` has the same trace. -/
theorem sl2_trace_inv (Q : SL(2, ℝ)) :
    Matrix.trace ((Q⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.trace (Q : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
    Matrix.trace_fin_two]
  simp [add_comm]

/-- The shear matrix is symmetric. -/
theorem shearMatrix_transpose (x : ℝ) : (shearMatrix x)ᵀ = shearMatrix x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMatrix]

/-- The shear matrix of a positive number is inverted by the shear matrix of its inverse. -/
theorem shearMatrix_mul_shearMatrix_inv {x : ℝ} (hx : 0 < x) :
    shearMatrix x * shearMatrix x⁻¹ = 1 := by
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearMatrix, Matrix.mul_apply, Fin.sum_univ_two, Real.sqrt_inv, hs]

/-- The trace of the frame lift of the secant directions along an itinerary of developed
faces.  The curve `c` of the upper half-plane is equivariant under `T`; the times
`t 0 < t 1 < ⋯ < t m = t 0 + 1` cut one period into pieces and the curve is injective on every
two consecutive pieces; in the Möbius coordinate `N j` the piece `j` starts on the imaginary
axis and runs to the left of it in the standard ideal triangle; the coordinate `N (j + 1)` is
obtained from `N j` by the transposed turn matrix of the piece `j` followed by the shear matrix
of the number `xs (j + 1)`, and after one period the coordinate is `± N 0 * T⁻¹`; a piece which
comes back to its side of entry is turned according to the order of its two ends on this side.
Then the frame lift of the secant directions of a step `δ` smaller than every piece, over one
period, has the trace of the product of the shear and turn matrices of the pieces. -/
theorem trace_eq_trace_prod_of_pieces {m : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (htm : t m = t 0 + 1) {c : ℝ → ℍ} (hc : Continuous c) {T : SL(2, ℝ)}
    (hT : ∀ s, c (s + 1) = T • c s) (hinj : ∀ j < m, InjOn c (Icc (t j) (t (j + 2))))
    {a b : ℕ → Fin 3} {first : ℕ → Prop} [∀ j, Decidable (first j)] {xs : ℕ → ℝ}
    (hx : ∀ j, 0 < xs j) (hxm : xs m = xs 0) {N : ℕ → SL(2, ℝ)}
    (hN : ∀ j < m, (N (j + 1) : Matrix (Fin 2) (Fin 2) ℝ) =
      shearMatrix (xs (j + 1)) * (turnMatrix (a j) (b j) (first j))ᵀ *
        (N j : Matrix (Fin 2) (Fin 2) ℝ))
    (hNm : N m = N 0 * T⁻¹ ∨ N m = -(N 0 * T⁻¹))
    (hentry : ∀ j ≤ m, (N j • c (t j)).re = 0)
    (hre : ∀ j ≤ m, ∀ s ∈ Ioo (t j) (t (j + 1)), (N j • c s).re < 0)
    (hmem : ∀ j < m, ∀ s ∈ Icc (t j) (t (j + 1)), N j • c s ∈ standardTriangle)
    (hfirst : ∀ j < m, b j = a j →
      (first j ↔ (N j • c (t j)).im < (N j • c (t (j + 1))).im))
    {δ : ℝ} (hδ : 0 < δ) (hδt : ∀ j ≤ m, δ < t (j + 1) - t j) {M : SL(2, ℝ)}
    (hM : IsFrameLiftOn c (fun s => secantDir (c s) (c (s + δ))) (t 0) (t m) M) :
    Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.trace (List.ofFn fun j : Fin m =>
        shearMatrix (xs j) * turnMatrix (a j) (b j) (first j)).prod := by
  set u : ℝ → ℂ := fun s => secantDir (c s) (c (s + δ)) with hu
  have hlt : ∀ j, t j < t (j + 1) := fun j => ht (Nat.lt_succ_self j)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at htm
      linarith
    · exact h
  -- the secant directions do not vanish on the pieces
  have hne : ∀ j < m, ∀ s ∈ Icc (t j) (t (j + 1)), u s ≠ 0 := by
    intro j hj s hs
    have h1 := hδt (j + 1) hj
    refine secantDir_ne_zero fun h => ?_
    have h2 := hinj j hj ⟨hs.1, by linarith [hs.2, hlt (j + 1)]⟩
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ h.symm
    linarith
  have hcu : Continuous u :=
    continuous_secantDir hc (hc.comp (continuous_id.add continuous_const))
  -- the frame lifts of the pieces and their partial products
  have hex : ∀ j, ∃ Mj : SL(2, ℝ), j < m → IsFrameLiftOn c u (t j) (t (j + 1)) Mj := by
    intro j
    by_cases hj : j < m
    · obtain ⟨Mj, h⟩ := exists_isFrameLiftOn (hlt j).le hc.continuousOn hcu.continuousOn
        (hne j hj)
      exact ⟨Mj, fun _ => h⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose Mp hMp using hex
  let P : ℕ → SL(2, ℝ) := fun j => Nat.rec 1 (fun i Pi => Mp i * Pi) j
  have hP0 : P 0 = 1 := rfl
  have hPs : ∀ j, P (j + 1) = Mp j * P j := fun j => rfl
  have hPlift : ∀ j ≤ m, IsFrameLiftOn c u (t 0) (t j) (P j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hP0]
      exact isFrameLiftOn_refl c u (t 0)
    | succ j ih =>
      intro hj
      rw [hPs]
      exact (ih (Nat.le_of_succ_le hj)).trans (hMp j hj) (ht.monotone (Nat.zero_le j)) (hlt j).le
  have ht0m : t 0 ≤ t m := ht.monotone (Nat.zero_le m)
  have hu0 : u (t 0) ≠ 0 := hne 0 hm (t 0) ⟨le_rfl, (hlt 0).le⟩
  have hPm : P m = M := (hPlift m le_rfl).unique ht0m hu0 hM
  -- a frame at the start whose forward vector lies in the second quadrant
  obtain ⟨G₀, hG₀, hQ₀⟩ : ∃ G₀ : SL(2, ℝ),
      CarriesFrame G₀ UpperHalfPlane.I Complex.I (c (t 0)) (u (t 0)) ∧
        ((N 0 * G₀) 0 0 < 0 ∧ 0 < (N 0 * G₀) 1 0) := by
    obtain ⟨G, hG⟩ := exists_carriesFrame_I (c (t 0)) hu0
    obtain ⟨r, hr, e⟩ := (hG.mul (carriesFrame_secantDir (N 0) _ _)).exists_pos_mul_re
    rw [secantDir_re, hentry 0 (Nat.zero_le m), zero_mul, sub_zero, sub_zero] at e
    have hneg : (N 0 • c (t 0 + δ)).re < 0 :=
      hre 0 (Nat.zero_le m) _ ⟨by linarith, by linarith [hδt 0 (Nat.zero_le m)]⟩
    have hprod : (N 0 * G) 0 0 * (N 0 * G) 1 0 < 0 := by
      rw [e]
      exact mul_neg_of_pos_of_neg hr
        (mul_neg_of_pos_of_neg (mul_pos two_pos (N 0 • c (t 0)).im_pos) hneg)
    rcases lt_or_ge 0 ((N 0 * G) 1 0) with hpos | hnonpos
    · exact ⟨G, hG, by nlinarith, hpos⟩
    · have e0 : (N 0 * -G) 0 0 = -(N 0 * G) 0 0 := by
        rw [mul_neg, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
      have e1 : (N 0 * -G) 1 0 = -(N 0 * G) 1 0 := by
        rw [mul_neg, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
      refine ⟨-G, hG.neg, ?_, ?_⟩
      · rw [e0]
        nlinarith
      · rw [e1]
        have : (N 0 * G) 1 0 ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hprod
          exact lt_irrefl _ hprod
        have := lt_of_le_of_ne hnonpos this
        linarith
  -- the forward vector stays in the second quadrant of the successive coordinates
  have hQ : ∀ j ≤ m, (N j * (P j * G₀)) 0 0 < 0 ∧ 0 < (N j * (P j * G₀)) 1 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hP0, one_mul]
      exact hQ₀
    | succ j ih =>
      intro hj
      have hjm : j < m := hj
      have hpiece : IsFramedPiece c (t j) (t (j + 1)) δ (Mp j) (P j * G₀) (N j) :=
        { continuous := hc
          lt := hlt j
          pos := hδ
          injOn := (hinj j hjm).mono (Icc_subset_Icc le_rfl (by linarith [hδt (j + 1) hj]))
          isFrameLiftOn := hMp j hjm
          carriesFrame := (hPlift j hjm.le).carriesFrame_mul (ht.monotone (Nat.zero_le j)) hG₀
          re_start := hentry j hjm.le
          re_neg := hre j hjm.le
          mem_standardTriangle := hmem j hjm
          forward := ih hjm.le }
      have hE : ((N (j + 1) * (N j)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
          shearMatrix (xs (j + 1)) * (turnMatrix (a j) (b j) (first j))ᵀ := by
        rw [Matrix.SpecialLinearGroup.coe_mul, hN j hjm, Matrix.mul_assoc,
          ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
          Matrix.mul_one]
      have hEN : N (j + 1) * (N j)⁻¹ * N j = N (j + 1) := inv_mul_cancel_right _ _
      have key := hpiece.forward_next (hx (j + 1)) hE
        (by rw [hEN]; exact hentry (j + 1) hj)
        (by
          rw [hEN]
          intro τ hτ
          exact hre (j + 1) hj τ ⟨hτ.1, by linarith [hτ.2, hδt (j + 1) hj]⟩)
        (hfirst j hjm)
      rw [hEN] at key
      rw [hPs, mul_assoc]
      exact key
  have hQm := hQ m le_rfl
  rw [hPm] at hQm
  -- the frame lift over one period is `± T`, hence closes up the coordinates exactly
  have hTframe : CarriesFrame T (c (t 0)) (u (t 0)) (c (t m)) (u (t m)) := by
    have h1 := carriesFrame_secantDir T (c (t 0)) (c (t 0 + δ))
    rw [← hT, ← hT] at h1
    have e : t 0 + δ + 1 = t 0 + 1 + δ := by ring
    rw [e] at h1
    rw [htm]
    exact h1
  have hMT := hM.eq_or_eq_neg ht0m hu0 hTframe
  have hNM : N m * M = N 0 := by
    have h4 : N m * M = N 0 ∨ N m * M = -N 0 := by
      rcases hMT with e | e <;> rcases hNm with e' | e' <;> rw [e, e'] <;> simp
    rcases h4 with h | h
    · exact h
    · exfalso
      have e1 : (N m * (M * G₀)) 1 0 = -(N 0 * G₀) 1 0 := by
        rw [← mul_assoc, h, neg_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
      linarith [hQm.2, hQ₀.2]
  -- the trace
  have hMQ : M = (N 0)⁻¹ * (N m * (N 0)⁻¹)⁻¹ * N 0 := by
    rw [← hNM]
    group
  have htr1 : Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.trace ((N m * (N 0)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
    conv_lhs => rw [hMQ]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, mul_inv_cancel, one_mul, sl2_trace_inv]
  have hL : ∀ j : Fin m, ((N ((j : ℕ) + 1) : Matrix (Fin 2) (Fin 2) ℝ))ᵀ =
      ((N (j : ℕ) : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        (turnMatrix (a j) (b j) (first j) * shearMatrix (xs ((j : ℕ) + 1))) := by
    intro j
    rw [hN j j.isLt, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      shearMatrix_transpose]
  have hLm := List.eq_mul_prod_ofFn (fun j => ((N j : Matrix (Fin 2) (Fin 2) ℝ))ᵀ)
    (fun j : Fin m => turnMatrix (a j) (b j) (first j) * shearMatrix (xs ((j : ℕ) + 1))) hL
  beta_reduce at hLm
  have hQt : (((N m * (N 0)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))ᵀ =
      (List.ofFn fun j : Fin m =>
        turnMatrix (a j) (b j) (first j) * shearMatrix (xs ((j : ℕ) + 1))).prod := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul, hLm, ← Matrix.mul_assoc,
      ← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one, Matrix.one_mul]
  have hreg := List.mul_prod_ofFn_mul_succ m (fun j => shearMatrix (xs j))
    (fun j => turnMatrix (a j) (b j) (first j))
  beta_reduce at hreg
  rw [hxm] at hreg
  have hinv := shearMatrix_mul_shearMatrix_inv (hx 0)
  have hinv' : shearMatrix (xs 0)⁻¹ * shearMatrix (xs 0) = 1 := by
    have h := shearMatrix_mul_shearMatrix_inv (inv_pos.2 (hx 0))
    rwa [inv_inv] at h
  rw [htr1, ← Matrix.trace_transpose, hQt]
  calc Matrix.trace (List.ofFn fun j : Fin m =>
        turnMatrix (a j) (b j) (first j) * shearMatrix (xs ((j : ℕ) + 1))).prod
      = Matrix.trace (shearMatrix (xs 0) * (List.ofFn fun j : Fin m =>
          turnMatrix (a j) (b j) (first j) * shearMatrix (xs ((j : ℕ) + 1))).prod *
            shearMatrix (xs 0)⁻¹) := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv', Matrix.one_mul]
    _ = Matrix.trace (List.ofFn fun j : Fin m =>
          shearMatrix (xs j) * turnMatrix (a j) (b j) (first j)).prod := by
        rw [hreg, Matrix.mul_assoc, hinv, Matrix.mul_one]

end Teichmuller
