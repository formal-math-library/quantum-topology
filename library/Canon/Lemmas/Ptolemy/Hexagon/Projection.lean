/-
The trace pairing of jets of frames that respect a constant line or hyperplane.
-/
import Canon.Lemmas.Ptolemy.Hexagon.Jet

/-!
# Frames respecting a constant line or hyperplane

Let a constant line with a complementary constant hyperplane be given, by matrices `π` (the
projection along the line), `j` (the inclusion of the hyperplane), `x` and `ρ`. Frames that
contain the line, or that begin with the hyperplane, have logarithmic derivatives that respect
it, and the pairing of two of them is the pairing of the frames induced below, with one scalar.

## Main results

* `Ptolemy.Jet.traceWedge_eq_of_line`: frames containing the line.
* `Ptolemy.Jet.traceWedge_eq_of_hyperplane`: frames beginning with the hyperplane.
-/

noncomputable section

open Matrix

namespace Ptolemy.Jet

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A A' : Matrix ι ι Jet} {B B' : Matrix κ κ Jet}
  {π : Matrix κ ι ℂ} {j : Matrix ι κ ℂ} {x : Matrix ι (Fin 1) ℂ} {ρ : Matrix (Fin 1) ι ℂ}

omit [DecidableEq ι] in
lemma matValue_const_mul {μ ν : Type*} (C : Matrix μ ι ℂ) (X : Matrix ι ν Jet) :
    matValue (const C * X) = C * matValue X := by
  rw [matValue_mul, matValue_const]

omit [DecidableEq ι] in
lemma matDeriv_const_mul {μ ν : Type*} (C : Matrix μ ι ℂ) (X : Matrix ι ν Jet) (i : Fin 2) :
    matDeriv (const C * X) i = C * matDeriv X i := by
  rw [matDeriv_mul, matValue_const, matDeriv_const, Matrix.zero_mul, add_zero]

omit [DecidableEq ι] in
lemma matValue_mul_const {μ ν : Type*} (X : Matrix μ ι Jet) (C : Matrix ι ν ℂ) :
    matValue (X * const C) = matValue X * C := by
  rw [matValue_mul, matValue_const]

omit [DecidableEq ι] in
lemma matDeriv_mul_const {μ ν : Type*} (X : Matrix μ ι Jet) (C : Matrix ι ν ℂ) (i : Fin 2) :
    matDeriv (X * const C) i = matDeriv X i * C := by
  rw [matDeriv_mul, matValue_const, matDeriv_const, Matrix.mul_zero, zero_add]

/-- A frame over a frame of the quotient by a constant subspace. -/
lemma mul_matDlog_eq {P : Matrix κ ι ℂ} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (h : const π * A = B * const P) (i : Fin 2) : π * matDlog A i = matDlog B i * π := by
  have hv := congrArg matValue h
  have hd := congrArg (fun X => matDeriv X i) h
  simp only [matValue_const_mul, matValue_mul_const, matDeriv_const_mul, matDeriv_mul_const] at hv hd
  have hA' := (isUnit_det_iff A).1 hA
  have hB' := (isUnit_det_iff B).1 hB
  have e : π = matValue B * P * (matValue A)⁻¹ := by
    rw [← hv, Matrix.mul_nonsing_inv_cancel_right _ _ hA']
  rw [matDlog, ← Matrix.mul_assoc, hd, matDlog]
  conv_rhs => rw [e, Matrix.mul_assoc (matDeriv B i), Matrix.mul_assoc (matValue B),
    Matrix.nonsing_inv_mul_cancel_left _ _ hB', ← Matrix.mul_assoc]

/-- A frame beginning with a frame of a constant subspace. -/
lemma matDlog_mul_eq {P : Matrix ι κ ℂ} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (h : A * const P = const j * B) (i : Fin 2) : matDlog A i * j = j * matDlog B i := by
  have hv := congrArg matValue h
  have hd := congrArg (fun X => matDeriv X i) h
  simp only [matValue_const_mul, matValue_mul_const, matDeriv_const_mul, matDeriv_mul_const] at hv hd
  have hA' := (isUnit_det_iff A).1 hA
  have hB' := (isUnit_det_iff B).1 hB
  have e : j = matValue A * P * (matValue B)⁻¹ := by
    rw [hv, Matrix.mul_nonsing_inv_cancel_right _ _ hB']
  rw [matDlog, matDlog, ← Matrix.mul_assoc, ← hd]
  conv_lhs => rw [e, Matrix.mul_assoc (matDeriv A i), Matrix.mul_assoc (matValue A),
    Matrix.nonsing_inv_mul_cancel_left _ _ hA', ← Matrix.mul_assoc]

/-- A constant column of a frame is killed by the logarithmic derivative. -/
lemma matDlog_mul_const_col {e : Matrix ι (Fin 1) ℂ} (hA : IsUnit A.det)
    (h : A * const e = const x) (i : Fin 2) : matDlog A i * x = 0 := by
  have hv := congrArg matValue h
  have hd := congrArg (fun X => matDeriv X i) h
  simp only [matValue_mul_const, matValue_const, matDeriv_mul_const, matDeriv_const] at hv hd
  rw [matDlog, ← hv, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ ((isUnit_det_iff A).1 hA), hd]

/-- The scalar of a frame on the quotient by a constant hyperplane. -/
lemma mul_matDlog_mul_of_row {e : Matrix (Fin 1) ι ℂ} {s : Jet} (hA : IsUnit A.det)
    (hs : s.fst ≠ 0) (h : const ρ * A = s • const e) (i : Fin 2) :
    ρ * matDlog A i * x = dlog s i • (ρ * x) := by
  have hv := congrArg matValue h
  have hd := congrArg (fun X => matDeriv X i) h
  simp only [matValue_const_mul, matDeriv_const_mul] at hv hd
  have e1 : matValue (s • const e) = s.fst • e := by
    ext a b
    simp [matValue, const]
  have e2 : matDeriv (s • const e) i = s.snd i • e := by
    ext a b
    simp [matDeriv, const, mul_comm]
  rw [e1] at hv
  rw [e2] at hd
  have he : e = s.fst⁻¹ • (ρ * matValue A) := by rw [hv, inv_smul_smul₀ hs]
  rw [matDlog, ← Matrix.mul_assoc, hd, he, smul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_nonsing_inv_cancel_right _ _ ((isUnit_det_iff A).1 hA), dlog, div_eq_mul_inv]

variable (hπj : π * j = 1) (hπx : π * x = 0) (hρj : ρ * j = 0) (h1 : j * π + x * ρ = 1)

include h1 hπj hπx in
lemma trace_mul_of_line {a b : Matrix ι ι ℂ} {a' b' : Matrix κ κ ℂ} (ha : π * a = a' * π)
    (hb : π * b = b' * π) (h0 : a * x = 0) :
    (a * b).trace = (a' * b').trace ∧ (b * a).trace = (b' * a').trace := by
  have hbx : b * x = x * (ρ * b * x) := by
    conv_lhs => rw [← Matrix.one_mul (b * x), ← h1, Matrix.add_mul]
    rw [Matrix.mul_assoc j, ← Matrix.mul_assoc π b x, hb, Matrix.mul_assoc b', hπx]
    simp [Matrix.mul_assoc]
  have key : (a * b).trace = (a' * b').trace := by
    conv_lhs => rw [← Matrix.mul_one (a * b), ← h1, Matrix.mul_add, trace_add]
    rw [← Matrix.mul_assoc, trace_mul_comm (a * b * j) π, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ha, Matrix.mul_assoc a' π, hb, Matrix.mul_assoc a', Matrix.mul_assoc b', hπj, Matrix.mul_one,
      ← Matrix.mul_assoc (a * b) x, Matrix.mul_assoc a b x, hbx, ← Matrix.mul_assoc a, h0]
    simp
  exact ⟨key, by rw [trace_mul_comm b, key, trace_mul_comm a']⟩

include h1 hπj hρj in
lemma trace_mul_of_hyperplane {a b : Matrix ι ι ℂ} {a' b' : Matrix κ κ ℂ}
    (ha : a * j = j * a') (hb : b * j = j * b') :
    (a * b).trace = (a' * b').trace + (ρ * a * x) 0 0 * (ρ * b * x) 0 0 := by
  have hρa : ρ * a = ρ * a * x * ρ := by
    conv_lhs => rw [← Matrix.mul_one (ρ * a), ← h1, Matrix.mul_add]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc ρ a j, ha, ← Matrix.mul_assoc ρ j, hρj]
    simp [Matrix.mul_assoc]
  conv_lhs => rw [← Matrix.mul_one (a * b), ← h1, Matrix.mul_add, trace_add]
  congr 1
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc a b j, hb, ← Matrix.mul_assoc a, ha,
      trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hπj, Matrix.one_mul]
  · rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hρa,
      trace_fin_one, Matrix.mul_assoc (ρ * a * x) ρ b, Matrix.mul_assoc (ρ * a * x) (ρ * b) x,
      Matrix.mul_apply, Fin.sum_univ_one, ← hρa]

include h1 hπj hπx in
/-- Frames containing the line, the first fixing it. -/
theorem traceWedge_eq_of_line {P P' : Matrix κ ι ℂ} {e : Matrix ι (Fin 1) ℂ}
    (hA : IsUnit A.det) (hA' : IsUnit A'.det) (hB : IsUnit B.det) (hB' : IsUnit B'.det)
    (h : const π * A = B * const P) (h' : const π * A' = B' * const P')
    (h0 : A * const e = const x) :
    traceWedge A A' = traceWedge B B' ∧ traceWedge A' A = traceWedge B' B := by
  have h' := fun i k => trace_mul_of_line hπj hπx h1 (mul_matDlog_eq hA hB h i)
    (mul_matDlog_eq hA' hB' h' k) (matDlog_mul_const_col hA h0 i)
  simp only [traceWedge, (h' 0 1).1, (h' 1 0).1, (h' 0 1).2, (h' 1 0).2, and_self]

include h1 hπj hρj in
/-- Frames beginning with the hyperplane, with the same scalar. -/
theorem traceWedge_eq_of_hyperplane {P P' : Matrix ι κ ℂ} {e e' : Matrix (Fin 1) ι ℂ} {s : Jet}
    (hA : IsUnit A.det) (hA' : IsUnit A'.det) (hB : IsUnit B.det) (hB' : IsUnit B'.det)
    (hs : s.fst ≠ 0) (h : A * const P = const j * B) (h' : A' * const P' = const j * B')
    (hr : const ρ * A = s • const e) (hr' : const ρ * A' = s • const e') :
    traceWedge A A' = traceWedge B B' := by
  simp only [traceWedge, trace_mul_of_hyperplane hπj hρj h1 (matDlog_mul_eq hA hB h _)
    (matDlog_mul_eq hA' hB' h' _), mul_matDlog_mul_of_row hA hs hr,
    mul_matDlog_mul_of_row hA' hs hr']
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

end Ptolemy.Jet
