import Canon.Lemmas.VonNeumann.TracialGNS

/-!
# Approximation of cut-down matrices over the algebra of a tracial datum

Let `D` be the data of a Gelfand–Naimark–Segal construction of a tracial state and `B` a
`*`-subalgebra of its algebra. A rectangular matrix `T` of operators of the von Neumann algebra
of `B` that is cut down by matrices `p'`, `p` over `B`, in the sense `p' T p = T`, is a limit at
the trace vector of cut-down matrices `p' v p` with `v` over `B`: every entry of `T` is
approximated at the trace vector by an element of `B`, and the two cut-downs lose only a constant
that depends on `p'` and `p`.

## Main statements

* `TracialData.exists_matrix_approx`: the approximation of `T` by the matrices `p' v p`.
-/

open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace TracialData

universe u

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable {D : TracialData H₀}

variable {J J' : Type} [Fintype J] [Fintype J']

/-- The representation, entry by entry, of a product of three matrices over the algebra. -/
private theorem rep_mul_mul_apply (p' : Matrix J' J' D.alg) (v : Matrix J' J D.alg)
    (p : Matrix J J D.alg) (j : J') (k : J) :
    D.rep ((p' * v * p) j k) = (p'.map D.rep * v.map D.rep * p.map D.rep) j k := by
  simp only [Matrix.mul_apply, Matrix.map_apply, rep_sum, rep_mul, Finset.sum_mul]

/-- An entry of a cut-down matrix of operators, applied at the trace vector, is bounded by the
sizes of the entries of the middle factor at the trace vector. -/
private theorem norm_mul_mul_apply_Ω_le (p' : Matrix J' J' D.alg) (p : Matrix J J D.alg)
    {S : Matrix J' J (D.Space →L[ℂ] D.Space)} (hS : ∀ j k, S j k ∈ D.vnAlg) {δ : ℝ}
    (hδ : ∀ j k, ‖S j k D.Ω‖ ≤ δ) (j : J') (k : J) :
    ‖(p'.map D.rep * S * p.map D.rep) j k D.Ω‖ ≤
      (∑ b, ∑ a, ‖D.rep (p' j a)‖ * ‖D.rep (p b k)‖) * δ := by
  have h1 : (p'.map D.rep * S * p.map D.rep) j k D.Ω
      = ∑ b, ∑ a, D.rep (p' j a) ((S a b * D.rep (p b k)) D.Ω) := by
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, sum_apply, mul_assoc,
      mul_apply_eq_comp]
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  calc ‖D.rep (p' j a) ((S a b * D.rep (p b k)) D.Ω)‖
      ≤ ‖D.rep (p' j a)‖ * ‖(S a b * D.rep (p b k)) D.Ω‖ := (D.rep (p' j a)).le_opNorm _
    _ ≤ ‖D.rep (p' j a)‖ * (‖D.rep (p b k)‖ * ‖S a b D.Ω‖) :=
        mul_le_mul_of_nonneg_left (D.norm_mul_apply_Ω_le (hS a b) (D.rep_mem_vnAlg _))
          (norm_nonneg _)
    _ ≤ ‖D.rep (p' j a)‖ * (‖D.rep (p b k)‖ * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hδ a b) (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖D.rep (p' j a)‖ * ‖D.rep (p b k)‖ * δ := (mul_assoc _ _ _).symm

/-- **Approximation of cut-down matrices.** Let `T` be a rectangular matrix of operators of the
von Neumann algebra of a `*`-subalgebra `B` with `p' T p = T`, for square matrices `p'`, `p` over
`B`. Then `T` is a limit at the trace vector of matrices `p' v p` with `v` over `B`. -/
theorem exists_matrix_approx (B : StarSubalgebra ℂ D.alg)
    {T : Matrix J' J (D.Space →L[ℂ] D.Space)} (hT : ∀ j k, T j k ∈ D.subAlg B)
    (p' : Matrix J' J' D.alg) (p : Matrix J J D.alg) (_hp' : ∀ j k, p' j k ∈ B)
    (_hp : ∀ j k, p j k ∈ B) (hTp : p'.map D.rep * T * p.map D.rep = T) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Matrix J' J D.alg, (∀ j k, v j k ∈ B) ∧
      ∀ j k, ‖T j k D.Ω - D.vec ((p' * v * p) j k)‖ < ε := by
  set C : ℝ := ∑ j, ∑ k, ∑ b, ∑ a, ‖D.rep (p' j a)‖ * ‖D.rep (p b k)‖
  have hterm : ∀ (j : J') (k : J), 0 ≤ ∑ b, ∑ a, ‖D.rep (p' j a)‖ * ‖D.rep (p b k)‖ :=
    fun j k => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hterm j k
  have hle : ∀ (j : J') (k : J), ∑ b, ∑ a, ‖D.rep (p' j a)‖ * ‖D.rep (p b k)‖ ≤ C := by
    intro j k
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ k, ∑ b, ∑ a,
      ‖D.rep (p' j a)‖ * ‖D.rep (p b k)‖) (fun j _ => Finset.sum_nonneg fun k _ => hterm j k)
      (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun k => ∑ b, ∑ a, ‖D.rep (p' j a)‖ * ‖D.rep (p b k)‖)
      (fun k _ => hterm j k) (Finset.mem_univ k)
  have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
  choose v hvB hv using fun (j : J') (k : J) => exists_mem_norm_apply_Ω_sub_lt (hT j k) hδ
  refine ⟨Matrix.of v, fun j k => hvB j k, fun j k => ?_⟩
  have hS : ∀ a b, (T - (Matrix.of v).map D.rep) a b ∈ D.vnAlg := fun a b =>
    sub_mem (subAlg_le_vnAlg B (hT a b)) (D.rep_mem_vnAlg _)
  have hSδ : ∀ a b, ‖(T - (Matrix.of v).map D.rep) a b D.Ω‖ ≤ ε / (C + 1) := by
    intro a b
    have h := (hv a b).le
    rwa [← rep_Ω, ← sub_apply] at h
  have hkey : T j k D.Ω - D.vec ((p' * Matrix.of v * p) j k)
      = (p'.map D.rep * (T - (Matrix.of v).map D.rep) * p.map D.rep) j k D.Ω := by
    rw [← rep_Ω, rep_mul_mul_apply, Matrix.mul_sub, Matrix.sub_mul, hTp, Matrix.sub_apply,
      sub_apply]
  rw [hkey]
  calc ‖(p'.map D.rep * (T - (Matrix.of v).map D.rep) * p.map D.rep) j k D.Ω‖
      ≤ (∑ b, ∑ a, ‖D.rep (p' j a)‖ * ‖D.rep (p b k)‖) * (ε / (C + 1)) :=
        norm_mul_mul_apply_Ω_le p' p hS hSδ j k
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_right (hle j k) hδ.le
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

end TracialData
