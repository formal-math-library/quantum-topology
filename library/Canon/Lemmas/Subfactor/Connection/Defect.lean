import Canon.Lemmas.Subfactor.Connection.Field
import Canon.Lemmas.Subfactor.Connection.Step

/-!
# The two-cell defect of a pair of fields

For two biunitary connections `γ`, `γ'` from `K` to `L`, a matrix `c` on the pairs of vertical
edges gives the matrix `Subfactor.Connection.cutField γ γ' n c` on the pairs of a path of `K` of
length `n` and a vertical edge: `c` between the vertical edges out of the end of one path.  The
matrix `Subfactor.Connection.fieldMat` of the field is the conjugate of the cut field by the
transfer matrices.  Two steps up, the difference between the cut field of `c` and the cut field
of a second matrix `c₂` at the level `n + 2` depends only on the last two steps of the two paths
and on the two vertical edges: it is the two-cell defect `Subfactor.Connection.defect`.

## Main definitions

* `Subfactor.Connection.cutField`.
* `Subfactor.Connection.defect`.

## Main results

* `Subfactor.Connection.fieldMat_eq`.
* `Subfactor.Connection.endSupp_mul_cutField_mul_endSupp`.
* `Subfactor.Connection.stepMat_stepMat_cutField_sub`.
-/

open Matrix
open scoped ComplexConjugate Kronecker

namespace Subfactor

namespace Connection

variable {K L : StringGraph}

/-- The field of a matrix `c` on the pairs of vertical edges, cut down to the edges out of the end
of the path: `endSupp' (1 ⊗ c) endSupp`. -/
def cutField (γ γ' : Connection K L) (n : ℕ) (c : Matrix γ'.E γ.E ℂ) :
    Matrix (K.Path n × γ'.E) (K.Path n × γ.E) ℂ :=
  Matrix.of fun p p' =>
    if p.1 = p'.1 ∧ γ'.s p.2 = p.1.last ∧ γ.s p'.2 = p.1.last then c p.2 p'.2 else 0

variable {γ γ' : Connection K L} {n : ℕ}

/-- The entries of the cut field: `c p.2 p'.2` when the two paths agree and both vertical edges
start at the end of the path, and `0` otherwise. -/
theorem cutField_apply (c : Matrix γ'.E γ.E ℂ) (p : K.Path n × γ'.E) (p' : K.Path n × γ.E) :
    cutField γ γ' n c p p' =
      if p.1 = p'.1 ∧ γ'.s p.2 = p.1.last ∧ γ.s p'.2 = p.1.last then c p.2 p'.2 else 0 :=
  rfl

/-- The cut field is the amplification `1 ⊗ c` between the two projections onto the vertical
edges out of the ends of the paths. -/
theorem cutField_eq (c : Matrix γ'.E γ.E ℂ) :
    cutField γ γ' n c =
      γ'.endSupp n * ((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) * γ.endSupp n := by
  ext p p'
  rw [endSupp, endSupp, Matrix.mul_diagonal, Matrix.diagonal_mul, kronecker_apply,
    Matrix.one_apply, cutField_apply]
  by_cases h1 : p.1 = p'.1
  · have hl : p.1.last = p'.1.last := congrArg StringGraph.Path.last h1
    by_cases h2 : γ'.s p.2 = p.1.last
    · by_cases h3 : γ.s p'.2 = p.1.last
      · rw [if_pos ⟨h1, h2, h3⟩, if_pos h1, if_pos h2, if_pos (h3.trans hl), one_mul, one_mul,
          mul_one]
      · have hA : ¬ (p.1 = p'.1 ∧ γ'.s p.2 = p.1.last ∧ γ.s p'.2 = p.1.last) := fun h => h3 h.2.2
        have hB : ¬ γ.s p'.2 = p'.1.last := fun h => h3 (h.trans hl.symm)
        rw [if_neg hA, if_neg hB, mul_zero]
    · have hA : ¬ (p.1 = p'.1 ∧ γ'.s p.2 = p.1.last ∧ γ.s p'.2 = p.1.last) := fun h => h2 h.2.1
      rw [if_neg hA, if_neg h2, zero_mul, zero_mul]
  · have hA : ¬ (p.1 = p'.1 ∧ γ'.s p.2 = p.1.last ∧ γ.s p'.2 = p.1.last) := fun h => h1 h.1
    rw [if_neg hA, if_neg h1, zero_mul, mul_zero, zero_mul]

/-- The field of `c` at the level `n` is its cut field, carried through the amplifications of the
two connections. -/
theorem fieldMat_eq (c : Matrix γ'.E γ.E ℂ) :
    fieldMat γ γ' n c = γ'.ampMat n * cutField γ γ' n c * (γ.ampMat n)ᴴ := by
  rw [cutField_eq, fieldMat]
  calc γ'.ampMat n * ((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) * (γ.ampMat n)ᴴ
      = γ'.ampMat n * γ'.endSupp n * ((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) *
          (γ.endSupp n * (γ.ampMat n)ᴴ) := by
        rw [ampMat_mul_endSupp, endSupp_mul_conjTranspose_ampMat]
    _ = γ'.ampMat n * (γ'.endSupp n * ((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) *
          γ.endSupp n) * (γ.ampMat n)ᴴ := by
        simp only [Matrix.mul_assoc]

/-- The cut field is supported on the vertical edges out of the ends of the paths: the two
projections onto these edges fix it. -/
theorem endSupp_mul_cutField_mul_endSupp (c : Matrix γ'.E γ.E ℂ) :
    γ'.endSupp n * cutField γ γ' n c * γ.endSupp n = cutField γ γ' n c := by
  ext p p'
  rw [endSupp, endSupp, Matrix.mul_diagonal, Matrix.diagonal_mul, cutField_apply]
  by_cases h : p.1 = p'.1 ∧ γ'.s p.2 = p.1.last ∧ γ.s p'.2 = p.1.last
  · rw [if_pos h, if_pos h.2.1, if_pos (h.2.2.trans (congrArg StringGraph.Path.last h.1)),
      one_mul, mul_one]
  · rw [if_neg h, mul_zero, zero_mul]

/-- The two-cell defect of a pair of fields: the entries of
`step (step (cut c)) - cut c₂` at the level `n + 2` depend only on the last two steps of the two
paths of `K` (which start at the same vertex `v`) and on the two vertical edges. -/
noncomputable def defect (γ γ' : Connection K L) (c c₂ : Matrix γ'.E γ.E ℂ)
    (v u w u' w' : K.V) (f : γ'.E) (e : γ.E) : ℂ :=
  (if γ'.s f = w ∧ γ.s e = w' ∧ γ'.t f = γ.t e then
    ∑ f₂, ∑ e₂, conj (γ'.W f₂ f) *
      (if γ'.s f₂ = u ∧ γ.s e₂ = u' ∧ γ'.t f₂ = γ.t e₂ then
        ∑ f₁, ∑ e₁, conj (γ'.W f₁ f₂) *
          (if γ'.s f₁ = v ∧ γ.s e₁ = v then c f₁ e₁ else 0) * γ.W e₁ e₂ else 0) * γ.W e₂ e
    else 0) -
  (if u = u' ∧ w = w' ∧ γ'.s f = w ∧ γ.s e = w then c₂ f e else 0)

/-- One step up, the cut field of `c` between two paths with the same first `n` steps. -/
theorem stepMat_cutField_apply (c : Matrix γ'.E γ.E ℂ) (p : K.Path (n + 1) × γ'.E)
    (p' : K.Path (n + 1) × γ.E) :
    stepMat (cutField γ γ' n c) p p' =
      if p.1.init = p'.1.init then
        (if γ'.s p.2 = p.1.last ∧ γ.s p'.2 = p'.1.last ∧ γ'.t p.2 = γ.t p'.2 then
          ∑ f₁, ∑ e₁, conj (γ'.W f₁ p.2) *
            (if γ'.s f₁ = p.1.init.last ∧ γ.s e₁ = p.1.init.last then c f₁ e₁ else 0) *
              γ.W e₁ p'.2
        else 0)
      else 0 := by
  rw [stepMat_apply]
  by_cases h0 : p.1.init = p'.1.init
  · rw [if_pos h0]
    refine if_congr Iff.rfl ?_ rfl
    refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun e₁ _ => ?_
    rw [cutField_apply]
    have h : (if p.1.init = p'.1.init ∧ γ'.s f₁ = p.1.init.last ∧ γ.s e₁ = p.1.init.last then
        c f₁ e₁ else 0) =
        if γ'.s f₁ = p.1.init.last ∧ γ.s e₁ = p.1.init.last then c f₁ e₁ else 0 :=
      if_congr ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩ rfl rfl
    exact congrArg (fun z => conj (γ'.W f₁ p.2) * z * γ.W e₁ p'.2) h
  · rw [if_neg h0]
    by_cases hc : γ'.s p.2 = p.1.last ∧ γ.s p'.2 = p'.1.last ∧ γ'.t p.2 = γ.t p'.2
    · rw [if_pos hc]
      refine Finset.sum_eq_zero fun f₁ _ => Finset.sum_eq_zero fun e₁ _ => ?_
      have hA : ¬ (p.1.init = p'.1.init ∧ γ'.s f₁ = p.1.init.last ∧ γ.s e₁ = p.1.init.last) :=
        fun h => h0 h.1
      rw [cutField_apply]
      exact (congrArg (fun z => conj (γ'.W f₁ p.2) * z * γ.W e₁ p'.2) (if_neg hA)).trans
        (by rw [mul_zero, zero_mul])
    · rw [if_neg hc]

/-- Two steps up, the cut field of `c` minus the cut field of `c₂` at the level `n + 2` is the
two-cell defect, between two paths with the same first `n` steps, and zero otherwise. -/
theorem stepMat_stepMat_cutField_sub (c c₂ : Matrix γ'.E γ.E ℂ) (p : K.Path (n + 2) × γ'.E)
    (p' : K.Path (n + 2) × γ.E) :
    (stepMat (stepMat (cutField γ γ' n c)) - cutField γ γ' (n + 2) c₂) p p' =
      if p.1.init.init = p'.1.init.init then
        defect γ γ' c c₂ p.1.init.init.last p.1.init.last p.1.last p'.1.init.last p'.1.last p.2 p'.2
      else 0 := by
  rw [Matrix.sub_apply, stepMat_apply, cutField_apply]
  by_cases h0 : p.1.init.init = p'.1.init.init
  · rw [if_pos h0, defect]
    have hstep : ∀ (f₂ : γ'.E) (e₂ : γ.E),
        stepMat (cutField γ γ' n c) (p.1.init, f₂) (p'.1.init, e₂) =
          if γ'.s f₂ = p.1.init.last ∧ γ.s e₂ = p'.1.init.last ∧ γ'.t f₂ = γ.t e₂ then
            ∑ f₁, ∑ e₁, conj (γ'.W f₁ f₂) *
              (if γ'.s f₁ = p.1.init.init.last ∧ γ.s e₁ = p.1.init.init.last then c f₁ e₁
                else 0) * γ.W e₁ e₂
          else 0 := fun f₂ e₂ =>
      (stepMat_cutField_apply c (p.1.init, f₂) (p'.1.init, e₂)).trans (if_pos h0)
    have hcut : (if p.1 = p'.1 ∧ γ'.s p.2 = p.1.last ∧ γ.s p'.2 = p.1.last then c₂ p.2 p'.2
        else 0) =
        if p.1.init.last = p'.1.init.last ∧ p.1.last = p'.1.last ∧ γ'.s p.2 = p.1.last ∧
          γ.s p'.2 = p.1.last then c₂ p.2 p'.2 else 0 := by
      refine if_congr ⟨fun h => ⟨?_, ?_, h.2.1, h.2.2⟩, fun h => ⟨?_, h.2.2.1, h.2.2.2⟩⟩ rfl rfl
      · rw [h.1]
      · rw [h.1]
      · exact StringGraph.Path.eq_iff_init_last.2
          ⟨StringGraph.Path.eq_iff_init_last.2 ⟨h0, h.1⟩, h.2.1⟩
    rw [hcut]
    simp only [hstep]
  · rw [if_neg h0]
    have h1 : ¬ (p.1 = p'.1 ∧ γ'.s p.2 = p.1.last ∧ γ.s p'.2 = p.1.last) := fun h =>
      h0 (by rw [h.1])
    rw [if_neg h1, sub_zero]
    have hstep : ∀ (f₂ : γ'.E) (e₂ : γ.E),
        stepMat (cutField γ γ' n c) (p.1.init, f₂) (p'.1.init, e₂) = 0 := fun f₂ e₂ =>
      (stepMat_cutField_apply c (p.1.init, f₂) (p'.1.init, e₂)).trans (if_neg h0)
    simp only [hstep, mul_zero, zero_mul, Finset.sum_const_zero, ite_self]

end Connection

end Subfactor
