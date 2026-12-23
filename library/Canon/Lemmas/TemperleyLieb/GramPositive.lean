/-
Positivity of the Gram forms and of the Markov trace form of the Temperley–Lieb algebras at a
real loop value at least two.
-/
import Canon.Lemmas.TemperleyLieb.GramNondegenerate
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positivity at a loop value at least two

For a real `δ ≥ 2` the values `S_n (δ)` of the Chebyshev polynomials are positive, so the block
form of the Gram matrices shows by induction on the number of points that all of them are
positive definite.  Bending all bottom points turns the Markov trace form into the Gram form of
the diagrams without bottom points, so the form `(x, y) ↦ tr (y * flip x)` is positive definite
as well.

* `TemperleyLiebB.one_le_eval_S_and_le_succ`: the values of `S_n` at `δ ≥ 2`;
* `TemperleyLiebB.gram_posDef`: the Gram matrices are positive definite;
* `TemperleyLiebB.gramForm_zero_conj_pos`: the Gram form without bottom points is positive;
* `TemperleyLiebB.markovTrace_compose_flipLin_conj_pos`: the Markov trace form is positive.
-/

namespace TemperleyLiebB

open Polynomial Matrix

/-- At a loop value `x ≥ 2` the values of the Chebyshev polynomials `S_n` are at least `1` and
do not decrease with `n`. -/
theorem one_le_eval_S_and_le_succ {x : ℝ} (hx : 2 ≤ x) : ∀ n : ℕ,
    1 ≤ (Chebyshev.S ℝ (n : ℤ)).eval x ∧
      (Chebyshev.S ℝ (n : ℤ)).eval x ≤ (Chebyshev.S ℝ ((n + 1 : ℕ) : ℤ)).eval x := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, Chebyshev.S_zero, eval_one, zero_add, Nat.cast_one,
      Chebyshev.S_one, eval_X]
    exact ⟨le_rfl, by linarith⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h1.trans h2, ?_⟩
    push_cast at h1 h2 ⊢
    rw [add_assoc (n : ℤ) 1 1, show (n : ℤ) + (1 + 1) = n + 2 by ring, Chebyshev.S_add_two,
      eval_sub, eval_mul, eval_X]
    nlinarith

/-- At a loop value `x ≥ 2` the values of the Chebyshev polynomials `S_n` are positive. -/
theorem eval_S_pos_of_two_le {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    0 < (Chebyshev.S ℝ (n : ℤ)).eval x :=
  lt_of_lt_of_le one_pos (one_le_eval_S_and_le_succ hx n).1

/-- **The Gram matrices are positive definite at a loop value at least two.** -/
theorem gram_posDef {x : ℝ} (hx : 2 ≤ x) : ∀ n t : ℕ, (gram x t n).PosDef := by
  intro n
  induction n with
  | zero =>
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · let _ : Unique (MonicDiagram 0 0) := ⟨⟨MonicDiagram.one 0⟩, MonicDiagram.eq_one⟩
      have h : gram x 0 0 = 1 := by
        ext i j
        rw [Subsingleton.elim i j, Matrix.one_apply_eq]
        have h1 := det_gram_self x 0
        rwa [Matrix.det_unique, Subsingleton.elim default j] at h1
      rw [h]
      exact PosDef.one
    · have := MonicDiagram.isEmpty_of_lt (n := 0) ht
      exact PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i => isEmptyElim i)
        fun v hv => absurd (_root_.funext fun i => isEmptyElim i) hv
  | succ n ih =>
    intro t
    cases t with
    | zero =>
      have h : (δ : ℝ) → gram δ 0 (n + 1) = (δ • gram δ 1 n).submatrix
          (MonicDiagram.splitZero n).symm (MonicDiagram.splitZero n).symm := fun δ => by
        rw [← gram_reindex_splitZero δ n]
        ext i j
        simp
      rw [h x]
      exact ((ih 1).smul (by linarith : (0 : ℝ) < x)).submatrix (Equiv.injective _)
    | succ t =>
      obtain ⟨M, hM⟩ := gram_block_of_ne_zero x t n
        fun j _ => (eval_S_pos_of_two_le hx j).ne'
      have hc : 0 < (Chebyshev.S ℝ ((t + 2 : ℕ) : ℤ)).eval x /
          (Chebyshev.S ℝ ((t + 1 : ℕ) : ℤ)).eval x :=
        div_pos (eval_S_pos_of_two_le hx _) (eval_S_pos_of_two_le hx _)
      have hblock : (fromBlocks (gram x t n) 0 0
          (((Chebyshev.S ℝ ((t + 2 : ℕ) : ℤ)).eval x /
            (Chebyshev.S ℝ ((t + 1 : ℕ) : ℤ)).eval x) • gram x (t + 2) n)).PosDef := by
        have hA := ih t
        have hD := (ih (t + 2)).smul hc
        refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
        · exact IsHermitian.fromBlocks hA.1 (by simp) hD.1
        · rw [fromBlocks_mulVec, ← Sum.elim_comp_inl_inr (star v), sumElim_dotProduct_sumElim]
          simp only [Matrix.zero_mulVec, add_zero, zero_add]
          by_cases h1 : v ∘ Sum.inl = 0
          · have h2 : v ∘ Sum.inr ≠ 0 := fun h2 => hv <| by
              funext i
              rcases i with i | i
              · exact congrFun h1 i
              · exact congrFun h2 i
            exact add_pos_of_nonneg_of_pos
              (hA.posSemidef.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_pos h2)
          · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1)
              (hD.posSemidef.dotProduct_mulVec_nonneg _)
      have hU : IsUnit (fromBlocks 1 M 0 1 :
          Matrix (MonicDiagram t n ⊕ MonicDiagram (t + 2) n)
            (MonicDiagram t n ⊕ MonicDiagram (t + 2) n) ℝ) := by
        rw [Matrix.isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]
        exact isUnit_one
      have key := (IsUnit.posDef_star_left_conjugate_iff hU).1 (by
        rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hM]
        exact hblock)
      have e : gram x (t + 1) (n + 1) =
          (reindex (MonicDiagram.split t n).symm (MonicDiagram.split t n).symm
            (gram x (t + 1) (n + 1))).submatrix
            (MonicDiagram.split t n).symm (MonicDiagram.split t n).symm := by
        ext i j
        simp
      rw [e]
      exact key.submatrix (Equiv.injective _)

/-- The real Gram matrices remain positive definite as complex matrices. -/
theorem gram_ofReal_posDef {x : ℝ} (hx : 2 ≤ x) (t n : ℕ) :
    ∀ v : MonicDiagram t n → ℂ, v ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ ∑ a, ∑ b, star (v a) * gram (x : ℂ) t n a b * v b = (r : ℂ) := by
  intro v hv
  have hG := gram_posDef hx n t
  let p : MonicDiagram t n → ℝ := fun a => (v a).re
  let q : MonicDiagram t n → ℝ := fun a => (v a).im
  refine ⟨star p ⬝ᵥ (gram x t n *ᵥ p) + star q ⬝ᵥ (gram x t n *ᵥ q), ?_, ?_⟩
  · by_cases h1 : p = 0
    · have h2 : q ≠ 0 := fun h2 => hv <| funext fun a =>
        Complex.ext (congrFun h1 a) (congrFun h2 a)
      exact add_pos_of_nonneg_of_pos (hG.posSemidef.dotProduct_mulVec_nonneg _)
        (hG.dotProduct_mulVec_pos h2)
    · exact add_pos_of_pos_of_nonneg (hG.dotProduct_mulVec_pos h1)
        (hG.posSemidef.dotProduct_mulVec_nonneg _)
  · have hmap : ∀ a b, gram (x : ℂ) t n a b = ((gram x t n a b : ℝ) : ℂ) := fun a b => by
      exact (congrFun (congrFun (gram_map Complex.ofRealHom x t n) a) b).symm
    have hsymm : ∀ a b, gram x t n a b = gram x t n b a := fun a b =>
      Diagram.pair_comm x a.1 b.1
    have hswap : ∑ a, ∑ b, p a * gram x t n a b * q b = ∑ a, ∑ b, q a * gram x t n a b * p b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hsymm b a]
      ring
    apply Complex.ext
    · simp only [Complex.re_sum, hmap, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, dotProduct,
        mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.star_apply, star_trivial]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [p, q]
      ring
    · simp only [Complex.im_sum, hmap, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      calc _ = ∑ a, ∑ b, (p a * gram x t n a b * q b - q a * gram x t n a b * p b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp only [p, q]
            ring
        _ = 0 := by simp only [Finset.sum_sub_distrib]; rw [hswap, sub_self]

/-- Conjugation of all coefficients of a combination of diagrams. -/
noncomputable def conjLin {m n : ℕ} (u : Diagram m n →₀ ℂ) : Diagram m n →₀ ℂ :=
  u.mapRange star (star_zero ℂ)

/-- Bending commutes with conjugation of the coefficients. -/
theorem bendLin_conjLin {s n : ℕ} (u : Diagram (s + 1) n →₀ ℂ) :
    bendLin (conjLin u) = conjLin (bendLin u) := by
  simp only [bendLin, conjLin, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_mapRange Diagram.bend u star (star_zero ℂ) star_add

/-- **The Gram form without bottom points is positive definite** at a loop value at least two. -/
theorem gramForm_zero_conj_pos {x : ℝ} (hx : 2 ≤ x) {n : ℕ} (u : Diagram 0 n →₀ ℂ) (hu : u ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ gramForm (x : ℂ) (conjLin u) u = (r : ℂ) := by
  rw [gramForm_eq_sum]
  refine gram_ofReal_posDef hx 0 n (fun a => u a.1) fun h => hu (Finsupp.ext fun d => ?_)
  exact congrFun h ⟨d, fun i => i.elim0⟩

/-- Bending does not change the Markov trace form: the trace of the composite of a bent
combination with a reflected bent combination is that of the composite before bending. -/
theorem markovTrace_compose_bendLin {k : Type*} [CommRing k] (δ : k) {s n : ℕ}
    (v u : Diagram (s + 1) n →₀ k) :
    markovTrace k δ s (compose δ (bendLin v) (flipLin (bendLin u))) =
      markovTrace k δ (s + 1) (compose δ v (flipLin u)) :=
  (congrArg (fun w : Diagram s s →₀ k => markovTrace k δ s w)
    ((compose_bendLin_flipLin_bendLin δ v u).trans (ptrace_apply δ _).symm)).trans
    (markovTrace_ptrace δ _)

/-- The Markov trace on no strands is the coefficient of the empty diagram. -/
theorem markovTrace_zero_eq {k : Type*} [CommRing k] (δ : k) (w : Diagram 0 0 →₀ k) :
    markovTrace k δ 0 w = w (Diagram.id 0) := by
  have hsub : ∀ d : Diagram 0 0, d = Diagram.id 0 := fun d =>
    Subtype.ext (_root_.funext fun z => by rcases z with z | z <;> exact z.elim0)
  have hw : w = Finsupp.single (Diagram.id 0) (w (Diagram.id 0)) :=
    Finsupp.ext fun d => by rw [hsub d, Finsupp.single_eq_same]
  calc markovTrace k δ 0 w = markovTrace k δ 0 (Finsupp.single (Diagram.id 0) (w (Diagram.id 0))) :=
        congrArg (fun z : Diagram 0 0 →₀ k => markovTrace k δ 0 z) hw
    _ = w (Diagram.id 0) * δ ^ (Diagram.id 0).closureLoops := markovTrace_single _ _
    _ = w (Diagram.id 0) := by rw [Diagram.closureLoops_id, pow_zero, mul_one]

/-- **The Markov trace form is positive definite** at a real loop value at least two: for a
combination `u ≠ 0` of diagrams from `m` to `n` points, the trace of `u` followed by the
reflection of its conjugate is a positive number. -/
theorem markovTrace_compose_flipLin_conj_pos {x : ℝ} (hx : 2 ≤ x) : ∀ {m n : ℕ}
    (u : Diagram m n →₀ ℂ), u ≠ 0 →
    ∃ r : ℝ, 0 < r ∧
      markovTrace ℂ (x : ℂ) m (compose (x : ℂ) u (flipLin (conjLin u))) = (r : ℂ) := by
  intro m
  induction m with
  | zero =>
    intro n u hu
    obtain ⟨r, hr, e⟩ := gramForm_zero_conj_pos hx u hu
    exact ⟨r, hr, (markovTrace_zero_eq (x : ℂ) _).trans e⟩
  | succ m ih =>
    intro n u hu
    have hb : bendLin u ≠ 0 := fun h =>
      hu (Finsupp.mapDomain_injective Diagram.bend_injective
        (by simpa [bendLin, Finsupp.lmapDomain_apply] using h))
    obtain ⟨r, hr, e⟩ := ih (bendLin u) hb
    refine ⟨r, hr, (markovTrace_compose_bendLin (x : ℂ) u (conjLin u)).symm.trans (Eq.trans ?_ e)⟩
    exact congrArg (fun z : Diagram m (n + 1) →₀ ℂ =>
      markovTrace ℂ (x : ℂ) m (compose (x : ℂ) (bendLin u) (flipLin z))) (bendLin_conjLin u)

end TemperleyLiebB
