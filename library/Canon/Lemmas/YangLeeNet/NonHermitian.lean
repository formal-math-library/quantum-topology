import Canon.Lemmas.YangLeeNet.Symmetry
import Canon.Lemmas.YangLeeNet.Torus
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The loops of a honeycomb torus are not Hermitian for the Yang-Lee parameter

For a complex parameter with `conj s = -s`, as `s = i / √φ` is, every loop has two admissible
labellings between which its entries in both directions are `s⁻³`, which is not real, and
between which every other loop has the entry zero.

* `entry`: the matrix entries of the loop of a face.
* `exists_entry_eq`: the labellings, all `τ` and all `τ` except three alternate sides of the
  face.
* `entryMatrix`, `not_isHermitian_entryMatrix`, `not_isHermitian_sum_entryMatrix`: neither the
  matrix of a loop nor that of their sum on the admissible labellings is Hermitian.
-/

namespace YangLeeNet

namespace Hexagon

variable {E : Type*} (h : Hexagon E) {K : Type*} [CommRing K] (p : Param K)

open scoped Classical in
/-- The value of a loop on the function that is `1` at `d` and `0` elsewhere: the weight when `d`
is a relabelling of the sides, and zero otherwise. -/
theorem loop_indicator (c d : E → Bool) :
    h.loop p (fun e => if e = d then 1 else 0) c =
      if h.relabel c (d ∘ h.side) = d then h.weightAt p c (d ∘ h.side) else 0 := by
  rw [loop_apply, Finset.sum_eq_single (d ∘ h.side)]
  · simp
  · intro x _ hx
    rw [if_neg, mul_zero]
    intro hd
    exact hx (funext fun i => by rw [Function.comp_apply, ← hd, h.relabel_side])
  · simp

end Hexagon

variable {a b : ℕ}

/-- In `ZMod n` with `n ≠ 1` the unit is not zero. -/
theorem zmod_one_ne_zero {n : ℕ} (hn : n ≠ 1) : (1 : ZMod n) ≠ 0 := fun h =>
  hn (Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff 1 n).1 (by simpa using h)))

/-- All edges labelled `τ`, except three alternate sides of the face `f`. -/
def alternate (f : ZMod a × ZMod b) (e : TorusEdge a b) : Bool :=
  !(decide (e = faceSide f 0) || decide (e = faceSide f 2) || decide (e = faceSide f 4))

/-- The labelling of all edges by `τ` is admissible. -/
theorem isAdmissible_true : IsAdmissible (fun _ : TorusEdge a b => true) :=
  fun _ _ => ⟨rfl, rfl⟩

/-- All `τ` but three alternate sides of a face is admissible. -/
theorem isAdmissible_alternate (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b) :
    IsAdmissible (alternate f) := by
  obtain ⟨i, j⟩ := f
  have hi := zmod_one_ne_zero ha
  have hj := zmod_one_ne_zero hb
  intro i' j'
  simp only [alternate, faceSide, admissible, Matrix.cons_val_zero,
    Prod.mk.injEq, Fin.reduceEq, false_and, decide_false, Bool.or_false, Bool.false_or, true_and,
    Matrix.cons_val_two, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, sub_eq_add_neg,
    add_left_inj]
  constructor
  · by_cases h0 : i' = i
    · subst h0
      simp [hi]
    · by_cases h2 : j' = j
      · subst h2
        simp [hj, h0]
      · simp [h0, h2]
  · by_cases h0 : i' = i
    · subst h0
      by_cases h2 : j' = j
      · subst h2
        simp [hi, hj, eq_comm (a := j')]
      · simp [hi, h2]
    · simp [h0]

variable {K : Type*} [CommRing K] (p : Param K)

open scoped Classical in
/-- The matrix entry of the loop of the face `g` from the labelling `c` to `c'`. -/
noncomputable def entry (ha : a ≠ 1) (hb : b ≠ 1) (g : ZMod a × ZMod b)
    (c c' : TorusEdge a b → Bool) : K :=
  (face ha hb g).loop p (fun e => if e = c' then 1 else 0) c

/-- A face whose sides include three alternate sides of `f` is `f`. -/
theorem eq_of_sides (hb : b ≠ 1) {f g : ZMod a × ZMod b} {x y z : Fin 6}
    (hx : faceSide g x = faceSide f 0) (hy : faceSide g y = faceSide f 2)
    (hz : faceSide g z = faceSide f 4) : g = f := by
  obtain ⟨i, j⟩ := f
  obtain ⟨i', j'⟩ := g
  have hj := zmod_one_ne_zero hb
  fin_cases x <;> simp [faceSide, Prod.ext_iff] at hx <;>
    fin_cases y <;> simp [faceSide, Prod.ext_iff] at hy <;>
    fin_cases z <;> simp [faceSide, Prod.ext_iff] at hz <;> grind

/-- Between all `τ` and all `τ` but three alternate sides of `f`, the loop of `f` has the entry
`s⁻³` in both directions and every other loop has the entry zero. -/
theorem exists_entry_eq (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b) :
    ∃ c c', IsAdmissible c ∧ IsAdmissible c' ∧ c ≠ c' ∧
      entry p ha hb f c c' = p.sInv ^ 3 ∧ entry p ha hb f c' c = p.sInv ^ 3 ∧
      ∀ g, g ≠ f → entry p ha hb g c c' = 0 ∧ entry p ha hb g c' c = 0 := by
  classical
  have hside : ∀ i, alternate f ((face ha hb f).side i) =
      ![false, true, false, true, false, true] i := by
    intro i
    have h1 : ∀ x y, faceSide f x = faceSide f y ↔ x = y := fun x y =>
      (faceSide_injective ha hb f).eq_iff
    fin_cases i <;> simp [face, alternate, h1]
  have hleg : ∀ i, alternate f ((face ha hb f).leg i) = true := by
    intro i
    simp [face, alternate, faceLeg_ne_faceSide ha hb f]
  have hout : ∀ e, (∀ i, (face ha hb f).side i ≠ e) → alternate f e = true := fun e he => by
    have he' : ∀ i, ¬ e = faceSide f i := fun i h => he i h.symm
    simp [alternate, he']
  have hw : weight p (fun _ => true) (fun _ => true) ![false, true, false, true, false, true] =
      p.sInv ^ 3 := by
    simp [weight, Fin.prod_univ_six, corner, admissible, block]
    ring
  refine ⟨fun _ => true, alternate f, isAdmissible_true, isAdmissible_alternate ha hb f,
    fun h => ?_, ?_, ?_, fun g hg => ?_⟩
  · have := congrFun h ((face ha hb f).side 0)
    rw [hside] at this
    simp at this
  · rw [entry, Hexagon.loop_indicator, if_pos]
    · rw [Hexagon.weightAt, show alternate f ∘ (face ha hb f).side = _ from funext hside]
      exact hw
    · funext e
      by_cases he : ∃ i, (face ha hb f).side i = e
      · obtain ⟨i, rfl⟩ := he
        simp
      · push Not at he
        rw [(face ha hb f).relabel_of_forall_ne _ _ he, hout e he]
  · rw [entry, Hexagon.loop_indicator, if_pos]
    · rw [Hexagon.weightAt, show alternate f ∘ (face ha hb f).side = _ from funext hside,
        show alternate f ∘ (face ha hb f).leg = _ from funext hleg, weight_comm]
      exact hw
    · funext e
      by_cases he : ∃ i, (face ha hb f).side i = e
      · obtain ⟨i, rfl⟩ := he
        simp
      · push Not at he
        rw [(face ha hb f).relabel_of_forall_ne _ _ he, hout e he]
  · have key : ∀ c d : TorusEdge a b → Bool, (∀ i, i = 0 ∨ i = 2 ∨ i = 4 →
        c (faceSide f i) ≠ d (faceSide f i)) → entry p ha hb g c d = 0 := by
      intro c d hne
      rw [entry, Hexagon.loop_indicator, if_neg]
      intro hd
      have hmem : ∀ i, i = 0 ∨ i = 2 ∨ i = 4 → ∃ x, faceSide g x = faceSide f i := by
        intro i hi
        by_contra hx
        push Not at hx
        apply hne i hi
        conv_rhs => rw [← hd]
        exact ((face ha hb g).relabel_of_forall_ne _ _ hx).symm
      obtain ⟨x, hx⟩ := hmem 0 (Or.inl rfl)
      obtain ⟨y, hy⟩ := hmem 2 (Or.inr (Or.inl rfl))
      obtain ⟨z, hz⟩ := hmem 4 (Or.inr (Or.inr rfl))
      exact hg (eq_of_sides hb hx hy hz)
    have hf : ∀ i : Fin 6, i = 0 ∨ i = 2 ∨ i = 4 → alternate f (faceSide f i) = false := by
      intro i hi
      refine (hside i).trans ?_
      rcases hi with rfl | rfl | rfl <;> rfl
    exact ⟨key _ _ fun i hi => by simp [hf i hi], key _ _ fun i hi => by simp [hf i hi]⟩

/-- The matrix of the loop of a face on the admissible labellings. -/
noncomputable def entryMatrix (ha : a ≠ 1) (hb : b ≠ 1) (g : ZMod a × ZMod b) :
    Matrix {c : TorusEdge a b → Bool // IsAdmissible c}
      {c : TorusEdge a b → Bool // IsAdmissible c} K :=
  Matrix.of fun c c' => entry p ha hb g c.1 c'.1

section Complex

variable (q : Param ℂ) (hs : (starRingEnd ℂ) q.s = -q.s)

include hs in
/-- The cube of the inverse of an imaginary `s` is not real. -/
theorem conj_sInv_pow_three : (starRingEnd ℂ) (q.sInv ^ 3) ≠ q.sInv ^ 3 := by
  have h : (starRingEnd ℂ) (q.sInv ^ 3) = -(q.sInv ^ 3) := by
    simp only [Param.sInv, map_pow, map_sub, hs]
    ring
  rw [h, ne_eq, CharZero.neg_eq_self_iff]
  exact pow_ne_zero 3 fun h0 => by simpa [h0] using q.s_mul_sInv

include hs in
/-- The matrix of a loop on the admissible labellings is not Hermitian. -/
theorem not_isHermitian_entryMatrix (ha : a ≠ 1) (hb : b ≠ 1) (f : ZMod a × ZMod b) :
    ¬ (entryMatrix q ha hb f).IsHermitian := by
  obtain ⟨c, c', hc, hc', -, h1, h2, -⟩ := exists_entry_eq q ha hb f
  intro h
  refine conj_sInv_pow_three q hs ?_
  have := h.apply ⟨c, hc⟩ ⟨c', hc'⟩
  simp only [entryMatrix, Matrix.of_apply, h1, h2] at this
  exact this

include hs in
/-- The matrix of the sum of all loops on the admissible labellings is not Hermitian. -/
theorem not_isHermitian_sum_entryMatrix [NeZero a] [NeZero b] (ha : a ≠ 1) (hb : b ≠ 1) :
    ¬ (∑ g, entryMatrix q ha hb g).IsHermitian := by
  obtain ⟨c, c', hc, hc', -, h1, h2, h3⟩ := exists_entry_eq q ha hb 0
  intro h
  refine conj_sInv_pow_three q hs ?_
  have := h.apply ⟨c, hc⟩ ⟨c', hc'⟩
  simp only [Matrix.sum_apply, entryMatrix, Matrix.of_apply] at this
  rw [Finset.sum_eq_single 0 (fun g _ hg => (h3 g hg).2) (by simp),
    Finset.sum_eq_single 0 (fun g _ hg => (h3 g hg).1) (by simp), h1, h2] at this
  exact this

end Complex

end YangLeeNet
