import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Canon.Coxeter.BraidRelation
import Canon.RootSystem.CoxeterMatrix
import Canon.Lemmas.Soergel.Cartan.Dihedral

/-!
# The braid relations between Rouquier complexes of a Cartan datum

For two simple reflections `s`, `t` of a Cartan datum the Rouquier complexes of the two alternating
words of length `m_st` are homotopy equivalent. By induction the complex of the alternating word
of length `L ≤ m_st` is the complex of the balls of radius at most `L`; at `L = m_st` this is
symmetric in `s` and `t`.

* `Soergel.GraphBimodule.planeAltProd`: the alternating products on the plane of the two roots.
* `Soergel.GraphBimodule.altProd_simpleEnd_comm`: the braid relation on the polynomial ring.
* `Soergel.htpyEquiv_rouquierCartan_braid`: the braid relation between Rouquier complexes.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

namespace GraphBimodule

theorem altProd_succ_right {M : Type*} [Monoid M] (p q : M) (j : ℕ) :
    altProd p q (j + 1) = altProd p q j * if Even j then p else q := by
  induction j generalizing p q with
  | zero => simp [altProd_succ]
  | succ j ih =>
    rw [altProd_succ p q (j + 1), ih q p, altProd_succ p q j, mul_assoc]
    congr 1
    by_cases h : Even j <;> simp [h, Nat.even_add_one]

/-- A reflection of a plane with Cartan numbers `a`, `b`: the first for `false`, the second for
`true`, on coordinates in the two roots. -/
def planeReflection (a b : ℤ) : Bool → ℤ × ℤ → ℤ × ℤ
  | false, x => (-x.1 - a * x.2, x.2)
  | true, x => (x.1, -x.2 - b * x.1)

/-- The alternating product of `j` plane reflections, beginning with the one of the given
colour. -/
def planeAltProd (a b : ℤ) : Bool → ℕ → ℤ × ℤ → ℤ × ℤ
  | _, 0, x => x
  | c, j + 1, x => planeReflection a b c (planeAltProd a b (!c) j x)

/-- The vector of the plane fixed by the reflection of the given colour. -/
def planeFixed (a b : ℤ) : Bool → ℤ × ℤ
  | false => (-a, 2)
  | true => (2, -b)

/-- The amount by which the vector tested at radius `l + 1` moves under the first reflection. -/
def planeCoeff (a b : ℤ) (l : ℕ) : ℤ :=
  2 * (planeAltProd a b true l (planeFixed a b (decide (Even l)))).1 +
    a * (planeAltProd a b true l (planeFixed a b (decide (Even l)))).2

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n))
  (i j : Fin n)

/-- The linear form with the given coordinates in the roots of `i` and `j`. -/
def planeForm (x : ℤ × ℤ) : MvPolynomial (Fin n) k :=
  (x.1 : k) • X i + (x.2 : k) • X j

/-- The reflection of `i` for `false`, of `j` for `true`. -/
def pairEnd (c : Bool) : degreeEnd k n :=
  bif c then simpleEnd k C j else simpleEnd k C i

omit [CharZero k] in
theorem planeForm_mem (x : ℤ × ℤ) : (planeForm i j x : MvPolynomial (Fin n) k) ∈ polyPiece k n 2 :=
  add_mem (Submodule.smul_mem _ _ (X_mem_polyPiece k n i))
    (Submodule.smul_mem _ _ (X_mem_polyPiece k n j))

omit [CharZero k] in
theorem pairEnd_planeForm (c : Bool) (x : ℤ × ℤ) :
    (pairEnd C i j c).1 (planeForm i j x : MvPolynomial (Fin n) k) =
      planeForm i j (planeReflection (C.cartan i j) (C.cartan j i) c x) := by
  obtain ⟨u, v⟩ := x
  cases c <;>
    simp only [pairEnd, cond_false, cond_true, simpleEnd, planeForm, planeReflection, map_add,
      map_smul, rootReflection_X, C.cartan_diag, Int.cast_sub, Int.cast_neg,
      Int.cast_mul, Int.cast_ofNat] <;>
    module

omit [CharZero k] in
theorem altProd_planeForm (c : Bool) (l : ℕ) (x : ℤ × ℤ) :
    (altProd (pairEnd C i j c) (pairEnd C i j !c) l).1 (planeForm i j x : MvPolynomial (Fin n) k) =
      planeForm i j (planeAltProd (C.cartan i j) (C.cartan j i) c l x) := by
  induction l generalizing c with
  | zero => rfl
  | succ l ih =>
    have h := ih (!c)
    rw [Bool.not_not] at h
    rw [altProd_succ, mul_apply, h, pairEnd_planeForm]
    rfl

omit [CharZero k] in
theorem planeForm_sub_rootReflection (x : ℤ × ℤ) :
    (planeForm i j x : MvPolynomial (Fin n) k) - rootReflection k (C.rootRealization k) i
        (planeForm i j x) =
      ((2 * x.1 + C.cartan i j * x.2 : ℤ) : k) • X i := by
  obtain ⟨u, v⟩ := x
  simp only [planeForm, map_add, map_smul, rootReflection_X, C.cartan_diag, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat]
  module

/-- The element `α ⊗ 1 + τ` from linear forms `f`, `g` with `w g = w' g = f` and `f` not fixed. -/
theorem exists_twist {f g : MvPolynomial (Fin n) k} (hf : f ∈ polyPiece k n 2)
    (hg : g ∈ polyPiece k n 2) {c : k} (hc : c ≠ 0)
    (hfc : f - rootReflection k (C.rootRealization k) i f = c • X i) {w w' : degreeEnd k n}
        (hw : w.1 g = f)
    (hw' : w'.1 g = f) :
    ∃ τ ∈ fixedTensors (simpleEnd k C i),
      τ ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) 2 ∧
        X i + evalAt w τ = 0 ∧ X i + evalAt w' τ = 0 := by
  have hfix : (simpleEnd k C i).1 (f - (c / 2) • X i) = f - (c / 2) • X i := by
    change rootReflection k (C.rootRealization k) i (f - (c / 2) • X i) = _
    have hσ : rootReflection k (C.rootRealization k) i f = f - c • X i := by rw
        [← hfc, sub_sub_cancel]
    rw [map_sub, map_smul, rootReflection_X_self, hσ]
    module
  refine ⟨(2 / c) • ((f - (c / 2) • X i) ⊗ₜ[k] 1 - 1 ⊗ₜ[k] g),
    Subalgebra.smul_mem _ (sub_mem (tmul_mem_fixedTensors hfix _)
      (tmul_mem_fixedTensors (map_one _) _)) _,
    Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span ⟨2, _, _,
      sub_mem hf (Submodule.smul_mem _ _ (X_mem_polyPiece k n i)), ?_, rfl⟩)
      (Submodule.subset_span ⟨0, _, _, one_mem_polyPiece k n, ?_, rfl⟩)), ?_, ?_⟩
  · rw [sub_self]; exact one_mem_polyPiece k n
  · rwa [sub_zero]
  all_goals
    simp only [map_smul, map_sub, evalAt_tmul, map_one, mul_one, one_mul, hw, hw',
        sub_sub_cancel_left,
      smul_neg, smul_smul]
    rw [show 2 / c * (c / 2) = (1 : k) by field_simp, one_smul, add_neg_cancel]

theorem hasTwists_simpleEnd (L : ℕ)
    (h : ∀ l < L, planeCoeff (C.cartan i j) (C.cartan j i) l ≠ 0) :
    HasTwists C i L (simpleEnd k C j) := by
  intro l hl hlL
  obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  let a := C.cartan i j
  let b := C.cartan j i
  let e := planeFixed a b (decide (Even l))
  let x := planeAltProd a b true l e
  have hw : (altProd (simpleEnd k C j) (simpleEnd k C i) l).1 (planeForm i j e) =
      planeForm i j x :=
    altProd_planeForm C i j true l e
  have hfixed : (pairEnd C i j (decide (Even l))).1 (planeForm i j e : MvPolynomial (Fin n) k) =
      planeForm i j e := by
    rw [pairEnd_planeForm]
    congr 1
    simp only [e, a, b]
    cases decide (Even l) <;> simp [planeFixed, planeReflection] <;> ring
  have hlast : (if Even l then simpleEnd k C j else simpleEnd k C i) =
      pairEnd C i j (decide (Even l)) := by
    by_cases he : Even l <;> simp [he, pairEnd]
  refine exists_twist C i (planeForm_mem i j x) (planeForm_mem i j e)
    (c := ((2 * x.1 + a * x.2 : ℤ) : k)) (Int.cast_ne_zero.mpr (h l (by omega)))
    (planeForm_sub_rootReflection C i j x) hw ?_
  rw [altProd_succ_right, hlast, mul_apply, hfixed, hw]

/-- Two plane alternating products that agree on the two roots are equal on the polynomial ring,
when the plane is non-degenerate. -/
theorem altProd_simpleEnd_comm (m : ℕ) (hdet : C.cartan i j * C.cartan j i ≠ 4)
    (h₁ : planeAltProd (C.cartan i j) (C.cartan j i) false m (1, 0) =
      planeAltProd (C.cartan i j) (C.cartan j i) true m (1, 0))
    (h₂ : planeAltProd (C.cartan i j) (C.cartan j i) false m (0, 1) =
      planeAltProd (C.cartan i j) (C.cartan j i) true m (0, 1)) :
    altProd (simpleEnd k C i) (simpleEnd k C j) m =
      altProd (simpleEnd k C j) (simpleEnd k C i) m := by
  refine Subtype.ext (MvPolynomial.algHom_ext fun l => ?_)
  let a : k := (C.cartan i j : k)
  let b : k := (C.cartan j i : k)
  let p : k := (C.cartan i l : k)
  let q : k := (C.cartan j l : k)
  have hd : 4 - a * b ≠ 0 := by
    simp only [a, b]
    exact_mod_cast sub_ne_zero.mpr hdet.symm
  let u : k := (2 * p - a * q) / (4 - a * b)
  let v : k := (2 * q - b * p) / (4 - a * b)
  have hp : p = 2 * u + a * v := by simp only [u, v]; rw
                                      [mul_div_assoc', mul_div_assoc', ← add_div, eq_div_iff hd];
                                      ring
  have hq : q = b * u + 2 * v := by simp only [u, v]; rw
                                      [mul_div_assoc', mul_div_assoc', ← add_div, eq_div_iff hd];
                                      ring
  let z : MvPolynomial (Fin n) k := X l - u • X i - v • X j
  have hzi : (simpleEnd k C i).1 z = z := by
    simp only [z, simpleEnd, map_sub, map_smul, rootReflection_X, C.cartan_diag,
      Int.cast_ofNat]
    change X l - p • X i - u • (X i - (2 : k) • X i) - v • (X j - a • X i) = X l - u • X i - v • X j
    rw [hp]
    module
  have hzj : (simpleEnd k C j).1 z = z := by
    simp only [z, simpleEnd, map_sub, map_smul, rootReflection_X, C.cartan_diag,
      Int.cast_ofNat]
    change X l - q • X j - u • (X i - b • X j) - v • (X j - (2 : k) • X j) = X l - u • X i - v • X j
    rw [hq]
    module
  have hz : ∀ (p q : degreeEnd k n), p.1 z = z → q.1 z = z → ∀ r, (altProd p q r).1 z = z := by
    intro p q hp hq r
    induction r generalizing p q with
    | zero => rfl
    | succ r ih => rw [altProd_succ, mul_apply, ih q p hq hp, hp]
  have hX : (X l : MvPolynomial (Fin n) k) =
      z + u • planeForm i j (1, 0) + v • planeForm i j (0, 1) := by
    simp only [z, planeForm, Int.cast_one, Int.cast_zero]
    module
  have hi : ∀ y, (altProd (simpleEnd k C i) (simpleEnd k C j) m).1 (planeForm i j y) =
      planeForm i j (planeAltProd (C.cartan i j) (C.cartan j i) false m y) :=
    altProd_planeForm C i j false m
  have hj : ∀ y, (altProd (simpleEnd k C j) (simpleEnd k C i) m).1 (planeForm i j y) =
      planeForm i j (planeAltProd (C.cartan i j) (C.cartan j i) true m y) :=
    altProd_planeForm C i j true m
  rw [hX]
  simp only [map_add, map_smul, hi, hj, hz _ _ hzi hzj, hz _ _ hzj hzi, h₁, h₂]

/-- The finite checks on the plane for a pair of Cartan numbers and a radius. -/
def planeChecks (a b : ℤ) (m : ℕ) : Prop :=
  (∀ l < m - 1, planeCoeff a b l ≠ 0) ∧ (∀ l < m - 1, planeCoeff b a l ≠ 0) ∧
    planeAltProd a b false m (1, 0) = planeAltProd a b true m (1, 0) ∧
    planeAltProd a b false m (0, 1) = planeAltProd a b true m (0, 1)

theorem planeChecks_coxeterMatrix (hij : i ≠ j) (hm : C.coxeterMatrix i j ≠ 0) :
    2 ≤ C.coxeterMatrix i j ∧ C.cartan i j * C.cartan j i ≠ 4 ∧
      planeChecks (C.cartan i j) (C.cartan j i) (C.coxeterMatrix i j) := by
  have ha := C.cartan_nonpos i j hij
  have hb := C.cartan_nonpos j i (Ne.symm hij)
  have hsym := C.symm i j
  have hm' : C.coxeterMatrix i j =
      if C.cartan i j * C.cartan j i = 0 then 2
      else if C.cartan i j * C.cartan j i = 1 then 3
      else if C.cartan i j * C.cartan j i = 2 then 4
      else if C.cartan i j * C.cartan j i = 3 then 6 else 0 :=
    if_neg hij
  have hzero : C.cartan i j = 0 ↔ C.cartan j i = 0 := by
    have := C.d_pos i
    have := C.d_pos j
    constructor <;> intro h <;> rw [h, mul_zero] at hsym
    · exact (mul_eq_zero.mp hsym.symm).resolve_left (by omega)
    · exact (mul_eq_zero.mp hsym).resolve_left (by omega)
  generalize C.cartan i j = a at *
  generalize C.cartan j i = b at *
  generalize C.coxeterMatrix i j = m at *
  have hab : a * b ≤ 3 := by
    by_contra h
    exact hm (by rw [hm']; split_ifs <;> omega)
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain rfl := hzero.mp rfl
    subst hm'
    exact ⟨by norm_num, by norm_num, by unfold planeChecks; decide⟩
  · have hb0 : b ≠ 0 := fun h => ha0 (hzero.mpr h)
    have : -3 ≤ a := by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos ha (show b + 1 ≤ 0 by omega)]
    have : -3 ≤ b := by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a + 1 ≤ 0 by omega) hb]
    subst hm'
    interval_cases a <;> interval_cases b <;> revert hm hab ha0 hb0 <;> unfold planeChecks <;>
      decide

end GraphBimodule

open GraphBimodule BimoduleComplex

variable (k : Type) [Field k] [CharZero k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n))

/-- The Rouquier complex of an alternating word is the complex of balls, up to the length at
which the twists exist. -/
theorem htpyEquiv_rouquierCartan_alternating (L : ℕ) {i j : Fin n}
    (hi : ∀ L' < L, HasTwists (k := k) C i L' (simpleEnd k C j))
    (hj : ∀ L' < L, HasTwists (k := k) C j L' (simpleEnd k C i)) :
    HtpyEquiv
      (rouquierCartan k (C.rootRealization k) ((CoxeterMatrix.alternatingWordFrom i j L).map fun b
          => (b, true)))
      (dihedralDiagram L (simpleEnd k C i) (simpleEnd k C j)).complex := by
  induction L generalizing i j with
  | zero => exact htpyEquiv_dihedral_zero _ _
  | succ L ih =>
    have h := ih (i := j) (j := i) (fun L' h' => hj L' (h'.trans L.lt_succ_self))
      fun L' h' => hi L' (h'.trans L.lt_succ_self)
    exact ((HtpyEquiv.refl _).tensor h).trans
      (htpyEquiv_cartanPositive_tensor_dihedral (hi L L.lt_succ_self))

/-- The braid relation between Rouquier complexes of a Cartan datum. -/
theorem htpyEquiv_rouquierCartan_braid (i j : Fin n) (hij : i ≠ j) :
    HtpyEquiv
      (rouquierCartan k (C.rootRealization k)
        ((CoxeterMatrix.alternatingWordFrom i j (C.coxeterMatrix i j)).map fun b => (b, true)))
      (rouquierCartan k (C.rootRealization k)
        ((CoxeterMatrix.alternatingWordFrom j i (C.coxeterMatrix i j)).map fun b => (b, true))) :=
            by
  by_cases hm : C.coxeterMatrix i j = 0
  · rw [hm]
    exact HtpyEquiv.refl _
  obtain ⟨h2, hdet, hi, hj, h₁, h₂⟩ := planeChecks_coxeterMatrix C i j hij hm
  have hi' : ∀ L < C.coxeterMatrix i j, HasTwists (k := k) C i L (simpleEnd k C j) :=
    fun L hL => hasTwists_simpleEnd C i j L fun l hl => hi l (by omega)
  have hj' : ∀ L < C.coxeterMatrix i j, HasTwists (k := k) C j L (simpleEnd k C i) :=
    fun L hL => hasTwists_simpleEnd C j i L fun l hl => hj l (by omega)
  exact ((htpyEquiv_rouquierCartan_alternating k C _ hi' hj').trans
    (htpyEquiv_dihedral_comm h2 (altProd_simpleEnd_comm C i j _ hdet h₁ h₂))).trans
    (htpyEquiv_rouquierCartan_alternating k C _ hj' hi').symm

end Soergel
