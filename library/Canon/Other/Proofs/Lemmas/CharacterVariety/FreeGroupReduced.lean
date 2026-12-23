import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupEquiv
import Canon.Other.Proofs.Lemmas.CharacterVariety.UniversalProperty
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Unitary representations of a free group separate the representation algebra

In the coordinates `a + d`, `a - d`, `b - c`, `b + c` the group `SL(2, ℂ)` is a complex sphere in
`ℂ⁴` whose real points are `SU(2)`. A polynomial vanishing on a product of real spheres lies in
the ideal of their equations, by division by one equation at a time. So an element of the
representation algebra of a free group that vanishes at every unitary representation is zero, and
the algebra is reduced. Those unitary representations whose upper left entries at the free
generators are non-zero already separate it.
-/

noncomputable section

open Matrix MvPolynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety

universe u v

section Sphere

variable {ι : Type u}

/-- The square of the zeroth coordinate on the `i`-th sphere, as a polynomial in the other
three. -/
private def sphereHeight (i : ι) : MvPolynomial (ι × Fin 4) ℂ :=
  1 - X (i, 1) ^ 2 - X (i, 2) ^ 2 - X (i, 3) ^ 2

/-- The equation of the `i`-th sphere. -/
private def sphereEquation (i : ι) : MvPolynomial (ι × Fin 4) ℂ :=
  X (i, 0) ^ 2 - sphereHeight i

/-- Division by the equation of the `i`-th sphere leaves a remainder of degree at most one in the
zeroth coordinate. -/
private lemma exists_sub_mem_span_sphereEquation (i : ι) (P : MvPolynomial (ι × Fin 4) ℂ) :
    ∃ A ∈ supported ℂ ({(i, 0)}ᶜ : Set (ι × Fin 4)),
      ∃ B ∈ supported ℂ ({(i, 0)}ᶜ : Set (ι × Fin 4)),
      P - (A * X (i, 0) + B) ∈ Ideal.span {sphereEquation i} := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, zero_mem _, C c, Subalgebra.algebraMap_mem _ c, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨A, hA, B, hB, h⟩ := hP
    obtain ⟨A', hA', B', hB', h'⟩ := hQ
    refine ⟨A + A', add_mem hA hA', B + B', add_mem hB hB', ?_⟩
    convert add_mem h h' using 1
    ring
  | mul_X P v hP =>
    obtain ⟨A, hA, B, hB, h⟩ := hP
    have hh : sphereHeight i ∈ supported ℂ ({(i, 0)}ᶜ : Set (ι × Fin 4)) := by
      refine sub_mem (sub_mem (sub_mem (one_mem _) ?_) ?_) ?_ <;>
        exact pow_mem (X_mem_supported.2 (by simp)) 2
    by_cases hv : v = (i, 0)
    · subst hv
      refine ⟨B, hB, A * sphereHeight i, mul_mem hA hh, ?_⟩
      have := add_mem (Ideal.mul_mem_right (X (i, 0)) _ h)
        (Ideal.mul_mem_left _ A (Ideal.mem_span_singleton_self (sphereEquation i)))
      convert this using 1
      rw [sphereEquation]
      ring
    · have hX : X v ∈ supported ℂ ({(i, 0)}ᶜ : Set (ι × Fin 4)) :=
        X_mem_supported.2 (by simpa using hv)
      refine ⟨A * X v, mul_mem hA hX, B * X v, mul_mem hB hX, ?_⟩
      convert Ideal.mul_mem_right (X v) _ h using 1
      ring

/-- A polynomial without the variable `w` takes the same value when only `w` changes. -/
private lemma aeval_eq_of_mem_supported {σ : Type*} {s : Set σ} {P : MvPolynomial σ ℂ}
    (hP : P ∈ supported ℂ s) {x y : σ → ℂ} (h : ∀ v ∈ s, x v = y v) : aeval x P = aeval y P :=
  eval₂Hom_congr' rfl (fun v hv _ => h v (mem_supported.1 hP hv)) rfl

/-- Boxes with spheres over some of the indices detect the ideal of these spheres. -/
private lemma mem_span_sphereEquation_of_forall (s : Finset ι) :
    ∀ P : MvPolynomial (ι × Fin 4) ℂ,
      (∀ x : ι × Fin 4 → ℝ, (∀ v, v.2 ≠ 0 → |x v| < 1 / 4) →
        (∀ i ∈ s, x (i, 0) ^ 2 = 1 - x (i, 1) ^ 2 - x (i, 2) ^ 2 - x (i, 3) ^ 2) →
        (∀ i ∉ s, |x (i, 0)| < 1 / 4) → aeval (fun v => (x v : ℂ)) P = 0) →
      P ∈ Ideal.span (sphereEquation '' (s : Set ι)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro P hP
    have hinf : ∀ _ : ι × Fin 4, (Complex.ofReal '' Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)).Infinite :=
      fun _ => (Set.Ioo_infinite (by norm_num)).image Complex.ofReal_injective.injOn
    suffices P = 0 by simp [this]
    refine funext_set _ hinf fun y hy => ?_
    choose x hx hxy using fun v => hy v (Set.mem_univ v)
    have := hP x (fun v _ => abs_lt.2 ⟨(hx v).1, (hx v).2⟩) (by simp)
      (fun i _ => abs_lt.2 ⟨(hx _).1, (hx _).2⟩)
    simpa [funext hxy] using this
  | @insert i s hi ih =>
    intro P hP
    obtain ⟨A, hA, B, hB, hrem⟩ := exists_sub_mem_span_sphereEquation i P
    have key : A ∈ Ideal.span (sphereEquation '' (s : Set ι)) ∧
        B ∈ Ideal.span (sphereEquation '' (s : Set ι)) := by
      suffices ∀ x : ι × Fin 4 → ℝ, (∀ v, v.2 ≠ 0 → |x v| < 1 / 4) →
          (∀ j ∈ s, x (j, 0) ^ 2 = 1 - x (j, 1) ^ 2 - x (j, 2) ^ 2 - x (j, 3) ^ 2) →
          (∀ j ∉ s, |x (j, 0)| < 1 / 4) →
          aeval (fun v => (x v : ℂ)) A = 0 ∧ aeval (fun v => (x v : ℂ)) B = 0 from
        ⟨ih A fun x h₁ h₂ h₃ => (this x h₁ h₂ h₃).1, ih B fun x h₁ h₂ h₃ => (this x h₁ h₂ h₃).2⟩
      intro x h₁ h₂ h₃
      set w := Real.sqrt (1 - x (i, 1) ^ 2 - x (i, 2) ^ 2 - x (i, 3) ^ 2) with hw
      have hsmall : ∀ j : Fin 4, j ≠ 0 → x (i, j) ^ 2 < 1 / 16 := fun j hj => by
        have := abs_lt.1 (h₁ (i, j) hj)
        nlinarith
      have hpos : 0 < 1 - x (i, 1) ^ 2 - x (i, 2) ^ 2 - x (i, 3) ^ 2 := by
        have := hsmall 1 (by decide)
        have := hsmall 2 (by decide)
        have := hsmall 3 (by decide)
        linarith
      have hw2 : w ^ 2 = 1 - x (i, 1) ^ 2 - x (i, 2) ^ 2 - x (i, 3) ^ 2 := Real.sq_sqrt hpos.le
      have heval : ∀ t : ℝ, t ^ 2 = w ^ 2 →
          aeval (fun v => (x v : ℂ)) A * (t : ℂ) + aeval (fun v => (x v : ℂ)) B = 0 := by
        intro t ht
        have hne : ∀ (j : ι) (k : Fin 4), k ≠ 0 → Function.update x (i, 0) t (j, k) = x (j, k) :=
          fun j k hk => Function.update_of_ne (by simp [hk]) _ _
        have hsame : ∀ Q ∈ supported ℂ ({(i, 0)}ᶜ : Set (ι × Fin 4)),
            aeval (fun v => (Function.update x (i, 0) t v : ℂ)) Q =
              aeval (fun v => (x v : ℂ)) Q :=
          fun Q hQ => aeval_eq_of_mem_supported hQ fun v hv => by
            rw [Function.update_of_ne (by simpa using hv)]
        have hzero : aeval (fun v => (Function.update x (i, 0) t v : ℂ)) P = 0 := by
          refine hP _ (fun v hv => ?_) (fun j hj => ?_) (fun j hj => ?_)
          · rw [hne v.1 v.2 hv]
            exact h₁ v hv
          · rcases Finset.mem_insert.1 hj with rfl | hjs
            · rw [Function.update_self, hne _ _ (by decide), hne _ _ (by decide),
                hne _ _ (by decide), ht, hw2]
            · rw [Function.update_of_ne (by simp [ne_of_mem_of_not_mem hjs hi]),
                hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide)]
              exact h₂ j hjs
          · rw [Finset.mem_insert, not_or] at hj
            rw [Function.update_of_ne (by simp [hj.1])]
            exact h₃ j hj.2
        obtain ⟨C', hC'⟩ := Ideal.mem_span_singleton.1 hrem
        have hE : aeval (fun v => (Function.update x (i, 0) t v : ℂ)) (sphereEquation i) = 0 := by
          simp only [sphereEquation, sphereHeight, map_sub, map_pow, aeval_X, map_one,
            Function.update_self, hne i 1 (by decide), hne i 2 (by decide), hne i 3 (by decide)]
          norm_cast
          rw [ht, hw2, sub_self]
        have := congrArg (aeval fun v => (Function.update x (i, 0) t v : ℂ)) hC'
        simp only [map_sub, map_mul, map_add, aeval_X, hzero, hE, hsame A hA, hsame B hB,
          Function.update_self, zero_mul, zero_sub, neg_eq_zero] at this
        exact this
      have hp := heval w rfl
      have hm := heval (-w) (neg_sq w)
      rw [Complex.ofReal_neg] at hm
      have hwne : (w : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
      have hA0 : aeval (fun v => (x v : ℂ)) A * (w : ℂ) = 0 := by linear_combination (hp - hm) / 2
      exact ⟨(mul_eq_zero.1 hA0).resolve_right hwne, by linear_combination hp - hA0⟩
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
    rw [← sub_add_cancel P (A * X (i, 0) + B)]
    exact Submodule.add_mem_sup hrem (add_mem (Ideal.mul_mem_right _ _ key.1) key.2)

/-- A polynomial that vanishes on a product of real unit three-spheres, at the points with non-zero
zeroth coordinates, is in the ideal of their equations. -/
private lemma mem_span_sphereEquation (P : MvPolynomial (ι × Fin 4) ℂ)
    (h : ∀ x : ι × Fin 4 → ℝ, (∀ i, ∑ j, x (i, j) ^ 2 = 1) → (∀ i, x (i, 0) ≠ 0) →
      aeval (fun v => (x v : ℂ)) P = 0) :
    P ∈ Ideal.span (Set.range (sphereEquation : ι → _)) := by
  classical
  refine Ideal.span_mono (Set.image_subset_range _ _)
    (mem_span_sphereEquation_of_forall (P.vars.image Prod.fst) P fun x h₁ h₂ _ => ?_)
  let y : ι × Fin 4 → ℝ := fun v => if v.2 = 0 ∧ v.1 ∉ P.vars.image Prod.fst then
    Real.sqrt (1 - x (v.1, 1) ^ 2 - x (v.1, 2) ^ 2 - x (v.1, 3) ^ 2) else x v
  refine Eq.trans (eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl) (h y (fun i => ?_) fun i => ?_)
  · have : v.1 ∈ P.vars.image Prod.fst := Finset.mem_image_of_mem _ hv
    simp only [y, this, not_true, and_false, if_false]
  · have hsmall : ∀ j : Fin 4, j ≠ 0 → x (i, j) ^ 2 < 1 / 16 := fun j hj => by
      have := abs_lt.1 (h₁ (i, j) hj)
      nlinarith
    have h1 := hsmall 1 (by decide)
    have h2 := hsmall 2 (by decide)
    have h3 := hsmall 3 (by decide)
    by_cases hi : i ∈ P.vars.image Prod.fst
    · simp only [y, hi, not_true, and_false, if_false, Fin.sum_univ_four]
      linarith [h₂ i hi]
    · simp only [y, hi, not_false_eq_true, and_true, Fin.sum_univ_four, if_true, Fin.reduceEq,
        if_false]
      rw [Real.sq_sqrt (by linarith)]
      ring
  · have hsmall : ∀ j : Fin 4, j ≠ 0 → x (i, j) ^ 2 < 1 / 16 := fun j hj => by
      have := abs_lt.1 (h₁ (i, j) hj)
      nlinarith
    have h1 := hsmall 1 (by decide)
    have h2 := hsmall 2 (by decide)
    have h3 := hsmall 3 (by decide)
    by_cases hi : i ∈ P.vars.image Prod.fst
    · simp only [y, hi, not_true, and_false, if_false]
      intro h0
      have h4 := h₂ i hi
      rw [h0] at h4
      nlinarith
    · simp only [y, hi, not_false_eq_true, and_true, if_true]
      exact (Real.sqrt_pos.2 (by linarith)).ne'

end Sphere

variable {G : Type v} [Group G]

/-- The sphere coordinates of the universal matrices at the elements `a i`. -/
private def sphereCoordinate {ι : Type u} (a : ι → G) : ι × Fin 4 → representationRing G
  | (i, 0) => algebraMap ℂ _ 2⁻¹ * (universalMatrix G (a i) 0 0 + universalMatrix G (a i) 1 1)
  | (i, 1) => algebraMap ℂ _ (-(Complex.I / 2)) *
      (universalMatrix G (a i) 0 0 - universalMatrix G (a i) 1 1)
  | (i, 2) => algebraMap ℂ _ 2⁻¹ * (universalMatrix G (a i) 0 1 - universalMatrix G (a i) 1 0)
  | (i, 3) => algebraMap ℂ _ (-(Complex.I / 2)) *
      (universalMatrix G (a i) 0 1 + universalMatrix G (a i) 1 0)

/-- The sphere coordinates at a generating family generate the representation algebra. -/
private lemma aeval_sphereCoordinate_surjective {ι : Type u} {a : ι → G}
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    Function.Surjective (aeval (R := ℂ) (sphereCoordinate a)) := by
  set S := (aeval (R := ℂ) (sphereCoordinate a)).range with hS
  have hc : ∀ i j, sphereCoordinate a (i, j) ∈ S := fun i j => ⟨X (i, j), aeval_X _ _⟩
  have hgen : ∀ i k l, universalMatrix G (a i) k l ∈ S := by
    intro i k l
    set c := algebraMap ℂ (representationRing G)
    have hI : c Complex.I * c (-(Complex.I / 2)) = c 2⁻¹ := by
      rw [← map_mul]
      exact congrArg c (by linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I)
    have h2 : c 2⁻¹ * 2 = 1 := by
      rw [← map_ofNat c 2, ← map_mul]
      norm_num
    have hm := fun j => mul_mem (S.algebraMap_mem Complex.I) (hc i j)
    have h00 : universalMatrix G (a i) 0 0 ∈ S := by
      convert add_mem (hc i 0) (hm 1) using 1
      simp only [sphereCoordinate]
      linear_combination -(universalMatrix G (a i) 0 0) * h2 -
        (universalMatrix G (a i) 0 0 - universalMatrix G (a i) 1 1) * hI
    have h11 : universalMatrix G (a i) 1 1 ∈ S := by
      convert sub_mem (hc i 0) (hm 1) using 1
      simp only [sphereCoordinate]
      linear_combination -(universalMatrix G (a i) 1 1) * h2 +
        (universalMatrix G (a i) 0 0 - universalMatrix G (a i) 1 1) * hI
    have h01 : universalMatrix G (a i) 0 1 ∈ S := by
      convert add_mem (hc i 2) (hm 3) using 1
      simp only [sphereCoordinate]
      linear_combination -(universalMatrix G (a i) 0 1) * h2 -
        (universalMatrix G (a i) 0 1 + universalMatrix G (a i) 1 0) * hI
    have h10 : universalMatrix G (a i) 1 0 ∈ S := by
      convert sub_mem (hm 3) (hc i 2) using 1
      simp only [sphereCoordinate]
      linear_combination -(universalMatrix G (a i) 1 0) * h2 -
        (universalMatrix G (a i) 0 1 + universalMatrix G (a i) 1 0) * hI
    fin_cases k <;> fin_cases l <;> assumption
  have hall : ∀ g k l, universalMatrix G g k l ∈ S := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range a) := ha ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hgen i
    | one =>
      intro k l
      rw [show universalMatrix G 1 = (1 : Matrix (Fin 2) (Fin 2) (representationRing G)) from
        congrArg Subtype.val (map_one (universalRepresentation G)), Matrix.one_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    | mul x y _ _ hx hy =>
      intro k l
      rw [show universalMatrix G (x * y) = universalMatrix G x * universalMatrix G y from
        congrArg Subtype.val (map_mul (universalRepresentation G) x y), Matrix.mul_apply]
      exact sum_mem fun m _ => mul_mem (hx k m) (hy m l)
    | inv x _ hx =>
      intro k l
      rw [show universalMatrix G x⁻¹ = (universalMatrix G x).adjugate from
        (congrArg Subtype.val (map_inv (universalRepresentation G) x)).trans
          (Matrix.SpecialLinearGroup.coe_inv _), Matrix.adjugate_fin_two]
      fin_cases k <;> fin_cases l <;> simp [hx]
  intro f
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  refine (AlgHom.mem_range _).1 (?_ : Ideal.Quotient.mk _ p ∈ S)
  induction p using MvPolynomial.induction_on with
  | C c => exact S.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul]; exact mul_mem hp (hall v.1 v.2.1 v.2.2)

/-- The sphere coordinates satisfy the equations of the spheres. -/
private lemma aeval_sphereCoordinate_sphereEquation {ι : Type u} (a : ι → G) (i : ι) :
    aeval (R := ℂ) (sphereCoordinate a) (sphereEquation i) = 0 := by
  have hdet := det_universalMatrix G (a i)
  rw [Matrix.det_fin_two] at hdet
  have h4 : algebraMap ℂ (representationRing G) 2⁻¹ ^ 2 * 4 = 1 := by
    rw [← map_ofNat (algebraMap ℂ (representationRing G)) 4, ← map_pow, ← map_mul]
    norm_num
  have hI : algebraMap ℂ (representationRing G) (-(Complex.I / 2)) ^ 2 =
      -algebraMap ℂ (representationRing G) 2⁻¹ ^ 2 := by
    rw [← map_pow, ← map_pow, ← map_neg]
    exact congrArg _ (by linear_combination (1 / 4 : ℂ) * Complex.I_sq)
  simp only [sphereEquation, sphereHeight, map_sub, map_pow, aeval_X, map_one, sphereCoordinate,
    mul_pow, hI]
  linear_combination hdet + (universalMatrix G (a i) 0 0 * universalMatrix G (a i) 1 1 -
    universalMatrix G (a i) 0 1 * universalMatrix G (a i) 1 0) * h4

variable {ι : Type u}

/-- An element of the representation algebra of a free group that vanishes at all representations
by unitary matrices with non-zero upper left entries at the generators is zero. -/
theorem eq_zero_of_forall_unitary_of_entry_ne_zero {f : representationRing (FreeGroup ι)}
    (h : ∀ ρ : FreeGroup ι →* SL(2, ℂ),
      (∀ g, (ρ g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
        (∀ i, (ρ (FreeGroup.of i) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0) →
        evalRepresentation ρ f = 0) :
    f = 0 := by
  obtain ⟨P, rfl⟩ := aeval_sphereCoordinate_surjective (FreeGroup.closure_range_of ι) f
  have hP : P ∈ Ideal.span (Set.range (sphereEquation : ι → _)) := by
    refine mem_span_sphereEquation P fun x hx hx0 => ?_
    have hmem : ∀ i, (!![x (i, 0) + x (i, 1) * Complex.I, x (i, 2) + x (i, 3) * Complex.I;
        -x (i, 2) + x (i, 3) * Complex.I, x (i, 0) - x (i, 1) * Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      intro i
      have hc : (x (i, 0) : ℂ) ^ 2 + x (i, 1) ^ 2 + x (i, 2) ^ 2 + x (i, 3) ^ 2 = 1 := by
        have := hx i
        rw [Fin.sum_univ_four] at this
        exact_mod_cast this
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · ext k l
        fin_cases k <;> fin_cases l <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
          first
            | linear_combination (norm := (ring_nf; simp [Complex.I_sq])) hc
            | ring1
      · rw [Matrix.det_fin_two_of]
        linear_combination (norm := ring_nf) hc
        simp [Complex.I_sq]
    let incl : Matrix.specialUnitaryGroup (Fin 2) ℂ →* SL(2, ℂ) :=
      { toFun := fun U => ⟨U.1, (Matrix.mem_specialUnitaryGroup_iff.1 U.2).2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let ρ := incl.comp (FreeGroup.lift fun i => ⟨_, hmem i⟩)
    have hρ : (evalRepresentation ρ).comp (aeval (sphereCoordinate FreeGroup.of)) =
        aeval fun v => (x v : ℂ) := by
      refine algHom_ext fun ⟨i, j⟩ => ?_
      have hv : ∀ k l, (ρ (FreeGroup.of i) : Matrix (Fin 2) (Fin 2) ℂ) k l =
          !![(x (i, 0) : ℂ) + x (i, 1) * Complex.I, x (i, 2) + x (i, 3) * Complex.I;
            -x (i, 2) + x (i, 3) * Complex.I, x (i, 0) - x (i, 1) * Complex.I] k l := by
        intro k l
        simp only [ρ, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
        rfl
      fin_cases j <;>
        simp [sphereCoordinate, hv] <;> ring_nf <;> simp [Complex.I_sq]
    rw [← hρ]
    refine h ρ (fun g => (FreeGroup.lift (fun i =>
      (⟨_, hmem i⟩ : Matrix.specialUnitaryGroup (Fin 2) ℂ)) g).2) fun i h0 => hx0 i ?_
    have hv : (ρ (FreeGroup.of i) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        (x (i, 0) : ℂ) + x (i, 1) * Complex.I := by
      simp only [ρ, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      rfl
    simpa [hv] using congrArg Complex.re h0
  refine (Ideal.span_le (I := RingHom.ker (aeval (R := ℂ) (sphereCoordinate FreeGroup.of)))).2 ?_ hP
  rintro _ ⟨i, rfl⟩
  exact aeval_sphereCoordinate_sphereEquation _ i

/-- An element of the representation algebra of a free group that vanishes at all representations
by unitary matrices is zero. -/
theorem eq_zero_of_forall_unitary_evalRepresentation {f : representationRing (FreeGroup ι)}
    (h : ∀ ρ : FreeGroup ι →* SL(2, ℂ),
      (∀ g, (ρ g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
        evalRepresentation ρ f = 0) :
    f = 0 :=
  eq_zero_of_forall_unitary_of_entry_ne_zero fun ρ hρ _ => h ρ hρ

/-- An element of the representation algebra of a group that is free and vanishes at all
representations by unitary matrices is zero. -/
theorem eq_zero_of_forall_unitary_of_isFreeGroup [IsFreeGroup G] {f : representationRing G}
    (h : ∀ ρ : G →* SL(2, ℂ),
      (∀ g, (ρ g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
        evalRepresentation ρ f = 0) :
    f = 0 := by
  let e : FreeGroup (IsFreeGroup.Generators G) ≃* G := IsFreeGroup.mulEquiv G
  refine (representationRingCongr e.symm).injective
    (?_ : _ = representationRingCongr e.symm 0)
  rw [map_zero]
  refine eq_zero_of_forall_unitary_evalRepresentation fun ρ hρ => ?_
  rw [evalRepresentation_representationRingCongr]
  exact h _ fun g => hρ _

/-- The representation algebra of a free group, and with it the character ring, is reduced. -/
theorem isReduced_representationRing_of_isFreeGroup [IsFreeGroup G] :
    IsReduced (representationRing G) :=
  ⟨fun _ hf => eq_zero_of_forall_unitary_of_isFreeGroup fun ρ _ =>
    (IsNilpotent.map hf (evalRepresentation ρ)).eq_zero⟩

/-- The character ring of a free group is reduced. -/
theorem isReduced_characterRing_of_isFreeGroup [IsFreeGroup G] : IsReduced (characterRing G) :=
  have := isReduced_representationRing_of_isFreeGroup (G := G)
  isReduced_of_injective (characterRing G).val Subtype.val_injective

end Canon.CharacterVariety

end
