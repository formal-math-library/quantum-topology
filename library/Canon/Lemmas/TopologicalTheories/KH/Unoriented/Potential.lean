/-
Weights with potential zero on a singular planar graph, over the field with two elements.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weights with potential zero

Variables `U` sit once in a row and once in a column: each non-block mark `j` joins the row of
`r j` to the column of `c j`, each block `t` has the rows of `north t`, `south t` and the columns
of `west t`, `east t`.  For linear weights `r j` at the marks and `north t + south t` at the
blocks the potential, a quadratic form over the field with two elements, vanishes on the common
zeros of the relations `r j + c j`, `north t + south t + west t + east t`, as a closed walk turns
back evenly often; so does its polar form.  So it is a sum of products of two relations, and the
weights can be changed by combinations of the relations to make the potential zero.

## Main results

* `FarTopology.KH.quadraticPolynomial_eq_zero`.
* `FarTopology.KH.exists_weights_potential_eq_zero`.
-/

noncomputable section

open MvPolynomial

namespace FarTopology.KH

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The linear polynomial of a functional on vectors of values of the variables. -/
def linearPolynomial : Module.Dual (ZMod 2) (U → ZMod 2) →ₗ[ZMod 2] MvPolynomial U (ZMod 2) :=
  ∑ u, (LinearMap.applyₗ (Pi.single u 1)).smulRight (X u)

/-- The value of `linearPolynomial`. -/
theorem linearPolynomial_apply (L : Module.Dual (ZMod 2) (U → ZMod 2)) :
    linearPolynomial L = ∑ u, L (Pi.single u 1) • X u := by
  simp [linearPolynomial]

/-- The polynomial of the evaluation at a variable is the variable. -/
theorem linearPolynomial_proj (u : U) : linearPolynomial (LinearMap.proj u) = X u := by
  rw [linearPolynomial_apply, Fintype.sum_eq_single u fun v hv => by simp [hv.symm]]
  simp

/-- The quadratic polynomial of a bilinear form. -/
def quadraticPolynomial (β : (U → ZMod 2) → (U → ZMod 2) → ZMod 2) : MvPolynomial U (ZMod 2) :=
  ∑ u, ∑ v, β (Pi.single u 1) (Pi.single v 1) • (X u * X v)

/-- The polynomial of a product of functionals. -/
theorem quadraticPolynomial_mul (L M : Module.Dual (ZMod 2) (U → ZMod 2)) :
    quadraticPolynomial (fun x y => L x * M y) = linearPolynomial L * linearPolynomial M := by
  simp only [quadraticPolynomial, linearPolynomial_apply, Finset.sum_mul_sum, smul_mul_smul_comm]

/-- The polynomial of a finite sum of forms. -/
theorem quadraticPolynomial_sum {κ : Type*} (s : Finset κ)
    (β : κ → (U → ZMod 2) → (U → ZMod 2) → ZMod 2) :
    quadraticPolynomial (fun x y => ∑ i ∈ s, β i x y) = ∑ i ∈ s, quadraticPolynomial (β i) := by
  simp only [quadraticPolynomial, Finset.sum_smul]
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

/-- The polynomial of a sum of two forms. -/
theorem quadraticPolynomial_add (β β' : (U → ZMod 2) → (U → ZMod 2) → ZMod 2) :
    quadraticPolynomial (fun x y => β x y + β' x y) =
      quadraticPolynomial β + quadraticPolynomial β' := by
  simp only [quadraticPolynomial, add_smul, Finset.sum_add_distrib]

/-- **A symmetric form with zero diagonal has the polynomial zero.** -/
theorem quadraticPolynomial_eq_zero {β : (U → ZMod 2) → (U → ZMod 2) → ZMod 2}
    (hdiag : ∀ u, β (Pi.single u 1) (Pi.single u 1) = 0)
    (hsymm : ∀ u v, β (Pi.single u 1) (Pi.single v 1) + β (Pi.single v 1) (Pi.single u 1) = 0) :
    quadraticPolynomial β = 0 := by
  rw [quadraticPolynomial, ← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp heq => hp ?_)
    (fun p _ => by simp) fun p _ => Prod.swap_swap p
  · rw [Prod.fst_swap, Prod.snd_swap, mul_comm (X p.2), ← add_smul, hsymm, zero_smul]
  · rw [show p.2 = p.1 from congrArg Prod.fst heq, hdiag, zero_smul]

/-- **A form which with its polar vanishes on the common zeros of some functionals is a sum of
products of two of them.** -/
theorem exists_quadraticPolynomial_eq_sum {ι : Type*} [Fintype ι]
    (β : LinearMap.BilinForm (ZMod 2) (U → ZMod 2)) (φ : ι → Module.Dual (ZMod 2) (U → ZMod 2))
    (h₁ : ∀ v, (∀ i, φ i v = 0) → β v v = 0)
    (h₂ : ∀ v x, (∀ i, φ i v = 0) → β v x + β x v = 0) :
    ∃ g : ι → MvPolynomial U (ZMod 2),
      (∀ i, g i ∈ Submodule.span (ZMod 2) (Set.range fun i => linearPolynomial (φ i))) ∧
        quadraticPolynomial (fun x y => β x y) = ∑ i, g i * linearPolynomial (φ i) := by
  set V := ⨅ i, LinearMap.ker (φ i) with hV
  obtain ⟨W, hW⟩ := V.exists_isCompl
  set π : Module.End (ZMod 2) (U → ZMod 2) :=
    W.subtype ∘ₗ W.projectionOnto V hW.symm with hπdef
  have hπ : ∀ x, ∀ i, φ i (x + π x) = 0 := fun x i => by
    have hx : x - π x ∈ V := by
      rw [← Submodule.projectionOnto_apply_eq_zero_iff hW.symm, map_sub, hπdef,
        LinearMap.comp_apply, Submodule.subtype_apply, Submodule.projectionOnto_apply_left,
        sub_self]
    rw [sub_eq_add_neg, ZModModule.neg_eq_self, hV, Submodule.mem_iInf] at hx
    exact hx i
  have hker : ∀ v ∈ V, π v = 0 := fun v hv => by
    simp [hπdef, (Submodule.projectionOnto_apply_eq_zero_iff hW.symm).2 hv]
  have hspan : ∀ u, ((LinearMap.proj u).comp π : Module.Dual (ZMod 2) (U → ZMod 2)) ∈
      Submodule.span (ZMod 2) (Set.range φ) := fun u =>
    mem_span_of_iInf_ker_le_ker fun v hv => by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, hker v hv, map_zero]
  choose a ha using fun u => (Submodule.mem_span_range_iff_exists_fun _).1 (hspan u)
  set L : U → Module.Dual (ZMod 2) (U → ZMod 2) := fun u => (LinearMap.proj u).comp π with hL
  refine ⟨fun i => ∑ u, ∑ v,
    (β (Pi.single u 1) (Pi.single v 1) * a v i) • linearPolynomial (L u), fun i => ?_, ?_⟩
  · refine sum_mem fun u _ => sum_mem fun v _ => Submodule.smul_mem _ _ ?_
    have hmap := Submodule.mem_map_of_mem (f := linearPolynomial) (hspan u)
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap
  have hβπ : ∀ x y, β (π x) (π y) =
      ∑ u, ∑ v, (β (Pi.single u 1) (Pi.single v 1) • L u) x * L v y := fun x y => by
    conv_lhs => rw [pi_eq_sum_univ' (π x), pi_eq_sum_univ' (π y)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, hL, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have heq : quadraticPolynomial (fun x y => β x y) =
      quadraticPolynomial fun x y => β (π x) (π y) := by
    refine sub_eq_zero.1 ?_
    rw [sub_eq_add_neg, ZModModule.neg_eq_self, ← quadraticPolynomial_add]
    -- the form `x, y ↦ β x y + β (π x) (π y)` is alternating
    have halt : ∀ x, β x x + β (π x) (π x) = 0 := fun x => by
      have key : ∀ v w, β (v + w) (v + w) = β v v + (β v w + β w v) + β w w := fun v w => by
        simp only [map_add, LinearMap.add_apply]
        ring
      have h := key (x + π x) (π x)
      rw [add_assoc x, ZModModule.add_self, add_zero, h₁ _ (hπ x), h₂ _ _ (hπ x), add_zero,
        zero_add] at h
      rw [h, CharTwo.add_self_eq_zero]
    refine quadraticPolynomial_eq_zero (fun u => halt _) fun u v => ?_
    have h := halt (Pi.single u 1 + Pi.single v 1)
    simp only [map_add, LinearMap.add_apply] at h
    linear_combination h - halt (Pi.single u 1) - halt (Pi.single v 1)
  rw [heq, show (fun x y => β (π x) (π y)) = _ from funext fun x => funext fun y => hβπ x y,
    quadraticPolynomial_sum]
  simp only [quadraticPolynomial_sum, quadraticPolynomial_mul, map_smul, smul_mul_assoc]
  have hlin : ∀ v, linearPolynomial (L v) = ∑ i, a v i • linearPolynomial (φ i) := fun v => by
    rw [show L v = ∑ i, a v i • φ i from (ha v).symm, map_sum]
    simp only [map_smul]
  conv_lhs => enter [2, u, 2, v]; rw [hlin v]
  simp only [Finset.mul_sum, Finset.smul_sum, Finset.sum_mul, mul_smul_comm, smul_smul,
    smul_mul_assoc]
  exact (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans Finset.sum_comm

section Graph

variable {J T : Type*} [Fintype J] [Fintype T]

/-- The functional of the relation at a mark or at a block. -/
def relationForm (r c : J → U) (north south west east : T → U) :
    J ⊕ T → Module.Dual (ZMod 2) (U → ZMod 2) :=
  let p : U → Module.Dual (ZMod 2) (U → ZMod 2) := fun u => LinearMap.proj u
  Sum.elim (fun j => p (r j) + p (c j)) fun t => p (north t) + p (south t) + p (west t) + p (east t)

/-- The relation at a mark or at a block. -/
def relation (r c : J → U) (north south west east : T → U) :
    J ⊕ T → MvPolynomial U (ZMod 2) :=
  Sum.elim (fun j => X (r j) + X (c j)) fun t =>
    X (north t) + X (south t) + X (west t) + X (east t)

omit [Fintype U] [DecidableEq U] [Fintype J] [Fintype T] in
/-- On the values with no relation broken the sum of the north-south and west-east products over
the blocks is even. -/
theorem turn_eq_half (a b c d : ZMod 2) (h : a + b + c + d = 0) :
    2 * ((((a.val : ℤ) + b.val - c.val - d.val) / 2)) = (a.val : ℤ) + b.val - c.val - d.val ∧
      (((((a.val : ℤ) + b.val - c.val - d.val) / 2) : ℤ) : ZMod 2) = a * b + c * d := by
  revert a b c d
  decide

/-- **Weights with potential zero.**  Changing the weights `r j` and `north t + south t` by
combinations of the relations makes the potential zero. -/
theorem exists_weights_potential_eq_zero (r c : J → U) (north south west east : T → U)
    (hrow : Function.Bijective (Sum.elim r (Sum.elim north south)))
    (hcol : Function.Bijective (Sum.elim c (Sum.elim west east))) :
    ∃ (f : J → MvPolynomial U (ZMod 2)) (a : T → MvPolynomial U (ZMod 2)),
      (∀ j, f j + X (r j) ∈
        Submodule.span (ZMod 2) (Set.range (relation r c north south west east))) ∧
      (∀ t, a t + X (north t) + X (south t) ∈
        Submodule.span (ZMod 2) (Set.range (relation r c north south west east))) ∧
      ∑ j, f j * (X (r j) + X (c j)) +
        ∑ t, (a t * (X (north t) + X (south t) + X (west t) + X (east t)) +
          (X (north t) * X (south t) + X (west t) * X (east t))) = 0 := by
  classical
  let p := fun u : U => (LinearMap.proj u : Module.Dual (ZMod 2) (U → ZMod 2))
  let β : LinearMap.BilinForm (ZMod 2) (U → ZMod 2) :=
    (∑ j, (p (r j)).smulRight (p (r j) + p (c j))) +
      ∑ t, ((p (north t) + p (south t)).smulRight
          (p (north t) + p (south t) + p (west t) + p (east t)) +
        (p (north t)).smulRight (p (south t)) + (p (west t)).smulRight (p (east t)))
  have hβ : ∀ x y, β x y = ∑ j, x (r j) * (y (r j) + y (c j)) +
      ∑ t, ((x (north t) + x (south t)) * (y (north t) + y (south t) + y (west t) + y (east t)) +
        x (north t) * y (south t) + x (west t) * y (east t)) := fun x y => by
    simp [β, p, LinearMap.sum_apply, mul_add]
  have hR : ∀ {M : Type} [AddCommMonoid M] (F : U → M),
      ∑ j, F (r j) + (∑ t, F (north t) + ∑ t, F (south t)) = ∑ u, F u := fun F => by
    rw [← hrow.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  have hC : ∀ {M : Type} [AddCommMonoid M] (F : U → M),
      ∑ j, F (c j) + (∑ t, F (west t) + ∑ t, F (east t)) = ∑ u, F u := fun F => by
    rw [← hcol.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  have hzero : ∀ v : U → ZMod 2,
      (∀ i, relationForm r c north south west east i v = 0) →
      (∀ j, v (r j) = v (c j)) ∧
        ∀ t, v (north t) + v (south t) + v (west t) + v (east t) = 0 :=
    fun v hv => ⟨fun j => by simpa [relationForm, CharTwo.add_eq_zero] using hv (.inl j),
      fun t => by simpa [relationForm] using hv (.inr t)⟩
  have h₁ : ∀ v, (∀ i, relationForm r c north south west east i v = 0) → β v v = 0 :=
      fun v hv => by
    obtain ⟨hj, ht⟩ := hzero v hv
    have hbal := (hR fun u => ((v u).val : ℤ)).trans (hC fun u => ((v u).val : ℤ)).symm
    simp only [hj, add_right_inj] at hbal
    have hk : ∑ t, (((v (north t)).val : ℤ) + (v (south t)).val - (v (west t)).val -
        (v (east t)).val) / 2 = 0 := by
      have h2 : 2 * ∑ t, (((v (north t)).val : ℤ) + (v (south t)).val - (v (west t)).val -
          (v (east t)).val) / 2 = 0 := by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun t _ => (turn_eq_half _ _ _ _ (ht t)).1]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        linarith
      linarith
    rw [hβ, Finset.sum_eq_zero fun j _ => by rw [hj, CharTwo.add_self_eq_zero, mul_zero], zero_add]
    simp only [ht, mul_zero, zero_add]
    rw [← Finset.sum_congr rfl fun t _ => (turn_eq_half _ _ _ _ (ht t)).2, ← Int.cast_sum, hk,
      Int.cast_zero]
  have h₂ : ∀ v x, (∀ i, relationForm r c north south west east i v = 0) →
      β v x + β x v = 0 := fun v x hv => by
    obtain ⟨hj, ht⟩ := hzero v hv
    have key : ∀ a b c d a' b' c' d' : ZMod 2, a + b + c + d = 0 →
        (a + b) * (a' + b' + c' + d') + a * b' + c * d' +
          ((a' + b') * (a + b + c + d) + a' * b + c' * d) =
        a * a' + b * b' + c * c' + d * d' := by decide
    have keyJ : ∀ a a' b' : ZMod 2, a * (a' + b') + a' * (a + a) = a * a' + a * b' := by decide
    rw [hβ, hβ, add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun t _ => key _ _ _ _ _ _ _ _ (ht t),
      Finset.sum_congr rfl fun j _ => show v (r j) * (x (r j) + x (c j)) +
          x (r j) * (v (r j) + v (c j)) = v (r j) * x (r j) + v (c j) * x (c j) by
        rw [← hj]; exact keyJ _ _ _]
    simp only [Finset.sum_add_distrib]
    linear_combination (hR fun u => v u * x u) + (hC fun u => v u * x u) +
      CharTwo.add_self_eq_zero (∑ u, v u * x u)
  obtain ⟨g, hg, hsum⟩ := exists_quadraticPolynomial_eq_sum β
    (relationForm r c north south west east) h₁ h₂
  have hrel : ∀ i, linearPolynomial (relationForm r c north south west east i) =
      relation r c north south west east i := by
    rintro (j | t) <;> simp [relationForm, relation, linearPolynomial_proj]
  have hpoly : quadraticPolynomial (fun x y => β x y) =
      ∑ j, X (r j) * (X (r j) + X (c j)) +
        ∑ t, ((X (north t) + X (south t)) *
            (X (north t) + X (south t) + X (west t) + X (east t)) +
          X (north t) * X (south t) + X (west t) * X (east t)) := by
    have hfun : (fun x y => β x y) = fun x y => ∑ j, p (r j) x * (p (r j) + p (c j)) y +
        ∑ t, ((p (north t) + p (south t)) x *
            (p (north t) + p (south t) + p (west t) + p (east t)) y +
          p (north t) x * p (south t) y + p (west t) x * p (east t) y) :=
      funext fun x => funext fun y => hβ x y
    rw [hfun]
    simp only [quadraticPolynomial_add, quadraticPolynomial_sum, quadraticPolynomial_mul,
      map_add, p, linearPolynomial_proj]
  rw [hpoly, Fintype.sum_sum_type] at hsum
  simp only [hrel] at hg hsum
  refine ⟨fun j => X (r j) + g (.inl j), fun t => X (north t) + X (south t) + g (.inr t),
    fun j => ?_, fun t => ?_, ?_⟩
  · convert hg (.inl j) using 1
    linear_combination ZModModule.add_self (X (r j) : MvPolynomial U (ZMod 2))
  · convert hg (.inr t) using 1
    linear_combination ZModModule.add_self (X (north t) : MvPolynomial U (ZMod 2)) +
      ZModModule.add_self (X (south t) : MvPolynomial U (ZMod 2))
  · simp only [relation, Sum.elim_inl, Sum.elim_inr] at hsum
    simp only [add_mul, Finset.sum_add_distrib] at hsum ⊢
    linear_combination hsum +
      ZModModule.add_self (∑ j, g (.inl j) * (X (r j) + X (c j)) : MvPolynomial U (ZMod 2)) +
      ZModModule.add_self
        (∑ t, g (.inr t) * (X (north t) + X (south t) + X (west t) + X (east t)) :
          MvPolynomial U (ZMod 2))

end Graph

end FarTopology.KH
