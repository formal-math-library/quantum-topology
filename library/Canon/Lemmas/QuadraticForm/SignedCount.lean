import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting the values of a quadratic form over `ZMod 2`

For a quadratic form `Q` over `ZMod 2` on a finite vector space, the *signed count* is the number
of vectors on which `Q` vanishes minus the number of vectors on which `Q` is `1`; it is the sum of
the signs `(-1) ^ Q v`. This file computes it:

* it is multiplicative for orthogonal sums (`signedCount_prod`);
* its square is the number of vectors times the signed count of the restriction of `Q` to the
  radical of the polar form (`signedCount_sq`), so it vanishes exactly when `Q` takes the
  value `1` on that radical (`signedCount_eq_zero_iff`);
* for a symplectic basis `a i`, `b i` it is `2 ^ n` times the sign of the sum of the products
  `Q (a i) * Q (b i)` (`signedCount_of_symplecticBasis`);
* it is the signed count of the form induced on a quotient by a submodule of the radical, times
  the number of elements of that submodule (`signedCount_lift`);
* it is the number of elements of `H` when the form vanishes on a submodule `H` that contains
  its own orthogonal (`signedCount_of_lagrangian`).

It also proves Arf's classification: two forms with nondegenerate polar forms on spaces with
equally many vectors are isometric as soon as their signed counts have the same sign
(`nonempty_isometryEquiv_of_signClass_eq`). The proof splits off hyperbolic planes
(`nonempty_isometryEquiv_prod_of_hyperbolicPair`) until no nonzero vector of value `0` is left,
which happens only on spaces with one or four vectors (`card_of_anisotropic`).

For forms whose polar form may be degenerate, the number of vectors, the number of vectors in the
radical of the polar form and the sign of the signed count classify
(`nonempty_isometryEquiv_of_card_ker_eq_of_signClass_eq`): the form is the orthogonal sum of its
restrictions to the radical and to a complement (`nonempty_isometryEquiv_prod_of_isCompl`), and
when it takes the value `1` on the radical the complement can be changed into one with a positive
signed count (`exists_pos_signedCount_prod`).

These are the facts behind the tests of the Arf invariant.
-/

open QuadraticMap

namespace QuadraticForm

/-- The sign `(-1) ^ a` of an element `a` of `ZMod 2`, as an integer. -/
def zmodTwoSign (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

/-- The sign of `0` is `1`. -/
theorem zmodTwoSign_zero : zmodTwoSign 0 = 1 := rfl

/-- The sign of `1` is `-1`. -/
theorem zmodTwoSign_one : zmodTwoSign 1 = -1 := rfl

/-- The sign turns sums into products. -/
theorem zmodTwoSign_add (a b : ZMod 2) : zmodTwoSign (a + b) = zmodTwoSign a * zmodTwoSign b := by
  revert a b; decide

/-- The square of a sign is `1`. -/
theorem zmodTwoSign_mul_self (a : ZMod 2) : zmodTwoSign a * zmodTwoSign a = 1 := by
  revert a; decide

/-- The sign turns finite sums into finite products. -/
theorem zmodTwoSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmodTwoSign (∑ i ∈ s, f i) = ∏ i ∈ s, zmodTwoSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmodTwoSign_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zmodTwoSign_add, ih]

/-- The sum of the signs of `x * α + y * β + x * y` over the four pairs `(x, y)`. -/
theorem sum_zmodTwoSign_plane (α β : ZMod 2) :
    ∑ p : ZMod 2 × ZMod 2, zmodTwoSign (p.1 * α + p.2 * β + p.1 * p.2) =
      2 * zmodTwoSign (α * β) := by
  revert α β; decide

/-- The class of the sign of an integer: `0` for a positive integer, `1` for a negative one and
`⊤` for zero. -/
def signClass (z : ℤ) : WithTop (ZMod 2) :=
  if 0 < z then ((0 : ZMod 2) : WithTop (ZMod 2))
  else if z < 0 then ((1 : ZMod 2) : WithTop (ZMod 2))
  else ⊤

/-- The sign class of a positive integer is `0`. -/
theorem signClass_of_pos {z : ℤ} (h : 0 < z) : signClass z = ((0 : ZMod 2) : WithTop (ZMod 2)) :=
  if_pos h

/-- The sign class of a negative integer is `1`. -/
theorem signClass_of_neg {z : ℤ} (h : z < 0) :
    signClass z = ((1 : ZMod 2) : WithTop (ZMod 2)) := by
  rw [signClass, if_neg (not_lt.mpr h.le), if_pos h]

/-- The sign class of zero is `⊤`. -/
theorem signClass_zero : signClass 0 = ⊤ := rfl

/-- Only zero has sign class `⊤`. -/
theorem signClass_eq_top_iff {z : ℤ} : signClass z = ⊤ ↔ z = 0 := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · simp [signClass_of_neg h, h.ne]
  · simp [signClass_zero]
  · simp [signClass_of_pos h, h.ne']

/-- The sign class turns products into sums, `⊤` being absorbing. -/
theorem signClass_mul (a b : ℤ) : signClass (a * b) = signClass a + signClass b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [signClass_of_neg ha, signClass_of_neg hb, signClass_of_pos (mul_pos_of_neg_of_neg ha hb),
      ← WithTop.coe_add]
    rfl
  · simp [signClass_zero]
  · rw [signClass_of_neg ha, signClass_of_pos hb, signClass_of_neg (mul_neg_of_neg_of_pos ha hb),
      ← WithTop.coe_add]
    rfl
  · simp [signClass_zero]
  · simp [signClass_zero]
  · simp [signClass_zero]
  · rw [signClass_of_pos ha, signClass_of_neg hb, signClass_of_neg (mul_neg_of_pos_of_neg ha hb),
      ← WithTop.coe_add]
    rfl
  · simp [signClass_zero]
  · rw [signClass_of_pos ha, signClass_of_pos hb, signClass_of_pos (mul_pos ha hb),
      ← WithTop.coe_add]
    rfl

/-- A positive factor does not change the sign class. -/
theorem signClass_pos_mul {a : ℤ} (ha : 0 < a) (b : ℤ) : signClass (a * b) = signClass b := by
  rw [signClass_mul, signClass_of_pos ha]
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [signClass_of_neg hb, ← WithTop.coe_add]; rfl
  · simp [signClass_zero]
  · rw [signClass_of_pos hb, ← WithTop.coe_add]; rfl

/-- The sign class of a positive multiple of the sign of `t` is `t`. -/
theorem signClass_pos_mul_zmodTwoSign {a : ℤ} (ha : 0 < a) (t : ZMod 2) :
    signClass (a * zmodTwoSign t) = (t : WithTop (ZMod 2)) := by
  rw [signClass_pos_mul ha]
  revert t
  decide

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- A quadratic form is additive on a family of pairwise orthogonal vectors. -/
theorem map_sum_of_polar_eq_zero {ι : Type*} (Q : QuadraticForm (ZMod 2) V) (s : Finset ι)
    (u : ι → V) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → polar Q (u i) (u j) = 0) :
    Q (∑ i ∈ s, u i) = ∑ i ∈ s, Q (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticMap.map_add Q, ih, add_eq_left]
    · rw [← polarBilin_apply_apply, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [polarBilin_apply_apply]
      exact h a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun hai => ha (hai ▸ hi))
    · exact fun i hi j hj hij =>
        h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij

/-- The value of a quadratic form over `ZMod 2` on a combination of vectors `a i`, `b i` that
satisfy the relations of a symplectic basis. -/
theorem apply_sum_symplectic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticForm (ZMod 2) V) (a b : ι → V)
    (haa : ∀ i j, polar Q (a i) (a j) = 0) (hbb : ∀ i j, polar Q (b i) (b j) = 0)
    (hab : ∀ i j, polar Q (a i) (b j) = if i = j then 1 else 0) (x y : ι → ZMod 2) :
    Q (∑ i, (x i • a i + y i • b i)) = ∑ i, (x i * Q (a i) + y i * Q (b i) + x i * y i) := by
  have hsq : ∀ c : ZMod 2, c * c = c := by decide
  rw [map_sum_of_polar_eq_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left,
      polar_smul_right, hab, if_pos rfl, hsq, hsq]
    simp only [smul_eq_mul, mul_one]
  · intro i _ j _ hij
    rw [polar_add_left, polar_add_right, polar_add_right]
    simp only [polar_smul_left, polar_smul_right, haa, hbb, hab, if_neg hij, smul_zero, zero_add,
      add_zero]
    rw [polar_comm, hab, if_neg (Ne.symm hij), smul_zero, smul_zero]

/-- In a module over `ZMod 2` every element is its own opposite. -/
theorem add_self_zmodTwo (v : V) : v + v = 0 := by
  rw [← two_smul (ZMod 2) v]
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, zero_smul]

/-- Over `ZMod 2` the polar form is alternating. -/
theorem polar_self_zmodTwo (Q : QuadraticForm (ZMod 2) V) (v : V) : polar Q v v = 0 := by
  rw [polar, add_self_zmodTwo, map_zero]
  generalize Q v = a
  revert a
  decide

/-- The value of a quadratic form over `ZMod 2` on `x • a + y • b + w`, for `w` orthogonal to
`a` and `b`. -/
theorem apply_hyperbolic_add (Q : QuadraticForm (ZMod 2) V) {a b w : V} (ha : Q a = 0)
    (hb : Q b = 0) (hab : polar Q a b = 1) (haw : polar Q a w = 0) (hbw : polar Q b w = 0)
    (x y : ZMod 2) : Q (x • a + y • b + w) = x * y + Q w := by
  rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, polar_add_left, polar_smul_left,
    polar_smul_left, polar_smul_left, polar_smul_right, QuadraticMap.map_smul,
    QuadraticMap.map_smul, ha, hb, hab, haw, hbw]
  simp

/-- Splitting off a hyperbolic plane: if `Q a = Q b = 0` and `polar Q a b = 1`, then `Q` is
isometric to the orthogonal sum of the form `x * y` on the plane and of the restriction of `Q` to
the vectors orthogonal to `a` and `b`. -/
theorem nonempty_isometryEquiv_prod_of_hyperbolicPair (Q : QuadraticForm (ZMod 2) V) {a b : V}
    (ha : Q a = 0) (hb : Q b = 0) (hab : polar Q a b = 1) :
    Nonempty (((QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) 1).prod
      (Q.comp
        (LinearMap.ker (Q.polarBilin a) ⊓ LinearMap.ker (Q.polarBilin b)).subtype)).IsometryEquiv
          Q) := by
  set K : Submodule (ZMod 2) V := LinearMap.ker (Q.polarBilin a) ⊓ LinearMap.ker (Q.polarBilin b)
    with hK
  have hmem : ∀ w : V, w ∈ K ↔ polar Q a w = 0 ∧ polar Q b w = 0 := fun w => by
    rw [hK, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, polarBilin_apply_apply,
      polarBilin_apply_apply]
  have hKa : ∀ w : K, polar Q a w = 0 := fun w => ((hmem w).1 w.2).1
  have hKb : ∀ w : K, polar Q b w = 0 := fun w => ((hmem w).1 w.2).2
  have hba : polar Q b a = 1 := by rw [polar_comm, hab]
  let φ : ((Fin 2 → ZMod 2) × K) →ₗ[ZMod 2] V :=
    ((LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 => ZMod 2) 0).smulRight a +
      (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 => ZMod 2) 1).smulRight b).coprod
      K.subtype
  have hφ : ∀ p : (Fin 2 → ZMod 2) × K, φ p = p.1 0 • a + p.1 1 • b + (p.2 : V) := fun p => rfl
  have hpa : ∀ p : (Fin 2 → ZMod 2) × K, polar Q a (φ p) = p.1 1 := fun p => by
    rw [hφ, polar_add_right, polar_add_right, polar_smul_right, polar_smul_right,
      polar_self_zmodTwo, hab, hKa]
    simp
  have hpb : ∀ p : (Fin 2 → ZMod 2) × K, polar Q b (φ p) = p.1 0 := fun p => by
    rw [hφ, polar_add_right, polar_add_right, polar_smul_right, polar_smul_right,
      polar_self_zmodTwo, hba, hKb]
    simp
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h1 : p.1 1 = 0 := by rw [← hpa, hp, polar_zero_right]
    have h0 : p.1 0 = 0 := by rw [← hpb, hp, polar_zero_right]
    have h2 : (p.2 : V) = 0 := by
      have := hφ p
      rw [hp, h0, h1, zero_smul, zero_smul, zero_add, zero_add] at this
      exact this.symm
    refine Prod.ext ?_ (Subtype.ext h2)
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hsurj : Function.Surjective φ := by
    intro v
    have hw : v - polar Q b v • a - polar Q a v • b ∈ K := by
      refine (hmem _).2 ⟨?_, ?_⟩
      · rw [polar_sub_right, polar_sub_right, polar_smul_right, polar_smul_right,
          polar_self_zmodTwo, hab]
        simp
      · rw [polar_sub_right, polar_sub_right, polar_smul_right, polar_smul_right,
          polar_self_zmodTwo, hba]
        simp
    refine ⟨(![polar Q b v, polar Q a v], ⟨_, hw⟩), ?_⟩
    rw [hφ]
    simp
  refine ⟨{ LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩ with map_app' := ?_ }⟩
  intro p
  show Q (φ p) = _
  rw [hφ, apply_hyperbolic_add Q ha hb hab (hKa p.2) (hKb p.2), QuadraticMap.prod_apply,
    QuadraticMap.proj_apply]
  rfl

/-- Splitting off the radical: `Q` is isometric to the orthogonal sum of its restrictions to the
radical of the polar form and to a complement of the radical. -/
theorem nonempty_isometryEquiv_prod_of_isCompl (Q : QuadraticForm (ZMod 2) V)
    {C : Submodule (ZMod 2) V} (hC : IsCompl (LinearMap.ker Q.polarBilin) C) :
    Nonempty (((Q.comp (LinearMap.ker Q.polarBilin).subtype).prod
      (Q.comp C.subtype)).IsometryEquiv Q) := by
  refine ⟨{ Submodule.prodEquivOfIsCompl _ _ hC with map_app' := ?_ }⟩
  rintro ⟨r, c⟩
  have h1 : polar Q (r : V) (c : V) = 0 := by
    have h2 := r.2
    rw [LinearMap.mem_ker] at h2
    rw [← polarBilin_apply_apply, h2, LinearMap.zero_apply]
  show Q ((r : V) + (c : V)) = Q r + Q c
  rw [QuadraticMap.map_add Q, h1, add_zero]

/-- The restriction of `Q` to a complement of the radical of the polar form has a nondegenerate
polar form. -/
theorem nondegenerate_comp_subtype_of_isCompl (Q : QuadraticForm (ZMod 2) V)
    {C : Submodule (ZMod 2) V} (hC : IsCompl (LinearMap.ker Q.polarBilin) C) :
    ∀ x : C, (∀ y : C, polar (Q.comp C.subtype) x y = 0) → x = 0 := by
  intro x hx
  have h1 : (x : V) ∈ LinearMap.ker Q.polarBilin := by
    rw [LinearMap.mem_ker]
    ext v
    have hv : v ∈ LinearMap.ker Q.polarBilin ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨r, hr, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
    rw [LinearMap.mem_ker] at hr
    have h2 : polar Q (x : V) r = 0 := by
      rw [polar_comm, ← polarBilin_apply_apply, hr, LinearMap.zero_apply]
    have h3 : polar Q (x : V) c = 0 := hx ⟨c, hc⟩
    rw [polarBilin_apply_apply, polar_add_right, h2, h3, add_zero, LinearMap.zero_apply]
  have h2 : (x : V) ∈ LinearMap.ker Q.polarBilin ⊓ C := ⟨h1, x.2⟩
  rw [hC.inf_eq_bot] at h2
  exact Subtype.ext ((Submodule.mem_bot _).1 h2)

/-- A form with vanishing polar form that takes the value `1` at `u₁` is isometric to the
orthogonal sum of the zero form on the set of its zeros and of the form `x²` on a line. -/
theorem exists_isometryEquiv_zero_prod_sq (P : QuadraticForm (ZMod 2) V)
    (hP : ∀ x y, polar P x y = 0) {u₁ : V} (hu₁ : P u₁ = 1) :
    ∃ N : Submodule (ZMod 2) V, Nonempty (((0 : QuadraticForm (ZMod 2) N).prod
      (QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2))).IsometryEquiv P) := by
  have hadd : ∀ x y, P (x + y) = P x + P y := fun x y => by
    rw [QuadraticMap.map_add P, hP, add_zero]
  have hsmul : ∀ (c : ZMod 2) (x : V), P (c • x) = c * P x := fun c x => by
    rw [QuadraticMap.map_smul, smul_eq_mul]
    revert c
    generalize P x = a
    revert a
    decide
  let N : Submodule (ZMod 2) V :=
    { carrier := {u | P u = 0}
      add_mem' := fun {a b} ha hb => by
        show P (a + b) = 0
        rw [hadd, ha, hb, add_zero]
      zero_mem' := map_zero P
      smul_mem' := fun c x hx => by
        show P (c • x) = 0
        rw [hsmul, hx, mul_zero] }
  have hN : ∀ n : N, P (n : V) = 0 := fun n => n.2
  let φ : (N × ZMod 2) →ₗ[ZMod 2] V :=
    N.subtype.coprod (LinearMap.toSpanSingleton (ZMod 2) V u₁)
  have hφ : ∀ p : N × ZMod 2, φ p = (p.1 : V) + p.2 • u₁ := fun p => rfl
  have hPφ : ∀ p : N × ZMod 2, P (φ p) = p.2 := fun p => by
    rw [hφ, hadd, hsmul, hN, hu₁, zero_add, mul_one]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h2 : p.2 = 0 := by rw [← hPφ, hp, map_zero]
    have h1 : (p.1 : V) = 0 := by
      have := hφ p
      rw [hp, h2, zero_smul, add_zero] at this
      exact this.symm
    exact Prod.ext (Subtype.ext h1) h2
  have hsurj : Function.Surjective φ := by
    intro v
    have hv : P (v + P v • u₁) = 0 := by
      rw [hadd, hsmul, hu₁, mul_one]
      generalize P v = a
      revert a
      decide
    refine ⟨(⟨v + P v • u₁, hv⟩, P v), ?_⟩
    rw [hφ]
    show v + P v • u₁ + P v • u₁ = v
    rw [add_assoc, add_self_zmodTwo, add_zero]
  refine ⟨N, ⟨{ LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩ with map_app' := ?_ }⟩⟩
  intro p
  show P (φ p) = _
  rw [hPφ, QuadraticMap.prod_apply, _root_.zero_apply, zero_add, QuadraticMap.sq_apply]
  generalize p.2 = a
  revert a
  decide

variable [Fintype V]

/-- The number of zeros of a quadratic form over `ZMod 2` minus the number of its ones. -/
def signedCount (Q : QuadraticForm (ZMod 2) V) : ℤ := ∑ v, zmodTwoSign (Q v)

/-- The signed count is the number of zeros minus the number of ones. -/
theorem signedCount_eq_card_sub_card (Q : QuadraticForm (ZMod 2) V) :
    signedCount Q = ((Finset.univ.filter fun v => Q v = 0).card : ℤ) -
      ((Finset.univ.filter fun v => Q v = 1).card : ℤ) := by
  have h1 : (Finset.univ.filter fun v => Q v = 1) = Finset.univ.filter fun v => ¬ Q v = 0 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize Q v = a
    revert a; decide
  rw [h1, signedCount]
  simp only [zmodTwoSign]
  rw [Finset.sum_ite]
  simp
  ring

/-- The value taken by the majority of the vectors, or `⊤` if there is none, is the sign class of
the signed count. -/
theorem majority_eq_signClass (Q : QuadraticForm (ZMod 2) V) :
    (if (Finset.univ.filter fun v => Q v = 1).card < (Finset.univ.filter fun v => Q v = 0).card
      then ((0 : ZMod 2) : WithTop (ZMod 2))
      else if (Finset.univ.filter fun v => Q v = 0).card <
        (Finset.univ.filter fun v => Q v = 1).card
      then ((1 : ZMod 2) : WithTop (ZMod 2))
      else ⊤) = signClass (signedCount Q) := by
  rw [signClass, signedCount_eq_card_sub_card]
  simp only [sub_pos, sub_neg, Nat.cast_lt]

/-- The signed count is multiplicative for orthogonal sums. -/
theorem signedCount_prod {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (Q₁ : QuadraticForm (ZMod 2) V) (Q₂ : QuadraticForm (ZMod 2) W) :
    signedCount (Q₁.prod Q₂) = signedCount Q₁ * signedCount Q₂ := by
  simp only [signedCount, QuadraticMap.prod_apply, zmodTwoSign_add]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- The signed count is unchanged by a bijection that carries one form to the other. -/
theorem signedCount_congr {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (Q₁ : QuadraticForm (ZMod 2) V) (Q₂ : QuadraticForm (ZMod 2) W) (e : V ≃ W)
    (h : ∀ v, Q₂ (e v) = Q₁ v) : signedCount Q₁ = signedCount Q₂ := by
  simp only [signedCount]
  exact Fintype.sum_equiv e _ _ fun v => by rw [h]

/-- Translating by a vector of the radical of the polar form on which the form is `1` reverses
every value, so the signed count of a form that is not proper vanishes. -/
theorem signedCount_eq_zero_of_not_proper (Q : QuadraticForm (ZMod 2) V) (r : V)
    (hr : ∀ v, polar Q r v = 0) (hQr : Q r = 1) : signedCount Q = 0 := by
  have h : signedCount Q = - signedCount Q := by
    simp only [signedCount]
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.addLeft r) _ _ fun v => ?_
    have hv : Q (r + v) = Q v + 1 := by
      have := hr v
      rw [polar] at this
      have h2 : Q (r + v) = Q r + Q v := by linear_combination this
      rw [h2, hQr, add_comm]
    simp only [Equiv.coe_addLeft, hv, zmodTwoSign_add, zmodTwoSign_one]
    ring
  omega

omit [Module (ZMod 2) V] in
/-- The sum of the signs of the values of an additive map to `ZMod 2` that takes the value `1`
vanishes. -/
theorem sum_zmodTwoSign_eq_zero (f : V → ZMod 2) (hf : ∀ x y, f (x + y) = f x + f y) (v₀ : V)
    (h₀ : f v₀ = 1) : ∑ v, zmodTwoSign (f v) = 0 := by
  have h : ∑ v, zmodTwoSign (f v) = - ∑ v, zmodTwoSign (f v) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.addLeft v₀) _ _ fun v => ?_
    simp only [Equiv.coe_addLeft, hf, h₀, zmodTwoSign_add, zmodTwoSign_one]
    ring
  omega

/-- The square of the signed count is the number of vectors times the signed count of the
restriction of the form to the radical of its polar form. -/
theorem signedCount_sq (Q : QuadraticForm (ZMod 2) V)
    [DecidablePred fun u : V => ∀ v, polar Q u v = 0] :
    signedCount Q ^ 2 = Fintype.card V *
      ∑ u ∈ Finset.univ.filter (fun u : V => ∀ v, polar Q u v = 0), zmodTwoSign (Q u) := by
  have key : ∀ u : V, ∑ v, zmodTwoSign (polar Q u v) =
      if ∀ v, polar Q u v = 0 then (Fintype.card V : ℤ) else 0 := by
    intro u
    split_ifs with hu
    · simp [hu, zmodTwoSign_zero]
    · obtain ⟨v₀, hv₀⟩ := not_forall.mp hu
      refine sum_zmodTwoSign_eq_zero (fun v => polar Q u v) (fun x y => polar_add_right Q u x y)
        v₀ ?_
      generalize polar Q u v₀ = a at hv₀
      revert a; decide
  calc signedCount Q ^ 2 = ∑ v, ∑ w, zmodTwoSign (Q v) * zmodTwoSign (Q w) := by
        rw [pow_two, signedCount, Finset.sum_mul_sum]
    _ = ∑ v, ∑ u, zmodTwoSign (Q v) * zmodTwoSign (Q (v + u)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        exact (Fintype.sum_equiv (Equiv.addLeft v) _ _ fun u => rfl).symm
    _ = ∑ v, ∑ u, zmodTwoSign (Q u) * zmodTwoSign (polar Q u v) := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
        have h2 : Q (v + u) = Q v + Q u + polar Q u v := by
          rw [polar, add_comm u v]; ring
        rw [h2, zmodTwoSign_add, zmodTwoSign_add, ← mul_assoc, ← mul_assoc, zmodTwoSign_mul_self,
          one_mul]
    _ = ∑ u, zmodTwoSign (Q u) * ∑ v, zmodTwoSign (polar Q u v) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = _ := by
        simp only [key, mul_ite, mul_zero]
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring

/-- For a proper form, one that vanishes on the radical of its polar form, the square of the
signed count is the number of vectors times the number of vectors of that radical. -/
theorem signedCount_sq_of_proper (Q : QuadraticForm (ZMod 2) V)
    [DecidablePred fun u : V => ∀ v, polar Q u v = 0]
    (h : ∀ r, (∀ v, polar Q r v = 0) → Q r = 0) :
    signedCount Q ^ 2 = Fintype.card V *
      (Finset.univ.filter (fun u : V => ∀ v, polar Q u v = 0)).card := by
  rw [signedCount_sq, Finset.sum_congr rfl fun u hu => by
    rw [h u (Finset.mem_filter.mp hu).2, zmodTwoSign_zero]]
  simp

/-- The signed count vanishes exactly for the forms that are not proper: those that take the
value `1` somewhere on the radical of the polar form. -/
theorem signedCount_eq_zero_iff (Q : QuadraticForm (ZMod 2) V) :
    signedCount Q = 0 ↔ ∃ r, (∀ v, polar Q r v = 0) ∧ Q r = 1 := by
  classical
  refine ⟨fun h0 => ?_, fun ⟨r, hr, hQr⟩ => signedCount_eq_zero_of_not_proper Q r hr hQr⟩
  by_contra hne
  have hproper : ∀ r, (∀ v, polar Q r v = 0) → Q r = 0 := by
    intro r hr
    by_contra hQr
    refine hne ⟨r, hr, ?_⟩
    generalize Q r = a at hQr
    revert a; decide
  have hsq := signedCount_sq_of_proper Q hproper
  rw [h0] at hsq
  have hV : 0 < Fintype.card V := Fintype.card_pos
  have hR : 0 < (Finset.univ.filter (fun u : V => ∀ v, polar Q u v = 0)).card :=
    Finset.card_pos.mpr ⟨0, by simp⟩
  have : (0 : ℤ) < Fintype.card V *
      (Finset.univ.filter (fun u : V => ∀ v, polar Q u v = 0)).card := by positivity
  omega

/-- The signed count of a quadratic form over `ZMod 2` in terms of a symplectic basis. -/
theorem signedCount_of_symplecticBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticForm (ZMod 2) V) (B : Module.Basis (ι ⊕ ι) (ZMod 2) V)
    (haa : ∀ i j, polar Q (B (Sum.inl i)) (B (Sum.inl j)) = 0)
    (hbb : ∀ i j, polar Q (B (Sum.inr i)) (B (Sum.inr j)) = 0)
    (hab : ∀ i j, polar Q (B (Sum.inl i)) (B (Sum.inr j)) = if i = j then 1 else 0) :
    signedCount Q = 2 ^ Fintype.card ι *
      zmodTwoSign (∑ i, Q (B (Sum.inl i)) * Q (B (Sum.inr i))) := by
  let e₀ : (ι → ZMod 2 × ZMod 2) ≃ (ι ⊕ ι → ZMod 2) :=
    { toFun := fun d => Sum.elim (fun i => (d i).1) (fun i => (d i).2)
      invFun := fun c i => (c (Sum.inl i), c (Sum.inr i))
      left_inv := fun d => rfl
      right_inv := fun c => by ext (i | i) <;> rfl }
  let e : (ι → ZMod 2 × ZMod 2) ≃ V := e₀.trans B.equivFun.symm.toEquiv
  have he : ∀ d : ι → ZMod 2 × ZMod 2, e d =
      ∑ i, ((d i).1 • B (Sum.inl i) + (d i).2 • B (Sum.inr i)) := by
    intro d
    change B.equivFun.symm (e₀ d) = _
    rw [Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]
    rfl
  calc signedCount Q = ∑ d : ι → ZMod 2 × ZMod 2, zmodTwoSign (Q (e d)) :=
        (Fintype.sum_equiv e _ _ fun d => rfl).symm
    _ = ∑ d : ι → ZMod 2 × ZMod 2, ∏ i, zmodTwoSign ((d i).1 * Q (B (Sum.inl i)) +
          (d i).2 * Q (B (Sum.inr i)) + (d i).1 * (d i).2) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [he, apply_sum_symplectic Q _ _ haa hbb hab, zmodTwoSign_sum]
    _ = ∏ i, ∑ p : ZMod 2 × ZMod 2, zmodTwoSign (p.1 * Q (B (Sum.inl i)) +
          p.2 * Q (B (Sum.inr i)) + p.1 * p.2) :=
        (Fintype.prod_sum fun i (p : ZMod 2 × ZMod 2) => zmodTwoSign (p.1 * Q (B (Sum.inl i)) +
          p.2 * Q (B (Sum.inr i)) + p.1 * p.2)).symm
    _ = _ := by
        simp only [sum_zmodTwoSign_plane, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, zmodTwoSign_sum]

/-- The signed count of a form is the number of elements of a submodule of its radical times the
signed count of the form induced on the quotient. -/
theorem signedCount_lift (Q : QuadraticForm (ZMod 2) V) (N : Submodule (ZMod 2) V)
    (hN : N ≤ Q.radical) [Fintype (V ⧸ N)] :
    signedCount Q = Nat.card N * signedCount (Q.lift N hN) := by
  classical
  have hfib : ∀ x : V ⧸ N,
      (Finset.univ.filter fun v : V => (Submodule.Quotient.mk v : V ⧸ N) = x).card =
        Nat.card N := by
    intro x
    obtain ⟨v₀, rfl⟩ := Submodule.Quotient.mk_surjective N x
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    refine Fintype.card_congr
      ⟨fun v => ⟨v.1 - v₀, (Submodule.Quotient.eq N).mp v.2⟩,
        fun n => ⟨n.1 + v₀, ?_⟩, fun v => ?_, fun n => ?_⟩
    · rw [Submodule.Quotient.eq]
      simp
    · simp
    · simp
  calc signedCount Q = ∑ v, zmodTwoSign (Q.lift N hN (Submodule.Quotient.mk v)) := rfl
    _ = ∑ x : V ⧸ N, ∑ v ∈ Finset.univ.filter
          (fun v : V => (Submodule.Quotient.mk v : V ⧸ N) = x),
          zmodTwoSign (Q.lift N hN (Submodule.Quotient.mk v)) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ x : V ⧸ N, (Nat.card N : ℤ) * zmodTwoSign (Q.lift N hN x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2],
          Finset.sum_const, hfib, nsmul_eq_mul]
    _ = _ := by rw [signedCount, Finset.mul_sum]

/-- A form that vanishes on a submodule `H` containing every vector orthogonal to `H` for the
polar form has signed count the number of elements of `H`. -/
theorem signedCount_of_lagrangian (Q : QuadraticForm (ZMod 2) V) (H : Submodule (ZMod 2) V)
    (hQ : ∀ h ∈ H, Q h = 0) (hH : ∀ v, (∀ h ∈ H, polar Q v h = 0) → v ∈ H) :
    signedCount Q = Nat.card H := by
  classical
  have key : ∀ v : V, ∑ h : H, zmodTwoSign (polar Q v h) =
      if v ∈ H then (Nat.card H : ℤ) else 0 := by
    intro v
    split_ifs with hv
    · have h0 : ∀ h : H, polar Q v h = 0 := fun h => by
        rw [polar, hQ _ (H.add_mem hv h.2), hQ v hv, hQ h h.2]
        simp
      simp [h0, zmodTwoSign_zero, Nat.card_eq_fintype_card]
    · obtain ⟨h₀, hh₀, hne⟩ : ∃ h ∈ H, polar Q v h ≠ 0 := by
        by_contra hcon
        exact hv (hH v fun h hh => by_contra fun hne => hcon ⟨h, hh, hne⟩)
      refine sum_zmodTwoSign_eq_zero (fun h : H => polar Q v h)
        (fun x y => polar_add_right Q v x y) ⟨h₀, hh₀⟩ ?_
      show polar Q v h₀ = 1
      generalize polar Q v h₀ = a at hne
      revert a
      decide
  have h1 : (Nat.card H : ℤ) * signedCount Q = ∑ h : H, ∑ v, zmodTwoSign (Q (v + h)) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun h _ => ?_
    exact (Fintype.sum_equiv (Equiv.addRight (h : V)) _ _ fun v => rfl).symm
  have h2 : ∑ h : H, ∑ v, zmodTwoSign (Q (v + h)) =
      ∑ v, zmodTwoSign (Q v) * ∑ h : H, zmodTwoSign (polar Q v h) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have h3 : Q (v + h) = Q v + Q h + polar Q v h := by
      rw [polar]
      ring
    rw [h3, hQ h h.2, add_zero, zmodTwoSign_add]
  have h3 : ∑ v, zmodTwoSign (Q v) * ∑ h : H, zmodTwoSign (polar Q v h) =
      (Nat.card H : ℤ) * Nat.card H := by
    simp only [key, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_congr rfl fun v hv => by
      rw [hQ v (Finset.mem_filter.mp hv).2, zmodTwoSign_zero, one_mul], Finset.sum_const,
      nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpos : (0 : ℤ) < Nat.card H := by exact_mod_cast Nat.card_pos
  exact mul_left_cancel₀ hpos.ne' (h1.trans (h2.trans h3))

/-- The signed count of the form `x * y` on the plane is `2`. -/
theorem signedCount_proj_zero_one :
    signedCount (QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) 1) = 2 := by
  decide

/-- The signed count of a nondegenerate form has square the number of vectors. -/
theorem signedCount_sq_of_nondegenerate (Q : QuadraticForm (ZMod 2) V)
    (hQ : ∀ x, (∀ y, polar Q x y = 0) → x = 0) : signedCount Q ^ 2 = Fintype.card V := by
  classical
  rw [signedCount_sq_of_proper Q fun r hr => by rw [hQ r hr, map_zero]]
  have h1 : (Finset.univ.filter fun u : V => ∀ v, polar Q u v = 0) = {0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hQ u, fun h v => by rw [h, polar_zero_left]⟩
  rw [h1]
  simp

/-- The signed count of a form without nonzero vectors of value `0`. -/
theorem signedCount_of_anisotropic (Q : QuadraticForm (ZMod 2) V)
    (hQ : ∀ a, a ≠ 0 → Q a ≠ 0) : signedCount Q = 2 - Fintype.card V := by
  classical
  rw [signedCount, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : V)), map_zero,
    zmodTwoSign_zero, Finset.sum_congr rfl fun v hv => by
      have h1 : Q v = 1 := by
        have := hQ v (Finset.ne_of_mem_erase hv)
        generalize Q v = a at this
        revert a
        decide
      rw [h1, zmodTwoSign_one]]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  simp only [smul_neg, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hpos]
  ring

/-- A nondegenerate form without nonzero vectors of value `0` lives on a space with one or four
vectors. -/
theorem card_of_anisotropic (Q : QuadraticForm (ZMod 2) V)
    (hnd : ∀ x, (∀ y, polar Q x y = 0) → x = 0) (hQ : ∀ a, a ≠ 0 → Q a ≠ 0) :
    Fintype.card V = 1 ∨ Fintype.card V = 4 := by
  have h1 := signedCount_sq_of_nondegenerate Q hnd
  rw [signedCount_of_anisotropic Q hQ] at h1
  have h2 : ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 4) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · left
    omega
  · right
    omega

omit [Fintype V] in
/-- The polar form of an orthogonal sum. -/
theorem polar_prod {W₁ W₂ : Type*} [AddCommGroup W₁] [Module (ZMod 2) W₁] [AddCommGroup W₂]
    [Module (ZMod 2) W₂] (Q₁ : QuadraticForm (ZMod 2) W₁) (Q₂ : QuadraticForm (ZMod 2) W₂)
    (u v : W₁ × W₂) :
    polar (Q₁.prod Q₂) u v = polar Q₁ u.1 v.1 + polar Q₂ u.2 v.2 := by
  simp only [polar, QuadraticMap.prod_apply, Prod.fst_add, Prod.snd_add]
  ring

omit [Fintype V] in
/-- If a form with nondegenerate polar form is isometric to an orthogonal sum, the second summand
has a nondegenerate polar form. -/
theorem nondegenerate_snd_of_isometryEquiv_prod {W₁ W₂ : Type*} [AddCommGroup W₁]
    [Module (ZMod 2) W₁] [AddCommGroup W₂] [Module (ZMod 2) W₂]
    {Q₁ : QuadraticForm (ZMod 2) W₁} {Q₂ : QuadraticForm (ZMod 2) W₂}
    {Q : QuadraticForm (ZMod 2) V} (e : (Q₁.prod Q₂).IsometryEquiv Q)
    (hQ : ∀ x, (∀ y, polar Q x y = 0) → x = 0) :
    ∀ x, (∀ y, polar Q₂ x y = 0) → x = 0 := by
  intro x hx
  have h0 : e (0, x) = 0 := by
    refine hQ _ fun y => ?_
    obtain ⟨p, rfl⟩ := e.surjective y
    have h1 : polar Q (e (0, x)) (e p) = polar (Q₁.prod Q₂) (0, x) p := by
      simp only [polar, ← map_add, IsometryEquiv.map_app]
    show polar Q (e (0, x)) (e p) = 0
    rw [h1, polar_prod, polar_zero_left, hx, add_zero]
  have h1 : ((0 : W₁), x) = 0 := e.injective (h0.trans (map_zero e).symm)
  exact (Prod.ext_iff.mp h1).2

omit [Fintype V] in
/-- A form with nondegenerate polar form that vanishes at a nonzero vector splits off a
hyperbolic plane, and the complement has a nondegenerate polar form. -/
theorem exists_split_of_isotropic (Q : QuadraticForm (ZMod 2) V)
    (hnd : ∀ x, (∀ y, polar Q x y = 0) → x = 0) {a : V} (ha0 : a ≠ 0) (ha : Q a = 0) :
    ∃ K : Submodule (ZMod 2) V,
      Nonempty (((QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) (0 : Fin 2) 1).prod
        (Q.comp K.subtype)).IsometryEquiv Q) ∧
      ∀ x : K, (∀ y : K, polar (Q.comp K.subtype) x y = 0) → x = 0 := by
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, polar Q a b₀ ≠ 0 := by
    by_contra h
    exact ha0 (hnd a fun y => by_contra fun hy => h ⟨y, hy⟩)
  have hb₀' : polar Q a b₀ = 1 := by
    generalize polar Q a b₀ = c at hb₀
    revert c
    decide
  obtain ⟨b, hb, hab⟩ : ∃ b, Q b = 0 ∧ polar Q a b = 1 := by
    by_cases h : Q b₀ = 0
    · exact ⟨b₀, h, hb₀'⟩
    · have h1 : Q b₀ = 1 := by
        generalize Q b₀ = c at h
        revert c
        decide
      refine ⟨b₀ + a, ?_, ?_⟩
      · rw [QuadraticMap.map_add Q, ha, polar_comm, hb₀', h1]
        decide
      · rw [polar_add_right, polar_self_zmodTwo, hb₀', add_zero]
  obtain ⟨e⟩ := nonempty_isometryEquiv_prod_of_hyperbolicPair Q ha hb hab
  exact ⟨_, ⟨e⟩, nondegenerate_snd_of_isometryEquiv_prod e hnd⟩

/-- A form with nondegenerate polar form that vanishes at a nonzero vector and one that does not,
on spaces with equally many vectors, have different signs of the signed count. -/
theorem signClass_ne_of_isotropic_of_anisotropic {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] (Q : QuadraticForm (ZMod 2) V)
    (Q' : QuadraticForm (ZMod 2) W) (hQ : ∀ x, (∀ y, polar Q x y = 0) → x = 0)
    (hQ' : ∀ x, (∀ y, polar Q' x y = 0) → x = 0) (hcard : Fintype.card V = Fintype.card W)
    {a : V} (ha0 : a ≠ 0) (ha : Q a = 0) (hW : ∀ a', a' ≠ 0 → Q' a' ≠ 0) :
    signClass (signedCount Q) ≠ signClass (signedCount Q') := by
  classical
  rcases card_of_anisotropic Q' hQ' hW with h1 | h4
  · exfalso
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ha0 (Subsingleton.elim a 0)
  · have hs' : signedCount Q' = -2 := by
      rw [signedCount_of_anisotropic Q' hW, h4]
      norm_num
    have hsq := signedCount_sq_of_nondegenerate Q hQ
    rw [hcard, h4] at hsq
    have hz : 1 < (Finset.univ.filter fun v => Q v = 0).card :=
      Finset.one_lt_card.mpr ⟨0, by simp, a, by simp [ha], fun h => ha0 h.symm⟩
    have hadd : (Finset.univ.filter fun v => Q v = 0).card +
        (Finset.univ.filter fun v => Q v = 1).card = Fintype.card V := by
      have h1 : (Finset.univ.filter fun v => Q v = 1) = Finset.univ.filter fun v => ¬ Q v = 0 := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        generalize Q v = c
        revert c
        decide
      rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have hs := signedCount_eq_card_sub_card Q
    have hpos : 0 < signedCount Q := by
      have h2 : (signedCount Q - 2) * (signedCount Q + 2) = 0 := by
        have : signedCount Q ^ 2 = 4 := by exact_mod_cast hsq
        linear_combination this
      rcases mul_eq_zero.mp h2 with h | h
      · omega
      · exfalso
        rw [hcard, h4] at hadd
        omega
    rw [hs', signClass_of_pos hpos, signClass_of_neg (by norm_num)]
    decide

/-- Vector spaces over `ZMod 2` with equally many elements have the same dimension. -/
theorem finrank_eq_of_card_eq {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (h : Fintype.card V = Fintype.card W) :
    Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) W := by
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
  have h2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
  rw [ZMod.card] at h1 h2
  exact Nat.pow_right_injective (le_refl 2) (h1.symm.trans (h.trans h2))

/-- **Classification** (Arf). Two quadratic forms over `ZMod 2` with nondegenerate polar forms,
on finite spaces with equally many vectors, are isometric as soon as their signed counts have the
same sign. -/
theorem nonempty_isometryEquiv_of_signClass_eq {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] (Q : QuadraticForm (ZMod 2) V)
    (Q' : QuadraticForm (ZMod 2) W) (hQ : ∀ x, (∀ y, polar Q x y = 0) → x = 0)
    (hQ' : ∀ x, (∀ y, polar Q' x y = 0) → x = 0) (hcard : Fintype.card V = Fintype.card W)
    (h : signClass (signedCount Q) = signClass (signedCount Q')) :
    Nonempty (Q.IsometryEquiv Q') := by
  classical
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V W with
  | _ n ih =>
    by_cases hV : ∃ a, a ≠ 0 ∧ Q a = 0
    · obtain ⟨a, ha0, ha⟩ := hV
      by_cases hW : ∃ a', a' ≠ 0 ∧ Q' a' = 0
      · obtain ⟨a', ha0', ha'⟩ := hW
        obtain ⟨K, ⟨e⟩, hK⟩ := exists_split_of_isotropic Q hQ ha0 ha
        obtain ⟨K', ⟨e'⟩, hK'⟩ := exists_split_of_isotropic Q' hQ' ha0' ha'
        have hc : Fintype.card V = 4 * Fintype.card K := by
          rw [← Fintype.card_congr e.toEquiv, Fintype.card_prod]
          simp
        have hc' : Fintype.card W = 4 * Fintype.card K' := by
          rw [← Fintype.card_congr e'.toEquiv, Fintype.card_prod]
          simp
        have hs : signedCount Q = 2 * signedCount (Q.comp K.subtype) := by
          rw [← signedCount_congr _ _ e.toEquiv fun v => e.map_app v, signedCount_prod,
            signedCount_proj_zero_one]
        have hs' : signedCount Q' = 2 * signedCount (Q'.comp K'.subtype) := by
          rw [← signedCount_congr _ _ e'.toEquiv fun v => e'.map_app v, signedCount_prod,
            signedCount_proj_zero_one]
        have hcK : Fintype.card K = Fintype.card K' := by omega
        have hsK : signClass (signedCount (Q.comp K.subtype)) =
            signClass (signedCount (Q'.comp K'.subtype)) := by
          rw [← signClass_pos_mul two_pos, ← hs, h, hs', signClass_pos_mul two_pos]
        have hlt : Fintype.card K < n := by
          have : 0 < Fintype.card K := Fintype.card_pos
          omega
        obtain ⟨e₁⟩ := ih (Fintype.card K) hlt (Q.comp K.subtype) (Q'.comp K'.subtype) hK hK'
          hcK hsK rfl
        exact ⟨e.symm.trans ((IsometryEquiv.prod (IsometryEquiv.refl _) e₁).trans e')⟩
      · exact absurd h (signClass_ne_of_isotropic_of_anisotropic Q Q' hQ hQ' hcard ha0 ha
          fun a' ha0' ha' => hW ⟨a', ha0', ha'⟩)
    · by_cases hW : ∃ a', a' ≠ 0 ∧ Q' a' = 0
      · obtain ⟨a', ha0', ha'⟩ := hW
        exact absurd h.symm (signClass_ne_of_isotropic_of_anisotropic Q' Q hQ' hQ hcard.symm ha0'
          ha' fun a ha0 ha => hV ⟨a, ha0, ha⟩)
      · have hfr : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) W :=
          finrank_eq_of_card_eq hcard
        refine ⟨{ LinearEquiv.ofFinrankEq V W hfr with map_app' := fun v => ?_ }⟩
        show Q' (LinearEquiv.ofFinrankEq V W hfr v) = Q v
        by_cases hv : v = 0
        · rw [hv, map_zero, map_zero, map_zero]
        · have h1 : Q v = 1 := by
            have : Q v ≠ 0 := fun h0 => hV ⟨v, hv, h0⟩
            generalize Q v = c at this
            revert c
            decide
          have h2 : Q' (LinearEquiv.ofFinrankEq V W hfr v) = 1 := by
            have : Q' (LinearEquiv.ofFinrankEq V W hfr v) ≠ 0 := fun h0 =>
              hW ⟨_, fun h => hv ((LinearEquiv.map_eq_zero_iff _).mp h), h0⟩
            generalize Q' (LinearEquiv.ofFinrankEq V W hfr v) = c at this
            revert c
            decide
          rw [h1, h2]

/-- Two forms with vanishing polar forms, on spaces with equally many vectors, are isometric as
soon as both vanish or neither does. -/
theorem nonempty_isometryEquiv_of_polar_eq_zero {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] (P : QuadraticForm (ZMod 2) V)
    (P' : QuadraticForm (ZMod 2) W) (hP : ∀ x y, polar P x y = 0)
    (hP' : ∀ x y, polar P' x y = 0) (hcard : Fintype.card V = Fintype.card W)
    (h : (∀ v, P v = 0) ↔ ∀ w, P' w = 0) : Nonempty (P.IsometryEquiv P') := by
  classical
  by_cases h0 : ∀ v, P v = 0
  · have h0' := h.1 h0
    exact ⟨{ LinearEquiv.ofFinrankEq V W (finrank_eq_of_card_eq hcard) with
      map_app' := fun v => (h0' _).trans (h0 v).symm }⟩
  · have h0' : ¬ ∀ w, P' w = 0 := fun h1 => h0 (h.2 h1)
    obtain ⟨u₁, hu₁⟩ : ∃ u₁, P u₁ = 1 := by
      by_contra hcon
      refine h0 fun v => ?_
      have : P v ≠ 1 := fun h1 => hcon ⟨v, h1⟩
      generalize P v = a at this
      revert a
      decide
    obtain ⟨u₁', hu₁'⟩ : ∃ u₁', P' u₁' = 1 := by
      by_contra hcon
      refine h0' fun v => ?_
      have : P' v ≠ 1 := fun h1 => hcon ⟨v, h1⟩
      generalize P' v = a at this
      revert a
      decide
    obtain ⟨N, ⟨e⟩⟩ := exists_isometryEquiv_zero_prod_sq P hP hu₁
    obtain ⟨N', ⟨e'⟩⟩ := exists_isometryEquiv_zero_prod_sq P' hP' hu₁'
    have hc : Fintype.card V = Fintype.card N * 2 := by
      rw [← Fintype.card_congr e.toEquiv, Fintype.card_prod, ZMod.card]
    have hc' : Fintype.card W = Fintype.card N' * 2 := by
      rw [← Fintype.card_congr e'.toEquiv, Fintype.card_prod, ZMod.card]
    have hN : Fintype.card N = Fintype.card N' := by omega
    let e₀ : (0 : QuadraticForm (ZMod 2) N).IsometryEquiv (0 : QuadraticForm (ZMod 2) N') :=
      { LinearEquiv.ofFinrankEq N N' (finrank_eq_of_card_eq hN) with map_app' := fun _ => rfl }
    exact ⟨e.symm.trans ((IsometryEquiv.prod e₀ (IsometryEquiv.refl _)).trans e')⟩

/-- The form `c ↦ Q c + polar Q u c` has the polar form of `Q`, and its signed count is that of
`Q` times the sign of `Q u`. With a form `P` with vanishing polar form that takes the value `1`,
its orthogonal sum is isometric to that of `Q`. -/
theorem exists_twist {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    (P : QuadraticForm (ZMod 2) U) (hP : ∀ x y, polar P x y = 0) {u₁ : U} (hu₁ : P u₁ = 1)
    (Q : QuadraticForm (ZMod 2) V) (u : V) :
    ∃ Q₂ : QuadraticForm (ZMod 2) V, (∀ x y, polar Q₂ x y = polar Q x y) ∧
      signedCount Q₂ = zmodTwoSign (Q u) * signedCount Q ∧
      Nonempty ((P.prod Q₂).IsometryEquiv (P.prod Q)) := by
  have hsq : ∀ a : ZMod 2, a * a = a := by decide
  let Q₂ : QuadraticForm (ZMod 2) V :=
    Q + (QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2)).comp (Q.polarBilin u)
  have hQ₂ : ∀ c, Q₂ c = Q c + polar Q u c := fun c => by
    show Q c + (QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2)) (Q.polarBilin u c) = _
    rw [QuadraticMap.sq_apply, polarBilin_apply_apply, hsq]
  have hQ₂' : ∀ c, Q₂ c = Q (u + c) + Q u := fun c => by
    rw [hQ₂, polar]
    generalize Q (u + c) = a
    generalize Q u = b
    generalize Q c = d
    revert a b d
    decide
  refine ⟨Q₂, fun x y => ?_, ?_, ?_⟩
  · rw [polar, hQ₂, hQ₂, hQ₂, polar_add_right]
    show _ = Q (x + y) - Q x - Q y
    generalize Q (x + y) = a
    generalize Q x = b
    generalize Q y = d
    generalize polar Q u x = f
    generalize polar Q u y = g
    revert a b d f g
    decide
  · rw [signedCount, signedCount, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft u) _ _ fun c => ?_
    rw [hQ₂', zmodTwoSign_add, mul_comm]
    rfl
  · have hadd : ∀ x y, P (x + y) = P x + P y := fun x y => by
      rw [QuadraticMap.map_add P, hP, add_zero]
    let f : (U × V) →ₗ[ZMod 2] (U × V) :=
      LinearMap.id + (LinearMap.inl (ZMod 2) U V).comp
        ((LinearMap.toSpanSingleton (ZMod 2) U u₁).comp
          ((Q.polarBilin u).comp (LinearMap.snd (ZMod 2) U V)))
    have hf : ∀ p : U × V, f p = (p.1 + polar Q u p.2 • u₁, p.2) := fun p => by
      show p + ((polar Q u p.2) • u₁, (0 : V)) = _
      ext <;> simp
    have hinv : Function.Involutive f := fun p => by
      rw [hf, hf]
      show (p.1 + polar Q u p.2 • u₁ + polar Q u p.2 • u₁, p.2) = p
      rw [add_assoc, add_self_zmodTwo, add_zero]
    refine ⟨{ LinearEquiv.ofInvolutive f hinv with map_app' := ?_ }⟩
    intro p
    show (P.prod Q) (f p) = (P.prod Q₂) p
    rw [hf, QuadraticMap.prod_apply, QuadraticMap.prod_apply, hQ₂, hadd, QuadraticMap.map_smul,
      hu₁, smul_eq_mul, mul_one, hsq]
    ring

/-- The signed count of a form that vanishes everywhere is the number of vectors. -/
theorem signedCount_of_forall_eq_zero (P : QuadraticForm (ZMod 2) V) (hP : ∀ v, P v = 0) :
    signedCount P = Fintype.card V := by
  rw [signedCount, Finset.sum_congr rfl fun u _ => by rw [hP u, zmodTwoSign_zero]]
  simp

/-- The signed count of a form with nondegenerate polar form is not zero. -/
theorem signedCount_ne_zero_of_nondegenerate (Q : QuadraticForm (ZMod 2) V)
    (hQ : ∀ x, (∀ y, polar Q x y = 0) → x = 0) : signedCount Q ≠ 0 := fun h0 => by
  have hsq := signedCount_sq_of_nondegenerate Q hQ
  rw [h0] at hsq
  have : (Fintype.card V : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact this (by rw [← hsq]; ring)

/-- A form with nondegenerate polar form can be replaced, in an orthogonal sum with a form `P`
with vanishing polar form that takes the value `1`, by one with a positive signed count. -/
theorem exists_pos_signedCount_prod {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    (P : QuadraticForm (ZMod 2) U) (hP : ∀ x y, polar P x y = 0) {u₁ : U} (hu₁ : P u₁ = 1)
    (Q : QuadraticForm (ZMod 2) V) (hQ : ∀ x, (∀ y, polar Q x y = 0) → x = 0) :
    ∃ Q₂ : QuadraticForm (ZMod 2) V, (∀ x, (∀ y, polar Q₂ x y = 0) → x = 0) ∧
      0 < signedCount Q₂ ∧ Nonempty ((P.prod Q₂).IsometryEquiv (P.prod Q)) := by
  have hne := signedCount_ne_zero_of_nondegenerate Q hQ
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨u, hu⟩ : ∃ u, Q u = 1 := by
      by_contra hcon
      have h0 : ∀ v, zmodTwoSign (Q v) = 1 := fun v => by
        have : Q v ≠ 1 := fun h1 => hcon ⟨v, h1⟩
        generalize Q v = a at this
        revert a
        decide
      have : 0 ≤ signedCount Q := by
        rw [signedCount]
        exact Finset.sum_nonneg fun v _ => by rw [h0]; norm_num
      omega
    obtain ⟨Q₂, hpol, hs, hiso⟩ := exists_twist P hP hu₁ Q u
    refine ⟨Q₂, fun x hx => hQ x fun y => by rw [← hpol]; exact hx y, ?_, hiso⟩
    rw [hs, hu, zmodTwoSign_one]
    omega
  · exact ⟨Q, hQ, hpos, ⟨IsometryEquiv.refl _⟩⟩

/-- **Classification** of the quadratic forms over `ZMod 2` on finite spaces: two forms on spaces
with equally many vectors, whose polar forms have radicals with equally many vectors, are
isometric as soon as their signed counts have the same sign. -/
theorem nonempty_isometryEquiv_of_card_ker_eq_of_signClass_eq {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] (Q : QuadraticForm (ZMod 2) V)
    (Q' : QuadraticForm (ZMod 2) W) (hcard : Fintype.card V = Fintype.card W)
    (hker : Nat.card (LinearMap.ker Q.polarBilin) = Nat.card (LinearMap.ker Q'.polarBilin))
    (h : signClass (signedCount Q) = signClass (signedCount Q')) :
    Nonempty (Q.IsometryEquiv Q') := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker Q.polarBilin)
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (LinearMap.ker Q'.polarBilin)
  obtain ⟨e⟩ := nonempty_isometryEquiv_prod_of_isCompl Q hC
  obtain ⟨e'⟩ := nonempty_isometryEquiv_prod_of_isCompl Q' hC'
  have hndC := nondegenerate_comp_subtype_of_isCompl Q hC
  have hndC' := nondegenerate_comp_subtype_of_isCompl Q' hC'
  have hmem : ∀ (r : LinearMap.ker Q.polarBilin) (v : V), polar Q (r : V) v = 0 := fun r v => by
    have h2 := r.2
    rw [LinearMap.mem_ker] at h2
    rw [← polarBilin_apply_apply, h2, LinearMap.zero_apply]
  have hmem' : ∀ (r : LinearMap.ker Q'.polarBilin) (v : W), polar Q' (r : W) v = 0 :=
    fun r v => by
      have h2 := r.2
      rw [LinearMap.mem_ker] at h2
      rw [← polarBilin_apply_apply, h2, LinearMap.zero_apply]
  set R := LinearMap.ker Q.polarBilin with hRdef
  set R' := LinearMap.ker Q'.polarBilin with hRdef'
  have hpR : ∀ x y : R, polar (Q.comp R.subtype) x y = 0 := fun x y => hmem x y
  have hpR' : ∀ x y : R', polar (Q'.comp R'.subtype) x y = 0 := fun x y => hmem' x y
  have hcV : Fintype.card V = Fintype.card R * Fintype.card C := by
    rw [← Fintype.card_congr e.toEquiv, Fintype.card_prod]
  have hcW : Fintype.card W = Fintype.card R' * Fintype.card C' := by
    rw [← Fintype.card_congr e'.toEquiv, Fintype.card_prod]
  have hR : Fintype.card R = Fintype.card R' := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hker
  have hCc : Fintype.card C = Fintype.card C' := by
    refine Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := R)) ?_
    rw [← hcV, hcard, hcW, hR]
  have hs : signedCount Q =
      signedCount (Q.comp R.subtype) * signedCount (Q.comp C.subtype) := by
    rw [← signedCount_congr _ _ e.toEquiv fun v => e.map_app v, signedCount_prod]
  have hs' : signedCount Q' =
      signedCount (Q'.comp R'.subtype) * signedCount (Q'.comp C'.subtype) := by
    rw [← signedCount_congr _ _ e'.toEquiv fun v => e'.map_app v, signedCount_prod]
  have hone : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  by_cases hp : ∀ r : R, (Q.comp R.subtype) r = 0
  · -- the proper forms
    have hsR := signedCount_of_forall_eq_zero _ hp
    have hne : signedCount Q ≠ 0 := by
      rw [hs, hsR]
      exact mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
        (signedCount_ne_zero_of_nondegenerate _ hndC)
    have hne' : signedCount Q' ≠ 0 := fun h0 => by
      rw [h0, signClass_zero, signClass_eq_top_iff] at h
      exact hne h
    have hp' : ∀ r : R', (Q'.comp R'.subtype) r = 0 := by
      by_contra hcon
      obtain ⟨r, hr⟩ := not_forall.mp hcon
      exact hne' (signedCount_eq_zero_of_not_proper Q' r (hmem' r) (hone _ hr))
    have hsR' := signedCount_of_forall_eq_zero _ hp'
    have hsig : signClass (signedCount (Q.comp C.subtype)) =
        signClass (signedCount (Q'.comp C'.subtype)) := by
      have hposR : (0 : ℤ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
      have hposR' : (0 : ℤ) < Fintype.card R' := by exact_mod_cast Fintype.card_pos
      rw [← signClass_pos_mul hposR, ← hsR, ← hs, h, hs', hsR', signClass_pos_mul hposR']
    obtain ⟨e₂⟩ := nonempty_isometryEquiv_of_signClass_eq _ _ hndC hndC' hCc hsig
    obtain ⟨e₁⟩ := nonempty_isometryEquiv_of_polar_eq_zero (Q.comp R.subtype)
      (Q'.comp R'.subtype) hpR hpR' hR (iff_of_true hp hp')
    exact ⟨e.symm.trans ((IsometryEquiv.prod e₁ e₂).trans e')⟩
  · -- the forms that are not proper
    obtain ⟨r₁, hr₁⟩ := not_forall.mp hp
    have hr₁ := hone _ hr₁
    have hz : signedCount Q = 0 := signedCount_eq_zero_of_not_proper Q r₁ (hmem r₁) hr₁
    have hz' : signedCount Q' = 0 := by
      rw [hz, signClass_zero] at h
      exact signClass_eq_top_iff.mp h.symm
    have hp' : ¬ ∀ r : R', (Q'.comp R'.subtype) r = 0 := fun hp' => by
      have hsR' := signedCount_of_forall_eq_zero _ hp'
      rw [hs', hsR'] at hz'
      exact mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
        (signedCount_ne_zero_of_nondegenerate _ hndC') hz'
    obtain ⟨r₁', hr₁'⟩ := not_forall.mp hp'
    have hr₁' := hone _ hr₁'
    obtain ⟨e₁⟩ := nonempty_isometryEquiv_of_polar_eq_zero (Q.comp R.subtype)
      (Q'.comp R'.subtype) hpR hpR' hR (iff_of_false hp hp')
    obtain ⟨Q₂, hnd₂, hpos₂, ⟨f⟩⟩ := exists_pos_signedCount_prod (Q.comp R.subtype) hpR hr₁
      (Q.comp C.subtype) hndC
    obtain ⟨Q₂', hnd₂', hpos₂', ⟨f'⟩⟩ := exists_pos_signedCount_prod (Q'.comp R'.subtype) hpR'
      hr₁' (Q'.comp C'.subtype) hndC'
    obtain ⟨e₂⟩ := nonempty_isometryEquiv_of_signClass_eq Q₂ Q₂' hnd₂ hnd₂' hCc
      (by rw [signClass_of_pos hpos₂, signClass_of_pos hpos₂'])
    exact ⟨e.symm.trans (f.symm.trans ((IsometryEquiv.prod e₁ e₂).trans (f'.trans e')))⟩

end QuadraticForm
