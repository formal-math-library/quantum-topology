import Canon.Lemmas.PlanarAlgebra.Embedding.Ideal
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsCalculus
import Canon.PlanarAlgebra.Shaded.PrincipalGraph
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Star.Module

/-!
# The levels of a subfactor planar algebra

The space `P (+, n)` of a subfactor planar algebra is a star algebra under stacking and reflection,
with a faithful positive trace.  The inclusions of one level in the next and the Jones projections
satisfy the relations of the basic construction.

## Main definitions

* `SharedLemmas.Subfactor.Level`: the space `P (+, n)` as a star algebra.
* `Level.tr`, `Level.incl`, `Level.jones`: its trace, the inclusion in the next level and the
  Jones projection.

## Main results

* `Level.exists_jones_mul_incl_mul_jones`, `Level.exists_jones_mul_eq`: the Jones projection
  compresses elements to two levels below and pulls them down by one level.
* `Level.tr_jones_mul_incl`: the Markov property of the trace.
-/

noncomputable section

namespace SharedLemmas.Subfactor

open ShadedPlanar PlanarEmbedding

universe u

section Calculus

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  (K : SliceCalculus W) {s : Bool} {m r : ℕ}

/-- Two neighbouring cups may be drawn in either order. -/
theorem cup_cup {p q : ℕ} {y : W s} (hy : y ∈ K.gr s m) (hpq : p ≤ q) (hq : q ≤ m) :
    K.cup (q + 2) (K.cup p y) = K.cup p (K.cup q y) := by
  have hu : ∀ t, K.cup 0 (K.unit t) ∈ K.gr t 2 := fun t => K.cup_mem (K.unit_mem t) le_rfl
  rw [K.cup_eq_ins (K.cup_mem hy hq) (p := p) (by omega), K.cup_eq_ins hy hq,
    K.ins_comm rfl rfl (shade_add_two s q).symm (hu _) (hu _) hy hpq hq,
    ← K.cup_eq_ins hy (by omega), K.cup_eq_ins (K.cup_mem hy (by omega)) (by omega), shade_add_two]

/-- A cap on the left of a cup may be drawn first. -/
theorem cap_cup {p q : ℕ} {y : W s} (hy : y ∈ K.gr s (m + 2)) (hpq : p ≤ q) (hq : q ≤ m) :
    K.cap p (K.cup (q + 2) y) = K.cup q (K.cap p y) := by
  have hu : ∀ t, K.cup 0 (K.unit t) ∈ K.gr t 2 := fun t => K.cup_mem (K.unit_mem t) le_rfl
  rw [K.cup_eq_ins hy (by omega), K.cup_eq_ins (K.cap_mem hy (by omega)) hq, shade_add_two,
    K.cap_ins_left rfl (hu _) hy hpq hq]

/-- The two cups side by side act by a cap and a cup. -/
theorem doubleCup_act {z : W false} (hz : z ∈ K.gr false (m + 2 + r)) :
    K.act (m + 2) (m + 2) (K.doubleCup m) z = K.cup m (K.cap m z) := by
  have hI : K.cup m (K.idn false m) ∈ K.gr false (m + (m + 2)) := by
    convert K.cup_mem (K.idn_mem m) (p := m) (by omega) using 2
    omega
  rw [SliceCalculus.doubleCup, K.cup_act_left hI hz le_rfl, SliceCalculus.act_succ,
    ← SliceCalculus.idn_succ, K.idn_act (r := r + 1) (by convert hz using 2; omega)]

end Calculus

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ}

/-- The space `P (+, n)` of a subfactor planar algebra, as a star algebra. -/
def Level (_h : IsSubfactor O δ) (n : ℕ) : Type u := P (false, n)

namespace Level

variable {h : IsSubfactor O δ} {n : ℕ}

instance : AddCommGroup (Level h n) := inferInstanceAs (AddCommGroup (P (false, n)))

instance : Module ℂ (Level h n) := inferInstanceAs (Module ℂ (P (false, n)))

instance : FiniteDimensional ℂ (Level h n) := h.finiteDimensional (false, n)

instance : Mul (Level h n) := ⟨fun x y => O.mul (s := false) (n := n) x y⟩

instance : One (Level h n) := ⟨O.unit false n⟩

instance : Star (Level h n) := ⟨fun x => O.star (c := (false, n)) x⟩

/-- An element as a box of the calculus of the planar algebra. -/
def box : Level h n →ₗ[ℂ] Tower P false := towerSingle (c := (false, n))

/-- An element is determined by its box. -/
theorem box_injective : Function.Injective (box : Level h n →ₗ[ℂ] Tower P false) :=
  Pi.single_injective (M := fun k => P (false, k)) n

/-- The box of an element has `n + n` points. -/
theorem box_mem (x : Level h n) : box x ∈ (subfactorCalculus h).gr false (n + n) := by
  rw [← two_mul]
  exact towerSingle_mem (c := (false, n)) x

/-- Every box with `n + n` points comes from an element. -/
theorem exists_box_eq {y : Tower P false} (hy : y ∈ (subfactorCalculus h).gr false (n + n)) :
    ∃ x : Level h n, box x = y := by
  rcases tower_cases hy with e | ⟨k, a, hk, e⟩
  · exact ⟨0, by rw [e, map_zero]⟩
  · obtain rfl : k = n := by omega
    exact ⟨a, e.symm⟩

/-- The product is composition. -/
theorem box_mul (x y : Level h n) :
    box (x * y) = (subfactorCalculus h).act n n (box x) (box y) :=
  towerSingle_mul h.toIsPlanarStarAlgebra h.loop (n := n) x y

/-- The adjoint is reflection. -/
theorem box_star (x : Level h n) : box (star x) = (subfactorCalculus h).adj (box x) :=
  (towerAdj_single h.toIsPlanarStarAlgebra (c := (false, n)) x).symm

/-- Nested minima give nested cups. -/
theorem towerWord_mins (x : ∀ i : Empty, P (Empty.elim i)) (k : ℕ) :
    towerWord h.toIsPlanarAlgebra x false (mins 0 k) = (subfactorCalculus h).idn false k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show (mins 0 (k + 1) : List (Slice Empty)) = mins 0 k ++ [Slice.min k] by
      simp [mins, List.range_succ], towerWord_concat, ih]
    rfl

/-- The unit is nested cups. -/
theorem box_one : box (1 : Level h n) = (subfactorCalculus h).idn false n :=
  (single_act_eq_towerWord h.toIsPlanarAlgebra _ _).trans (towerWord_mins _ n)

instance : Ring (Level h n) where
  mul_assoc x y z := box_injective (by
    simp only [box_mul, (subfactorCalculus h).act_assoc (box_mem x) (box_mem y) (box_mem z)])
  one_mul x := box_injective (by rw [box_mul, box_one, (subfactorCalculus h).idn_act (box_mem x)])
  mul_one x := box_injective (by
    rw [box_mul, box_one, (subfactorCalculus h).act_idn (box_mem x) ⟨n, rfl⟩])
  left_distrib x y z := box_injective (by simp only [box_mul, map_add])
  right_distrib x y z := box_injective (by simp only [box_mul, map_add, LinearMap.add_apply])
  zero_mul x := box_injective (by simp only [box_mul, map_zero, LinearMap.zero_apply])
  mul_zero x := box_injective (by simp only [box_mul, map_zero])
  __ := (inferInstance : AddCommGroup (Level h n))

instance : Algebra ℂ (Level h n) :=
  Algebra.ofModule
    (fun r x y => box_injective (by simp only [box_mul, map_smul, LinearMap.smul_apply]))
    (fun r x y => box_injective (by simp only [box_mul, map_smul]))

instance : StarRing (Level h n) where
  star_involutive x := h.star_star (c := (false, n)) x
  star_mul x y := box_injective (by
    simp only [box_mul, box_star, (subfactorCalculus h).adj_act ⟨n, rfl⟩ (box_mem x) (box_mem y)])
  star_add x y := h.star_add (c := (false, n)) x y

instance : StarModule ℂ (Level h n) where
  star_smul r x := h.star_smul (c := (false, n)) r x

/-- The element with one more through strand on the right. -/
def addStrand (x : Level h n) : Level h (n + 1) := O.incl (s := false) (n := n) x

/-- Adding a strand is a cup in the middle. -/
theorem box_addStrand (x : Level h n) :
    box (addStrand x) = (subfactorCalculus h).cup n (box x) := by
  refine (single_act_eq_towerWord h.toIsPlanarAlgebra (Picture.incl false n) fun _ => x).trans ?_
  exact congrArg (towerCup h.toIsPlanarAlgebra n) (towerIns_unit h.toIsPlanarAlgebra x)

/-- The inclusion of a level in the next one, as a homomorphism of star algebras. -/
def incl : Level h n →⋆ₐ[ℂ] Level h (n + 1) where
  toFun := addStrand
  map_one' := box_injective (by rw [box_addStrand, box_one, box_one, SliceCalculus.idn_succ])
  map_mul' x y := box_injective (by
    have hy := (subfactorCalculus h).cup_mem (box_mem y) (Nat.le_add_right n n)
    rw [box_mul, box_addStrand, box_addStrand, box_addStrand, box_mul,
      (subfactorCalculus h).cup_act (r := n + 1) (box_mem x) (by convert hy using 2; omega)]
    exact ((subfactorCalculus h).act_cup (q := 0) ⟨n, rfl⟩ (box_mem x) (box_mem y)
      (Nat.zero_le _)).symm)
  map_zero' := box_injective (by rw [box_addStrand, map_zero, map_zero, map_zero])
  map_add' x y := box_injective (by simp only [box_addStrand, map_add])
  commutes' r := box_injective (by
    simp only [Algebra.algebraMap_eq_smul_one, box_addStrand, map_smul, box_one,
      SliceCalculus.idn_succ])
  map_star' x := box_injective (by
    rw [box_star, box_addStrand, box_addStrand, box_star,
      (subfactorCalculus h).adj_cup (box_mem x) (Nat.le_add_right n n), Nat.add_sub_cancel])

/-- The inclusion is a cup in the middle. -/
theorem box_incl (x : Level h n) : box (incl x) = (subfactorCalculus h).cup n (box x) :=
  box_addStrand x

variable (h n) in
/-- The unnormalised trace of a level. -/
def tr : Level h n →ₗ[ℂ] ℂ :=
  (subfactorCalculus h).coeff ∘ₗ (subfactorCalculus h).contract 0 n ∘ₗ box

/-- The trace is the closure. -/
theorem tr_eq (x : Level h n) : tr h n x =
    (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 n (box x)) :=
  rfl

/-- The trace is the right trace of the planar algebra. -/
theorem rightTrace_eq (h : IsSubfactor O δ) (x : P (false, n)) :
    O.rightTrace x = tr h n x := by
  rw [Operations.rightTrace, ← towerCoeff_single h, towerSingle_closeRight h.toIsPlanarAlgebra]
  rfl

/-- The trace is a trace. -/
theorem tr_mul_comm (x y : Level h n) : tr h n (x * y) = tr h n (y * x) := by
  rw [tr_eq, tr_eq, box_mul, box_mul,
    (subfactorCalculus h).contract_act_comm ⟨n, rfl⟩ (box_mem x) (box_mem y)]

/-- The trace is positive and faithful. -/
theorem exists_tr_star_mul_self {x : Level h n} (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ tr h n (star x * x) = (r : ℂ) := by
  obtain ⟨r, hr, e⟩ := h.positive n x hx
  exact ⟨r, hr, (rightTrace_eq h _).symm.trans e⟩

/-- The trace of an included element is multiplied by the loop value. -/
theorem tr_incl (x : Level h n) : tr h (n + 1) (incl x) = δ * tr h n x := by
  have e := (subfactorCalculus h).contract_add n 1 0 (box (incl x))
  rw [tr_eq, tr_eq, e, Nat.zero_add, box_incl]
  show (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 n
    ((subfactorCalculus h).cap n ((subfactorCalculus h).cup n (box x)))) = _
  rw [(subfactorCalculus h).cap_cup_self (box_mem x) (Nat.le_add_right n n), map_smul, map_smul]
  rfl

/-! ### Jones projections -/

variable {m : ℕ}

variable (h m) in
/-- The Jones projection in the level `m + 2`. -/
def jones : Level h (m + 2) := O.jonesProjection m

/-- The Jones projection is a multiple of two cups side by side. -/
theorem box_jones : box (jones h m) = (δ : ℂ)⁻¹ • (subfactorCalculus h).doubleCup m := by
  set K := subfactorCalculus h
  have hw : towerSingle (O.act (Picture.capCup false m) nofun) = K.doubleCup m := by
    rw [single_act_eq_towerWord h.toIsPlanarAlgebra]
    show towerWord _ _ false (mins 0 m ++ [Slice.min m, Slice.min (m + 2)]) = _
    rw [show mins 0 m ++ [Slice.min m, Slice.min (m + 2)] =
        (mins 0 m ++ [Slice.min m] ++ [Slice.min (m + 2)] : List (Slice Empty)) by simp,
      towerWord_concat, towerWord_concat, towerWord_mins]
    exact cup_cup K.toSliceCalculus (K.idn_mem m) le_rfl (Nat.le_add_right m m)
  rw [← hw, ← map_smul, ← O.loopParameter_of_isSubfactor h]
  rfl

/-- The Jones projection acts by a cap and a cup. -/
theorem box_jones_mul (z : Level h (m + 2)) : box (jones h m * z) =
    (δ : ℂ)⁻¹ • (subfactorCalculus h).cup m ((subfactorCalculus h).cap m (box z)) := by
  rw [box_mul, box_jones, map_smul, LinearMap.smul_apply, doubleCup_act _ (r := m + 2) (box_mem z)]

/-- Before an included element the Jones projection acts by a cup. -/
theorem box_jones_mul_incl (y : Level h (m + 1)) : box (jones h m * incl y) =
    (δ : ℂ)⁻¹ • (subfactorCalculus h).cup m (box y) := by
  rw [box_jones_mul, box_incl, (subfactorCalculus h).cap_cup_succ (box_mem y) (by omega)]

/-- The Jones projection is self-adjoint. -/
theorem star_jones : star (jones h m) = jones h m := by
  have hI := (subfactorCalculus h).idn_mem (s := false) m
  refine box_injective ?_
  rw [box_star, box_jones, map_smulₛₗ, SliceCalculus.doubleCup,
    (subfactorCalculus h).adj_cup ((subfactorCalculus h).cup_mem hI (by omega)) (by omega),
    (subfactorCalculus h).adj_cup hI (by omega), (subfactorCalculus h).adj_idn,
    show m + m + 2 - m = m + 2 by omega, Nat.add_sub_cancel, cup_cup _ hI le_rfl (by omega)]
  simp

/-- After an included element the Jones projection acts by a cup. -/
theorem box_incl_mul_jones (y : Level h (m + 1)) : box (incl y * jones h m) =
    (δ : ℂ)⁻¹ • (subfactorCalculus h).cup (m + 2) (box y) := by
  have e : star (jones h m * incl (star y)) = incl y * jones h m := by
    rw [star_mul, star_jones, map_star, star_star]
  rw [← e, box_star, box_jones_mul_incl, map_smulₛₗ,
    (subfactorCalculus h).adj_cup (box_mem _) (by omega), box_star, (subfactorCalculus h).adj_adj,
    show m + 1 + (m + 1) - m = m + 2 by omega]
  simp

/-- The Jones projection commutes with the elements from two levels below. -/
theorem jones_mul_incl_incl (x : Level h m) :
    jones h m * incl (incl x) = incl (incl x) * jones h m :=
  box_injective (by
    rw [box_jones_mul_incl, box_incl_mul_jones, box_incl,
      cup_cup _ (box_mem x) le_rfl (by omega)])

/-- The Jones projection is idempotent. -/
theorem jones_mul_jones : jones h m * jones h m = jones h m := by
  have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast h.pos_delta.ne'
  have hI := (subfactorCalculus h).idn_mem (s := false) m
  refine box_injective ?_
  rw [box_jones_mul, box_jones, SliceCalculus.doubleCup, map_smul,
    (subfactorCalculus h).cap_cup_self ((subfactorCalculus h).cup_mem hI (by omega)) (by omega),
    show (subfactorCalculus h).δ = δ from rfl, inv_smul_smul₀ hδ]

/-- The Jones projection compresses the level below to the elements from two levels below. -/
theorem exists_jones_mul_incl_mul_jones (y : Level h (m + 1)) :
    ∃ x : Level h m, jones h m * incl y * jones h m = incl (incl x) * jones h m := by
  have hy : box y ∈ (subfactorCalculus h).gr false (m + m + 2) := by
    convert box_mem y using 2; omega
  obtain ⟨x, hx⟩ := exists_box_eq ((subfactorCalculus h).cap_mem (p := m) hy (by omega))
  refine ⟨(δ : ℂ)⁻¹ • x, box_injective ?_⟩
  rw [mul_assoc, box_jones_mul, box_incl_mul_jones, ← jones_mul_incl_incl, box_jones_mul_incl,
    box_incl, map_smul box, hx, map_smul, cap_cup _ hy le_rfl (by omega), map_smul, map_smul,
    map_smul]

/-- The Jones projection pulls elements down by one level. -/
theorem exists_jones_mul_eq (z : Level h (m + 2)) :
    ∃ y : Level h (m + 1), jones h m * z = jones h m * incl y := by
  obtain ⟨y, hy⟩ := exists_box_eq (h := h) (n := m + 1)
    ((subfactorCalculus h).cap_mem (p := m) (m := m + 1 + (m + 1))
      (by convert box_mem z using 2; omega) (by omega))
  exact ⟨y, box_injective (by rw [box_jones_mul, box_jones_mul_incl, hy])⟩

/-- The trace of the Jones projection with an included element. -/
theorem tr_jones_mul_incl (y : Level h (m + 1)) :
    tr h (m + 2) (jones h m * incl y) = (δ : ℂ)⁻¹ * tr h (m + 1) y := by
  have e := (subfactorCalculus h).contract_add (m + 1) 1 0 (box (jones h m * incl y))
  rw [tr_eq, tr_eq, e, box_jones_mul_incl, map_smul, map_smul, map_smul, Nat.zero_add]
  show _ * (subfactorCalculus h).coeff ((subfactorCalculus h).contract 0 (m + 1)
    ((subfactorCalculus h).cap (m + 1) ((subfactorCalculus h).cup m (box y)))) = _
  rw [(subfactorCalculus h).cap_succ_cup (box_mem y) (by omega)]

/-- The relation of two neighbouring Jones projections. -/
theorem incl_jones_mul_jones_mul_incl_jones :
    incl (jones h m) * (jones h (m + 1) * incl (jones h m)) =
      ((δ : ℂ)⁻¹ * (δ : ℂ)⁻¹) • incl (jones h m) := by
  have hI := (subfactorCalculus h).cup_mem ((subfactorCalculus h).idn_mem (s := false) m)
    (p := m) (by omega)
  have hm := box_mem (jones h (m + 1) * incl (jones h m))
  refine box_injective ?_
  rw [box_mul, box_incl, (subfactorCalculus h).cup_act (r := m + 3) (box_mem _) hm, box_jones,
    map_smul, LinearMap.smul_apply, doubleCup_act _ (r := m + 4) (by convert hm using 2; omega),
    box_jones_mul_incl, map_smul, (subfactorCalculus h).cap_cup_succ (box_mem _) (by omega),
    map_smul, smul_smul, map_smul box, box_incl, box_jones, map_smul, map_smul,
    SliceCalculus.doubleCup, cup_cup _ hI le_rfl (by omega)]

end Level

end SharedLemmas.Subfactor

end
