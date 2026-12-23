import Canon.Lemmas.LowRank.Fusion
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Invertible labels of modular data

Let `N`, `S`, `d`, `θ` be modular data (`ModularData.IsCongruenceData`).  A label `g` is
invertible when the product of `g` and its dual is the unit label.  This file proves:

* a label is invertible exactly when its Frobenius–Perron dimension is `1`;
* the product of an invertible label `g` and a label `y` is one label, `mulLabel N g y`; the
  invertible labels form a commutative group `IsCongruenceData.Inv` that acts on the labels;
* the charge `charge S d g i = S g i / (d g * d i)` of a label `i` with respect to an
  invertible label `g` is multiplicative in `g` and along the fusion rule, so that the labels
  are graded by the characters `IsCongruenceData.chargeHom` of the group of invertible labels;
* every character of that group is the charge of a label, and the sum of the squares of the
  Frobenius–Perron dimensions over the labels of a given charge does not depend on the charge;
* if `g` is invertible and `y` occurs in the product of `g` and `y`, then
  `S g y = (θ g)⁻¹ * d y`;
* if the unit label is the only invertible label whose charges with respect to all invertible
  labels are `1`, the `S`-matrix restricted to the invertible labels is invertible.
-/

namespace ModularData

open Finset

/-- A label is invertible when its product with its dual contains the unit label only. -/
def IsInvertibleLabel {I : Type*} (N : I → I → I → ℕ) (dual : I → I) (one : I) (x : I) : Prop :=
  ∀ z, z ≠ one → N x (dual x) z = 0

open Classical in
/-- A label that occurs in the product of `x` and `y`.  When `x` is invertible it is the only
one, the product of `x` and `y`. -/
noncomputable def mulLabel {I : Type*} (N : I → I → I → ℕ) (x y : I) : I :=
  if hw : ∃ w, N x y w ≠ 0 then Classical.choose hw else y

/-- The charge of the label `i` with respect to the label `g`. -/
noncomputable def charge {I : Type*} (S : Matrix I I ℂ) (d : I → ℂ) (g i : I) : ℂ :=
  S g i / (d g * d i)

/-- A family of natural numbers whose squares add up to `1` is the indicator of a point. -/
private theorem exists_eq_ite_of_sum_mul_self_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    {a : I → ℕ} (ha : ∑ w, a w * a w = 1) : ∃ w₀, ∀ z, a z = if z = w₀ then 1 else 0 := by
  have hex : ∃ w₀, a w₀ ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    rw [sum_eq_zero fun w _ => by rw [hne w, mul_zero]] at ha
    exact zero_ne_one ha
  obtain ⟨w₀, hw₀⟩ := hex
  have hle : ∀ w, a w * a w ≤ 1 := fun w => by
    rw [← ha]
    exact single_le_sum (f := fun w => a w * a w) (fun _ _ => Nat.zero_le _) (mem_univ w)
  have h1 : ∀ w, a w ≤ 1 := fun w => by
    by_contra hgt
    have h2 : 2 ≤ a w := by omega
    nlinarith [hle w]
  refine ⟨w₀, fun z => ?_⟩
  split_ifs with hz
  · subst hz
    have := h1 z
    omega
  · by_contra hne
    have hsub : ∑ w ∈ ({w₀, z} : Finset I), a w * a w ≤ ∑ w, a w * a w :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_pair (Ne.symm hz), ha] at hsub
    have h3 : 1 ≤ a w₀ := Nat.one_le_iff_ne_zero.mpr hw₀
    have h4 : 1 ≤ a z := Nat.one_le_iff_ne_zero.mpr hne
    nlinarith

namespace IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-! ### Invertible labels and the Frobenius–Perron dimension -/

/-- A label is invertible if and only if its Frobenius–Perron dimension is `1`. -/
theorem isInvertibleLabel_iff_fpdim_eq_one (h : IsCongruenceData N dual one S d θ D γ) (x : I) :
    IsInvertibleLabel N dual one x ↔ h.fpdim x = 1 := by
  have hmul := h.fpdim_mul x (dual x)
  rw [h.fpdim_dual] at hmul
  constructor
  · intro hx
    rw [sum_eq_single one (fun z _ hz => by rw [hx z hz, Nat.cast_zero, zero_mul])
      (fun hne => absurd (mem_univ one) hne), h.pre.hN1, h.fpdim_one, Nat.cast_one,
      one_mul] at hmul
    nlinarith [h.fpdim_pos x]
  · intro hx z hz
    rw [hx, one_mul, ← add_sum_erase univ _ (mem_univ one), h.pre.hN1, h.fpdim_one,
      Nat.cast_one, one_mul] at hmul
    have h0 : ∑ w ∈ univ.erase one, (N x (dual x) w : ℝ) * h.fpdim w = 0 := by linarith
    have h1 := (sum_eq_zero_iff_of_nonneg fun w _ =>
      mul_nonneg (Nat.cast_nonneg _) (h.fpdim_pos w).le).mp h0 z
      (mem_erase.mpr ⟨hz, mem_univ z⟩)
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact_mod_cast h2
    · exact absurd h2 (h.fpdim_pos z).ne'

/-- The unit label is invertible. -/
theorem isInvertibleLabel_one (h : IsCongruenceData N dual one S d θ D γ) :
    IsInvertibleLabel N dual one one :=
  (h.isInvertibleLabel_iff_fpdim_eq_one one).mpr h.fpdim_one

/-- The dual of an invertible label is invertible. -/
theorem isInvertibleLabel_dual (h : IsCongruenceData N dual one S d θ D γ) {g : I}
    (hg : IsInvertibleLabel N dual one g) : IsInvertibleLabel N dual one (dual g) := by
  rw [h.isInvertibleLabel_iff_fpdim_eq_one, h.fpdim_dual]
  exact (h.isInvertibleLabel_iff_fpdim_eq_one g).mp hg

/-! ### The product with an invertible label -/

/-- The product of an invertible label `g` and a label `y` is the label `mulLabel N g y`. -/
theorem N_eq_ite_of_isInvertibleLabel (h : IsCongruenceData N dual one S d θ D γ) {g : I}
    (hg : IsInvertibleLabel N dual one g) (y z : I) :
    N g y z = if z = mulLabel N g y then 1 else 0 := by
  have hsum : ∑ w, N g y w * N g y w = 1 := by
    have h1 := h.pre.hassoc (dual g) g y y
    have h2 : ∑ w, N (dual g) g w * N w y y = 1 := by
      rw [sum_eq_single one (fun w _ hw => by
        rw [h.pre.hcomm (dual g) g w, hg w hw, zero_mul])
        (fun hne => absurd (mem_univ one) hne), h.pre.hcomm (dual g) g one, h.pre.hN1,
        h.N_one_left, if_pos rfl]
    rw [h2] at h1
    rw [h1]
    exact sum_congr rfl fun w _ => by rw [h.N_dual_left g y w]
  obtain ⟨w₀, hw₀⟩ := exists_eq_ite_of_sum_mul_self_eq_one hsum
  have hex : ∃ w, N g y w ≠ 0 := ⟨w₀, by rw [hw₀ w₀, if_pos rfl]; exact one_ne_zero⟩
  have hmul : mulLabel N g y = w₀ := by
    rw [mulLabel, dif_pos hex]
    have h3 := Classical.choose_spec hex
    rw [hw₀] at h3
    by_contra hne
    rw [if_neg hne] at h3
    exact h3 rfl
  rw [hmul]
  exact hw₀ z

/-- The product of an invertible label and a label has the Frobenius–Perron dimension of that
label. -/
theorem fpdim_mulLabel (h : IsCongruenceData N dual one S d θ D γ) {g : I}
    (hg : IsInvertibleLabel N dual one g) (y : I) :
    h.fpdim (mulLabel N g y) = h.fpdim y := by
  have h1 := h.fpdim_mul g y
  rw [(h.isInvertibleLabel_iff_fpdim_eq_one g).mp hg, one_mul] at h1
  simp only [h.N_eq_ite_of_isInvertibleLabel hg, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at h1
  exact h1.symm

/-- The product of two invertible labels is invertible. -/
theorem isInvertibleLabel_mulLabel (h : IsCongruenceData N dual one S d θ D γ) {g g' : I}
    (hg : IsInvertibleLabel N dual one g) (hg' : IsInvertibleLabel N dual one g') :
    IsInvertibleLabel N dual one (mulLabel N g g') := by
  rw [h.isInvertibleLabel_iff_fpdim_eq_one, h.fpdim_mulLabel hg]
  exact (h.isInvertibleLabel_iff_fpdim_eq_one g').mp hg'

/-- A label that occurs in the product of an invertible label `g` and a label `y` is
`mulLabel N g y`. -/
theorem eq_mulLabel_of_N_ne_zero (h : IsCongruenceData N dual one S d θ D γ) {g : I}
    (hg : IsInvertibleLabel N dual one g) {y z : I} (hz : N g y z ≠ 0) : z = mulLabel N g y := by
  by_contra hne
  rw [h.N_eq_ite_of_isInvertibleLabel hg, if_neg hne] at hz
  exact hz rfl

/-- The label `mulLabel N g y` occurs once in the product of an invertible label `g` and a
label `y`. -/
theorem N_mulLabel (h : IsCongruenceData N dual one S d θ D γ) {g : I}
    (hg : IsInvertibleLabel N dual one g) (y : I) : N g y (mulLabel N g y) = 1 := by
  rw [h.N_eq_ite_of_isInvertibleLabel hg, if_pos rfl]

/-- The product with the unit label. -/
theorem mulLabel_one_left (h : IsCongruenceData N dual one S d θ D γ) (y : I) :
    mulLabel N one y = y :=
  (h.eq_mulLabel_of_N_ne_zero h.isInvertibleLabel_one (by
    rw [h.N_one_left, if_pos rfl]; exact one_ne_zero)).symm

/-- The product of the dual of an invertible label and that label is the unit label. -/
theorem mulLabel_dual_left (h : IsCongruenceData N dual one S d θ D γ) {g : I}
    (hg : IsInvertibleLabel N dual one g) : mulLabel N (dual g) g = one :=
  (h.eq_mulLabel_of_N_ne_zero (h.isInvertibleLabel_dual hg) (by
    rw [h.pre.hcomm, h.pre.hN1]; exact one_ne_zero)).symm

/-- The product of invertible labels is commutative. -/
theorem mulLabel_comm (h : IsCongruenceData N dual one S d θ D γ) {g g' : I}
    (hg : IsInvertibleLabel N dual one g) (hg' : IsInvertibleLabel N dual one g') :
    mulLabel N g g' = mulLabel N g' g :=
  h.eq_mulLabel_of_N_ne_zero hg' (by
    rw [h.pre.hcomm, h.N_mulLabel hg]; exact one_ne_zero)

/-- The product with invertible labels is associative. -/
theorem mulLabel_assoc (h : IsCongruenceData N dual one S d θ D γ) {g g' : I}
    (hg : IsInvertibleLabel N dual one g) (hg' : IsInvertibleLabel N dual one g') (y : I) :
    mulLabel N (mulLabel N g g') y = mulLabel N g (mulLabel N g' y) := by
  refine (h.eq_mulLabel_of_N_ne_zero (h.isInvertibleLabel_mulLabel hg hg') ?_).symm
  have h1 := h.pre.hassoc g g' y (mulLabel N g (mulLabel N g' y))
  simp only [h.N_eq_ite_of_isInvertibleLabel hg g', h.N_eq_ite_of_isInvertibleLabel hg' y,
    ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at h1
  rw [h1, h.N_mulLabel hg]
  exact one_ne_zero

/-! ### The group of invertible labels -/

/-- The invertible labels of modular data. -/
def Inv (_h : IsCongruenceData N dual one S d θ D γ) : Type _ :=
  {x : I // IsInvertibleLabel N dual one x}

noncomputable instance (h : IsCongruenceData N dual one S d θ D γ) : Fintype h.Inv :=
  Fintype.ofFinite {x : I // IsInvertibleLabel N dual one x}

instance (h : IsCongruenceData N dual one S d θ D γ) : DecidableEq h.Inv :=
  inferInstanceAs (DecidableEq {x : I // IsInvertibleLabel N dual one x})

/-- The invertible labels form a commutative group under the fusion rule. -/
noncomputable instance (h : IsCongruenceData N dual one S d θ D γ) : CommGroup h.Inv where
  mul a b := ⟨mulLabel N a.1 b.1, h.isInvertibleLabel_mulLabel a.2 b.2⟩
  mul_assoc a b c := Subtype.ext (h.mulLabel_assoc a.2 b.2 c.1)
  one := ⟨one, h.isInvertibleLabel_one⟩
  one_mul a := Subtype.ext (h.mulLabel_one_left a.1)
  mul_one a := Subtype.ext ((h.mulLabel_comm a.2 h.isInvertibleLabel_one).trans
    (h.mulLabel_one_left a.1))
  inv a := ⟨dual a.1, h.isInvertibleLabel_dual a.2⟩
  inv_mul_cancel a := Subtype.ext (h.mulLabel_dual_left a.2)
  mul_comm a b := Subtype.ext (h.mulLabel_comm a.2 b.2)

/-- The product of two invertible labels is their product under the fusion rule. -/
theorem Inv.coe_mul (h : IsCongruenceData N dual one S d θ D γ) (a b : h.Inv) :
    (a * b).1 = mulLabel N a.1 b.1 :=
  rfl

/-- The group of invertible labels acts on the labels by the fusion rule. -/
noncomputable instance (h : IsCongruenceData N dual one S d θ D γ) : MulAction h.Inv I where
  smul a y := mulLabel N a.1 y
  one_smul y := h.mulLabel_one_left y
  mul_smul a b y := h.mulLabel_assoc a.2 b.2 y

/-- An invertible label acts on a label by the product under the fusion rule. -/
theorem Inv.smul_def (h : IsCongruenceData N dual one S d θ D γ) (a : h.Inv) (y : I) :
    a • y = mulLabel N a.1 y :=
  rfl

/-! ### Charges -/

/-- The charge is symmetric. -/
theorem charge_comm (h : IsCongruenceData N dual one S d θ D γ) (g i : I) :
    charge S d g i = charge S d i g := by
  rw [charge, charge, h.pre.hsymm g i, mul_comm]

/-- The unit label has charge `1` with respect to every label. -/
theorem charge_one_right (h : IsCongruenceData N dual one S d θ D γ) (g : I) :
    charge S d g one = 1 := by
  rw [charge, h.pre.hone, h.pre.hd1, mul_one, div_self (h.pre.hd g)]

/-- Every label has charge `1` with respect to the unit label. -/
theorem charge_one_left (h : IsCongruenceData N dual one S d θ D γ) (i : I) :
    charge S d one i = 1 := by
  rw [h.charge_comm, h.charge_one_right]

/-- The row of the `S`-matrix of the product of an invertible label `g` and a label `z` is the
row of `z`, multiplied entry by entry by `S g y / d y`. -/
theorem S_mulLabel (h : IsCongruenceData N dual one S d θ D γ) {g : I}
    (hg : IsInvertibleLabel N dual one g) (z y : I) :
    S (mulLabel N g z) y = S g y / d y * S z y := by
  have h1 := h.pre.hS y g z
  simp only [h.N_eq_ite_of_isInvertibleLabel hg, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at h1
  rw [h.pre.hsymm (mulLabel N g z) y, h.pre.hsymm g y, h.pre.hsymm z y, div_mul_eq_mul_div,
    eq_div_iff (h.pre.hd y), h1, mul_comm]

/-- The dimension of the product of an invertible label and a label is the product of the
dimensions. -/
theorem d_mulLabel (h : IsCongruenceData N dual one S d θ D γ) {g : I}
    (hg : IsInvertibleLabel N dual one g) (z : I) : d (mulLabel N g z) = d g * d z := by
  have h1 := h.S_mulLabel hg z one
  rwa [h.pre.hone, h.pre.hone, h.pre.hone, h.pre.hd1, div_one] at h1

/-- The charge with respect to `y` is multiplicative on the product of an invertible label and
a label. -/
theorem charge_mulLabel (h : IsCongruenceData N dual one S d θ D γ) {g : I}
    (hg : IsInvertibleLabel N dual one g) (z y : I) :
    charge S d (mulLabel N g z) y = charge S d g y * charge S d z y := by
  rw [charge, charge, charge, h.S_mulLabel hg, h.d_mulLabel hg]
  have h1 := h.pre.hd g
  have h2 := h.pre.hd z
  have h3 := h.pre.hd y
  field_simp

/-- The charge with respect to an invertible label is multiplicative along the fusion rule:
if `w` occurs in the product of `y` and `z`, its charge is the product of the charges of `y`
and `z`. -/
theorem charge_eq_mul_of_N_ne_zero (h : IsCongruenceData N dual one S d θ D γ) {g : I}
    (hg : IsInvertibleLabel N dual one g) {y z w : I} (hN : N y z w ≠ 0) :
    charge S d g w = charge S d g y * charge S d g z := by
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det S).mpr h.det)
  have hv : S.mulVec (fun w => (N y z w : ℂ) *
      (S g y / d y * (S g z / d z) - d g * (S g w / d w))) = S.mulVec 0 := by
    ext x
    rw [Matrix.mulVec_zero, Pi.zero_apply, Matrix.mulVec, dotProduct]
    have h1 := h.pre.hS (mulLabel N g x) y z
    simp only [h.S_mulLabel hg, h.d_mulLabel hg] at h1
    have h2 := h.pre.hS x y z
    have h3 : d x * ∑ w, S x w * ((N y z w : ℂ) *
        (S g y / d y * (S g z / d z) - d g * (S g w / d w))) = 0 := by
      have h4 : d x * ∑ w, S x w * ((N y z w : ℂ) *
          (S g y / d y * (S g z / d z) - d g * (S g w / d w))) =
          S g y / d y * (S g z / d z) * (d x * ∑ w, (N y z w : ℂ) * S x w) -
            d g * d x * ∑ w, (N y z w : ℂ) * (S g w / d w * S x w) := by
        simp only [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun w _ => by ring
      rw [h4, ← h2, ← h1]
      ring
    exact (mul_eq_zero.mp h3).resolve_left (h.pre.hd x)
  have h0 := congrFun (hinj hv) w
  simp only [Pi.zero_apply] at h0
  rcases mul_eq_zero.mp h0 with h4 | h4
  · exact absurd (Nat.cast_eq_zero.mp h4) hN
  · have hdg := h.pre.hd g
    have hdy := h.pre.hd y
    have hdz := h.pre.hd z
    have hdw := h.pre.hd w
    have h5 : S g w / d w = S g y / d y * (S g z / d z) / d g := by
      rw [eq_div_iff hdg]
      linear_combination (-1 : ℂ) * h4
    calc charge S d g w = S g w / d w / d g := by rw [charge, div_div, mul_comm]
      _ = S g y / d y * (S g z / d z) / d g / d g := by rw [h5]
      _ = charge S d g y * charge S d g z := by
        rw [charge, charge]
        field_simp

/-- The charges of a label, as a character of the group of invertible labels. -/
noncomputable def chargeHom (h : IsCongruenceData N dual one S d θ D γ) (i : I) : h.Inv →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => charge S d g.1 i
      map_one' := h.charge_one_left i
      map_mul' := fun a b => h.charge_mulLabel a.2 b.1 i }

/-- The value of the character of the charges of a label at an invertible label is the charge. -/
theorem coe_chargeHom (h : IsCongruenceData N dual one S d θ D γ) (i : I) (g : h.Inv) :
    (h.chargeHom i g : ℂ) = charge S d g.1 i :=
  rfl

/-- The characters of the charges are multiplicative along the fusion rule. -/
theorem chargeHom_eq_mul_of_N_ne_zero (h : IsCongruenceData N dual one S d θ D γ) {i j k : I}
    (hN : N i j k ≠ 0) : h.chargeHom k = h.chargeHom i * h.chargeHom j := by
  ext g
  rw [MonoidHom.mul_apply, Units.val_mul, coe_chargeHom, coe_chargeHom, coe_chargeHom]
  exact h.charge_eq_mul_of_N_ne_zero g.2 hN

/-- The unit label has trivial charges. -/
theorem chargeHom_one (h : IsCongruenceData N dual one S d θ D γ) : h.chargeHom one = 1 := by
  ext g
  rw [coe_chargeHom, h.charge_one_right, MonoidHom.one_apply, Units.val_one]

/-- The charges of the dual label are the inverses of the charges of the label. -/
theorem chargeHom_dual (h : IsCongruenceData N dual one S d θ D γ) (i : I) :
    h.chargeHom (dual i) = (h.chargeHom i)⁻¹ := by
  have h1 := h.chargeHom_eq_mul_of_N_ne_zero (i := i) (j := dual i) (k := one)
    (by rw [h.pre.hN1]; exact one_ne_zero)
  rw [h.chargeHom_one] at h1
  refine MonoidHom.ext fun g => ?_
  have h2 := DFunLike.congr_fun h1 g
  rw [MonoidHom.one_apply, MonoidHom.mul_apply] at h2
  rw [MonoidHom.inv_apply]
  exact eq_inv_of_mul_eq_one_right h2.symm

/-- The charges of the product of an invertible label and a label. -/
theorem chargeHom_smul (h : IsCongruenceData N dual one S d θ D γ) (a : h.Inv) (i : I) :
    h.chargeHom (a • i) = h.chargeHom a.1 * h.chargeHom i :=
  h.chargeHom_eq_mul_of_N_ne_zero (by rw [Inv.smul_def, h.N_mulLabel a.2]; exact one_ne_zero)

/-! ### Every character is a charge, and the charges have equal masses -/

/-- Every character of the group of invertible labels is the character of the charges of a
label. -/
theorem exists_chargeHom_eq (h : IsCongruenceData N dual one S d θ D γ) (φ : h.Inv →* ℂˣ) :
    ∃ i, h.chargeHom i = φ := by
  classical
  by_contra hne
  simp only [not_exists] at hne
  have hsum : ∀ i, ∑ g : h.Inv, ((φ g)⁻¹ : ℂˣ) * charge S d g.1 i = 0 := fun i => by
    have h1 := sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (φ⁻¹ * h.chargeHom i)) (fun h2 =>
      hne i (MonoidHom.ext fun g => by
        have h3 := DFunLike.congr_fun h2 g
        rw [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply,
          Units.coeHom_apply, Units.val_eq_one] at h3
        exact (inv_mul_eq_one.mp h3).symm))
    rw [← h1]
    exact sum_congr rfl fun g _ => by
      rw [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.coeHom_apply,
        Units.val_mul, coe_chargeHom]
  let v : I → ℂ := fun x =>
    if hx : IsInvertibleLabel N dual one x then ((φ ⟨x, hx⟩)⁻¹ : ℂˣ) / d x else 0
  have hinj := Matrix.vecMul_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det S).mpr h.det)
  have hv : Matrix.vecMul v S = Matrix.vecMul 0 S := by
    ext i
    rw [Matrix.zero_vecMul, Pi.zero_apply, Matrix.vecMul, dotProduct]
    have h1 : ∑ x, v x * S x i = ∑ g : h.Inv, v g.1 * S g.1 i := by
      have h5 : ∑ x ∈ univ.filter (IsInvertibleLabel N dual one), v x * S x i =
          ∑ g : h.Inv, v g.1 * S g.1 i :=
        Finset.sum_subtype (p := IsInvertibleLabel N dual one)
          (F := (inferInstance : Fintype h.Inv)) _ (fun x => by simp) (fun x => v x * S x i)
      rw [← h5, Finset.sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rfl
      · simp only [v, dif_neg hx, zero_mul]
    have h2 : ∑ g : h.Inv, v g.1 * S g.1 i =
        d i * ∑ g : h.Inv, ((φ g)⁻¹ : ℂˣ) * charge S d g.1 i := by
      rw [mul_sum]
      refine sum_congr rfl fun g _ => ?_
      obtain ⟨x, hx⟩ := g
      have h3 := h.pre.hd x
      have h4 := h.pre.hd i
      simp only [v, dif_pos hx, charge]
      field_simp
    rw [h1, h2, hsum i, mul_zero]
  have h0 := congrFun (hinj hv) one
  simp only [v, dif_pos h.isInvertibleLabel_one, Pi.zero_apply, h.pre.hd1, div_one] at h0
  exact Units.ne_zero _ h0

open Classical in
/-- Multiplying the charge by the charge of a label does not change the sum of the squares of
the Frobenius–Perron dimensions of the labels of that charge. -/
theorem sum_fpdim_sq_chargeHom_mul (h : IsCongruenceData N dual one S d θ D γ) (x : I)
    (φ : h.Inv →* ℂˣ) :
    ∑ i with h.chargeHom i = h.chargeHom x * φ, h.fpdim i ^ 2 =
      ∑ i with h.chargeHom i = φ, h.fpdim i ^ 2 := by
  have key : ∀ i k, (if h.chargeHom i = φ then (N x i k : ℝ) * h.fpdim i else 0) =
      if h.chargeHom k = h.chargeHom x * φ then (N x i k : ℝ) * h.fpdim i else 0 := by
    intro i k
    by_cases hN : N x i k = 0
    · simp [hN]
    · have h1 := h.chargeHom_eq_mul_of_N_ne_zero hN
      have h2 : h.chargeHom i = φ ↔ h.chargeHom k = h.chargeHom x * φ := by
        rw [h1]
        exact ⟨fun h3 => by rw [h3], fun h3 => mul_left_cancel h3⟩
      simp only [h2]
  have h1 : h.fpdim x * ∑ i with h.chargeHom i = φ, h.fpdim i ^ 2 =
      ∑ k, ∑ i, (if h.chargeHom i = φ then (N x i k : ℝ) * h.fpdim i else 0) * h.fpdim k := by
    rw [sum_comm, sum_filter, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [pow_two, ← mul_assoc, h.fpdim_mul x i, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    · simp
  have h2 : h.fpdim x * ∑ k with h.chargeHom k = h.chargeHom x * φ, h.fpdim k ^ 2 =
      ∑ k, ∑ i, (if h.chargeHom k = h.chargeHom x * φ then (N x i k : ℝ) * h.fpdim i else 0) *
        h.fpdim k := by
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [← sum_mul, h.sum_N_mul_fpdim x k]
      ring
    · simp
  refine mul_left_cancel₀ (h.fpdim_pos x).ne' ?_
  rw [h1, h2]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by rw [key i k]

open Classical in
/-- The sum of the squares of the Frobenius–Perron dimensions of the labels of a given charge
does not depend on the charge. -/
theorem sum_fpdim_sq_chargeHom_eq (h : IsCongruenceData N dual one S d θ D γ)
    (φ ψ : h.Inv →* ℂˣ) :
    ∑ i with h.chargeHom i = φ, h.fpdim i ^ 2 = ∑ i with h.chargeHom i = ψ, h.fpdim i ^ 2 := by
  obtain ⟨x, hx⟩ := h.exists_chargeHom_eq (φ * ψ⁻¹)
  have h1 := h.sum_fpdim_sq_chargeHom_mul x ψ
  have h2 : φ * ψ⁻¹ * ψ = φ := MonoidHom.ext fun g => by simp
  rwa [hx, h2] at h1

open Classical in
/-- The sum of the squares of the Frobenius–Perron dimensions of all labels is the number of
invertible labels times the sum over the labels of a given charge. -/
theorem card_mul_sum_fpdim_sq (h : IsCongruenceData N dual one S d θ D γ) (φ : h.Inv →* ℂˣ) :
    (Nat.card h.Inv : ℝ) * ∑ i with h.chargeHom i = φ, h.fpdim i ^ 2 = ∑ i, h.fpdim i ^ 2 := by
  have : NeZero ((Monoid.exponent h.Inv : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have : Fintype (h.Inv →* ℂˣ) := Fintype.ofFinite _
  rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity h.Inv ℂ, Nat.card_eq_fintype_card,
    ← sum_fiberwise univ h.chargeHom fun i => h.fpdim i ^ 2,
    sum_congr rfl fun ψ _ => h.sum_fpdim_sq_chargeHom_eq ψ φ, sum_const, card_univ, nsmul_eq_mul]

/-! ### Labels fixed by an invertible label -/

/-- If `y` occurs in the product of an invertible label `g` and `y`, then
`S g y = (θ g)⁻¹ * d y`. -/
theorem S_eq_of_N_self_ne_zero (h : IsCongruenceData N dual one S d θ D γ) {g y : I}
    (hg : IsInvertibleLabel N dual one g) (hy : N g y y ≠ 0) : S g y = (θ g)⁻¹ * d y := by
  have h1 := h.pre.hθ g y
  simp only [h.N_eq_ite_of_isInvertibleLabel hg, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at h1
  rw [← h.eq_mulLabel_of_N_ne_zero hg hy] at h1
  rw [eq_inv_mul_iff_mul_eq₀ (h.pre.hθ0 g)]
  exact mul_left_cancel₀ (h.pre.hθ0 y) (by linear_combination h1)

/-- All labels that occur in their product with an invertible label `g` have the same charge
with respect to `g`. -/
theorem charge_eq_of_N_self_ne_zero (h : IsCongruenceData N dual one S d θ D γ) {g y : I}
    (hg : IsInvertibleLabel N dual one g) (hy : N g y y ≠ 0) :
    charge S d g y = (θ g)⁻¹ / d g := by
  have h1 := h.pre.hd g
  have h2 := h.pre.hd y
  rw [charge, h.S_eq_of_N_self_ne_zero hg hy]
  field_simp

/-! ### The `S`-matrix on the invertible labels -/

/-- If the unit label is the only invertible label whose charges with respect to all
invertible labels are `1`, a family of coefficients on the invertible labels that is
orthogonal to all columns of the `S`-matrix on the invertible labels is zero. -/
theorem eq_zero_of_sum_mul_S_eq_zero (h : IsCongruenceData N dual one S d θ D γ)
    (hiso : ∀ g, IsInvertibleLabel N dual one g →
      (∀ g', IsInvertibleLabel N dual one g' → charge S d g' g = 1) → g = one)
    (u : h.Inv → ℂ) (hu : ∀ b : h.Inv, ∑ a : h.Inv, u a * S a.1 b.1 = 0) : u = 0 := by
  classical
  have hchar : ∀ k : h.Inv, ∑ b : h.Inv, charge S d k.1 b.1 =
      if k = 1 then (Fintype.card h.Inv : ℂ) else 0 := by
    intro k
    have h1 : ∑ b : h.Inv, charge S d k.1 b.1 =
        ∑ b : h.Inv, (Units.coeHom ℂ).comp (h.chargeHom k.1) b :=
      sum_congr rfl fun b _ => by
        rw [MonoidHom.comp_apply, Units.coeHom_apply, coe_chargeHom, h.charge_comm]
    have h5 : ∑ b : h.Inv, (Units.coeHom ℂ).comp (h.chargeHom k.1) b =
        ((if (Units.coeHom ℂ).comp (h.chargeHom k.1) = 1 then Fintype.card h.Inv else 0 : ℕ) : ℂ) :=
      sum_hom_units _
    rw [h1, h5, Nat.cast_ite, Nat.cast_zero]
    refine if_congr ⟨fun h2 => ?_, fun h2 => ?_⟩ rfl rfl
    · refine Subtype.ext (hiso k.1 k.2 fun g' hg' => ?_)
      exact DFunLike.congr_fun h2 (⟨g', hg'⟩ : h.Inv)
    · rw [h2]
      refine MonoidHom.ext fun b => ?_
      rw [MonoidHom.comp_apply, Units.coeHom_apply, coe_chargeHom, MonoidHom.one_apply]
      exact h.charge_one_right b.1
  funext a
  have h1 : ∑ b : h.Inv, charge S d (a⁻¹).1 b.1 / d b.1 * ∑ c : h.Inv, u c * S c.1 b.1 = 0 :=
    sum_eq_zero fun b _ => by rw [hu b, mul_zero]
  have h2 : ∑ b : h.Inv, charge S d (a⁻¹).1 b.1 / d b.1 * ∑ c : h.Inv, u c * S c.1 b.1 =
      ∑ c : h.Inv, u c * d c.1 * ∑ b : h.Inv, charge S d (a⁻¹ * c).1 b.1 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
    have h3 := h.pre.hd c.1
    have h4 := h.pre.hd b.1
    rw [Inv.coe_mul, h.charge_mulLabel (a⁻¹).2]
    simp only [charge]
    field_simp
  rw [h2] at h1
  simp only [hchar, inv_mul_eq_one, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true] at h1
  have h5 : (Fintype.card h.Inv : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases mul_eq_zero.mp h1 with h6 | h6
  · rcases mul_eq_zero.mp h6 with h7 | h7
    · exact h7
    · exact absurd h7 (h.pre.hd a.1)
  · exact absurd h6 h5

/-- If the unit label is the only invertible label whose charges with respect to all
invertible labels are `1`, the `S`-matrix restricted to the invertible labels is invertible. -/
theorem isUnit_det_of_charge (h : IsCongruenceData N dual one S d θ D γ)
    [Fintype {x : I // IsInvertibleLabel N dual one x}]
    (hiso : ∀ g, IsInvertibleLabel N dual one g →
      (∀ g', IsInvertibleLabel N dual one g' → charge S d g' g = 1) → g = one) :
    IsUnit (Matrix.of fun a b : {x : I // IsInvertibleLabel N dual one x} => S a.1 b.1).det := by
  refine (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.vecMul_injective_iff_isUnit.mp ?_)
  intro v w hvw
  have h1 : v - w = 0 := by
    refine h.eq_zero_of_sum_mul_S_eq_zero hiso (v - w) fun b => ?_
    have h2 := congrFun hvw b
    simp only [Matrix.vecMul, dotProduct] at h2
    have h3 : ∀ f : {x : I // IsInvertibleLabel N dual one x} → ℂ,
        ∑ a : h.Inv, f a = ∑ a, f a :=
      fun f => Finset.sum_congr
        (Finset.ext fun x =>
          ⟨fun _ => @Finset.mem_univ _ ‹Fintype {x : I // IsInvertibleLabel N dual one x}› x,
            fun _ => @Finset.mem_univ _ (inferInstance : Fintype h.Inv) x⟩)
        fun _ _ => rfl
    refine (h3 fun a => (v - w) a * S a.1 b.1).trans ?_
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr h2
  exact sub_eq_zero.mp h1

end IsCongruenceData

end ModularData
