import Canon.Other.Proofs.Lemmas.Knot.CableSurface.GapLift
import Canon.Other.Proofs.Lemmas.Manifold.Torus.LineFamily
import Mathlib.Analysis.Complex.Convex

/-!
# The level sets in the cable space: connectedness and Euler characteristic

Over a part of the orbit space off `0` with lifts of the gap angle and of a `q`-th root a level
set is a product with `|k| q` points, and over the half plane `Re ζ < 1 / 2` it shrinks onto its
`|k|` points over `0`. Covering the orbit space by these gives the Euler characteristic
`|k| (1 - q)`; lifting a loop that runs from `0` once round the hole shows the level set connected.

## Main results

* `Canon.CableSurface.hasEulerChar_level`
* `Canon.CableSurface.isConnected_level`
-/

noncomputable section

open Set Topology unitInterval
open scoped ComplexConjugate

namespace Canon.CableSurface

variable {p : ℤ} {q : ℕ} {k : ℤ} {v : Circle}

/-- A point over the orbit space is in the cable space. -/
theorem mem_space_of_mem_base (hq : 1 ≤ q) {x : Circle × ℂ} (h : orbitCoord p q x ∈ base q) :
    x ∈ space p q := by
  refine ⟨?_, h.1⟩
  have h2 := h.2
  rw [norm_orbitCoord] at h2
  have := (pow_le_pow_iff_left₀ (by positivity) zero_le_two (by omega)).1 h2
  linarith

/-- The orbit coordinate of the cable space lies in the orbit space. -/
theorem orbitCoord_mem_base (x : space p q) : orbitCoord p q x.1 ∈ base q := by
  refine ⟨x.2.2, ?_⟩
  rw [norm_orbitCoord]
  exact pow_le_pow_left₀ (by positivity) (by linarith [x.2.1]) q

/-- The level function by the phase of the bent coordinate. -/
theorem levelMap_eq (k : ℤ) (x : space p q) :
    levelMap p q k 1 x = x.1.1 ^ k * Circle.exp (Complex.arg (gap (orbitCoord p q x.1))) := by
  show x.1.1 ^ k * gapAngle p q x ^ (1 : ℤ) = _
  rw [zpow_one]
  congr 1
  refine Circle.ext ?_
  show gap (orbitCoord p q x.1) / (‖gap (orbitCoord p q x.1)‖ : ℂ) = _
  rw [div_eq_iff (by simpa using gap_ne_zero (orbitCoord_ne_one p q x)), mul_comm, Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]

variable (p q k) in
/-- The point with coordinates `(s, z)` for the value `a` of the lifted gap angle. -/
def point (a : ℝ) (s : Circle) (z : ℂ) : Circle × ℂ :=
  (s * Circle.exp (-(a / k)), (Circle.exp (-(p * a / (k * q))) : ℂ) * z / 2)

variable (k) in
/-- The coordinate `s` of a point. -/
def turnCoord (a : ℝ) (x : Circle × ℂ) : Circle := x.1 * Circle.exp (a / k)

variable (p q k) in
/-- The coordinate `z` of a point. -/
def rootCoord (a : ℝ) (x : Circle × ℂ) : ℂ := (Circle.exp (p * a / (k * q)) : ℂ) * (2 * x.2)

theorem point_coords (a : ℝ) (x : Circle × ℂ) :
    point p q k a (turnCoord k a x) (rootCoord p q k a x) = x := by
  refine Prod.ext ?_ ?_
  · show x.1 * Circle.exp (a / k) * Circle.exp (-(a / k)) = x.1
    rw [mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, mul_one]
  · show (Circle.exp (-(p * a / (k * q))) : ℂ) * ((Circle.exp (p * a / (k * q)) : ℂ) *
      (2 * x.2)) / 2
      = x.2
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero,
      Circle.coe_one, one_mul, mul_div_cancel_left₀ _ (two_ne_zero' ℂ)]

theorem turnCoord_point (a : ℝ) (s : Circle) (z : ℂ) :
    turnCoord k a (point p q k a s z) = s := by
  rw [turnCoord, point, mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, mul_one]

theorem rootCoord_point (a : ℝ) (s : Circle) (z : ℂ) :
    rootCoord p q k a (point p q k a s z) = z := by
  rw [rootCoord, point, mul_div_cancel₀ _ (two_ne_zero' ℂ), ← mul_assoc, ← Circle.coe_mul,
    ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one, one_mul]

theorem orbitCoord_point (hq : 1 ≤ q) (a : ℝ) (s : Circle) (z : ℂ) :
    orbitCoord p q (point p q k a s z) = z ^ q * ((s ^ (-p) : Circle) : ℂ) := by
  rw [orbitCoord, point, mul_div_cancel₀ _ (two_ne_zero' ℂ), mul_pow, mul_zpow, Circle.coe_mul]
  have h : ((Circle.exp (-(p * a / (k * q))) ^ q * Circle.exp (-(a / k)) ^
      (-p) : Circle) : ℂ) = 1 := by
    rw [← Circle.exp_natCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add, ← Circle.coe_one,
      ← Circle.exp_zero]
    congr 2
    have : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    field_simp
    push_cast
    ring
  rw [Circle.coe_mul, Circle.coe_pow] at h
  linear_combination z ^ q * ((s ^ (-p) : Circle) : ℂ) * h

theorem rootCoord_pow (hq : 1 ≤ q) (a : ℝ) (x : Circle × ℂ) :
    rootCoord p q k a x ^ q = orbitCoord p q x * ((turnCoord k a x ^ p : Circle) : ℂ) := by
  conv_rhs => rw [← point_coords (p := p) (q := q) (k := k) a x, orbitCoord_point hq,
    turnCoord_point]
  rw [mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one, mul_one]

theorem exp_div_zpow (hk : k ≠ 0) (a : ℝ) : Circle.exp (a / k) ^ k = Circle.exp a := by
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hk)]

/-- The coordinate `s` of a point of a level set is a root of the level. -/
theorem turnCoord_zpow (hk : k ≠ 0) (y : levelMap p q k 1 ⁻¹' {v}) {a : ℝ}
    (ha : Circle.exp a = Circle.exp (Complex.arg (gap (orbitCoord p q y.1.1)))) :
    turnCoord k a y.1.1 ^ k = v := by
  rw [turnCoord, mul_zpow, exp_div_zpow hk, ha, ← levelMap_eq]
  exact y.2

/-- A point given by coordinates lies in the level set. -/
theorem levelMap_point (hk : k ≠ 0) {a : ℝ} {s : Circle} {z : ℂ}
    (h : point p q k a s z ∈ space p q) (hs : s ^ k = v)
    (ha : Circle.exp a = Circle.exp (Complex.arg (gap (orbitCoord p q (point p q k a s z))))) :
    levelMap p q k 1 ⟨point p q k a s z, h⟩ = v := by
  rw [levelMap_eq]
  show (s * Circle.exp (-(a / k))) ^ k * _ = v
  rw [← ha, ← neg_div, mul_zpow, exp_div_zpow hk, mul_assoc, ← Circle.exp_add, neg_add_cancel,
    Circle.exp_zero, mul_one, hs]

variable (p q k v) in
/-- The part of a level set over a part of the plane. -/
def over (A : Set ℂ) : Set (levelMap p q k 1 ⁻¹' {v}) := {y | orbitCoord p q y.1.1 ∈ A}

theorem isOpen_over {A : Set ℂ} (hA : IsOpen A) : IsOpen (over p q k v A) :=
  hA.preimage ((continuous_orbitCoord p q).comp
      (continuous_subtype_val.comp continuous_subtype_val))

variable (p q k v) in
/-- The points of a level set over a point other than `0`, in coordinates. -/
abbrev Fibre : Type := {x : Circle × Circle // x.1 ^ k = v ∧ x.2 ^ q = x.1 ^ p}

/-- The roots of integral order of a point of the circle. -/
theorem nonempty_zrootsEquiv (hk : k ≠ 0) (v : Circle) :
    Nonempty (Fin k.natAbs ≃ {s : Circle // s ^ k = v}) := by
  have hn : 0 < k.natAbs := Int.natAbs_pos.2 hk
  rcases k.natAbs_eq with h | h
  · obtain ⟨e⟩ := TorusLineFamily.exists_roots_equiv hn v
    exact ⟨e.trans (Equiv.subtypeEquivRight fun s => by
      conv_rhs => rw [h, zpow_natCast])⟩
  · obtain ⟨e⟩ := TorusLineFamily.exists_roots_equiv hn v⁻¹
    exact ⟨e.trans (Equiv.subtypeEquivRight fun s => by
      conv_rhs => rw [h, zpow_neg, zpow_natCast, inv_eq_iff_eq_inv])⟩

/-- A fibre has `|k| q` points. -/
theorem nonempty_fibreEquiv (hq : 1 ≤ q) (hk : k ≠ 0) (p : ℤ) (v : Circle) :
    Nonempty (Fin k.natAbs × Fin q ≃ Fibre p q k v) := by
  obtain ⟨e⟩ := nonempty_zrootsEquiv hk v
  have hr : ∀ s : Circle, Nonempty (Fin q ≃ {t : Circle // t ^ q = s ^ p}) := fun s =>
    TorusLineFamily.exists_roots_equiv hq (s ^ p)
  exact ⟨(((e.prodCongr (Equiv.refl (Fin q))).trans (Equiv.sigmaEquivProd _ _).symm).trans
    (Equiv.sigmaCongrRight fun s => (hr s.1).some)).trans
    { toFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      invFun := fun x => ⟨⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }⟩

/-- A finite discrete space has its number of points as Euler characteristic. -/
theorem hasEulerChar_of_equiv_fin {X : Type} [TopologicalSpace X] [DiscreteTopology X] {n : ℕ}
    (e : Fin n ≃ X) : HasEulerChar X n := by
  suffices h : ∀ n : ℕ, HasEulerChar (Fin n) n from
    (h n).of_homeomorph { toEquiv := e
                          continuous_toFun := continuous_of_discreteTopology
                          continuous_invFun := continuous_of_discreteTopology }
  intro n
  induction n with
  | zero => exact hasEulerChar_of_isEmpty
  | succ n ih =>
    have h := (ih.sum (hasEulerChar_of_contractible (X := Unit))).of_homeomorph
      (Y := Fin (n + 1))
      { toEquiv := (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    exact_mod_cast h

theorem continuousOn_root : ContinuousOn (root q) {ζ : ℂ | 0 < ζ.re} := fun ζ hζ => by
  rcases eq_or_ne q 0 with rfl | hq
  · exact (continuousWithinAt_const (b := (1 : ℂ))).congr (fun z _ => by simp [root])
      (by simp [root])
  · exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (le_of_lt hζ)) (by
      rw [Complex.inv_re, Complex.natCast_re]
      exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hq)
        (Complex.normSq_pos.2 (by exact_mod_cast hq)))).continuousWithinAt

/-- Off a ray and in the right half plane a level set is a product with a fibre. -/
theorem exists_pieceHomeomorph (hq : 1 ≤ q) (hk : k ≠ 0) {A : Set ℂ} (e : Circle)
    (hA : A ⊆ slitSet e) (hA' : A ⊆ {ζ | 0 < ζ.re}) :
    ∃ φ : over p q k v A ≃ₜ ↥(A ∩ base q) × Fibre p q k v,
      ∀ y, ((φ y).1 : ℂ) = orbitCoord p q y.1.1.1 := by
  let a : ↥(over p q k v A) → ℝ := fun y => slitLift e (orbitCoord p q y.1.1.1)
  have ha : ∀ y, Circle.exp (a y) = Circle.exp (Complex.arg (gap (orbitCoord p q y.1.1.1))) :=
    fun y => circleExp_slitLift e (orbitCoord_ne_one p q y.1.1)
  have hne : ∀ ζ : ℂ, ζ ∈ A → root q ζ ≠ 0 := fun ζ hζ h0 => by
    have := root_pow q hq ζ
    rw [h0, zero_pow (by omega)] at this
    exact absurd (show 0 < ζ.re from hA' hζ) (by rw [← this]; simp)
  let t : ↥(over p q k v A) → ℂ := fun y =>
    rootCoord p q k (a y) y.1.1.1 / root q (orbitCoord p q y.1.1.1)
  have ht : ∀ y, t y ^ q = ((turnCoord k (a y) y.1.1.1 ^ p : Circle) : ℂ) := fun y => by
    have h0 : orbitCoord p q y.1.1.1 ≠ 0 := fun h => by
      have : 0 < (orbitCoord p q y.1.1.1).re := hA' y.2
      rw [h] at this
      simp at this
    simp only [t, div_pow, root_pow q hq, rootCoord_pow hq]
    exact mul_div_cancel_left₀ _ h0
  have htn : ∀ y, ‖t y‖ = 1 := fun y => by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := q) (by omega), ← norm_pow, ht,
      Circle.norm_coe]
  have horb : ∀ (z : ↥(A ∩ base q)) (x : Fibre p q k v),
      orbitCoord p q (point p q k (slitLift e z) x.1.1 ((x.1.2 : ℂ) * root q z)) = z :=
          fun z x => by
    rw [orbitCoord_point hq, mul_pow, root_pow q hq, ← Circle.coe_pow, x.2.2, mul_right_comm,
      ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one, one_mul]
  have hac : Continuous a := (continuousOn_slitLift e).comp_continuous
    ((continuous_orbitCoord p q).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))) fun y => hA y.2
  have hrc : Continuous fun y : ↥(over p q k v A) => root q (orbitCoord p q y.1.1.1) :=
    continuousOn_root.comp_continuous ((continuous_orbitCoord p q).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))) fun y => hA' y.2
  have htc : Continuous t := by
    refine Continuous.div ?_ hrc fun y => hne _ y.2
    simp only [rootCoord]
    fun_prop
  have hinv : Continuous fun zx : ↥(A ∩ base q) × Fibre p q k v =>
      point p q k (slitLift e zx.1) zx.2.1.1 ((zx.2.1.2 : ℂ) * root q zx.1) := by
    have h1 : Continuous fun zx : ↥(A ∩ base q) × Fibre p q k v => slitLift e zx.1 :=
      (continuousOn_slitLift e).comp_continuous (by fun_prop) fun zx => hA zx.1.2.1
    have h2 : Continuous fun zx : ↥(A ∩ base q) × Fibre p q k v => root q zx.1 :=
      continuousOn_root.comp_continuous (by fun_prop) fun zx => hA' zx.1.2.1
    simp only [point]
    fun_prop
  exact ⟨{
    toFun := fun y => (⟨orbitCoord p q y.1.1.1, y.2, orbitCoord_mem_base y.1.1⟩,
      ⟨(turnCoord k (a y) y.1.1.1, ⟨t y, mem_sphere_zero_iff_norm.2 (htn y)⟩),
        turnCoord_zpow hk y.1 (ha y), Circle.ext (by rw [Circle.coe_pow]; exact ht y)⟩)
    invFun := fun zx => ⟨⟨⟨point p q k (slitLift e zx.1) zx.2.1.1 ((zx.2.1.2 : ℂ) * root q zx.1),
      mem_space_of_mem_base hq (by rw [horb]; exact zx.1.2.2)⟩,
      levelMap_point hk _ zx.2.2.1 (by
        rw [horb]
        exact circleExp_slitLift e (ne_one_of_mem_base zx.1.2.2))⟩,
      show orbitCoord p q _ ∈ A by rw [horb]; exact zx.1.2.1⟩
    left_inv := fun y => Subtype.ext (Subtype.ext (Subtype.ext (by
      show point p q k (a y) _ (t y * root q _) = _
      rw [div_mul_cancel₀ _ (hne _ y.2), point_coords])))
    right_inv := fun zx => by
      refine Prod.ext (Subtype.ext (horb _ _)) (Subtype.ext (Prod.ext ?_ (Circle.ext ?_)))
      · simp only [a, horb, turnCoord_point]
      · simp only [t, a, horb, rootCoord_point]
        exact mul_div_cancel_right₀ _ (hne _ zx.1.2.1)
    continuous_toFun := by
      refine Continuous.prodMk (Continuous.subtype_mk ((continuous_orbitCoord p q).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))) _)
        (Continuous.subtype_mk (Continuous.prodMk ?_ (htc.subtype_mk _)) _)
      simp only [turnCoord]
      fun_prop
    continuous_invFun := ((hinv.subtype_mk _).subtype_mk _).subtype_mk _ }, fun _ => rfl⟩

/-- Over a contractible such part a level set has Euler characteristic `|k| q`. -/
theorem hasEulerChar_piece (hq : 1 ≤ q) (hk : k ≠ 0) {A : Set ℂ} (e : Circle)
    (hA : A ⊆ slitSet e) (hA' : A ⊆ {ζ | 0 < ζ.re}) [ContractibleSpace ↥(A ∩ base q)] :
    HasEulerChar (over p q k v A) (|k| * q) := by
  obtain ⟨φ, -⟩ := exists_pieceHomeomorph (p := p) (v := v) hq hk e hA hA'
  obtain ⟨f⟩ := nonempty_fibreEquiv hq hk p v
  have : Finite (Fibre p q k v) := Finite.of_equiv _ f
  have h : HasEulerChar (Fibre p q k v) (|k| * q) := by
    rw [Int.abs_eq_natAbs, ← Nat.cast_mul]
    exact hasEulerChar_of_equiv_fin (finProdFinEquiv.symm.trans f)
  exact h.of_homotopyEquiv ((φ.toHomotopyEquiv.trans (((ContractibleSpace.hequiv
    (X := ↥(A ∩ base q)) (Y := Unit)).some.prodCongr (ContinuousMap.HomotopyEquiv.refl _)).trans
      (Homeomorph.uniqueProd Unit (Fibre p q k v)).toHomotopyEquiv)).symm)

/-- Inclusion and exclusion for the parts of a level set over open parts of the plane. -/
theorem hasEulerChar_over_of_cover {A A₁ A₂ : Set ℂ} (h₁ : IsOpen A₁) (h₂ : IsOpen A₂)
    (hs₁ : A₁ ⊆ A) (hs₂ : A₂ ⊆ A) (hcov : A ∩ base q ⊆ A₁ ∪ A₂) {a b c : ℤ}
    (ha : HasEulerChar (over p q k v A₁) a) (hb : HasEulerChar (over p q k v A₂) b)
    (hc : HasEulerChar (over p q k v (A₁ ∩ A₂)) c) :
    HasEulerChar (over p q k v A) (a + b - c) := by
  let ι : ∀ B : Set ℂ, B ⊆ A → (over p q k v B ≃ₜ
      ↥(Subtype.val ⁻¹' over p q k v B : Set (over p q k v A))) := fun B hB =>
    { toFun := fun y => ⟨⟨y.1, hB y.2⟩, y.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact HasEulerChar.of_cover ((isOpen_over h₁).preimage continuous_subtype_val)
    ((isOpen_over h₂).preimage continuous_subtype_val)
    (eq_univ_of_forall fun y => hcov ⟨y.2, orbitCoord_mem_base y.1.1⟩)
    (ha.of_homeomorph (ι A₁ hs₁)) (hb.of_homeomorph (ι A₂ hs₂))
    (hc.of_homeomorph (ι _ (inter_subset_left.trans hs₁)))

theorem hasEulerChar_over_of_disjoint {A : Set ℂ} (hA : A ∩ base q = ∅) :
    HasEulerChar (over p q k v A) 0 :=
  have : IsEmpty (over p q k v A) :=
    ⟨fun y => (hA.subset ⟨y.2, orbitCoord_mem_base y.1.1⟩).elim⟩
  hasEulerChar_of_isEmpty

theorem coe_exp_pi : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]

theorem leftHalf_subset_slitSet : {ζ : ℂ | ζ.re < 1} ⊆ slitSet (Circle.exp Real.pi) :=
  fun ζ (hζ : ζ.re < 1) => by
    show (ζ - 1) * conj ((Circle.exp Real.pi : Circle) : ℂ) ∈ Complex.slitPlane
    rw [coe_exp_pi]
    exact Complex.mem_slitPlane_iff.2 (Or.inl (by simp; linarith))

/-- The part over the half plane at `0` is star-shaped about `0`. -/
theorem smul_mem_leftHalf {ζ : ℂ} (h : ζ ∈ {z : ℂ | z.re < 1 / 2} ∩ base q) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (t : ℂ) * ζ ∈ {z : ℂ | z.re < 1 / 2} ∩ base q := by
  obtain ⟨hre, -, hb⟩ := h
  simp only [mem_ofPred_eq] at hre
  have hlt : t * ζ.re < 1 / 2 := by
    rcases le_or_gt ζ.re 0 with h0 | h0
    · linarith [mul_nonpos_of_nonneg_of_nonpos ht0 h0]
    · nlinarith [mul_le_of_le_one_left h0.le ht1]
  refine ⟨by simpa using hlt, ?_, ?_⟩
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.one_re, le_abs]
    right; linarith
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans hb

/-- The bent coordinate has phase `π` at `0`. -/
theorem exp_pi_eq_gap_zero : Circle.exp Real.pi = Circle.exp (Complex.arg (gap 0)) := by
  rw [gap_of_small (by norm_num), Complex.arg_neg_one]

variable (v) in
/-- The points over `0` are the roots of the level. -/
theorem nonempty_coreHomeomorph (hq : 1 ≤ q) (hk : k ≠ 0) :
    Nonempty (over p q k v {0} ≃ₜ {s : Circle // s ^ k = v}) := by
  have hz : ∀ y : over p q k v {0}, y.1.1.1.2 = 0 := fun y => by
    have h : ‖orbitCoord p q y.1.1.1‖ = 0 := norm_eq_zero.2 y.2
    rw [norm_orbitCoord, pow_eq_zero_iff (by omega)] at h
    simpa using h
  have h0 : ∀ s : Circle, orbitCoord p q (point p q k Real.pi s 0) = 0 := fun s => by
    rw [orbitCoord_point hq, zero_pow (by omega), zero_mul]
  have hb : (0 : ℂ) ∈ base q := ⟨by norm_num, by simp⟩
  exact ⟨{
    toFun := fun y => ⟨turnCoord k Real.pi y.1.1.1, turnCoord_zpow hk y.1 (by
      rw [show orbitCoord p q y.1.1.1 = 0 from y.2]; exact exp_pi_eq_gap_zero)⟩
    invFun := fun s => ⟨⟨⟨point p q k Real.pi s.1 0,
        mem_space_of_mem_base hq (by rw [h0]; exact hb)⟩,
      levelMap_point hk _ s.2 (by rw [h0]; exact exp_pi_eq_gap_zero)⟩, h0 _⟩
    left_inv := fun y => Subtype.ext (Subtype.ext (Subtype.ext (by
      show point p q k Real.pi _ 0 = y.1.1.1
      conv_rhs => rw [← point_coords (p := p) (q := q) (k := k) Real.pi y.1.1.1]
      simp [rootCoord, hz y])))
    right_inv := fun s => Subtype.ext (turnCoord_point _ _ _)
    continuous_toFun := Continuous.subtype_mk (by simp only [turnCoord]; fun_prop) _
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
      simp only [point]
      fun_prop }⟩

/-- The shrinking of the part over the half plane at `0` onto the points over `0`. -/
theorem exists_shrink (hq : 1 ≤ q) (hk : k ≠ 0) :
    ∃ H : C(I × over p q k v {z | z.re < 1 / 2}, over p q k v {z | z.re < 1 / 2}),
      (∀ y, H (0, y) = y) ∧ (∀ y, (H (1, y) : levelMap p q k 1 ⁻¹' {v}) ∈ over p q k v {0}) ∧
      ∀ y : over p q k v {z | z.re < 1 / 2}, (y : levelMap p q k 1 ⁻¹' {v}) ∈ over p q k v {0} →
        H (1, y) = y := by
  set U := over p q k v {z | z.re < 1 / 2}
  set m := Circle.exp Real.pi
  let ζ : U → ℂ := fun y => orbitCoord p q y.1.1.1
  have hζ : ∀ y, ζ y ∈ {z : ℂ | z.re < 1 / 2} ∩ base q := fun y =>
    ⟨y.2, orbitCoord_mem_base y.1.1⟩
  let a : U → ℝ := fun y => slitLift m (ζ y)
  let z' : I × U → ℂ := fun x => ((((1 - x.1 : ℝ) ^ q : ℝ)) : ℂ) * ζ x.2
  have hz' : ∀ x, z' x ∈ {z : ℂ | z.re < 1 / 2} ∩ base q := fun x =>
    smul_mem_leftHalf (hζ x.2) (pow_nonneg (sub_nonneg.2 x.1.2.2) q)
      (pow_le_one₀ (sub_nonneg.2 x.1.2.2) (sub_le_self _ x.1.2.1))
  let P : I × U → Circle × ℂ := fun x => point p q k (slitLift m (z' x))
    (turnCoord k (a x.2) x.2.1.1.1) (((1 - x.1 : ℝ) : ℂ) * rootCoord p q k (a x.2) x.2.1.1.1)
  have hP : ∀ x, orbitCoord p q (P x) = z' x := fun x => by
    simp only [P, z', orbitCoord_point hq, mul_pow, rootCoord_pow hq, mul_assoc, ← Circle.coe_mul,
      ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one, mul_one, Complex.ofReal_pow]
    rfl
  have hlift : ∀ x, Circle.exp (slitLift m (z' x)) =
      Circle.exp (Complex.arg (gap (orbitCoord p q (P x)))) := fun x => by
    rw [hP]; exact circleExp_slitLift m (ne_one_of_mem_base (hz' x).2)
  have hslit : ∀ w : ℂ, w ∈ {z : ℂ | z.re < 1 / 2} ∩ base q → w ∈ slitSet m := fun w hw =>
    leftHalf_subset_slitSet (show w.re < 1 by have : w.re < 1 / 2 := hw.1; linarith)
  have hζc : Continuous ζ := (continuous_orbitCoord p q).comp (by fun_prop)
  have hac : Continuous a :=
    (continuousOn_slitLift m).comp_continuous hζc fun y => hslit _ (hζ y)
  have hz'c : Continuous z' := by fun_prop
  have hPc : Continuous P := by
    have : Continuous fun x => slitLift m (z' x) :=
      (continuousOn_slitLift m).comp_continuous hz'c fun x => hslit _ (hz' x)
    simp only [P, point, turnCoord, rootCoord]
    fun_prop
  refine ⟨⟨fun x => ⟨⟨⟨P x, mem_space_of_mem_base hq (by rw [hP]; exact (hz' x).2)⟩,
    levelMap_point hk _ (turnCoord_zpow hk x.2.1
      (circleExp_slitLift m (orbitCoord_ne_one p q x.2.1.1))) (hlift x)⟩,
    show orbitCoord p q (P x) ∈ _ by rw [hP]; exact (hz' x).1⟩,
    ((hPc.subtype_mk _).subtype_mk _).subtype_mk _⟩, fun y => ?_, fun y => ?_, fun y hy => ?_⟩
  · refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    show P (0, y) = y.1.1.1
    simp [P, z', a, ζ, point_coords]
  · show orbitCoord p q (P (1, y)) = 0
    rw [hP]
    simp [z', zero_pow (by omega : q ≠ 0)]
  · refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    show P (1, y) = y.1.1.1
    have h0 : orbitCoord p q y.1.1.1 = 0 := hy
    have hw : rootCoord p q k (a y) y.1.1.1 = 0 := by
      have := rootCoord_pow (p := p) (k := k) hq (a y) y.1.1.1
      rw [h0, zero_mul, pow_eq_zero_iff (by omega)] at this
      exact this
    conv_rhs => rw [← point_coords (p := p) (q := q) (k := k) (a y) y.1.1.1]
    simp only [a, ζ, h0] at hw
    simp [P, z', a, ζ, h0, hw]

/-- Over the half plane at `0` a level set has Euler characteristic `|k|`. -/
theorem hasEulerChar_leftHalf (hq : 1 ≤ q) (hk : k ≠ 0) :
    HasEulerChar (over p q k v {z | z.re < 1 / 2}) |k| := by
  obtain ⟨φ⟩ := nonempty_coreHomeomorph (p := p) (v := v) hq hk
  obtain ⟨e⟩ := nonempty_zrootsEquiv hk v
  have : Finite {s : Circle // s ^ k = v} := Finite.of_equiv _ e
  obtain ⟨H, h0, h1, hfix⟩ := exists_shrink (p := p) (v := v) hq hk
  obtain ⟨E⟩ := exists_homotopyEquiv_of_shrink (A := over p q k v {0})
    (fun y (hy : orbitCoord p q y.1.1 = 0) => show (orbitCoord p q y.1.1).re < 1 / 2 by
      rw [hy]; norm_num) H h0 h1 hfix
  rw [Int.abs_eq_natAbs]
  exact ((hasEulerChar_of_equiv_fin e).of_homeomorph φ.symm).of_homotopyEquiv E

theorem mem_sector_pi_iff (e : Circle) (ζ : ℂ) :
    ζ ∈ sector e Real.pi ↔ 1 / 4 < ζ.re ∧ ζ ∈ slitSet e := by
  refine and_congr_right fun _ => ⟨And.left, fun h => ⟨h, abs_lt.2 ⟨Complex.neg_pi_lt_arg _, ?_⟩⟩⟩
  exact (Complex.arg_le_pi _).lt_of_ne (Complex.mem_slitPlane_iff_arg.1 h).1

theorem mem_slitSet_up (ζ : ℂ) :
    ζ ∈ slitSet (Circle.exp (Real.pi / 2)) ↔ 0 < ζ.im ∨ ζ.re ≠ 1 := by
  show (ζ - 1) * conj _ ∈ Complex.slitPlane ↔ _
  rw [coe_exp_pi_div_two, Complex.mem_slitPlane_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_I, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  refine or_congr (by constructor <;> intro h <;> linarith) (not_congr ?_)
  constructor <;> intro h <;> linarith

theorem mem_slitSet_down (ζ : ℂ) :
    ζ ∈ slitSet (Circle.exp (-(Real.pi / 2))) ↔ ζ.im < 0 ∨ ζ.re ≠ 1 := by
  show (ζ - 1) * conj _ ∈ Complex.slitPlane ↔ _
  rw [Circle.exp_neg, Circle.coe_inv, coe_exp_pi_div_two, Complex.mem_slitPlane_iff]
  simp [sub_eq_zero]

theorem mem_sector_right (ζ : ℂ) : ζ ∈ sector 1 (Real.pi / 2) ↔ 1 < ζ.re := by
  have hab : (0 : ℂ) ∉ Complex.slitPlane := Complex.zero_notMem_slitPlane
  show 1 / 4 < ζ.re ∧ (ζ - 1) * conj _ ∈ Complex.slitPlane ∧ _ ↔ _
  rw [Circle.coe_one, map_one, mul_one, Complex.abs_arg_lt_pi_div_two_iff]
  constructor
  · rintro ⟨-, hs, h | h⟩
    · simpa using h
    · exact absurd (h ▸ hs) hab
  · intro h
    exact ⟨by linarith, Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using h)),
      Or.inl (by simpa using h)⟩

theorem mem_sector_left (ζ : ℂ) :
    ζ ∈ sector (Circle.exp Real.pi) (Real.pi / 2) ↔ 1 / 4 < ζ.re ∧ ζ.re < 1 := by
  refine and_congr_right fun _ => ?_
  show (ζ - 1) * conj _ ∈ Complex.slitPlane ∧ _ ↔ _
  rw [coe_exp_pi, Complex.abs_arg_lt_pi_div_two_iff]
  constructor
  · rintro ⟨hs, h | h⟩
    · simpa using h
    · exact absurd (h ▸ hs) Complex.zero_notMem_slitPlane
  · intro h
    exact ⟨Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using h)), Or.inl (by simpa using h)⟩

theorem sector_subset_rightHalf (e : Circle) (c : ℝ) : sector e c ⊆ {ζ | 0 < ζ.re} :=
  fun ζ h => show 0 < ζ.re from lt_trans (by norm_num) (show 1 / 4 < ζ.re from h.1)

/-- Over the part round the hole a level set has Euler characteristic `0`. -/
theorem hasEulerChar_rightHalf (hq : 1 ≤ q) (hk : k ≠ 0) :
    HasEulerChar (over p q k v {z | 1 / 4 < z.re}) 0 := by
  have hπ := Real.pi_pos
  have piece : ∀ e c, 0 < c → c ≤ Real.pi → HasEulerChar (over p q k v (sector e c)) (|k| * q) :=
    fun e c hc hc' =>
      have := contractibleSpace_sector hq e hc hc'
      hasEulerChar_piece hq hk e (sector_subset_slitSet e c) (sector_subset_rightHalf e c)
  set U := sector (Circle.exp (Real.pi / 2)) Real.pi
  set D := sector (Circle.exp (-(Real.pi / 2))) Real.pi
  have hUD : HasEulerChar (over p q k v (U ∩ D)) (|k| * q + |k| * q - 0) := by
    refine hasEulerChar_over_of_cover (isOpen_sector 1 (Real.pi / 2))
      (isOpen_sector (Circle.exp Real.pi) (Real.pi / 2)) ?_ ?_ ?_
      (piece _ _ (by positivity) (by linarith)) (piece _ _ (by positivity) (by linarith))
      (hasEulerChar_over_of_disjoint (Set.subset_empty_iff.1 ?_)) <;> intro ζ <;>
      simp only [U, D, mem_inter_iff, mem_union, mem_sector_pi_iff, mem_slitSet_up,
        mem_slitSet_down, mem_sector_right, mem_sector_left, mem_empty_iff_false]
    · exact fun h => ⟨⟨by linarith, Or.inr h.ne'⟩, by linarith, Or.inr h.ne'⟩
    · exact fun h => ⟨⟨h.1, Or.inr h.2.ne⟩, h.1, Or.inr h.2.ne⟩
    · rintro ⟨⟨⟨h, hu⟩, -, hd⟩, -⟩
      rcases lt_trichotomy ζ.re 1 with h' | h' | h'
      · exact Or.inr ⟨h, h'⟩
      · rcases hu with hu | hu <;> rcases hd with hd | hd <;> first | linarith | exact absurd h' ‹_›
      · exact Or.inl h'
    · exact fun h => by linarith [h.1.1, h.1.2.2]
  have h := hasEulerChar_over_of_cover (A := {z | 1 / 4 < z.re}) (isOpen_sector _ _)
    (isOpen_sector _ _) (fun ζ h => h.1) (fun ζ h => h.1) ?_ (piece _ _ hπ le_rfl)
    (piece _ _ hπ le_rfl) hUD
  · simpa using h
  · rintro ζ ⟨hr, hb⟩
    simp only [mem_union, mem_sector_pi_iff, mem_slitSet_up, mem_slitSet_down]
    rcases lt_trichotomy ζ.im 0 with h | h | h
    · exact Or.inr ⟨hr, Or.inl h⟩
    · exact Or.inl ⟨hr, Or.inr fun h1 => ne_one_of_mem_base hb (Complex.ext h1 h)⟩
    · exact Or.inl ⟨hr, Or.inl h⟩

/-- The band where the two half planes meet. -/
theorem contractibleSpace_strip :
    ContractibleSpace ↥(({z : ℂ | 1 / 4 < z.re} ∩ {z | z.re < 1 / 2}) ∩ base q) := by
  have h : ({z : ℂ | 1 / 4 < z.re} ∩ {z | z.re < 1 / 2}) ∩ base q =
      ({z : ℂ | 1 / 4 < z.re} ∩ {z | z.re < 1 / 2}) ∩ Metric.closedBall 0 (2 ^ q) := by
    ext ζ
    refine and_congr_right fun hζ => ⟨fun h => mem_closedBall_zero_iff.2 h.2,
      fun h => ⟨le_trans ?_ (Complex.abs_re_le_norm _), mem_closedBall_zero_iff.1 h⟩⟩
    rw [Complex.sub_re, Complex.one_re, le_abs]
    right; linarith [show ζ.re < 1 / 2 from hζ.2]
  rw [h]
  refine Convex.contractibleSpace (((convex_halfSpace_re_gt _).inter
    (convex_halfSpace_re_lt _)).inter (convex_closedBall _ _)) ⟨(2 / 5 : ℝ), ?_⟩
  have h2 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ one_le_two
  refine ⟨⟨?_, ?_⟩, mem_closedBall_zero_iff.2 ?_⟩
  · show (1 / 4 : ℝ) < (((2 / 5 : ℝ)) : ℂ).re
    rw [Complex.ofReal_re]; norm_num
  · show (((2 / 5 : ℝ)) : ℂ).re < 1 / 2
    rw [Complex.ofReal_re]; norm_num
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]; linarith

/-- A level set of rate `k ≠ 0` has Euler characteristic `|k| (1 - q)`. -/
theorem hasEulerChar_level (hq : 1 ≤ q) (hk : k ≠ 0) :
    HasEulerChar (levelMap p q k 1 ⁻¹' {v}) (|k| * (1 - q)) := by
  have hstrip : HasEulerChar (over p q k v ({z | z.re < 1 / 2} ∩ {z | 1 / 4 < z.re}))
      (|k| * q) := by
    have := contractibleSpace_strip (q := q)
    rw [inter_comm {z : ℂ | z.re < 1 / 2}]
    exact hasEulerChar_piece hq hk (Circle.exp Real.pi)
      (fun ζ h => leftHalf_subset_slitSet (show ζ.re < 1 by
        linarith [show ζ.re < 1 / 2 from h.2]))
      fun ζ h => show 0 < ζ.re by linarith [show 1 / 4 < ζ.re from h.1]
  have h := hasEulerChar_over_of_cover (A := univ)
    (isOpen_lt Complex.continuous_re continuous_const)
    (isOpen_lt continuous_const Complex.continuous_re) (subset_univ _) (subset_univ _)
    (fun ζ _ => (lt_or_ge ζ.re (1 / 2)).imp id fun h => show 1 / 4 < ζ.re by linarith)
    (hasEulerChar_leftHalf (p := p) (v := v) hq hk) (hasEulerChar_rightHalf hq hk) hstrip
  convert h.of_homeomorph (Homeomorph.Set.univ _) using 1
  ring

/-- The lift of the loop from `0` round the hole turns a point over `0` by `-2 π / k`. -/
theorem exists_joined_turn (hq : 1 ≤ q) (hk : k ≠ 0) (y : levelMap p q k 1 ⁻¹' {v})
    (hy : orbitCoord p q y.1.1 = 0) :
    ∃ y' : levelMap p q k 1 ⁻¹' {v}, Joined y y' ∧ orbitCoord p q y'.1.1 = 0 ∧
      y'.1.1.1 = y.1.1.1 * Circle.exp (-(2 * Real.pi / k)) := by
  set s := turnCoord k Real.pi y.1.1
  have hs : s ^ k = v := turnCoord_zpow hk y (by rw [hy]; exact exp_pi_eq_gap_zero)
  set r : Circle := Circle.exp (Complex.arg ((s ^ p : Circle) : ℂ) / q)
  have hr : r ^ q = s ^ p := by
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (by exact_mod_cast (by omega : q ≠ 0)),
      Circle.exp_arg]
  let ℓ : ℝ → ℂ := fun τ => 1 - (Circle.exp (2 * Real.pi * τ) : ℂ)
  have hℓ : ∀ τ, ℓ τ ∈ base q := fun τ => by
    refine ⟨?_, ?_⟩
    · rw [show ℓ τ - 1 = -(Circle.exp (2 * Real.pi * τ) : ℂ) by simp [ℓ], norm_neg, Circle.norm_coe]
      norm_num
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_one, Circle.norm_coe]
      have : (2 : ℝ) ≤ 2 ^ q := le_self_pow₀ one_le_two (by omega)
      linarith
  let a : ℝ → ℝ := fun τ => Real.pi + 2 * Real.pi * τ + Complex.arg (gap (ℓ τ) / (ℓ τ - 1))
  have ha : ∀ τ, Circle.exp (a τ) = Circle.exp (Complex.arg (gap (ℓ τ))) := fun τ => by
    have h1 : ℓ τ - 1 = -(Circle.exp (2 * Real.pi * τ) : ℂ) := by simp [ℓ]
    have h2 : Circle.exp (Complex.arg (ℓ τ - 1)) = Circle.exp (Real.pi + 2 * Real.pi * τ) := by
      rw [h1, ← neg_one_mul ((Circle.exp (2 * Real.pi * τ) : Circle) : ℂ),
        circleExp_arg_mul (by norm_num) (Circle.coe_ne_zero _),
        Complex.arg_neg_one, Circle.exp_arg, ← Circle.exp_add]
    have h0 : ℓ τ - 1 ≠ 0 := sub_ne_zero.2 (ne_one_of_mem_base (hℓ τ))
    rw [Circle.exp_add, ← h2, ← circleExp_arg_mul h0 (div_ne_zero (gap_ne_zero
      (ne_one_of_mem_base (hℓ τ))) h0), mul_div_cancel₀ _ h0]
  let β : ℝ → Circle × ℂ := fun τ => point p q k (a τ) s ((r : ℂ) * root q (ℓ τ))
  have horb : ∀ τ, orbitCoord p q (β τ) = ℓ τ := fun τ => by
    simp only [β, orbitCoord_point hq, mul_pow, root_pow q hq, ← Circle.coe_pow, hr]
    rw [mul_right_comm, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one,
      one_mul]
  have hβc : Continuous β := by
    have h1 : Continuous a := by
      refine (by fun_prop : Continuous fun τ : ℝ => Real.pi + 2 * Real.pi * τ).add
        (continuous_iff_continuousAt.2 fun τ => ContinuousAt.comp
          (f := fun τ => gap (ℓ τ) / (ℓ τ - 1))
          (Complex.continuousAt_arg (gap_div_mem_slitPlane (ne_one_of_mem_base (hℓ τ)))) ?_)
      exact ((continuous_gap.comp (by fun_prop)).continuousAt).div (by fun_prop)
        (sub_ne_zero.2 (ne_one_of_mem_base (hℓ τ)))
    have h2 : Continuous fun τ => root q (ℓ τ) := continuous_iff_continuousAt.2 fun τ =>
      ContinuousAt.comp (g := root q) (f := ℓ)
        (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by
        have := Complex.re_le_norm (Circle.exp (2 * Real.pi * τ) : ℂ)
        rw [Circle.norm_coe] at this
        simp only [ℓ, Complex.sub_re, Complex.one_re]
        linarith)) (by
        rw [Complex.inv_re, Complex.natCast_re]
        exact div_pos (by exact_mod_cast (by omega : 0 < q))
          (Complex.normSq_pos.2 (by exact_mod_cast (by omega : q ≠ 0))))) (by fun_prop)
    simp only [β, point]
    fun_prop
  let γ : I → levelMap p q k 1 ⁻¹' {v} := fun τ =>
    ⟨⟨β τ, mem_space_of_mem_base hq (by rw [horb]; exact hℓ _)⟩,
      levelMap_point hk _ hs (by rw [horb]; exact ha _)⟩
  have hγ : Continuous γ := ((hβc.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hroot : root q 0 = 0 := Complex.zero_cpow (inv_ne_zero (Nat.cast_ne_zero.2 (by omega)))
  have hends : ∀ n : ℕ, ℓ n = 0 ∧ a n = Real.pi + 2 * Real.pi * n := fun n => by
    have : ℓ n = 0 := by
      simp only [ℓ]
      rw [Circle.exp_eq_one.2 ⟨n, by push_cast; ring⟩, Circle.coe_one, sub_self]
    refine ⟨this, ?_⟩
    simp [a, this, gap_of_small]
  have hy0 : y.1.1.2 = 0 := by
    have h : ‖orbitCoord p q y.1.1‖ = 0 := norm_eq_zero.2 hy
    rw [norm_orbitCoord, pow_eq_zero_iff (by omega)] at h
    simpa using h
  have h00 : γ 0 = y := by
    refine Subtype.ext (Subtype.ext ?_)
    show β ((0 : I) : ℝ) = y.1.1
    have he := hends 0
    simp only [Nat.cast_zero, mul_zero, add_zero] at he
    conv_rhs => rw [← point_coords (p := p) (q := q) (k := k) Real.pi y.1.1]
    simp [β, he.1, he.2, hroot, rootCoord, hy0, s]
  refine ⟨γ 1, ⟨⟨⟨γ, hγ⟩, h00, rfl⟩⟩, ?_, ?_⟩
  · show orbitCoord p q (β ((1 : I) : ℝ)) = 0
    rw [horb]
    simpa using (hends 1).1
  · show turnCoord k Real.pi y.1.1 * Circle.exp (-(a ((1 : I) : ℝ) / k)) = _
    have he := (hends 1).2
    simp only [Nat.cast_one, mul_one] at he
    rw [Icc.coe_one, he, turnCoord, mul_assoc, ← Circle.exp_add]
    congr 2
    ring

/-- A point over the slit part of the right half plane is joined to one over the half plane at
`0`. -/
theorem exists_joined_leftHalf (hq : 1 ≤ q) (hk : k ≠ 0) {e : Circle}
    (he : ((2 / 5 : ℝ) : ℂ) ∈ slitSet e) (y : levelMap p q k 1 ⁻¹' {v})
    (hy : y ∈ over p q k v (sector e Real.pi)) :
    ∃ y' ∈ over p q k v {z | z.re < 1 / 2}, Joined y y' := by
  obtain ⟨φ, hφ⟩ := exists_pieceHomeomorph (p := p) (v := v) hq hk e
    (sector_subset_slitSet e Real.pi) (sector_subset_rightHalf e Real.pi)
  have := contractibleSpace_sector hq e Real.pi_pos le_rfl
  have hb : ((2 / 5 : ℝ) : ℂ) ∈ sector e Real.pi ∩ base q := by
    refine ⟨(mem_sector_pi_iff _ _).2 ⟨by rw [Complex.ofReal_re]; norm_num, he⟩, ?_, ?_⟩
    · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]; norm_num
    · rw [Complex.norm_real]
      have : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ one_le_two
      norm_num; linarith
  set z := φ ⟨y, hy⟩
  set y' := φ.symm (⟨_, hb⟩, z.2)
  refine ⟨y', ?_, ?_⟩
  · have h := φ.apply_symm_apply (⟨_, hb⟩, z.2)
    show (orbitCoord p q y'.1.1.1).re < 1 / 2
    have h1 : (φ y').1 = ⟨_, hb⟩ := congrArg Prod.fst h
    rw [← hφ y']
    rw [h1, Complex.ofReal_re]
    norm_num
  · have hj : Joined (⟨y, hy⟩ : over p q k v (sector e Real.pi)) y' := by
      have := ((PathConnectedSpace.joined z.1 ⟨_, hb⟩).map
        (f := fun x => φ.symm (x, z.2)) (φ.symm.continuous.comp (by fun_prop)))
      rwa [show φ.symm (z.1, z.2) = ⟨y, hy⟩ from φ.symm_apply_apply _] at this
    exact hj.map continuous_subtype_val

/-- A level set of rate `k ≠ 0` is connected. -/
theorem isConnected_level (hq : 1 ≤ q) (hk : k ≠ 0) :
    IsConnected (levelMap p q k 1 ⁻¹' {v}) := by
  -- every point is joined to a point over `0`
  have hleft : ∀ y ∈ over p q k v {z | z.re < 1 / 2},
      ∃ y', Joined y y' ∧ orbitCoord p q y'.1.1 = 0 := fun y hy => by
    obtain ⟨H, h0, h1, -⟩ := exists_shrink (p := p) (v := v) hq hk
    exact ⟨(H (1, ⟨y, hy⟩)).1, ⟨⟨⟨fun t => (H (t, ⟨y, hy⟩)).1, by fun_prop⟩,
      congrArg Subtype.val (h0 ⟨y, hy⟩), rfl⟩⟩, h1 ⟨y, hy⟩⟩
  have hto : ∀ y : levelMap p q k 1 ⁻¹' {v}, ∃ y', Joined y y' ∧ orbitCoord p q y'.1.1 = 0 :=
      fun y => by
    by_cases hy : (orbitCoord p q y.1.1).re < 1 / 2
    · exact hleft y hy
    have hr : 1 / 4 < (orbitCoord p q y.1.1).re := by linarith
    obtain ⟨e, he, hye⟩ : ∃ e,
        ((2 / 5 : ℝ) : ℂ) ∈ slitSet e ∧ orbitCoord p q y.1.1 ∈ slitSet e := by
      have h25 : (((2 / 5 : ℝ)) : ℂ).re ≠ 1 := by rw [Complex.ofReal_re]; norm_num
      rcases lt_trichotomy (orbitCoord p q y.1.1).im 0 with h | h | h
      · exact ⟨_, (mem_slitSet_down _).2 (Or.inr h25), (mem_slitSet_down _).2 (Or.inl h)⟩
      · exact ⟨_, (mem_slitSet_up _).2 (Or.inr h25), (mem_slitSet_up _).2
          (Or.inr fun h1 => orbitCoord_ne_one p q y.1 (Complex.ext h1 h))⟩
      · exact ⟨_, (mem_slitSet_up _).2 (Or.inr h25), (mem_slitSet_up _).2 (Or.inl h)⟩
    obtain ⟨y', hy', hj⟩ := exists_joined_leftHalf hq hk he y
      ((mem_sector_pi_iff _ _).2 ⟨hr, hye⟩)
    obtain ⟨y'', hj', h0⟩ := hleft y' hy'
    exact ⟨y'', hj.trans hj', h0⟩
  -- the points over `0` are joined with one another
  have hext : ∀ y y' : levelMap p q k 1 ⁻¹' {v}, orbitCoord p q y.1.1 = 0 →
      orbitCoord p q y'.1.1 = 0 → y'.1.1.1 = y.1.1.1 → y' = y := fun y y' h h' e => by
    have hw : ∀ x : levelMap p q k 1 ⁻¹' {v}, orbitCoord p q x.1.1 = 0 → x.1.1.2 = 0 :=
        fun x hx => by
      have := norm_eq_zero.2 hx
      rw [norm_orbitCoord, pow_eq_zero_iff (by omega)] at this
      simpa using this
    exact Subtype.ext (Subtype.ext (Prod.ext e ((hw _ h').trans (hw _ h).symm)))
  have hcore : ∀ m : ℤ, ∀ y y' : levelMap p q k 1 ⁻¹' {v}, orbitCoord p q y.1.1 = 0 →
      orbitCoord p q y'.1.1 = 0 → y'.1.1.1 = y.1.1.1 * Circle.exp (-(2 * Real.pi * m / k)) →
      Joined y y' := by
    intro m
    induction m using Int.induction_on with
    | zero => intro y y' h h' e; rw [hext y y' h h' (by simpa using e)]
    | succ m ih =>
      intro y y' h h' e
      obtain ⟨z, hj, hz, hu⟩ := exists_joined_turn hq hk y h
      refine hj.trans (ih z y' hz h' ?_)
      rw [e, hu, mul_assoc y.1.1.1, ← Circle.exp_add]
      congr 2
      push_cast
      ring
    | pred m ih =>
      intro y y' h h' e
      obtain ⟨z, hj, hz, hu⟩ := exists_joined_turn hq hk y' h'
      refine (ih y z h hz ?_).trans hj.symm
      rw [hu, e, mul_assoc y.1.1.1, ← Circle.exp_add]
      congr 2
      push_cast
      ring
  obtain ⟨e⟩ := nonempty_zrootsEquiv hk v
  obtain ⟨φ⟩ := nonempty_coreHomeomorph (p := p) (v := v) hq hk
  let y₀ := φ.symm (e ⟨0, Int.natAbs_pos.2 hk⟩)
  refine isConnected_iff_connectedSpace.2 ?_
  have : PathConnectedSpace (levelMap p q k 1 ⁻¹' {v}) := by
    refine ⟨⟨y₀.1⟩, fun y y' => ?_⟩
    obtain ⟨z, hj, hz⟩ := hto y
    obtain ⟨z', hj', hz'⟩ := hto y'
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (z'.1.1.1 * (z.1.1.1)⁻¹)
    have hk1 : Circle.exp ((k : ℝ) * θ) = 1 := by
      have h1 : levelMap p q k 1 z'.1 = levelMap p q k 1 z.1 := z'.2.trans z.2.symm
      rw [levelMap_eq, levelMap_eq, hz, hz', mul_left_inj] at h1
      rw [Circle.exp_intCast_mul, hθ, mul_zpow, inv_zpow, h1, mul_inv_cancel]
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 hk1
    refine hj.trans ((hcore (-m) z z' hz hz' ?_).trans hj'.symm)
    have hθ' : θ = -(2 * Real.pi * ((-m : ℤ) : ℝ) / k) := by
      push_cast
      field_simp
      linarith
    rw [← hθ', hθ]
    exact (mul_comm _ _).trans (inv_mul_cancel_right _ _) |>.symm
  exact inferInstance

end Canon.CableSurface

end
