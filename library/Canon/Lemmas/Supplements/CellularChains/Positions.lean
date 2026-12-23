/-
The positions of points on the boundary of a disc and of an annulus.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The positions of points on the boundary of a disc and of an annulus

The positions of `n` points in counterclockwise order on the boundary of the disc, modulo its
automorphisms, are an open cell of dimension `n - 3`.  An annulus has only its rotations, and the
positions of `n` points on one side, the first of which faces a marked point on the other side, are
a cell of dimension `n - 1`.  These are the cells of the components of a surface made of discs and
annuli.

## Main definitions

* `Supplements.BoundaryPositions.IsCounterclockwise`: points on the circle in counterclockwise
  order.

## Main results

* `Supplements.BoundaryPositions.nonempty_homeomorph_disc`
* `Supplements.BoundaryPositions.nonempty_homeomorph_annulus`
-/

open Complex.UnitDisc Function Real
open Complex (I)
open scoped ComplexConjugate

namespace Supplements.BoundaryPositions

/-- Points on the circle in counterclockwise order, less than one turn in all. -/
def IsCounterclockwise {n : ℕ} (z : Fin n → Circle) : Prop :=
  ∃ θ : Fin n → ℝ, StrictMono θ ∧ (∀ i j, θ i < θ j + 2 * π) ∧ ∀ k, z k = Circle.exp (θ k)

/-- The point `(t - i) / (t + i)` of the circle. -/
noncomputable def cayley (t : ℝ) : Circle := Circle.exp (π + 2 * arctan t)

/-- The number `t` of a point `(t - i) / (t + i)` of the circle. -/
noncomputable def height (u : Circle) : ℝ := -(u : ℂ).im / (1 - (u : ℂ).re)

theorem add_I_ne_zero (t : ℝ) : (t + I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.im h

theorem coe_cayley (t : ℝ) : (cayley t : ℂ) = (t - I) / (t + I) := by
  have h : (1 + t ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
  have hs : sin (arctan t) = t * cos (arctan t) := by
    rw [← div_eq_iff (cos_arctan_pos t).ne', ← tan_eq_sin_div_cos, tan_arctan]
  have hc : (cos (arctan t) : ℂ) ^ 2 = 1 / (1 + t ^ 2) := by
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) (cos_sq_arctan t)
  have key : (cayley t : ℂ) = -((cos (arctan t) : ℂ) ^ 2 * (1 + t * I) ^ 2) := by
    rw [cayley, Circle.coe_exp]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_assoc, two_mul, Complex.exp_add,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs]
    push_cast
    ring
  rw [key, hc, eq_div_iff (add_I_ne_zero t), div_mul_eq_mul_div, one_mul, neg_mul,
    div_mul_eq_mul_div, neg_eq_iff_eq_neg, div_eq_iff h]
  linear_combination (2 * t + t ^ 3 + t ^ 2 * I) * Complex.I_sq

theorem cayley_ne_one (t : ℝ) : cayley t ≠ 1 := fun h => by
  have h' := (coe_cayley t).symm.trans (congrArg ((↑) : Circle → ℂ) h)
  rw [Circle.coe_one, div_eq_one_iff_eq (add_I_ne_zero t)] at h'
  have := congrArg Complex.im h'
  norm_num at this

theorem one_sub_ne_zero {u : Circle} (hu : u ≠ 1) : (1 - u : ℂ) ≠ 0 := fun h =>
  hu (Circle.ext (sub_eq_zero.1 h).symm)

theorem re_sq_add_im_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe u
  rw [Complex.normSq_apply] at this
  linarith

theorem one_sub_re_ne_zero {u : Circle} (hu : u ≠ 1) : 1 - (u : ℂ).re ≠ 0 := fun h => by
  have h' := re_sq_add_im_sq u
  rw [← sub_eq_zero.1 h] at h'
  exact hu (Circle.ext (Complex.ext (sub_eq_zero.1 h).symm (by simpa using h')))

theorem coe_height {u : Circle} (hu : u ≠ 1) : (height u : ℂ) = I * (1 + u) / (1 - u) := by
  have h := re_sq_add_im_sq u
  have h' := one_sub_re_ne_zero hu
  rw [eq_div_iff (one_sub_ne_zero hu)]
  have h₁ : height u * (1 - (u : ℂ).re) = -(u : ℂ).im := div_mul_cancel₀ _ h'
  have h₂ : height u * (u : ℂ).im = -(1 + (u : ℂ).re) :=
    mul_right_cancel₀ h' (by linear_combination (u : ℂ).im * h₁ - h)
  apply Complex.ext <;> simp [h₁, h₂]

theorem cayley_height {u : Circle} (hu : u ≠ 1) : cayley (height u) = u := by
  have h := one_sub_ne_zero hu
  refine Circle.ext ((coe_cayley _).trans ((div_eq_iff (add_I_ne_zero _)).2 ?_))
  rw [coe_height hu]
  field_simp
  ring

theorem height_cayley (t : ℝ) : height (cayley t) = t := by
  refine Complex.ofReal_injective ((coe_height (cayley_ne_one t)).trans ?_)
  have h := add_I_ne_zero t
  rw [div_eq_iff (one_sub_ne_zero (cayley_ne_one t)), coe_cayley]
  field_simp
  ring

theorem abs_height_sub {u v : Circle} (hu : u ≠ 1) (hv : v ≠ 1) :
    |height u - height v| = 2 * ‖(u - v : ℂ)‖ / (‖(1 - u : ℂ)‖ * ‖(1 - v : ℂ)‖) := by
  have h : (height u - height v : ℂ) = 2 * I * (u - v) / ((1 - u) * (1 - v)) := by
    have := one_sub_ne_zero hu
    have := one_sub_ne_zero hv
    rw [coe_height hu, coe_height hv]
    field_simp
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, h]
  simp

theorem exp_eq_cayley {φ : ℝ} (h : 0 < φ) (h' : φ < 2 * π) :
    Circle.exp φ = cayley (tan ((φ - π) / 2)) := by
  rw [cayley, arctan_tan (by linarith) (by linarith)]
  congr 1
  ring

variable {m n : ℕ}

/-- Seen from the first of them, points in counterclockwise order have increasing heights. -/
theorem IsCounterclockwise.strictMono {z : Fin (m + 1) → Circle} (h : IsCounterclockwise z) :
    (∀ k : Fin m, z k.succ / z 0 ≠ 1) ∧ StrictMono fun k : Fin m => height (z k.succ / z 0) := by
  obtain ⟨θ, hθ, hθ', h⟩ := h
  have key (k : Fin m) : z k.succ / z 0 = cayley (tan ((θ k.succ - θ 0 - π) / 2)) := by
    rw [h, h, ← Circle.exp_sub, exp_eq_cayley (sub_pos.2 (hθ k.succ_pos))
      (sub_lt_iff_lt_add'.2 (hθ' _ _))]
  refine ⟨fun k => key k ▸ cayley_ne_one _, fun k l hkl => ?_⟩
  simp only [key, height_cayley]
  have h₁ := hθ k.succ_pos
  have h₂ := hθ' l.succ 0
  have h₃ := hθ (Fin.succ_lt_succ_iff.2 hkl)
  exact strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- Points with increasing heights are in counterclockwise order. -/
theorem isCounterclockwise_cons (w : Circle) {t : Fin m → ℝ} (ht : StrictMono t) :
    IsCounterclockwise (Fin.cons w fun k => w * cayley (t k) : Fin (m + 1) → Circle) := by
  have h₁ (k) := neg_pi_div_two_lt_arctan (t k)
  have h₂ (k) := arctan_lt_pi_div_two (t k)
  refine ⟨Fin.cons (Complex.arg w) fun k => Complex.arg w + (π + 2 * arctan (t k)), fun i j => ?_,
    fun i j => ?_, fun k => ?_⟩
  · refine Fin.cases (Fin.cases (fun h => (lt_irrefl _ h).elim) (fun j _ => ?_) j)
      (fun i => Fin.cases (fun h => (Nat.not_lt_zero _ h).elim) (fun j hij => ?_) j) i
    · simp only [Fin.cons_zero, Fin.cons_succ]
      linarith [h₁ j]
    · simp only [Fin.cons_succ]
      linarith [arctan_strictMono (ht (Fin.succ_lt_succ_iff.1 hij))]
  · refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
    all_goals simp only [Fin.cons_zero, Fin.cons_succ]
    · linarith [pi_pos]
    · linarith [h₁ j, pi_pos]
    · linarith [h₂ i]
    · linarith [h₂ i, h₁ j]
  · refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simp [Circle.exp_add, cayley]

/-- Two forms of the automorphisms of the disc, after a turn. -/
theorem exists_moebius_eq {p q : ℂ} (hpq : ‖q‖ < ‖p‖) (w w' : Circle) :
    ∃ (c : Circle) (a : 𝔻), ∀ u : ℂ, ‖u‖ = 1 →
      c * ((w * u - a) / (1 - conj (a : ℂ) * (w * u))) =
        w' * ((p * u - q) / (conj q * u - conj p)) := by
  have hp : p ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hpq)
  have hp' : conj p ≠ 0 := (map_ne_zero _).2 hp
  have hw : conj (w : ℂ) * w = 1 := by
    rw [mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  refine ⟨⟨-w' * (p / conj p) * conj (w : ℂ), mem_sphere_zero_iff_norm.2 ?_⟩,
    .mk (w * (q / p)) ?_, fun u hu => ?_⟩
  · rw [norm_mul, norm_mul, norm_neg, norm_div, RCLike.norm_conj, RCLike.norm_conj, Circle.norm_coe,
      Circle.norm_coe, div_self (norm_ne_zero_iff.2 hp), one_mul, one_mul]
  · rw [norm_mul, Circle.norm_coe, one_mul, norm_div, div_lt_one (norm_pos_iff.2 hp)]
    exact hpq
  have h₀ : conj q * u - conj p ≠ 0 := fun h => hpq.ne (by
    simpa [hu] using congrArg norm (sub_eq_zero.1 h))
  have h₁ : 1 - conj (w * (q / p)) * (w * u) = -((conj q * u - conj p) / conj p) := by
    rw [map_mul, map_div₀]
    field_simp
    linear_combination (-conj q * u) * hw
  have h₂ : w * u - w * (q / p) = w * ((p * u - q) / p) := by field_simp
  change -w' * (p / conj p) * conj (w : ℂ) * ((w * u - w * (q / p)) /
    (1 - conj (w * (q / p)) * (w * u))) = _
  rw [h₁, h₂]
  field_simp
  linear_combination (p * u - q) / (conj q * u - conj p) * hw

/-- Affine maps of heights come from automorphisms of the disc. -/
theorem exists_moebius {r : ℝ} (hr : 0 < r) (b : ℝ) (w w' : Circle) :
    ∃ (c : Circle) (a : 𝔻), (w' : ℂ) = c * ((w - a) / (1 - conj (a : ℂ) * w)) ∧
      ∀ t : ℝ, (w' * cayley (r * t + b) : ℂ) =
        c * ((w * cayley t - a) / (1 - conj (a : ℂ) * (w * cayley t))) := by
  have hpq : ‖-((r - 1) * I + b)‖ < ‖(r + 1) * I - b‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    nlinarith
  obtain ⟨c, a, h⟩ := exists_moebius_eq hpq w w'
  refine ⟨c, a, ?_, fun t => ?_⟩
  · have h' : (2 * r * I : ℂ) ≠ 0 := by simp [hr.ne']
    rw [← mul_one (w : ℂ), h 1 norm_one, mul_one, mul_one]
    refine (mul_one _).symm.trans (congrArg _ ((div_self h').symm.trans ?_))
    congr 1 <;> simp <;> ring
  · have ht := add_I_ne_zero t
    have h₁ : ((r + 1) * I - b) * ((t - I) / (t + I)) - -((r - 1) * I + b) =
        2 * I * ((r * t + b : ℝ) - I) / (t + I) := by
      field_simp
      push_cast
      ring
    have h₂ : conj (-((r - 1) * I + b)) * ((t - I) / (t + I)) - conj ((r + 1) * I - b) =
        2 * I * ((r * t + b : ℝ) + I) / (t + I) := by
      simp only [map_neg, map_add, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, map_one]
      field_simp
      push_cast
      ring
    rw [h _ (Circle.norm_coe _), coe_cayley, coe_cayley, h₁, h₂, div_div_div_cancel_right₀ ht,
      mul_div_mul_left _ _ (by simp)]

/-- Points whose heights differ by an affine map are related by an automorphism of the disc. -/
theorem exists_moebius_of_height {z w : Fin (m + 1) → Circle} (hz : IsCounterclockwise z)
    (hw : IsCounterclockwise w) {r b : ℝ} (hr : 0 < r)
    (h : ∀ k : Fin m, height (w k.succ / w 0) = r * height (z k.succ / z 0) + b) :
    ∃ (c : Circle) (a : 𝔻), ∀ k, (w k : ℂ) = c * ((z k - a) / (1 - conj (a : ℂ) * z k)) := by
  obtain ⟨c, a, h₀, h'⟩ := exists_moebius hr b (z 0) (w 0)
  have key {z : Fin (m + 1) → Circle} (hz : IsCounterclockwise z) (k : Fin m) :
      (z k.succ : ℂ) = z 0 * cayley (height (z k.succ / z 0)) := by
    rw [cayley_height (hz.strictMono.1 k), ← Circle.coe_mul, mul_div_cancel]
  refine ⟨c, a, Fin.cases h₀ fun k => ?_⟩
  rw [key hw, h, h', ← key hz]

/-- An automorphism of the disc multiplies the differences of heights by one number. -/
theorem exists_height_sub {z w : Fin (m + 1) → Circle} (hz : IsCounterclockwise z)
    (hw : IsCounterclockwise w) {c : Circle} {a : 𝔻}
    (h : ∀ k, (w k : ℂ) = c * ((z k - a) / (1 - conj (a : ℂ) * z k))) :
    ∃ r : ℝ, 0 < r ∧ ∀ k l : Fin m, l < k → height (w k.succ / w 0) - height (w l.succ / w 0) =
      r * (height (z k.succ / z 0) - height (z l.succ / z 0)) := by
  have he (k) : 1 - conj (a : ℂ) * z k ≠ 0 := fun h => a.norm_ne_one (by
    have h' := congrArg norm (sub_eq_zero.1 h)
    rwa [norm_one, norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one, eq_comm] at h')
  have ha : 0 < 1 - ‖(a : ℂ)‖ ^ 2 := sub_pos.2 a.sq_norm_lt_one
  have hd (k l) : ‖(w k - w l : ℂ)‖ = ‖(z k - z l : ℂ)‖ * (1 - ‖(a : ℂ)‖ ^ 2) /
      (‖1 - conj (a : ℂ) * z k‖ * ‖1 - conj (a : ℂ) * z l‖) := by
    have : (w k - w l : ℂ) = c * ((z k - z l) * ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) /
        ((1 - conj (a : ℂ) * z k) * (1 - conj (a : ℂ) * z l))) := by
      have h₁ := he k
      have h₂ := he l
      rw [h, h, ← mul_sub, div_sub_div _ _ h₁ h₂]
      congr 2
      push_cast
      rw [← Complex.mul_conj']
      ring
    rw [this, norm_mul, Circle.norm_coe, one_mul, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ha.le]
  have hh {z : Fin (m + 1) → Circle} (hz : IsCounterclockwise z) {k l : Fin m} (hkl : l < k) :
      height (z k.succ / z 0) - height (z l.succ / z 0) = 2 * ‖(z k.succ - z l.succ : ℂ)‖ /
        (‖(z 0 - z k.succ : ℂ)‖ * ‖(z 0 - z l.succ : ℂ)‖) := by
    have h₀ := (z 0).coe_ne_zero
    have h₁ (u v : ℂ) : ‖u / z 0 - v / z 0‖ = ‖u - v‖ := by
      rw [← sub_div, norm_div, Circle.norm_coe, div_one]
    have h₂ := abs_height_sub (hz.strictMono.1 k) (hz.strictMono.1 l)
    rwa [abs_of_pos (sub_pos.2 (hz.strictMono.2 hkl)), Circle.coe_div, Circle.coe_div, h₁,
      ← div_self h₀, h₁, h₁] at h₂
  refine ⟨‖1 - conj (a : ℂ) * z 0‖ ^ 2 / (1 - ‖(a : ℂ)‖ ^ 2),
    div_pos (pow_pos (norm_pos_iff.2 (he 0)) 2) ha, fun k l hkl => ?_⟩
  have h₁ (k : Fin m) : ‖(z 0 - z k.succ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h' =>
    hz.strictMono.1 k (div_eq_one.2 (Circle.ext h'.symm)))
  have h₂ (k) := norm_ne_zero_iff.2 (he k)
  have key {x y e f g s D : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
      (hs : s ≠ 0) : 2 * (D * s / (e * f)) / (x * s / (g * e) * (y * s / (g * f))) =
        g ^ 2 / s * (2 * D / (x * y)) := by
    field_simp
  rw [hh hw hkl, hh hz hkl, hd, hd, hd]
  exact key (h₁ k) (h₁ l) (h₂ _) (h₂ _) (h₂ _) ha.ne'

section Cells

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A quotient is parametrised by representatives. -/
theorem nonempty_quot_homeomorph {r : X → X → Prop} {f : X → Y} (hf : Continuous f) {g : Y → X}
    (hg : Continuous g) (h : ∀ y, f (g y) = y) (h₁ : ∀ x x', r x x' → f x = f x')
    (h₂ : ∀ x, r x (g (f x))) : Nonempty (Quot r ≃ₜ Y) :=
  ⟨{ toFun := Quot.lift f h₁
     invFun := fun y => Quot.mk r (g y)
     left_inv := Quot.ind fun x => (Quot.sound (h₂ x)).symm
     right_inv := h
     continuous_toFun := continuous_quot_lift h₁ hf
     continuous_invFun := continuous_quot_mk.comp hg }⟩

theorem continuous_height {u : X → Circle} (hu : Continuous u) (h : ∀ x, u x ≠ 1) :
    Continuous fun x => height (u x) :=
  (Complex.continuous_im.comp (continuous_subtype_val.comp hu)).neg.div
    (continuous_const.sub (Complex.continuous_re.comp (continuous_subtype_val.comp hu)))
    fun x => one_sub_re_ne_zero (h x)

/-- The increasing sequence with first member `x` whose differences are the exponentials of `y`. -/
noncomputable def partialSum (x : ℝ) (y : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  x + Fin.partialSum (fun j => exp (y j)) k

theorem partialSum_zero (x : ℝ) (y : Fin n → ℝ) : partialSum x y 0 = x := by
  rw [partialSum, Fin.partialSum_zero, add_zero]

theorem partialSum_succ (x : ℝ) (y : Fin n → ℝ) (k : Fin n) :
    partialSum x y k.succ = partialSum x y k.castSucc + exp (y k) := by
  rw [partialSum, partialSum, Fin.partialSum_succ, add_assoc]

theorem strictMono_partialSum (x : ℝ) (y : Fin n → ℝ) : StrictMono (partialSum x y) :=
  Fin.strictMono_iff_lt_succ.2 fun k => by
    rw [partialSum_succ]
    exact lt_add_of_pos_right _ (exp_pos _)

theorem continuous_partialSum (k : Fin (n + 1)) :
    Continuous fun p : ℝ × (Fin n → ℝ) => partialSum p.1 p.2 k := by
  induction k using Fin.induction with
  | zero => simpa only [partialSum_zero] using continuous_fst
  | succ k ih =>
    simp only [partialSum_succ]
    exact ih.add (by fun_prop)

/-- Increasing sequences of `n` numbers are a cell of dimension `n`. -/
theorem nonempty_homeomorph_strictMono (n : ℕ) :
    Nonempty ({t : Fin n → ℝ // StrictMono t} ≃ₜ (Fin n → ℝ)) := by
  cases n with
  | zero =>
    have : Unique {t : Fin 0 → ℝ // StrictMono t} :=
      ⟨⟨⟨fun k => k.elim0, fun k => k.elim0⟩⟩, fun _ => Subtype.ext (funext fun k => k.elim0)⟩
    exact ⟨.homeomorphOfUnique _ _⟩
  | succ n =>
    have h (t : {t : Fin (n + 1) → ℝ // StrictMono t}) (k : Fin n) :
        0 < t.1 k.succ - t.1 k.castSucc := sub_pos.2 (t.2 k.castSucc_lt_succ)
    refine ⟨{
      toFun := fun t => Fin.cons (t.1 0) fun k => log (t.1 k.succ - t.1 k.castSucc)
      invFun := fun y => ⟨partialSum (y 0) (Fin.tail y), strictMono_partialSum _ _⟩
      left_inv := fun t => Subtype.ext (funext fun k => ?_)
      right_inv := fun y => funext fun k => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
    · induction k using Fin.induction with
      | zero => exact partialSum_zero _ _
      | succ k ih =>
        refine (partialSum_succ _ _ k).trans ((congrArg₂ (· + ·) ih (exp_log (h t k))).trans ?_)
        exact add_sub_cancel _ _
    · refine Fin.cases ?_ (fun k => ?_) k
      · exact partialSum_zero _ _
      · refine (congrArg log (sub_eq_of_eq_add' (partialSum_succ _ _ k))).trans (log_exp _)
    · refine continuous_pi fun k => ?_
      cases k using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact (continuous_apply 0).comp continuous_subtype_val
      | succ k =>
        simp only [Fin.cons_succ]
        exact (((continuous_apply k.succ).comp continuous_subtype_val).sub
          ((continuous_apply k.castSucc).comp continuous_subtype_val)).log fun t => (h t k).ne'
    · exact Continuous.subtype_mk (continuous_pi fun k => (continuous_partialSum k).comp
        (f := fun y : Fin (n + 1) → ℝ => (y 0, Fin.tail y))
          ((continuous_apply 0).prodMk (continuous_pi fun k => continuous_apply k.succ))) _

/-- Points on the circle with given heights, seen from the first of them. -/
noncomputable def ofHeights (t : {t : Fin m → ℝ // StrictMono t}) :
    {z : Fin (m + 1) → Circle // IsCounterclockwise z} :=
  ⟨_, isCounterclockwise_cons 1 t.2⟩

theorem height_ofHeights (t : {t : Fin m → ℝ // StrictMono t}) (k : Fin m) :
    height ((ofHeights t).1 k.succ / (ofHeights t).1 0) = t.1 k := by
  simp only [ofHeights, Fin.cons_succ, Fin.cons_zero, one_mul, div_one, height_cayley]

theorem continuous_ofHeights : Continuous (ofHeights (m := m)) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  cases k using Fin.cases with
  | zero => exact continuous_const
  | succ k =>
    simp only [Fin.cons_succ, cayley]
    exact continuous_const.mul (Circle.exp.continuous.comp (continuous_const.add
      (continuous_const.mul (continuous_arctan.comp
        ((continuous_apply k).comp continuous_subtype_val)))))

/-- The positions of `n` points in counterclockwise order on the boundary of the disc, modulo the
automorphisms of the disc, are a cell of dimension `n - 3`, a point if `n < 3`. -/
theorem nonempty_homeomorph_disc (n : ℕ) :
    Nonempty (Quot (fun z w : {z : Fin n → Circle // IsCounterclockwise z} =>
      ∃ (c : Circle) (a : 𝔻), ∀ k, (w.1 k : ℂ) = c * ((z.1 k - a) / (1 - conj (a : ℂ) * z.1 k))) ≃ₜ
        (Fin (n - 3) → ℝ)) := by
  obtain _ | _ | _ | m := n
  · exact nonempty_quot_homeomorph (f := 0) (g := fun _ => ⟨fun k => k.elim0, fun k => k.elim0,
      fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩) continuous_const continuous_const
        (fun y => funext fun k => k.elim0) (fun _ _ _ => rfl) fun _ => ⟨1, 0, fun k => k.elim0⟩
  · exact nonempty_quot_homeomorph (f := 0)
      (g := fun _ => ofHeights ⟨fun k => k.elim0, fun k => k.elim0⟩) continuous_const
        continuous_const (fun y => funext fun k => k.elim0) (fun _ _ _ => rfl)
          fun z => exists_moebius_of_height z.2 (ofHeights _).2 one_pos (b := 0) fun k => k.elim0
  · exact nonempty_quot_homeomorph (f := 0) (g := fun _ => ofHeights ⟨0, Subsingleton.strictMono _⟩)
      continuous_const continuous_const (fun y => funext fun k => k.elim0) (fun _ _ _ => rfl)
        fun z => exists_moebius_of_height z.2 (ofHeights _).2 one_pos fun k => by
          rw [Subsingleton.elim k 0, one_mul, ← sub_eq_iff_eq_add']
  let t (z : {z : Fin (m + 3) → Circle // IsCounterclockwise z}) (k : Fin (m + 2)) : ℝ :=
    height (z.1 k.succ / z.1 0)
  have ht (k) : Continuous fun z => t z k := continuous_height
    (((continuous_apply k.succ).comp continuous_subtype_val).div'
      ((continuous_apply 0).comp continuous_subtype_val)) fun z => z.2.strictMono.1 k
  have ht' (z) (k : Fin (m + 1)) : 0 < t z k.succ - t z k.castSucc :=
    sub_pos.2 (z.2.strictMono.2 k.castSucc_lt_succ)
  let f (z : {z : Fin (m + 3) → Circle // IsCounterclockwise z}) (k : Fin m) : ℝ :=
    log ((t z k.succ.succ - t z k.succ.castSucc) / (t z (Fin.succ 0) - t z (Fin.castSucc 0)))
  let g (y : Fin m → ℝ) : {t : Fin (m + 2) → ℝ // StrictMono t} :=
    ⟨partialSum 0 (Fin.cons 0 y), strictMono_partialSum _ _⟩
  refine nonempty_quot_homeomorph (f := f) (g := fun y => ofHeights (g y))
    (continuous_pi fun k => (((ht _).sub (ht _)).div ((ht _).sub (ht _)) fun z => (ht' z 0).ne').log
      fun z => (div_pos (ht' z k.succ) (ht' z 0)).ne')
    (continuous_ofHeights.comp (Continuous.subtype_mk (continuous_pi fun k =>
      (continuous_partialSum k).comp (f := fun y : Fin m → ℝ => (0, Fin.cons 0 y))
        (by fun_prop)) _))
    (fun y => funext fun k => ?_) ?_ fun z => ?_
  · simp only [f, t, height_ofHeights, g, partialSum_succ, add_sub_cancel_left, Fin.cons_succ,
      Fin.cons_zero, exp_zero, div_one, log_exp]
  · rintro z w ⟨c, a, h⟩
    obtain ⟨r, hr, H⟩ := exists_height_sub z.2 w.2 h
    refine funext fun k => congrArg log ?_
    rw [H _ _ k.succ.castSucc_lt_succ, H _ _ (Fin.castSucc_lt_succ (i := 0)),
      mul_div_mul_left _ _ hr.ne']
  · refine exists_moebius_of_height z.2 (ofHeights _).2 (inv_pos.2 (ht' z 0))
      (b := -t z 0 / (t z (Fin.succ 0) - t z (Fin.castSucc 0))) fun k => ?_
    have h := (ht' z 0).ne'
    rw [height_ofHeights]
    change partialSum 0 (Fin.cons 0 (f z)) k = _ * t z k + _
    induction k using Fin.induction with
    | zero =>
      rw [partialSum_zero, div_eq_inv_mul, mul_neg, add_neg_cancel]
    | succ k ih =>
      rw [partialSum_succ, ih]
      cases k using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, exp_zero]
        field_simp
        ring
      | succ k =>
        rw [Fin.cons_succ, exp_log (div_pos (ht' z k.succ) (ht' z 0))]
        field_simp
        ring

/-- The positions of points in counterclockwise order on one boundary circle of an annulus, the
first of which faces a marked point on the other circle, modulo the turns of the annulus, are a cell
of dimension one less than their number. -/
theorem nonempty_homeomorph_annulus (m : ℕ) :
    Nonempty (Quot (fun x y : {x : Circle × (Fin (m + 1) → Circle) //
        IsCounterclockwise x.2 ∧ x.2 0 = x.1} =>
      ∃ c : Circle, y.1.1 = c * x.1.1 ∧ ∀ k, y.1.2 k = c * x.1.2 k) ≃ₜ (Fin m → ℝ)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_strictMono m
  refine Nonempty.map (Homeomorph.trans · e) (nonempty_quot_homeomorph
    (f := fun x => ⟨fun k => height (x.1.2 k.succ / x.1.2 0), x.2.1.strictMono.2⟩)
    (g := fun t => ⟨(1, (ofHeights t).1), (ofHeights t).2, rfl⟩)
    (Continuous.subtype_mk (continuous_pi fun k => continuous_height (by fun_prop)
      fun x => x.2.1.strictMono.1 k) _)
    (Continuous.subtype_mk (continuous_const.prodMk
      (continuous_subtype_val.comp continuous_ofHeights)) _)
    (fun t => Subtype.ext (funext fun k => height_ofHeights t k)) ?_ fun x => ?_)
  · rintro x y ⟨c, -, h⟩
    exact Subtype.ext (funext fun k => by simp only [h, mul_div_mul_left_eq_div])
  · refine ⟨x.1.1⁻¹, (inv_mul_cancel _).symm, fun k => ?_⟩
    cases k using Fin.cases with
    | zero => exact (inv_mul_cancel x.1.1).symm.trans (congrArg _ x.2.2.symm)
    | succ k =>
      refine (one_mul _).trans ((cayley_height (x.2.1.strictMono.1 k)).trans ?_)
      rw [x.2.2, div_eq_inv_mul]

end Cells

end Supplements.BoundaryPositions
