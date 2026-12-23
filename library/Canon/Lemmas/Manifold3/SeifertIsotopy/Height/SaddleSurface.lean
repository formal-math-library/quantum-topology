/-
The surface `‖1 - s²‖ = exp (g (s²) cos φ)` in the circle times the plane.
-/
import Canon.Lemmas.SingularHomology.CellComplement
import Canon.Lemmas.SingularHomology.EulerCover
import Canon.Lemmas.SingularHomology.EulerHandles
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The surface between two saddles

For a small function `g ≥ 0`, constant and positive near `0`, the points `(c, s)` of the circle
times the plane with `‖1 - s²‖ = exp (g (s²) * re c)` form a double cover of a torus, with
coordinates `c` and the argument of `1 - s²`, branched at the two points with `s = 0`.

## Main definitions

* `Manifold3.SeifertIsotopy.saddleSurface`
* `Manifold3.SeifertIsotopy.IsSaddleProfile`

## Main results

* `Manifold3.SeifertIsotopy.IsSaddleProfile.euler_saddleSurface`: it has homology of finite type
  and Euler characteristic `-2`.
-/

open Set Metric Complex
open AlgebraicTopology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The surface with profile `g`. -/
def saddleSurface (g : ℂ → ℝ) : Set (Circle × ℂ) :=
  {p | ‖1 - p.2 ^ 2‖ = Real.exp (g (p.2 ^ 2) * (p.1 : ℂ).re)}

/-- A profile: small, slowly varying, not negative, positive and constant near `0`. -/
structure IsSaddleProfile (g : ℂ → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ g u
  le : ∀ u, g u ≤ 1 / 4
  lipschitz : ∀ u v, |g u - g v| ≤ ‖u - v‖ / 4
  pos : 0 < g 0
  constant : ∃ η, 0 < η ∧ ∀ u, ‖u‖ < η → g u = g 0

/-- Finitely many copies of a contractible space. -/
theorem euler_finite_prod_contractible (D Y : Type) [TopologicalSpace D] [DiscreteTopology D]
    [Finite D] [TopologicalSpace Y] [ContractibleSpace Y] :
    IsHomologyFinite (D × Y) (Nat.card D + 1) ∧
      eulerCharacteristic (D × Y) = Nat.card D := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin D
  have hcard : Nat.card D = n := (Nat.card_congr e).trans (Nat.card_fin n)
  refine ⟨((isHomologyFinite_of_contractibleSpace (X := Y)).fin_prod n).1.of_homeomorph
    ((e.toHomeomorphOfDiscrete.prodCongr (Homeomorph.refl Y)).symm) |>.mono (by omega), ?_⟩
  let P : D → Set (D × Y) := fun d => Prod.fst ⁻¹' {d}
  have : ∀ d, ContractibleSpace (P d) := fun d =>
    Homeomorph.contractibleSpace
      { toFun := fun q => q.1.2
        invFun := fun y => ⟨(d, y), rfl⟩
        left_inv := fun q => Subtype.ext (Prod.ext (Eq.symm q.2) rfl)
        right_inv := fun _ => rfl
        continuous_toFun := continuous_snd.comp continuous_subtype_val
        continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  let Q : Empty → Set (D × Y) := fun k => k.elim
  have : ∀ k, ContractibleSpace (Q k) := fun k => k.elim
  have := eulerCharacteristic_eq_of_contractible_cover P Q Q
    (fun d => (isOpen_discrete _).preimage continuous_fst)
    (fun k => k.elim) (fun l => l.elim)
    (fun d d' q h h' => Eq.trans (Eq.symm h) h') (fun k => k.elim) (fun l => l.elim)
    (by ext q; simp [P]) (by simp)
  simpa using this

/-- The sign of a Boolean. -/
def sheetSign (b : Bool) : ℂ :=
  if b then 1 else -1

theorem sheetSign_sq (b : Bool) : sheetSign b ^ 2 = 1 := by
  cases b <;> simp [sheetSign]

/-- The decision of positivity is continuous where there is no zero. -/
theorem continuous_decide_pos {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) : Continuous fun x => decide (0 < f x) := by
  refine continuous_discrete_rng.2 fun b => ?_
  cases b
  · convert isOpen_lt hf (continuous_const (y := (0 : ℝ))) using 1
    ext x
    simpa using (h0 x).le_iff_lt
  · convert isOpen_lt (continuous_const (y := (0 : ℝ))) hf using 1
    ext x
    simp

/-- The principal square root. -/
def halfPower (u : ℂ) : ℂ :=
  u ^ ((2 : ℕ) : ℂ)⁻¹

theorem halfPower_sq (u : ℂ) : halfPower u ^ 2 = u :=
  cpow_nat_inv_pow u two_ne_zero

theorem halfPower_re_pos {u : ℂ} (hu : u ∈ slitPlane) : 0 < (halfPower u).re := by
  rw [halfPower, cpow_def_of_ne_zero (slitPlane_ne_zero hu), exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · have := neg_pi_lt_arg u
    simp [log_im]
    linarith
  · have := lt_of_le_of_ne (arg_le_pi u) (slitPlane_arg_ne_pi hu)
    simp [log_im]
    linarith

theorem eq_sheetSign_mul_halfPower {s u : ℂ} (hu : u ∈ slitPlane) (h : s ^ 2 = u) :
    s = sheetSign (decide (0 < s.re)) * halfPower u ∧ s.re ≠ 0 := by
  have hr := halfPower_re_pos hu
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (halfPower_sq u).symm) with rfl | rfl
  · exact ⟨by simp [sheetSign, hr], hr.ne'⟩
  · exact ⟨by simp [sheetSign, hr.le], by simp [hr.ne']⟩

theorem decide_re_sheetSign_mul {b : Bool} {u : ℂ} (hu : u ∈ slitPlane) :
    decide (0 < (sheetSign b * halfPower u).re) = b := by
  have hr := halfPower_re_pos hu
  cases b <;> simp [sheetSign, hr, hr.le]

/-- Two lifts at a time: the root on the principal sheets, turned by a right angle or not. -/
def turnedRoot (t : Bool) (u : ℂ) : ℂ :=
  if t then I * halfPower (-u) else halfPower u

/-- The coordinate which separates the two turned roots. -/
def turnedCoord (t : Bool) (s : ℂ) : ℝ :=
  if t then s.im else s.re

theorem turnedRoot_sq (t : Bool) (u : ℂ) : turnedRoot t u ^ 2 = u := by
  cases t <;> simp [turnedRoot, mul_pow, halfPower_sq]

theorem eq_sheetSign_mul_turnedRoot {t : Bool} {s u : ℂ}
    (hu : (if t then -u else u) ∈ slitPlane) (h : s ^ 2 = u) :
    s = sheetSign (decide (0 < turnedCoord t s)) * turnedRoot t u ∧ turnedCoord t s ≠ 0 := by
  cases t
  · exact eq_sheetSign_mul_halfPower (by simpa using hu) h
  · obtain ⟨h1, h2⟩ := eq_sheetSign_mul_halfPower (s := -I * s) (u := -u) (by simpa using hu)
      (by rw [mul_pow, neg_sq, I_sq, h, neg_one_mul])
    have hre : (-I * s).re = s.im := by simp
    rw [hre] at h1 h2
    refine ⟨?_, by simpa [turnedCoord] using h2⟩
    simp only [turnedCoord, turnedRoot, if_true]
    rw [mul_left_comm, ← h1, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]

theorem decide_coord_sheetSign_mul {t b : Bool} {u : ℂ}
    (hu : (if t then -u else u) ∈ slitPlane) :
    decide (0 < turnedCoord t (sheetSign b * turnedRoot t u)) = b := by
  cases t
  · exact decide_re_sheetSign_mul (by simpa using hu)
  · have hr := halfPower_re_pos (u := -u) (by simpa using hu)
    cases b <;> simp [sheetSign, turnedRoot, turnedCoord, hr, hr.le]

theorem continuous_turnedRoot {X : Type*} [TopologicalSpace X] {t : X → Bool} {u : X → ℂ}
    (ht : Continuous t) (hu : Continuous u)
    (h : ∀ x, (if t x then -u x else u x) ∈ slitPlane) :
    Continuous fun x => turnedRoot (t x) (u x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hev : ∀ᶠ y in nhds x, t y = t x :=
    ht.continuousAt.eventually (isOpen_discrete ({t x} : Set Bool) |>.mem_nhds rfl)
  refine ContinuousAt.congr (f := fun y => turnedRoot (t x) (u y)) ?_
    (hev.mono fun y hy => by simp only [hy])
  have hx := h x
  cases hb : t x
  · rw [hb] at hx
    simp only [turnedRoot, Bool.false_eq_true, if_false] at hx ⊢
    exact hu.continuousAt.cpow continuousAt_const hx
  · rw [hb] at hx
    simp only [turnedRoot, if_true] at hx ⊢
    exact continuousAt_const.mul (hu.neg.continuousAt.cpow continuousAt_const hx)

namespace IsSaddleProfile

variable {g : ℂ → ℝ} (hg : IsSaddleProfile g)
include hg

theorem continuous : Continuous g :=
  (LipschitzWith.of_dist_le_mul (K := 1 / 4) fun u v => by
    rw [Real.dist_eq, dist_eq_norm]
    push_cast
    linarith [hg.lipschitz u v]).continuous

/-- The radial equation has at most one solution. -/
theorem radial_strictMono (c : Circle) (θ : ℝ) :
    StrictMonoOn (fun l : ℝ => l - (c : ℂ).re * g (1 - exp (l + θ * I))) (Icc (-1) 1) := by
  intro l hl m hm hlm
  have hc : |(c : ℂ).re| ≤ 1 := (abs_re_le_norm _).trans (le_of_eq (Circle.norm_coe c))
  have hexp : ‖exp ((m : ℂ) + θ * I) - exp (l + θ * I)‖ = Real.exp m - Real.exp l := by
    rw [exp_add, exp_add, ← sub_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, ← ofReal_exp,
      ← ofReal_exp, ← ofReal_sub, norm_real, Real.norm_of_nonneg]
    linarith [Real.exp_lt_exp.2 hlm]
  have hlip := hg.lipschitz (1 - exp (l + θ * I)) (1 - exp (m + θ * I))
  rw [sub_sub_sub_cancel_left, hexp] at hlip
  have h3 : Real.exp m - Real.exp l ≤ Real.exp m * (m - l) := by
    have := Real.add_one_le_exp (l - m)
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos m)] at this
    nlinarith
  have h4 : Real.exp m ≤ 3 := by
    linarith [Real.exp_le_exp.2 hm.2, Real.exp_one_lt_d9]
  have h5 := mul_le_mul hc hlip (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h5
  have h6 := (abs_le.1 h5).1
  have h7 : Real.exp m * (m - l) ≤ 3 * (m - l) := by nlinarith
  show _ < _
  linarith [(abs_le.1 h5).2]

theorem exists_radius (c : Circle) (θ : ℝ) :
    ∃ l ∈ Icc (-(1 / 4) : ℝ) (1 / 4), l = (c : ℂ).re * g (1 - exp (l + θ * I)) := by
  have hcont : ContinuousOn (fun l : ℝ => l - (c : ℂ).re * g (1 - exp (l + θ * I)))
      (Icc (-(1 / 4)) (1 / 4)) :=
    (continuous_id.sub (continuous_const.mul (hg.continuous.comp (by fun_prop)))).continuousOn
  have hb : ∀ u, |(c : ℂ).re * g u| ≤ 1 / 4 := fun u => by
    rw [abs_mul, abs_of_nonneg (hg.nonneg u)]
    calc _ ≤ 1 * (1 / 4 : ℝ) := mul_le_mul ((abs_re_le_norm _).trans (le_of_eq (Circle.norm_coe c)))
          (hg.le u) (hg.nonneg u) zero_le_one
      _ = _ := one_mul _
  obtain ⟨l, hl, h⟩ := intermediate_value_Icc (by norm_num) hcont
    (show (0 : ℝ) ∈ Icc _ _ from
      ⟨by linarith [(abs_le.1 (hb (1 - exp (((-(1 / 4) : ℝ) : ℂ) + θ * I)))).1],
      by linarith [(abs_le.1 (hb (1 - exp (((1 / 4 : ℝ) : ℂ) + θ * I)))).2]⟩)
  exact ⟨l, hl, by simp only at h; linarith⟩

/-- The logarithm of `‖1 - s²‖` as a function of the coordinates of the torus. -/
def radius (c : Circle) (θ : ℝ) : ℝ :=
  (hg.exists_radius c θ).choose

theorem radius_spec (c : Circle) (θ : ℝ) :
    hg.radius c θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4) ∧
      hg.radius c θ = (c : ℂ).re * g (1 - exp (hg.radius c θ + θ * I)) :=
  (hg.exists_radius c θ).choose_spec

theorem continuous_radius : Continuous fun p : Circle × ℝ => hg.radius p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  set F : Circle × ℝ → ℝ → ℝ := fun q l => l - (q.1 : ℂ).re * g (1 - exp (l + q.2 * I))
  have hF : ∀ l, Continuous fun q : Circle × ℝ => F q l := fun l =>
    continuous_const.sub ((continuous_re.comp (continuous_subtype_val.comp continuous_fst)).mul
      (hg.continuous.comp (by fun_prop)))
  have hroot : ∀ q : Circle × ℝ, F q (hg.radius q.1 q.2) = 0 := fun q =>
    sub_eq_zero.2 (hg.radius_spec q.1 q.2).2
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro e he
  set d := min e (1 / 2)
  have hd : 0 < d := lt_min he (by norm_num)
  have hd2 : d ≤ 1 / 2 := min_le_right _ _
  have hI : ∀ q : Circle × ℝ, hg.radius q.1 q.2 ∈ Icc (-1 : ℝ) 1 := fun q => by
    have := (hg.radius_spec q.1 q.2).1
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hr := (hg.radius_spec p.1 p.2).1
  set r := hg.radius p.1 p.2
  have hhi : r + d ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hlo : r - d ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h1 : F p (r - d) < 0 := hroot p ▸ hg.radial_strictMono p.1 p.2 hlo (hI p) (by linarith)
  have h2 : 0 < F p (r + d) := hroot p ▸ hg.radial_strictMono p.1 p.2 (hI p) hhi (by linarith)
  filter_upwards [(hF _).continuousAt.eventually (gt_mem_nhds h1),
    (hF _).continuousAt.eventually (lt_mem_nhds h2)] with q (hq1 : F q (r - d) < 0)
    (hq2 : 0 < F q (r + d))
  rw [Real.dist_eq]
  refine lt_of_lt_of_le (abs_sub_lt_iff.2 ⟨?_, ?_⟩) (min_le_left e (1 / 2))
  · by_contra hc
    have := (hg.radial_strictMono q.1 q.2).monotoneOn hhi (hI q) (by linarith)
    linarith [hroot q]
  · by_contra hc
    have := (hg.radial_strictMono q.1 q.2).monotoneOn (hI q) hlo (by linarith)
    linarith [hroot q]

/-- The point `1 - s²` over a point of the torus. -/
def value (c : Circle) (θ : ℝ) : ℂ :=
  exp (hg.radius c θ + θ * I)

theorem continuous_value : Continuous fun p : Circle × ℝ => hg.value p.1 p.2 :=
  continuous_exp.comp ((continuous_ofReal.comp hg.continuous_radius).add (by fun_prop))

theorem mem_of_sq_eq {c : Circle} {θ : ℝ} {s : ℂ} (h : s ^ 2 = 1 - hg.value c θ) :
    (c, s) ∈ saddleSurface g := by
  show ‖1 - s ^ 2‖ = Real.exp _
  rw [h, sub_sub_cancel, value, norm_exp]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  rw [mul_comm]
  exact congrArg Real.exp (hg.radius_spec c θ).2

theorem eq_value {c : Circle} {s : ℂ} (h : (c, s) ∈ saddleSurface g) {θ : ℝ}
    (hθ : 1 - s ^ 2 = ‖1 - s ^ 2‖ * exp (θ * I)) : 1 - s ^ 2 = hg.value c θ := by
  have h' : ‖1 - s ^ 2‖ = Real.exp (g (s ^ 2) * (c : ℂ).re) := h
  have hb : |g (s ^ 2) * (c : ℂ).re| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (hg.nonneg _)]
    calc _ ≤ (1 / 4 : ℝ) * 1 := mul_le_mul (hg.le _)
          ((abs_re_le_norm _).trans (le_of_eq (Circle.norm_coe c))) (abs_nonneg _) (by norm_num)
      _ = _ := mul_one _
  set l := g (s ^ 2) * (c : ℂ).re with hl
  have hv : 1 - s ^ 2 = exp (l + θ * I) := by
    rw [hθ, h', exp_add, ofReal_exp]
  have hs : 1 - exp ((l : ℂ) + θ * I) = s ^ 2 := by rw [← hv, sub_sub_cancel]
  have hrad : hg.radius c θ = l := by
    have hr := hg.radius_spec c θ
    refine (hg.radial_strictMono c θ).injOn ⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩
      ⟨by linarith [(abs_le.1 hb).1], by linarith [(abs_le.1 hb).2]⟩ ?_
    show _ - _ = l - (c : ℂ).re * g (1 - exp ((l : ℂ) + θ * I))
    rw [hs, ← hr.2, sub_self, mul_comm, ← hl, sub_self]
  rw [value, hrad, ← hv]

theorem value_eq_one_iff {c : Circle} {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) :
    hg.value c θ = 1 ↔ θ = 0 ∧ (c : ℂ).re = 0 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
    have h1 := congrArg re hn
    have h2 := congrArg im hn
    simp at h1 h2
    have hn0 : n = 0 := by
      have h3 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos, hθ.2]
      have h4 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos, hθ.1]
      exact_mod_cast le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h3 : n < 0 + 1))
        (Int.le_of_lt_add_one (by exact_mod_cast (by linarith : (0 : ℝ) < n + 1)))
    subst hn0
    have hθ0 : θ = 0 := by simpa using h2
    refine ⟨hθ0, ?_⟩
    have := (hg.radius_spec c θ).2
    rw [h1, hθ0] at this
    simpa [hg.pos.ne'] using this
  · rintro ⟨rfl, hc⟩
    have := (hg.radius_spec c 0).2
    rw [hc, zero_mul] at this
    simp [value, this]

theorem radius_sign {c : Circle} (hc : (c : ℂ).re ≠ 0) :
    (0 < (c : ℂ).re → 0 < hg.radius c 0) ∧ ((c : ℂ).re < 0 → hg.radius c 0 < 0) := by
  have h := (hg.radius_spec c 0).2
  have hne : hg.radius c 0 ≠ 0 := fun h0 => by
    rw [h0] at h
    simp [hc, hg.pos.ne'] at h
  have hn := hg.nonneg (1 - exp ((hg.radius c 0 : ℂ) + (0 : ℝ) * I))
  exact ⟨fun h1 => lt_of_le_of_ne (by rw [h]; positivity) hne.symm,
    fun h1 => lt_of_le_of_ne (by rw [h]; exact mul_nonpos_of_nonpos_of_nonneg h1.le hn) hne⟩

theorem value_re_im (c : Circle) (θ : ℝ) :
    (hg.value c θ).re = Real.exp (hg.radius c θ) * Real.cos θ ∧
      (hg.value c θ).im = Real.exp (hg.radius c θ) * Real.sin θ := by
  simp [value, exp_re, exp_im]

omit hg in
theorem norm_ne_zero {p : Circle × ℂ} (h : p ∈ saddleSurface g) : 1 - p.2 ^ 2 ≠ 0 :=
  norm_pos_iff.1 ((Real.exp_pos _).trans_eq (Eq.symm h))

theorem eq_zero_or_eq {p : Circle × ℂ} (h : p ∈ saddleSurface g) :
    (p.2 = 0 → (p.1 : ℂ).re = 0) ∧
      ((p.1 : ℂ).re = 0 → 0 < (1 - p.2 ^ 2).re → (1 - p.2 ^ 2).im = 0 → p.2 = 0) := by
  have h' : ‖1 - p.2 ^ 2‖ = Real.exp (g (p.2 ^ 2) * (p.1 : ℂ).re) := h
  constructor
  · intro hs
    rw [hs] at h'
    simpa [hg.pos.ne', Real.exp_eq_one_iff] using h'.symm
  · intro hc hre him
    rw [hc, mul_zero, Real.exp_zero, ← abs_re_eq_norm.2 him, abs_of_pos hre] at h'
    have : p.2 ^ 2 = 0 := Complex.ext (by
      simp only [sub_re, one_re, zero_re] at h' ⊢
      linarith) (by simpa using him)
    simpa using this

/-- The part over the torus without the circle `θ = 0`: two annuli. -/
theorem nonempty_homeomorph_away :
    Nonempty (↥{x : saddleSurface g | -(1 - x.1.2 ^ 2) ∈ slitPlane} ≃ₜ
      Bool × (Circle × Ioo (-π) π)) := by
  have hu : ∀ (c : Circle) (a : Ioo (-π) π), 1 - hg.value c ((a : ℝ) + π) ∈ slitPlane := by
    intro c a
    obtain ⟨hre, him⟩ := hg.value_re_im c ((a : ℝ) + π)
    rw [Real.cos_add_pi] at hre
    rw [Real.sin_add_pi] at him
    by_cases ha : (a : ℝ) = 0
    · left
      rw [sub_re, one_re, hre, ha, Real.cos_zero]
      linarith [Real.exp_pos (hg.radius c (a + π)), Real.exp_pos (hg.radius c (0 + π))]
    · right
      rw [sub_im, one_im, him]
      have : Real.sin a ≠ 0 := fun h =>
        ha ((Real.sin_eq_zero_iff_of_lt_of_lt a.2.1 a.2.2).1 h)
      simp [this]
  have hv : ∀ x : ↥{x : saddleSurface g | -(1 - x.1.2 ^ 2) ∈ slitPlane},
      1 - x.1.1.2 ^ 2 = hg.value x.1.1.1 (arg (-(1 - x.1.1.2 ^ 2)) + π) := fun x => by
    refine hg.eq_value x.1.2 ?_
    rw [ofReal_add, add_mul, exp_add, exp_pi_mul_I, ← mul_assoc, ← norm_neg,
      norm_mul_exp_arg_mul_I]
    ring
  have hre : ∀ x : ↥{x : saddleSurface g | -(1 - x.1.2 ^ 2) ∈ slitPlane},
      x.1.1.2 = sheetSign (decide (0 < x.1.1.2.re)) * halfPower (1 - (1 - x.1.1.2 ^ 2)) ∧
        x.1.1.2.re ≠ 0 := fun x => by
    refine eq_sheetSign_mul_halfPower ?_ (by ring)
    have := hu x.1.1.1 ⟨_, neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _)
      (slitPlane_arg_ne_pi x.2)⟩
    rwa [← hv] at this
  refine ⟨
    { toFun := fun x => (decide (0 < x.1.1.2.re), x.1.1.1, ⟨arg (-(1 - x.1.1.2 ^ 2)),
        neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (slitPlane_arg_ne_pi x.2)⟩)
      invFun := fun q => ⟨⟨(q.2.1, sheetSign q.1 * halfPower (1 - hg.value q.2.1 (q.2.2 + π))),
        hg.mem_of_sq_eq (θ := q.2.2 + π) (by rw [mul_pow, sheetSign_sq, one_mul, halfPower_sq])⟩,
        ?_⟩
      left_inv := fun x => ?_
      right_inv := fun q => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
  · show -(1 - (sheetSign q.1 * _) ^ 2) ∈ slitPlane
    rw [mul_pow, sheetSign_sq, one_mul, halfPower_sq, sub_sub_cancel, mem_slitPlane_iff, neg_re,
      neg_im, (hg.value_re_im _ _).1, (hg.value_re_im _ _).2, Real.cos_add_pi, Real.sin_add_pi]
    by_cases ha : (q.2.2 : ℝ) = 0
    · left; simp [ha, Real.exp_pos]
    · right
      have : Real.sin q.2.2 ≠ 0 := fun h =>
        ha ((Real.sin_eq_zero_iff_of_lt_of_lt q.2.2.2.1 q.2.2.2.2).1 h)
      simp [this]
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    show sheetSign _ * halfPower (1 - hg.value x.1.1.1 (arg (-(1 - x.1.1.2 ^ 2)) + π)) = x.1.1.2
    rw [← hv]
    exact (hre x).1.symm
  · refine Prod.ext (decide_re_sheetSign_mul (hu _ _)) (Prod.ext rfl (Subtype.ext ?_))
    show arg (-(1 - (sheetSign q.1 * _) ^ 2)) = q.2.2
    rw [mul_pow, sheetSign_sq, one_mul, halfPower_sq, sub_sub_cancel, value, ofReal_add, add_mul,
      ← add_assoc, exp_add, exp_pi_mul_I, mul_neg_one, neg_neg, exp_add, ← ofReal_exp,
      arg_real_mul _ (Real.exp_pos _), arg_exp_mul_I,
      toIocMod_eq_self]
    exact ⟨q.2.2.2.1, by linarith [q.2.2.2.2]⟩
  · refine (continuous_decide_pos (by fun_prop) fun x => (hre x).2).prodMk
      (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _))
    exact continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := arg)
      (continuousAt_arg x.2) (by fun_prop)
  · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
      (Continuous.mul (by fun_prop) ?_)) _) _
    refine continuous_iff_continuousAt.2 fun q => ?_
    exact ContinuousAt.cpow (continuousAt_const.sub ((hg.continuous_value.comp
      (by fun_prop : Continuous fun q : Bool × (Circle × Ioo (-π) π) =>
        (q.2.1, (q.2.2 : ℝ) + π))).continuousAt)) continuousAt_const (hu _ _)

theorem turned_mem_slitPlane (t : Bool) {c : Circle}
    (hct : if t then 0 < (c : ℂ).re else (c : ℂ).re < 0) {θ : ℝ}
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    (if t then -(1 - hg.value c θ) else 1 - hg.value c θ) ∈ slitPlane := by
  obtain ⟨hre, him⟩ := hg.value_re_im c θ
  have hne : (c : ℂ).re ≠ 0 := by
    cases t
    · exact ne_of_lt (by simpa using hct)
    · exact ne_of_gt (by simpa using hct)
  rcases eq_or_ne θ 0 with rfl | h0
  · obtain ⟨hp, hn⟩ := hg.radius_sign hne
    cases t
    · left
      simp only [Bool.false_eq_true, if_false] at hct ⊢
      rw [sub_re, one_re, hre, Real.cos_zero, mul_one]
      linarith [Real.exp_lt_one_iff.2 (hn hct)]
    · left
      simp only [if_true] at hct ⊢
      rw [neg_re, sub_re, one_re, hre, Real.cos_zero, mul_one]
      linarith [Real.one_lt_exp_iff.2 (hp hct)]
  · have hs : Real.sin θ ≠ 0 := fun h => h0 ((Real.sin_eq_zero_iff_of_lt_of_lt
      (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2, Real.pi_pos])).1 h)
    cases t <;> simp [mem_slitPlane_iff, him, hs]

/-- The part over a band around the circle `θ = 0` less its two end points: four discs. -/
theorem exists_homeomorph_band :
    ∃ e : ↥{x : saddleSurface g | 0 < (1 - x.1.2 ^ 2).re ∧ ((x.1.1 : ℂ)).re ≠ 0} ≃ₜ
        (Bool × Bool) × (Ioo (-(π / 2)) (π / 2) × Ioo (-(π / 2)) (π / 2)),
      ∀ x, ((e x).2.2 : ℝ) = arg (1 - x.1.1.2 ^ 2) := by
  set J := Ioo (-(π / 2)) (π / 2)
  set Y := {x : saddleSurface g | 0 < (1 - x.1.2 ^ 2).re ∧ ((x.1.1 : ℂ)).re ≠ 0}
  let cs : Bool → ℝ → Circle := fun t a => Circle.exp (if t then a else a + π)
  have hcs : ∀ (t : Bool) (a : J),
      if t then 0 < (cs t a : ℂ).re else (cs t a : ℂ).re < 0 := fun t a => by
    have := Real.cos_pos_of_mem_Ioo a.2
    cases t <;> simp [cs, Circle.coe_exp, exp_ofReal_mul_I_re, this]
  let w : Y → ℝ := fun x => max (x.1.1.1 : ℂ).re 0 * x.1.1.2.im +
    max (-(x.1.1.1 : ℂ).re) 0 * x.1.1.2.re
  have hv : ∀ x : Y, 1 - x.1.1.2 ^ 2 = hg.value x.1.1.1 (arg (1 - x.1.1.2 ^ 2)) ∧
      arg (1 - x.1.1.2 ^ 2) ∈ J := fun x =>
    ⟨hg.eq_value x.1.2 (norm_mul_exp_arg_mul_I _).symm,
      abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl x.2.1))⟩
  have hside : ∀ x : Y, if decide (0 < (x.1.1.1 : ℂ).re) then 0 < (x.1.1.1 : ℂ).re
      else (x.1.1.1 : ℂ).re < 0 := fun x => by
    rcases lt_or_gt_of_ne x.2.2 with h | h
    · simp [h, h.not_gt]
    · simp [h]
  have hu : ∀ x : Y, (if decide (0 < (x.1.1.1 : ℂ).re) then -(1 - hg.value x.1.1.1
      (arg (1 - x.1.1.2 ^ 2))) else 1 - hg.value x.1.1.1 (arg (1 - x.1.1.2 ^ 2))) ∈
      slitPlane := fun x => hg.turned_mem_slitPlane _ (hside x) (hv x).2
  have hroot : ∀ x : Y, x.1.1.2 = sheetSign (decide (0 < w x)) *
        turnedRoot (decide (0 < (x.1.1.1 : ℂ).re))
          (1 - hg.value x.1.1.1 (arg (1 - x.1.1.2 ^ 2))) ∧ w x ≠ 0 := fun x => by
    obtain ⟨h1, h2⟩ := eq_sheetSign_mul_turnedRoot (hu x) (s := x.1.1.2)
      (by rw [← (hv x).1]; ring)
    rcases lt_or_gt_of_ne x.2.2 with h | h
    · have hw : w x = -(x.1.1.1 : ℂ).re * x.1.1.2.re := by
        simp [w, max_eq_right h.le, max_eq_left (neg_nonneg.2 h.le)]
      simp only [turnedCoord, h.not_gt, decide_false, Bool.false_eq_true, if_false] at h1 h2
      rw [decide_eq_false h.not_gt]
      refine ⟨h1.trans ?_, by rw [hw]; exact mul_ne_zero (neg_ne_zero.2 x.2.2) h2⟩
      congr 2
      rw [hw, decide_eq_decide, mul_pos_iff_of_pos_left (neg_pos.2 h)]
    · have hw : w x = (x.1.1.1 : ℂ).re * x.1.1.2.im := by
        simp [w, max_eq_left h.le, max_eq_right (neg_nonpos.2 h.le)]
      simp only [turnedCoord, h, decide_true, if_true] at h1 h2
      rw [decide_eq_true h]
      refine ⟨h1.trans ?_, by rw [hw]; exact mul_ne_zero x.2.2 h2⟩
      congr 2
      rw [hw, decide_eq_decide, mul_pos_iff_of_pos_left h]
  have harg : ∀ x : Y, arg (((x.1.1.1 : ℂ).re : ℂ) * (x.1.1.1 : ℂ)) ∈ J := fun x =>
    abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (by
      simpa using mul_self_pos.2 x.2.2)))
  let sOf : (Bool × Bool) × (J × J) → ℂ := fun q =>
    sheetSign q.1.1 * turnedRoot q.1.2 (1 - hg.value (cs q.1.2 q.2.1) q.2.2)
  have hq : ∀ q : (Bool × Bool) × (J × J), (if q.1.2 then -(1 - hg.value (cs q.1.2 q.2.1) q.2.2)
      else 1 - hg.value (cs q.1.2 q.2.1) q.2.2) ∈ slitPlane := fun q : (Bool × Bool) × (J × J) =>
    hg.turned_mem_slitPlane q.1.2 (hcs _ _) q.2.2.2
  have hsq : ∀ q : (Bool × Bool) × (J × J),
      1 - sOf q ^ 2 = hg.value (cs q.1.2 q.2.1) q.2.2 := fun q => by
    rw [mul_pow, sheetSign_sq, one_mul, turnedRoot_sq, sub_sub_cancel]
  have hmem : ∀ q : (Bool × Bool) × (J × J),
      (⟨(cs q.1.2 q.2.1, sOf q), hg.mem_of_sq_eq (θ := (q.2.2 : ℝ))
        (by rw [← hsq q, sub_sub_cancel])⟩ : saddleSurface g) ∈ Y := fun q => by
    refine ⟨?_, ?_⟩
    · show 0 < (1 - sOf q ^ 2).re
      rw [hsq, (hg.value_re_im _ _).1]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo q.2.2.2)
    · have h := hcs q.1.2 q.2.1
      show (cs q.1.2 q.2.1 : ℂ).re ≠ 0
      cases hb : q.1.2 <;> rw [hb] at h
      · exact ne_of_lt (by simpa using h)
      · exact ne_of_gt (by simpa using h)
  refine ⟨
    { toFun := fun x => ((decide (0 < w x), decide (0 < (x.1.1.1 : ℂ).re)),
        ⟨_, harg x⟩, ⟨_, (hv x).2⟩)
      invFun := fun q => ⟨_, hmem q⟩
      left_inv := fun x => ?_
      right_inv := fun q => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun x => rfl⟩
  · have hc : cs (decide (0 < (x.1.1.1 : ℂ).re)) (arg (((x.1.1.1 : ℂ).re : ℂ) * x.1.1.1)) =
        x.1.1.1 := by
      rcases lt_or_gt_of_ne x.2.2 with h | h
      · apply Circle.ext
        simp only [cs, h.not_gt, decide_false, Bool.false_eq_true, if_false, Circle.coe_exp,
          ofReal_add, add_mul, exp_add, exp_pi_mul_I, mul_neg_one]
        rw [show ((x.1.1.1 : ℂ).re : ℂ) * x.1.1.1 =
          ((-(x.1.1.1 : ℂ).re : ℝ) : ℂ) * -(x.1.1.1 : ℂ) by push_cast; ring,
          arg_real_mul _ (neg_pos.2 h)]
        have := norm_mul_exp_arg_mul_I (-(x.1.1.1 : ℂ))
        rw [norm_neg, Circle.norm_coe, ofReal_one, one_mul] at this
        rw [this, neg_neg]
      · simp only [cs, h, decide_true, if_true, arg_real_mul _ h]
        exact Circle.exp_arg _
    refine Subtype.ext (Subtype.ext (Prod.ext hc ?_))
    show sheetSign _ * turnedRoot _ (1 - hg.value (cs _ _) _) = x.1.1.2
    rw [hc]
    exact (hroot x).1.symm
  · have h := hcs q.1.2 q.2.1
    have ha : arg (((cs q.1.2 q.2.1 : ℂ).re : ℂ) * (cs q.1.2 q.2.1 : ℂ)) = q.2.1 := by
      have hcos := Real.cos_pos_of_mem_Ioo q.2.1.2
      have hI : toIocMod Real.two_pi_pos (-π) (q.2.1 : ℝ) = q.2.1 := (toIocMod_eq_self _).2
        ⟨by linarith [q.2.1.2.1, Real.pi_pos], by linarith [q.2.1.2.2, Real.pi_pos]⟩
      cases hb : q.1.2
      · simp only [cs, Bool.false_eq_true, if_false, Circle.coe_exp, exp_ofReal_mul_I_re,
          Real.cos_add_pi]
        rw [ofReal_add, add_mul, exp_add, exp_pi_mul_I, mul_neg_one, ofReal_neg, neg_mul_neg,
          arg_real_mul _ hcos, arg_exp_mul_I, hI]
      · simp only [cs, if_true, Circle.coe_exp, exp_ofReal_mul_I_re]
        rw [arg_real_mul _ hcos, arg_exp_mul_I, hI]
    have ht : decide (0 < (cs q.1.2 q.2.1 : ℂ).re) = q.1.2 := by
      cases hb : q.1.2 <;> rw [hb] at h <;> simp at h ⊢
      · exact h.le
      · exact h
    refine Prod.ext (Prod.ext ?_ ht) (Prod.ext (Subtype.ext ha) (Subtype.ext ?_))
    · show decide (0 < max (cs q.1.2 q.2.1 : ℂ).re 0 * (sOf q).im +
        max (-(cs q.1.2 q.2.1 : ℂ).re) 0 * (sOf q).re) = q.1.1
      refine Eq.trans ?_ (decide_coord_sheetSign_mul (b := q.1.1) (hq q))
      cases hb : q.1.2 <;> rw [hb] at h <;> simp only [Bool.false_eq_true, if_false, if_true] at h
      · rw [max_eq_right h.le, max_eq_left (neg_nonneg.2 h.le), zero_mul, zero_add,
          decide_eq_decide, mul_pos_iff_of_pos_left (neg_pos.2 h)]
        simp [turnedCoord, sOf, hb]
      · rw [max_eq_left h.le, max_eq_right (neg_nonpos.2 h.le), zero_mul, add_zero,
          decide_eq_decide, mul_pos_iff_of_pos_left h]
        simp [turnedCoord, sOf, hb]
    · show arg (1 - sOf q ^ 2) = q.2.2
      rw [hsq, value, exp_add, ← ofReal_exp, arg_real_mul _ (Real.exp_pos _), arg_exp_mul_I,
        toIocMod_eq_self]
      exact ⟨by linarith [q.2.2.2.1, Real.pi_pos], by linarith [q.2.2.2.2, Real.pi_pos]⟩
  · refine Continuous.prodMk (Continuous.prodMk (continuous_decide_pos (by fun_prop)
      fun x => (hroot x).2) (continuous_decide_pos (by fun_prop) fun x => x.2.2))
      (Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _))
    · exact continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := arg)
        (continuousAt_arg (Or.inl (by simpa using mul_self_pos.2 x.2.2))) (by fun_prop)
    · exact continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := arg)
        (continuousAt_arg (Or.inl x.2.1)) (by fun_prop)
  · have hc : Continuous fun q : (Bool × Bool) × (J × J) => cs q.1.2 q.2.1 := by
      refine Circle.exp.continuous.comp ?_
      refine continuous_iff_continuousAt.2 fun q => ?_
      have hev : ∀ᶠ y : (Bool × Bool) × (J × J) in nhds q, y.1.2 = q.1.2 :=
        (continuous_snd.comp continuous_fst).continuousAt.eventually
          ((isOpen_discrete ({q.1.2} : Set Bool)).mem_nhds rfl)
      refine ContinuousAt.congr (f := fun y : (Bool × Bool) × (J × J) =>
        if q.1.2 then (y.2.1 : ℝ) else (y.2.1 : ℝ) + π) ?_ (hev.mono fun y hy => by simp only [hy])
      split_ifs <;> fun_prop
    refine Continuous.subtype_mk (Continuous.subtype_mk (hc.prodMk (Continuous.mul (by fun_prop)
      (continuous_turnedRoot (by fun_prop) (continuous_const.sub
        (hg.continuous_value.comp (hc.prodMk (by fun_prop)))) hq))) _) _

/-- Near the branch points the surface is two discs over the `s` plane. -/
theorem exists_homeomorph_branch :
    ∃ η, 0 < η ∧ ∃ e : ↥{x : saddleSurface g | ‖x.1.2‖ < η} ≃ₜ Bool × ball (0 : ℂ) η,
      ∀ x, ((e x).2 : ℂ) = x.1.1.2 := by
  obtain ⟨η₀, hη₀, hconst⟩ := hg.constant
  set r : ℂ → ℝ := fun s => Real.log ‖1 - s ^ 2‖ / g 0
  have hd : ∀ᶠ s in nhds (0 : ℂ), |r s| < 1 ∧ ‖s ^ 2‖ < η₀ ∧ 1 - s ^ 2 ≠ 0 := by
    have h1 : ContinuousAt (fun s => |r s|) 0 :=
      (((continuousAt_const.sub ((continuous_pow 2).continuousAt)).norm.log (by simp)).div_const
        (g 0)).abs
    have h2 : ∀ᶠ s in nhds (0 : ℂ), ‖s ^ 2‖ < η₀ :=
      (continuous_pow 2).norm.continuousAt.eventually (gt_mem_nhds (by simpa using hη₀))
    have h3 : ∀ᶠ s in nhds (0 : ℂ), 1 - s ^ 2 ≠ 0 :=
      (continuous_const.sub (continuous_pow 2)).continuousAt.eventually
        (isOpen_ne.mem_nhds (by simp))
    exact (h1.eventually (gt_mem_nhds (by simp [r]))).and (h2.and h3)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hd
  refine ⟨η, hη, ?_⟩
  have hmemball : ∀ {s : ℂ}, ‖s‖ < η → s ∈ ball (0 : ℂ) η := fun h => mem_ball_zero_iff.2 h
  have hre : ∀ x : ↥{x : saddleSurface g | ‖x.1.2‖ < η},
      (x.1.1.1 : ℂ).re = r x.1.1.2 := fun x => by
    have h : ‖1 - x.1.1.2 ^ 2‖ = Real.exp _ := x.1.2
    rw [hconst _ (hball _ (hmemball x.2)).2.1] at h
    simp only [r, h, Real.log_exp]
    rw [mul_div_cancel_left₀ _ hg.pos.ne']
  have hsq : ∀ s ∈ ball (0 : ℂ) η, 0 < 1 - r s ^ 2 := fun s hs => by
    have h := (hball s hs).1
    nlinarith [abs_nonneg (r s), sq_abs (r s)]
  let cOf : Bool × ball (0 : ℂ) η → Circle := fun q =>
    ⟨⟨r q.2, (if q.1 then 1 else -1) * √(1 - r q.2 ^ 2)⟩, mem_sphere_zero_iff_norm.2 (by
      rw [Complex.norm_def, normSq_mk, Real.sqrt_eq_one]
      have := Real.mul_self_sqrt (hsq _ q.2.2).le
      split_ifs <;> nlinarith)⟩
  have him : ∀ x : ↥{x : saddleSurface g | ‖x.1.2‖ < η},
      (x.1.1.1 : ℂ).im = (if decide (0 < (x.1.1.1 : ℂ).im) then 1 else -1) *
        √(1 - r x.1.1.2 ^ 2) ∧ (x.1.1.1 : ℂ).im ≠ 0 := fun x => by
    have h1 : (x.1.1.1 : ℂ).re * (x.1.1.1 : ℂ).re + (x.1.1.1 : ℂ).im * (x.1.1.1 : ℂ).im = 1 := by
      rw [← normSq_apply, Circle.normSq_coe]
    have h2 : 1 - r x.1.1.2 ^ 2 = |(x.1.1.1 : ℂ).im| ^ 2 := by
      rw [← hre, sq_abs]; linarith
    have h3 := hsq _ (hmemball x.2)
    rw [h2] at h3 ⊢
    rw [Real.sqrt_sq (abs_nonneg _)]
    have hne : (x.1.1.1 : ℂ).im ≠ 0 := fun h => by simp [h] at h3
    refine ⟨?_, hne⟩
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h.not_gt, abs_of_neg h]
    · simp [h, abs_of_pos h]
  have hc : Continuous cOf := by
    refine Continuous.subtype_mk ?_ _
    refine (equivRealProdCLM.symm.continuous).comp (f := fun q : Bool × ball (0 : ℂ) η =>
      (r q.2, (if q.1 then (1 : ℝ) else -1) * √(1 - r q.2 ^ 2))) ?_
    have hr : Continuous fun q : Bool × ball (0 : ℂ) η => r q.2 :=
      ((continuous_const.sub ((continuous_pow 2).comp (by fun_prop))).norm.log fun q =>
        norm_ne_zero_iff.2 (hball _ q.2.2).2.2).div_const _
    exact hr.prodMk ((continuous_of_discreteTopology (f := fun b : Bool =>
      if b then (1 : ℝ) else -1)).comp continuous_fst |>.mul (continuous_const.sub (hr.pow 2)).sqrt)
  refine ⟨
    { toFun := fun x => (decide (0 < (x.1.1.1 : ℂ).im), ⟨x.1.1.2, hmemball x.2⟩)
      invFun := fun q => ⟨⟨(cOf q, (q.2 : ℂ)), ?_⟩, mem_ball_zero_iff.1 q.2.2⟩
      left_inv := fun x => ?_
      right_inv := fun q => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun x => rfl⟩
  · show ‖1 - (q.2 : ℂ) ^ 2‖ = Real.exp (g ((q.2 : ℂ) ^ 2) * r q.2)
    rw [hconst _ (hball _ q.2.2).2.1, mul_div_cancel₀ _ hg.pos.ne',
      Real.exp_log (norm_pos_iff.2 (hball _ q.2.2).2.2)]
  · refine Subtype.ext (Subtype.ext (Prod.ext (Circle.ext ?_) rfl))
    exact Complex.ext (hre x).symm (him x).1.symm
  · refine Prod.ext ?_ rfl
    have hpos := Real.sqrt_pos.2 (hsq _ q.2.2)
    show decide (0 < (if q.1 then (1 : ℝ) else -1) * √(1 - r q.2 ^ 2)) = q.1
    cases q.1 <;> simp [hpos, hpos.le]
  · exact (continuous_decide_pos (by fun_prop) fun x => (him x).2).prodMk
      (Continuous.subtype_mk (by fun_prop) _)
  · exact Continuous.subtype_mk (Continuous.subtype_mk
      (hc.prodMk (continuous_subtype_val.comp continuous_snd)) _) _

/-- **The surface between two saddles has Euler characteristic `-2`.** -/
theorem euler_saddleSurface :
    ∃ N, IsHomologyFinite (saddleSurface g) N ∧
      eulerCharacteristic (saddleSurface g) = -2 := by
  set J := Ioo (-(π / 2)) (π / 2)
  set V := {x : saddleSurface g | x.1.2 ≠ 0}
  set A := {x : saddleSurface g | -(1 - x.1.2 ^ 2) ∈ slitPlane}
  set B := {x : saddleSurface g | 0 < (1 - x.1.2 ^ 2).re ∧ ((x.1.1 : ℂ)).re ≠ 0}
  have : ContractibleSpace (Ioo (-π) π) :=
    (convex_Ioo (-π) π).contractibleSpace ⟨0, by simp [Real.pi_pos]⟩
  have : ContractibleSpace J :=
    (convex_Ioo _ _).contractibleSpace ⟨0, by simp [Real.pi_pos]⟩
  have : ContractibleSpace (Ioo (0 : ℝ) (π / 2)) :=
    (convex_Ioo _ _).contractibleSpace ⟨π / 4, by constructor <;> linarith [Real.pi_pos]⟩
  obtain ⟨eA⟩ := hg.nonempty_homeomorph_away
  obtain ⟨hC, hC0⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := Ioo (-π) π))
  obtain ⟨hA, hA2⟩ := hC.fin_prod 2
  let b2 : Bool ≃ₜ Fin 2 := finTwoEquiv.symm.toHomeomorphOfDiscrete
  let eA' := eA.trans (b2.prodCongr (Homeomorph.refl _))
  have fA : IsHomologyFinite A (1 + 2 + 2) := hA.of_homeomorph eA'.symm
  have χA : eulerCharacteristic A = 0 := by
    rw [eulerCharacteristic_eq_of_homeomorph eA', hA2, hC0, mul_zero]
  obtain ⟨eB, heB⟩ := hg.exists_homeomorph_band
  obtain ⟨hB, hB2⟩ := euler_finite_prod_contractible (Bool × Bool) (J × J)
  have fB : IsHomologyFinite B _ := hB.of_homeomorph eB.symm
  have χB : eulerCharacteristic B = 4 := by
    rw [eulerCharacteristic_eq_of_homeomorph eB, hB2]; simp
  let T := {q : (Bool × Bool) × (J × J) | (q.2.2 : ℝ) ≠ 0}
  have hAB : ∀ x : B, (x : saddleSurface g) ∈ A ↔ eB x ∈ T := fun x => by
    show _ ↔ ((eB x).2.2 : ℝ) ≠ 0
    rw [heB]
    show -(1 - (x : saddleSurface g).1.2 ^ 2) ∈ slitPlane ↔ _
    have := x.2.1
    simp only [mem_slitPlane_iff, ne_eq, arg_eq_zero_iff, neg_re, neg_im, neg_pos, neg_eq_zero,
      not_and]
    exact ⟨fun h _ => h.resolve_left (lt_asymm this), fun h => Or.inr (h this.le)⟩
  let eT : T ≃ₜ ((Bool × Bool) × Bool) × (J × Ioo (0 : ℝ) (π / 2)) :=
    { toFun := fun q => ((q.1.1, decide (0 < (q.1.2.2 : ℝ))), q.1.2.1, ⟨|(q.1.2.2 : ℝ)|,
        abs_pos.2 q.2, abs_lt.2 ⟨q.1.2.2.2.1, q.1.2.2.2.2⟩⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1, ⟨(if p.1.2 then (1 : ℝ) else -1) * p.2.2, by
        have h1 := p.2.2.2.1
        have h2 := p.2.2.2.2
        split_ifs <;> constructor <;> linarith⟩), by
        have h1 := p.2.2.2.1
        show (if p.1.2 then (1 : ℝ) else -1) * (p.2.2 : ℝ) ≠ 0
        split_ifs <;> linarith⟩
      left_inv := fun q => by
        refine Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_)))
        rcases lt_or_gt_of_ne q.2 with h | h
        · simp [h.not_gt, abs_of_neg h]
        · simp [h, abs_of_pos h]
      right_inv := fun p => by
        have h1 := p.2.2.2.1
        refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (Subtype.ext ?_))
        · show decide (0 < (if p.1.2 then (1 : ℝ) else -1) * (p.2.2 : ℝ)) = p.1.2
          cases p.1.2 <;> simp [h1, h1.le]
        · show |(if p.1.2 then (1 : ℝ) else -1) * (p.2.2 : ℝ)| = p.2.2
          cases p.1.2 <;> simp [abs_of_pos h1]
      continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_decide_pos (by fun_prop) fun q => q.2)).prodMk (by fun_prop)
      continuous_invFun := by
        refine Continuous.subtype_mk ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _))) _
        exact ((continuous_of_discreteTopology (f := fun b : Bool =>
          if b then (1 : ℝ) else -1)).comp (continuous_snd.comp continuous_fst)).mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) }
  let eAB : ↥(A ∩ B) ≃ₜ ((Bool × Bool) × Bool) × (J × Ioo (0 : ℝ) (π / 2)) :=
    (SingularHomology.subspaceHomeomorph (S := saddleSurface g) {x : B | (x : saddleSurface g) ∈ A}
      inter_subset_right fun x => ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩).symm.trans
      ((eB.subtype hAB).trans eT)
  obtain ⟨hI, hI2⟩ := euler_finite_prod_contractible ((Bool × Bool) × Bool)
    (J × Ioo (0 : ℝ) (π / 2))
  have fI : IsHomologyFinite ↥(A ∩ B) _ := hI.of_homeomorph eAB.symm
  have χI : eulerCharacteristic ↥(A ∩ B) = 8 := by
    rw [eulerCharacteristic_eq_of_homeomorph eAB, hI2]; simp
  have hAo : IsOpen A := isOpen_slitPlane.preimage (by fun_prop)
  have hBo : IsOpen B := by
    have h1 : Continuous fun x : saddleSurface g => (1 - x.1.2 ^ 2).re := by fun_prop
    have h2 : Continuous fun x : saddleSurface g => ((x.1.1 : ℂ)).re := by fun_prop
    exact (isOpen_lt (continuous_const (y := (0 : ℝ))) h1).inter
      (isOpen_ne_fun h2 (continuous_const (y := (0 : ℝ))))
  have hV : A ∪ B = V := by
    ext x
    constructor
    · rintro (h | h) h0
      · simp only [A, mem_ofPred_eq, h0] at h
        norm_num [mem_slitPlane_iff] at h
      · exact h.2 ((hg.eq_zero_or_eq x.2).1 h0)
    · intro h
      refine or_iff_not_imp_left.2 fun hA => ?_
      simp only [A, mem_ofPred_eq, mem_slitPlane_iff, neg_re, neg_im, neg_pos, not_or, not_lt,
        ne_eq, neg_eq_zero, not_not] at hA
      have hre : 0 < (1 - x.1.2 ^ 2).re := lt_of_le_of_ne hA.1 fun h0 =>
        norm_ne_zero x.2 (Complex.ext h0.symm hA.2)
      exact ⟨hre, fun hc => h ((hg.eq_zero_or_eq x.2).2 hc hre hA.2)⟩
  set N₁ := max (1 + 2 + 2) (max (Nat.card (Bool × Bool) + 1)
    (Nat.card ((Bool × Bool) × Bool) + 1))
  have hAV : A ⊆ V := hV ▸ subset_union_left
  have hBV : B ⊆ V := hV ▸ subset_union_right
  let eA₁ := SingularHomology.subspaceHomeomorph {x : V | (x : saddleSurface g) ∈ A} hAV
    fun _ => Iff.rfl
  let eB₁ := SingularHomology.subspaceHomeomorph {x : V | (x : saddleSurface g) ∈ B} hBV
    fun _ => Iff.rfl
  let eI₁ := SingularHomology.subspaceHomeomorph
    ({x : V | (x : saddleSurface g) ∈ A} ∩ {x : V | (x : saddleSurface g) ∈ B})
    (inter_subset_left.trans hAV : A ∩ B ⊆ V) fun _ => Iff.rfl
  obtain ⟨fV, χV⟩ := IsHomologyFinite.of_cover (N := N₁) {x : V | (x : saddleSurface g) ∈ A}
    {x : V | (x : saddleSurface g) ∈ B}
    (by
      have hA' : IsOpen {x : V | (x : saddleSurface g) ∈ A} := hAo.preimage continuous_subtype_val
      have hB' : IsOpen {x : V | (x : saddleSurface g) ∈ B} := hBo.preimage continuous_subtype_val
      rw [hA'.interior_eq, hB'.interior_eq]
      exact eq_univ_of_forall fun x => hV.symm.subset x.2)
    ((fA.mono (le_max_left _ _)).of_homeomorph eA₁.symm)
    ((fB.mono ((le_max_left _ _).trans (le_max_right _ _))).of_homeomorph eB₁.symm)
    ((fI.mono ((le_max_right _ _).trans (le_max_right _ _))).of_homeomorph eI₁.symm)
  rw [eulerCharacteristic_eq_of_homeomorph eA₁, eulerCharacteristic_eq_of_homeomorph eB₁,
    eulerCharacteristic_eq_of_homeomorph eI₁, χA, χB, χI] at χV
  obtain ⟨η, hη, hbranch⟩ := hg.exists_homeomorph_branch
  set U := {x : saddleSurface g | ‖x.1.2‖ < η}
  obtain ⟨eU, heU⟩ := hbranch
  have := (convex_ball (0 : ℂ) η).contractibleSpace ⟨0, mem_ball_self hη⟩
  obtain ⟨hU, hU2⟩ := euler_finite_prod_contractible Bool (ball (0 : ℂ) η)
  have fU : IsHomologyFinite U _ := hU.of_homeomorph eU.symm
  have χU : eulerCharacteristic U = 2 := by
    rw [eulerCharacteristic_eq_of_homeomorph eU, hU2]; simp
  have : ContractibleSpace (Ioo (0 : ℝ) η) :=
    (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 hη)
  obtain ⟨hP, hP0⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := Ioo (0 : ℝ) η))
  obtain ⟨hQ, hQ2⟩ := hP.fin_prod 2
  let eP : {q : Bool × ball (0 : ℂ) η | (q.2 : ℂ) ≠ 0} ≃ₜ Bool × (Circle × Ioo (0 : ℝ) η) :=
    { toFun := fun q => (q.1.1, ⟨‖(q.1.2 : ℂ)‖⁻¹ • (q.1.2 : ℂ), mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 q.2)])⟩,
        ⟨‖(q.1.2 : ℂ)‖,
        norm_pos_iff.2 q.2, mem_ball_zero_iff.1 q.1.2.2⟩)
      invFun := fun p => ⟨(p.1, ⟨(p.2.2 : ℝ) • (p.2.1 : ℂ), mem_ball_zero_iff.2 (by
          simpa [norm_smul, abs_of_pos p.2.2.2.1, Circle.norm_coe] using p.2.2.2.2)⟩),
        smul_ne_zero p.2.2.2.1.ne' (Circle.coe_ne_zero _)⟩
      left_inv := fun q => by
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        simp [norm_ne_zero_iff.2 q.2]
      right_inv := fun p => by
        have h1 := p.2.2.2.1
        refine Prod.ext rfl (Prod.ext (Circle.ext ?_) (Subtype.ext ?_))
        · simp [abs_of_pos h1, h1.ne', Circle.norm_coe]
        · simp [abs_of_pos h1, Circle.norm_coe]
      continuous_toFun := by
        have hn : Continuous fun q : {q : Bool × ball (0 : ℂ) η | (q.2 : ℂ) ≠ 0} =>
            ‖(q.1.2 : ℂ)‖ := by fun_prop
        exact (continuous_fst.comp continuous_subtype_val).prodMk
          ((((hn.inv₀ fun q => norm_ne_zero_iff.2 q.2).smul (by fun_prop)).subtype_mk _).prodMk
            (hn.subtype_mk _))
      continuous_invFun := by fun_prop }
  let eUV : ↥(U ∩ V) ≃ₜ Fin 2 × (Circle × Ioo (0 : ℝ) η) :=
    (SingularHomology.subspaceHomeomorph (S := saddleSurface g) {x : U | (x : saddleSurface g) ∈ V}
      inter_subset_left fun x => ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩).symm.trans
      ((eU.subtype (q := (· ∈ {q : Bool × ball (0 : ℂ) η | (q.2 : ℂ) ≠ 0})) fun x =>
        Iff.of_eq (congrArg (· ≠ 0) (heU x).symm)).trans
          (eP.trans (b2.prodCongr (Homeomorph.refl _))))
  have χUV : eulerCharacteristic ↥(U ∩ V) = 0 := by
    rw [eulerCharacteristic_eq_of_homeomorph eUV, hQ2, hP0, mul_zero]
  set N₂ := max (N₁ + 1) (max (Nat.card Bool + 1) (1 + 2 + 2))
  obtain ⟨hX, χX⟩ := IsHomologyFinite.of_cover (N := N₂) U V
    (by
      rw [(isOpen_lt (by fun_prop) continuous_const : IsOpen U).interior_eq,
        (isOpen_ne_fun (by fun_prop) continuous_const : IsOpen V).interior_eq]
      refine eq_univ_of_forall fun x => (em (x.1.2 = 0)).imp (fun h => ?_) id
      show ‖x.1.2‖ < η
      simpa [h] using hη)
    (fU.mono ((le_max_left _ _).trans (le_max_right _ _))) (fV.mono (le_max_left _ _))
    ((hQ.of_homeomorph eUV.symm).mono ((le_max_right _ _).trans (le_max_right _ _)))
  exact ⟨_, hX, by rw [χX, χU, χV, χUV]; norm_num⟩

end IsSaddleProfile

end Manifold3.SeifertIsotopy

end
