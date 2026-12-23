/-
Lifted rim circles in the plane over a cusp.
-/
import Canon.Lemmas.Jordan.PeriodicLines
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.RimmedCut
import Mathlib.Analysis.Convex.Contractible
import Mathlib.NumberTheory.Real.Irrational

/-!
# Planes over cusps

A torus or an open annulus of the boundary that is injective on fundamental groups is covered by a
plane in the universal cover, with periods in the square lattice. An essential rim circle lifts
there to a line with a non-zero period, and in suitable real coordinates a given line has period
`2 π i` while the real axis projects injectively.

## Main definitions

* `Manifold3.Hyperbolisation.IsCuspPlane`: the plane.

## Main results

* `Manifold3.Hyperbolisation.IsCuspPlane.exists_line`: the lifts of rim circles.
* `Manifold3.Hyperbolisation.IsCuspPlane.exists_normalised`: coordinates for a period.
-/

noncomputable section

open Set Function Topology Filter Complex
open scoped Real

namespace Manifold3.Hyperbolisation

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W]

/-- An open embedding of the plane into what lies over `B` with periods the group `G`, a subgroup
of the square lattice. -/
structure IsCuspPlane (p : W → M) (B : Set M) (φ : C(ℂ, W)) (G : AddSubgroup ℂ) : Prop where
  injective : Injective φ
  isOpen_image : ∀ U : Set ℂ, IsOpen U → ∃ O, IsOpen O ∧ φ '' U = p ⁻¹' B ∩ O
  lattice : ∀ g ∈ G, ∃ a b : ℤ, g = (2 * π * a : ℝ) + (2 * π * b : ℝ) * I
  eq_iff : ∀ z z', p (φ z) = p (φ z') ↔ z' - z ∈ G

namespace IsCuspPlane

variable {p : W → M} {B : Set M} {φ : C(ℂ, W)} {G : AddSubgroup ℂ} (h : IsCuspPlane p B φ G)
include h

omit [TopologicalSpace M] in
/-- The plane lies over `B`. -/
theorem mem (z : ℂ) : p (φ z) ∈ B := by
  obtain ⟨O, -, hO⟩ := h.isOpen_image univ isOpen_univ
  exact (hO.le ⟨z, mem_univ z, rfl⟩).1

omit [TopologicalSpace M] in
/-- The plane is embedded. -/
theorem isEmbedding : IsEmbedding φ := by
  refine ⟨⟨le_antisymm φ.continuous.le_induced fun U hU => ?_⟩, h.injective⟩
  obtain ⟨O, hO, hOU⟩ := h.isOpen_image U hU
  refine ⟨O, hO, Subset.antisymm (fun z hz => ?_) fun z hz => (hOU.le ⟨z, hz, rfl⟩).2⟩
  obtain ⟨z', hz', he⟩ := hOU.ge ⟨h.mem z, hz⟩
  rwa [← h.injective he]

/-- **Lifted rim circles are lines with periods.** -/
theorem exists_line [T2Space M] {C : Canon.TwoSidedCut M} (hC : IsRimmedCut C B)
    (hp : IsCoveringMap p) {z : ℂ} (hz : p (φ z) ∈ C.surface)
    (hsub : connectedComponentIn (p ⁻¹' (C.surface ∩ B)) (φ z) ⊆ range φ) :
    ∃ (F : ℝ → ℂ) (v : ℂ), Continuous F ∧ v ∈ G ∧ v ≠ 0 ∧ (∀ t, F (t + 1) = F t + v) ∧
      (∀ s t, F t - F s ∈ G → ∃ n : ℤ, t = s + n) ∧
      range F = φ ⁻¹' connectedComponentIn (p ⁻¹' (C.surface ∩ B)) (φ z) := by
  obtain ⟨e, he, her, -⟩ := hC.circle (p (φ z)) ⟨hz, h.mem z⟩
  obtain ⟨Γ, hΓc, hΓe, hΓr, -⟩ := exists_lifted_circle hp he (Q := C.surface ∩ B) (w := φ z)
    ⟨hz, h.mem z⟩ her
  have hr : ∀ t, ∃ y, φ y = Γ (2 * π * t) := fun t => hsub (hΓr.le (mem_range_self _))
  choose F hF using hr
  have hFc : Continuous F := h.isEmbedding.continuous_iff.2 (by
    rw [show φ ∘ F = fun t => Γ (2 * π * t) from funext hF]
    fun_prop)
  have hpF : ∀ t, p (φ (F t)) = e (Circle.exp (2 * π * t)) := fun t => by rw [hF, hΓe]
  have hG : ∀ t, F (t + 1) - F t ∈ G := fun t => (h.eq_iff _ _).1 (by
    rw [hpF, hpF, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one])
  have hd : ∀ t, F (t + 1) - F t = F 1 - F 0 := fun t => by
    have hcount : (G : Set ℂ).Countable :=
      (Set.countable_range fun q : ℤ × ℤ => ((2 * π * q.1 : ℝ) : ℂ) + (2 * π * q.2 : ℝ) * I).mono
        fun g hg => by
          obtain ⟨a, b, rfl⟩ := h.lattice g hg
          exact ⟨(a, b), rfl⟩
    simpa using hcount.isTotallyDisconnected (range fun t => F (t + 1) - F t)
      (by rintro _ ⟨u, rfl⟩; exact hG u) (isPreconnected_range (by fun_prop))
      (mem_range_self t) (mem_range_self 0)
  refine ⟨F, F 1 - F 0, hFc, by simpa using hG 0, fun h0 => ?_,
    fun t => eq_add_of_sub_eq' (hd t), fun s t hst => ?_, ?_⟩
  · -- otherwise the circle lifts to the plane and is null
    have hper : Periodic F 1 := fun t => eq_of_sub_eq_zero ((hd t).trans h0)
    let L : C(Circle, ℂ) := ⟨hper.lift ∘ (AddCircle.homeomorphCircle one_ne_zero).symm,
      (continuous_quot_lift _ hFc).comp (Homeomorph.continuous _)⟩
    let π' : C(ℂ, B) := ⟨fun y => ⟨p (φ y), h.mem y⟩,
      (hp.continuous.comp φ.continuous).subtype_mk _⟩
    let e' : C(Circle, B) := ⟨fun u => ⟨e u, (connectedComponentIn_subset _ _
      (her.le (mem_range_self u))).2⟩, e.continuous.subtype_mk _⟩
    have heq : π'.comp L = e' := ContinuousMap.ext fun u => by
      obtain ⟨x, rfl⟩ := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).surjective u
      induction x using QuotientAddGroup.induction_on with
      | _ t =>
        refine Subtype.ext ?_
        show p (φ (hper.lift ((AddCircle.homeomorphCircle one_ne_zero).symm _))) = e _
        rw [Homeomorph.symm_apply_apply, Periodic.lift_coe, hpF, AddCircle.homeomorphCircle_apply,
          AddCircle.toCircle_apply_mk, div_one]
    refine hC.essential e' (he.codRestrict B _)
      (fun u => (connectedComponentIn_subset _ _ (her.le (mem_range_self u))).1) ?_
    rw [← heq]
    exact ((id_nullhomotopic ℂ).comp_left L).comp_right π'
  · have := (h.eq_iff _ _).2 hst
    rw [hpF, hpF] at this
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (he.injective this)
    refine ⟨-m, ?_⟩
    have : 2 * π * s = 2 * π * (t + m) := by linear_combination hm
    have := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) this
    push_cast
    linarith
  · ext y
    rw [mem_preimage, ← hΓr]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨2 * π * t, (hF t).symm⟩
    · rintro ⟨s, hs⟩
      refine ⟨s / (2 * π), h.injective ?_⟩
      rw [hF, ← hs, mul_div_cancel₀ _ (by positivity)]

omit [TopologicalSpace M] in
/-- Real linear coordinates in which the real axis has no period and the periods parallel to a
given one are the multiples of `2 π i`. -/
theorem exists_normalised {v : ℂ} (hv : v ∈ G) (hv0 : v ≠ 0) :
    ∃ (L : ℂ ≃L[ℝ] ℂ) (N : ℕ), 0 < N ∧ L (N * (2 * π * I)) = v ∧ L (2 * π * I) ∈ G ∧
      (∀ x : ℝ, L x ∈ G → x = 0) ∧
      ∀ r : ℝ, L (r * I) ∈ G → ∃ k : ℤ, r = k * (2 * π) := by
  classical
  obtain ⟨a, b, hab⟩ := h.lattice v hv
  -- the least fraction of the period in the group
  set T : Set ℝ := {r | 0 < r ∧ r ≤ 1 ∧ (r : ℂ) * v ∈ G}
  have hT1 : (1 : ℝ) ∈ T := ⟨one_pos, le_rfl, by simpa using hv⟩
  have hab0 : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h0
    exact hv0 (by simp [hab, h0.1, h0.2])
  have hTfin : T.Finite := by
    set m : ℤ := if a ≠ 0 then a else b
    have hm : m ≠ 0 := by
      rcases eq_or_ne a 0 with ha | ha <;> simp_all [m]
    refine ((Set.finite_Icc (-|m|) |m|).image fun j : ℤ => (j : ℝ) / m).subset ?_
    rintro r ⟨hr0, hr1, hrG⟩
    obtain ⟨c, d, hcd⟩ := h.lattice _ hrG
    rw [hab] at hcd
    have hre := congrArg Complex.re hcd
    have him := congrArg Complex.im hcd
    simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im] at hre him
    have hj : ∃ j : ℤ, r * m = j := by
      by_cases ha : a ≠ 0
      · refine ⟨c, ?_⟩
        simp only [m, if_pos ha]
        refine mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) ?_
        linear_combination hre
      · refine ⟨d, ?_⟩
        simp only [m, if_neg ha]
        refine mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) ?_
        linear_combination him
    obtain ⟨j, hj⟩ := hj
    refine ⟨j, abs_le.1 ?_, by
      show (j : ℝ) / m = r
      rw [← hj, mul_div_cancel_right₀ _ (Int.cast_ne_zero.2 hm)]⟩
    have : |(j : ℝ)| ≤ |(m : ℝ)| := by
      rw [← hj, abs_mul, abs_of_pos hr0]
      exact mul_le_of_le_one_left (abs_nonneg _) hr1
    exact_mod_cast this
  obtain ⟨r₀, ⟨hr₀, hr₀1, hr₀G⟩, hmin⟩ := hTfin.exists_minimalFor id T ⟨1, hT1⟩
  set v' := (r₀ : ℂ) * v
  have hv' : v' ≠ 0 := mul_ne_zero (by exact_mod_cast hr₀.ne') hv0
  have hpar : ∀ r : ℝ, (r : ℂ) * v ∈ G → ∃ k : ℤ, r = k * r₀ := fun r hr => by
    refine ⟨⌊r / r₀⌋, by_contra fun hne => ?_⟩
    set r' := r - ⌊r / r₀⌋ * r₀
    have h0 : 0 < r' := by
      refine (sub_nonneg.2 ?_).lt_of_ne' (sub_ne_zero.2 hne)
      exact (le_div_iff₀ hr₀).1 (Int.floor_le _)
    have h1 : r' < r₀ := by
      have := (div_lt_iff₀ hr₀).1 (Int.lt_floor_add_one (r / r₀))
      simp only [r']
      linarith
    have : r' ∈ T := ⟨h0, h1.le.trans hr₀1, by
      have := G.sub_mem hr (G.zsmul_mem hr₀G ⌊r / r₀⌋)
      convert this using 1
      simp only [r', v', zsmul_eq_mul]
      push_cast
      ring⟩
    exact not_lt.2 (hmin this h1.le) h1
  -- a direction without periods
  set u : ℂ := 1 + (Real.sqrt 2 : ℂ) * I
  have hu : ∀ x : ℝ, ∀ c d : ℤ, (x : ℂ) * u = (2 * π * c : ℝ) + (2 * π * d : ℝ) * I → x = 0 := by
    intro x c d hx
    have hre := congrArg Complex.re hx
    have him := congrArg Complex.im hx
    simp only [u, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, one_re,
      one_im] at hre him
    by_contra hx0
    have hc : c ≠ 0 := fun hc => hx0 (by subst hc; simpa using hre)
    refine irrational_sqrt_two.ne_rat ((d : ℚ) / c) ?_
    push_cast
    rw [eq_div_iff (by exact_mod_cast hc)]
    refine mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) ?_
    linear_combination him - Real.sqrt 2 * hre
  obtain ⟨c, d, hcd⟩ := h.lattice _ hr₀G
  let f : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => (z.re : ℂ) * u + ((z.im / (2 * π) : ℝ) : ℂ) * v'
      map_add' := fun z w => by simp only [add_re, add_im, add_div, ofReal_add]; ring
      map_smul' := fun r z => by
        simp only [real_smul, re_ofReal_mul, im_ofReal_mul, mul_div_assoc, ofReal_mul,
          RingHom.id_apply]
        ring }
  have hker : Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun z hz => ?_
    change (z.re : ℂ) * u + ((z.im / (2 * π) : ℝ) : ℂ) * v' = 0 at hz
    set s := z.im / (2 * π)
    have hre : z.re = 0 := by
      by_contra hre
      rcases eq_or_ne s 0 with hs | hs
      · rw [hs, ofReal_zero, zero_mul, add_zero] at hz
        exact mul_ne_zero (by exact_mod_cast hre)
          (fun hu0 => by simpa [u] using congrArg Complex.re hu0) hz
      · refine div_ne_zero (neg_ne_zero.2 hre) hs (hu (-z.re / s) c d ?_)
        rw [← hcd]
        push_cast
        rw [div_mul_eq_mul_div, div_eq_iff (ofReal_ne_zero.2 hs)]
        linear_combination -hz
    rw [hre, ofReal_zero, zero_mul, zero_add, mul_eq_zero, or_iff_left hv', ofReal_eq_zero] at hz
    exact Complex.ext hre (by simpa [s, Real.pi_ne_zero] using hz)
  let L := (LinearEquiv.ofInjectiveEndo f hker).toContinuousLinearEquiv
  have hL : ∀ z : ℂ, L z = (z.re : ℂ) * u + ((z.im / (2 * π) : ℝ) : ℂ) * v' := fun z => rfl
  obtain ⟨n, hn⟩ := hpar 1 (by simpa using hv)
  have hn0 : 0 < n := by
    by_contra! hle
    have : (n : ℝ) ≤ 0 := by exact_mod_cast hle
    nlinarith
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn0.le
  refine ⟨L, N, by exact_mod_cast hn0, ?_, ?_, fun x hx => ?_, fun r hr => ?_⟩
  · rw [hL]
    simp only [mul_re, mul_im, natCast_re, natCast_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
      I_re, I_im]
    simp only [mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add, ofReal_zero, v']
    rw [← mul_assoc, ← ofReal_mul, mul_div_assoc, div_self (by positivity), mul_one]
    have : (N : ℝ) * r₀ = 1 := by push_cast at hn; linarith
    rw [this, ofReal_one, one_mul]
  · rw [hL]
    simpa [Real.pi_ne_zero] using hr₀G
  · rw [hL] at hx
    simp only [ofReal_re, ofReal_im, zero_div, ofReal_zero, zero_mul, add_zero] at hx
    obtain ⟨c', d', he⟩ := h.lattice _ hx
    exact hu x c' d' he
  · rw [hL] at hr
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero, ofReal_zero,
      mul_im, mul_one, add_zero, zero_add, v', ← mul_assoc, ← ofReal_mul] at hr
    obtain ⟨k, hk⟩ := hpar _ hr
    refine ⟨k, ?_⟩
    have := mul_right_cancel₀ hr₀.ne' hk
    rw [← this, div_mul_cancel₀ _ (by positivity)]

end IsCuspPlane

end Manifold3.Hyperbolisation

end
