import Canon.Other.Proofs.Lemmas.Knot.GaussIntegral
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Patterns in thin coordinates about a knot

A frame map is a smooth periodic map `ℝ × ℂ → ℝ³` that is injective up to periods on the axis and
preserves orientation there. A pattern is a periodic motion `w` in the plane with `w (t + k / q)`
different from `w t` unless `q` divides `k`. For small `ε` the curve `t ↦ G (q t, ε w t)` is a
knot, and along smooth families of frame maps and patterns these knots are isotopic, with one
bound on `ε` for the whole family.

## Main definitions

* `Canon.IsFrameMap`: frame maps.
* `Canon.IsSeparatedPattern`: patterns.
* `Canon.IsPatternLink`: the knot of a pattern in a frame map.
* `Canon.IsPatternModel`: the knot type of thin copies of a pattern in a frame map.

## Main results

* `Canon.eventually_exists_isPatternLink`: thin patterns are knots.
* `Canon.eventually_isIsotopic_patternLink`: families give isotopic knots.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff
open Canon.GaussIntegral

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Smooth periodic coordinates near a knot: injective up to periods on the axis and orientation
preserving there. -/
structure IsFrameMap (G : ℝ → ℂ → E) : Prop where
  contDiff : ContDiff ℝ ∞ (uncurry G)
  periodic : ∀ x w, G (x + 1) w = G x w
  injective_axis : ∀ x x', G x 0 = G x' 0 → ∃ k : ℤ, x' = x + k
  triple_pos : ∀ x, 0 < triple (fderiv ℝ (uncurry G) (x, 0) (1, 0))
    (fderiv ℝ (uncurry G) (x, 0) (0, 1)) (fderiv ℝ (uncurry G) (x, 0) (0, Complex.I))

/-- A periodic motion in the plane whose translates by multiples of `1 / q` that are not periods
keep apart from it. -/
structure IsSeparatedPattern (q : ℕ) (w : ℝ → ℂ) : Prop where
  periodic : Function.Periodic w 1
  apart : ∀ t (k : ℤ), w (t + k / q) = w t → (q : ℤ) ∣ k

/-- A link of one component that runs along the pattern `w` of radius `ε` in the coordinates `G`,
`q` times along the axis. -/
def IsPatternLink (G : ℝ → ℂ → E) (q : ℕ) (w : ℝ → ℂ) (ε : ℝ) (L : Link) : Prop :=
  ∃ e : Fin 1 ≃ Fin L.numComponents, L.curve (e 0) = fun t => G (q * t) (ε • w t)

namespace IsSeparatedPattern

variable {q : ℕ} {w : ℝ → ℂ}

/-- A pattern that passes through each point once in a period is separated. -/
theorem of_injective (hw : Function.Periodic w 1)
    (h : ∀ t t', w t = w t' → ∃ k : ℤ, t' = t + k) (hq : 0 < q) : IsSeparatedPattern q w := by
  refine ⟨hw, fun t k e => ?_⟩
  obtain ⟨c, hc⟩ := h t _ e.symm
  exact ⟨c, by exact_mod_cast (by field_simp at hc; linarith : (k : ℝ) = q * c)⟩

/-- A separated pattern followed `p` times is separated when `p` is prime to `q`. -/
theorem comp_mul (hw : IsSeparatedPattern q w) {p : ℕ} (hp : Nat.Coprime p q) :
    IsSeparatedPattern q fun t => w (p * t) := by
  refine ⟨fun t => by simpa [mul_add] using hw.periodic.nat_mul p ((p : ℝ) * t), fun t k e => ?_⟩
  refine (Nat.Coprime.symm hp).isCoprime.dvd_of_dvd_mul_left (hw.apart ((p : ℝ) * t) _ ?_)
  rw [← e]
  push_cast
  ring_nf

/-- A pattern may be started at another time. -/
theorem comp_add (hw : IsSeparatedPattern q w) (c : ℝ) :
    IsSeparatedPattern q fun t => w (t + c) :=
  ⟨fun t => by rw [add_right_comm, hw.periodic], fun t k e => hw.apart (t + c) k (by rw [← e]; ring_nf)⟩

/-- A pattern may be moved in the plane. -/
theorem add_const (hw : IsSeparatedPattern q w) (c : ℂ) :
    IsSeparatedPattern q fun t => w t + c :=
  ⟨fun t => by rw [hw.periodic t], fun t k e => hw.apart t k (add_right_cancel e)⟩

end IsSeparatedPattern

/-- Uniform motion round the circle, `p` turns in a unit of time. -/
def circlePattern (p : ℤ) (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * (p * t) * Complex.I)

lemma contDiff_circlePattern (p : ℤ) : ContDiff ℝ ∞ (circlePattern p) :=
  Complex.contDiff_exp.comp ((contDiff_const.mul (contDiff_const.mul
    Complex.ofRealCLM.contDiff)).mul contDiff_const)

/-- Uniform motion a number of turns prime to `q` is separated. -/
theorem isSeparatedPattern_circlePattern {q : ℕ} (hq : 0 < q) {p : ℤ} (hp : IsCoprime p q) :
    IsSeparatedPattern q (circlePattern p) := by
  refine ⟨fun t => ?_, fun t k e => ?_⟩
  · simp only [circlePattern]
    rw [show 2 * (Real.pi : ℂ) * ((p : ℂ) * ((t + 1 : ℝ) : ℂ)) * Complex.I =
      2 * Real.pi * ((p : ℂ) * t) * Complex.I + p * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have hm' := congrArg Complex.im hm
    simp at hm'
    have h0 : (2 * Real.pi) * ((p : ℝ) * (k / q) - m) = 0 := by linear_combination hm'
    have h1 := (mul_eq_zero.1 h0).resolve_left (by positivity)
    field_simp at h1
    have h2 : (p : ℝ) * k = q * m := by linarith
    exact hp.symm.dvd_of_dvd_mul_left ⟨m, by exact_mod_cast h2⟩

/-- Thin copies of the pattern `w` in the coordinates `G` are links isotopic to `M`. -/
def IsPatternModel (G : ℝ → ℂ → E) (q : ℕ) (w : ℝ → ℂ) (M : Link) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ L, IsPatternLink G q w ε L → L.IsIsotopic M

/-- A linear map whose values on the three units have non-zero triple product is injective. -/
lemma injective_of_triple_ne_zero (D : ℝ × ℂ →L[ℝ] E)
    (h : triple (D (1, 0)) (D (0, 1)) (D (0, Complex.I)) ≠ 0) : Injective D := by
  refine (injective_iff_map_eq_zero D).2 fun ⟨a, b⟩ hab => ?_
  have hv : D (a, b) = a • D (1, 0) + b.re • D (0, 1) + b.im • D (0, Complex.I) := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;> simp
  rw [hv] at hab
  have e : ∀ i, a * D (1, 0) i + b.re * D (0, 1) i + b.im * D (0, Complex.I) i = 0 := fun i => by
    simpa using congrArg (fun x : E => x i) hab
  rw [triple_def] at h
  set A := D (1, 0)
  set B := D (0, 1)
  set C := D (0, Complex.I)
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right h)
    (Complex.ext ((mul_eq_zero.1 ?_).resolve_right h) ((mul_eq_zero.1 ?_).resolve_right h))
  · linear_combination (B 1 * C 2 - B 2 * C 1) * e 0 - (B 0 * C 2 - B 2 * C 0) * e 1 +
      (B 0 * C 1 - B 1 * C 0) * e 2
  · linear_combination (C 1 * A 2 - C 2 * A 1) * e 0 - (C 0 * A 2 - C 2 * A 0) * e 1 +
      (C 0 * A 1 - C 1 * A 0) * e 2
  · linear_combination (A 1 * B 2 - A 2 * B 1) * e 0 - (A 0 * B 2 - A 2 * B 0) * e 1 +
      (A 0 * B 1 - A 1 * B 0) * e 2

section family

variable {G : ℝ → ℝ → ℂ → E} {w : ℝ → ℝ → ℂ} {q : ℕ}
  (hG : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2)
  (hw : ContDiff ℝ ∞ fun y : ℝ × ℝ => w y.1 y.2)
  (hGf : ∀ u ∈ Icc (0 : ℝ) 1, IsFrameMap (G u))
  (hwf : ∀ u ∈ Icc (0 : ℝ) 1, IsSeparatedPattern q (w u))

include hG in
/-- The differential in the coordinates of one member of a family. -/
lemma fderiv_slice (u : ℝ) (z : ℝ × ℂ) : fderiv ℝ (uncurry (G u)) z =
    (fderiv ℝ (fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2) (u, z)).comp
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)) :=
  (((hG.differentiable (by simp)) (u, z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right u z)).fderiv

include hG hGf in
/-- Near a point of the axis of one member, the coordinates of all members are injective. -/
lemma exists_injOn_nhds {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ∃ U ∈ 𝓝 (u, x, (0 : ℂ)),
      InjOn (fun y : ℝ × ℝ × ℂ => (y.1, G y.1 y.2.1 y.2.2)) U := by
  set F := fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2
  set D : ℝ × ℝ × ℂ →L[ℝ] ℝ × E :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod (fderiv ℝ F (u, x, 0))
  have hi : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun ⟨a, z⟩ h => ?_
    obtain ⟨rfl, h⟩ : a = 0 ∧ fderiv ℝ F (u, x, 0) (a, z) = 0 := Prod.ext_iff.1 h
    have h' : fderiv ℝ (uncurry (G u)) (x, 0) z = 0 := by rw [fderiv_slice hG]; exact h
    rw [(injective_iff_map_eq_zero _).1
      (injective_of_triple_ne_zero _ ((hGf u hu).triple_pos x).ne') z h']
    rfl
  have hb : Bijective D.toLinearMap := ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hi⟩
  let e : (ℝ × ℝ × ℂ) ≃L[ℝ] ℝ × E :=
    (LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt (fun y : ℝ × ℝ × ℂ => (y.1, F y))
      (e : ℝ × ℝ × ℂ →L[ℝ] ℝ × E) (u, x, 0) :=
    (hasStrictFDerivAt_fst.prodMk (hG.contDiffAt.hasStrictFDerivAt (by simp))).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  exact ⟨_, hd.eventually_left_inverse, fun a ha b hb hab =>
    (ha : _ = a).symm.trans ((congrArg _ hab).trans hb)⟩

include hG hw hGf hwf in
/-- Thin patterns in a family pass through each point once. -/
private lemma eventually_injective (hq : 0 < q) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t', G u (q * t) (ε • w u t) = G u (q * t') (ε • w u t') →
      ∃ k : ℤ, t' = t + k := by
  have hGc := hG.continuous
  have hwc := hw.continuous
  have key : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      ε ≠ 0 → y.1 ∈ Icc (0 : ℝ) 1 →
        G y.1 (q * y.2.1) (ε • w y.1 y.2.1) = G y.1 (q * y.2.2) (ε • w y.1 y.2.2) →
          ∃ k : ℤ, y.2.2 = y.2.1 + k := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
      fun ⟨u, t, t'⟩ ⟨hu, _⟩ => ?_
    have hpt : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
        G z.2.1 (q * z.2.2.1) (z.1 • w z.2.1 z.2.2.1) := by
      have h1 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => w z.2.1 z.2.2.1 :=
        hwc.comp (continuous_snd.fst.prodMk continuous_snd.snd.fst)
      exact hGc.comp (continuous_snd.fst.prodMk
        ((continuous_const.mul continuous_snd.snd.fst).prodMk (continuous_fst.smul h1)))
    have hpt' : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
        G z.2.1 (q * z.2.2.2) (z.1 • w z.2.1 z.2.2.2) := by
      have h1 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => w z.2.1 z.2.2.2 :=
        hwc.comp (continuous_snd.fst.prodMk continuous_snd.snd.snd)
      exact hGc.comp (continuous_snd.fst.prodMk
        ((continuous_const.mul continuous_snd.snd.snd).prodMk (continuous_fst.smul h1)))
    by_cases hax : G u (q * t) 0 = G u (q * t') 0
    · obtain ⟨m, hm⟩ := (hGf u hu).injective_axis _ _ hax
      obtain ⟨U, hU, hinj⟩ := exists_injOn_nhds hG hGf hu (q * t)
      have ha : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, (q : ℝ) * z.2.2.1,
          z.1 • w z.2.1 z.2.2.1)) (𝓝 (0, u, t, t')) (𝓝 (u, q * t, 0)) := by
        refine Tendsto.prodMk_nhds (continuous_snd.fst.tendsto _) (Tendsto.prodMk_nhds
          ((continuous_const.mul continuous_snd.snd.fst).tendsto _) ?_)
        simpa [Pi.smul_def', Function.comp_def] using (continuous_fst.smul (hwc.comp
          (continuous_snd.fst.prodMk continuous_snd.snd.fst))).tendsto ((0 : ℝ), u, t, t')
      have hb : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (z.2.1, (q : ℝ) * z.2.2.2 - m,
          z.1 • w z.2.1 z.2.2.2)) (𝓝 (0, u, t, t')) (𝓝 (u, q * t, 0)) := by
        refine Tendsto.prodMk_nhds (continuous_snd.fst.tendsto _) (Tendsto.prodMk_nhds ?_ ?_)
        · have := ((continuous_const.mul continuous_snd.snd.snd).sub
            (continuous_const (y := (m : ℝ)))).tendsto ((0 : ℝ), u, t, t')
            (f := fun z => (q : ℝ) * z.2.2.2 - m)
          simpa [hm] using this
        · simpa [Pi.smul_def', Function.comp_def] using (continuous_fst.smul (hwc.comp
            (continuous_snd.fst.prodMk continuous_snd.snd.snd))).tendsto ((0 : ℝ), u, t, t')
      filter_upwards [ha.eventually hU, hb.eventually hU] with ⟨ε, v, a, b⟩ h₁ h₂ hε hv heq
      simp only at h₁ h₂ hε hv heq ⊢
      have hper : G v ((q : ℝ) * b - m) (ε • w v b) = G v (q * b) (ε • w v b) := by
        have := Function.Periodic.int_mul (f := fun x => G v x (ε • w v b))
          (fun x => (hGf v hv).periodic x _) m ((q : ℝ) * b - m)
        simpa using this.symm
      obtain ⟨-, hx, hwe⟩ : v = v ∧ (q : ℝ) * a = q * b - m ∧ ε • w v a = ε • w v b := by
        simpa [Prod.ext_iff] using hinj h₁ h₂ (Prod.ext rfl (heq.trans hper.symm))
      have hba : b = a + (m : ℝ) / q := by field_simp; linarith
      obtain ⟨c, rfl⟩ := (hwf v hv).apart a m (by rw [← hba]; exact (smul_right_injective ℂ hε hwe).symm)
      exact ⟨c, by rw [hba]; push_cast; field_simp⟩
    · have hne : G u (q * t) ((0 : ℝ) • w u t) ≠ G u (q * t') ((0 : ℝ) • w u t') := by
        simpa using hax
      filter_upwards [(isOpen_ne_fun hpt hpt').mem_nhds (x := (0, u, t, t')) hne] with z hz _ _ heq
      exact absurd heq hz
  filter_upwards [nhdsWithin_le_nhds key, self_mem_nhdsWithin] with ε hε (h0 : ε ≠ 0) u hu t t' h
  have hfr : ∀ s, G u (q * Int.fract s) (ε • w u (Int.fract s)) = G u (q * s) (ε • w u s) := by
    intro s
    have h2 : G u (q * Int.fract s) (ε • w u s) = G u (q * s) (ε • w u s) := by
      have := Function.Periodic.int_mul (f := fun x => G u x (ε • w u s))
        (fun x => (hGf u hu).periodic x _) (-((q : ℤ) * ⌊s⌋)) ((q : ℝ) * s)
      refine Eq.trans ?_ this
      beta_reduce
      congr 1
      push_cast [Int.fract]
      ring
    have h3 : w u (Int.fract s) = w u s := by
      show w u (s - ⌊s⌋) = w u s
      simpa only [mul_one] using (hwf u hu).periodic.sub_int_mul_eq (x := s) ⌊s⌋
    rw [h3, h2]
  obtain ⟨k, hk⟩ := hε (u, Int.fract t, Int.fract t')
    ⟨hu, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, Int.fract_nonneg t',
      (Int.fract_lt_one t').le⟩ h0 hu (by simpa only [hfr] using h)
  refine ⟨k + ⌊t'⌋ - ⌊t⌋, ?_⟩
  simp only [Int.fract] at hk
  push_cast
  linarith

include hG hw hGf in
/-- Thin patterns in a family have no stationary point. -/
private lemma eventually_deriv_ne_zero (hq : 0 < q) (hwp : ∀ u ∈ Icc (0 : ℝ) 1,
    Function.Periodic (w u) 1) : ∀ᶠ ε in 𝓝 (0 : ℝ),
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (fun s => G u (q * s) (ε • w u s)) t ≠ 0 := by
  have hF := hG.continuous_fderiv (by simp)
  have hwc := hw.continuous
  set D : ℝ → ℝ → ℂ → (ℝ × ℂ →L[ℝ] E) := fun u x z => fderiv ℝ (uncurry (G u)) (x, z)
  have key : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      triple (D y.1 (q * y.2) (ε • w y.1 y.2) (1, 0)) (D y.1 (q * y.2) (ε • w y.1 y.2) (0, 1))
        (D y.1 (q * y.2) (ε • w y.1 y.2) (0, Complex.I)) ≠ 0 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun ⟨u, t⟩ ⟨hu, _⟩ => ?_
    have hc : Continuous fun z : ℝ × ℝ × ℝ =>
        triple (D z.2.1 (q * z.2.2) (z.1 • w z.2.1 z.2.2) (1, 0))
          (D z.2.1 (q * z.2.2) (z.1 • w z.2.1 z.2.2) (0, 1))
          (D z.2.1 (q * z.2.2) (z.1 • w z.2.1 z.2.2) (0, Complex.I)) := by
      have hp : Continuous fun z : ℝ × ℝ × ℝ =>
          (z.2.1, (q : ℝ) * z.2.2, z.1 • w z.2.1 z.2.2) :=
        continuous_snd.fst.prodMk ((continuous_const.mul continuous_snd.snd).prodMk
          (continuous_fst.smul (hwc.comp (continuous_snd.fst.prodMk continuous_snd.snd))))
      have hD := hF.comp hp
      simp only [D, fderiv_slice hG, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, triple_def, comp_def] at hD ⊢
      fun_prop
    refine (hc.continuousAt (x := (0, u, t))).eventually_ne ?_
    simpa [D] using ((hGf u hu).triple_pos (q * t)).ne'
  filter_upwards [key] with ε hε u hu t
  have hd : ∀ s, HasDerivAt (fun s => G u (q * s) (ε • w u s))
      (D u (q * s) (ε • w u s) ((q : ℝ), ε • deriv (w u) s)) s := fun s => by
    have hws : HasDerivAt (w u) (deriv (w u) s) s :=
      (((hw.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => (u, s))).differentiable (by simp)) s).hasDerivAt
    have hGu : ContDiff ℝ ∞ (uncurry (G u)) :=
      hG.comp (contDiff_const.prodMk contDiff_id)
    exact ((hGu.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s
      ((show HasDerivAt (fun s : ℝ => (q : ℝ) * s) (q : ℝ) s by
        simpa using (hasDerivAt_id s).const_mul (q : ℝ)).prodMk (hws.const_smul ε))
  have hper : Function.Periodic (fun s => G u (q * s) (ε • w u s)) 1 := fun s => by
    simp only [hwp u hu s, mul_add, mul_one]
    simpa using Function.Periodic.nat_mul (f := fun x => G u x (ε • w u s))
      (fun x => (hGf u hu).periodic x _) q ((q : ℝ) * s)
  have hdp : Function.Periodic (deriv fun s => G u (q * s) (ε • w u s)) 1 := fun s => by
    rw [← deriv_comp_add_const (a := (1 : ℝ))]
    exact congrArg (deriv · s) (funext hper)
  obtain ⟨s, hs, e⟩ := hdp.exists_mem_Ico₀ one_pos t
  rw [e, (hd s).deriv]
  intro h0
  have := (injective_iff_map_eq_zero _).1
    (injective_of_triple_ne_zero _ (hε (u, s) ⟨hu, Ico_subset_Icc_self hs⟩)) _ h0
  exact (Nat.cast_ne_zero.2 hq.ne') (congrArg Prod.fst this)

include hG hw hGf hwf in
/-- Thin patterns of a family are knots. -/
theorem eventually_exists_isPatternLink (hq : 0 < q) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
    ∀ u ∈ Icc (0 : ℝ) 1, ∃ L, IsPatternLink (G u) q (w u) ε L := by
  filter_upwards [eventually_injective hG hw hGf hwf hq, nhdsWithin_le_nhds
    (eventually_deriv_ne_zero hG hw hGf hq fun u hu => (hwf u hu).periodic)] with ε hi hd u hu
  refine ⟨⟨1, fun _ t => G u (q * t) (ε • w u t), fun _ => ?_, fun _ t => ?_, fun _ => hd u hu,
    fun i j s t e => ⟨Subsingleton.elim i j, hi u hu s t e⟩⟩, Equiv.refl _, rfl⟩
  · exact hG.comp (contDiff_const.prodMk ((contDiff_const.mul contDiff_id).prodMk
      ((hw.comp (contDiff_const.prodMk contDiff_id)).const_smul ε)))
  · simp only [(hwf u hu).periodic t, mul_add, mul_one]
    simpa using Function.Periodic.nat_mul (f := fun x => G u x (ε • w u t))
      (fun x => (hGf u hu).periodic x _) q ((q : ℝ) * t)

include hG hw hGf hwf in
/-- The two ends of a family of thin patterns are isotopic. -/
theorem eventually_isIsotopic_patternLink (hq : 0 < q) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
    ∀ L L', IsPatternLink (G 0) q (w 0) ε L → IsPatternLink (G 1) q (w 1) ε L' →
      L.IsIsotopic L' := by
  filter_upwards [eventually_exists_isPatternLink hG hw hGf hwf hq] with ε hε L L' ⟨e, he⟩ ⟨e', he'⟩
  refine Link.isIsotopic_of_family (H := fun _ u t => G u (q * t) (ε • w u t)) (fun _ => ?_)
    (a := 0) (b := 1) (fun u hu => ?_) e (fun i => ?_) e' (fun i => ?_)
  · exact hG.comp (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).prodMk (hw.const_smul ε)))
  · rw [uIcc_of_le zero_le_one] at hu
    obtain ⟨M, f, hf⟩ := hε u hu
    exact ⟨M, f, fun i => by rw [Subsingleton.elim i 0]; exact hf⟩
  · rw [Subsingleton.elim i 0]; exact he
  · rw [Subsingleton.elim i 0]; exact he'

include hG hw hGf hwf in
/-- What thin patterns at the end of a family are isotopic to, they are at its beginning. -/
theorem IsPatternModel.of_family (hq : 0 < q) {M : Link}
    (h : IsPatternModel (G 1) q (w 1) M) : IsPatternModel (G 0) q (w 0) M := by
  filter_upwards [h, nhdsGT_le_nhdsNE 0 (eventually_exists_isPatternLink hG hw hGf hwf hq),
    nhdsGT_le_nhdsNE 0 (eventually_isIsotopic_patternLink hG hw hGf hwf hq)] with ε h₁ h₂ h₃ L hL
  obtain ⟨L', hL'⟩ := h₂ 1 (by simp)
  exact (h₃ L L' hL hL').trans (h₁ L' hL')

end family

end Canon
