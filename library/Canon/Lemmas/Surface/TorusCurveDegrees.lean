/-
Intersection numbers of closed curves on the torus and their degrees.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Links3.Bordism.CircleLoop
import Canon.Lemmas.Manifold.IntersectionTransport
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.FurtherNotions.TorusCurves
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Walker.Exchange.TwoFamilies

/-!
# Intersection numbers of closed curves on the torus

A closed curve of the torus `S¹ × S¹` has two degrees, those of its two components.  Two
transverse smooth closed curves with the degrees `a`, `b` and `c`, `d` have the intersection number
`ad - bc`: the curves are homotopic to straight ones, which are transverse if this number is not
zero and can be made disjoint otherwise.

## Main results

* `Surface.exists_eq_zpow_mul_exp`, `Surface.exists_contMDiff_eq_zpow_mul_exp`: a self-map of the
  circle of degree `d` is the product of the `d`-th power with the exponential of a real function,
  which is smooth if the map is.
* `Surface.intersectionNumber_torus`: the intersection number in terms of the degrees.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace Surface

/-- A self-map of the circle of degree `d` is the product of the `d`-th power with the exponential
of a real function. -/
theorem exists_eq_zpow_mul_exp (f : C(Circle, Circle)) :
    ∃ k : C(Circle, ℝ), ∀ z, f z = z ^ Circle.degree f * Circle.exp (k z) := by
  have h0 := Circle.degree_zpow_mul_zpow f (ContinuousMap.id Circle) 1 (-Circle.degree f)
  rw [Circle.degree_id, one_mul, mul_one, add_neg_cancel] at h0
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h0
  refine ⟨φ, fun z => ?_⟩
  rw [← hφ z]
  simp [mul_comm (f z)]

/-- For a smooth self-map the real function is smooth. -/
theorem exists_contMDiff_eq_zpow_mul_exp {f : Circle → Circle} (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f) :
    ∃ k : Circle → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ k ∧
      ∀ z, f z = z ^ Circle.degree ⟨f, hf.continuous⟩ * Circle.exp (k z) := by
  obtain ⟨φ, hφ⟩ := exists_eq_zpow_mul_exp ⟨f, hf.continuous⟩
  refine ⟨φ, ?_, hφ⟩
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun z => φ z / (2 * Real.pi) := by
    refine contMDiff_of_contMDiff_exp (𝓡 1) (φ.continuous.div_const _) ?_
    refine (contMDiff_circle_coe.comp (hf.mul (Torus.contMDiff_circle_zpow
      (-Circle.degree ⟨f, hf.continuous⟩)))).congr fun z => ?_
    have h : f z * z ^ (-Circle.degree ⟨f, hf.continuous⟩) = Circle.exp (φ z) := by
      rw [show f z = _ from hφ z, mul_comm, zpow_neg, inv_mul_cancel_left]
    change _ = ((f z * z ^ (-Circle.degree ⟨f, hf.continuous⟩) : Circle) : ℂ)
    rw [h, Circle.coe_exp]
    congr 1
    push_cast
    field_simp
  refine ((contDiff_id.mul contDiff_const).contMDiff.comp hs
    (g := fun x : ℝ => x * (2 * Real.pi))).congr fun z => ?_
  change φ z = φ z / (2 * Real.pi) * (2 * Real.pi)
  field_simp

/-- The straight closed curves of the torus in the directions `(a, b)` and `(c, d)` are transverse,
with the intersection number `ad - bc`, if this number is not zero. -/
theorem transverse_and_intersectionNumber_zpow {a b c d : ℤ} (h : a * d - b * c ≠ 0) :
    Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z ^ a, z ^ b))
        (fun z : Circle => (z ^ c, z ^ d)) ∧
      intersectionNumber circleOrientation circleOrientation torusOrientation
        (fun z : Circle => (z ^ a, z ^ b)) (fun z : Circle => (z ^ c, z ^ d)) =
          a * d - b * c := by
  obtain ⟨κ, hκ⟩ := FurtherProofs.InstantonKnot.exists_diffeomorph_circle
  have hM : (!![a, c; b, d]).det = a * d - b * c := by
    rw [Matrix.det_fin_two_of]
    ring
  have key : ∀ m n : ℤ, FlatTorus.circleProd ∘ FurtherNotions.TorusCurves.curve ![m, n] =
      (fun z : Circle => (z ^ m, z ^ n)) ∘ κ := fun m n => funext fun q => by
    refine Prod.ext ?_ ?_
    · change AddCircle.toCircle (m • q 0) = κ q ^ m
      rw [hκ, AddCircle.toCircle_zsmul]
      rfl
    · change AddCircle.toCircle (n • q 0) = κ q ^ n
      rw [hκ, AddCircle.toCircle_zsmul]
      rfl
  have h1 := FurtherNotions.TorusCurves.transverse_and_intersectionNumber_curve _ (hM.trans_ne h)
  have e1 : (fun i => !![a, c; b, d] i 0) = ![a, b] := by
    ext i
    fin_cases i <;> rfl
  have e2 : (fun i => !![a, c; b, d] i 1) = ![c, d] := by
    ext i
    fin_cases i <;> rfl
  rw [e1, e2, hM] at h1
  have pκ := Published3.Links.CircleFamily.preserves_flatTorus κ hκ
  exact ⟨(transverse_iff_of_diffeomorph (key a b) (key c d)).1 h1.1,
    (intersectionNumber_eq_of_diffeomorph (key a b) (key c d) pκ pκ
      FlatTorus.preserves_circleProd).symm.trans h1.2⟩

/-- Two powers of points of the circle differ for suitable points, unless both exponents are
zero. -/
theorem exists_exp_zpow_ne {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) :
    ∃ s t : ℝ, Circle.exp s ^ p ≠ Circle.exp t ^ q := by
  have hπ : Circle.exp Real.pi ≠ 1 := fun hc => by
    have := congrArg (fun z : Circle => (z : ℂ)) hc
    norm_num [Circle.coe_exp] at this
  have key : ∀ n : ℤ, n ≠ 0 → Circle.exp (Real.pi / n) ^ n = Circle.exp Real.pi := fun n hn => by
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hn)]
  rcases h with h | h
  · exact ⟨Real.pi / p, 0, by rwa [key p h, Circle.exp_zero, one_zpow]⟩
  · exact ⟨0, Real.pi / q, by rw [key q h, Circle.exp_zero, one_zpow]; exact hπ.symm⟩

/-- Two straight closed curves of the torus whose directions are proportional become disjoint by a
translation of the first. -/
theorem exists_translate_disjoint {a b c d : ℤ} (h : a * d - b * c = 0) :
    ∃ s t : ℝ, ∀ z w : Circle,
      (z ^ a * Circle.exp s, z ^ b * Circle.exp t) ≠ (w ^ c, w ^ d) := by
  have had : a * d = b * c := sub_eq_zero.1 h
  by_cases hcd : d ≠ 0 ∨ c ≠ 0
  · obtain ⟨s, t, hst⟩ := exists_exp_zpow_ne hcd
    refine ⟨s, t, fun z w he => hst ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    have h3 := congrArg (· ^ d) h1
    have h4 := congrArg (· ^ c) h2
    simp only [mul_zpow, ← zpow_mul] at h3 h4
    rw [had, mul_comm c d] at h3
    exact mul_left_cancel (h3.trans h4.symm)
  · push Not at hcd
    obtain ⟨rfl, rfl⟩ := hcd
    by_cases hab : b ≠ 0 ∨ a ≠ 0
    · obtain ⟨s, t, hst⟩ := exists_exp_zpow_ne hab
      refine ⟨s, t, fun z w he => hst ?_⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      have h3 := congrArg (· ^ b) h1
      have h4 := congrArg (· ^ a) h2
      simp only [mul_zpow, ← zpow_mul, zpow_zero, one_zpow] at h3 h4
      rw [mul_comm a b] at h3
      exact mul_left_cancel (h3.trans h4.symm)
    · push Not at hab
      obtain ⟨rfl, rfl⟩ := hab
      obtain ⟨s, t, hst⟩ := exists_exp_zpow_ne (p := 1) (q := 0) (Or.inl one_ne_zero)
      refine ⟨s, t, fun z w he => hst ?_⟩
      simpa using congrArg Prod.fst he

/-- **The intersection number of two closed curves of the torus.**  Two transverse smooth closed
curves of the torus with the degrees `a`, `b` and `c`, `d` have the intersection number
`ad - bc`. -/
theorem intersectionNumber_torus {f g : Circle → Circle × Circle}
    (hf : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ f) (hg : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ g)
    (hfg : Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) f g) :
    intersectionNumber circleOrientation circleOrientation torusOrientation f g =
      Circle.degree ⟨fun z => (f z).1, hf.continuous.fst⟩ *
          Circle.degree ⟨fun z => (g z).2, hg.continuous.snd⟩ -
        Circle.degree ⟨fun z => (f z).2, hf.continuous.snd⟩ *
          Circle.degree ⟨fun z => (g z).1, hg.continuous.fst⟩ := by
  obtain ⟨k₁, hk₁, e₁⟩ := exists_contMDiff_eq_zpow_mul_exp (contMDiff_fst.comp hf)
  obtain ⟨k₂, hk₂, e₂⟩ := exists_contMDiff_eq_zpow_mul_exp (contMDiff_snd.comp hf)
  obtain ⟨l₁, hl₁, e₃⟩ := exists_contMDiff_eq_zpow_mul_exp (contMDiff_fst.comp hg)
  obtain ⟨l₂, hl₂, e₄⟩ := exists_contMDiff_eq_zpow_mul_exp (contMDiff_snd.comp hg)
  change ∀ z, (f z).1 = z ^ Circle.degree ⟨fun z => (f z).1, hf.continuous.fst⟩ * _ at e₁
  change ∀ z, (f z).2 = z ^ Circle.degree ⟨fun z => (f z).2, hf.continuous.snd⟩ * _ at e₂
  change ∀ z, (g z).1 = z ^ Circle.degree ⟨fun z => (g z).1, hg.continuous.fst⟩ * _ at e₃
  change ∀ z, (g z).2 = z ^ Circle.degree ⟨fun z => (g z).2, hg.continuous.snd⟩ * _ at e₄
  generalize Circle.degree ⟨fun z => (f z).1, hf.continuous.fst⟩ = a at e₁ ⊢
  generalize Circle.degree ⟨fun z => (f z).2, hf.continuous.snd⟩ = b at e₂ ⊢
  generalize Circle.degree ⟨fun z => (g z).1, hg.continuous.fst⟩ = c at e₃ ⊢
  generalize Circle.degree ⟨fun z => (g z).2, hg.continuous.snd⟩ = d at e₄ ⊢
  -- the homotopies to straight curves
  have hsm : ∀ (n : ℤ) (k : Circle → ℝ) (s : ℝ), ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ k →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ fun p : ℝ × Circle =>
        p.2 ^ n * Circle.exp ((1 - p.1) * k p.2 + p.1 * s) := fun n k s hk => by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * q.2 + q.1 * s := by fun_prop
    exact ((Torus.contMDiff_circle_zpow n).comp contMDiff_snd).mul
      (contMDiff_circleExp.comp (h1.contMDiff.comp
        (contMDiff_fst.prodMk_space (hk.comp contMDiff_snd))))
  have key : ∀ s t : ℝ, Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1))
      (fun z : Circle => (z ^ a * Circle.exp s, z ^ b * Circle.exp t))
      (fun z : Circle => (z ^ c, z ^ d)) →
      intersectionNumber circleOrientation circleOrientation torusOrientation f g =
        intersectionNumber circleOrientation circleOrientation torusOrientation
          (fun z : Circle => (z ^ a * Circle.exp s, z ^ b * Circle.exp t))
          (fun z : Circle => (z ^ c, z ^ d)) := fun s t hst => by
    have f0 : (fun z : Circle => (z ^ a * Circle.exp ((1 - (0 : ℝ)) * k₁ z + 0 * s),
        z ^ b * Circle.exp ((1 - (0 : ℝ)) * k₂ z + 0 * t))) = f := funext fun z => by
      simp [← e₁, ← e₂]
    have g0 : (fun z : Circle => (z ^ c * Circle.exp ((1 - (0 : ℝ)) * l₁ z + 0 * 0),
        z ^ d * Circle.exp ((1 - (0 : ℝ)) * l₂ z + 0 * 0))) = g := funext fun z => by
      simp [← e₃, ← e₄]
    have f1 : (fun z : Circle => (z ^ a * Circle.exp ((1 - (1 : ℝ)) * k₁ z + 1 * s),
        z ^ b * Circle.exp ((1 - (1 : ℝ)) * k₂ z + 1 * t))) =
        fun z => (z ^ a * Circle.exp s, z ^ b * Circle.exp t) := funext fun z => by simp
    have g1 : (fun z : Circle => (z ^ c * Circle.exp ((1 - (1 : ℝ)) * l₁ z + 1 * 0),
        z ^ d * Circle.exp ((1 - (1 : ℝ)) * l₂ z + 1 * 0))) = fun z => (z ^ c, z ^ d) :=
      funext fun z => by simp
    have := ComparisonTheorems.Walker.intersectionNumber_eq_of_homotopies (oA := circleOrientation)
      (oB := circleOrientation) (oN := torusOrientation) (by simp)
      ((hsm a k₁ s hk₁).prodMk (hsm b k₂ t hk₂)) ((hsm c l₁ 0 hl₁).prodMk (hsm d l₂ 0 hl₂))
      isCompact_univ (fun _ _ _ _ _ => Set.mem_univ _) (by rwa [f0, g0]) (by rwa [f1, g1])
    rwa [f0, g0, f1, g1] at this
  by_cases h : a * d - b * c = 0
  · obtain ⟨s, t, hst⟩ := exists_translate_disjoint h
    rw [key s t fun z w he => absurd he (hst z w), h]
    exact intersectionNumber_eq_zero_of_forall_ne _ _ _ hst
  · obtain ⟨h1, h2⟩ := transverse_and_intersectionNumber_zpow h
    have := key 0 0 (by simpa using h1)
    simpa [h2] using this

end Surface
