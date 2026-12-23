import Canon.Lemmas.Manifold3.SeifertFibred.TubeModel
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Extending a motion along the fibres over the core of a tube

A circle valued map `θ` on the open solid torus without its core moves every point along its
fibre, by `a ↦ θ a • a`.  If `θ` winds around neither the meridian nor the longitude and the
motion is injective on every fibre, then it agrees outside a given neighbourhood of the core with
a homeomorphism of the solid torus that keeps every fibre and is the identity near the core.

* `Manifold3.exists_lift_off_core`: such a `θ` has a real lift.
* `Manifold3.exists_tubeExtension`: the homeomorphism.
-/

open Set Topology Function
open scoped Real

namespace Manifold3

/-- A circle valued map on `(ℂ \ {0}) × S¹` of degree zero on the meridian and on the longitude
has a continuous real lift. -/
theorem exists_lift_off_core {θ : ℂ × Circle → Circle} (hθ : ContinuousOn θ {a | a.1 ≠ 0})
    {f g : C(Circle, Circle)} (hf : ∀ u : Circle, f u = θ ((u : ℂ), 1))
    (hg : ∀ w : Circle, g w = θ (1, w)) (hf0 : Circle.degree f = 0)
    (hg0 : Circle.degree g = 0) :
    ∃ Δ : ℂ × Circle → ℝ, ContinuousOn Δ {a | a.1 ≠ 0} ∧
      ∀ a, a.1 ≠ 0 → Circle.exp (Δ a) = θ a := by
  let T : ℝ × ℝ × ℝ → ℂ × Circle := fun x =>
    ((Real.exp x.1 : ℂ) * (Circle.exp x.2.1 : ℂ), Circle.exp x.2.2)
  have hT0 : ∀ x, (T x).1 ≠ 0 := fun x =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) (Circle.coe_ne_zero _)
  have hT : Continuous T := by fun_prop
  have hθT : Continuous fun x => θ (T x) := hθ.comp_continuous hT hT0
  obtain ⟨e, he⟩ := Circle.exp_surjective (θ (T 0))
  obtain ⟨L, ⟨-, hL'⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨_, hθT⟩ : C(ℝ × ℝ × ℝ, Circle)) (0 : ℝ × ℝ × ℝ) e he
  have hL : ∀ x, Circle.exp (L x) = θ (T x) := fun x => congrFun hL' x
  have hper : ∀ v : ℝ × ℝ × ℝ, (∀ x, T (x + v) = T x) → L v = L 0 →
      ∀ x, L (x + v) = L x := by
    intro v hv h0 x
    refine congrFun (Circle.eq_of_exp_eq (F := fun x => L (x + v)) (G := L) (by fun_prop)
      L.continuous (fun x => by rw [hL, hL, hv]) 0 (by simpa using h0)) x
  have hx : ∀ x, L (x + (0, 2 * π, 0)) = L x := by
    refine hper _ (fun x => Prod.ext ?_ (by simp [T])) ?_
    · simp only [T, Prod.fst_add, Prod.snd_add, add_zero, Circle.exp_add, Circle.exp_two_pi,
        mul_one]
    show L (0, 2 * π, 0) = L (0, 0, 0)
    have h := Circle.lift_add_two_pi (f := f) (F := fun t => L (0, t, 0)) (by fun_prop)
      (fun t => by simp [hL, hf, T]) 0
    simpa [hf0] using h
  have hy : ∀ x, L (x + (0, 0, 2 * π)) = L x := by
    refine hper _ (fun x => by simp [T, Circle.exp_add, Circle.exp_two_pi]) ?_
    show L (0, 0, 2 * π) = L (0, 0, 0)
    have h := Circle.lift_add_two_pi (f := g) (F := fun t => L (0, 0, t)) (by fun_prop)
      (fun t => by simp [hL, hg, T]) 0
    simpa [hg0] using h
  -- the lift depends only on the point of the solid torus
  have hagree : ∀ (s x x' y y' : ℝ), Circle.exp x = Circle.exp x' →
      Circle.exp y = Circle.exp y' → L (s, x, y) = L (s, x', y') := by
    intro s x x' y y' h1 h2
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h1
    obtain ⟨n, rfl⟩ := Circle.exp_eq_exp.1 h2
    have P1 : Periodic (fun t => L (s, t, y' + n * (2 * π))) (2 * π) := fun t => by
      simpa using hx (s, t, y' + n * (2 * π))
    have P2 : Periodic (fun t => L (s, x', t)) (2 * π) := fun t => by
      simpa using hy (s, x', t)
    exact (P1.int_mul m x').trans (P2.int_mul n y')
  refine ⟨fun a => L (Real.log ‖a.1‖, Complex.arg a.1, Complex.arg (a.2 : ℂ)),
    fun a ha => ContinuousAt.continuousWithinAt ?_, fun a ha => ?_⟩
  · have ha' : a.1 ≠ 0 := ha
    let X : ℂ × Circle → ℝ := fun b => Complex.arg (b.1 / a.1) + Complex.arg a.1
    let Y : ℂ × Circle → ℝ := fun b => Complex.arg ((b.2 : ℂ) / a.2) + Complex.arg (a.2 : ℂ)
    have hX : ContinuousAt X a := by
      refine ContinuousAt.add ?_ continuousAt_const
      refine ContinuousAt.comp (g := Complex.arg) (x := a) (f := fun b : ℂ × Circle => b.1 / a.1) ?_ (by fun_prop)
      exact Complex.continuousAt_arg (Or.inl (by simp [div_self ha']))
    have hY : ContinuousAt Y a := by
      refine ContinuousAt.add ?_ continuousAt_const
      refine ContinuousAt.comp (g := Complex.arg) (x := a) (f := fun b : ℂ × Circle => (b.2 : ℂ) / a.2) ?_
        ((continuous_subtype_val.comp continuous_snd).div_const _).continuousAt
      exact Complex.continuousAt_arg (Or.inl (by simp))
    have hs : ContinuousAt (fun b : ℂ × Circle => Real.log ‖b.1‖) a :=
      continuous_fst.norm.continuousAt.log (norm_ne_zero_iff.2 ha')
    refine (L.continuous.continuousAt.comp (hs.prodMk (hX.prodMk hY))).congr ?_
    filter_upwards [(isClosed_eq continuous_fst continuous_const).isOpen_compl.mem_nhds
      (show a ∈ {b : ℂ × Circle | b.1 = 0}ᶜ from ha')] with b hb
    have hb' : b.1 ≠ 0 := hb
    have key : ∀ z z₀ : ℂ, z ≠ 0 → z₀ ≠ 0 →
        Circle.exp ((z / z₀).arg + z₀.arg) = Circle.exp z.arg := fun z z₀ hz hz₀ => by
      rw [← Real.Angle.toCircle_coe, ← Real.Angle.toCircle_coe, Real.Angle.coe_add,
        Complex.arg_div_coe_angle hz hz₀, sub_add_cancel]
    exact hagree _ _ _ _ _ (key b.1 a.1 hb' ha')
      (key b.2 a.2 (Circle.coe_ne_zero _) (Circle.coe_ne_zero _))
  · rw [hL]
    congr 1
    refine Prod.ext ?_ (Circle.exp_arg _)
    simp only [T, Real.exp_log (norm_pos_iff.2 (ha : a.1 ≠ 0)), Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I _

variable {p : ℤ} {q : ℕ}

/-- The distance to the core is constant on the fibres. -/
theorem norm_fst_tubeAct (η : Circle) (a : ℂ × Circle) :
    ‖(tubeAct p q η a).1‖ = ‖a.1‖ := by
  simp only [tubeAct, norm_mul, Circle.norm_coe, one_mul]

/-- Off the core the action is free. -/
theorem tubeAct_injective (hpq : IsCoprime p q) {a : ℂ × Circle} (ha : a.1 ≠ 0) :
    Injective fun η => tubeAct p q η a := by
  intro η η' h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h1' : η ^ p = η' ^ p := Circle.coe_injective (mul_right_cancel₀ ha h1)
  have h2' : η ^ (q : ℤ) = η' ^ (q : ℤ) := by
    rw [zpow_natCast, zpow_natCast]
    exact mul_right_cancel h2
  obtain ⟨s, t, hst⟩ := hpq
  rw [← zpow_one η, ← zpow_one η', ← hst, zpow_add, zpow_add, mul_comm s, mul_comm t, zpow_mul,
    zpow_mul, zpow_mul, zpow_mul, h1', h2']

/-- A motion along the fibres of the open solid torus without its core, injective on every fibre
and of degree zero on the meridian and on the longitude, agrees for `r ≤ ‖z‖` with a
homeomorphism of the whole solid torus that keeps every fibre and is the identity for
`‖z‖ ≤ r / 2`; that homeomorphism is the motion by a continuous real angle `D`. -/
theorem exists_tubeExtension (hpq : IsCoprime p q) (hq : q ≠ 0) {θ : ℂ × Circle → Circle}
    (hθ : ContinuousOn θ {a | a.1 ≠ 0})
    (hinj : ∀ a : ℂ × Circle, a.1 ≠ 0 → Injective fun η => θ (tubeAct p q η a) * η)
    {f g : C(Circle, Circle)} (hf : ∀ u : Circle, f u = θ ((u : ℂ), 1))
    (hg : ∀ w : Circle, g w = θ (1, w)) (hf0 : Circle.degree f = 0)
    (hg0 : Circle.degree g = 0) {r : ℝ} (hr : 0 < r) :
    ∃ (Φ : ℂ × Circle ≃ₜ ℂ × Circle) (D : ℂ × Circle → ℝ), Continuous D ∧
      (∀ a, Φ a = tubeAct p q (Circle.exp (D a)) a) ∧
      (∀ a, tubeProj p q (Φ a) = tubeProj p q a) ∧
      (∀ a, r ≤ ‖a.1‖ → Φ a = tubeAct p q (θ a) a) ∧
      ∀ a, ‖a.1‖ ≤ r / 2 → Φ a = a := by
  obtain ⟨Δ, hΔ, hΔθ⟩ := exists_lift_off_core hθ hf hg hf0 hg0
  -- the cut off
  let c : ℝ → ℝ := fun t => max 0 (min 1 (2 * t / r - 1))
  have hc : Continuous c := by fun_prop
  have hc0 : ∀ t ≤ r / 2, c t = 0 := fun t ht =>
    max_eq_left ((min_le_right _ _).trans (by rw [sub_nonpos, div_le_one hr]; linarith))
  have hc1 : ∀ t, r ≤ t → c t = 1 := fun t ht => by
    have h : 2 ≤ 2 * t / r := by rw [le_div_iff₀ hr]; linarith
    simp only [c, min_eq_left (show (1 : ℝ) ≤ 2 * t / r - 1 by linarith), max_eq_right zero_le_one]
  have hcI : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let D : ℂ × Circle → ℝ := fun a => c ‖a.1‖ * Δ a
  have hD : Continuous D := by
    refine continuous_iff_continuousAt.2 fun a => ?_
    rcases eq_or_ne a.1 0 with ha | ha
    · refine continuousAt_const (y := (0 : ℝ)) |>.congr ?_
      filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds
        (show a ∈ {b : ℂ × Circle | ‖b.1‖ < r / 2} by simp [ha, hr])] with b hb
      simp [D, hc0 _ hb.le]
    · exact (hc.comp continuous_fst.norm).continuousAt.mul
        (hΔ.continuousAt ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds ha))
  let F : ℂ × Circle → ℂ × Circle := fun a => tubeAct p q (Circle.exp (D a)) a
  have hFc : Continuous F :=
    continuous_tubeAct.comp ((Circle.exp.continuous.comp hD).prodMk continuous_id)
  have hFp : ∀ a, tubeProj p q (F a) = tubeProj p q a := fun a => tubeProj_tubeAct _ _
  have hFid : ∀ a, ‖a.1‖ ≤ r / 2 → F a = a := fun a ha => by simp [F, D, hc0 _ ha, tubeAct_one]
  -- on one fibre
  let G : ℂ × Circle → ℝ → ℝ := fun a s => s + D (tubeAct p q (Circle.exp s) a)
  have hG : ∀ a, Continuous (G a) := fun a => continuous_id.add
    (hD.comp (continuous_tubeAct.comp (Circle.exp.continuous.prodMk continuous_const)))
  have hGper : ∀ a s (m : ℤ), G a (s + m * (2 * π)) = G a s + m * (2 * π) := fun a s m => by
    simp only [G, Circle.periodic_exp.int_mul m s]
    ring
  have hFG : ∀ a s, F (tubeAct p q (Circle.exp s) a) = tubeAct p q (Circle.exp (G a s)) a :=
    fun a s => by
      rw [← show Circle.exp (D (tubeAct p q (Circle.exp s) a)) * Circle.exp s =
        Circle.exp (G a s) by rw [← Circle.exp_add, add_comm], tubeAct_mul]
  have hmono : ∀ a : ℂ × Circle, a.1 ≠ 0 → StrictMono (G a) := by
    intro a ha
    have hne : ∀ η : Circle, (tubeAct p q η a).1 ≠ 0 := fun η =>
      mul_ne_zero (Circle.coe_ne_zero _) ha
    let φ : ℝ → ℝ := fun s => s + Δ (tubeAct p q (Circle.exp s) a)
    have hφc : Continuous φ := continuous_id.add (hΔ.comp_continuous
      (continuous_tubeAct.comp (Circle.exp.continuous.prodMk continuous_const)) fun s => hne _)
    have hφinj : Injective φ := by
      intro s t hst
      have h := congrArg Circle.exp hst
      simp only [φ, Circle.exp_add, hΔθ _ (hne _)] at h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj a ha (by
        simpa only [mul_comm (Circle.exp _)] using h))
      simp only [φ, hm, Circle.periodic_exp.int_mul m t] at hst
      linarith
    have hφper : φ (0 + 2 * π) = φ 0 + 2 * π := by
      simp only [φ, Circle.exp_add, Circle.exp_two_pi, mul_one]
      ring
    have hφ : StrictMono φ := by
      rcases hφc.strictMono_of_inj hφinj with h | h
      · exact h
      · exact absurd (h (show (0 : ℝ) < 0 + 2 * π by positivity))
          (by rw [hφper]; exact not_lt.2 (le_add_of_nonneg_right (by positivity)))
    intro s t hst
    have e : ∀ s, G a s = (1 - c ‖a.1‖) * s + c ‖a.1‖ * φ s := fun s => by
      simp only [G, D, φ, norm_fst_tubeAct]
      ring
    obtain ⟨h0, h1⟩ := hcI ‖a.1‖
    have hlt := hφ hst
    rw [e, e]
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    · nlinarith
  have hF1 : Injective F := by
    intro a b hab
    obtain ⟨η, rfl⟩ := (tubeProj_eq_iff hpq hq).1
      (show tubeProj p q a = tubeProj p q b by rw [← hFp a, hab, hFp])
    by_cases ha : a.1 = 0
    · have h0 : ∀ η : Circle, ‖(tubeAct p q η a).1‖ ≤ r / 2 := fun η => by
        rw [norm_fst_tubeAct, ha, norm_zero]
        positivity
      rwa [hFid _ (h0 η), hFid _ (by simpa [ha] using (half_pos hr).le)] at hab
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective η
      have h0 := hFG a 0
      rw [Circle.exp_zero, tubeAct_one] at h0
      rw [h0, hFG] at hab
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (tubeAct_injective hpq ha hab)
      have : G a s = G a (((-m : ℤ) : ℝ) * (2 * π)) := by
        have := hGper a 0 (-m)
        rw [zero_add] at this
        rw [this, hm]
        push_cast
        ring
      rw [(hmono a ha).injective this, Circle.exp_int_mul_two_pi, tubeAct_one]
  have hF2 : Surjective F := by
    intro a
    have hb : ∃ C, ∀ s, |D (tubeAct p q (Circle.exp s) a)| ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_range (hD.comp (continuous_tubeAct.comp
        (continuous_id.prodMk continuous_const)) :
        Continuous fun η : Circle => D (tubeAct p q η a))).isBounded.exists_norm_le
      exact ⟨C, fun s => hC _ (mem_range_self _)⟩
    obtain ⟨C, hC⟩ := hb
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have hlo : G a (-C) ≤ 0 := by
      have := (abs_le.1 (hC (-C))).2
      simp only [G]
      linarith
    have hhi : 0 ≤ G a C := by
      have := (abs_le.1 (hC C)).1
      simp only [G]
      linarith
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith : -C ≤ C) (hG a).continuousOn
      ⟨hlo, hhi⟩
    exact ⟨_, by rw [hFG, hs, Circle.exp_zero, tubeAct_one]⟩
  have hproper : IsProperMap F := isProperMap_of_comp_of_t2 hFc continuous_tubeProj
    (show IsProperMap (tubeProj p q ∘ F) by
      rw [show tubeProj p q ∘ F = tubeProj p q from funext hFp]
      exact isProperMap_tubeProj hq)
  refine ⟨(isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨hFc, hproper.isClosedMap, hF1, hF2⟩).homeomorph, D, hD, fun a => rfl, hFp,
    fun a ha => ?_, hFid⟩
  show tubeAct p q (Circle.exp (D a)) a = _
  simp only [D, hc1 _ ha, one_mul]
  rw [hΔθ a (norm_pos_iff.1 (hr.trans_le ha))]

end Manifold3
