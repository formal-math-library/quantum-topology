import Canon.Other.Proofs.Lemmas.Analysis.PlaneCurveSheets.Connected
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Comparing the sheets of a plane curve over the values of a rational function

Let a real function on an irreducible plane curve have, along every arc, a derivative that depends
on the first variable, on one rational function and on their derivatives alone. Its difference
from its mean over the sheets with the same value of the rational function is then locally
constant, hence constant, hence zero, off finitely many vertical lines.

## Main results

* `Canon.PlaneCurve.exists_finset_eq_of_hasDerivAt`
-/

noncomputable section

open Polynomial Metric Filter
open scoped Topology

namespace Canon.PlaneCurve

variable {P : ℂ[X][X]}

theorem dvd_of_map_dvd_map (hP : Irreducible P) (hd : 0 < P.natDegree) {p : ℂ[X][X]}
    (h : P.map (algebraMap ℂ[X] (RatFunc ℂ)) ∣ p.map (algebraMap ℂ[X] (RatFunc ℂ))) : P ∣ p := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb₀, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) u
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hb
  have hid : C b * p = P * IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) u := by
    apply map_injective _ (RatFunc.algebraMap_injective ℂ)
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, hb, hu, mul_left_comm]
  have hdvd' : P ∣ C b * p := Dvd.intro _ hid.symm
  refine (hP.prime.dvd_or_dvd hdvd').resolve_left fun hdvd => ?_
  have := natDegree_le_of_dvd hdvd (C_ne_zero.2 (nonZeroDivisors.ne_zero hb₀))
  rw [natDegree_C] at this
  omega

/-- A rational function on an irreducible curve satisfies over the first variable a polynomial
equation with simple roots off finitely many values of that variable. -/
theorem exists_simple_equation (hP : Irreducible P) (hd : 0 < P.natDegree) (num den : ℂ[X][X])
    (hden : ¬P ∣ den) :
    ∃ (Q : ℂ[X][X]) (S : Finset ℂ),
      (∀ m y, P.evalEval m y = 0 → den.evalEval m y ≠ 0 →
        Q.evalEval m (num.evalEval m y / den.evalEval m y) = 0) ∧
      ∀ m ∉ S, ∀ z, Q.evalEval m z = 0 → Q.derivative.evalEval m z ≠ 0 := by
  set φ := algebraMap ℂ[X] (RatFunc ℂ)
  have : Fact (Irreducible (P.map φ)) := ⟨irreducible_map_ratFunc hP hd⟩
  set ψ : ℂ[X][X] →+* AdjoinRoot (P.map φ) := (AdjoinRoot.mk (P.map φ)).comp (mapRingHom φ)
  have hker : ∀ p, ψ p = 0 ↔ P ∣ p := fun p => by
    refine ⟨fun h => dvd_of_map_dvd_map hP hd (AdjoinRoot.mk_eq_zero.1 h), fun h => ?_⟩
    exact AdjoinRoot.mk_eq_zero.2 (map_dvd (mapRingHom φ) h)
  set e := ψ num / ψ den
  have : Module.Finite (RatFunc ℂ) (AdjoinRoot (P.map φ)) :=
    (AdjoinRoot.powerBasis (irreducible_map_ratFunc hP hd).ne_zero).finite
  have hint : IsIntegral (RatFunc ℂ) e := IsIntegral.of_finite _ _
  obtain ⟨b, hb₀, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) (minpoly (RatFunc ℂ) e)
  set Q := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) (minpoly (RatFunc ℂ) e)
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hb
  have hunit : IsUnit (φ b) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).2
      (nonZeroDivisors.ne_zero hb₀))
  have hsep : (Q.map φ).Separable := by
    rw [hb, Polynomial.Separable, derivative_C_mul]
    exact (isCoprime_mul_unit_left (hunit.map C) _ _).2 (minpoly.irreducible hint).separable
  obtain ⟨S, hS⟩ := exists_finset_derivative_ne_zero Q hsep
  refine ⟨Q, S, fun m y hy hy' => ?_, hS⟩
  set W : ℂ[X][X] :=
    ∑ i ∈ Finset.range (Q.natDegree + 1), C (Q.coeff i) * num ^ i * den ^ (Q.natDegree - i)
  have heval : ∀ {F : Type} [Field F] (f : ℂ[X][X] →+* F), f den ≠ 0 →
      f W = f den ^ Q.natDegree * Q.eval₂ (f.comp C) (f num / f den) := fun f hf => by
    rw [eval₂_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨k, hk⟩ := Nat.le.dest (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    rw [map_mul, map_mul, map_pow, map_pow, RingHom.comp_apply, ← hk, Nat.add_sub_cancel_left,
      div_pow, pow_add]
    field_simp
  have hW : P ∣ W := by
    rw [← hker, heval ψ (fun h => hden ((hker den).1 h))]
    have hcomp : ψ.comp C = (algebraMap (RatFunc ℂ) (AdjoinRoot (P.map φ))).comp φ :=
      RingHom.ext fun c => by simp [ψ]
    rw [hcomp, ← eval₂_map, hb, eval₂_mul,
      show eval₂ (algebraMap (RatFunc ℂ) _) (ψ num / ψ den) (minpoly (RatFunc ℂ) e) = 0 from
        minpoly.aeval _ _,
      mul_zero, mul_zero]
  have h0 := heval (evalEvalRingHom m y) hy'
  obtain ⟨c, hc⟩ := hW
  rw [hc, map_mul, show (evalEvalRingHom m y) P = 0 from hy, zero_mul] at h0
  refine Eq.trans ?_ ((mul_eq_zero.1 h0.symm).resolve_left (pow_ne_zero _ hy'))
  rw [show (evalEvalRingHom m y).comp C = evalRingHom m from RingHom.ext fun c => by simp]
  exact (congrFun (congrFun (eval₂_evalRingHom m) _) Q).symm

/-- On an irreducible curve, off finitely many vertical lines, a function whose derivative along
arcs factors through the first variable and a rational function takes equal values where these
two are equal. -/
theorem exists_finset_eq_of_hasDerivAt (hP : Irreducible P) (hd : 0 < P.natDegree)
    (num den : ℂ[X][X]) :
    ∃ S₀ : Finset ℂ, ∀ S : Finset ℂ, S₀ ⊆ S →
      ∀ (ell : ℂ × ℂ → ℂ) (V : ℂ × ℂ → ℝ) (Φ : ℂ → ℂ → ℂ → ℂ → ℝ),
      (∀ x : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → x.2 ∉ S → den.evalEval x.2 x.1 ≠ 0 ∧
        den.evalEval x.2 x.1 * ell x = num.evalEval x.2 x.1) →
      (∀ (γ : ℝ → ℂ × ℂ) (t : ℝ) (γ' : ℂ × ℂ) (l' : ℂ),
        (∀ᶠ s in 𝓝 t, P.evalEval (γ s).2 (γ s).1 = 0 ∧ (γ s).2 ∉ S) → HasDerivAt γ γ' t →
        HasDerivAt (ell ∘ γ) l' t →
        HasDerivAt (V ∘ γ) (Φ (γ t).2 (ell (γ t)) γ'.2 l') t) →
      ∀ x y : ℂ × ℂ, P.evalEval x.2 x.1 = 0 → P.evalEval y.2 y.1 = 0 → x.2 ∉ S → x.2 = y.2 →
        ell x = ell y → V x = V y := by
  classical
  by_cases hden : P ∣ den
  · refine ⟨∅, fun S _ ell V Φ hell _ x y hx _ hxS _ _ => absurd ?_ (hell x hx hxS).1⟩
    exact eq_zero_of_zero_dvd (hx ▸ evalEval_dvd x.2 x.1 hden)
  obtain ⟨Q, S₁, hQ₀, hQ₁⟩ := exists_simple_equation hP hd num den hden
  obtain ⟨S₂, hreg₂⟩ := exists_finset_regular hP hd
  refine ⟨S₁ ∪ S₂, fun S hS ell V Φ hell hV => ?_⟩
  have hreg : ∀ m ∉ S, P.leadingCoeff.eval m ≠ 0 ∧
      ∀ y, P.evalEval m y = 0 → P.derivative.evalEval m y ≠ 0 :=
    fun m hm => hreg₂ m fun h => hm (hS (Finset.mem_union_right _ h))
  set sheet := fun x : ℂ × ℂ =>
    ((P.map (evalRingHom x.2)).roots.toFinset).filter fun θ => ell (θ, x.2) = ell x
  set g := fun x : ℂ × ℂ => V x - (∑ θ ∈ sheet x, V (θ, x.2)) / (sheet x).card with hg
  set s : Set (ℂ × ℂ) := {x | P.evalEval x.2 x.1 = 0 ∧ x.2 ∉ S}
  have hlocal : IsLocallyConstant fun x : s => g x := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun ⟨⟨θ₀, m₀⟩, hx₀, hm₀⟩ => ?_
    obtain ⟨φ, r, hr, hφ, hall⟩ := exists_sheets (hreg m₀ hm₀).1 (hreg m₀ hm₀).2
    set R₀ := (P.map (evalRingHom m₀)).roots
    have hne := map_evalRingHom_ne_zero (hreg m₀ hm₀).1
    have hθ₀ : θ₀ ∈ R₀ := (mem_roots hne).2 (by rwa [IsRoot, ← evalEval_eq_eval_map])
    set L := fun θ m => num.evalEval m (φ θ m) / den.evalEval m (φ θ m) with hL
    set T := R₀.toFinset.filter fun θ => ell (θ, m₀) = ell (θ₀, m₀)
    have hcurve : ∀ θ ∈ R₀, ∀ m ∈ ball m₀ r, P.evalEval m (φ θ m) = 0 := fun θ hθ m hm => by
      rw [evalEval_eq_eval_map]
      refine (mem_roots (map_evalRingHom_ne_zero (hall m hm).1)).1 ?_
      rw [(hall m hm).2.1]
      exact Multiset.mem_map_of_mem _ hθ
    have hellL : ∀ θ ∈ R₀, ∀ m ∈ ball m₀ r, m ∉ S →
        ell (φ θ m, m) = L θ m ∧ den.evalEval m (φ θ m) ≠ 0 := fun θ hθ m hm hmS => by
      obtain ⟨h₁, h₂⟩ := hell (φ θ m, m) (hcurve θ hθ m hm) hmS
      exact ⟨(eq_div_iff h₁).2 (by rw [mul_comm]; exact h₂), h₁⟩
    have hLd : ∀ θ ∈ R₀, ∀ m ∈ ball m₀ r, m ∉ S → DifferentiableAt ℂ (L θ) m :=
      fun θ hθ m hm hmS => by
        have hp : DifferentiableAt ℂ (fun m => (m, φ θ m)) m := differentiableAt_id.prodMk
          ((hφ θ hθ).2.differentiableAt (isOpen_ball.mem_nhds hm))
        have hp' : ∀ p : ℂ[X][X], DifferentiableAt ℂ (fun m => p.evalEval m (φ θ m)) m := fun p =>
          ((contDiff_evalEval (n := 1) p).differentiable one_ne_zero).differentiableAt.comp m hp
        exact (hp' num).fun_div (hp' den) (hellL θ hθ m hm hmS).2
    have hnear : ∀ᶠ m in 𝓝 m₀, m ∈ ball m₀ r ∧ m ∉ S :=
      (show ∀ᶠ m in 𝓝 m₀, m ∈ ball m₀ r from ball_mem_nhds m₀ hr).and
        (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hm₀)
    have hT : ∀ θ ∈ R₀.toFinset, ∀ᶠ m in 𝓝 m₀, (L θ m = L θ₀ m ↔ θ ∈ T) := by
      intro θ hθ
      have hθ' := Multiset.mem_toFinset.1 hθ
      have h₀ := hellL θ₀ hθ₀ m₀ (mem_ball_self hr) hm₀
      have h₁ := hellL θ hθ' m₀ (mem_ball_self hr) hm₀
      rw [(hφ θ₀ hθ₀).1] at h₀
      rw [(hφ θ hθ').1] at h₁
      have hc := (hLd θ hθ' m₀ (mem_ball_self hr) hm₀).continuousAt
      have hc₀ := (hLd θ₀ hθ₀ m₀ (mem_ball_self hr) hm₀).continuousAt
      by_cases h : θ ∈ T
      · have heq : L θ m₀ = L θ₀ m₀ := by
          rw [← h₁.1, ← h₀.1]; exact (Finset.mem_filter.1 h).2
        have hroot : ∀ θ ∈ R₀, ∀ m ∈ ball m₀ r, m ∉ S → Q.evalEval m (L θ m) = 0 :=
          fun θ hθ m hm hmS => hQ₀ m _ (hcurve θ hθ m hm) (hellL θ hθ m hm hmS).2
        have hsimple := hQ₁ m₀ (fun h => hm₀ (hS (Finset.mem_union_left _ h))) _
          (hroot θ₀ hθ₀ m₀ (mem_ball_self hr) hm₀)
        obtain ⟨ψ, -, -, hψ⟩ :=
          exists_differentiableAt_root (hroot θ₀ hθ₀ m₀ (mem_ball_self hr) hm₀) hsimple
        have t₁ : Tendsto (fun m => (m, L θ m)) (𝓝 m₀) (𝓝 (m₀, L θ₀ m₀)) :=
          heq ▸ (continuousAt_id.prodMk hc).tendsto
        filter_upwards [hnear, t₁.eventually hψ,
          (continuousAt_id.prodMk hc₀).tendsto.eventually hψ] with m hm e₁ e₂
        simp only [h, iff_true]
        exact (e₁ (hroot θ hθ' m hm.1 hm.2)).symm.trans (e₂ (hroot θ₀ hθ₀ m hm.1 hm.2))
      · have h0 : L θ m₀ - L θ₀ m₀ ≠ 0 := sub_ne_zero.2 fun he => h (Finset.mem_filter.2
          ⟨hθ, h₁.1.trans (he.trans h₀.1.symm)⟩)
        filter_upwards [(hc.sub hc₀).eventually_ne h0] with m hm
        simpa [h] using sub_ne_zero.1 hm
    obtain ⟨ε, hε, hεall⟩ :=
      eventually_nhds_iff_ball.1 (hnear.and ((eventually_all_finset _).2 hT))
    set G := fun m => V (φ θ₀ m, m) - (∑ θ ∈ T, V (φ θ m, m)) / T.card with hG
    have hgG : ∀ m ∈ ball m₀ ε, g (φ θ₀ m, m) = G m := fun m hm => by
      obtain ⟨⟨hmr, hmS⟩, hTm⟩ := hεall m hm
      have hsheet : sheet (φ θ₀ m, m) = T.image (φ · m) := by
        ext y
        simp only [sheet, Finset.mem_filter, Multiset.mem_toFinset, (hall m hmr).2.1,
          Multiset.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨⟨θ, hθ, rfl⟩, he⟩
          rw [(hellL θ hθ m hmr hmS).1, (hellL θ₀ hθ₀ m hmr hmS).1] at he
          exact ⟨θ, (hTm θ (Multiset.mem_toFinset.2 hθ)).1 he, rfl⟩
        · rintro ⟨θ, hθ, rfl⟩
          have hθ' := (Finset.mem_filter.1 hθ).1
          refine ⟨⟨θ, Multiset.mem_toFinset.1 hθ', rfl⟩, ?_⟩
          rw [(hellL θ (Multiset.mem_toFinset.1 hθ') m hmr hmS).1,
            (hellL θ₀ hθ₀ m hmr hmS).1, (hTm θ hθ').2 hθ]
      have hinj : Set.InjOn (φ · m) (T : Set ℂ) := fun a ha b hb =>
        Multiset.inj_on_of_nodup_map (hall m hmr).2.2 a
          (Multiset.mem_toFinset.1 (Finset.mem_filter.1 ha).1) b
          (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hb).1)
      simp only [hg, hG, hsheet, Finset.sum_image hinj, Finset.card_image_of_injOn hinj]
    have hconst : ∀ m ∈ ball m₀ ε, G m = G m₀ := fun m hm => by
      set p := fun u : ℝ => m₀ + (u : ℂ) * (m - m₀)
      have hpin : ∀ u ∈ Set.Icc (0 : ℝ) 1, p u ∈ ball m₀ ε := fun u hu => by
        rw [mem_ball, dist_eq_norm] at hm ⊢
        simp only [p, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hu.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hu.2) hm
      have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (G ∘ p) 0 u := fun u hu => by
        obtain ⟨⟨hmr, hmS⟩, -⟩ := hεall _ (hpin u hu)
        have hp : HasDerivAt p (m - m₀) u := by
          simpa [p] using ((hasDerivAt_id u).ofReal_comp.mul_const (m - m₀)).const_add m₀
        have hev : ∀ᶠ z in 𝓝 u, p z ∈ ball m₀ ε :=
          hp.continuousAt.eventually_mem (isOpen_ball.mem_nhds (hpin u hu))
        have hl := ((hLd θ₀ hθ₀ _ hmr hmS).hasDerivAt).comp u hp
        set D := Φ (p u) (L θ₀ (p u)) (m - m₀) (deriv (L θ₀) (p u) * (m - m₀))
        have hdv : ∀ θ ∈ T, HasDerivAt (fun z => V (φ θ (p z), p z)) D u := fun θ hθ => by
          have hθ' := (Finset.mem_filter.1 hθ).1
          have hθR := Multiset.mem_toFinset.1 hθ'
          have hγ := HasDerivAt.prodMk ((((hφ θ hθR).2.differentiableAt
            (isOpen_ball.mem_nhds hmr)).hasDerivAt).comp u hp) hp
          have heq : ∀ᶠ z in 𝓝 u, ell (φ θ (p z), p z) = L θ₀ (p z) := by
            filter_upwards [hev] with z hz
            obtain ⟨⟨hzr, hzS⟩, hTz⟩ := hεall _ hz
            rw [(hellL θ hθR _ hzr hzS).1, (hTz θ hθ').2 hθ]
          have := hV (fun z => (φ θ (p z), p z)) u _ _ (by
            filter_upwards [hev] with z hz
            exact ⟨hcurve θ hθR _ (hεall _ hz).1.1, (hεall _ hz).1.2⟩) hγ
            (hl.congr_of_eventuallyEq heq)
          rw [show ell (φ θ (p u), p u) = L θ₀ (p u) from heq.self_of_nhds] at this
          exact this
        have hθT : θ₀ ∈ T := Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hθ₀, rfl⟩
        have hcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hθT)
        have := (hdv θ₀ hθT).fun_sub
          ((HasDerivAt.fun_sum fun θ hθ => hdv θ hθ).div_const (T.card : ℝ))
        simp only [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ D hcard, sub_self] at this
        exact this
      have := constant_of_has_deriv_right_zero (a := (0 : ℝ)) (b := 1) (f := G ∘ p)
        (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hderiv u (Set.Ico_subset_Icc_self hu)).hasDerivWithinAt) 1
        ⟨zero_le_one, le_rfl⟩
      simpa [p] using this
    have huniq : ∀ᶠ x in 𝓝 (θ₀, m₀), P.evalEval x.2 x.1 = 0 → x.1 = φ θ₀ x.2 := by
      obtain ⟨ψ, -, -, hψ⟩ := exists_differentiableAt_root hx₀ ((hreg m₀ hm₀).2 _ hx₀)
      have hc : Tendsto (fun x : ℂ × ℂ => (x.2, φ θ₀ x.2)) (𝓝 (θ₀, m₀)) (𝓝 (m₀, θ₀)) := by
        have hsnd : ContinuousAt (fun x : ℂ × ℂ => x.2) (θ₀, m₀) := continuousAt_snd
        have := ((hφ θ₀ hθ₀).2.differentiableAt (ball_mem_nhds m₀ hr)).continuousAt.comp
          (f := fun x : ℂ × ℂ => x.2) (x := (θ₀, m₀)) hsnd
        simpa [ContinuousAt, (hφ θ₀ hθ₀).1] using continuousAt_snd.prodMk this
      filter_upwards [hc.eventually hψ, (continuous_swap.tendsto (θ₀, m₀)).eventually hψ,
        continuousAt_snd.eventually_mem (ball_mem_nhds m₀ hr)] with x h₁ h₂ hxr hx
      exact (h₂ hx).symm.trans (h₁ (hcurve θ₀ hθ₀ _ hxr))
    have hev : ∀ᶠ x in 𝓝 (θ₀, m₀), x ∈ s → g x = g (θ₀, m₀) := by
      filter_upwards [huniq, continuousAt_snd.eventually_mem
        (ball_mem_nhds m₀ hε)] with x hx hxε hxs
      have h0 := hgG m₀ (mem_ball_self hε)
      rw [(hφ θ₀ hθ₀).1] at h0
      rw [show x = (φ θ₀ x.2, x.2) from Prod.ext (hx hxs.1) rfl, hgG _ hxε, hconst _ hxε, h0]
    rw [nhds_subtype, eventually_comap]
    filter_upwards [hev] with x hx
    rintro ⟨y, hy⟩ rfl
    exact hx hy
  intro x y hx hy hxS hxy hell'
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_zeros hP hreg)
  have hroots : ∀ {θ}, θ ∈ sheet x → (θ, x.2) ∈ s ∧ sheet (θ, x.2) = sheet x := fun {θ} hθ => by
    simp only [sheet, Finset.mem_filter, Multiset.mem_toFinset,
      mem_roots (map_evalRingHom_ne_zero (hreg x.2 hxS).1), IsRoot, ← evalEval_eq_eval_map] at hθ ⊢
    exact ⟨⟨hθ.1, hxS⟩, Finset.filter_congr fun z _ => by rw [hθ.2]⟩
  have hall : ∀ θ ∈ sheet x, g (θ, x.2) = g x := fun θ hθ =>
    hlocal.apply_eq_of_preconnectedSpace ⟨_, (hroots hθ).1⟩ ⟨x, hx, hxS⟩
  have hxm : x.1 ∈ sheet x := by
    simp [sheet, mem_roots (map_evalRingHom_ne_zero (hreg x.2 hxS).1), IsRoot,
      ← evalEval_eq_eval_map, hx]
  have hym : y.1 ∈ sheet x := by
    refine Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2
      ((mem_roots (map_evalRingHom_ne_zero (hreg x.2 hxS).1)).2 ?_), ?_⟩
    · rw [IsRoot, ← evalEval_eq_eval_map, hxy]; exact hy
    · rw [hxy]; exact hell'.symm
  have hcard : ((sheet x).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hxm)
  have hzero : g x = 0 := by
    have hsum : ∑ θ ∈ sheet x, g (θ, x.2) = 0 := by
      rw [Finset.sum_congr rfl fun θ hθ => show g (θ, x.2) =
        V (θ, x.2) - (∑ z ∈ sheet x, V (z, x.2)) / (sheet x).card by
          simp only [hg, (hroots hθ).2]]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard, sub_self]
    rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul] at hsum
    exact (mul_eq_zero.1 hsum).resolve_left hcard
  have hy' : g (y.1, x.2) = 0 := (hall _ hym).trans hzero
  simp only [hg, (hroots hym).2, sub_eq_zero] at hy' hzero
  rw [hzero, ← hy', hxy]

end Canon.PlaneCurve

end
