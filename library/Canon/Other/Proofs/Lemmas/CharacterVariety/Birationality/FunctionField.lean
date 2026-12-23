import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.Component
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The function field of the curve of characters with a meridian eigenvalue

Along an analytic family whose meridian has the eigenvalue `exp (u / 2)` and whose traces are even
in `u`, the regular functions and the eigenvalue generate a domain, quadratic over the regular
functions of the component. It sits in a field, in which every regular function is algebraic over
the transcendental eigenvalue, and its points are the irreducible characters with an eigenvalue
of the meridian.

## Main results

* `Canon.CharacterVariety.exists_functionField`: the field.
* `Canon.CharacterVariety.exists_point_of_isIrreducible`: the points.
-/

noncomputable section

open Filter Matrix Topology Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {G : Type*} [Group G]

/-- An algebraic relation over `M + M⁻¹` gives one over `M`. -/
private theorem exists_aevalAeval_eq_zero_of_add_inv {K : Type*} [Field K] [Algebra ℂ K] {M t f : K}
    (hM : Transcendental ℂ M) (hMt : M * M - t * M + 1 = 0)
    {q : ℂ[X][X]} (hq : q ≠ 0) (h : aevalAeval t f q = 0) :
    ∃ q' : ℂ[X][X], q' ≠ 0 ∧ aevalAeval M f q' = 0 := by
  have ht : Transcendental ℂ t := fun halg => by
    obtain ⟨c, rfl⟩ := minpoly.degree_eq_one_iff.1
      (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible halg.isIntegral))
    refine hM ⟨X ^ 2 - C c * X + 1, fun h => by simpa using congrArg (coeff · 0) h, ?_⟩
    simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C]
    linear_combination hMt
  set N := (Finset.range (q.natDegree + 1)).sup fun j => (q.coeff j).natDegree
  let L : ℂ[X] → ℂ[X] := fun c =>
    ∑ i ∈ Finset.range (N + 1), C (c.coeff i) * (X ^ 2 + 1) ^ i * X ^ (N - i)
  have hMne : M ≠ 0 := fun h0 => by simp [h0] at hMt
  have hL : ∀ c : ℂ[X], c.natDegree ≤ N → aeval M (L c) = M ^ N * aeval t c := fun c hc => by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hc), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_add, map_pow, aeval_C, aeval_X, map_one,
      Algebra.smul_def, ← Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.1 hi)),
      Nat.add_sub_cancel, pow_add, show M ^ 2 + 1 = t * M by linear_combination hMt, mul_pow]
    ring
  have hdeg : ∀ j ∈ Finset.range (q.natDegree + 1), (q.coeff j).natDegree ≤ N := fun j hj =>
    Finset.le_sup (f := fun j => (q.coeff j).natDegree) hj
  refine ⟨∑ j ∈ Finset.range (q.natDegree + 1), C (L (q.coeff j)) * X ^ j, fun h0 => ?_, ?_⟩
  · have hmem := Finset.self_mem_range_succ q.natDegree
    have := congrArg (fun p : ℂ[X][X] => aeval M (p.coeff q.natDegree)) h0
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, hmem, if_true, coeff_zero,
      map_zero, hL _ (hdeg _ hmem), mul_eq_zero, pow_ne_zero N hMne, false_or] at this
    exact ht ⟨_, leadingCoeff_ne_zero.2 hq, this⟩
  · rw [map_sum]
    have hsum : aevalAeval t f q =
        ∑ j ∈ Finset.range (q.natDegree + 1), aeval t (q.coeff j) * f ^ j := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
      simp [map_sum]
    rw [Finset.sum_congr rfl fun j hj => show aevalAeval M f (C (L (q.coeff j)) * X ^ j) =
        M ^ N * (aeval t (q.coeff j) * f ^ j) by
      rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, hL _ (hdeg j hj), mul_assoc],
      ← Finset.mul_sum, ← hsum, h, mul_zero]

variable {μ : G}

/-- Every irreducible character with an eigenvalue of the meridian is a point. -/
theorem exists_point_of_isIrreducible {Q : Ideal (coordinateRing G)} {K : Type*} [Field K]
    [Algebra ℂ K] {ι : coordinateRing G →ₐ[ℂ] K} {M : K}
    (hirrQ : ∀ σ : G →* SL(2, ℂ), IsIrreducible σ → ∀ f ∈ Q, evalCharacter σ f = 0)
    (hMt : M * M - ι (regularTraceFunction _ μ) * M + 1 = 0)
    (hind : ∀ a b, ι a + M * ι b = 0 → a ∈ Q ∧ b ∈ Q)
    {σ : G →* SL(2, ℂ)} (hσ : IsIrreducible σ) {m : ℂ}
    (hm : m * m - evalCharacter σ (regularTraceFunction _ μ) * m + 1 = 0) :
    ∃ ψ : Algebra.adjoin ℂ (insert M (Set.range ι)) →ₐ[ℂ] ℂ,
      ∀ y : Algebra.adjoin ℂ (insert M (Set.range ι)),
        (∀ f, (y : K) = ι f → ψ y = evalCharacter σ f) ∧ ((y : K) = M → ψ y = m) := by
  set B := Algebra.adjoin ℂ (insert M (Set.range ι))
  have hrep : ∀ y ∈ B, ∃ a b, y = ι a + M * ι b := fun y hy => by
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨f, rfl⟩
      · exact ⟨0, 1, by simp⟩
      · exact ⟨f, 0, by simp⟩
    | algebraMap c => exact ⟨algebraMap ℂ _ c, 0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, b, rfl⟩ := hy
      obtain ⟨a', b', rfl⟩ := hz
      exact ⟨a + a', b + b', by rw [map_add, map_add]; ring⟩
    | mul y z _ _ hy hz =>
      obtain ⟨a, b, rfl⟩ := hy
      obtain ⟨a', b', rfl⟩ := hz
      refine ⟨a * a' - b * b', a * b' + b * a' + regularTraceFunction _ μ * (b * b'), ?_⟩
      simp only [map_add, map_sub, map_mul]
      linear_combination ι b * ι b' * hMt
  choose A A' hA using hrep
  have heq : ∀ (y : B) (a b), (y : K) = ι a + M * ι b →
      evalCharacter σ (A y.1 y.2) + m * evalCharacter σ (A' y.1 y.2) =
        evalCharacter σ a + m * evalCharacter σ b := by
    intro y a b h
    obtain ⟨h1, h2⟩ := hind (A y.1 y.2 - a) (A' y.1 y.2 - b) (by
      rw [map_sub, map_sub]; linear_combination h - hA y.1 y.2)
    have e1 := hirrQ σ hσ _ h1
    have e2 := hirrQ σ hσ _ h2
    rw [map_sub, sub_eq_zero] at e1 e2
    rw [e1, e2]
  let ψ₀ : B → ℂ := fun y => evalCharacter σ (A y.1 y.2) + m * evalCharacter σ (A' y.1 y.2)
  have hmul : ∀ y z : B, ψ₀ (y * z) = ψ₀ y * ψ₀ z := fun y z => by
    show _ = (_ + _) * (_ + _)
    rw [show ψ₀ (y * z) = _ from heq (y * z)
      (A y.1 y.2 * A z.1 z.2 - A' y.1 y.2 * A' z.1 z.2)
      (A y.1 y.2 * A' z.1 z.2 + A' y.1 y.2 * A z.1 z.2 +
          regularTraceFunction _ μ * (A' y.1 y.2 * A' z.1 z.2)) (by
        simp only [Subalgebra.coe_mul, map_add, map_sub, map_mul]
        linear_combination (hA y.1 y.2) * z.1 + (ι (A y.1 y.2) + M * ι (A' y.1 y.2)) * hA z.1 z.2 +
          ι (A' y.1 y.2) * ι (A' z.1 z.2) * hMt)]
    simp only [map_add, map_sub, map_mul]
    linear_combination -(evalCharacter σ (A' y.1 y.2) * evalCharacter σ (A' z.1 z.2)) * hm
  have hadd : ∀ y z : B, ψ₀ (y + z) = ψ₀ y + ψ₀ z := fun y z => by
    show _ = (_ + _) + (_ + _)
    rw [show ψ₀ (y + z) = _ from heq (y + z) (A y.1 y.2 + A z.1 z.2) (A' y.1 y.2 + A' z.1 z.2) (by
      simp only [Subalgebra.coe_add, map_add]
      linear_combination hA y.1 y.2 + hA z.1 z.2)]
    simp only [map_add]
    ring
  have hconst : ∀ c : ℂ, ψ₀ (algebraMap ℂ B c) = c := fun c => by
    rw [show ψ₀ (algebraMap ℂ B c) = _ from heq _ (algebraMap ℂ _ c) 0 (by simp)]
    simp
  refine ⟨{ toFun := ψ₀, map_one' := by simpa using hconst 1, map_mul' := hmul
            map_zero' := by simpa using hconst 0, map_add' := hadd, commutes' := hconst },
    fun y => ⟨fun f hy => ?_, fun hy => ?_⟩⟩
  · show ψ₀ y = _
    rw [show ψ₀ y = _ from heq y f 0 (by simp [hy])]
    simp
  · show ψ₀ y = _
    rw [show ψ₀ y = _ from heq y 0 1 (by simp [hy])]
    simp

/-- A function with values in a finite set cannot follow `exp (u / 2)`. -/
private theorem not_eventually_exp_mem (s : Finset ℂ) :
    ¬ ∀ᶠ u in 𝓝 (0 : ℂ), Complex.exp (u / 2) ∈ s := by
  classical
  intro h
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), Complex.exp (u / 2) = 1 := by
    have hc : Tendsto (fun u : ℂ => Complex.exp (u / 2)) (𝓝 0) (𝓝 1) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [h, hc.eventually (isOpen_compl_iff.2
      (s.erase 1).finite_toSet.isClosed |>.mem_nhds (by simp))] with u hu hu'
    by_contra hne
    exact hu' (Finset.mem_erase.2 ⟨hne, hu⟩)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have h' := congrArg (‖·‖) (hball (y := (r / 2 : ℝ)) (by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith))
  simp [Complex.norm_exp, Real.exp_eq_one_iff] at h'
  linarith

variable [Group.FG G] {U : Set ℂ} {ρ₀ : ℂ → G →* SL(2, ℂ)}

/-- The field of the component and the eigenvalue of the meridian. -/
theorem exists_functionField (hG : HasAbelianAndNonabelianComponent G) (hU : IsOpen U)
    (h0 : (0 : ℂ) ∈ U) (han : ∀ g i j, AnalyticOnNhd ℂ (fun u => (ρ₀ u g).1 i j) U)
    (hμ : ∀ u ∈ U, (ρ₀ u μ).1 = !![Complex.exp (u / 2), 1; 0, Complex.exp (-(u / 2))])
    (hirr : IsIrreducible (ρ₀ 0))
    (heven : ∀ u ∈ U, -u ∈ U ∧ ∀ g, (ρ₀ (-u) g).1.trace = (ρ₀ u g).1.trace)
    (hnear : ∃ T : Finset G, ∀ N ∈ 𝓝 (0 : ℂ), ∃ ε > (0 : ℝ), ∀ σ : G →* SL(2, ℂ),
      (∀ g ∈ T, ‖(σ g).1.trace - (ρ₀ 0 g).1.trace‖ < ε) →
        ∃ u ∈ N, u ∈ U ∧ ∃ A : SL(2, ℂ), ∀ g, σ g = A * ρ₀ u g * A⁻¹) :
    ∃ (Q : Ideal (coordinateRing G)) (K : Type) (_ : Field K) (_ : Algebra ℂ K)
      (ι : coordinateRing G →ₐ[ℂ] K) (M : K),
      Q ∈ componentIdeals G ∧
      (∀ σ : G →* SL(2, ℂ), IsIrreducible σ → ∀ f ∈ Q, evalCharacter σ f = 0) ∧
      (∀ f, ι f = 0 ↔ f ∈ Q) ∧ Transcendental ℂ M ∧
        M * M - ι (regularTraceFunction _ μ) * M + 1 = 0 ∧
      (∀ a b, ι a + M * ι b = 0 → a ∈ Q ∧ b ∈ Q) ∧
      ∀ f, ∃ q : ℂ[X][X], q ≠ 0 ∧ aevalAeval M (ι f) q = 0 := by
  obtain ⟨Q, hQ, -, hirrQ, hker, halg⟩ := exists_component_of_family hG hU h0 han hμ hirr hnear
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0
  set V := Metric.ball (0 : ℂ) r
  have han' := fun f => (analyticOnNhd_evalCharacter han f).mono hrU
  let Φ : coordinateRing G →ₐ[ℂ] (V → ℂ) := AlgHom.pi fun v => evalCharacter (ρ₀ v)
  let M₀ : V → ℂ := fun v => Complex.exp ((v : ℂ) / 2)
  let B₀ := Algebra.adjoin ℂ (insert M₀ (Set.range Φ))
  have hext : ∀ f ∈ B₀, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F V ∧ ∀ v : V, f v = F v := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with rfl | ⟨g, rfl⟩
      · exact ⟨fun u => Complex.exp (u / 2), fun u _ => by fun_prop, fun v => rfl⟩
      · exact ⟨_, han' g, fun v => rfl⟩
    | algebraMap c => exact ⟨fun _ => c, analyticOnNhd_const, fun v => rfl⟩
    | add f g _ _ hf hg =>
      obtain ⟨F, hF, hfF⟩ := hf
      obtain ⟨F', hF', hgF⟩ := hg
      exact ⟨F + F', hF.add hF', fun v => by simp [hfF, hgF]⟩
    | mul f g _ _ hf hg =>
      obtain ⟨F, hF, hfF⟩ := hf
      obtain ⟨F', hF', hgF⟩ := hg
      exact ⟨F * F', hF.mul hF', fun v => by simp [hfF, hgF]⟩
  have h0V : (0 : ℂ) ∈ V := Metric.mem_ball_self hr
  have hVc : IsPreconnected V := (convex_ball (0 : ℂ) r).isPreconnected
  have : Nontrivial B₀ := ⟨0, 1, fun h =>
    zero_ne_one (congrFun (congrArg Subtype.val h) ⟨0, h0V⟩)⟩
  have : NoZeroDivisors B₀ := ⟨fun {a b} hab => by
    obtain ⟨F, hF, haF⟩ := hext a.1 a.2
    obtain ⟨F', hF', hbF⟩ := hext b.1 b.2
    refine (AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero hF hF' (fun u hu => ?_) hVc).imp
      (fun h => Subtype.ext (funext fun v => (haF v).trans (h v v.2)))
      (fun h => Subtype.ext (funext fun v => (hbF v).trans (h v v.2)))
    have := congrFun (congrArg Subtype.val hab) ⟨u, hu⟩
    simpa [haF, hbF] using this⟩
  have : IsDomain B₀ := NoZeroDivisors.to_isDomain B₀
  let j : B₀ →ₐ[ℂ] FractionRing B₀ := IsScalarTower.toAlgHom ℂ B₀ (FractionRing B₀)
  have hj : Function.Injective j := IsFractionRing.injective B₀ (FractionRing B₀)
  let M₁ : B₀ := ⟨M₀, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let Φ₁ : coordinateRing G →ₐ[ℂ] B₀ :=
    Φ.codRestrict B₀ fun f => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨f, rfl⟩)
  have hzero : ∀ f, j (Φ₁ f) = 0 ↔ f ∈ Q := fun f => by
    rw [map_eq_zero_iff j hj, hker]
    refine ⟨fun h => ?_, fun h => Subtype.ext (funext fun v => ?_)⟩
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with u hu
      exact congrFun (congrArg Subtype.val h) ⟨u, hu⟩
    · exact (han' f).eqOn_zero_of_preconnected_of_eventuallyEq_zero hVc h0V h v.2
  have htr : ∀ v : V, evalCharacter (ρ₀ v) (regularTraceFunction _ μ) =
      M₀ v + (M₀ v)⁻¹ := fun v => by
    show (ρ₀ v μ).1.trace = _
    simp [hμ v (hrU v.2), Matrix.trace_fin_two, M₀, Complex.exp_neg]
  have hMt : M₁ * M₁ - Φ₁ (regularTraceFunction _ μ) * M₁ + 1 = 0 := Subtype.ext (funext fun v => by
    show M₀ v * M₀ v - evalCharacter (ρ₀ v) (regularTraceFunction _ μ) * M₀ v + 1 = 0
    rw [htr]
    field_simp [show M₀ v ≠ 0 from Complex.exp_ne_zero _]
    ring)
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ V := Metric.ball_mem_nhds (0 : ℂ) hr
  have hM : Transcendental ℂ (j M₁) := fun ⟨p, hp0, hp⟩ => by
    rw [aeval_algHom_apply, map_eq_zero_iff j hj] at hp
    refine not_eventually_exp_mem p.roots.toFinset ?_
    filter_upwards [hev] with u hu
    rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot, ← coe_aeval_eq_eval]
    have := congrArg ((Pi.evalAlgHom ℂ (fun _ : V => ℂ) ⟨u, hu⟩).comp B₀.val) hp
    rw [← aeval_algHom_apply, map_zero] at this
    exact this
  refine ⟨Q, FractionRing B₀, inferInstance, inferInstance, j.comp Φ₁, j M₁, hQ, hirrQ,
    hzero, hM, ?_, fun a b h => ?_, fun f => ?_⟩
  · simp only [AlgHom.comp_apply, ← map_mul, ← map_sub, ← map_one j, ← map_add, hMt, map_zero]
  · simp only [AlgHom.comp_apply, ← map_mul, ← map_add, map_eq_zero_iff j hj] at h
    have hval : ∀ v : V, evalCharacter (ρ₀ v) a + M₀ v * evalCharacter (ρ₀ v) b = 0 := fun v =>
      congrFun (congrArg Subtype.val h) v
    -- the traces are even while the eigenvalue is inverted, so both coefficients vanish
    have hne : ∀ᶠ u in 𝓝[≠] (0 : ℂ), evalCharacter (ρ₀ u) b = 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hev,
        (show ∀ᶠ u in 𝓝[≠] (0 : ℂ), Complex.exp u ≠ 1 from
          (Complex.hasDerivAt_exp (0 : ℂ)).eventually_ne (by simp))] with u hu hne
      have hu' : -u ∈ V := by simpa [V] using hu
      have h1 := hval ⟨u, hu⟩
      have h2 := hval ⟨-u, hu'⟩
      rw [evalCharacter_congr (σ := ρ₀ u) (funext fun g => (heven u (hrU hu)).2 g)] at h2
      by_contra hb
      refine hne ?_
      have hM' : M₀ ⟨u, hu⟩ = M₀ ⟨-u, hu'⟩ :=
        mul_right_cancel₀ hb (by linear_combination h1 - h2)
      rw [← add_halves u, Complex.exp_add]
      calc Complex.exp (u / 2) * Complex.exp (u / 2)
          = Complex.exp (u / 2) * Complex.exp (-u / 2) := congrArg (_ * ·) hM'
        _ = 1 := by rw [← Complex.exp_add, ← add_div]; simp
    have hb : b ∈ Q := (hker b).2 <| (han' b).eqOn_zero_of_preconnected_of_frequently_eq_zero hVc
      h0V hne.frequently |>.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℂ) hr)
    refine ⟨(hker a).2 ?_, hb⟩
    filter_upwards [hev, (hker b).1 hb] with u hu hbu
    simpa [hbu] using hval ⟨u, hu⟩
  · obtain ⟨q, hq0, hq⟩ := halg f
    refine exists_aevalAeval_eq_zero_of_add_inv hM (t := j (Φ₁ (regularTraceFunction _ μ)))
      (by simp only [← map_mul, ← map_sub, ← map_one j, ← map_add, hMt, map_zero]) hq0 ?_
    exact ((hzero _).2 hq).symm ▸ DFunLike.congr_fun
      (show Polynomial.aevalAeval (j (Φ₁ (regularTraceFunction _ μ))) (j (Φ₁ f)) =
          (j.comp Φ₁).comp (Polynomial.aevalAeval (regularTraceFunction _ μ) f) from
        algHom_ext' (Polynomial.algHom_ext (by simp)) (by simp)) q

end Canon.CharacterVariety
