/-
Double points of a family of closed plane curves follow the parameter near a parameter at which
all of them are transversal.
-/
import Canon.Lemmas.Reidemeister.GenericOpen
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Double points follow the parameter

Near a value of the parameter at which a family of closed plane curves is immersed and has only
transversal double points, triple points allowed, every double point moves continuously with the
parameter: there is a neighbourhood of the value on which each double point at each parameter of
it extends to a continuous family of double points.

## Main results

* `Reidemeister.exists_nhds_forall_doublePoint_path`.
-/

open scoped Topology
open Set Filter
open Diagram (planeDet)

noncomputable section

namespace Reidemeister

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {ι : Type*} {T : ℝ} {h : ι → A × ℝ → EuclideanSpace ℝ (Fin 2)} {a₀ : A}

/-- Near a transversal double point the two parameters of the double point are continuous
functions of the parameter of the family, and there are no other double points. -/
theorem exists_continuation (hh : ∀ i, ContDiff ℝ 1 (h i)) {i j : ι} {σ τ : ℝ}
    (heq : h i (a₀, σ) = h j (a₀, τ))
    (htr : planeDet (deriv (fun x => h i (a₀, x)) σ) (deriv (fun x => h j (a₀, x)) τ) ≠ 0) :
    ∃ η : A → ℝ × ℝ, η a₀ = (σ, τ) ∧ (∃ N ∈ 𝓝 a₀, ContinuousOn η N) ∧
      (∀ᶠ a in 𝓝 a₀, h i (a, (η a).1) = h j (a, (η a).2)) ∧
      ∀ᶠ v : A × (ℝ × ℝ) in 𝓝 (a₀, (σ, τ)),
        h i (v.1, v.2.1) = h j (v.1, v.2.2) → η v.1 = v.2 := by
  let G : A × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) := fun v =>
    h i (v.1, v.2.1) - h j (v.1, v.2.2)
  have hG : ContDiff ℝ 1 G :=
    ((hh i).comp (contDiff_fst.prodMk contDiff_snd.fst)).sub
      ((hh j).comp (contDiff_fst.prodMk contDiff_snd.snd))
  set u := deriv (fun x => h i (a₀, x)) σ
  set w := deriv (fun x => h j (a₀, x)) τ
  set L := fderiv ℝ G (a₀, (σ, τ)) ∘L .inr ℝ A (ℝ × ℝ)
  have hline : ∀ (k : ι) (z : ℝ), HasDerivAt (fun x => h k (a₀, x))
      (deriv (fun x => h k (a₀, x)) z) z := fun k z =>
    (((hh k).differentiable one_ne_zero).comp
      ((differentiable_const a₀).prodMk differentiable_id) z).hasDerivAt
  have hL : ∀ x y : ℝ, L (x, y) = x • u - y • w := fun x y => by
    have h₁ : HasDerivAt (fun r : ℝ => G (a₀, (σ + r * x, τ + r * y))) (L (x, y)) 0 := by
      have hl : HasDerivAt (fun r : ℝ => (a₀, (σ + r * x, τ + r * y))) ((0 : A), (x, y)) 0 :=
        (hasDerivAt_const (0 : ℝ) a₀).prodMk ((((hasDerivAt_id' (0 : ℝ)).mul_const x).const_add σ
          |>.congr_deriv (one_mul x)).prodMk
            ((((hasDerivAt_id' (0 : ℝ)).mul_const y).const_add τ).congr_deriv (one_mul y)))
      have hd := (hG.differentiable one_ne_zero (a₀, (σ, τ))).hasFDerivAt
      simpa [L, Function.comp_def] using hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have hc : ∀ (k : ι) (z c : ℝ), HasDerivAt (fun r : ℝ => h k (a₀, z + r * c))
        (c • deriv (fun x => h k (a₀, x)) z) 0 := fun k z c => by
      simpa [Function.comp_def] using (hline k z).scomp_of_eq (0 : ℝ)
        (((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add z) (by simp)
    exact h₁.unique ((hc i σ x).sub (hc j τ y))
  have hinj : Function.Injective L.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨x, y⟩ hx => ?_
    change L (x, y) = 0 at hx
    rw [hL] at hx
    have e₀ : x * u 0 - y * w 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hx
    have e₁ : x * u 1 - y * w 1 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hx
    exact Prod.ext ((mul_eq_zero.1 (show planeDet u w * x = 0 by
        rw [planeDet]; linear_combination w 1 * e₀ - w 0 * e₁)).resolve_left htr)
      ((mul_eq_zero.1 (show planeDet u w * y = 0 by
        rw [planeDet]; linear_combination u 1 * e₀ - u 0 * e₁)).resolve_left htr)
  have hinv : L.IsInvertible :=
    ⟨(L.toLinearMap.linearEquivOfInjective hinj (by simp)).toContinuousLinearEquiv,
      by ext <;> simp⟩
  have hat : ContDiffAt ℝ 1 G (a₀, (σ, τ)) := hG.contDiffAt
  have hG₀ : G (a₀, (σ, τ)) = 0 := sub_eq_zero.2 heq
  obtain ⟨N, hN, hNη⟩ := (hat.contDiffAt_implicitFunction one_ne_zero hinv).contDiffOn le_rfl
    (by simp)
  refine ⟨hat.implicitFunction one_ne_zero hinv, hat.implicitFunction_apply_self one_ne_zero hinv,
    ⟨N, hN, hNη.continuousOn⟩, ?_, ?_⟩
  · filter_upwards [hat.eventually_apply_implicitFunction one_ne_zero hinv] with a ha
    exact sub_eq_zero.1 (ha.trans hG₀)
  · filter_upwards [hat.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv] with v hv hv'
    exact hv.1 ((sub_eq_zero.2 hv').trans hG₀.symm)

/-- Near a parameter at which the curves are immersed with transversal double points every double
point is continued by a continuous family of double points. -/
theorem exists_nhds_forall_doublePoint_path [Finite ι] (hT : 0 < T) (hh : ∀ i, ContDiff ℝ 1 (h i))
    (hper : ∀ i a, Function.Periodic (fun x => h i (a, x)) T)
    (himm : ∀ i τ, deriv (fun x => h i (a₀, x)) τ ≠ 0)
    (htr : ∀ i j σ τ, h i (a₀, σ) = h j (a₀, τ) → ¬ SameParam T i j σ τ →
      planeDet (deriv (fun x => h i (a₀, x)) σ) (deriv (fun x => h j (a₀, x)) τ) ≠ 0) :
    ∃ N ∈ 𝓝 a₀, ∀ a ∈ N, ∀ i j σ τ, h i (a, σ) = h j (a, τ) → ¬ SameParam T i j σ τ →
      ∃ U V : A → ℝ, ContinuousOn U N ∧ ContinuousOn V N ∧ U a = σ ∧ V a = τ ∧
        ∀ a' ∈ N, h i (a', U a') = h j (a', V a') ∧ ¬ SameParam T i j (U a') (V a') := by
  obtain ⟨r, hr, hloc⟩ := exists_pos_eventually_dslope_ne_zero hT hh hper (R := fun _ => univ)
    (fun _ => isClosed_univ) (fun _ _ _ _ => mem_univ _) fun i τ _ => himm i τ
  -- the property of a set of pairs of parameters
  let C : ι → ι → A → Set (ℝ × ℝ) := fun i j a =>
    {q | h i (a, q.1) = h j (a, q.2) ∧ FarApart T r i j q.1 q.2}
  let p : ι → ι → Set (ℝ × ℝ) → Prop := fun i j S => ∃ N ∈ 𝓝 a₀, ∀ a ∈ N, ∀ q ∈ S, q ∈ C i j a →
    ∃ η : A → ℝ × ℝ, ContinuousOn η N ∧ η a = q ∧
      ∀ a' ∈ N, h i (a', (η a').1) = h j (a', (η a').2) ∧
        ¬ SameParam T i j (η a').1 (η a').2
  have hcl : ∀ i j, IsClosed {v : A × (ℝ × ℝ) | v.2 ∈ C i j v.1} := fun i j =>
    (isClosed_eq ((hh i).continuous.comp (by fun_prop :
        Continuous fun v : A × (ℝ × ℝ) => (v.1, v.2.1)))
      ((hh j).continuous.comp (by fun_prop : Continuous fun v : A × (ℝ × ℝ) => (v.1, v.2.2)))).inter
      ((isClosed_setOf_farApart T r i j).preimage continuous_snd)
  have key : ∀ i j, p i j (Icc 0 T ×ˢ Icc 0 T) := fun i j => by
    refine (isCompact_Icc.prod isCompact_Icc).induction_on ⟨univ, univ_mem, fun _ _ _ h => h.elim⟩
      (fun S S' hSS' ⟨N, hN, h⟩ => ⟨N, hN, fun a ha q hq => h a ha q (hSS' hq)⟩)
      (fun S S' ⟨N, hN, h⟩ ⟨N', hN', h'⟩ => ⟨N ∩ N', inter_mem hN hN', fun a ha q hq hC => ?_⟩)
      fun q _ => ?_
    · rcases hq with hq | hq
      · obtain ⟨η, h1, h2, h3⟩ := h a ha.1 q hq hC
        exact ⟨η, h1.mono inter_subset_left, h2, fun a' ha' => h3 a' ha'.1⟩
      · obtain ⟨η, h1, h2, h3⟩ := h' a ha.2 q hq hC
        exact ⟨η, h1.mono inter_subset_right, h2, fun a' ha' => h3 a' ha'.2⟩
    by_cases hq : q ∈ C i j a₀
    · obtain ⟨η, hη₀, ⟨N₀, hN₀, hηc⟩, hηeq, huniq⟩ :=
        exists_continuation hh hq.1 (htr i j q.1 q.2 hq.1 (hq.2.not_sameParam hr))
      have hsep : ∀ᶠ a in 𝓝 a₀, ¬ SameParam T i j (η a).1 (η a).2 := by
        by_cases hij : i = j
        · obtain ⟨s, hs⟩ : ∃ s, s = q.1 - q.2 := ⟨_, rfl⟩
          have hc : ContinuousAt (fun a => (η a).1 - (η a).2) a₀ :=
            ((hηc.continuousAt hN₀).fst).sub ((hηc.continuousAt hN₀).snd)
          filter_upwards [hc.eventually (Metric.ball_mem_nhds _ hr)] with a ha hsame
          obtain ⟨-, k, hk⟩ := hsame
          rw [hη₀, Real.dist_eq, hk, abs_sub_comm] at ha
          exact absurd ((hq.2.resolve_left (not_not.2 hij)) k) ha.not_ge
        · exact Eventually.of_forall fun a hs => hij hs.1
      rw [nhds_prod_eq, eventually_prod_iff] at huniq
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := huniq
      refine ⟨{b | pb b}, mem_nhdsWithin_of_mem_nhds hpb, N₀ ∩ {a | pa a ∧
        h i (a, (η a).1) = h j (a, (η a).2) ∧ ¬ SameParam T i j (η a).1 (η a).2},
        inter_mem hN₀ (hpa.and (hηeq.and hsep)), fun a ha b hb hC => ?_⟩
      exact ⟨η, hηc.mono inter_subset_left, hab ha.2.1 hb hC.1, fun a' ha' => ha'.2.2⟩
    · obtain ⟨N, hN, S, hS, hNS⟩ := mem_nhds_prod_iff.1
        ((hcl i j).isOpen_compl.mem_nhds (show (a₀, q) ∈ _ from hq))
      exact ⟨S, mem_nhdsWithin_of_mem_nhds hS, N, hN, fun a ha b hb hC =>
        absurd hC (hNS (mk_mem_prod ha hb))⟩
  choose N hN hpath using key
  obtain ⟨M, hM, hMN⟩ : ∃ M ∈ 𝓝 a₀, ∀ i j, M ⊆ N i j :=
    ⟨⋂ i, ⋂ j, N i j, iInter_mem.2 fun i => iInter_mem.2 (hN i),
      fun i j => (iInter_subset _ i).trans (iInter_subset _ j)⟩
  refine ⟨M ∩ {a | ∀ i, ∀ τ ∈ (univ : Set ℝ), ∀ d, |d| ≤ r →
    dslope (fun x => h i (a, x)) τ (τ + d) ≠ 0}, inter_mem hM hloc,
    fun a ha i j σ τ heq hns => ?_⟩
  obtain ⟨k, hk⟩ := exists_int_sub_mem_Ico hT σ
  obtain ⟨l, hl⟩ := exists_int_sub_mem_Ico hT τ
  have hfar : FarApart T r i j σ τ := farApart_of_forall_dslope_ne_zero
    (f := fun i x => h i (a, x)) (fun i => hper i a) (ha.2 i σ (mem_univ σ)) heq hns
  obtain ⟨η, hη, hηa, hη'⟩ := hpath i j a (hMN i j ha.1) (σ - k * T, τ - l * T)
    ⟨Ico_subset_Icc_self hk, Ico_subset_Icc_self hl⟩
    ⟨(((hper i a).sub_int_mul_eq k).trans heq).trans ((hper j a).sub_int_mul_eq l).symm,
      hfar.sub_int_mul k l⟩
  have hsub := fun z (hz : z ∈ M) => hMN i j hz
  refine ⟨fun a' => (η a').1 + k * T, fun a' => (η a').2 + l * T,
    ((hη.mono fun z hz => hsub z hz.1).fst).add continuousOn_const,
    ((hη.mono fun z hz => hsub z hz.1).snd).add continuousOn_const,
    by simp [hηa], by simp [hηa], fun a' ha' => ?_⟩
  obtain ⟨h1, h2⟩ := hη' a' (hsub a' ha'.1)
  refine ⟨?_, fun hs => h2 ⟨hs.1, hs.2.choose - k + l, ?_⟩⟩
  · show h i (a', _) = h j (a', _)
    rw [show h i (a', (η a').1 + k * T) = h i (a', (η a').1) from (hper i a').int_mul k _,
      show h j (a', (η a').2 + l * T) = h j (a', (η a').2) from (hper j a').int_mul l _]
    exact h1
  · have := hs.2.choose_spec
    push_cast
    linarith

end Reidemeister

end
