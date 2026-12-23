/-
The degree of a differential on a compact connected Riemann surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.FormIdentity
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.FormOrder
import Canon.Lemmas.StableMappingClass.Moduli.Covers.SharpSeries
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension

/-!
# The canonical degree

All differentials that are zero near no point have one total order on a compact connected Riemann
surface, and it is `2 g - 2`.  If a nonzero holomorphic form `η` exists, with zeros `A`, the
pairing of polar parts of lengths `A` with the forms kills exactly the multiples of `η`; its
kernel corresponds to the quotients of the forms by `η`, up to constants, so both its rank and the
dimension of its kernel are `g - 1`.  Otherwise a function with a single simple pole has a
derivative with a single double pole and no zero.

## Main results

* `StableMappingClass.Moduli.exists_eq_smul_of_formOrder_le`.
* `StableMappingClass.Moduli.finsum_formOrder_eq_finrank`.
* `StableMappingClass.Moduli.finsum_formOrder_eq_genus`.
-/

open Filter Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace StableMappingClass.Moduli

section Connected

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [ConnectedSpace X]

omit [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [ConnectedSpace X] in
/-- A finite lower bound on all orders which is somewhere strict makes the total strict. -/
theorem finsum_untop₀_lt {a b : X → WithTop ℤ} (hb : ∀ x, b x ≠ ⊤) (hab : ∀ x, a x ≤ b x)
    {x₀ : X} (hlt : a x₀ < b x₀) (hfa : {x | a x ≠ 0}.Finite) (hfb : {x | b x ≠ 0}.Finite) :
    ∑ᶠ x, (a x).untop₀ < ∑ᶠ x, (b x).untop₀ := by
  classical
  set F := hfa.toFinset ∪ hfb.toFinset ∪ {x₀}
  rw [finsum_eq_sum_of_support_subset _ (s := F) fun x hx => ?_,
    finsum_eq_sum_of_support_subset _ (s := F) fun x hx => ?_]
  · have hmono : ∀ x, (a x).untop₀ ≤ (b x).untop₀ := fun x => by
      obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.1 (hb x)
      obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (hb x) (hab x))
      have := hab x
      rw [← hi, ← hj] at this
      rw [← hi, ← hj]
      simpa using this
    refine Finset.sum_lt_sum (fun x _ => hmono x) ⟨x₀, by simp [F], ?_⟩
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.1 (hb x₀)
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 hlt.ne_top
    rw [← hi, ← hj] at hlt
    rw [← hi, ← hj]
    simpa using hlt
  · have : b x ≠ 0 := fun h => hx (by simp [h])
    simp [F, this]
  · have : a x ≠ 0 := fun h => hx (by simp [h])
    simp [F, this]

variable [CompactSpace X]

/-- A holomorphic form vanishing at least as much as `η` everywhere is a multiple of it. -/
theorem exists_eq_smul_of_formOrder_le {θ η : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ RiemannSurface.holomorphicOneForms X) (hη : η ∈ RiemannSurface.holomorphicOneForms X)
    (hη' : ∀ x, formOrder η x ≠ ⊤) (h : ∀ x, formOrder η x ≤ formOrder θ x) :
    ∃ a : ℂ, θ = a • η := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  set c := chartAt ℂ x₀ x₀
  have hθm : MeromorphicAt (θ (chartMem x₀)) c := (isMeromorphicFamily_of_mem hθ).meromorphicAt x₀
  have hηm : MeromorphicAt (η (chartMem x₀)) c := (isMeromorphicFamily_of_mem hη).meromorphicAt x₀
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.1 (hη' x₀)
  have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hηm).1 (hη' x₀)
  obtain ⟨a, ha⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hθm.div hηm) (by
    rw [meromorphicOrderAt_div hθm hηm]
    have h0 := h x₀
    simp only [formOrder] at hj h0
    rw [← hj] at h0 ⊢
    generalize meromorphicOrderAt (θ (chartMem x₀)) c = o at h0 ⊢
    cases o with
    | top => simp
    | coe i =>
      rw [← WithTop.LinearOrderedAddCommGroup.coe_sub]
      exact WithTop.coe_le_coe.2 (by have := WithTop.coe_le_coe.1 h0; omega))
  refine ⟨a, sub_eq_zero.1 ?_⟩
  have hφ : θ - a • η ∈ RiemannSurface.holomorphicOneForms X :=
    sub_mem hθ (Submodule.smul_mem _ a hη)
  by_contra hne0
  have hφ' : ∀ x, formOrder (θ - a • η) x ≠ ⊤ := fun x hx =>
    hne0 (eq_zero_of_formOrder_eq_top hφ hx)
  have hle : ∀ x, formOrder η x ≤ formOrder (θ - a • η) x := fun x => by
    have h1 : MeromorphicAt (θ (chartMem x)) (chartAt ℂ x x) :=
      (isMeromorphicFamily_of_mem hθ).meromorphicAt x
    have h2 : MeromorphicAt (η (chartMem x)) (chartAt ℂ x x) :=
      (isMeromorphicFamily_of_mem hη).meromorphicAt x
    rw [formOrder, formOrder, show (θ - a • η) (chartMem x) =
      θ (chartMem x) + (fun w => -a * η (chartMem x) w) by funext w; simp; ring]
    refine le_trans (le_min (h x) ?_) (meromorphicOrderAt_add h1
      ((MeromorphicAt.const (-a) _).mul h2))
    by_cases ha0 : -a = 0
    · rw [(meromorphicOrderAt_eq_top_iff (f := fun w => -a * η (chartMem x) w)).2
        (Eventually.of_forall fun w => by simp [neg_eq_zero.1 ha0])]
      exact le_top
    · exact (meromorphicOrderAt_mul_of_ne_zero (f := η (chartMem x)) (g := fun _ => -a)
        analyticAt_const ha0).ge
  have hlim : Tendsto ((θ - a • η) (chartMem x₀) / η (chartMem x₀)) (𝓝[≠] c) (𝓝 0) := by
    rw [← sub_self a]
    refine (ha.sub_const a).congr' (hne.mono fun w hw => ?_)
    simp [sub_div, mul_div_assoc, div_self hw]
  have hφm : MeromorphicAt ((θ - a • η) (chartMem x₀)) c :=
    (isMeromorphicFamily_of_mem hφ).meromorphicAt x₀
  have hpos := (tendsto_zero_iff_meromorphicOrderAt_pos (hφm.div hηm)).1 hlim
  rw [meromorphicOrderAt_div hφm hηm] at hpos
  have hlt : formOrder η x₀ < formOrder (θ - a • η) x₀ := by
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 (hφ' x₀)
    simp only [formOrder] at hi hj ⊢
    rw [← hi, ← hj, ← WithTop.LinearOrderedAddCommGroup.coe_sub] at hpos
    rw [← hi, ← hj]
    exact WithTop.coe_lt_coe.2 (by have := WithTop.coe_pos.1 hpos; omega)
  exact absurd (finsum_formOrder_eq (isMeromorphicFamily_of_mem hη)
      (isMeromorphicFamily_of_mem hφ) hη' hφ')
    (finsum_untop₀_lt hφ' hle hlt
      ((isMeromorphicFamily_of_mem hη).finite_formOrder_ne_zero hη')
      ((isMeromorphicFamily_of_mem hφ).finite_formOrder_ne_zero hφ')).ne

/-- A nonzero holomorphic form has `2 g - 2` zeros. -/
theorem finsum_formOrder_eq_of_mem {η : atlas ℂ X → ℂ → ℂ}
    (hη : η ∈ RiemannSurface.holomorphicOneForms X) (hη0 : η ≠ 0) :
    ∑ᶠ x, (formOrder η x).untop₀ =
      2 * (finrank ℂ (RiemannSurface.holomorphicOneForms X) : ℤ) - 2 := by
  classical
  have hfam := isMeromorphicFamily_of_mem hη
  have hη' : ∀ x, formOrder η x ≠ ⊤ := fun x hx => hη0 (eq_zero_of_formOrder_eq_top hη hx)
  have hηa : ∀ x, AnalyticAt ℂ (η (chartMem x)) (chartAt ℂ x x) := fun x =>
    analyticAt_coefficient hη (chartMem x) (mem_chart_target ℂ x)
  set A : X → ℕ := fun x => (formOrder η x).untop₀.toNat
  have hA : ∀ x, formOrder η x = ((A x : ℤ) : WithTop ℤ) := fun x => by
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 (hη' x)
    have h0 : (0 : WithTop ℤ) ≤ formOrder η x := (hηa x).meromorphicOrderAt_nonneg
    rw [← hi] at h0
    simp only [A, ← hi, WithTop.untop₀_coe]
    rw [Int.toNat_of_nonneg (by exact_mod_cast h0)]
  set s := (hfam.finite_formOrder_ne_zero hη').toFinset
  have hsA : ∀ x ∉ s, A x = 0 := fun x hx => by
    simp only [s, Set.Finite.mem_toFinset, mem_ofPred_eq, not_not] at hx
    simp [A, hx]
  have hk : ∑ᶠ x, (formOrder η x).untop₀ = ((∑ x ∈ s, A x : ℕ) : ℤ) := by
    rw [Nat.cast_sum, finsum_eq_sum_of_support_subset _ (s := s) fun x hx => by
      by_contra hxs
      exact hx (by simp [hA, hsA x hxs])]
    exact Finset.sum_congr rfl fun x _ => by simp [hA]
  set T := principalPairing s A
  set η₀ : RiemannSurface.holomorphicOneForms X := ⟨η, hη⟩
  have hη₀ : η₀ ≠ 0 := fun h => hη0 (congrArg Subtype.val h)
  have hker_eta : finrank ℂ (ℂ ∙ η₀) = 1 := finrank_span_singleton hη₀
  -- the pairing kills exactly the multiples of the form
  have hco : (LinearMap.range T).dualCoannihilator = ℂ ∙ η₀ := by
    ext θ
    rw [Submodule.mem_dualCoannihilator, Submodule.mem_span_singleton]
    constructor
    · intro h
      have hle : ∀ x, formOrder η x ≤ formOrder θ.1 x := fun x => by
        rw [hA x, formOrder]
        by_cases hxs : x ∈ s
        · rw [(analyticAt_coefficient θ.2 (chartMem x)
            (mem_chart_target ℂ x)).meromorphicOrderAt_eq]
          have hle := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := A x)
            (analyticAt_coefficient θ.2 (chartMem x) (mem_chart_target ℂ x))).2 fun i hi => by
              have := h _ ⟨Pi.single ⟨⟨x, hxs⟩, ⟨i, hi⟩⟩ 1, rfl⟩
              simpa [T, principalPairing, Fintype.linearCombination_apply_single, taylorCoefficient,
                Nat.factorial_ne_zero] using this
          revert hle
          cases analyticOrderAt (θ.1 (chartMem x)) (chartAt ℂ x x) <;> simp
        · rw [hsA x hxs]
          exact (analyticAt_coefficient θ.2 (chartMem x)
            (mem_chart_target ℂ x)).meromorphicOrderAt_nonneg
      obtain ⟨a, ha⟩ := exists_eq_smul_of_formOrder_le θ.2 hη hη' hle
      exact ⟨a, Subtype.ext ha.symm⟩
    · rintro ⟨a, rfl⟩ _ ⟨v, rfl⟩
      rw [map_smul]
      have : ∀ k : Σ y : s, Fin (A y), taylorCoefficient k.1.1 (k.2 : ℕ) η₀ = 0 := fun k => by
        have hle : ((A k.1 : ℕ) : ℕ∞) ≤
            analyticOrderAt (η (chartMem k.1.1)) (chartAt ℂ k.1.1 k.1.1) := by
          have h1 := (hA k.1).symm
          rw [formOrder, (hηa k.1).meromorphicOrderAt_eq] at h1
          revert h1
          cases analyticOrderAt (η (chartMem k.1.1)) (chartAt ℂ k.1.1 k.1.1) <;> simp +contextual
        simp [taylorCoefficient, η₀, (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
          (hηa k.1)).1 hle k.2 k.2.isLt]
      simp [T, principalPairing, Fintype.linearCombination_apply, this]
  have hrank : finrank ℂ (LinearMap.range T) + 1 =
      finrank ℂ (RiemannSurface.holomorphicOneForms X) := by
    have := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range T)
    rwa [hco, hker_eta] at this
  have hdim : finrank ℂ (LinearMap.range T) + finrank ℂ (LinearMap.ker T) = ∑ x ∈ s, A x := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi, Fintype.card_sigma]
    simp only [Fintype.card_fin, Finset.sum_coe_sort s A]
  -- its kernel gives independent forms besides the form itself
  have hupper : finrank ℂ (LinearMap.ker T) + 1 ≤
      finrank ℂ (RiemannSurface.holomorphicOneForms X) := by
    set b := Module.finBasis ℂ (LinearMap.ker T)
    choose F hF hFo hFp using fun l =>
      exists_of_principalPairing_eq_zero (LinearMap.mem_ker.1 (b l).2)
    have hord : ∀ l y, 0 ≤ RiemannSurface.order (F l) y + formOrder η y := fun l y => by
      by_cases hys : y ∈ s
      · obtain ⟨a, ha, heq⟩ := hFp l ⟨y, hys⟩
        have hge : ((-(A y : ℤ) : ℤ) : WithTop ℤ) ≤ RiemannSurface.order (F l) y := by
          rw [RiemannSurface.order, meromorphicOrderAt_congr heq]
          refine le_trans (le_min (le_meromorphicOrderAt_polarPart _ _) ?_)
            (meromorphicOrderAt_add (meromorphicAt_polarPart _ _ _) ha.meromorphicAt)
          exact le_trans (WithTop.coe_le_coe.2 (by simp : (-(A y : ℤ) : ℤ) ≤ 0))
            ha.meromorphicOrderAt_nonneg
        refine le_trans (le_of_eq ?_) (add_le_add hge (hA y).ge)
        rw [← WithTop.coe_add, neg_add_cancel]
        rfl
      · exact add_nonneg (hFo l y hys) (hηa y).meromorphicOrderAt_nonneg
    choose Ω hΩ hΩq using fun l => exists_form_eventuallyEq_mul (hF l) hη (hord l)
    have hind : LinearIndependent ℂ (Fin.cons η₀ fun l => ⟨Ω l, hΩ l⟩ :
        Fin (finrank ℂ (LinearMap.ker T) + 1) → RiemannSurface.holomorphicOneForms X) := by
      refine Fintype.linearIndependent_iff.2 fun a ha => ?_
      rw [Fin.sum_univ_succ] at ha
      simp only [Fin.cons_zero, Fin.cons_succ] at ha
      set w : (Σ y : s, Fin (A y)) → ℂ := ∑ l, a l.succ • (b l).1 with hw
      have hw0 : w = 0 := by
        funext ⟨⟨y, hys⟩, j⟩
        choose g hg heq using fun l => hFp l ⟨y, hys⟩
        have hga : AnalyticAt ℂ (fun z => -(a 0 + ∑ l, a l.succ * g l z)) (chartAt ℂ y y) :=
          (analyticAt_const.add (Finset.analyticAt_fun_sum _ fun l _ =>
            analyticAt_const.mul (hg l))).neg
        refine congrFun (polarPart_eq_zero (fun j => w ⟨⟨y, hys⟩, j⟩) (c := chartAt ℂ y y) ?_) j
        refine le_trans hga.meromorphicOrderAt_nonneg (le_of_eq (meromorphicOrderAt_congr ?_))
        filter_upwards [eventually_all.2 fun l => hΩq l (chartMem y) _ (mem_chart_target ℂ y),
          eventually_all.2 heq, (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
            (hfam.meromorphicAt y)).1 (hη' y)] with z hzΩ hzl hzη
        have hz := congrFun (congrFun (congrArg Subtype.val ha) (chartMem y)) z
        simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, Pi.add_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, η₀,
          hzΩ] at hz
        simp only [Function.comp_apply] at hzl
        simp only [hzl, ← mul_assoc, ← Finset.sum_mul, ← add_mul, mul_eq_zero, hzη, or_false] at hz
        simp only [mul_add, Finset.sum_add_distrib] at hz
        have hpw : polarPart (fun j => w ⟨⟨y, hys⟩, j⟩) (chartAt ℂ y y) z =
            ∑ l, a l.succ * polarPart (fun j => (b l).1 ⟨⟨y, hys⟩, j⟩) (chartAt ℂ y y) z := by
          simp only [polarPart, w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
            Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        rw [hpw]
        linear_combination -hz
      have htail : ∀ l : Fin (finrank ℂ (LinearMap.ker T)), a l.succ = 0 :=
        Fintype.linearIndependent_iff.1 b.linearIndependent (fun l => a l.succ)
          (Subtype.ext (by simpa [w] using hw0))
      simp only [htail, zero_smul, Finset.sum_const_zero, add_zero, smul_eq_zero, hη₀,
        or_false] at ha
      exact Fin.cases ha htail
    simpa using hind.fintype_card_le_finrank
  -- and the quotients of all forms by the form give as much of the kernel
  have hlower : finrank ℂ (RiemannSurface.holomorphicOneForms X) ≤
      finrank ℂ (LinearMap.ker T) + 1 := by
    set bθ := Module.finBasis ℂ (RiemannSurface.holomorphicOneForms X)
    choose q hq hqo hqev using fun i =>
      exists_ratio (isMeromorphicFamily_of_mem (bθ i).2) hfam hη'
    have hqA : ∀ i y, ((-(A y : ℤ) : ℤ) : WithTop ℤ) ≤ RiemannSurface.order (q i) y := by
      intro i y
      have h0 : (0 : WithTop ℤ) ≤ RiemannSurface.order (q i) y + formOrder η y := by
        rw [hqo i y]
        exact (analyticAt_coefficient (bθ i).2 (chartMem y)
          (mem_chart_target ℂ y)).meromorphicOrderAt_nonneg
      rw [hA y] at h0
      generalize RiemannSurface.order (q i) y = o at h0 ⊢
      cases o with
      | top => exact le_top
      | coe i =>
        rw [← WithTop.coe_add] at h0
        exact WithTop.coe_le_coe.2 (by have := WithTop.coe_nonneg.1 h0; omega)
    have hqd : ∀ i y, y ∉ s → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (q i) y := fun i y hy => by
      have hne : η (chartMem y) (chartAt ℂ y y) ≠ 0 := by
        refine (hηa y).analyticOrderAt_eq_zero.1 ?_
        have h1 := hA y
        rw [hsA y hy, formOrder, (hηa y).meromorphicOrderAt_eq] at h1
        revert h1
        cases analyticOrderAt (η (chartMem y)) (chartAt ℂ y y) <;> simp
      exact mdifferentiableAt_of_comp_symm (((analyticAt_coefficient (bθ i).2 (chartMem y)
        (mem_chart_target ℂ y)).div (hηa y) hne).differentiableAt.congr_of_eventuallyEq (hqev i y))
    choose V a ha hVa using fun i (y : s) => exists_eq_polarPart_add
      (m := A y.1) (hq i y.1 trivial) (hqA i y.1)
    set v : Fin (finrank ℂ (RiemannSurface.holomorphicOneForms X)) →
        (Σ y : s, Fin (A y)) → ℂ := fun i k => V i k.1 k.2
    have hv : ∀ i, T (v i) = 0 := fun i => by
      refine LinearMap.ext fun θ => ?_
      have hres := (exists_principalParts_iff (P := ((↑) : s → X)) Subtype.val_injective
        (p := fun y => polarPart (V i y) (chartAt ℂ y.1 y.1))
        fun y => meromorphicAt_polarPart _ _ _).1
        ⟨q i, hq i, fun x hx => hqd i x fun h => hx ⟨⟨x, h⟩, rfl⟩,
          fun y => ⟨a i y, ha i y, hVa i y⟩⟩ θ.1 θ.2
      have hev := eventually_all.2 fun y : s => eventually_circleIntegral_polarPart (V i y)
        (analyticAt_coefficient θ.2 (chartMem y.1) (mem_chart_target ℂ y.1))
      obtain ⟨r, hr, hr'⟩ := (hres.and hev).exists
      rw [Finset.sum_congr rfl fun y _ => hr' y, ← Finset.mul_sum] at hr
      simp only [mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero, Real.pi_ne_zero,
        Complex.I_ne_zero, or_false, false_or] at hr
      simpa [T, principalPairing, Fintype.linearCombination_apply, Fintype.sum_sigma,
        taylorCoefficient, v] using hr
    set M : RiemannSurface.holomorphicOneForms X →ₗ[ℂ] LinearMap.ker T :=
      bθ.constr ℂ fun i => ⟨v i, LinearMap.mem_ker.2 (hv i)⟩
    have hMker : LinearMap.ker M ≤ ℂ ∙ η₀ := fun θ hθ => by
      rw [LinearMap.mem_ker, Module.Basis.constr_apply_fintype] at hθ
      set c := bθ.equivFun θ
      have hle : ∀ x, formOrder η x ≤ formOrder θ.1 x := fun x => by
        rw [hA x]
        by_cases hxs : x ∈ s
        swap
        · rw [hsA x hxs]
          exact (analyticAt_coefficient θ.2 (chartMem x)
            (mem_chart_target ℂ x)).meromorphicOrderAt_nonneg
        have hana : AnalyticAt ℂ (fun z => ∑ i, c i * a i ⟨x, hxs⟩ z) (chartAt ℂ x x) :=
          Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (ha i ⟨x, hxs⟩)
        rw [formOrder, meromorphicOrderAt_congr
          (f₂ := (fun z => ∑ i, c i * a i ⟨x, hxs⟩ z) * η (chartMem x)) ?_,
          meromorphicOrderAt_mul hana.meromorphicAt (hηa x).meromorphicAt]
        · exact le_add_of_nonneg_left hana.meromorphicOrderAt_nonneg |>.trans'
            (hA x).ge
        filter_upwards [eventually_all.2 fun i => hVa i ⟨x, hxs⟩,
          eventually_all.2 fun i => (hqev i x).filter_mono nhdsWithin_le_nhds,
          (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hfam.meromorphicAt x)).1 (hη' x)]
          with z hz1 hz2 hzη
        have hsum : ∑ i, c i * polarPart (V i ⟨x, hxs⟩) (chartAt ℂ x x) z = 0 := by
          have h0 := congrArg (fun u : LinearMap.ker T => u.1) hθ
          simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at h0
          simp only [polarPart, Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          have := congrFun h0 ⟨⟨x, hxs⟩, j⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this
          rw [← Finset.sum_mul, this, zero_mul]
        have hθz : θ.1 (chartMem x) z = ∑ i, c i * (bθ i).1 (chartMem x) z := by
          have h := congrArg
            (fun t : RiemannSurface.holomorphicOneForms X => t.1 (chartMem x) z) (bθ.sum_repr θ)
          simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
            smul_eq_mul] at h
          exact h.symm
        have hqz : ∀ i, (bθ i).1 (chartMem x) z =
            (polarPart (V i ⟨x, hxs⟩) (chartAt ℂ x x) z + a i ⟨x, hxs⟩ z) *
              η (chartMem x) z := fun i => by
          rw [← hz1 i, hz2 i, Pi.div_apply, div_mul_cancel₀ _ hzη]
        simp only [hθz, hqz, Pi.mul_apply, Finset.sum_mul, ← mul_assoc, mul_add, add_mul,
          Finset.sum_add_distrib]
        rw [← Finset.sum_mul, hsum, zero_mul, zero_add]
      obtain ⟨t, ht⟩ := exists_eq_smul_of_formOrder_le θ.2 hη hη' hle
      exact Submodule.mem_span_singleton.2 ⟨t, Subtype.ext ht.symm⟩
    have h1 := M.finrank_range_add_finrank_ker
    have h2 := (LinearMap.range M).finrank_le
    have h3 := Submodule.finrank_mono hMker
    omega
  rw [hk]
  omega

/-- Without holomorphic forms the derivative of a function with one simple pole has total order
`-2`. -/
theorem exists_family_of_finrank_eq_zero
    (h0 : finrank ℂ (RiemannSurface.holomorphicOneForms X) = 0) :
    ∃ θ : atlas ℂ X → ℂ → ℂ, IsMeromorphicFamily θ ∧ (∀ x, formOrder θ x ≠ ⊤) ∧
      ∑ᶠ x, (formOrder θ x).untop₀ = -2 := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨f, hf, hfD, hfx⟩ := hasSharpSeries (X := X) x (Finsupp.single x 1) (by
    simp [componentDegree, h0])
  rw [Finsupp.single_eq_same] at hfx
  have hfy : ∀ y ≠ x, 0 ≤ RiemannSurface.order f y := fun y hy => by
    simpa [Finsupp.single_eq_of_ne hy] using hfD y
  have hord : ∀ y, formOrder (fun e : atlas ℂ X => deriv (f ∘ e.1.symm)) y =
      if y = x then ((-2 : ℤ) : WithTop ℤ) else 0 := fun y => by
    split_ifs with hy
    · subst hy
      exact meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hfx
    obtain ⟨v, u, hu, hev⟩ :=
      exists_eq_polarPart_add (m := 0) (hf y trivial) (le_of_eq_of_le (by simp) (hfy y hy))
    have hev' : f ∘ (chartAt ℂ y).symm =ᶠ[𝓝[≠] chartAt ℂ y y] u :=
      hev.mono fun z hz => by simpa [polarPart] using hz
    have hder : deriv (f ∘ (chartAt ℂ y).symm) =ᶠ[𝓝[≠] chartAt ℂ y y] deriv u :=
      (eventually_nhdsNE_eventually_nhds_iff.2 hev').mono fun z hz =>
        (show f ∘ (chartAt ℂ y).symm =ᶠ[𝓝 z] u from hz).deriv_eq
    show meromorphicOrderAt (deriv (f ∘ (chartAt ℂ y).symm)) (chartAt ℂ y y) = 0
    rw [meromorphicOrderAt_congr hder]
    refine hu.deriv.meromorphicOrderAt_eq.trans ?_
    rw [hu.deriv.analyticOrderAt_eq_zero.2 fun hd => ?_]
    · rfl
    -- otherwise the increment would have too many zeros
    set L := u (chartAt ℂ y y)
    set G : X → ℂ := fun p => f p - L
    have hG : RiemannSurface.MeromorphicOn G univ := fun p _ =>
      (hf p trivial).sub (MeromorphicAt.const L _)
    have hGx : RiemannSurface.order G x = ((-1 : ℤ) : WithTop ℤ) := by
      show meromorphicOrderAt ((f ∘ (chartAt ℂ x).symm) + fun _ => -L) _ = _
      have hlt : meromorphicOrderAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) <
          meromorphicOrderAt (fun _ => -L) (chartAt ℂ x x) :=
        lt_of_lt_of_le (hfx.trans_lt (WithTop.coe_lt_coe.2 (by norm_num : (-1 : ℤ) < 0)) :
          RiemannSurface.order f x < 0) analyticAt_const.meromorphicOrderAt_nonneg
      rw [meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _) hlt]
      exact hfx
    have hGge : ∀ p ≠ x, 0 ≤ RiemannSurface.order G p := fun p hp =>
      le_trans (le_min (hfy p hp) analyticAt_const.meromorphicOrderAt_nonneg)
        (meromorphicOrderAt_add (hf p trivial) (MeromorphicAt.const (-L) _) |>.trans_eq
          (by simp [G, RiemannSurface.order, sub_eq_add_neg]; rfl))
    have hGy : ((2 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order G y := by
      show _ ≤ meromorphicOrderAt _ _
      have hua : AnalyticAt ℂ (fun z => u z - L) (chartAt ℂ y y) := hu.sub analyticAt_const
      have h2 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := 2) hua).2 fun i hi =>
        by interval_cases i <;> simp [L, hd, iteratedDeriv_one]
      rw [meromorphicOrderAt_congr (f₂ := fun z => u z - L) (hev'.mono fun z hz => by
        simp only [G, Function.comp_apply] at hz ⊢
        rw [hz]), hua.meromorphicOrderAt_eq]
      revert h2
      cases analyticOrderAt (fun z => u z - L) (chartAt ℂ y y) <;> simp
    have hne : ∀ p, RiemannSurface.order G p ≠ ⊤ := fun p htop => by
      have := order_eq_top_of_mem_connectedComponent hG htop (y := x)
        (by simp [PreconnectedSpace.connectedComponent_eq_univ])
      rw [hGx] at this
      exact WithTop.coe_ne_top this
    have hsum := finsum_order_eq_zero hG hne
    have hfin := finite_setOf_order_ne_zero hG hne
    set F := hfin.toFinset ∪ {x, y}
    rw [finsum_eq_sum_of_support_subset _ (s := F) fun p hp => by
      have : RiemannSurface.order G p ≠ 0 := fun h => hp (by simp [h])
      simp [F, this]] at hsum
    rw [← Finset.add_sum_erase F _ (show x ∈ F by simp [F]),
      ← Finset.add_sum_erase (F.erase x) _ (show y ∈ F.erase x by simp [F, hy]), hGx] at hsum
    have h1 : (2 : ℤ) ≤ (RiemannSurface.order G y).untop₀ := by
      obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.1 (hne y)
      rw [← hi] at hGy ⊢
      exact WithTop.coe_le_coe.1 hGy
    have h2 : 0 ≤ ∑ p ∈ (F.erase x).erase y, (RiemannSurface.order G p).untop₀ :=
      Finset.sum_nonneg fun p hp =>
        WithTop.untop₀_nonneg.2 (hGge p (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)))
    simp only [WithTop.untop₀_coe] at hsum
    omega
  refine ⟨_, isMeromorphicFamily_deriv hf, fun y => ?_, ?_⟩
  · rw [hord]
    split_ifs <;> simp
  · simp only [hord]
    rw [finsum_eq_single _ x fun y hy => by simp [hy]]
    simp

/-- **The canonical degree.**  The total order of a family which is zero near no point is twice
the dimension of the holomorphic forms less two. -/
theorem finsum_formOrder_eq_finrank {θ : atlas ℂ X → ℂ → ℂ} (hθ : IsMeromorphicFamily θ)
    (hne : ∀ x, formOrder θ x ≠ ⊤) :
    ∑ᶠ x, (formOrder θ x).untop₀ =
      2 * (finrank ℂ (RiemannSurface.holomorphicOneForms X) : ℤ) - 2 := by
  by_cases h0 : finrank ℂ (RiemannSurface.holomorphicOneForms X) = 0
  · obtain ⟨η, hη, hη', hsum⟩ := exists_family_of_finrank_eq_zero h0
    rw [finsum_formOrder_eq hθ hη hne hη', hsum, h0]
    rfl
  · have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h0)
    obtain ⟨η, hη⟩ := exists_ne (0 : RiemannSurface.holomorphicOneForms X)
    have hη0 : η.1 ≠ 0 := fun h => hη (Subtype.ext h)
    rw [finsum_formOrder_eq hθ (isMeromorphicFamily_of_mem η.2) hne
      fun x hx => hη0 (eq_zero_of_formOrder_eq_top η.2 hx), finsum_formOrder_eq_of_mem η.2 hη0]

end Connected

/-- **The canonical degree on the open compact connected parts of a surface**, by their genus. -/
theorem finsum_formOrder_eq_genus {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] (U : TopologicalSpace.Opens X) (_ : ConnectedSpace U) (_ : CompactSpace U)
    (θ : atlas ℂ U → ℂ → ℂ) (hθ : IsMeromorphicFamily θ) (hne : ∀ x, formOrder θ x ≠ ⊤) :
    ∑ᶠ x, (formOrder θ x).untop₀ = 2 * (Surface.genus U : ℤ) - 2 := by
  rw [finsum_formOrder_eq_finrank hθ hne, finrank_holomorphicOneForms]

end StableMappingClass.Moduli
