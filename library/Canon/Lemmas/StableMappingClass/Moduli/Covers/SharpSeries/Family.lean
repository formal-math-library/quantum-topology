/-
Independent functions allowed by a divisor, from prescribed principal parts.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.HolomorphicForms
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PrincipalParts
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Existence
import Canon.Lemmas.StableMappingClass.Moduli.Covers.OrderFiniteness
import Canon.Lemmas.StableMappingClass.Moduli.Covers.PolarParts

/-!
# Lower bound on the functions allowed by a divisor

Polar parts pairing to zero with all holomorphic forms are those of functions.  Hence on a
component `K` the functions allowed by a divisor `D` contain at least `deg D + 1 - g` independent
ones, `g` being the dimension of the space of holomorphic forms: this is clear when `D` is
effective, and lowering `D` at one point costs one function.

## Main definitions

* `StableMappingClass.Moduli.IsIndependentFamily`: functions allowed by a divisor, independent
  near a point.

## Main results

* `StableMappingClass.Moduli.exists_isIndependentFamily`: the lower bound.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- Finitely many principal parts pairing to zero with every holomorphic form are attained by a
meromorphic function holomorphic elsewhere. -/
theorem exists_principalParts [CompactSpace X] (s : Finset X) (p : X → ℂ → ℂ)
    (hp : ∀ y ∈ s, MeromorphicAt (p y) (chartAt ℂ y y))
    (hres : ∀ θ ∈ RiemannSurface.holomorphicOneForms X, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∑ y ∈ s, (∮ w in C(chartAt ℂ y y, r),
        p y w * θ ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ w) = 0) :
    ∃ f : X → ℂ, RiemannSurface.MeromorphicOn f univ ∧
      (∀ y ∉ s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) ∧
      ∀ y ∈ s, ∃ h, AnalyticAt ℂ h (chartAt ℂ y y) ∧
        f ∘ (chartAt ℂ y).symm =ᶠ[𝓝[≠] chartAt ℂ y y] fun w => p y w + h w := by
  obtain ⟨f, hf, hfd, hfp⟩ := (exists_principalParts_iff (P := ((↑) : s → X))
    Subtype.val_injective (p := fun y => p y) fun y => hp y y.2).2 fun θ hθ =>
      (hres θ hθ).mono fun r hr => (Finset.sum_coe_sort s fun y => ∮ w in C(chartAt ℂ y y, r),
        p y w * θ ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ w).trans hr
  exact ⟨f, hf, fun y hy => hfd y (by simpa using hy), fun y hy => hfp ⟨y, hy⟩⟩

/-- A Taylor coefficient of holomorphic forms in the chart at a point. -/
noncomputable def taylorCoefficient (y : X) (j : ℕ) :
    Module.Dual ℂ (RiemannSurface.holomorphicOneForms X) where
  toFun θ := iteratedDeriv j (θ.1 ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩) (chartAt ℂ y y) /
    (Nat.factorial j : ℂ)
  map_add' a b := by
    have h := fun θ : RiemannSurface.holomorphicOneForms X =>
      (analyticAt_coefficient θ.2 ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
        (mem_chart_target ℂ y)).contDiffAt (n := (j : WithTop ℕ∞))
    simp only [Submodule.coe_add, Pi.add_apply, iteratedDeriv_add (h a) (h b), add_div]
  map_smul' c a := by
    simp only [SetLike.val_smul, Pi.smul_apply, iteratedDeriv_const_smul_field, RingHom.id_apply,
      smul_eq_mul, mul_div_assoc]

/-- The pairing of polar parts of lengths `A` at the points of `s` with holomorphic forms. -/
noncomputable def principalPairing (s : Finset X) (A : X → ℕ) :
    ((Σ y : s, Fin (A y)) → ℂ) →ₗ[ℂ] Module.Dual ℂ (RiemannSurface.holomorphicOneForms X) :=
  Fintype.linearCombination ℂ fun k => taylorCoefficient k.1.1 k.2

/-- Polar parts pairing to zero with the forms are those of a function. -/
theorem exists_of_principalPairing_eq_zero [CompactSpace X] {s : Finset X}
    {A : X → ℕ} {v : (Σ y : s, Fin (A y)) → ℂ} (hv : principalPairing s A v = 0) :
    ∃ f : X → ℂ, RiemannSurface.MeromorphicOn f univ ∧
      (∀ y ∉ s, 0 ≤ RiemannSurface.order f y) ∧
      ∀ y : s, ∃ h, AnalyticAt ℂ h (chartAt ℂ y.1 y.1) ∧
        f ∘ (chartAt ℂ y.1).symm =ᶠ[𝓝[≠] chartAt ℂ y.1 y.1]
          fun w => polarPart (fun j => v ⟨y, j⟩) (chartAt ℂ y.1 y.1) w + h w := by
  classical
  set p : X → ℂ → ℂ := fun y w =>
    if hy : y ∈ s then polarPart (fun j => v ⟨⟨y, hy⟩, j⟩) (chartAt ℂ y y) w else 0
  have hp : ∀ y : s, p y = polarPart (fun j => v ⟨y, j⟩) (chartAt ℂ y.1 y.1) := fun y => by
    funext w
    simp [p, y.2]
  have hres : ∀ θ ∈ RiemannSurface.holomorphicOneForms X, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∑ y ∈ s, (∮ w in C(chartAt ℂ y y, r),
        p y w * θ ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ w) = 0 := by
    intro θ hθ
    have hev := eventually_all.2 fun y : s => eventually_circleIntegral_polarPart
      (fun j => v ⟨y, j⟩) (analyticAt_coefficient hθ ⟨chartAt ℂ y.1, chart_mem_atlas ℂ y.1⟩
        (mem_chart_target ℂ y.1))
    have h0 := LinearMap.congr_fun hv ⟨θ, hθ⟩
    simp only [principalPairing, Fintype.linearCombination_apply, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      Fintype.sum_sigma, taylorCoefficient, LinearMap.coe_mk, AddHom.coe_mk] at h0
    filter_upwards [hev] with r hr
    rw [← Finset.sum_coe_sort]
    simp only [hp]
    rw [Finset.sum_congr rfl fun y _ => hr y, ← Finset.mul_sum, h0, mul_zero]
  obtain ⟨f, hf, hfd, hfp⟩ :=
    exists_principalParts s p (fun y hy => (hp ⟨y, hy⟩).symm ▸ meromorphicAt_polarPart _ _ _) hres
  refine ⟨f, hf, fun y hy => ?_, fun y => by simpa [hp y] using hfp y y.2⟩
  exact (analyticAt_chart (mem_chart_source ℂ y)
    (eventually_of_mem (s.finite_toSet.isClosed.isOpen_compl.mem_nhds hy) hfd)
    ).meromorphicOrderAt_nonneg

/-- Functions allowed by a divisor with no nonzero combination vanishing identically near a
point. -/
structure IsIndependentFamily {r : ℕ} (x : X) (D : X →₀ ℤ) (ψ : Fin r → X → ℂ) : Prop where
  meromorphicOn : ∀ l, RiemannSurface.MeromorphicOn (ψ l) univ
  le_order : ∀ l y, ((-D y : ℤ) : WithTop ℤ) ≤ RiemannSurface.order (ψ l) y
  order_combination : ∀ c : Fin r → ℂ, c ≠ 0 →
    RiemannSurface.order (fun z => ∑ l, c l * ψ l z) x ≠ ⊤

omit [ChartedSpace ℂ X] [RiemannSurface X] in
/-- The degree on a component as a sum. -/
theorem componentDegree_apply (x : X) (D : X →₀ ℤ) :
    componentDegree x D = ∑ y ∈ D.support, (connectedComponent x).indicator D y := by
  simp only [componentDegree, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ connectedComponent x <;> simp [hy]

/-- Combinations keep meromorphy and lower bounds on orders. -/
theorem le_order_combination {r : ℕ} {ψ : Fin r → X → ℂ}
    (hψ : ∀ l, RiemannSurface.MeromorphicOn (ψ l) univ) (c : Fin r → ℂ) :
    RiemannSurface.MeromorphicOn (fun z => ∑ l, c l * ψ l z) univ ∧
      ∀ (y : X) (n : WithTop ℤ), (∀ l, n ≤ RiemannSurface.order (ψ l) y) →
        n ≤ RiemannSurface.order (fun z => ∑ l, c l * ψ l z) y := by
  refine ⟨fun y _ => MeromorphicAt.fun_sum fun l _ => (MeromorphicAt.const (c l) _).mul
    (hψ l y trivial), fun y n hn => le_meromorphicOrderAt_sum (fun l _ =>
      (MeromorphicAt.const (c l) _).mul (hψ l y trivial)) fun l _ => ?_⟩
  by_cases hc : c l = 0
  · rw [meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun w => by simp [hc])]
    exact le_top
  · exact (hn l).trans (le_of_eq (meromorphicOrderAt_mul_of_ne_zero
      (f := ψ l ∘ (chartAt ℂ y).symm) (g := fun _ => c l) analyticAt_const hc).symm)

/-- Lowering a divisor at one point costs at most one function. -/
theorem IsIndependentFamily.exists_sub_single {r : ℕ} {x : X} {D : X →₀ ℤ}
    {ψ : Fin (r + 1) → X → ℂ} (h : IsIndependentFamily x D ψ) (y : X) :
    ∃ φ : Fin r → X → ℂ, IsIndependentFamily x (D - Finsupp.single y 1) φ := by
  classical
  set c := chartAt ℂ y y
  set u : Fin (r + 1) → ℂ → ℂ := fun l w => (w - c) ^ D y * ψ l ((chartAt ℂ y).symm w)
  have hpow : MeromorphicAt (fun w : ℂ => (w - c) ^ D y) c := by fun_prop
  have hpowo : meromorphicOrderAt (fun w : ℂ => (w - c) ^ D y) c = ((D y : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_zpow_id_sub_const
  have hu : ∀ l, MeromorphicAt (u l) c := fun l => hpow.mul (h.meromorphicOn l y trivial)
  have hlim : ∀ l, ∃ L, Tendsto (u l) (𝓝[≠] c) (𝓝 L) := by
    refine fun l => tendsto_nhds_of_meromorphicOrderAt_nonneg (hu l) ?_
    refine le_of_le_of_eq ?_
      (meromorphicOrderAt_mul hpow (h.meromorphicOn l y trivial)).symm
    rw [hpowo, show (0 : WithTop ℤ) = ((D y : ℤ) : WithTop ℤ) + ((-D y : ℤ) : WithTop ℤ) by
      simp]
    exact add_le_add le_rfl (h.le_order l y)
  choose L hL using hlim
  set Λ : (Fin (r + 1) → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ L
  have hker : r ≤ Module.finrank ℂ (LinearMap.ker Λ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Λ
    have h2 : Module.finrank ℂ (LinearMap.range Λ) ≤ Module.finrank ℂ ℂ :=
      Submodule.finrank_le _
    rw [Module.finrank_fin_fun] at h1
    rw [Module.finrank_self] at h2
    omega
  obtain ⟨M, hM⟩ := exists_linearIndependent_of_le_finrank hker
  refine ⟨fun m z => ∑ l, (M m).1 l * ψ l z, fun m => (le_order_combination h.meromorphicOn _).1,
    fun m z => ?_, fun a ha => ?_⟩
  · by_cases hzy : z = y
    · subst hzy
      have hlim : Tendsto (fun w => ∑ l, (M m).1 l * u l w) (𝓝[≠] c) (𝓝 0) := by
        have hM0 : ∑ l, (M m).1 l * L l = 0 := by
          exact (Fintype.linearCombination_apply ℂ L (M m).1).symm.trans
            (LinearMap.mem_ker.1 (M m).2)
        rw [← hM0]
        exact tendsto_finsetSum _ fun l _ => (hL l).const_mul _
      have hm : MeromorphicAt (fun w => ∑ l, (M m).1 l * u l w) c :=
        MeromorphicAt.fun_sum fun l _ => (MeromorphicAt.const _ _).mul (hu l)
      have hcomb := (le_order_combination h.meromorphicOn (M m).1).1 z trivial
      have hpos := (tendsto_zero_iff_meromorphicOrderAt_pos hm).1 hlim
      have heq : (fun w => ∑ l, (M m).1 l * u l w) = (fun w => (w - c) ^ D z) *
          ((fun z => ∑ l, (M m).1 l * ψ l z) ∘ (chartAt ℂ z).symm) := by
        funext w
        simp only [u, Pi.mul_apply, Function.comp_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [heq, meromorphicOrderAt_mul hpow hcomb, hpowo] at hpos
      change _ ≤ meromorphicOrderAt _ _
      by_cases htop : meromorphicOrderAt ((fun z => ∑ l, (M m).1 l * ψ l z) ∘ (chartAt ℂ z).symm)
          (chartAt ℂ z z) = ⊤
      · rw [htop]
        exact le_top
      · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 htop
        rw [← ha] at hpos ⊢
        rw [← WithTop.coe_add, show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl,
          WithTop.coe_lt_coe] at hpos
        simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, WithTop.coe_le_coe]
        omega
    · refine (le_order_combination h.meromorphicOn _).2 z _ fun l => ?_
      simpa [Finsupp.single_apply, Ne.symm hzy] using h.le_order l z
  · have hb : (∑ m, a m • (M m).1 : Fin (r + 1) → ℂ) ≠ 0 := fun h0 => ha <| funext <|
      Fintype.linearIndependent_iff.1 hM a (Subtype.ext (by simpa using h0))
    convert h.order_combination _ hb using 2
    funext z
    simp only [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      mul_assoc]
    exact Finset.sum_comm

/-- Fewer functions still form an independent family. -/
theorem IsIndependentFamily.castLE {r r' : ℕ} {x : X} {D : X →₀ ℤ} {ψ : Fin r' → X → ℂ}
    (h : IsIndependentFamily x D ψ) (hr : r ≤ r') :
    IsIndependentFamily x D (ψ ∘ Fin.castLE hr) := by
  refine ⟨fun l => h.meromorphicOn _, fun l => h.le_order _, fun a ha => ?_⟩
  set b := Function.extend (Fin.castLE hr) a 0
  have hinj := Fin.castLE_injective hr
  have hb : b ≠ 0 := fun h0 => ha <| funext fun l => by
    simpa [b, hinj.extend_apply] using congrFun h0 (Fin.castLE hr l)
  convert h.order_combination b hb using 2
  funext z
  refine (Fintype.sum_of_injective _ hinj _ _ (fun i hi => ?_) fun l => ?_)
  · simp only [b, Function.extend_apply' a (0 : Fin r' → ℂ) i hi, Pi.zero_apply, zero_mul]
  · simp only [b, Function.comp_apply, hinj.extend_apply]

variable [CompactSpace X]

/-- The lower bound for a divisor effective on the component. -/
theorem exists_isIndependentFamily_of_nonneg (x : X)
    (D : X →₀ ℤ) (hD : ∀ y ∈ connectedComponent x, 0 ≤ D y) :
    ∃ (r : ℕ) (ψ : Fin r → X → ℂ), IsIndependentFamily x D ψ ∧
      componentDegree x D + 1 ≤
        r + Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) := by
  classical
  set K := connectedComponent x
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have hK : IsClopen K := isClopen_connectedComponent
  set s := D.support.filter (· ∈ K)
  set A : X → ℕ := fun y => (D y).toNat
  have hdeg : componentDegree x D = ((∑ y ∈ s, A y : ℕ) : ℤ) := by
    rw [componentDegree_apply, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, if_pos hy, Int.toNat_of_nonneg (hD y hy)]
    · rw [indicator_of_notMem hy, if_neg hy]
  set T := principalPairing s A
  have hdim : (∑ y ∈ s, A y) ≤ Module.finrank ℂ (LinearMap.ker T) +
      Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 : Module.finrank ℂ (LinearMap.range T) ≤ _ := Submodule.finrank_le _
    rw [Subspace.dual_finrank_eq] at h2
    rw [Module.finrank_pi, Fintype.card_sigma] at h1
    simp only [Fintype.card_fin, Finset.sum_coe_sort s A] at h1
    omega
  set b := Module.finBasis ℂ (LinearMap.ker T)
  choose F hF hFo hFp using fun l =>
    exists_of_principalPairing_eq_zero (LinearMap.mem_ker.1 (b l).2)
  set G : Fin (Module.finrank ℂ (LinearMap.ker T) + 1) → X → ℂ :=
    Fin.cons (fun _ => (1 : ℂ)) F
  have hGm : ∀ l, RiemannSurface.MeromorphicOn (G l) univ := Fin.cases
    (fun y _ => MeromorphicAt.const 1 _) fun l => by simpa [G] using hF l
  refine ⟨_, fun l => K.indicator (G l), ⟨fun l y _ => ?_, fun l y => ?_, fun a ha htop => ?_⟩,
    ?_⟩
  · exact (meromorphicAt_indicator hK (hGm l y trivial)).1
  · obtain ⟨-, hon, hoff⟩ := meromorphicAt_indicator hK (hGm l y trivial)
    by_cases hy : y ∈ K
    · rw [hon hy]
      refine Fin.cases ?_ (fun l => ?_) l
      · exact le_trans (WithTop.coe_le_coe.2 (by have := hD y hy; omega : (-D y : ℤ) ≤ 0))
          analyticAt_const.meromorphicOrderAt_nonneg
      · simp only [G, Fin.cons_succ]
        by_cases hys : y ∈ s
        · obtain ⟨g, hg, heq⟩ := hFp l ⟨y, hys⟩
          change _ ≤ meromorphicOrderAt _ _
          rw [meromorphicOrderAt_congr heq]
          refine le_trans (le_min ?_ ?_)
            (meromorphicOrderAt_add (meromorphicAt_polarPart _ _ _) hg.meromorphicAt)
          · simpa [A, Int.toNat_of_nonneg (hD y hy)] using
              le_meromorphicOrderAt_polarPart (fun j => (b l).1 ⟨⟨y, hys⟩, j⟩) (chartAt ℂ y y)
          · exact le_trans (WithTop.coe_le_coe.2 (by have := hD y hy; omega : (-D y : ℤ) ≤ 0))
              hg.meromorphicOrderAt_nonneg
        · exact le_trans (WithTop.coe_le_coe.2 (by have := hD y hy; omega : (-D y : ℤ) ≤ 0))
            (hFo l y hys)
    · rw [hoff hy]
      exact le_top
  · have hm : RiemannSurface.MeromorphicOn (fun z => ∑ l, a l * K.indicator (G l) z) univ :=
      (le_order_combination (fun l y _ => (meromorphicAt_indicator hK (hGm l y trivial)).1) a).1
    set w : (Σ y : s, Fin (A y)) → ℂ := ∑ l, a l.succ • (b l).1 with hw
    have hw0 : w = 0 := by
      funext ⟨⟨y, hys⟩, j⟩
      have hyK : y ∈ K := (Finset.mem_filter.1 hys).2
      have ht := order_eq_top_of_mem_connectedComponent hm htop hyK
      choose g hg heq using fun l => hFp l ⟨y, hys⟩
      have hga : AnalyticAt ℂ (fun z => -(a 0 + ∑ l, a l.succ * g l z)) (chartAt ℂ y y) :=
        (analyticAt_const.add (Finset.analyticAt_fun_sum _ fun l _ =>
          analyticAt_const.mul (hg l))).neg
      refine congrFun (polarPart_eq_zero (fun j => w ⟨⟨y, hys⟩, j⟩) (c := chartAt ℂ y y) ?_) j
      refine le_trans hga.meromorphicOrderAt_nonneg (le_of_eq (meromorphicOrderAt_congr ?_))
      have hs := (chartAt ℂ y).continuousAt_symm ((chartAt ℂ y).map_source (mem_chart_source ℂ y))
      rw [ContinuousAt, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] at hs
      filter_upwards [meromorphicOrderAt_eq_top_iff.1 ht, eventually_all.2 heq,
        (hs.eventually (hK.2.mem_nhds hyK)).filter_mono nhdsWithin_le_nhds] with z hz hzl hzK
      simp only [Function.comp_apply, indicator_of_mem (show _ ∈ K from hzK), Fin.sum_univ_succ, G,
        Fin.cons_zero, Fin.cons_succ, mul_one] at hz
      simp only [Function.comp_apply] at hzl
      simp only [hzl, mul_add, Finset.sum_add_distrib] at hz
      have hpw : polarPart (fun j => w ⟨⟨y, hys⟩, j⟩) (chartAt ℂ y y) z =
          ∑ l, a l.succ * polarPart (fun j => (b l).1 ⟨⟨y, hys⟩, j⟩) (chartAt ℂ y y) z := by
        simp only [polarPart, w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
          Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hpw]
      linear_combination -hz
    have htail : ∀ l : Fin (Module.finrank ℂ (LinearMap.ker T)), a l.succ = 0 :=
      Fintype.linearIndependent_iff.1 b.linearIndependent (fun l => a l.succ)
        (Subtype.ext (by simpa [w] using hw0))
    have h0 : a 0 ≠ 0 := fun h0 => ha (funext (Fin.cases h0 htail))
    have hcomb : (fun z => ∑ l, a l * K.indicator (G l) z) = K.indicator fun _ => a 0 := by
      funext z
      by_cases hz : z ∈ K <;> simp [hz, Fin.sum_univ_succ, htail, G]
    rw [hcomb, (meromorphicAt_indicator hK (f := fun _ => a 0) (y := x)
      (MeromorphicAt.const (a 0) _)).2.1
      mem_connectedComponent] at htop
    exact h0 (by simpa [RiemannSurface.order, Function.comp_def, meromorphicOrderAt_const]
      using htop)
  · rw [hdeg]
    omega

/-- **Lower bound.**  A divisor allows `deg D + 1 - g` functions independent near a point of the
component on which the degree is taken. -/
theorem exists_isIndependentFamily (x : X) (D : X →₀ ℤ) (r : ℕ)
    (hr : (r : ℤ) + Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) ≤
      componentDegree x D + 1) :
    ∃ ψ : Fin r → X → ℂ, IsIndependentFamily x D ψ := by
  classical
  induction hn : ∑ y ∈ D.support, (-(connectedComponent x).indicator D y).toNat
    using Nat.strong_induction_on generalizing D r with
  | _ n ih =>
    by_cases hD : ∀ y ∈ connectedComponent x, 0 ≤ D y
    · obtain ⟨r', ψ, hψ, hr'⟩ := exists_isIndependentFamily_of_nonneg x D hD
      exact ⟨_, hψ.castLE (show r ≤ r' by omega)⟩
    · push Not at hD
      obtain ⟨y, hyK, hy⟩ := hD
      have hys : y ∈ D.support := Finsupp.mem_support_iff.2 hy.ne
      set D' := D + Finsupp.single y 1
      have hsupp : D'.support ⊆ D.support := fun z hz => by
        by_cases hzy : z = y
        · exact hzy ▸ hys
        · simpa [D', Finsupp.single_apply, Ne.symm hzy] using hz
      have hlt : ∑ z ∈ D'.support, (-(connectedComponent x).indicator D' z).toNat < n := by
        rw [← hn]
        refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsupp) (Finset.sum_lt_sum
          (fun z _ => ?_) ⟨y, hys, ?_⟩)
        · by_cases hzK : z ∈ connectedComponent x
          · by_cases hzy : z = y
            · simp only [hzy, indicator_of_mem hyK, D', Finsupp.coe_add, Pi.add_apply,
                Finsupp.single_eq_same]
              omega
            · simp [hzK, D', Finsupp.single_eq_of_ne hzy]
          · simp [hzK]
        · simp [hyK, D']
          omega
      obtain ⟨ψ, hψ⟩ := ih _ hlt D' (r + 1) (by
        have : componentDegree x (Finsupp.single y (1 : ℤ)) = 1 := by
          simp [componentDegree, hyK]
        simp only [D', map_add, this]
        push_cast
        omega) rfl
      obtain ⟨φ, hφ⟩ := hψ.exists_sub_single y
      exact ⟨φ, by simpa [D'] using hφ⟩

end StableMappingClass.Moduli
