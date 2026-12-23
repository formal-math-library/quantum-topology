/-
The forms of the topological recursion depend on the functions and the cycles alone.
-/
import Canon.Analysis.Complex.TopologicalRecursion.EynardOrantin
import Canon.Lemmas.FurtherTheory.LogCurve.Marking
import Canon.Lemmas.TopologicalRecursion.DeckInvolution
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus

/-!
# The data that determine the forms

## Main result

* `Supplements.ExponentialCurve.form_congr`: the forms depend on the cycles and on `du` and `dv`
  alone, and they do not change if `du` is multiplied and `dv` divided by the same number.
-/

noncomputable section

open Filter TopologicalRecursion
open scoped Topology Manifold

namespace EynardOrantin

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The points near `a` other than `a` avoid a finite set. -/
theorem eventually_symm_notMem [T1Space X] {F : Set X} (hF : F.Finite) (a : X) :
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) a a), (extChartAt 𝓘(ℂ) a).symm z ∉ F := by
  have h1 : Tendsto (extChartAt 𝓘(ℂ) a).symm (𝓝 (extChartAt 𝓘(ℂ) a a)) (𝓝 a) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) a).tendsto
    rwa [extChartAt_to_inv] at h
  have h2 := h1.eventually
    ((hF.subset Set.sdiff_subset : (F \ {a}).Finite).isClosed.isOpen_compl.mem_nhds
    fun h => h.2 rfl)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a)] with z hz hza hzt hzF
  have h3 : (extChartAt 𝓘(ℂ) a).symm z = a := by_contra fun h => hz ⟨hzF, h⟩
  refine hza ((extChartAt 𝓘(ℂ) a).symm.injOn hzt (mem_extChartAt_target a) ?_)
  rw [h3, extChartAt_to_inv]

/-- Near a point other than `p` an integral in the chart sees the form off `p` only. -/
theorem eventually_chartIntegral_congr [T1Space X] {η θ : X → ℂ} {p a : X} (hp : p ≠ a)
    (h : ∀ q, q ≠ p → η q = θ q) : ∀ᶠ x : ℂ × ℂ in 𝓝 (extChartAt 𝓘(ℂ) a a, extChartAt 𝓘(ℂ) a a),
      chartIntegral η a x.1 x.2 = chartIntegral θ a x.1 x.2 := by
  have h1 : Tendsto (extChartAt 𝓘(ℂ) a).symm (𝓝 (extChartAt 𝓘(ℂ) a a)) (𝓝 a) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) a).tendsto
    rwa [extChartAt_to_inv] at h
  obtain ⟨ε, hε, hb⟩ :=
    Metric.eventually_nhds_iff_ball.1 (h1.eventually (isOpen_ne.mem_nhds hp.symm))
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds _ hε) (Metric.ball_mem_nhds _ hε)] with x hx
  refine congrArg (_ * ·) (intervalIntegral.integral_congr fun t ht => ?_)
  rw [Set.uIcc_of_le zero_le_one] at ht
  have h2 := (convex_ball _ ε).add_smul_sub_mem hx.1 hx.2 ht
  rw [Complex.real_smul] at h2
  exact congrArg (· * _) (h _ (hb _ h2))

/-- A coefficient of a form in two points depends on one value of the form. -/
theorem chartCoeff₂_congr {η θ : X → X → ℂ} {a : X} {w z : ℂ}
    (h : η ((extChartAt 𝓘(ℂ) a).symm w) ((extChartAt 𝓘(ℂ) a).symm z) =
      θ ((extChartAt 𝓘(ℂ) a).symm w) ((extChartAt 𝓘(ℂ) a).symm z)) :
    chartCoeff₂ η a w z = chartCoeff₂ θ a w z :=
  congrArg (fun t => t * _ * _) h

/-- A multiple of a differential has the same conjugation. -/
theorem isDeckInvolution_smul {f σ : ℂ → ℂ} {a c : ℂ} (hc : c ≠ 0) (h : IsDeckInvolution f a σ) :
    IsDeckInvolution (c • f) a σ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4.mono fun z hz => ?_, h5.const_smul, by simp [h6], ?_⟩
  · rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, hz]
  · rw [deriv_const_smul_field]
    exact smul_ne_zero hc h7

end EynardOrantin

open EynardOrantin EynardOrantin.SpectralCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {x ℓ x' ℓ' : X → ℂ} {A B : Fin g → ℝ → X} {d d' : ℕ}

/-- The forms depend on the cycles and on `du` and `dv` alone, and they do not change if `du` is
multiplied and `dv` divided by the same number. -/
theorem Supplements.ExponentialCurve.form_congr {S : SpectralCurve x ℓ A B d}
    {S' : SpectralCurve x' ℓ' A B d'} {c : ℂ} (hc : c ≠ 0) (hdu : S'.du = c • S.du)
    (hℓ : dlog ℓ = c • dlog ℓ') {h n : ℕ} (hn : 2 ≤ 2 * h + n) {p : Fin n → X}
    (hp : ∀ i, p i ∉ S.ramification) (hp' : 2 * h + n = 2 → Function.Injective p) :
    S'.form h n p = S.form h n p := by
  have hcoeff : ∀ (η : X → ℂ) (a : X), chartCoeff (c • η) a = c • chartCoeff η a := fun η a =>
    funext fun z => mul_assoc _ _ _
  have hR : S'.ramification = S.ramification := Finset.ext fun a => by
    have h1 : chartCoeff S'.du a = (fun _ => c) * chartCoeff S.du a := by rw [hdu, hcoeff]; rfl
    rw [S.mem_ramification, S'.mem_ramification]
    show 0 < meromorphicOrderAt (chartCoeff S'.du a) _ ↔
      0 < meromorphicOrderAt (chartCoeff S.du a) _
    rw [h1, meromorphicOrderAt_mul_of_ne_zero analyticAt_const hc]
  have hB : ∀ q r, q ≠ r → S'.bergman q r = S.bergman q r := fun q r h =>
    FurtherTheory.Marking.eq_of_isNormalised S.isNormalised S'.isNormalised h
  induction hL : 2 * h + n using Nat.strong_induction_on generalizing h n with
  | _ L ih =>
  rcases n with _ | n
  · rw [form.eq_1, form.eq_1]
  by_cases h1 : h = 0 ∧ n = 1
  · obtain ⟨rfl, rfl⟩ := h1
    rw [form.eq_3, form.eq_3, hB _ _ ((hp' rfl).ne zero_ne_one)]
  rw [form.eq_4 _ _ _ _ (fun _ h h' => by omega) (fun _ h h' _ => h1 ⟨h, by omega⟩),
    form.eq_4 _ _ _ _ (fun _ h h' => by omega) (fun _ h h' _ => h1 ⟨h, by omega⟩), hR]
  refine Finset.sum_congr rfl fun a ha => residue_congr ?_
  have hσ := S.isDeckInvolution_conj a ha
  have hσ' : IsDeckInvolution (c • chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) (S'.conj a) := by
    rw [← hcoeff, ← hdu]
    exact S'.isDeckInvolution_conj a (hR ▸ ha)
  have hne : Tendsto (S.conj a) (𝓝[≠] (extChartAt 𝓘(ℂ) a a)) (𝓝[≠] (extChartAt 𝓘(ℂ) a a)) := by
    have h2 := hσ.2.1.continuousAt.tendsto
    rw [hσ.1] at h2
    exact tendsto_nhdsWithin_iff.2 ⟨h2.mono_left nhdsWithin_le_nhds,
      hσ.eventually_ne.mono fun z hz => hz.2⟩
  have hF := eventually_symm_notMem ((Set.finite_range p).union S.ramification.finite_toSet) a
  have hpa : p 0 ≠ a := fun h => hp 0 (h ▸ ha)
  have hlim : Tendsto (fun z => (S.conj a z, z)) (𝓝[≠] (extChartAt 𝓘(ℂ) a a))
      (𝓝 (extChartAt 𝓘(ℂ) a a, extChartAt 𝓘(ℂ) a a)) :=
    (hne.mono_right nhdsWithin_le_nhds).prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have htarget := extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a
  filter_upwards [hF, hne.eventually hF, hσ.eventually_ne, mem_nhdsWithin_of_mem_nhds htarget,
    hne.eventually (mem_nhdsWithin_of_mem_nhds htarget), mem_nhdsWithin_of_mem_nhds
      ((isDeckInvolution_smul hc hσ).eventually_eq hσ').eventually_nhds,
    hlim.eventually (eventually_chartIntegral_congr hpa fun q hq => hB (p 0) q hq.symm)]
    with z hz hz' hzσ hzt hzt' hσz hk
  have hσz' : S'.conj a =ᶠ[𝓝 z] S.conj a := hσz
  have hsymm : (extChartAt 𝓘(ℂ) a).symm z ≠ (extChartAt 𝓘(ℂ) a).symm (S.conj a z) := fun h =>
    hzσ.1 ((extChartAt 𝓘(ℂ) a).symm.injOn hzt' hzt h.symm)
  have hdv : chartIntegral S.dv a (S.conj a z) z = c * chartIntegral S'.dv a (S.conj a z) z := by
    show chartIntegral (dlog ℓ) a _ _ = c * chartIntegral (dlog ℓ') a _ _
    rw [hℓ, chartIntegral, chartIntegral, hcoeff, mul_left_comm]
    exact congrArg _ (intervalIntegral.integral_const_mul c _)
  have hker : S'.kernel a (p 0) z = S.kernel a (p 0) z := by
    rw [SpectralCurve.kernel, SpectralCurve.kernel, hσz'.self_of_nhds, hk, hdu, hcoeff, hdv,
      Pi.smul_apply, smul_eq_mul]
    ring_nf
  rw [hker, hσz'.deriv_eq, hσz'.self_of_nhds]
  refine congrArg (S.kernel a (p 0) z * deriv (S.conj a) z * ·) (chartCoeff₂_congr ?_)
  have hmem : ∀ {q : X}, q ∉ Set.range p ∪ S.ramification → q ∉ S.ramification ∧ ∀ i, q ≠ p i :=
    fun h => ⟨fun h' => h (Or.inr h'), fun i h' => h (Or.inl ⟨i, h'.symm⟩)⟩
  obtain ⟨h2, h3⟩ := hmem hz
  obtain ⟨h2', h3'⟩ := hmem hz'
  generalize (extChartAt 𝓘(ℂ) a).symm z = q at h2 h3 hsymm
  generalize (extChartAt 𝓘(ℂ) a).symm (S.conj a z) = q' at h2' h3' hsymm
  have hsub : ∀ (k : ℕ) (J : Finset (Fin n)) (r : X), r ∉ S.ramification → (∀ i, r ≠ p i) →
      2 * k + (J.card + 1) < L → 2 ≤ 2 * k + (J.card + 1) →
        S'.form k (J.card + 1) (Fin.cons r (J.subtuple (Fin.tail p))) =
          S.form k (J.card + 1) (Fin.cons r (J.subtuple (Fin.tail p))) :=
    fun k J r hr hr' hL h => ih _ hL h (Fin.cases hr fun i => hp _) (fun h => by
      have : Subsingleton (Fin J.card) := Fin.subsingleton_iff_le_one.2 (by omega)
      exact Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hr' _ hi.symm,
        Function.injective_of_subsingleton _⟩) rfl
  congr 1
  · split_ifs with h0
    · rfl
    · refine ih _ (by omega) (by omega) (Fin.cases h2 (Fin.cases h2' fun i => hp _))
        (fun h => ?_) rfl
      obtain rfl : n = 0 := by omega
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      exact Fin.cons_injective_iff.2
        ⟨fun ⟨i, hi⟩ => hsymm (by rw [← hi, Fin.fin_one_eq_zero i]; rfl),
          Function.injective_of_subsingleton _⟩
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun J _ => ?_
    split_ifs with h0
    · rfl
    · have hk := k.isLt
      have hJ : J.card + Jᶜ.card = n := by simp
      rw [hsub _ _ _ h2 h3 (by omega) (by omega), hsub _ _ _ h2' h3' (by omega) (by omega)]

/-- The forms do not change if `dlog x` is multiplied and `dlog ℓ` divided by the same number. -/
theorem EynardOrantin.SpectralCurve.form_congr {S : SpectralCurve x ℓ A B d}
    {S' : SpectralCurve x' ℓ' A B d} {c : ℂ} (hc : c ≠ 0) (hx : dlog x' = c • dlog x)
    (hℓ : dlog ℓ = c • dlog ℓ') {h n : ℕ} (hn : 2 ≤ 2 * h + n) {p : Fin n → X}
    (hp : ∀ i, p i ∉ S.ramification) (hp' : 2 * h + n = 2 → Function.Injective p) :
    S'.form h n p = S.form h n p := by
  refine Supplements.ExponentialCurve.form_congr hc (funext fun q => ?_) hℓ hn hp hp'
  show dlog x' q / d = c * (dlog x q / d)
  rw [hx, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
