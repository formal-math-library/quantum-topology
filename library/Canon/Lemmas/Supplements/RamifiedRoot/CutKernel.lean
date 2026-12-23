/-
The non-perturbative kernel of paths that are cut at a regular base point.
-/
import Canon.Lemmas.Checks.RiemannTheta
import Canon.Lemmas.FurtherTheory.FinitePart.Basic
import Canon.Lemmas.FurtherTheory.LogCurve.Marking
import Canon.Lemmas.FurtherTheory.NonperturbativeKernel
import Canon.Lemmas.FurtherTheory.RamifiedRoot.PrimeFactor
import Canon.Lemmas.Supplements.RamifiedRoot.Involution
import Canon.Lemmas.Supplements.RamifiedRoot.PathKernel
import Canon.Lemmas.FurtherNotions.InversionForms
import Canon.Lemmas.StatementNotions.EynardOrantin.Exists

/-!
# Paths from a regular base point

If the base point of a path is no ramification point, then the number of the non-perturbative kernel
of the path from its point at the time `s` on tends to that of the whole path, as `s` tends to `0`.

## Main results

* `Supplements.RamifiedRoot.tendsto_integral_square`: integrals over squares.
* `Supplements.RamifiedRoot.tendsto_nonperturbativeKernel_cut`: the number of the kernel.
-/

noncomputable section

open Filter Set TopologicalRecursion FurtherTheory RiemannSurface
open scoped Topology Manifold ContDiff

namespace Supplements.RamifiedRoot

/-- If a function on the square without its diagonal has a limit at each point of the square, then
it has a continuous extension. -/
theorem exists_continuous_eq_offDiag {F : ℝ → ℝ → ℂ}
    (h : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      ∃ c, Tendsto (fun x : ℝ × ℝ => F x.1 x.2) (𝓝[(Icc 0 1).offDiag] (a, b)) (𝓝 c)) :
    ∃ R : ℝ → ℝ → ℂ, Continuous (Function.uncurry R) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≠ b → R a b = F a b := by
  set f : ℝ × ℝ → ℂ := fun x => F x.1 x.2
  set D : Set (ℝ × ℝ) := (Icc 0 1).offDiag
  have hD : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ closure D := fun x hx => by
    have h1 : x.1 ∈ closure (Icc (0 : ℝ) 1 \ {x.1}) :=
      mem_closure_iff_clusterPt.2 (accPt_principal_iff_clusterPt.1
        (isPreconnected_Icc.preperfect_of_nontrivial
          ⟨0, left_mem_Icc.2 zero_le_one, 1, right_mem_Icc.2 zero_le_one, zero_ne_one⟩ _ hx.1))
    rcases eq_or_ne x.1 x.2 with h2 | h2
    · have h3 := map_mem_closure (t := D) (f := fun b => (x.1, b)) (by fun_prop) h1
        fun b hb => ⟨hx.1, hb.1, Ne.symm hb.2⟩
      rwa [show x = (x.1, x.1) from Prod.ext rfl h2.symm]
    · exact subset_closure ⟨hx.1, hx.2, h2⟩
  have h1 : ContinuousOn (extendFrom D f) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_extendFrom hD fun x hx => h x.1 hx.1 x.2 hx.2
  refine ⟨fun a b => extendFrom D f (projIcc 0 1 zero_le_one a, projIcc 0 1 zero_le_one b),
    h1.comp_continuous (f := fun x : ℝ × ℝ =>
      ((projIcc 0 1 zero_le_one x.1 : ℝ), (projIcc 0 1 zero_le_one x.2 : ℝ))) (by fun_prop)
      fun x => ⟨Subtype.coe_prop _, Subtype.coe_prop _⟩, fun a ha b hb hab => ?_⟩
  obtain ⟨c, hc⟩ := h a ha b hb
  have hx : (a, b) ∈ D := ⟨ha, hb, hab⟩
  simp only [projIcc_of_mem _ ha, projIcc_of_mem _ hb]
  rw [extendFrom_eq (subset_closure hx) hc]
  exact tendsto_nhds_unique (hc.mono_left (pure_le_nhdsWithin hx)) (tendsto_pure_nhds f (a, b))

/-- The integrals of the extension. -/
theorem integral_eq_of_eq_offDiag {F R : ℝ → ℝ → ℂ}
    (h : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≠ b → R a b = F a b) {a s t : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ b in s..t, R a b = ∫ b in s..t, F a b := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton a)]
    with b hba hb
  exact h a ha b (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hb)) (Ne.symm hba)

/-- If a function on the square without its diagonal has a limit at each point of the square, then
its integrals over the squares `[s, t]²` are continuous in `s` and `t`. -/
theorem continuousOn_integral_square_offDiag {F : ℝ → ℝ → ℂ}
    (h : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      ∃ c, Tendsto (fun x : ℝ × ℝ => F x.1 x.2) (𝓝[(Icc 0 1).offDiag] (a, b)) (𝓝 c)) :
    ContinuousOn (fun x : ℝ × ℝ => ∫ a in x.1..x.2, ∫ b in x.1..x.2, F a b)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨R, hR, hRF⟩ := exists_continuous_eq_offDiag h
  exact (continuous_integral_square hR).continuousOn.congr fun x hx =>
    intervalIntegral.integral_congr fun a ha =>
      (integral_eq_of_eq_offDiag hRF (uIcc_subset_Icc hx.1 hx.2 ha) hx.1 hx.2).symm

/-- If a function on the square without its diagonal has a limit at each point of the square, then
its integrals over the squares `[s, 1]²` tend to that over `[0, 1]²`. -/
theorem tendsto_integral_square {F : ℝ → ℝ → ℂ} (h : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
    ∃ c, Tendsto (fun x : ℝ × ℝ => F x.1 x.2) (𝓝[(Icc 0 1).offDiag] (a, b)) (𝓝 c)) :
    Tendsto (fun s => ∫ a in s..1, ∫ b in s..1, F a b) (𝓝[>] 0)
      (𝓝 (∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, F a b)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h2 : Continuous fun s : ℝ => (s, (1 : ℝ)) := by fun_prop
  have h3 : Tendsto (fun s : ℝ => (s, (1 : ℝ))) (𝓝[>] 0)
      (𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (0, 1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(h2.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    exact ⟨⟨hs.1.le, hs.2.le⟩, h1⟩
  exact (continuousOn_integral_square_offDiag h (0, 1) ⟨h0, h1⟩).tendsto.comp h3

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B} {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {σ : X → X} {vA vB : Fin g → ℝ → ℂ} {γ δ : ℝ → X} {v w : ℝ → ℂ}

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- The integral of a form in two points over two paths. -/
theorem iteratedIntegral_pair (K : X → X → ℂ) (γ δ : ℝ → X) :
    iteratedIntegral 2 ![γ, δ] (fun p => K (p 0) (p 1)) =
      ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, formAlong (fun p => formAlong (K p) δ b) γ a :=
  intervalIntegral.integral_congr fun a _ =>
    (intervalIntegral.integral_mul_const (velocity γ a) _).symm

variable (S γ δ) in
/-- The factor of two paths made of prime forms. -/
theorem primeFactor_pair : primeFactor S ![γ, δ] =
    Complex.exp (∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1,
      formAlong (fun p => formAlong (S.bergman p) δ b) γ a) *
        (limUnder (𝓝[>] 0) (fun ε => inversePrimeForm S γ ε (1 - ε)) *
          limUnder (𝓝[>] 0) (fun ε => inversePrimeForm S δ ε (1 - ε))) := by
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [← iteratedIntegral_pair, primeFactor, Fin.prod_univ_two, Fin.prod_univ_two, h0, h1,
    Finset.prod_singleton, Finset.prod_empty, mul_one]
  rfl

/-- The prime form of two distinct points of a path is continuous in them, if `u` is a coordinate
along the path. -/
theorem tendsto_inversePrimeForm_of_tendsto (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (hi : InjOn γ (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (chartCoeff S.du (γ t))
      (extChartAt 𝓘(ℂ) (γ t) (γ t)) ∧ S.du (γ t) ≠ 0)
    (hu : InjOn (fun s => ∫ t in (0 : ℝ)..s, formAlong S.du γ t) (Icc 0 1))
    {l : Filter ℝ} {p q : ℝ → ℝ} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a ≠ b) (hp : Tendsto p l (𝓝 a)) (hq : Tendsto q l (𝓝 b))
    (h : ∀ᶠ s in l, p s ∈ Icc (0 : ℝ) 1 ∧ q s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun s => inversePrimeForm S γ (p s) (q s)) l (𝓝 (inversePrimeForm S γ a b)) := by
  have hK : Tendsto (fun s => (p s, q s)) l (𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (a, b)) :=
    tendsto_nhdsWithin_iff.2 ⟨hp.prodMk_nhds hq, h.mono fun _ hs => ⟨hs.1, hs.2⟩⟩
  have h1 : IntervalIntegrable (formAlong S.du γ) MeasureTheory.volume 0 1 :=
    (continuousOn_formAlong hγ fun t ht => (hd t ht).1).intervalIntegrable_of_Icc zero_le_one
  have h2 : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (formAlong S.du γ) MeasureTheory.volume 0 s := fun hs =>
    h1.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hs))
  have h3 : ContinuousOn (fun s => ∫ t in (0 : ℝ)..s, formAlong S.du γ t) (Icc 0 1) :=
    (intervalIntegral.continuousOn_primitive_interval' h1 left_mem_uIcc).mono Icc_subset_uIcc
  have h4 : Tendsto (fun s => ∫ t in (p s)..(q s), formAlong S.du γ t) l
      (𝓝 (∫ t in a..b, formAlong S.du γ t)) := by
    rw [← intervalIntegral.integral_interval_sub_left (h2 hb) (h2 ha)]
    refine Tendsto.congr' ?_ (((h3 b hb).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hq, h.mono fun _ hs => hs.2⟩)).sub ((h3 a ha).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hp, h.mono fun _ hs => hs.1⟩)))
    filter_upwards [h] with s hs
    exact intervalIntegral.integral_interval_sub_left (h2 hs.2) (h2 hs.1)
  have h5 := (continuousOn_integral_square_offDiag
    (F := fun a b => formAlong (fun p => formAlong (S.bergman p) γ b) γ a -
      formAlong S.du γ a * formAlong S.du γ b / (∫ r in b..a, formAlong S.du γ r) ^ 2)
    (fun _ ha _ hb => exists_tendsto_kernel_sub S.isNormalised hγ hi hd hu ha hb)
    (a, b) ⟨ha, hb⟩).tendsto.comp hK
  have h6 : ∫ t in a..b, formAlong S.du γ t ≠ 0 := fun h0 => hab (hu ha hb (sub_eq_zero.1
    ((intervalIntegral.integral_interval_sub_left (h2 hb) (h2 ha)).trans h0)).symm)
  unfold inversePrimeForm
  exact (h5.div_const 2).cexp.div h4 h6

/-- The prime form of the end points of a path, if `u` is a coordinate along the path. -/
theorem limUnder_inversePrimeForm_eq (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hi : InjOn γ (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (chartCoeff S.du (γ t))
      (extChartAt 𝓘(ℂ) (γ t) (γ t)) ∧ S.du (γ t) ≠ 0)
    (hu : InjOn (fun s => ∫ t in (0 : ℝ)..s, formAlong S.du γ t) (Icc 0 1)) :
    limUnder (𝓝[>] 0) (fun ε => inversePrimeForm S γ ε (1 - ε)) = inversePrimeForm S γ 0 1 := by
  have h1 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℝ => 1 - s) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using h1.const_sub 1
  have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Icc (0 : ℝ) 1 ∧ 1 - s ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    exact ⟨⟨hs.1.le, hs.2.le⟩, sub_nonneg.2 hs.2.le, sub_le_self 1 hs.1.le⟩
  have h4 : Tendsto (fun ε => inversePrimeForm S γ ε (1 - ε)) (𝓝[>] 0)
      (𝓝 (inversePrimeForm S γ 0 1)) :=
    tendsto_inversePrimeForm_of_tendsto hγ hi hd hu (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) zero_ne_one h1 h2 h3
  exact h4.limUnder_eq

/-- As the base points of two disjoint paths move along them, the factor made of prime forms is
continuous, if `u` is a coordinate along each path. -/
theorem tendsto_primeFactor_cut (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) (hi : InjOn γ (Icc 0 1)) (hi' : InjOn δ (Icc 0 1))
    (hγδ : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, γ a ≠ δ b)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (chartCoeff S.du (γ t))
      (extChartAt 𝓘(ℂ) (γ t) (γ t)) ∧ S.du (γ t) ≠ 0)
    (hd' : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (chartCoeff S.du (δ t))
      (extChartAt 𝓘(ℂ) (δ t) (δ t)) ∧ S.du (δ t) ≠ 0)
    (hu : InjOn (fun s => ∫ t in (0 : ℝ)..s, formAlong S.du γ t) (Icc 0 1))
    (hu' : InjOn (fun s => ∫ t in (0 : ℝ)..s, formAlong S.du δ t) (Icc 0 1)) :
    Tendsto (fun s => primeFactor S ![cut s γ, cut s δ]) (𝓝[>] 0) (𝓝 (primeFactor S ![γ, δ])) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e1 := tendsto_integral_square
    (F := fun a b => formAlong (fun q => formAlong (S.bergman q) δ b) γ a) fun a ha b hb =>
      ⟨_, (continuousAt_formAlong_formAlong S.isNormalised hγ hδ
        (hγδ a ha b hb)).tendsto.mono_left nhdsWithin_le_nhds⟩
  have h2 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have h3 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  have h4 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    exact ⟨⟨hs.1.le, hs.2.le⟩, h1⟩
  have e2 : Tendsto (fun s => inversePrimeForm S γ s 1) (𝓝[>] 0)
      (𝓝 (inversePrimeForm S γ 0 1)) :=
    tendsto_inversePrimeForm_of_tendsto hγ hi hd hu h0 h1 zero_ne_one h2 h3 h4
  have e3 : Tendsto (fun s => inversePrimeForm S δ s 1) (𝓝[>] 0)
      (𝓝 (inversePrimeForm S δ 0 1)) :=
    tendsto_inversePrimeForm_of_tendsto hδ hi' hd' hu' h0 h1 zero_ne_one h2 h3 h4
  rw [primeFactor_pair, limUnder_inversePrimeForm_eq hγ hi hd hu,
    limUnder_inversePrimeForm_eq hδ hi' hd' hu']
  refine Tendsto.congr' ?_ (e1.cexp.mul (e2.mul e3))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have h5 : Tendsto (fun _ : ℝ => s) (𝓝[<] 1) (𝓝 s) := tendsto_const_nhds
  have h6 : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_right nhdsWithin_le_nhds
  have h7 : ∀ᶠ t : ℝ in 𝓝[<] 1, s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact ⟨hs', ht.1.le, ht.2.le⟩
  have e4 : Tendsto (inversePrimeForm S γ s) (𝓝[<] 1) (𝓝 (inversePrimeForm S γ s 1)) :=
    tendsto_inversePrimeForm_of_tendsto hγ hi hd hu hs' h1 hs.2.ne h5 h6 h7
  have e5 : Tendsto (inversePrimeForm S δ s) (𝓝[<] 1) (𝓝 (inversePrimeForm S δ s 1)) :=
    tendsto_inversePrimeForm_of_tendsto hδ hi' hd' hu' hs' h1 hs.2.ne h5 h6 h7
  exact (primeFactor_cut S hs e4 e5).symm

/-- As the base points of two disjoint paths move along them, the number of the kernel is
continuous, if `u` is a coordinate along each path. -/
theorem tendsto_nonperturbativeKernel_cut_pair (hη : IsPeriodData A B η τ)
    (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)) (hv : IsLogBranch ℓ γ v)
    (hw : IsLogBranch ℓ δ w) (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) (hi : InjOn γ (Icc 0 1)) (hi' : InjOn δ (Icc 0 1))
    (hγδ : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, γ a ≠ δ b)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (chartCoeff S.du (γ t))
      (extChartAt 𝓘(ℂ) (γ t) (γ t)) ∧ S.du (γ t) ≠ 0)
    (hd' : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (chartCoeff S.du (δ t))
      (extChartAt 𝓘(ℂ) (δ t) (δ t)) ∧ S.du (δ t) ≠ 0)
    (hu : InjOn (fun s => ∫ t in (0 : ℝ)..s, formAlong S.du γ t) (Icc 0 1))
    (hu' : InjOn (fun s => ∫ t in (0 : ℝ)..s, formAlong S.du δ t) (Icc 0 1)) (μ ν : Fin g → ℂ)
    (ħ : ℂ) :
    Tendsto (fun s => (nonperturbativeKernel S (γ := ![cut s γ, cut s δ])
      (v := ![cut s v, cut s w]) h (Fin.forall_fin_two.2
        ⟨isLogBranch_cut hv s, isLogBranch_cut hw s⟩) μ ν ħ).1) (𝓝[>] 0)
      (𝓝 (nonperturbativeKernel S (γ := ![γ, δ]) (v := ![v, w]) h
        (Fin.forall_fin_two.2 ⟨hv, hw⟩) μ ν ħ).1) := by
  have e1 := (tendsto_integral ((hv.1.fun_mul (continuousOn_formAlong hγ
    fun t ht => (hd t ht).1)).intervalIntegrable_of_Icc zero_le_one)).add
      (tendsto_integral ((hw.1.fun_mul (continuousOn_formAlong hδ
        fun t ht => (hd' t ht).1)).intervalIntegrable_of_Icc zero_le_one))
  have e2 : Tendsto (fun s i => (∫ t in s..1, formAlong (η i) γ t) +
      ∫ t in s..1, formAlong (η i) δ t) (𝓝[>] (0 : ℝ))
        (𝓝 fun i => integralAlong (η i) γ + integralAlong (η i) δ) :=
    tendsto_pi_nhds.2 fun i => (tendsto_integral ((continuousOn_formAlong hγ
      fun t _ => hη.holomorphic i _).intervalIntegrable_of_Icc zero_le_one)).add
        (tendsto_integral ((continuousOn_formAlong hδ
          fun t _ => hη.holomorphic i _).intervalIntegrable_of_Icc zero_le_one))
  simp only [nonperturbativeKernel, Prod.fst_mul]
  refine Tendsto.mul_const _ ?_
  simp only [partitionFunction, normalisedForm_eq S hη, Marking.periodMatrix_eq hη,
    Fin.sum_univ_two, Pi.zero_apply, zero_div, add_zero, zero_add]
  set ζ := thetaArgument τ (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t)
    (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t) ħ
  have e3 := ((Checks.RiemannTheta.differentiable_thetaWithCharacteristic
    (Marking.isSymm_and_posDef hη).2 μ ν).continuous.tendsto _).comp (e2.const_add ζ)
  refine Tendsto.congr' ?_ (((e1.div_const ħ).cexp.mul
    (tendsto_primeFactor_cut hγ hδ hi hi' hγδ hd hd' hu hu')).mul e3)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  simp only [Function.comp_apply, ← integralAlong_cut hs', ← integral_mul_formAlong_cut hs']
  rfl

/-- The form `du` is analytic where `x` is holomorphic and not zero. -/
theorem analyticAt_du {p : X} (hx : AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) p).symm)
    (extChartAt 𝓘(ℂ) p p)) (h0 : x p ≠ 0) :
    AnalyticAt ℂ (chartCoeff S.du p) (extChartAt 𝓘(ℂ) p p) :=
  ((hx.deriv.div hx (by rwa [Function.comp_apply, extChartAt_to_inv])).div_const
    (c := (2 : ℕ))).congr (EynardOrantin.chartCoeff_du x p).symm

/-- Its zeros there are ramification points. -/
theorem du_ne_zero {p : X} (hx : AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) p).symm)
    (extChartAt 𝓘(ℂ) p p)) (h0 : x p ≠ 0) (hp : p ∉ S.ramification) : S.du p ≠ 0 := fun h =>
  hp ((S.mem_ramification p).2 ((EynardOrantin.meromorphicOrderAt_pos_iff
    (analyticAt_du (S := S) hx h0)).2 ((chartCoeff_self _ p).trans h)))

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- A holomorphic map is real analytic. -/
theorem contMDiff_real (h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω σ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω σ := fun q =>
  contMDiffAt_iff.2 ⟨(contMDiffAt_iff.1 (h q)).1, (contMDiffAt_iff.1 (h q)).2.restrict_scalars ℝ⟩

/-- The involution preserves the set of points where `x` is holomorphic and not zero. -/
theorem analyticAt_involution (S : EynardOrantin.SpectralCurve x ℓ A B) (hσ : IsInversion x ℓ σ)
    {p : X} (hx : AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p))
    (h0 : x p ≠ 0) : AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) (σ p)).symm)
      (extChartAt 𝓘(ℂ) (σ p) (σ p)) ∧ x (σ p) ≠ 0 := by
  have h1 : ContinuousAt x p := (ContinuousAt.comp (g := x ∘ (extChartAt 𝓘(ℂ) p).symm)
    (f := extChartAt 𝓘(ℂ) p) hx.continuousAt (continuousAt_extChartAt p)).congr
      (FurtherNotions.InversionForms.comp_eventuallyEq (f := x) (γ := id) continuousAt_id).symm
  have h2 : x = fun q => (x (σ q))⁻¹ := funext fun q => by rw [hσ.map_x, inv_inv]
  have h3 : ContinuousAt (fun q => (x (σ q))⁻¹) (σ p) := by
    refine (ContinuousAt.comp (g := x) (f := σ) ?_ hσ.contMDiff.continuous.continuousAt).inv₀ ?_
    all_goals simpa only [hσ.involutive p, Function.comp_apply]
  rw [← h2] at h3
  refine ⟨(S.meromorphic (σ p)).1.analyticAt (ContinuousAt.comp (g := x) ?_
    (continuousAt_extChartAt_symm _)), ?_⟩
  · rwa [extChartAt_to_inv]
  · rw [hσ.map_x]
    exact inv_ne_zero h0

/-- The involution preserves the set of ramification points. -/
theorem du_involution_ne_zero (hσ : IsInversion x ℓ σ) {p : X}
    (hx : AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) (h0 : x p ≠ 0)
    (hp : S.du p ≠ 0) : S.du (σ p) ≠ 0 := by
  obtain ⟨c, rfl, hc, hd⟩ : ∃ c : ℝ → X, c 0 = p ∧ ContinuousAt c 0 ∧
      HasDerivAt (extChartAt 𝓘(ℂ) p ∘ c) 1 0 := by
    have h1 : Continuous fun s : ℝ => extChartAt 𝓘(ℂ) p p + (s : ℂ) := by fun_prop
    have h2 : Tendsto (fun s : ℝ => extChartAt 𝓘(ℂ) p p + (s : ℂ)) (𝓝 0)
        (𝓝 (extChartAt 𝓘(ℂ) p p)) := h1.tendsto' _ _ (by simp)
    have h3 : HasDerivAt (fun s : ℝ => extChartAt 𝓘(ℂ) p p + (s : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add (extChartAt 𝓘(ℂ) p p)
    refine ⟨fun s => (extChartAt 𝓘(ℂ) p).symm (extChartAt 𝓘(ℂ) p p + (s : ℂ)), by simp, ?_,
      h3.congr_of_eventuallyEq ?_⟩
    · refine ContinuousAt.comp (g := (extChartAt 𝓘(ℂ) p).symm) ?_ h1.continuousAt
      simpa using continuousAt_extChartAt_symm (I := 𝓘(ℂ)) p
    · filter_upwards [h2.eventually (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) p)] with s hs
      exact (extChartAt 𝓘(ℂ) p).right_inv hs
  have h1 := FurtherNotions.InversionForms.formAlong_dlog_comp hσ hx.differentiableAt h0 hc
    hd.differentiableAt
  intro h
  refine hp ?_
  have h2 : dlog x (σ (c 0)) = 0 := by simpa [EynardOrantin.SpectralCurve.du] using h
  have h3 : velocity c 0 = 1 := hd.deriv
  rw [formAlong, Function.comp_apply, h2, zero_mul, formAlong, h3, mul_one, zero_eq_neg] at h1
  rw [EynardOrantin.SpectralCurve.du, h1, zero_div]

/-- **A regular base point.** Let `γ` be an embedded path that misses its image under the involution
`σ` and the ramification points, the zeros and the poles of `x`, and let `u` be injective along `γ`.
As the base point of the path moves along it towards its start, the number of the kernel of the path
and its image tends to that of the whole paths. -/
theorem tendsto_nonperturbativeKernel_cut (hη : IsPeriodData A B η τ) (hσ : IsInversion x ℓ σ)
    (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)) (hv : IsLogBranch ℓ γ v)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hi : InjOn γ (Icc 0 1))
    (hσγ : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, γ a ≠ σ (γ b))
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (x ∘ (extChartAt 𝓘(ℂ) (γ t)).symm)
      (extChartAt 𝓘(ℂ) (γ t) (γ t)) ∧ x (γ t) ≠ 0)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ S.ramification)
    (hu : InjOn (fun s => ∫ t in (0 : ℝ)..s, formAlong S.du γ t) (Icc 0 1)) (μ ν : Fin g → ℂ)
    (ħ : ℂ) :
    Tendsto (fun s => (nonperturbativeKernel S (γ := ![cut s γ, σ ∘ cut s γ])
      (v := ![cut s v, -cut s v]) h (Fin.forall_fin_two.2
        ⟨isLogBranch_cut hv s, (isLogBranch_cut hv s).neg hσ⟩) μ ν ħ).1) (𝓝[>] 0)
      (𝓝 (nonperturbativeKernel S (γ := ![γ, σ ∘ γ]) (v := ![v, -v]) h
        (Fin.forall_fin_two.2 ⟨hv, hv.neg hσ⟩) μ ν ħ).1) := by
  refine tendsto_nonperturbativeKernel_cut_pair hη h hv (hv.neg hσ) hγ
    (((contMDiff_real hσ.contMDiff).of_le (by simp)).comp hγ) hi
    (hσ.involutive.injective.comp_injOn hi) hσγ
    (fun t ht => ⟨analyticAt_du (hx t ht).1 (hx t ht).2, du_ne_zero (hx t ht).1 (hx t ht).2
      (ha t ht)⟩) (fun t ht => ?_) hu (fun s hs s' hs' h => hu hs hs' ?_) μ ν ħ
  · obtain ⟨h1, h2⟩ := analyticAt_involution S hσ (hx t ht).1 (hx t ht).2
    exact ⟨analyticAt_du h1 h2, du_involution_ne_zero hσ (hx t ht).1 (hx t ht).2
      (du_ne_zero (hx t ht).1 (hx t ht).2 (ha t ht))⟩
  · simpa only [formAlong_du_comp hσ hγ, Pi.neg_apply, intervalIntegral.integral_neg, neg_inj]
      using h

end Supplements.RamifiedRoot
