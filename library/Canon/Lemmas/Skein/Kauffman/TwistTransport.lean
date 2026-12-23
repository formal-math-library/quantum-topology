/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.TwistDensity
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The total twist of a family of bands is carried along by local reparametrisations

The twist density of a band is a density on its core: it is multiplied by the speed under a
lengthwise reparametrisation.  So the total twist of a family of bands is the total mass of a
signed measure carried by the cores, and two families of bands have the same total twist as soon
as, away from a closed set on which both densities vanish, their cores are the same subset of
`ℝ³` and the second family is near each point of its cores a lengthwise reparametrisation of a
band of the first.  Nothing is asked about the number of the bands, the way the pieces of the old
bands are distributed among the new ones, or their directions.

## Main results

* `Skein.KauffmanSphere.bbTwist_eq_of_locally_reparam`: the transport of the total twist.
-/

open scoped Manifold ContDiff Topology

open Set MeasureTheory

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- The parameters `s` in the open unit interval at which the curve `c` is outside the set `W`
and passes through a point of the curve `c'` with a parameter in the open unit interval. -/
def sharedParams (W : Set E3) (c c' : ℝ → E3) : Set ℝ :=
  {s | s ∈ Ioo (0 : ℝ) 1 ∧ c s ∉ W ∧ ∃ s' ∈ Ioo (0 : ℝ) 1, c' s' = c s}

/-- Two numbers of the open unit interval which differ by an integer are equal. -/
theorem eq_of_mem_Ioo_of_eq_add_intCast {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) {k : ℤ} (h : s' = s + k) : s' = s := by
  have h1 : (k : ℝ) < 1 := by linarith [hs.1, hs'.2]
  have h2 : (-1 : ℝ) < k := by linarith [hs.2, hs'.1]
  have h3 : k < 1 := by exact_mod_cast h1
  have h4 : -1 < k := by exact_mod_cast h2
  have h5 : k = 0 := by omega
  rw [h, h5]
  simp

/-- A curve of period `1` takes the same value at two parameters which differ by an integer. -/
theorem curve_add_intCast {c : ℝ → E3} (hper : ∀ s, c (s + 1) = c s) (s : ℝ) (k : ℤ) :
    c (s + k) = c s := by
  have h : Function.Periodic c 1 := hper
  simpa using h.int_mul k s

/-- The set of the shared parameters of two closed curves is measurable. -/
theorem measurableSet_sharedParams {W : Set E3} (hW : IsClosed W) {c c' : ℝ → E3}
    (hc : Continuous c) (hc' : Continuous c') (hper' : ∀ s, c' (s + 1) = c' s)
    (hinj' : ∀ s s', c' s = c' s' → ∃ k : ℤ, s' = s + k) :
    MeasurableSet (sharedParams W c c') := by
  have e : sharedParams W c c' =
      Ioo (0 : ℝ) 1 ∩ (c ⁻¹' W)ᶜ ∩ (c ⁻¹' (c' '' Icc (0 : ℝ) 1) \ c ⁻¹' {c' 0}) := by
    ext s
    simp only [sharedParams, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage, mem_sdiff,
      mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨hs, hsW, s', hs', h⟩
      refine ⟨⟨hs, hsW⟩, ⟨s', ⟨hs'.1.le, hs'.2.le⟩, h⟩, fun h0 => ?_⟩
      obtain ⟨k, hk⟩ := hinj' s' 0 (h.trans h0)
      have h1 : (k : ℝ) < 0 := by linarith [hs'.1]
      have h2 : (-1 : ℝ) < k := by linarith [hs'.2]
      have h3 : k < 0 := by exact_mod_cast h1
      have h4 : -1 < k := by exact_mod_cast h2
      omega
    · rintro ⟨⟨hs, hsW⟩, ⟨s', hs', h⟩, h0⟩
      refine ⟨hs, hsW, s', ⟨lt_of_le_of_ne hs'.1 fun h1 => h0 ?_,
        lt_of_le_of_ne hs'.2 fun h1 => h0 ?_⟩, h⟩
      · rw [← h, ← h1]
      · rw [← h, h1, ← hper' 0, zero_add]
  rw [e]
  refine (measurableSet_Ioo.inter (hW.preimage hc).measurableSet.compl).inter ?_
  exact (((isCompact_Icc.image hc').isClosed.preimage hc).measurableSet).diff
    ((isClosed_singleton.preimage hc).measurableSet)

/-- The integral of a function over the open unit interval, along a closed curve `c i` of a
family of pairwise disjoint simple closed curves, is the sum of its integrals over the sets of
the parameters shared with the curves of a second such family, when the two families fill the
same set away from a closed set `W` and the function vanishes where the curve is in `W`. -/
theorem setIntegral_Ioo_eq_sum_sharedParams {n n' : ℕ} {c : Fin n → ℝ → E3}
    {c' : Fin n' → ℝ → E3} (hc : ∀ i, Continuous (c i)) (hc' : ∀ i', Continuous (c' i'))
    (hper' : ∀ i' s, c' i' (s + 1) = c' i' s)
    (hinj : ∀ i j s s', c i s = c j s' → i = j ∧ ∃ k : ℤ, s' = s + k)
    (hinj' : ∀ i j s s', c' i s = c' j s' → i = j ∧ ∃ k : ℤ, s' = s + k)
    {W : Set E3} (hW : IsClosed W)
    (hcore : ∀ x, x ∉ W → (∃ i s, c i s = x) → ∃ i' s', c' i' s' = x)
    (i : Fin n) {f : ℝ → ℝ} (hf0 : ∀ s, c i s ∈ W → f s = 0)
    (hfint : ∀ i', IntegrableOn f (sharedParams W (c i) (c' i'))) :
    ∫ s in Ioo (0 : ℝ) 1, f s = ∑ i', ∫ s in sharedParams W (c i) (c' i'), f s := by
  have hmeas : ∀ i', MeasurableSet (sharedParams W (c i) (c' i')) := fun i' =>
    measurableSet_sharedParams hW (hc i) (hc' i') (hper' i') fun s s' h => (hinj' i' i' s s' h).2
  have hdisj : Pairwise (Function.onFun Disjoint fun i' => sharedParams W (c i) (c' i')) := by
    intro i' j' hij
    refine Set.disjoint_left.2 fun s hs hs' => hij ?_
    obtain ⟨-, -, s₁, -, h₁⟩ := hs
    obtain ⟨-, -, s₂, -, h₂⟩ := hs'
    exact (hinj' i' j' s₁ s₂ (h₁.trans h₂.symm)).1
  rw [← integral_iUnion_fintype hmeas hdisj hfint]
  have hsub : (⋃ i', sharedParams W (c i) (c' i')) ⊆ Ioo (0 : ℝ) 1 :=
    iUnion_subset fun i' s hs => hs.1
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub ?_
  -- the parameters of the points of `c i` which are the origins of the curves `c' i'`
  have hnull : volume (⋃ i', {s | s ∈ Ioo (0 : ℝ) 1 ∧ c i s = c' i' 0}) = 0 := by
    refine (measure_iUnion_null_iff.2 fun i' => ?_)
    refine Set.Subsingleton.measure_zero (fun s hs s' hs' => ?_) _
    obtain ⟨-, k, hk⟩ := hinj i i s s' (hs.2.trans hs'.2.symm)
    exact (eq_of_mem_Ioo_of_eq_add_intCast hs.1 hs'.1 hk).symm
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with s hs hmem
  by_cases hsW : c i s ∈ W
  · exact hf0 s hsW
  · exfalso
    obtain ⟨i', s', h⟩ := hcore (c i s) hsW ⟨i, s, rfl⟩
    have hfr : c' i' (Int.fract s') = c' i' s' := by
      have h1 := curve_add_intCast (hper' i') s' (-⌊s'⌋)
      rw [← h1, Int.fract]
      congr 1
      push_cast
      ring
    rcases (Int.fract_nonneg s').eq_or_lt with h0 | h0
    · refine hs (mem_iUnion.2 ⟨i', hmem.1, ?_⟩)
      rw [h0, hfr, h]
    · exact hmem.2 (mem_iUnion.2 ⟨i', hmem.1, hsW, Int.fract s', ⟨h0, Int.fract_lt_one s'⟩,
        hfr.trans h⟩)

/-- The parameter in the open unit interval of the point of the closed curve `c` through which
the curve `c'` passes at the parameter `s'` (and `0` if there is none). -/
def sharedParamMap (c c' : ℝ → E3) (s' : ℝ) : ℝ :=
  open Classical in if h : ∃ s ∈ Ioo (0 : ℝ) 1, c s = c' s' then h.choose else 0

/-- The defining property of the parameter map between two closed curves. -/
theorem sharedParamMap_eq {c c' : ℝ → E3} (hinj : ∀ s s', c s = c s' → ∃ k : ℤ, s' = s + k)
    {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (h : c s = c' s') : sharedParamMap c c' s' = s := by
  have hex : ∃ s ∈ Ioo (0 : ℝ) 1, c s = c' s' := ⟨s, hs, h⟩
  rw [sharedParamMap, dif_pos hex]
  obtain ⟨k, hk⟩ := hinj s hex.choose (h.trans hex.choose_spec.2.symm)
  exact eq_of_mem_Ioo_of_eq_add_intCast hs hex.choose_spec.1 hk

/-- The parameter map carries the shared parameters of `c'` onto the shared parameters of `c`. -/
theorem sharedParamMap_image {W : Set E3} {c c' : ℝ → E3}
    (hinj : ∀ s s', c s = c s' → ∃ k : ℤ, s' = s + k) :
    sharedParamMap c c' '' sharedParams W c' c = sharedParams W c c' := by
  ext s
  constructor
  · rintro ⟨s', ⟨hs', hW, s₀, hs₀, h⟩, rfl⟩
    rw [sharedParamMap_eq hinj hs₀ h]
    exact ⟨hs₀, h ▸ hW, s', hs', h.symm⟩
  · rintro ⟨hs, hW, s', hs', h⟩
    exact ⟨s', ⟨hs', h ▸ hW, s, hs, h.symm⟩, sharedParamMap_eq hinj hs h.symm⟩

/-- The parameter map is injective on the shared parameters. -/
theorem sharedParamMap_injOn {W : Set E3} {c c' : ℝ → E3}
    (hinj : ∀ s s', c s = c s' → ∃ k : ℤ, s' = s + k)
    (hinj' : ∀ s s', c' s = c' s' → ∃ k : ℤ, s' = s + k) :
    InjOn (sharedParamMap c c') (sharedParams W c' c) := by
  rintro s₁ ⟨hs₁, -, t₁, ht₁, h₁⟩ s₂ ⟨hs₂, -, t₂, ht₂, h₂⟩ h
  rw [sharedParamMap_eq hinj ht₁ h₁, sharedParamMap_eq hinj ht₂ h₂] at h
  obtain ⟨k, hk⟩ := hinj' s₁ s₂ (by rw [← h₁, ← h₂, h])
  exact (eq_of_mem_Ioo_of_eq_add_intCast hs₁ hs₂ hk).symm

/-- **The total twist is carried along by local reparametrisations.**  Let `b` and `b'` be two
families of bands of `ℝ³` and `W` a closed set such that the twist densities of both families
vanish at the points of the cores in `W`, the cores of the two families fill the same set outside
`W`, and near each point of a core of `b'` outside `W` the family `b'` is a lengthwise
reparametrisation of a band of `b`, possibly turned over across the core.  If the twist densities
of `b` are integrable, the two families have the same total twist. -/
theorem bbTwist_eq_of_locally_reparam {n n' : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {b' : Fin n' → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b)
    (hb' : IsBandFamily 𝓘(ℝ, E3) b') {W : Set E3} (hW : IsClosed W)
    (hint : ∀ i, IntervalIntegrable (twistDensity (b i)) volume 0 1)
    (hcore : ∀ x, x ∉ W → ((∃ i' s', b' i' (s', 0) = x) ↔ ∃ i s, b i (s, 0) = x))
    (hzero : ∀ i s, b i (s, 0) ∈ W → twistDensity (b i) s = 0)
    (hzero' : ∀ i' s', b' i' (s', 0) ∈ W → twistDensity (b' i') s' = 0)
    (hloc : ∀ i' s', b' i' (s', 0) ∉ W → ∃ (i : Fin n) (g : ℝ → ℝ) (e : ℝ), |e| = 1 ∧
      ContDiffAt ℝ ∞ g s' ∧ deriv g s' ≠ 0 ∧
      ∀ᶠ p in 𝓝 ((s', 0) : ℝ × ℝ), b' i' p = b i (g p.1, e * p.2)) :
    bbTwist b' = bbTwist b := by
  obtain ⟨hsm, hper, -, hinj⟩ := isBandFamily_iff_fderiv.1 hb
  obtain ⟨hsm', hper', -, hinj'⟩ := isBandFamily_iff_fderiv.1 hb'
  have hcont : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) := by fun_prop
  -- the cores
  have hc : ∀ i, Continuous fun s => b i (s, 0) := fun i => (hsm i).continuous.comp hcont
  have hc' : ∀ i', Continuous fun s => b' i' (s, 0) := fun i' =>
    (hsm' i').continuous.comp hcont
  have hcinj : ∀ i j s s', b i (s, 0) = b j (s', 0) → i = j ∧ ∃ k : ℤ, s' = s + k :=
    fun i j s s' h => by
      obtain ⟨h1, -, h2⟩ := hinj i j s 0 s' 0 (by simp) (by simp) h
      exact ⟨h1, h2⟩
  have hcinj' : ∀ i j s s', b' i (s, 0) = b' j (s', 0) → i = j ∧ ∃ k : ℤ, s' = s + k :=
    fun i j s s' h => by
      obtain ⟨h1, -, h2⟩ := hinj' i j s 0 s' 0 (by simp) (by simp) h
      exact ⟨h1, h2⟩
  have hshift : ∀ i (s t : ℝ) (k : ℤ), b i (s - k, t) = b i (s, t) := by
    intro i s t k
    have h : Function.Periodic (fun s => b i (s, t)) 1 := fun s => hper i s t
    simpa [sub_eq_add_neg] using h.int_mul (-k) s
  -- the sets of shared parameters and the maps between them
  set A : Fin n' → Fin n → Set ℝ := fun i' i =>
    sharedParams W (fun s => b' i' (s, 0)) (fun s => b i (s, 0)) with hA
  set B : Fin n → Fin n' → Set ℝ := fun i i' =>
    sharedParams W (fun s => b i (s, 0)) (fun s => b' i' (s, 0)) with hB
  set φ : Fin n' → Fin n → ℝ → ℝ := fun i' i =>
    sharedParamMap (fun s => b i (s, 0)) (fun s => b' i' (s, 0)) with hφ
  have hAmeas : ∀ i' i, MeasurableSet (A i' i) := fun i' i =>
    measurableSet_sharedParams hW (hc' i') (hc i) (fun s => hper i s 0)
      fun s s' h => (hcinj i i s s' h).2
  have himage : ∀ i' i, φ i' i '' A i' i = B i i' := fun i' i =>
    sharedParamMap_image fun s s' h => (hcinj i i s s' h).2
  have hinjOn : ∀ i' i, InjOn (φ i' i) (A i' i) := fun i' i =>
    sharedParamMap_injOn (fun s s' h => (hcinj i i s s' h).2)
      fun s s' h => (hcinj' i' i' s s' h).2
  -- the derivative of the parameter map and the two densities
  have hkey : ∀ i' i, ∀ s' ∈ A i' i, HasDerivAt (φ i' i) (deriv (φ i' i) s') s' ∧
      twistDensity (b' i') s' = |deriv (φ i' i) s'| * twistDensity (b i) (φ i' i s') := by
    rintro i' i s' ⟨-, hsW, s, hs, hss⟩
    obtain ⟨i₀, g, e, he, hg, hg', hev⟩ := hloc i' s' hsW
    have h0 : b' i' (s', 0) = b i₀ (g s', 0) := by
      have := hev.self_of_nhds
      simpa using this
    obtain ⟨rfl, k, hk⟩ := hcinj i i₀ s (g s') (hss.trans h0)
    have hgk : g s' - k = s := by rw [hk]; ring
    have hgt : ContDiffAt ℝ ∞ (fun x => g x - k) s' := hg.sub contDiffAt_const
    have hdg : deriv (fun x => g x - k) s' = deriv g s' := by
      rw [deriv_sub_const]
    have hev' : ∀ᶠ p in 𝓝 ((s', 0) : ℝ × ℝ), b' i' p = b i (g p.1 - k, e * p.2) := by
      filter_upwards [hev] with p hp
      rw [hp, hshift]
    have hIoo : ∀ᶠ x in 𝓝 s', g x - k ∈ Ioo (0 : ℝ) 1 := by
      have h1 : ContinuousAt (fun x => g x - k) s' := hgt.continuousAt
      exact h1.eventually
        (show Ioo (0 : ℝ) 1 ∈ 𝓝 (g s' - k) by rw [hgk]; exact Ioo_mem_nhds hs.1 hs.2)
    have heq : φ i' i =ᶠ[𝓝 s'] fun x => g x - k := by
      filter_upwards [hIoo, (hcont.tendsto s').eventually hev'] with x hx hx'
      refine sharedParamMap_eq (fun s s' h => (hcinj i i s s' h).2) hx ?_
      simpa using hx'.symm
    have hφs : φ i' i s' = g s' - k := heq.self_of_nhds
    have hd : HasDerivAt (φ i' i) (deriv g s') s' := by
      have h1 : HasDerivAt (fun x => g x - k) (deriv g s') s' := by
        have := (hgt.differentiableAt (by simp)).hasDerivAt
        rwa [hdg] at this
      exact h1.congr_of_eventuallyEq heq
    rw [hd.deriv]
    refine ⟨hd, ?_⟩
    have h2 := twistDensity_comp (hsm i) he hgt (by rw [hdg]; exact hg') hev'
    rw [h2, hdg, hφs]
  -- integrability
  have hintB : ∀ i i', IntegrableOn (twistDensity (b i)) (B i i') := fun i i' =>
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hint i)).mono_set
      fun s hs => ⟨hs.1.1, hs.1.2.le⟩
  have hintA : ∀ i' i, IntegrableOn (twistDensity (b' i')) (A i' i) := by
    intro i' i
    have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul (hAmeas i' i)
      (fun x hx => (hkey i' i x hx).1.hasDerivWithinAt) (hinjOn i' i)
      (twistDensity (b i))).1 (by rw [himage]; exact hintB i i')
    refine h1.congr_fun (fun x hx => ?_) (hAmeas i' i)
    simp only [smul_eq_mul]
    exact ((hkey i' i x hx).2).symm
  -- the change of variables on each set of shared parameters
  have hchange : ∀ i' i, ∫ s in A i' i, twistDensity (b' i') s =
      ∫ s in B i i', twistDensity (b i) s := by
    intro i' i
    rw [← himage, integral_image_eq_integral_abs_deriv_smul (hAmeas i' i)
      (fun x hx => (hkey i' i x hx).1.hasDerivWithinAt) (hinjOn i' i)]
    refine setIntegral_congr_fun (hAmeas i' i) fun x hx => ?_
    simp only [smul_eq_mul]
    exact (hkey i' i x hx).2
  -- the two decompositions
  have hdec' : ∀ i', ∫ s in (0 : ℝ)..1, twistDensity (b' i') s =
      ∑ i, ∫ s in A i' i, twistDensity (b' i') s := by
    intro i'
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_Ioo_eq_sum_sharedParams hc' hc (fun i s => hper i s 0) hcinj' hcinj hW
      (fun x hx h => (hcore x hx).1 h) i' (fun s hs => hzero' i' s hs) (hintA i')
  have hdec : ∀ i, ∫ s in (0 : ℝ)..1, twistDensity (b i) s =
      ∑ i', ∫ s in B i i', twistDensity (b i) s := by
    intro i
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_Ioo_eq_sum_sharedParams hc hc' (fun i' s => hper' i' s 0) hcinj hcinj' hW
      (fun x hx h => (hcore x hx).2 h) i (fun s hs => hzero i s hs) (hintB i)
  rw [bbTwist, bbTwist, Finset.sum_congr rfl fun i' _ => hdec' i',
    Finset.sum_congr rfl fun i _ => hdec i, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => hchange i' i

end KauffmanSphere

end Skein
