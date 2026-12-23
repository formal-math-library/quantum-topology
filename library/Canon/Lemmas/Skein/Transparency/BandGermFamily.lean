/-
Band germs in families with any number of parameters: being a germ is an open condition.
-/
import Canon.Lemmas.Skein.BandGerm

/-!
# Openness of band germs

The differential of a slice of a smooth map is injective on an open set of parameters, and where it
is injective the map is locally injective on each slice.  With any normed space of parameters
these two facts give: a closed band germ stays one under small deformations, uniformly over a
compact interval of times.

## Main results

* `Skein.eventually_injective_mfderiv_paramSlice`
* `Skein.exists_nhds_injOn_paramSlice`
* `Skein.exists_pos_forall_isBandGerm_deform`: in a family `G d u` of single bands which are germs
  for `d = 0` and `u ∈ [0, 1]`, they are germs for all small `d`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E₂] in
/-- The slice at a parameter of a smooth map of `P × E₂` is smooth. -/
theorem contMDiff_paramSlice {Φ : P × E₂ → M} (hΦ : ContMDiff 𝓘(ℝ, P × E₂) I ∞ Φ) (p : P) :
    ContMDiff 𝓘(ℝ, E₂) I ∞ fun q : E₂ => Φ (p, q) :=
  hΦ.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E₂] in
/-- In a chart of the target the derivative of a slice is the derivative of the whole map
restricted to the second factor. -/
theorem fderiv_extChartAt_comp_paramSlice {Φ : P × E₂ → M}
    (hΦ : ContMDiff 𝓘(ℝ, P × E₂) I ∞ Φ) (y : M) {x : P × E₂}
    (hx : Φ x ∈ (extChartAt I y).source) :
    fderiv ℝ (extChartAt I y ∘ fun q : E₂ => Φ (x.1, q)) x.2 =
      (fderiv ℝ (extChartAt I y ∘ Φ) x).comp (ContinuousLinearMap.inr ℝ P E₂) := by
  have hW : IsOpen (Φ ⁻¹' (extChartAt I y).source) :=
    isOpen_preimage_extChartAt_source hΦ.continuous y
  have hg : DifferentiableAt ℝ (extChartAt I y ∘ Φ) x :=
    ((contDiffOn_extChartAt_comp hΦ y).contDiffAt (hW.mem_nhds hx)).differentiableAt
      (by simp)
  have hι : HasFDerivAt (fun q : E₂ => (x.1, q)) (ContinuousLinearMap.inr ℝ P E₂) x.2 :=
    (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
  exact (HasFDerivAt.comp x.2 (by exact hg.hasFDerivAt) hι).fderiv

omit [FiniteDimensional ℝ P] in
/-- Near a point where the differential of the slice is injective, the differentials of all
slices are injective. -/
theorem eventually_injective_mfderiv_paramSlice {Φ : P × E₂ → M}
    (hΦ : ContMDiff 𝓘(ℝ, P × E₂) I ∞ Φ) {x₀ : P × E₂}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x₀.1, q)) x₀.2)) :
    ∀ᶠ x in 𝓝 x₀, Function.Injective (mfderiv 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x.1, q)) x.2) := by
  set y : M := Φ x₀
  set W : Set (P × E₂) := Φ ⁻¹' (extChartAt I y).source
  have hW : IsOpen W := isOpen_preimage_extChartAt_source hΦ.continuous y
  have hx₀ : x₀ ∈ W := mem_extChartAt_source (I := I) y
  have hcont : ContinuousOn (fun x : P × E₂ =>
      (fderiv ℝ (extChartAt I y ∘ Φ) x).comp (ContinuousLinearMap.inr ℝ P E₂)) W :=
    ((contDiffOn_extChartAt_comp hΦ y).continuousOn_fderiv_of_isOpen hW
      (by simp)).clm_comp continuousOn_const
  have hopen := hcont.isOpen_inter_preimage hW
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := E₂) (F := E))
  have hmem : x₀ ∈ W ∩ (fun x : P × E₂ =>
      (fderiv ℝ (extChartAt I y ∘ Φ) x).comp (ContinuousLinearMap.inr ℝ P E₂)) ⁻¹'
        {L : E₂ →L[ℝ] E | Function.Injective L} := by
    refine ⟨hx₀, ?_⟩
    rw [mem_preimage, mem_ofPred_eq, ← fderiv_extChartAt_comp_paramSlice hΦ y hx₀]
    exact (injective_mfderiv_iff_fderiv_extChartAt_comp (contMDiff_paramSlice hΦ x₀.1) y hx₀).1
      hinj
  filter_upwards [hopen.mem_nhds hmem] with x hx
  obtain ⟨hxW, hxinj⟩ := hx
  rw [mem_preimage, mem_ofPred_eq, ← fderiv_extChartAt_comp_paramSlice hΦ y hxW] at hxinj
  exact (injective_mfderiv_iff_fderiv_extChartAt_comp (contMDiff_paramSlice hΦ x.1) y hxW).2 hxinj

/-- Near a point where the differential of the slice is injective, a smooth map is injective on
each slice: `x ↦ (x.1, Φ x)` is injective on a neighbourhood. -/
theorem exists_nhds_injOn_paramSlice {Φ : P × E₂ → M}
    (hΦ : ContMDiff 𝓘(ℝ, P × E₂) I ∞ Φ) {x₀ : P × E₂}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x₀.1, q)) x₀.2)) :
    ∃ U ∈ 𝓝 x₀, InjOn (fun x : P × E₂ => (x.1, Φ x)) U := by
  set y : M := Φ x₀
  have hW : IsOpen (Φ ⁻¹' (extChartAt I y).source) :=
    isOpen_preimage_extChartAt_source hΦ.continuous y
  have hx₀ : x₀ ∈ Φ ⁻¹' (extChartAt I y).source := mem_extChartAt_source (I := I) y
  set D := fderiv ℝ (extChartAt I y ∘ Φ) x₀ with hD
  have hg : HasStrictFDerivAt (extChartAt I y ∘ Φ) D x₀ :=
    ((contDiffOn_extChartAt_comp hΦ y).contDiffAt (hW.mem_nhds hx₀)).hasStrictFDerivAt (by simp)
  have hG : HasStrictFDerivAt (fun x : P × E₂ => (x.1, (extChartAt I y ∘ Φ) x))
      ((ContinuousLinearMap.fst ℝ P E₂).prod D) x₀ :=
    hasStrictFDerivAt_fst.prodMk hg
  have hslice : Function.Injective (D.comp (ContinuousLinearMap.inr ℝ P E₂)) := by
    rw [hD, ← fderiv_extChartAt_comp_paramSlice hΦ y hx₀]
    exact (injective_mfderiv_iff_fderiv_extChartAt_comp (contMDiff_paramSlice hΦ x₀.1) y hx₀).1
      hinj
  have hDinj : Function.Injective ((ContinuousLinearMap.fst ℝ P E₂).prod D) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨du, dq⟩ hw
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero]
      at hw
    obtain ⟨rfl, hw2⟩ := hw
    have hdq : dq = 0 := hslice (by rw [map_zero]; simpa using hw2)
    rw [hdq]
    rfl
  obtain ⟨U, hU, hUinj⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt hG hDinj
  refine ⟨U, hU, fun a ha b hb hab => hUinj ha hb ?_⟩
  simp only [Prod.mk.injEq] at hab ⊢
  exact ⟨hab.1, by simp only [Function.comp_apply, hab.2]⟩

/-- **Band germs persist under small deformations.**  Let `G d u` be a jointly smooth family of
maps of the strip of period `1`, such that for `d = 0` and `u ∈ [0, 1]` each is the germ of a
band.  For all sufficiently small `d` each `G d u`, `u ∈ [0, 1]`, is the germ of a band. -/
theorem exists_pos_forall_isBandGerm_deform [T2Space M] {G : ℝ → ℝ → ℝ × ℝ → M}
    (hG : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) I ∞
      fun x : (ℝ × ℝ) × (ℝ × ℝ) => G x.1.1 x.1.2 x.2)
    (hper : ∀ d u s t, G d u (s + 1, t) = G d u (s, t))
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I fun _ : Fin 1 => G 0 u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d, |d| ≤ ε → ∀ u ∈ Icc (0 : ℝ) 1,
      IsBandGerm I fun _ : Fin 1 => G d u := by
  have hι : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => (x.1, ((x.2, 0) : ℝ × ℝ)) := by fun_prop
  have hC : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) I ∞ fun x : (ℝ × ℝ) × ℝ => G x.1.1 x.1.2 (x.2, 0) :=
    hG.comp (contMDiff_iff_contDiff.2 hι)
  -- the conditions at the core, near `d = 0`
  set Q : Set ((ℝ × ℝ) × ℝ) := {x | Function.Injective
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => G x.1.1 x.1.2 q) (x.2, 0)) ∧
      I.IsInteriorPoint (G x.1.1 x.1.2 (x.2, 0))} with hQ
  set K₀ : Set ((ℝ × ℝ) × ℝ) := ({0} ×ˢ Icc 0 1) ×ˢ Icc 0 1 with hK₀
  have hK₀c : IsCompact K₀ := (isCompact_singleton.prod isCompact_Icc).prod isCompact_Icc
  have hsub : K₀ ⊆ interior Q := by
    rintro ⟨⟨d, u⟩, s⟩ ⟨⟨hd, hu⟩, -⟩
    have hd0 : d = 0 := hd
    subst hd0
    rw [mem_interior_iff_mem_nhds]
    have h1 := (hι.continuous.tendsto ((0, u), s)).eventually
      (eventually_injective_mfderiv_paramSlice hG (x₀ := ((0, u), (s, 0))) ((h0 u hu).2.2.1 0 s))
    have h2 : ∀ᶠ x : (ℝ × ℝ) × ℝ in 𝓝 ((0, u), s),
        I.IsInteriorPoint (G x.1.1 x.1.2 (x.2, 0)) :=
      ((I.isOpen_interior (M := M) (n := ∞) (by simp)).preimage hC.continuous).mem_nhds
        ((h0 u hu).2.2.2.2 0 s)
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  obtain ⟨δ, hδ, hδsub⟩ := hK₀c.exists_thickening_subset_open isOpen_interior hsub
  -- embeddedness of the cores, near `d = 0`
  set Ψ : Unit → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × M := fun _ x => (x.1, G x.1.1 x.1.2 (x.2, 0)) with hΨ
  set τ : ℤ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun k x => (x.1, x.2 + k) with hτ
  set K : Set ((ℝ × ℝ) × ℝ) := (Icc (-1) 1 ×ˢ Icc 0 1) ×ˢ Icc 0 1 with hKdef
  have hΨc : ∀ i, Continuous (Ψ i) := fun _ => continuous_fst.prodMk hC.continuous
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hh : Continuous fun x : (ℝ × ℝ) × ℝ => |x.1.1| :=
    (continuous_fst.comp continuous_fst).abs
  have hτc : ∀ k, Continuous (τ k) := fun k =>
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hz : ∀ i j, ∀ x ∈ K, ∀ y ∈ K, |x.1.1| ≤ 0 → |y.1.1| ≤ 0 → Ψ i x = Ψ j y →
      i = j ∧ ∃ (k : ℤ) (U : Set ((ℝ × ℝ) × ℝ)), IsOpen U ∧ InjOn (Ψ i) U ∧ x ∈ U ∧
        τ k y ∈ U := by
    rintro i j ⟨⟨d, u⟩, s⟩ ⟨⟨-, hu⟩, -⟩ ⟨⟨d', u'⟩, s'⟩ - hd hd' heq
    have hd0 : d = 0 := abs_nonpos_iff.1 hd
    have hd0' : d' = 0 := abs_nonpos_iff.1 hd'
    subst hd0 hd0'
    simp only [hΨ, Prod.mk.injEq, true_and] at heq
    obtain ⟨rfl, hcc⟩ := heq
    obtain ⟨-, k, hk⟩ := (h0 u hu).2.2.2.1 0 0 s s' hcc
    obtain ⟨U₀, hU₀, hU₀inj⟩ := exists_nhds_injOn_paramSlice hG (x₀ := ((0, u), (s, 0)))
      ((h0 u hu).2.2.1 0 s)
    obtain ⟨U, hUU₀, hUo, hU⟩ := mem_nhds_iff.1 hU₀
    refine ⟨rfl, -k, (fun x : (ℝ × ℝ) × ℝ => (x.1, ((x.2, 0) : ℝ × ℝ))) ⁻¹' U,
      hUo.preimage hι.continuous, fun a ha b hb hab => ?_, hU, ?_⟩
    · simp only [hΨ, Prod.mk.injEq] at hab
      have h := hU₀inj (hUU₀ ha) (hUU₀ hb) (Prod.ext hab.1 hab.2)
      simp only [Prod.mk.injEq, and_true] at h
      exact Prod.ext h.1 h.2
    · have e : s' + ((-k : ℤ) : ℝ) = s := by
        rw [hk]
        push_cast
        ring
      simp only [hτ, mem_preimage, e]
      exact hU
  obtain ⟨ε₀, hε₀, hmain⟩ := NormalBand.exists_pos_forall_injOn_shift hΨc hτc hK hh hz
  refine ⟨min (δ / 2) (min ε₀ 1), lt_min (by positivity) (lt_min hε₀ one_pos),
    fun d hd u hu => ?_⟩
  have hd₁ : |d| ≤ δ / 2 := hd.trans (min_le_left _ _)
  have hd₂ : |d| ≤ ε₀ := hd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd₃ : |d| ≤ 1 := hd.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => G d u q :=
    contMDiff_paramSlice hG (d, u)
  have hred : ∀ s : ℝ, ∃ (r : ℝ) (k : ℤ), r ∈ Icc (0 : ℝ) 1 ∧ s = r + k := fun s => by
    refine ⟨Int.fract s, ⌊s⌋, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    exact (Int.fract_add_floor s).symm
  have hshift : ∀ (k : ℤ) (s t : ℝ), G d u (s + k, t) = G d u (s, t) := fun k s t =>
    apply_add_int_of_periodic (hper d u) k s t
  have hQmem : ∀ s ∈ Icc (0 : ℝ) 1, ((d, u), s) ∈ Q := fun s hs => by
    refine interior_subset (hδsub ?_)
    rw [Metric.mem_thickening_iff]
    refine ⟨((0, u), s), ⟨⟨rfl, hu⟩, hs⟩, ?_⟩
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    simpa using lt_of_le_of_lt hd₁ (half_lt_self hδ)
  refine ⟨fun _ => hsm, fun _ => hper d u, fun _ s => ?_, fun i j s s' heq => ?_, fun _ s => ?_⟩
  · obtain ⟨r, k, hr, rfl⟩ := hred s
    exact injective_mfderiv_add_int_of_periodic hsm (hper d u) k (hQmem r hr).1
  · obtain ⟨r, k, hr, rfl⟩ := hred s
    obtain ⟨r', k', hr', rfl⟩ := hred s'
    simp only [hshift] at heq
    obtain ⟨-, m, U, hUo, hUinj, hxU, hyU⟩ := hmain () () ((d, u), r)
      ⟨⟨abs_le.1 hd₃, hu⟩, hr⟩ ((d, u), r') ⟨⟨abs_le.1 hd₃, hu⟩, hr'⟩ hd₂ hd₂
      (Prod.ext rfl heq)
    have := hUinj hxU hyU (Prod.ext rfl (by
      simp only [hΨ, hτ]
      rw [hshift]
      exact heq))
    simp only [hτ, Prod.mk.injEq, true_and] at this
    refine ⟨Subsingleton.elim _ _, k' - k - m, ?_⟩
    push_cast
    linarith
  · obtain ⟨r, k, hr, rfl⟩ := hred s
    simp only [hshift]
    exact (hQmem r hr).2

end Skein
