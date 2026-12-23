/-
The collapse of a collar of a smooth multicurve of a surface onto the circle.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossingSystem
import Canon.Lemmas.Surface.BandAnnulus

/-!
# The collapse of a smooth multicurve

A band `τ : ℝ × ℝ → S` around a smooth simple closed curve of a surface `S`
(`Skein.IsBandFamily`) has a *collapse* `Skein.KCF.bandCollapse τ : S → Circle`: the point
`τ (s, t)` of the band goes to `exp (π i c)`, where `c` is `2 t` cut off to `[-1, 1]`, and the
points off the band go to `-1`.  It is continuous, its fibre over `1` is the core of the band,
and its imaginary part has the sign of `t` near the core.

Finitely many pairwise disjoint smooth simple closed curves have pairwise disjoint bands, and
the product of their collapses, corrected by signs, is a map to the circle whose fibre over `1`
is the union of the curves and whose imaginary part takes both signs near each of their points.
This is the map which `Surface.even_ncard_inter_add_of_geometricIntersection` asks for.

## Main results

* `Skein.KCF.isLocalDiffeomorphAt_of_injective_mfderiv`: a smooth map of the plane to a surface
  is a local diffeomorphism where its differential is injective.
* `Skein.KCF.bandCollapse`, `Skein.KCF.continuous_bandCollapse`,
  `Skein.KCF.bandCollapse_eq_one_iff`, `Skein.KCF.exists_im_bandCollapse_pos_and_neg`: the
  collapse of one band.
* `Skein.KCF.exists_collapse_of_isLoop`: the collapse of a smooth multicurve.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A smooth map of the plane to a surface is a local diffeomorphism at each point where its
differential is injective. -/
theorem isLocalDiffeomorphAt_of_injective_mfderiv (hE : Module.finrank ℝ E = 2)
    {ψ : ℝ × ℝ → S} (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ψ) {p : ℝ × ℝ}
    (hd : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ p)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I ∞ ψ p := by
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ p) :=
    ⟨hd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((show ℝ × ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ p) : ℝ × ℝ →ₗ[ℝ] E))
      (by rw [Module.finrank_prod, Module.finrank_self, hE])).1 hd⟩
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hψ.contMDiffAt)
    hbij

/-- The collapse of the band `τ`: the map of the surface to the circle which sends the point
`τ (s, t)` of the band, `|t| ≤ 1`, to `exp (π i c)` with `c = 2 t` cut off to `[-1, 1]`, and
every point off the band to `-1`. -/
def bandCollapse (τ : ℝ × ℝ → S) (x : S) : Circle :=
  open Classical in
  if h : ∃ p : ℝ × ℝ, |p.2| ≤ 1 ∧ τ p = x then
    Circle.exp (Real.pi * max (-1) (min 1 (2 * h.choose.2)))
  else Circle.exp Real.pi

omit [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [FiniteDimensional ℝ E] in
/-- The collapse of a band at a point off the band. -/
theorem bandCollapse_of_forall_ne {τ : ℝ × ℝ → S} {x : S}
    (h : ∀ s t, |t| ≤ 1 → τ (s, t) ≠ x) : bandCollapse τ x = Circle.exp Real.pi := by
  rw [bandCollapse, dif_neg]
  rintro ⟨p, hp, hpx⟩
  exact h p.1 p.2 hp hpx

variable {τ : ℝ × ℝ → S}

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] in
/-- The collapse of a band at a point of the band. -/
theorem bandCollapse_apply (hτ : IsBandFamily I fun _ : Fin 1 => τ) (s : ℝ) {t : ℝ}
    (ht : |t| ≤ 1) :
    bandCollapse τ (τ (s, t)) = Circle.exp (Real.pi * max (-1) (min 1 (2 * t))) := by
  have h : ∃ p : ℝ × ℝ, |p.2| ≤ 1 ∧ τ p = τ (s, t) := ⟨(s, t), ht, rfl⟩
  rw [bandCollapse, dif_pos h]
  obtain ⟨-, h2, -⟩ := hτ.2.2.2.1 0 0 _ _ _ _ h.choose_spec.1 ht h.choose_spec.2
  rw [h2]

/-- The profile of the collapse takes the value `1` only at the core. -/
theorem exp_pi_mul_clamp_eq_one_iff {t : ℝ} :
    Circle.exp (Real.pi * max (-1) (min 1 (2 * t))) = 1 ↔ t = 0 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
    have hc1 : -1 ≤ max (-1) (min 1 (2 * t)) := le_max_left _ _
    have hc2 : max (-1) (min 1 (2 * t)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have hc : max (-1) (min 1 (2 * t)) = 2 * n := by
      have h3 : Real.pi * max (-1) (min 1 (2 * t)) = Real.pi * (2 * n) := by rw [hn]; ring
      exact mul_left_cancel₀ Real.pi_pos.ne' h3
    have hn0 : n = 0 := by
      have h3 : (-1 : ℤ) < 2 * n + 1 := by
        exact_mod_cast (by linarith : (-1 : ℝ) < 2 * n + 1)
      have h4 : (2 : ℤ) * n < 2 := by exact_mod_cast (by linarith : (2 : ℝ) * n < 2)
      omega
    rw [hn0, Int.cast_zero, mul_zero] at hc
    rcases le_total 1 (2 * t) with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by norm_num)] at hc
      norm_num at hc
    · rw [min_eq_right h1] at hc
      rcases le_total (-1) (2 * t) with h2 | h2
      · rw [max_eq_right h2] at hc
        linarith
      · rw [max_eq_left h2] at hc
        norm_num at hc
  · rintro rfl
    simp

/-- The profile of the collapse is `-1` outside the middle half of the band. -/
theorem exp_pi_mul_clamp_of_half_lt {t : ℝ} (ht : 1 / 2 < |t|) :
    Circle.exp (Real.pi * max (-1) (min 1 (2 * t))) = Circle.exp Real.pi := by
  rcases lt_abs.1 ht with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num), mul_one]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    refine Circle.exp_eq_exp.2 ⟨-1, ?_⟩
    push_cast
    ring

/-- The imaginary part of the profile of the collapse has the sign of the height near the
core. -/
theorem im_exp_pi_mul_clamp {t : ℝ} (ht : |t| ≤ 1 / 4) :
    ((Circle.exp (Real.pi * max (-1) (min 1 (2 * t))) : Circle) : ℂ).im =
      Real.sin (2 * Real.pi * t) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [min_eq_right (by linarith), max_eq_right (by linarith), Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im]
  congr 1
  ring

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] in
/-- The collapse of a band is `-1` off the middle half of the band. -/
theorem bandCollapse_of_forall_half_ne (hτ : IsBandFamily I fun _ : Fin 1 => τ) {x : S}
    (h : ∀ s t, |t| ≤ 1 / 2 → τ (s, t) ≠ x) : bandCollapse τ x = Circle.exp Real.pi := by
  by_cases hx : ∃ s t, |t| ≤ 1 ∧ τ (s, t) = x
  · obtain ⟨s, t, ht, rfl⟩ := hx
    rw [bandCollapse_apply hτ s ht]
    exact exp_pi_mul_clamp_of_half_lt (not_le.1 fun hle => h s t hle rfl)
  · exact bandCollapse_of_forall_ne fun s t ht hst => hx ⟨s, t, ht, hst⟩

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] in
/-- The collapse of a band sends exactly the points of the core of the band to `1`. -/
theorem bandCollapse_eq_one_iff (hτ : IsBandFamily I fun _ : Fin 1 => τ) {x : S} :
    bandCollapse τ x = 1 ↔ ∃ s, τ (s, 0) = x := by
  constructor
  · intro h
    by_cases hx : ∃ s t, |t| ≤ 1 ∧ τ (s, t) = x
    · obtain ⟨s, t, ht, rfl⟩ := hx
      rw [bandCollapse_apply hτ s ht, exp_pi_mul_clamp_eq_one_iff] at h
      exact ⟨s, by rw [h]⟩
    · rw [bandCollapse_of_forall_ne fun s t ht hst => hx ⟨s, t, ht, hst⟩,
        Circle.exp_eq_one] at h
      obtain ⟨n, hn⟩ := h
      have h3 : Real.pi * 1 = Real.pi * (2 * n) := by rw [mul_one]; linarith
      have h4 : (1 : ℝ) = 2 * n := mul_left_cancel₀ Real.pi_pos.ne' h3
      have h5 : (1 : ℤ) = 2 * n := by exact_mod_cast h4
      omega
  · rintro ⟨s, rfl⟩
    rw [bandCollapse_apply hτ s (by simp), exp_pi_mul_clamp_eq_one_iff]

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] in
/-- The imaginary part of the collapse of a band takes both signs near each point of the core
of the band. -/
theorem exists_im_bandCollapse_pos_and_neg (hτ : IsBandFamily I fun _ : Fin 1 => τ) (s : ℝ)
    {U : Set S} (hU : U ∈ 𝓝 (τ (s, 0))) :
    (∃ x ∈ U, 0 < ((bandCollapse τ x : Circle) : ℂ).im) ∧
      ∃ x ∈ U, ((bandCollapse τ x : Circle) : ℂ).im < 0 := by
  have hc : Continuous fun t : ℝ => τ (s, t) :=
    (hτ.1 0).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds hU)
  have hδ : 0 < min (ε / 2) (1 / 4) := lt_min (half_pos hε) (by norm_num)
  set δ := min (ε / 2) (1 / 4) with hδdef
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hpi := Real.pi_pos
  refine ⟨⟨τ (s, δ), hball (by simpa [abs_of_pos hδ] using hδε), ?_⟩,
    τ (s, -δ), hball (by simpa [abs_of_pos hδ] using hδε), ?_⟩
  · rw [bandCollapse_apply hτ s (by rw [abs_of_pos hδ]; linarith),
      im_exp_pi_mul_clamp (by rw [abs_of_pos hδ]; exact hδ4)]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  · rw [bandCollapse_apply hτ s (by rw [abs_neg, abs_of_pos hδ]; linarith),
      im_exp_pi_mul_clamp (by rw [abs_neg, abs_of_pos hδ]; exact hδ4)]
    have h1 : 2 * Real.pi * -δ = -(2 * Real.pi * δ) := by ring
    rw [h1, Real.sin_neg, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)

/-- The collapse of a band of a Hausdorff surface is continuous. -/
theorem continuous_bandCollapse [T2Space S] (hE : Module.finrank ℝ E = 2)
    (hτ : IsBandFamily I fun _ : Fin 1 => τ) : Continuous (bandCollapse τ) := by
  -- the middle half of the band is closed
  have hK : IsClosed (τ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) :=
    ((isCompact_Icc.prod isCompact_Icc).image (hτ.1 0).continuous).isClosed
  have hmem : ∀ s t, |t| ≤ 1 / 2 →
      τ (s, t) ∈ τ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    intro s t ht
    have hp : Function.Periodic (fun s => τ (s, t)) 1 := fun s => hτ.2.1 0 s t
    refine ⟨(Int.fract s, t), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩,
      ?_⟩
    have h1 := hp.sub_int_mul_eq (x := s) ⌊s⌋
    simp only [mul_one] at h1
    exact h1
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ τ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
  · obtain ⟨⟨s₀, t₀⟩, ⟨-, ht₀⟩, rfl⟩ := hx
    have ht₀' : |t₀| ≤ 1 / 2 := abs_le.2 ht₀
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I ∞ τ (s₀, t₀) :=
      isLocalDiffeomorphAt_of_injective_mfderiv hE (hτ.1 0)
        (hτ.2.2.1 0 s₀ t₀ (by linarith))
    have hσ : ContinuousOn hloc.localInverse hloc.localInverse.source :=
      hloc.localInverse_contMDiffOn.continuousOn
    have hσ0 : hloc.localInverse (τ (s₀, t₀)) = (s₀, t₀) :=
      hloc.localInverse_left_inv hloc.localInverse_mem_target
    have hopen : IsOpen (hloc.localInverse.source ∩
        hloc.localInverse ⁻¹' {p : ℝ × ℝ | |p.2| < 1}) :=
      hσ.isOpen_inter_preimage hloc.localInverse_open_source
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    have hxW : τ (s₀, t₀) ∈ hloc.localInverse.source ∩
        hloc.localInverse ⁻¹' {p : ℝ × ℝ | |p.2| < 1} := by
      refine ⟨hloc.localInverse_mem_source, ?_⟩
      change |(hloc.localInverse (τ (s₀, t₀))).2| < 1
      rw [hσ0]
      linarith
    have hcont : ContinuousAt (fun y => Circle.exp
        (Real.pi * max (-1) (min 1 (2 * (hloc.localInverse y).2)))) (τ (s₀, t₀)) := by
      have h1 : ContinuousAt hloc.localInverse (τ (s₀, t₀)) :=
        hσ.continuousAt (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)
      have h2 : ContinuousAt (fun y => (hloc.localInverse y).2) (τ (s₀, t₀)) :=
        continuous_snd.continuousAt.comp h1
      exact Circle.exp.continuous.continuousAt.comp
        (continuousAt_const.mul (continuousAt_const.max (continuousAt_const.min
          (continuousAt_const.mul h2))))
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds hxW] with y hy
    have h1 : τ (hloc.localInverse y) = y := hloc.localInverse_right_inv hy.1
    have h2 : |(hloc.localInverse y).2| < 1 := hy.2
    conv_rhs => rw [← h1]
    exact (bandCollapse_apply hτ _ h2.le).symm
  · refine (continuousAt_const (y := Circle.exp Real.pi)).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    refine (bandCollapse_of_forall_half_ne hτ fun s t ht hst => hy ?_).symm
    rw [← hst]
    exact hmem s t ht

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] in
/-- The image of a simple closed curve is compact. -/
theorem IsLoop.isCompact_range {γ : ℝ → S} (hγ : IsLoop I γ) : IsCompact (range γ) := by
  have h : range γ = γ '' Icc (0 : ℝ) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hγ.apply_fract t⟩
    · exact image_subset_range _ _
  rw [h]
  exact isCompact_Icc.image hγ.contMDiff.continuous

/-- **The collapse of a smooth multicurve.**  Let `γ i` be finitely many pairwise disjoint
smooth simple closed curves of an oriented Hausdorff surface.  There is a continuous map `f` of
the surface to the circle whose fibre over `1` is the union of the curves and whose imaginary
part takes both signs near every point of the curves: `f` winds once across a collar of each
curve and is `-1` off the collars. -/
theorem exists_collapse_of_isLoop [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {n : ℕ} {γ : Fin n → ℝ → S} (hγ : ∀ i, IsLoop I (γ i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i))) :
    ∃ f : C(S, Circle), (⋃ i, range (γ i)) = f ⁻¹' {1} ∧
      ∀ p ∈ ⋃ i, range (γ i), ∀ U ∈ 𝓝 p,
        (∃ x ∈ U, 0 < ((f x : Circle) : ℂ).im) ∧ ∃ x ∈ U, ((f x : Circle) : ℂ).im < 0 := by
  -- pairwise disjoint open neighbourhoods of the curves
  have hsep : ∀ i j, ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ range (γ i) ⊆ U ∧ range (γ j) ⊆ V ∧
      (i ≠ j → Disjoint U V) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h => absurd hij h⟩
    · obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := SeparatedNhds.of_isCompact_isCompact
        (hγ i).isCompact_range (hγ j).isCompact_range (hdisj hij)
      exact ⟨U, V, hU, hV, h1, h2, fun _ => h3⟩
  choose U V hU hV hγU hγV hUV using hsep
  set W : Fin n → Set S := fun i => ⋂ j, (U i j ∩ V j i) with hW
  have hWo : ∀ i, IsOpen (W i) := fun i =>
    isOpen_iInter_of_finite fun j => (hU i j).inter (hV j i)
  have hγW : ∀ i t, γ i t ∈ W i := fun i t =>
    mem_iInter.2 fun j => ⟨hγU i j (mem_range_self t), hγV j i (mem_range_self t)⟩
  have hWd : ∀ i j, i ≠ j → ∀ x, x ∈ W i → x ∉ W j := by
    intro i j hij x hxi hxj
    exact Set.disjoint_left.1 (hUV i j hij) (mem_iInter.1 hxi j).1 (mem_iInter.1 hxj i).2
  -- a band around each curve inside its neighbourhood
  have hband : ∀ i, ∃ τ : ℝ × ℝ → S, IsBandFamily I (fun _ : Fin 1 => τ) ∧
      (∀ t, τ (t, 0) = γ i t) ∧ ∀ s t, |t| ≤ 1 → τ (s, t) ∉ (W i)ᶜ := fun i =>
    Surface.AnnulusExtension.exists_band_of_isLoop hE o (hγ i) (hWo i).isClosed_compl
      fun t h => h (hγW i t)
  choose τ hτ hcore hτW using hband
  have hc2 : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have hc1 : Circle.exp Real.pi ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    have h3 : Real.pi * 1 = Real.pi * (2 * m) := by rw [mul_one]; linarith
    have h4 : (1 : ℝ) = 2 * m := mul_left_cancel₀ Real.pi_pos.ne' h3
    have h5 : (1 : ℤ) = 2 * m := by exact_mod_cast h4
    omega
  have hcim : ((Circle.exp Real.pi : Circle) : ℂ).im = 0 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi]
  -- the collapse of all bands
  set F : S → Circle := fun x =>
    Circle.exp Real.pi * ∏ i, (Circle.exp Real.pi * bandCollapse (τ i) x) with hF
  have hFc : Continuous F :=
    continuous_const.mul (continuous_finsetProd _ fun i _ =>
      continuous_const.mul (continuous_bandCollapse hE (hτ i)))
  have hoff : ∀ i j, i ≠ j → ∀ x, bandCollapse (τ i) x ≠ Circle.exp Real.pi →
      bandCollapse (τ j) x = Circle.exp Real.pi := by
    intro i j hij x hx
    have hxi : x ∈ W i := by
      by_contra hcon
      refine hx (bandCollapse_of_forall_ne fun s t ht hst => ?_)
      exact hτW i s t ht (hst ▸ hcon)
    refine bandCollapse_of_forall_ne fun s t ht hst => ?_
    exact hτW j s t ht (hst ▸ hWd i j hij x hxi)
  have hFi : ∀ i x, bandCollapse (τ i) x ≠ Circle.exp Real.pi →
      F x = bandCollapse (τ i) x := by
    intro i x hx
    have h1 : ∏ j, (Circle.exp Real.pi * bandCollapse (τ j) x) =
        Circle.exp Real.pi * bandCollapse (τ i) x := by
      refine Finset.prod_eq_single i (fun j _ hji => ?_) fun h => absurd (Finset.mem_univ i) h
      rw [hoff i j (Ne.symm hji) x hx, hc2]
    simp only [hF]
    rw [h1, ← mul_assoc, hc2, one_mul]
  have hF0 : ∀ x, (∀ i, bandCollapse (τ i) x = Circle.exp Real.pi) →
      F x = Circle.exp Real.pi := by
    intro x hx
    have h1 : ∏ j, (Circle.exp Real.pi * bandCollapse (τ j) x) = 1 :=
      Finset.prod_eq_one fun j _ => by rw [hx j, hc2]
    simp only [hF]
    rw [h1, mul_one]
  refine ⟨⟨F, hFc⟩, ?_, ?_⟩
  · ext x
    simp only [mem_iUnion, mem_preimage, mem_singleton_iff, ContinuousMap.coe_mk]
    constructor
    · rintro ⟨i, t, rfl⟩
      have h1 : bandCollapse (τ i) (γ i t) = 1 :=
        (bandCollapse_eq_one_iff (hτ i)).2 ⟨t, hcore i t⟩
      rw [hFi i _ (by rw [h1]; exact Ne.symm hc1), h1]
    · intro hx
      by_cases h : ∃ i, bandCollapse (τ i) x ≠ Circle.exp Real.pi
      · obtain ⟨i, hi⟩ := h
        rw [hFi i x hi] at hx
        obtain ⟨s, hs⟩ := (bandCollapse_eq_one_iff (hτ i)).1 hx
        exact ⟨i, s, by rw [← hcore i s, hs]⟩
      · push Not at h
        rw [hF0 x h] at hx
        exact absurd hx hc1
  · intro p hp U hU
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    rw [← hcore i t] at hU
    obtain ⟨⟨x, hxU, hx⟩, y, hyU, hy⟩ := exists_im_bandCollapse_pos_and_neg (hτ i) t hU
    refine ⟨⟨x, hxU, ?_⟩, y, hyU, ?_⟩
    · change 0 < ((F x : Circle) : ℂ).im
      rwa [hFi i x fun h => by rw [h, hcim] at hx; exact lt_irrefl _ hx]
    · change ((F y : Circle) : ℂ).im < 0
      rwa [hFi i y fun h => by rw [h, hcim] at hy; exact lt_irrefl _ hy]

end Skein.KCF
