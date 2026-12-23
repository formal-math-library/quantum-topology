/-
The kinks of a system of windows, as a family of maps of the manifold.
-/
import Canon.Lemmas.Skein.Fibred.Implants
import Canon.Lemmas.Skein.Fibred.Thickening
import Canon.Lemmas.Skein.IsotopyExtension.TwistedThin
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Model

/-!
# The family of kinks of a system of windows

Let `b` be a germ of a family of bands with a system of windows.  Implanting the kink maps of
sign `h w` and size `u` through the charts of all windows `w` gives a smooth family `Ξ u` of maps
of the manifold such that, for `0 ≤ u ≤ 1`, the bands `Ξ u ∘ b` are again a germ of a family of
bands: in every window they are the band `Skein.FramedKink.kinkBand` with a kink of size `u`,
and near the cores outside the windows they are the bands `b`.

## Main definitions and results

* `Skein.FramedKink.kinkFamily`: the maps `Ξ u`.
* `Skein.FramedKink.IsWindowSystem.kinkFamily_band`: the bands `Ξ u ∘ b` in a window.
* `Skein.FramedKink.IsWindowSystem.isTwistedBandGerm_kinkFamily`: the bands `Ξ u ∘ b` are a germ
  of a family of bands for `0 ≤ u ≤ 1`.
* `Skein.FramedKink.IsWindowSystem.isKinkFamily_kinkFamily`,
  `Skein.FramedKink.exists_kinkFamily`: the maps `Ξ u` are a family of kinks
  (`Skein.FramedKink.IsKinkFamily`).
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.FramedKink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {n : ℕ} {W : Type*}
  {o : Manifold.Orientation I M} {p : M → F} {b : Fin n → ℝ × ℝ → M} {win : W → Window n M F}

/-- A map of the strip which, near a point `(s₁, 0)` of the core, is the band with a kink read
in a fibre chart, in the parameters `(a⁻¹ (s - c), a⁻¹ r)`, has injective differential at that
point. -/
theorem injective_mfderiv_of_eventually_eq_kinkBand
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : Fibred.IsFibreChart o p e ψ) {g : ℝ × ℝ → M} {s₁ : ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g (s₁, 0)) {a τ h u c : ℝ} (ha : a ≠ 0) (hτ : τ ≠ 0)
    (hh : h ≠ 0)
    (hev : ∀ᶠ y : ℝ × ℝ in 𝓝 (s₁, 0),
      g y = ψ (kinkBand h u τ (a⁻¹ * (y.1 - c)) (a⁻¹ * y.2))) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s₁, 0)) := by
  have hx : g (s₁, 0) ∈ range ψ := ⟨_, hev.self_of_nhds.symm⟩
  rw [hψ.injective_mfderiv_iff hg hx]
  set S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x => kinkBand h u τ x.1 x.2 with hS
  set A : ℝ × ℝ → ℝ × ℝ := fun y => (a⁻¹ * (y.1 - c), a⁻¹ * y.2) with hA
  have hev' : (fun y => Fibred.fibreInv ψ (g y)) =ᶠ[𝓝 (s₁, 0)] S ∘ A := by
    filter_upwards [hev] with y hy
    rw [hy, hψ.fibreInv_apply]
    rfl
  rw [hev'.fderiv_eq]
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (a⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hAd : HasFDerivAt A L (s₁, 0) :=
    ((hasFDerivAt_fst.sub_const c).const_mul a⁻¹).prodMk (hasFDerivAt_snd.const_mul a⁻¹)
  have hA0 : A (s₁, 0) = (a⁻¹ * (s₁ - c), 0) := by simp [hA]
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    simp only [hL, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk_eq_zero, mul_eq_zero, inv_eq_zero]
      at hxy
    rcases hxy with ⟨hx | hx, hy | hy⟩
    · exact absurd hx ha
    · exact absurd hx ha
    · exact absurd hy ha
    · rw [hx, hy]
      rfl
  have hSd : HasFDerivAt S (fderiv ℝ S (a⁻¹ * (s₁ - c), 0)) (A (s₁, 0)) := by
    rw [hA0]
    exact ((contDiff_kinkBand h u τ).differentiable (by simp) _).hasFDerivAt
  rw [(hSd.comp (s₁, 0) hAd).fderiv, ContinuousLinearMap.coe_comp]
  exact (injective_fderiv_kinkBand hh hτ u _).comp hLinj

omit [IsManifold I ∞ M] in
/-- A smooth family of maps of the manifold, at a fixed parameter, composed with a smooth map of
the strip is smooth. -/
theorem contMDiff_slice_comp {Ξ : ℝ → M → M}
    (hΞ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × M => Ξ z.1 z.2) (u : ℝ) {f : ℝ × ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q => Ξ u (f q) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞ fun q : ℝ × ℝ => (u, f q) :=
    contMDiff_const.prodMk hf
  exact hΞ.comp h1

/-- The kinks of the signs `h w` and the size `u` in all windows: the kink maps of the bump
implanted into the manifold through the charts of the windows. -/
def kinkFamily (win : W → Window n M F) (h : W → ℤ) (u : ℝ) : M → M :=
  Fibred.implants (fun w => (win w).chart) (kinkBox 1) fun w => bumpKinkMap (h w) u

namespace IsWindowSystem

variable (hw : IsWindowSystem o p b win)
include hw

/-- A point of the chart of a window over its square does not lie in the image of the box of
another window. -/
theorem chart_notMem_of_ne {w w' : W} (hne : w' ≠ w) {q : EuclideanSpace ℝ (Fin 3)}
    (h0 : |q 0| < 2) (h1 : |q 1| < 2) : (win w).chart q ∉ (win w').chart '' kinkBox 1 := by
  rintro ⟨q', hq', heq⟩
  exact hw.disjoint w' w hne q' q (lt_of_le_of_lt hq'.1 one_lt_two)
    (lt_of_le_of_lt hq'.2.1 one_lt_two) h0 h1 (congrArg p heq)

/-- The boxes of different windows are disjoint in the manifold. -/
theorem disjoint_image_kinkBox {w w' : W} (hne : w ≠ w') :
    Disjoint ((win w).chart '' kinkBox 1) ((win w').chart '' kinkBox 1) := by
  rw [Set.disjoint_left]
  rintro x ⟨q, hq, rfl⟩ hx
  exact hw.chart_notMem_of_ne hne.symm (lt_of_le_of_lt hq.1 one_lt_two)
    (lt_of_le_of_lt hq.2.1 one_lt_two) hx

/-- The union of the boxes of the windows is closed. -/
theorem isClosed_iUnion_image_kinkBox [T2Space M] [Finite W] :
    IsClosed (⋃ w, (win w).chart '' kinkBox 1) :=
  isClosed_iUnion_of_finite fun w =>
    ((isCompact_kinkBox 1).image (hw.isFibreChart w).contMDiff.continuous).isClosed

/-- The family of kinks is smooth in the size and the point. -/
theorem contMDiff_kinkFamily [T2Space M] [Finite W] (h : W → ℤ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × M => kinkFamily win h z.1 z.2 :=
  Fibred.contMDiff_implants hw.isFibreChart (fun w => contDiff_bumpKinkMap (h w))
    (isCompact_kinkBox 1) (fun w u _ hq => bumpKinkMap_of_notMem_kinkBox (h w) u hq)
    fun _ _ hne => hw.disjoint_image_kinkBox hne

/-- The family of kinks of a fixed size composed with a smooth map of the strip is smooth. -/
theorem contMDiff_kinkFamily_comp [T2Space M] [Finite W] (h : W → ℤ) (u : ℝ) {f : ℝ × ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q => kinkFamily win h u (f q) :=
  contMDiff_slice_comp (Ξ := kinkFamily win h) (hw.contMDiff_kinkFamily h) u hf

/-- In the chart of a window, over its square, the family of kinks is the kink map of the
window. -/
theorem kinkFamily_chart (h : W → ℤ) (u : ℝ) (w : W) {q : EuclideanSpace ℝ (Fin 3)}
    (h0 : |q 0| < 2) (h1 : |q 1| < 2) :
    kinkFamily win h u ((win w).chart q) = (win w).chart (bumpKinkMap (h w) u q) := by
  unfold kinkFamily
  rw [Fibred.implants_eq_implant hw.isFibreChart
    (fun w q hq => bumpKinkMap_of_notMem_kinkBox (h w) u hq) w
    (fun w' hne => hw.chart_notMem_of_ne hne h0 h1), (hw.isFibreChart w).implant_apply]

/-- **The bands with kinks in a window**: for `|t| < 2` and `|r| ≤ 1/2` the family of kinks maps
the point of the band at the parameters `(t, r)` of the window to the point of the band with a
kink of size `u`. -/
theorem kinkFamily_band (h : W → ℤ) (u : ℝ) (w : W) {t r : ℝ} (ht : |t| < 2)
    (hr : |r| ≤ 1 / 2) :
    kinkFamily win h u
        (b (win w).comp ((win w).mid + (win w).scale * t, (win w).scale * r)) =
      (win w).chart (kinkBand (h w) u (win w).side t r) := by
  have hτ : |(win w).side * r| = |r| := by
    rcases hw.side_eq w with e | e <;> simp [e]
  have h1 : |(!₂[t, (win w).side * r, t] : EuclideanSpace ℝ (Fin 3)) 1| < 2 := by
    show |(win w).side * r| < 2
    rw [hτ]
    linarith
  rw [hw.band_eq w t r ht (by linarith), hw.kinkFamily_chart h u w (by simpa using ht) h1,
    bumpKinkMap_band _ _ _ _ (by rw [hτ]; exact hr)]

/-- The family of kinks on the core of a window. -/
theorem kinkFamily_core (h : W → ℤ) (u : ℝ) (w : W) {t : ℝ} (ht : |t| < 2) :
    kinkFamily win h u ((win w).chart !₂[t, 0, t]) =
      (win w).chart (kinkBand (h w) u (win w).side t 0) := by
  have h1 := bumpKinkMap_band (h w) u (win w).side t (r := 0) (by simp)
  rw [mul_zero] at h1
  rw [hw.kinkFamily_chart h u w (by simpa using ht) (by simp), h1]

/-- A point of a core of the bands which lies in the chart of a window over its square is a
point `(t, 0, t)` of the sloped line of the window. -/
theorem core_eq_chart (hb : IsTwistedBandGerm I b) {j : Fin n} {s : ℝ} {w : W}
    {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| < 2) (h1 : |q 1| < 2)
    (hq : b j (s, 0) = (win w).chart q) :
    (win w).comp = j ∧ ∃ (m : ℤ) (t : ℝ), |t| < 2 ∧
      s = (win w).mid + (win w).scale * t + m * (2 * Real.pi) ∧ q = !₂[t, 0, t] := by
  obtain ⟨hj, m, hm⟩ := hw.column w j s q h0 h1 (congrArg p hq)
  have ha := hw.scale_pos w
  subst hj
  set t : ℝ := (s - (win w).mid - m * (2 * Real.pi)) / (win w).scale with ht
  have ht2 : |t| < 2 := by
    rw [ht, abs_div, abs_of_pos ha, div_lt_iff₀ ha]
    exact hm
  have hs : s = (win w).mid + (win w).scale * t + m * (2 * Real.pi) := by
    rw [ht]
    field_simp
    ring
  refine ⟨rfl, m, t, ht2, hs, ?_⟩
  obtain ⟨e, -, he⟩ := exists_sign_forall_apply_add_int_mul (hb.2.1 (win w).comp) m
  have h2 := he ((win w).mid + (win w).scale * t) 0
  rw [mul_zero, ← hs] at h2
  have h3 := hw.band_eq w t 0 ht2 (by simp)
  rw [mul_zero, mul_zero] at h3
  exact (hw.isFibreChart w).injective (hq.symm.trans (h2.trans h3))

/-- **The points of the cores and the boxes.**  A point of a core either lies outside the boxes
of all windows, or it is the point `(t, 0, t)`, `|t| ≤ 1`, of the sloped line of a window of its
band. -/
theorem core_cases (hb : IsTwistedBandGerm I b) (j : Fin n) (s : ℝ) :
    (∀ w, b j (s, 0) ∉ (win w).chart '' kinkBox 1) ∨
      ∃ (w : W) (m : ℤ) (t : ℝ), (win w).comp = j ∧ |t| ≤ 1 ∧
        s = (win w).mid + (win w).scale * t + m * (2 * Real.pi) ∧
        b j (s, 0) = (win w).chart !₂[t, 0, t] := by
  by_cases hex : ∃ w, b j (s, 0) ∈ (win w).chart '' kinkBox 1
  · obtain ⟨w, q, hq, hqe⟩ := hex
    obtain ⟨hj, m, t, -, hs, rfl⟩ := hw.core_eq_chart hb (lt_of_le_of_lt hq.1 one_lt_two)
      (lt_of_le_of_lt hq.2.1 one_lt_two) hqe.symm
    exact Or.inr ⟨w, m, t, hj, by simpa using hq.1, hs, hqe.symm⟩
  · exact Or.inl fun w hw' => hex ⟨w, hw'⟩

/-- Near a point whose image lies outside the boxes of all windows the family of kinks changes
nothing. -/
theorem eventually_kinkFamily_eq [T2Space M] [Finite W] (h : W → ℤ) (u : ℝ) {f : ℝ × ℝ → M}
    {x : ℝ × ℝ} (hf : ContinuousAt f x) (hx : ∀ w, f x ∉ (win w).chart '' kinkBox 1) :
    ∀ᶠ q in 𝓝 x, kinkFamily win h u (f q) = f q := by
  have hopen : IsOpen (⋃ w, (win w).chart '' kinkBox 1)ᶜ :=
    hw.isClosed_iUnion_image_kinkBox.isOpen_compl
  have hmem : f x ∈ (⋃ w, (win w).chart '' kinkBox 1)ᶜ := by
    simpa using hx
  filter_upwards [hf.preimage_mem_nhds (hopen.mem_nhds hmem)] with q hq
  exact Fibred.implants_of_forall_notMem fun w hw' => hq (mem_iUnion.2 ⟨w, hw'⟩)

/-- **The bands with kinks are immersed along their cores.** -/
theorem injective_mfderiv_kinkFamily [T2Space M] [Finite W] (hb : IsTwistedBandGerm I b)
    (h : W → ℤ) (hh : ∀ w, h w = 1 ∨ h w = -1) (u : ℝ) (j : Fin n) (s : ℝ) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => kinkFamily win h u (b j q)) (s, 0)) := by
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q => kinkFamily win h u (b j q) :=
    hw.contMDiff_kinkFamily_comp h u (hb.1 j)
  rcases hw.core_cases hb j s with hout | ⟨w, m, t, hj, ht, hs, -⟩
  · have hev := hw.eventually_kinkFamily_eq h u (hb.1 j).continuous.continuousAt hout
    rw [Filter.EventuallyEq.mfderiv_eq hev]
    exact hb.2.2.1 j s
  · subst hj
    obtain ⟨e, he, hper⟩ := exists_sign_forall_apply_add_int_mul (hb.2.1 (win w).comp) m
    have he0 : e ≠ 0 := by
      rcases he with rfl | rfl <;> norm_num
    have ha := hw.scale_pos w
    have hτ : (win w).side ≠ 0 := by
      rcases hw.side_eq w with e' | e' <;> rw [e'] <;> norm_num
    have hh0 : ((h w : ℤ) : ℝ) ≠ 0 := by
      rcases hh w with e' | e' <;> rw [e'] <;> norm_num
    rw [hs]
    refine injective_mfderiv_add_of_apply_add hg he0 (fun s' r => ?_) ?_
    · show kinkFamily win h u _ = kinkFamily win h u _
      rw [hper]
    rw [mul_zero]
    refine injective_mfderiv_of_eventually_eq_kinkBand (hw.isFibreChart w) hg.contMDiffAt ha.ne'
      hτ hh0 (u := u) (c := (win w).mid) ?_
    have hopen : IsOpen ({y : ℝ × ℝ | |(win w).scale⁻¹ * (y.1 - (win w).mid)| < 2} ∩
        {y : ℝ × ℝ | |(win w).scale⁻¹ * y.2| < 1 / 2}) :=
      (isOpen_lt (f := fun y : ℝ × ℝ => |(win w).scale⁻¹ * (y.1 - (win w).mid)|) (by fun_prop)
        continuous_const).inter
        (isOpen_lt (f := fun y : ℝ × ℝ => |(win w).scale⁻¹ * y.2|) (by fun_prop)
          continuous_const)
    have hmem : (((win w).mid + (win w).scale * t, 0) : ℝ × ℝ) ∈
        {y : ℝ × ℝ | |(win w).scale⁻¹ * (y.1 - (win w).mid)| < 2} ∩
          {y : ℝ × ℝ | |(win w).scale⁻¹ * y.2| < 1 / 2} := by
      refine ⟨?_, by simp⟩
      have e1 : (win w).scale⁻¹ * ((win w).mid + (win w).scale * t - (win w).mid) = t := by
        field_simp
        ring
      show |(win w).scale⁻¹ * ((win w).mid + (win w).scale * t - (win w).mid)| < 2
      rw [e1]
      exact lt_of_le_of_lt ht one_lt_two
    filter_upwards [hopen.mem_nhds hmem] with y hy
    have h1 := hw.kinkFamily_band h u w hy.1 hy.2.le
    have e1 : (win w).mid + (win w).scale * ((win w).scale⁻¹ * (y.1 - (win w).mid)) = y.1 := by
      field_simp
      ring
    have e2 : (win w).scale * ((win w).scale⁻¹ * y.2) = y.2 := by
      field_simp
    rw [e1, e2] at h1
    exact h1

/-- A point of a core outside the boxes of all windows is not a point of the kinked core of a
window. -/
theorem core_ne_kinkBand (hb : IsTwistedBandGerm I b) (h : W → ℤ)
    (hh : ∀ w, h w = 1 ∨ h w = -1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {j : Fin n} {s : ℝ}
    (hout : ∀ w, b j (s, 0) ∉ (win w).chart '' kinkBox 1) (w : W) {t : ℝ} (ht : |t| ≤ 1) :
    b j (s, 0) ≠ (win w).chart (kinkBand (h w) u (win w).side t 0) := by
  intro heq
  have hh' : ((h w : ℤ) : ℝ) = 1 ∨ ((h w : ℤ) : ℝ) = -1 := by
    rcases hh w with e' | e' <;> rw [e'] <;> norm_num
  obtain ⟨h0, h1⟩ := abs_kinkBand_core_le hh' hu (win w).side ht
  obtain ⟨-, m, t₁, -, -, hQ⟩ := hw.core_eq_chart hb (lt_of_le_of_lt h0 one_lt_two)
    (lt_of_le_of_lt h1 one_lt_two) heq
  have htt : t = t₁ := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hQ
    simpa [kinkBand_apply_two] using this
  subst htt
  refine hout w ⟨!₂[t, 0, t], ⟨by simpa using ht, by simp, by simp⟩, ?_⟩
  rw [heq, hQ]

/-- **The cores of the bands with kinks are embedded and pairwise disjoint**, for sizes of the
kinks in `[0, 1]`. -/
theorem injOn_kinkFamily_core (hb : IsTwistedBandGerm I b) (h : W → ℤ)
    (hh : ∀ w, h w = 1 ∨ h w = -1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    InjOn (fun x : Fin n × ℝ => kinkFamily win h u (b x.1 (x.2, 0)))
      {x | x.2 ∈ Ico 0 (2 * Real.pi)} := by
  have hfix : ∀ {j : Fin n} {s : ℝ}, (∀ w, b j (s, 0) ∉ (win w).chart '' kinkBox 1) →
      kinkFamily win h u (b j (s, 0)) = b j (s, 0) := fun hout =>
    Fibred.implants_of_forall_notMem hout
  have hh' : ∀ w, ((h w : ℤ) : ℝ) = 1 ∨ ((h w : ℤ) : ℝ) = -1 := by
    intro w
    rcases hh w with e' | e' <;> rw [e'] <;> norm_num
  rintro ⟨i, s⟩ hs ⟨j, s'⟩ hs' heq
  have heq' : kinkFamily win h u (b i (s, 0)) = kinkFamily win h u (b j (s', 0)) := heq
  rcases hw.core_cases hb i s with hi | ⟨w, m, t, hwi, ht, -, hit⟩ <;>
    rcases hw.core_cases hb j s' with hj | ⟨w', m', t', hwj, ht', -, hjt⟩
  · rw [hfix hi, hfix hj] at heq'
    exact hb.2.2.2.1 hs hs' heq'
  · rw [hfix hi, hjt, hw.kinkFamily_core h u w' (lt_of_le_of_lt ht' one_lt_two)] at heq'
    exact absurd heq' (hw.core_ne_kinkBand hb h hh hu hi w' ht')
  · rw [hfix hj, hit, hw.kinkFamily_core h u w (lt_of_le_of_lt ht one_lt_two)] at heq'
    exact absurd heq'.symm (hw.core_ne_kinkBand hb h hh hu hj w ht)
  · rw [hit, hjt, hw.kinkFamily_core h u w (lt_of_le_of_lt ht one_lt_two),
      hw.kinkFamily_core h u w' (lt_of_le_of_lt ht' one_lt_two)] at heq'
    obtain ⟨h0, h1⟩ := abs_kinkBand_core_le (hh' w) hu (win w).side ht
    obtain ⟨h0', h1'⟩ := abs_kinkBand_core_le (hh' w') hu (win w').side ht'
    have hww : w = w' := by
      by_contra hne
      exact hw.disjoint w w' hne _ _ (lt_of_le_of_lt h0 one_lt_two)
        (lt_of_le_of_lt h1 one_lt_two) (lt_of_le_of_lt h0' one_lt_two)
        (lt_of_le_of_lt h1' one_lt_two) (congrArg p heq')
    subst hww
    have hQ := (hw.isFibreChart w).injective heq'
    have htt : t = t' := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hQ
      simpa [kinkBand_apply_two] using this
    subst htt
    exact hb.2.2.2.1 hs hs' (hit.trans hjt.symm)

/-- **The bands with kinks are a germ of a family of bands**, for sizes of the kinks in
`[0, 1]`. -/
theorem isTwistedBandGerm_kinkFamily [T2Space M] [Finite W] (hb : IsTwistedBandGerm I b)
    (h : W → ℤ) (hh : ∀ w, h w = 1 ∨ h w = -1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsTwistedBandGerm I fun i q => kinkFamily win h u (b i q) := by
  refine ⟨fun i => hw.contMDiff_kinkFamily_comp h u (hb.1 i),
    fun i => ?_, fun i s => hw.injective_mfderiv_kinkFamily hb h hh u i s,
    hw.injOn_kinkFamily_core hb h hh hu, fun i s => ?_⟩
  · rcases hb.2.1 i with hp | hp
    · exact Or.inl fun s r => congrArg (kinkFamily win h u) (hp s r)
    · exact Or.inr fun s r => congrArg (kinkFamily win h u) (hp s r)
  · show I.IsInteriorPoint (kinkFamily win h u (b i (s, 0)))
    rcases hw.core_cases hb i s with hi | ⟨w, m, t, -, ht, -, hit⟩
    · rw [kinkFamily, Fibred.implants_of_forall_notMem hi]
      exact hb.2.2.2.2 i s
    · rw [hit, hw.kinkFamily_core h u w (lt_of_le_of_lt ht one_lt_two)]
      exact (hw.isFibreChart w).isInteriorPoint _

/-- **The kinks of all windows at once.**  For a germ of a family of bands `b` with a system of
windows and signs `h w = ±1`, the maps `Ξ u` which implant the kink maps of the bump through the
charts of the windows are a family of kinks: they are smooth in `u` and the point together, the
bands `Ξ u ∘ b` are a germ of a family of bands for `0 ≤ u ≤ 1`, are the bands with a kink of
sign `h w` and size `u` in the window `w`, and are the bands `b` near the points of the cores
outside the windows. -/
theorem isKinkFamily_kinkFamily [T2Space M] [Finite W] (hb : IsTwistedBandGerm I b) (h : W → ℤ)
    (hh : ∀ w, h w = 1 ∨ h w = -1) : IsKinkFamily I b win h (kinkFamily win h) where
  contMDiff := hw.contMDiff_kinkFamily h
  isTwistedBandGerm u hu := hw.isTwistedBandGerm_kinkFamily hb h hh hu
  apply_window u w t r ht hr := hw.kinkFamily_band h u w ht hr
  eventually_eq u j s hout := by
    refine hw.eventually_kinkFamily_eq h u (hb.1 j).continuous.continuousAt ?_
    rintro w ⟨q, hq, hqe⟩
    obtain ⟨hj, m, hm⟩ := hw.column w j s q (lt_of_le_of_lt hq.1 one_lt_two)
      (lt_of_le_of_lt hq.2.1 one_lt_two) (congrArg p hqe.symm)
    have ha := hw.scale_pos w
    have h2 := hout w hj.symm m
    rw [abs_div, abs_of_pos ha, le_div_iff₀ ha] at h2
    linarith

end IsWindowSystem

/-- **Existence of a family of kinks**: a germ of a family of bands with a system of windows has
a family of kinks with any signs `h w = ±1`. -/
theorem exists_kinkFamily [T2Space M] [Finite W] (hw : IsWindowSystem o p b win)
    (hb : IsTwistedBandGerm I b) (h : W → ℤ) (hh : ∀ w, h w = 1 ∨ h w = -1) :
    ∃ Ξ : ℝ → M → M, IsKinkFamily I b win h Ξ :=
  ⟨kinkFamily win h, hw.isKinkFamily_kinkFamily hb h hh⟩

end Skein.FramedKink
