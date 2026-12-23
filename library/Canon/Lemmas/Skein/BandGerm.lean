/-
Band germs: isotopy of framed links from conditions along the core curves only.
-/
import Canon.Skein.FramedLink
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Skein.SubBand
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Canon.Lemmas.Skein.BandGerm.Basic

/-!
# Band germs

A family of bands in a manifold `M` is determined up to isotopy by its behaviour along the core
curves.  A *band germ* (`Skein.IsBandGerm`) is a family of smooth maps `b i : ℝ × ℝ → M`, of
period `1` in the first variable, whose core curves `s ↦ b i (s, 0)` are embedded, pairwise
disjoint closed curves in the interior of `M` and whose differential is injective at the points
of the cores; nothing is asked away from the cores.

## Main results

* `Skein.exists_pos_forall_isBandFamily_thinBand`: tubular neighbourhoods with a parameter.  For
  a jointly smooth family `Φ u` of band germs, `u ∈ [0, 1]`, there is one `ε > 0` such that the
  thinner bands `(s, t) ↦ Φ u i (s, w * t)`, `0 < w ≤ ε`, are families of pairwise disjoint
  embedded annuli (`Skein.IsBandFamily`) for all `u ∈ [0, 1]`.
* `Skein.FramedLink.bandIsotopic_thinBand`: a framed link is joined by an isotopy of bands to
  the framed link swept out by thinner bands.
* `Skein.FramedLink.isotopic_of_isBandGerm_family`: if `Φ 0` and `Φ 1` are families of embedded
  annuli and `Φ u` is a family of band germs for `u ∈ [0, 1]`, the framed links swept out by
  `Φ 0` and `Φ 1` are isotopic.  So an isotopy between two explicit framed links is checked on
  the cores only.

* `Skein.FramedLink.isotopic_of_core_eq`: in a normed space, two framed links with the same
  cores whose bands leave the cores to the same side are isotopic.
* `Skein.isBandFamily_curveBand`, `Skein.exists_pos_forall_exists_framedLink_curveBand`: in a
  normed space, the thin bands `Skein.curveBand c v w` along embedded closed curves `c i` with
  nowhere tangent fields `v i` are families of pairwise disjoint embedded annuli, and sweep out
  the framed link of the points `c i θ + a • v i θ`, `|a| ≤ w`.
* `Skein.FramedLink.bandIsotopic_curveBand_family`,
  `Skein.FramedLink.exists_pos_forall_bandIsotopic_of_curve_family`: a smooth deformation of such
  curves and fields gives an isotopy of bands between the framed links swept out at its two ends.
  These statements are about plain curves and fields, with no structure of link in them.

The proofs read the maps in charts of `M`: injectivity of the differential is an open condition
and gives local injectivity, uniformly in the parameter, and a compactness argument
(`NormalBand.exists_pos_forall_injOn_shift`) turns this into the uniform width.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

omit [IsManifold I ∞ M] in
/-- The slice `q ↦ Φ (u, q)` of a smooth map of `ℝ × E₂` is smooth. -/
theorem contMDiff_slice {Φ : ℝ × E₂ → M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × E₂) I ∞ Φ) (u : ℝ) :
    ContMDiff 𝓘(ℝ, E₂) I ∞ fun q : E₂ => Φ (u, q) :=
  hΦ.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))

/-- The derivative of a slice of a map of `ℝ × E₂` read in a chart of the target: it is the
derivative of the whole map restricted to the second factor. -/
theorem fderiv_extChartAt_comp_slice {Φ : ℝ × E₂ → M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × E₂) I ∞ Φ)
    (y : M) {x : ℝ × E₂} (hx : Φ x ∈ (extChartAt I y).source) :
    fderiv ℝ (extChartAt I y ∘ fun q : E₂ => Φ (x.1, q)) x.2 =
      (fderiv ℝ (extChartAt I y ∘ Φ) x).comp (ContinuousLinearMap.inr ℝ ℝ E₂) := by
  have hW : IsOpen (Φ ⁻¹' (extChartAt I y).source) :=
    isOpen_preimage_extChartAt_source hΦ.continuous y
  have hg : DifferentiableAt ℝ (extChartAt I y ∘ Φ) x :=
    ((contDiffOn_extChartAt_comp hΦ y).contDiffAt (hW.mem_nhds hx)).differentiableAt
      (by simp)
  have hι : HasFDerivAt (fun q : E₂ => (x.1, q)) (ContinuousLinearMap.inr ℝ ℝ E₂) x.2 :=
    (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
  have hcomp : HasFDerivAt ((extChartAt I y ∘ Φ) ∘ fun q : E₂ => (x.1, q))
      ((fderiv ℝ (extChartAt I y ∘ Φ) x).comp (ContinuousLinearMap.inr ℝ ℝ E₂)) x.2 :=
    HasFDerivAt.comp x.2 (by exact hg.hasFDerivAt) hι
  exact hcomp.fderiv

/-- Near a point where the differential of the slice is injective, the differentials of the
slices of a smooth map of `ℝ × E₂` are injective. -/
theorem eventually_injective_mfderiv_slice [FiniteDimensional ℝ E₂] {Φ : ℝ × E₂ → M}
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × E₂) I ∞ Φ) {x₀ : ℝ × E₂}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x₀.1, q)) x₀.2)) :
    ∀ᶠ x in 𝓝 x₀, Function.Injective (mfderiv 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x.1, q)) x.2) := by
  set y : M := Φ x₀ with hy
  set W : Set (ℝ × E₂) := Φ ⁻¹' (extChartAt I y).source with hWdef
  have hW : IsOpen W := isOpen_preimage_extChartAt_source hΦ.continuous y
  have hx₀ : x₀ ∈ W := mem_extChartAt_source (I := I) y
  have hg : ContDiffOn ℝ ∞ (extChartAt I y ∘ Φ) W := contDiffOn_extChartAt_comp hΦ y
  have hcont : ContinuousOn (fun x : ℝ × E₂ =>
      (fderiv ℝ (extChartAt I y ∘ Φ) x).comp (ContinuousLinearMap.inr ℝ ℝ E₂)) W :=
    (hg.continuousOn_fderiv_of_isOpen hW (by simp)).clm_comp continuousOn_const
  have hopen : IsOpen (W ∩ (fun x : ℝ × E₂ =>
      (fderiv ℝ (extChartAt I y ∘ Φ) x).comp (ContinuousLinearMap.inr ℝ ℝ E₂)) ⁻¹'
        {L : E₂ →L[ℝ] E | Function.Injective L}) :=
    hcont.isOpen_inter_preimage hW ContinuousLinearMap.isOpen_injective
  have hmem : x₀ ∈ W ∩ (fun x : ℝ × E₂ =>
      (fderiv ℝ (extChartAt I y ∘ Φ) x).comp (ContinuousLinearMap.inr ℝ ℝ E₂)) ⁻¹'
        {L : E₂ →L[ℝ] E | Function.Injective L} := by
    refine ⟨hx₀, ?_⟩
    rw [mem_preimage, mem_ofPred_eq, ← fderiv_extChartAt_comp_slice hΦ y hx₀]
    exact (injective_mfderiv_iff_fderiv_extChartAt_comp (contMDiff_slice hΦ x₀.1) y hx₀).1 hinj
  filter_upwards [hopen.mem_nhds hmem] with x hx
  obtain ⟨hxW, hxinj⟩ := hx
  rw [mem_preimage, mem_ofPred_eq, ← fderiv_extChartAt_comp_slice hΦ y hxW] at hxinj
  exact (injective_mfderiv_iff_fderiv_extChartAt_comp (contMDiff_slice hΦ x.1) y hxW).2 hxinj

/-- Near a point where the differential of the slice is injective, a smooth map of `ℝ × E₂`
is injective on each slice: the map `x ↦ (x.1, Φ x)` is injective on a neighbourhood. -/
theorem exists_nhds_injOn_prodMk_of_injective_mfderiv_slice [FiniteDimensional ℝ E₂]
    {Φ : ℝ × E₂ → M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × E₂) I ∞ Φ) {x₀ : ℝ × E₂}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x₀.1, q)) x₀.2)) :
    ∃ U ∈ 𝓝 x₀, InjOn (fun x : ℝ × E₂ => (x.1, Φ x)) U := by
  set y : M := Φ x₀ with hy
  have hW : IsOpen (Φ ⁻¹' (extChartAt I y).source) :=
    isOpen_preimage_extChartAt_source hΦ.continuous y
  have hx₀ : x₀ ∈ Φ ⁻¹' (extChartAt I y).source := mem_extChartAt_source (I := I) y
  have hg : HasStrictFDerivAt (extChartAt I y ∘ Φ) (fderiv ℝ (extChartAt I y ∘ Φ) x₀) x₀ :=
    ((contDiffOn_extChartAt_comp hΦ y).contDiffAt (hW.mem_nhds hx₀)).hasStrictFDerivAt (by simp)
  have hG : HasStrictFDerivAt (fun x : ℝ × E₂ => (x.1, (extChartAt I y ∘ Φ) x))
      ((ContinuousLinearMap.fst ℝ ℝ E₂).prod (fderiv ℝ (extChartAt I y ∘ Φ) x₀)) x₀ :=
    hasStrictFDerivAt_fst.prodMk hg
  have hslice : Function.Injective
      ((fderiv ℝ (extChartAt I y ∘ Φ) x₀).comp (ContinuousLinearMap.inr ℝ ℝ E₂)) := by
    rw [← fderiv_extChartAt_comp_slice hΦ y hx₀]
    exact (injective_mfderiv_iff_fderiv_extChartAt_comp (contMDiff_slice hΦ x₀.1) y hx₀).1 hinj
  have hDinj : Function.Injective
      ((ContinuousLinearMap.fst ℝ ℝ E₂).prod (fderiv ℝ (extChartAt I y ∘ Φ) x₀)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨du, dq⟩ hw
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero]
      at hw
    obtain ⟨hdu, hw2⟩ := hw
    subst hdu
    have h0 : (fderiv ℝ (extChartAt I y ∘ Φ) x₀).comp (ContinuousLinearMap.inr ℝ ℝ E₂) dq = 0 := by
      simpa using hw2
    have hdq : dq = 0 := by
      apply hslice
      rw [h0, map_zero]
    rw [hdq]
    rfl
  obtain ⟨U, hU, hUinj⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt hG hDinj
  refine ⟨U, hU, fun a ha b hb hab => hUinj ha hb ?_⟩
  simp only [Prod.mk.injEq] at hab ⊢
  exact ⟨hab.1, by simp only [Function.comp_apply, hab.2]⟩

/-! ### Band germs -/

/-- The maps `b i : ℝ × ℝ → M` are germs of bands along their core curves `s ↦ b i (s, 0)`: each
map is smooth and has period `1` in the first variable, its differential is injective at the
points of the core, the cores are closed curves which are embedded and pairwise disjoint (two
points of cores coincide only on the same core, at parameters differing by an integer), and the
cores lie in the interior of `M`.  Nothing is asked away from the cores. -/
def IsBandGerm (I : ModelWithCorners ℝ E H) {n : ℕ} (b : Fin n → ℝ × ℝ → M) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) ∧
  (∀ i s t, b i (s + 1, t) = b i (s, t)) ∧
  (∀ i s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0))) ∧
  (∀ i j s s', b i (s, 0) = b j (s', 0) → i = j ∧ ∃ k : ℤ, s' = s + k) ∧
  ∀ i s, I.IsInteriorPoint (b i (s, 0))

/-- The bands `b i` made thinner by the factor `w`: the point of parameter `(s, t)` is
`b i (s, w * t)`. -/
def thinBand {n : ℕ} (w : ℝ) (b : Fin n → ℝ × ℝ → M) (i : Fin n) (p : ℝ × ℝ) : M :=
  b i (widthAffine 0 w p)

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The points of the thinner bands. -/
theorem thinBand_apply {n : ℕ} (w : ℝ) (b : Fin n → ℝ × ℝ → M) (i : Fin n) (s t : ℝ) :
    thinBand w b i (s, t) = b i (s, w * t) := by
  simp [thinBand]

omit [IsManifold I ∞ M] in
/-- A smooth map of the strip with period `1` in the first variable has injective differential
at `(s + k, t)` as soon as it has at `(s, t)`, for every integer `k`. -/
theorem injective_mfderiv_add_int_of_periodic {f : ℝ × ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (hper : ∀ s t, f (s + 1, t) = f (s, t)) (k : ℤ)
    {s t : ℝ} (h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, t))) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s + k, t)) := by
  set T : ℝ × ℝ → ℝ × ℝ := fun p => p + ((k : ℝ), (0 : ℝ)) with hT
  have hTd : HasFDerivAt T (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, t) :=
    (hasFDerivAt_id (s, t)).add_const _
  have hTm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) T (s, t) :=
    hTd.differentiableAt.mdifferentiableAt
  have hTp : T (s, t) = (s + k, t) := by simp [hT]
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (T (s, t)) := hf.mdifferentiableAt (by simp)
  have e : f ∘ T = f := by
    funext p
    have hp : T p = (p.1 + k, p.2) := by
      rw [hT]
      exact Prod.ext rfl (add_zero p.2)
    rw [Function.comp_apply, hp]
    exact apply_add_int_of_periodic hper k p.1 p.2
  have hcomp := mfderiv_comp (s, t) hfd hTm
  rw [e, mfderiv_eq_fderiv, hTd.fderiv, hTp] at hcomp
  rw [hcomp] at h
  intro a b hab
  exact h hab

/-- Immersion near the cores, with a uniform width.  For a jointly smooth family `Φ u` of band
germs, `u ∈ [0, 1]`, there is `ε > 0` such that at every parameter `(s, a)` with `|a| ≤ ε` the
differential of `Φ u i` is injective and the point `Φ u i (s, a)` is an interior point. -/
theorem exists_pos_forall_injective_mfderiv_of_isBandGerm {n : ℕ} {Φ : ℝ → Fin n → ℝ × ℝ → M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Φ u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i : Fin n) (s a : ℝ), |a| ≤ ε →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ u i) (s, a)) ∧
        I.IsInteriorPoint (Φ u i (s, a)) := by
  have key : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s a : ℝ, |a| ≤ ε →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ u i) (s, a)) ∧
        I.IsInteriorPoint (Φ u i (s, a)) := by
    intro i
    set P : Set (ℝ × ℝ × ℝ) := {x | Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => Φ x.1 i q) x.2) ∧
        I.IsInteriorPoint (Φ x.1 i x.2)} with hP
    set K₀ : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ {0}) with hK₀
    have hK₀c : IsCompact K₀ := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
    have hsub : K₀ ⊆ interior P := by
      rintro ⟨u, s, a⟩ ⟨hu, -, ha⟩
      have ha0 : a = 0 := ha
      subst ha0
      rw [mem_interior_iff_mem_nhds]
      have h1 := eventually_injective_mfderiv_slice (hΦ i) (x₀ := (u, (s, (0 : ℝ))))
        ((hgerm u hu).2.2.1 i s)
      have hopen : IsOpen ((fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2) ⁻¹' I.interior M) :=
        (I.isOpen_interior (M := M) (n := ∞) (by simp)).preimage (hΦ i).continuous
      have h2 : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (u, (s, (0 : ℝ))), I.IsInteriorPoint (Φ x.1 i x.2) :=
        hopen.mem_nhds ((hgerm u hu).2.2.2.2 i s)
      filter_upwards [h1, h2] with x hx1 hx2
      exact ⟨hx1, hx2⟩
    obtain ⟨δ, hδ, hδsub⟩ := hK₀c.exists_thickening_subset_open isOpen_interior hsub
    refine ⟨δ / 2, by positivity, fun u hu s a ha => ?_⟩
    set s₀ := toIcoMod (one_pos : (0 : ℝ) < 1) 0 s with hs₀
    have hs₀mem : s₀ ∈ Icc (0 : ℝ) 1 := by
      have := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s
      rw [zero_add] at this
      exact ⟨this.1, this.2.le⟩
    have hs : s = s₀ + (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s : ℤ) := by
      have := toIcoMod_add_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) 0 s
      rw [zsmul_eq_mul, mul_one] at this
      exact this.symm
    have hx : ((u, (s₀, a)) : ℝ × ℝ × ℝ) ∈ Metric.thickening δ K₀ := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(u, (s₀, 0)), ⟨hu, hs₀mem, rfl⟩, ?_⟩
      have hd : dist ((u, (s₀, a)) : ℝ × ℝ × ℝ) (u, (s₀, 0)) = |a| := by
        simp [Prod.dist_eq]
      rw [hd]
      linarith
    obtain ⟨hx1, hx2⟩ := interior_subset (hδsub hx)
    rw [hs]
    refine ⟨injective_mfderiv_add_int_of_periodic ((hgerm u hu).1 i) ((hgerm u hu).2.1 i) _
      hx1, ?_⟩
    rw [apply_add_int_of_periodic ((hgerm u hu).2.1 i)]
    exact hx2
  choose ε hε hεi using key
  obtain ⟨δ, hδ, hδi⟩ := NormalBand.exists_pos_forall_le ε hε
  exact ⟨δ, hδ, fun u hu i s a ha => hεi i u hu s a (ha.trans (hδi i))⟩

/-- Injectivity near the cores, with a uniform width.  For a jointly smooth family `Φ u` of
band germs, `u ∈ [0, 1]`, there is `ε > 0` such that two parameters `(s, a)`, `(s', a')` with
`|a|, |a'| ≤ ε` have the same image under `Φ u i` and `Φ u j` only if `i = j`, `a = a'` and
`s' - s` is an integer. -/
theorem exists_pos_forall_eq_of_isBandGerm [T2Space M] {n : ℕ} {Φ : ℝ → Fin n → ℝ × ℝ → M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Φ u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i j : Fin n) (s a s' a' : ℝ), |a| ≤ ε → |a'| ≤ ε →
      Φ u i (s, a) = Φ u j (s', a') → i = j ∧ a = a' ∧ ∃ k : ℤ, s' = s + k := by
  set Ψ : Fin n → ℝ × ℝ × ℝ → ℝ × M := fun i x => (x.1, Φ x.1 i x.2) with hΨ
  have hΨc : ∀ i, Continuous (Ψ i) := fun i => continuous_fst.prodMk (hΦ i).continuous
  set τ : ℤ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun k x => (x.1, x.2.1 + k, x.2.2) with hτ
  have hτc : ∀ k, Continuous (τ k) := fun k =>
    continuous_fst.prodMk (((continuous_fst.comp continuous_snd).add continuous_const).prodMk
      (continuous_snd.comp continuous_snd))
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc (-1) 1 with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  set h : ℝ × ℝ × ℝ → ℝ := fun x => |x.2.2| with hh
  have hhc : Continuous h := (continuous_snd.comp continuous_snd).abs
  have h0 : ∀ i j, ∀ x ∈ K, ∀ y ∈ K, h x ≤ 0 → h y ≤ 0 → Ψ i x = Ψ j y →
      i = j ∧ ∃ (k : ℤ) (U : Set (ℝ × ℝ × ℝ)), IsOpen U ∧ InjOn (Ψ i) U ∧ x ∈ U ∧
        τ k y ∈ U := by
    rintro i j ⟨u, s, a⟩ ⟨hu, -⟩ ⟨u', s', a'⟩ - ha ha' heq
    have ha0 : a = 0 := abs_nonpos_iff.1 ha
    have ha0' : a' = 0 := abs_nonpos_iff.1 ha'
    subst ha0 ha0'
    simp only [hΨ, Prod.mk.injEq] at heq
    obtain ⟨huu, hcc⟩ := heq
    subst huu
    obtain ⟨hij, k, hk⟩ := (hgerm u hu).2.2.2.1 i j s s' hcc
    obtain ⟨U₀, hU₀, hU₀inj⟩ := exists_nhds_injOn_prodMk_of_injective_mfderiv_slice (hΦ i)
      (x₀ := (u, (s, (0 : ℝ)))) ((hgerm u hu).2.2.1 i s)
    obtain ⟨U, hUU₀, hUo, hU⟩ := mem_nhds_iff.1 hU₀
    refine ⟨hij, -k, U, hUo, hU₀inj.mono hUU₀, hU, ?_⟩
    have : s' + ((-k : ℤ) : ℝ) = s := by
      rw [hk]
      push_cast
      ring
    show ((u, s' + ((-k : ℤ) : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ) ∈ U
    rw [this]
    exact hU
  obtain ⟨ε₀, hε₀, hmain⟩ := NormalBand.exists_pos_forall_injOn_shift hΨc hτc hK hhc h0
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun u hu i j s a s' a' ha ha' heq => ?_⟩
  have hper : ∀ (i : Fin n) (k : ℤ) (s a : ℝ), Φ u i (s + k, a) = Φ u i (s, a) := fun i k s a =>
    apply_add_int_of_periodic ((hgerm u hu).2.1 i) k s a
  set s₀ := toIcoMod (one_pos : (0 : ℝ) < 1) 0 s with hs₀
  set s₀' := toIcoMod (one_pos : (0 : ℝ) < 1) 0 s' with hs₀'
  have hs₀mem : s₀ ∈ Icc (0 : ℝ) 1 := by
    have := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have hs₀mem' : s₀' ∈ Icc (0 : ℝ) 1 := by
    have := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s'
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have hs : s = s₀ + (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s : ℤ) := by
    have := toIcoMod_add_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) 0 s
    rw [zsmul_eq_mul, mul_one] at this
    exact this.symm
  have hs' : s' = s₀' + (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s' : ℤ) := by
    have := toIcoMod_add_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) 0 s'
    rw [zsmul_eq_mul, mul_one] at this
    exact this.symm
  have ha1 : |a| ≤ 1 := ha.trans (min_le_right _ _)
  have ha1' : |a'| ≤ 1 := ha'.trans (min_le_right _ _)
  have hxK : ((u, s₀, a) : ℝ × ℝ × ℝ) ∈ K := ⟨hu, hs₀mem, abs_le.1 ha1⟩
  have hyK : ((u, s₀', a') : ℝ × ℝ × ℝ) ∈ K := ⟨hu, hs₀mem', abs_le.1 ha1'⟩
  have hxy : Ψ i (u, s₀, a) = Ψ j (u, s₀', a') := by
    simp only [hΨ, Prod.mk.injEq, true_and]
    rw [← hper i (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s) s₀ a,
      ← hper j (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s') s₀' a', ← hs, ← hs']
    exact heq
  obtain ⟨hij, k, U, hUo, hUinj, hxU, hyU⟩ :=
    hmain i j _ hxK _ hyK (ha.trans (min_le_left _ _)) (ha'.trans (min_le_left _ _)) hxy
  subst hij
  have hval : Ψ i (u, s₀, a) = Ψ i (τ k (u, s₀', a')) := by
    rw [hxy]
    simp only [hΨ, hτ, Prod.mk.injEq, true_and]
    exact (hper i k s₀' a').symm
  have hpair := hUinj hxU hyU hval
  simp only [hτ, Prod.mk.injEq, true_and] at hpair
  obtain ⟨e1, e2⟩ := hpair
  refine ⟨rfl, e2, toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s' - toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s
    - k, ?_⟩
  push_cast
  rw [hs', hs] at *
  linarith

/-- **Tubular neighbourhoods of band germs, with a uniform width.**  For a jointly smooth
family `Φ u` of band germs, `u ∈ [0, 1]`, there is `ε > 0` such that for every `u ∈ [0, 1]` and
every `0 < w ≤ ε` the thinner bands `(s, t) ↦ Φ u i (s, w * t)` form a family of pairwise
disjoint embedded annuli in the interior of `M`. -/
theorem exists_pos_forall_isBandFamily_thinBand [T2Space M] {n : ℕ}
    {Φ : ℝ → Fin n → ℝ × ℝ → M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Φ u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ w : ℝ, 0 < w → w ≤ ε →
      IsBandFamily I (thinBand w (Φ u)) := by
  obtain ⟨ε₁, hε₁, hA⟩ := exists_pos_forall_eq_of_isBandGerm hΦ hgerm
  obtain ⟨ε₂, hε₂, hB⟩ := exists_pos_forall_injective_mfderiv_of_isBandGerm hΦ hgerm
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u hu w hw hwε => ?_⟩
  have habs : ∀ t : ℝ, |t| ≤ 1 → |w * t| ≤ min ε₁ ε₂ := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le ht).trans hwε
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_,
    fun i s t ht => ?_⟩
  · exact ((hgerm u hu).1 i).comp (contDiff_widthAffine 0 w).contMDiff
  · rw [thinBand_apply, thinBand_apply]
    exact (hgerm u hu).2.1 i s _
  · refine injective_mfderiv_comp_widthAffine ((hgerm u hu).1 i) 0 hw.ne' (s, t) ?_
    rw [widthAffine_apply, zero_add]
    exact (hB u hu i s (w * t) ((habs t ht).trans (min_le_right _ _))).1
  · rw [thinBand_apply, thinBand_apply] at heq
    obtain ⟨hij, htt, hk⟩ := hA u hu i j s (w * t) s' (w * t')
      ((habs t ht).trans (min_le_left _ _)) ((habs t' ht').trans (min_le_left _ _)) heq
    exact ⟨hij, mul_left_cancel₀ hw.ne' htt, hk⟩
  · rw [thinBand_apply]
    exact (hB u hu i s (w * t) ((habs t ht).trans (min_le_right _ _))).2

omit [IsManifold I ∞ M] in
/-- A family of pairwise disjoint embedded annuli is a family of band germs. -/
theorem IsBandFamily.isBandGerm {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    IsBandGerm I b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  refine ⟨h1, h2, fun i s => h3 i s 0 h0, fun i j s s' h => ?_, fun i s => h5 i s 0 h0⟩
  obtain ⟨hij, -, hk⟩ := h4 i j s 0 s' 0 h0 h0 h
  exact ⟨hij, hk⟩

omit [IsManifold I ∞ M] in
/-- Thinner bands of a family of pairwise disjoint embedded annuli form such a family. -/
theorem IsBandFamily.thinBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) : IsBandFamily I (thinBand w b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have habs : ∀ t : ℝ, |t| ≤ 1 → |w * t| ≤ 1 := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le ht).trans hw1
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_,
    fun i s t ht => ?_⟩
  · exact (h1 i).comp (contDiff_widthAffine 0 w).contMDiff
  · rw [thinBand_apply, thinBand_apply]
    exact h2 i s _
  · refine injective_mfderiv_comp_widthAffine (h1 i) 0 hw.ne' (s, t) ?_
    rw [widthAffine_apply, zero_add]
    exact h3 i s (w * t) (habs t ht)
  · rw [thinBand_apply, thinBand_apply] at heq
    obtain ⟨hij, htt, hk⟩ := h4 i j s (w * t) s' (w * t') (habs t ht) (habs t' ht') heq
    exact ⟨hij, mul_left_cancel₀ hw.ne' htt, hk⟩
  · rw [thinBand_apply]
    exact h5 i s (w * t) (habs t ht)

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- Thinning by the factor `1` changes nothing. -/
theorem thinBand_one {n : ℕ} (b : Fin n → ℝ × ℝ → M) : thinBand 1 b = b := by
  funext i p
  simp [thinBand, widthAffine]

omit [IsManifold I ∞ M] in
/-- A framed link is joined by an isotopy of bands to the framed link swept out by thinner
bands: the width shrinks linearly. -/
theorem FramedLink.bandIsotopic_thinBand {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) {L L' : FramedLink I M}
    (hL : (L : Set M) = bandSet b) (hL' : (L' : Set M) = bandSet (thinBand w b)) :
    L.BandIsotopic L' := by
  refine ⟨n, fun u => thinBand ((1 - u) + u * w) b, fun i => ?_, fun u hu => ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, ((1 - p.1) + p.1 * w) * p.2.2) := by
      fun_prop
    have h2 : (fun p : ℝ × ℝ × ℝ => thinBand ((1 - p.1) + p.1 * w) b i p.2) =
        b i ∘ fun p : ℝ × ℝ × ℝ => (p.2.1, ((1 - p.1) + p.1 * w) * p.2.2) := by
      funext p
      simp [thinBand, widthAffine]
    rw [h2]
    exact (hb.1 i).comp h1.contMDiff
  · refine hb.thinBand ?_ ?_
    · rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · have := mul_pos h0 hw
        linarith [hu.2]
    · have := mul_le_mul_of_nonneg_left hw1 hu.1
      linarith
  · rw [hL]
    simp [thinBand_one]
  · rw [hL']
    simp

/-- **Isotopy from a family of band germs.**  Let `Φ u`, `u ∈ ℝ`, be a jointly smooth family
of maps of the strip such that `Φ u` is a family of band germs for every `u ∈ [0, 1]`: the core
curves stay embedded, pairwise disjoint and in the interior, and the differential stays injective
along the cores.  If `Φ 0` and `Φ 1` are families of pairwise disjoint embedded annuli, the
framed links they sweep out are isotopic.  Nothing is asked of the bands `Φ u`, `0 < u < 1`,
away from their cores. -/
theorem FramedLink.isotopic_of_isBandGerm_family [T2Space M] {n : ℕ}
    {Φ : ℝ → Fin n → ℝ × ℝ → M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Φ u))
    (h0 : IsBandFamily I (Φ 0)) (h1 : IsBandFamily I (Φ 1)) {L L' : FramedLink I M}
    (hL : (L : Set M) = bandSet (Φ 0)) (hL' : (L' : Set M) = bandSet (Φ 1)) :
    L.IsotopicB L' := by
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand hΦ hgerm
  set w : ℝ := min ε 1 with hw
  have hw0 : 0 < w := lt_min hε one_pos
  have hwε : w ≤ ε := min_le_left _ _
  have hw1 : w ≤ 1 := min_le_right _ _
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set K₀ : FramedLink I M :=
    ⟨bandSet (thinBand w (Φ 0)), n, _, hfam 0 hu0 w hw0 hwε, rfl⟩ with hK₀
  set K₁ : FramedLink I M :=
    ⟨bandSet (thinBand w (Φ 1)), n, _, hfam 1 hu1 w hw0 hwε, rfl⟩ with hK₁
  have e0 : L.BandIsotopic K₀ := FramedLink.bandIsotopic_thinBand h0 hw0 hw1 hL rfl
  have e1 : L'.BandIsotopic K₁ := FramedLink.bandIsotopic_thinBand h1 hw0 hw1 hL' rfl
  have e01 : K₀.BandIsotopic K₁ := by
    refine ⟨n, fun u => thinBand w (Φ u), fun i => ?_, fun u hu => hfam u hu w hw0 hwε, rfl, rfl⟩
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, (p.2.1, w * p.2.2)) := by fun_prop
    have h2 : (fun p : ℝ × ℝ × ℝ => thinBand w (Φ p.1) i p.2) =
        (fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2) ∘ fun p : ℝ × ℝ × ℝ => (p.1, (p.2.1, w * p.2.2)) := by
      funext p
      simp [thinBand, widthAffine]
    rw [h2]
    exact (hΦ i).comp h1.contMDiff
  exact Relation.EqvGen.trans _ _ _ e0.isotopic
    (Relation.EqvGen.trans _ _ _ e01.isotopic (Relation.EqvGen.symm _ _ e1.isotopic))

/-! ### Normed spaces: the class of a framed link depends only on cores and sides -/

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- In a normed space, a family of bands is a family of pairwise disjoint embedded annuli as soon
as the maps are smooth, have period `1` in the first variable, have injective derivative on the
strip `|t| ≤ 1` and are jointly injective there modulo the period. -/
theorem isBandFamily_iff_fderiv {b : Fin n → ℝ × ℝ → F} :
    IsBandFamily 𝓘(ℝ, F) b ↔
      (∀ i, ContDiff ℝ ∞ (b i)) ∧ (∀ i s t, b i (s + 1, t) = b i (s, t)) ∧
      (∀ i s t, |t| ≤ 1 → Function.Injective (fderiv ℝ (b i) (s, t))) ∧
      ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 → b i (s, t) = b j (s', t') →
        i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k := by
  constructor
  · rintro ⟨h1, h2, h3, h4, -⟩
    refine ⟨fun i => contMDiff_iff_contDiff.1 (h1 i), h2, fun i s t ht => ?_, h4⟩
    have := h3 i s t ht
    rwa [mfderiv_eq_fderiv] at this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => contMDiff_iff_contDiff.2 (h1 i), h2, fun i s t ht => ?_, h4,
      fun i s t _ => BoundarylessManifold.isInteriorPoint⟩
    rw [mfderiv_eq_fderiv]
    exact h3 i s t ht

/-- In a normed space, the maps `b i` are germs of bands as soon as they are smooth, have period
`1` in the first variable, have injective derivative at the points of the cores, and the cores
are jointly injective modulo the period. -/
theorem isBandGerm_iff_fderiv {b : Fin n → ℝ × ℝ → F} :
    IsBandGerm 𝓘(ℝ, F) b ↔
      (∀ i, ContDiff ℝ ∞ (b i)) ∧ (∀ i s t, b i (s + 1, t) = b i (s, t)) ∧
      (∀ i s, Function.Injective (fderiv ℝ (b i) (s, 0))) ∧
      ∀ i j s s', b i (s, 0) = b j (s', 0) → i = j ∧ ∃ k : ℤ, s' = s + k := by
  constructor
  · rintro ⟨h1, h2, h3, h4, -⟩
    refine ⟨fun i => contMDiff_iff_contDiff.1 (h1 i), h2, fun i s => ?_, h4⟩
    have := h3 i s
    rwa [mfderiv_eq_fderiv] at this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => contMDiff_iff_contDiff.2 (h1 i), h2, fun i s => ?_, h4,
      fun i s => BoundarylessManifold.isInteriorPoint⟩
    rw [mfderiv_eq_fderiv]
    exact h3 i s

/-- **The isotopy class of a framed link of a normed space depends only on its cores and on the
side to which the bands leave them.**  Let `b` and `b'` be two families of pairwise disjoint
embedded annuli with the same core curves, such that along each core the transverse derivative
of `b'` is a positive multiple of that of `b` plus a multiple of the velocity of the core.  Then
the framed links they sweep out are isotopic: the straight-line homotopy from `b` to `b'` is a
family of band germs. -/
theorem FramedLink.isotopic_of_core_eq {b b' : Fin n → ℝ × ℝ → F}
    (hb : IsBandFamily 𝓘(ℝ, F) b) (hb' : IsBandFamily 𝓘(ℝ, F) b')
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0))
    (hside : ∀ i s, ∃ c : ℝ, 0 < c ∧ ∃ d : ℝ, fderiv ℝ (b' i) (s, 0) (0, 1) =
      c • fderiv ℝ (b i) (s, 0) (0, 1) + d • fderiv ℝ (b i) (s, 0) (1, 0))
    {L L' : FramedLink 𝓘(ℝ, F) F} (hL : (L : Set F) = bandSet b)
    (hL' : (L' : Set F) = bandSet b') : L.IsotopicB L' := by
  have hb0 := isBandFamily_iff_fderiv.1 hb
  have hb0' := isBandFamily_iff_fderiv.1 hb'
  set Φ : ℝ → Fin n → ℝ × ℝ → F := fun u i p => (1 - u) • b i p + u • b' i p with hΦdef
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, F) ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2 := by
    intro i
    refine contMDiff_iff_contDiff.2 ?_
    exact ((contDiff_const.sub contDiff_fst).smul ((hb0.1 i).comp contDiff_snd)).add
      (contDiff_fst.smul ((hb0'.1 i).comp contDiff_snd))
  have h0 : Φ 0 = b := by
    funext i p
    simp [hΦdef]
  have h1 : Φ 1 = b' := by
    funext i p
    simp [hΦdef]
  -- the velocities of the cores agree
  have hvel : ∀ i s, fderiv ℝ (b' i) (s, 0) (1, 0) = fderiv ℝ (b i) (s, 0) (1, 0) := by
    intro i s
    have hline : HasDerivAt (fun r : ℝ => ((r, (0 : ℝ)) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
    have d1 : HasDerivAt (fun r : ℝ => b' i (r, 0)) (fderiv ℝ (b' i) (s, 0) (1, 0)) s :=
      (((hb0'.1 i).differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s hline
    have d2 : HasDerivAt (fun r : ℝ => b i (r, 0)) (fderiv ℝ (b i) (s, 0) (1, 0)) s :=
      (((hb0.1 i).differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s hline
    have e : (fun r : ℝ => b' i (r, 0)) = fun r : ℝ => b i (r, 0) := funext fun r => hcore i r
    rw [e] at d1
    exact d1.unique d2
  have hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm 𝓘(ℝ, F) (Φ u) := by
    intro u hu
    rw [isBandGerm_iff_fderiv]
    refine ⟨fun i => ?_, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_⟩
    · exact ((hb0.1 i).const_smul (1 - u)).add ((hb0'.1 i).const_smul u)
    · simp only [hΦdef, hb0.2.1 i s t, hb0'.2.1 i s t]
    · have hd : HasFDerivAt (Φ u i)
          ((1 - u) • fderiv ℝ (b i) (s, 0) + u • fderiv ℝ (b' i) (s, 0)) (s, 0) :=
        ((((hb0.1 i).differentiable (by simp)).differentiableAt.hasFDerivAt).const_smul
          (1 - u)).add
          ((((hb0'.1 i).differentiable (by simp)).differentiableAt.hasFDerivAt).const_smul u)
      rw [hd.fderiv]
      obtain ⟨c, hc, d, hcd⟩ := hside i s
      have hinj := hb0.2.2.1 i s 0 (by simp)
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, y⟩ hxy
      have hxy' : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
        simp
      have key : fderiv ℝ (b i) (s, 0) ((x + y * (u * d), y * (1 - u + u * c)) : ℝ × ℝ) = 0 := by
        have e2 : ((x + y * (u * d), y * (1 - u + u * c)) : ℝ × ℝ) =
            (x + y * (u * d)) • ((1 : ℝ), (0 : ℝ)) + (y * (1 - u + u * c)) • ((0 : ℝ), (1 : ℝ)) := by
          simp
        rw [e2, map_add, map_smul, map_smul]
        rw [hxy'] at hxy
        simp only [add_apply, smul_apply, map_add, map_smul, hvel, hcd] at hxy
        rw [← hxy]
        module
      have hz := hinj (a₂ := 0) (by rw [key, map_zero])
      rw [Prod.mk_eq_zero] at hz
      obtain ⟨hz1, hz2⟩ := hz
      have hpos : 0 < 1 - u + u * c := by
        rcases hu.1.eq_or_lt with h | h
        · rw [← h]
          norm_num
        · have := mul_pos h hc
          linarith [hu.2]
      have hy : y = 0 := (mul_eq_zero.1 hz2).resolve_right hpos.ne'
      rw [hy] at hz1
      simp only [zero_mul, add_zero] at hz1
      rw [hz1, hy]
      rfl
    · simp only [hΦdef, hcore] at h
      have h' : b i (s, 0) = b j (s', 0) := by
        have e1 : (1 - u) • b i (s, 0) + u • b i (s, 0) = b i (s, 0) := by module
        have e2 : (1 - u) • b j (s', 0) + u • b j (s', 0) = b j (s', 0) := by module
        rw [e1, e2] at h
        exact h
      obtain ⟨hij, -, hk⟩ := hb0.2.2.2 i j s 0 s' 0 (by simp) (by simp) h'
      exact ⟨hij, hk⟩
  refine FramedLink.isotopic_of_isBandGerm_family hΦ hgerm ?_ ?_ ?_ ?_
  · rw [h0]
    exact hb
  · rw [h1]
    exact hb'
  · rw [h0]
    exact hL
  · rw [h1]
    exact hL'

/-! ### Bands along curves with a transverse field

Closed curves `c i` of period `2π` in a normed space with fields `v i` along them sweep out the
bands `(s, t) ↦ c i (2π s) + (w t) • v i (2π s)` of half-width `w` (`Skein.curveBand`).  The
statements below take plain curves and fields, so that they apply to every way of packaging a
link with a transverse field. -/

/-- The linear change of parameters `(s, t) ↦ (a s, w t)`. -/
noncomputable def bandScale (a w : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The value of the linear change of parameters. -/
theorem bandScale_apply (a w : ℝ) (p : ℝ × ℝ) : bandScale a w p = (a * p.1, w * p.2) := by
  simp [bandScale]

/-- The linear change of parameters is injective when both factors are nonzero. -/
theorem bandScale_injective {a w : ℝ} (ha : a ≠ 0) (hw : w ≠ 0) :
    Function.Injective (bandScale a w) := by
  intro p q h
  rw [bandScale_apply, bandScale_apply, Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ ha h.1) (mul_left_cancel₀ hw h.2)

/-- The band of half-width `w` along the curves `c i` in the direction of the fields `v i`, with
period `1` in the first variable: the point of parameter `(s, t)` on the `i`-th band is
`c i (2π s) + (w t) • v i (2π s)`. -/
noncomputable def curveBand (c v : Fin n → ℝ → F) (w : ℝ) (i : Fin n) (p : ℝ × ℝ) : F :=
  c i (2 * Real.pi * p.1) + (w * p.2) • v i (2 * Real.pi * p.1)

/-- The points of the band along a curve. -/
theorem curveBand_apply (c v : Fin n → ℝ → F) (w : ℝ) (i : Fin n) (s t : ℝ) :
    curveBand c v w i (s, t) = c i (2 * Real.pi * s) + (w * t) • v i (2 * Real.pi * s) :=
  rfl

/-- The centre line of each band is the curve. -/
theorem curveBand_zero_right (c v : Fin n → ℝ → F) (w : ℝ) (i : Fin n) (s : ℝ) :
    curveBand c v w i (s, 0) = c i (2 * Real.pi * s) := by
  simp [curveBand]

/-- The band along periodic curves with periodic fields has period `1` in the first variable. -/
theorem curveBand_add_one {c v : Fin n → ℝ → F}
    (hcp : ∀ i, Function.Periodic (c i) (2 * Real.pi))
    (hvp : ∀ i, Function.Periodic (v i) (2 * Real.pi)) (w : ℝ) (i : Fin n) (s t : ℝ) :
    curveBand c v w i (s + 1, t) = curveBand c v w i (s, t) := by
  have h : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
  simp only [curveBand, h, hcp i _, hvp i _]

/-- The band along smooth curves with smooth fields depends smoothly on the width and the point
together. -/
theorem contDiff_curveBand_uncurry {c v : Fin n → ℝ → F} (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (i : Fin n) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => curveBand c v q.1 i q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => 2 * Real.pi * q.2.1 :=
    contDiff_const.mul (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 * q.2.2 :=
    contDiff_fst.mul (contDiff_snd.comp contDiff_snd)
  exact ((hc i).comp h1).add (h2.smul ((hv i).comp h1))

/-- The band along smooth curves with smooth fields is a smooth map of the plane. -/
theorem contDiff_curveBand {c v : Fin n → ℝ → F} (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (w : ℝ) (i : Fin n) : ContDiff ℝ ∞ (curveBand c v w i) :=
  (contDiff_curveBand_uncurry hc hv i).comp (contDiff_const.prodMk contDiff_id)

/-- The band of half-width `w` is the band map of the curve and the field, after the linear
change of parameters `(s, t) ↦ (2π s, w t)`. -/
theorem curveBand_eq (c v : Fin n → ℝ → F) (w : ℝ) (i : Fin n) :
    curveBand c v w i = NormalBand.bandMap (c i) (v i) ∘ bandScale (2 * Real.pi) w := by
  funext p
  simp [curveBand, NormalBand.bandMap, bandScale_apply]

/-- The derivative of the band of half-width `w`. -/
theorem hasFDerivAt_curveBand {c v : Fin n → ℝ → F} (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (w : ℝ) (i : Fin n) (p : ℝ × ℝ) :
    HasFDerivAt (curveBand c v w i)
      ((NormalBand.bandDeriv (c i) (v i) (bandScale (2 * Real.pi) w p)).comp
        (bandScale (2 * Real.pi) w)) p := by
  rw [curveBand_eq]
  have h1 := (NormalBand.hasStrictFDerivAt_bandMap
    ((hc i).of_le (by exact_mod_cast le_top)) ((hv i).of_le (by exact_mod_cast le_top))
    (bandScale (2 * Real.pi) w p)).hasFDerivAt
  exact h1.comp p (bandScale (2 * Real.pi) w).hasFDerivAt

/-- A band of smaller width is the band of larger width made thinner. -/
theorem curveBand_eq_thinBand (c v : Fin n → ℝ → F) {w : ℝ} (hw : w ≠ 0) (w' : ℝ) :
    curveBand c v w' = thinBand (w' / w) (curveBand c v w) := by
  funext i p
  have h : w * (w' / w * p.2) = w' * p.2 := by
    field_simp
  simp [thinBand, widthAffine, curveBand, h]

/-- The set swept out by the bands of half-width `w > 0` along curves with a field: the points
at parameter distance at most `w` from the curves along the field. -/
theorem bandSet_curveBand (c v : Fin n → ℝ → F) {w : ℝ} (hw : 0 < w) :
    bandSet (curveBand c v w) =
      {x | ∃ (i : Fin n) (θ a : ℝ), |a| ≤ w ∧ c i θ + a • v i θ = x} := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    refine ⟨i, 2 * Real.pi * s, w * t, ?_, rfl⟩
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le ht
  · rintro ⟨i, θ, a, ha, rfl⟩
    refine ⟨i, θ / (2 * Real.pi), a / w, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hw, div_le_one hw]
      exact ha
    · rw [curveBand_apply, mul_div_cancel₀ _ hpi, mul_div_cancel₀ _ hw.ne']

/-- **Bands along curves with a transverse field.**  The bands of half-width `w` along smooth
closed curves `c i` with smooth fields `v i` form a family of pairwise disjoint embedded annuli
as soon as `0 < w ≤ ε` and the maps `(t, a) ↦ c i t + a • v i t` with `|a| ≤ ε` are jointly
injective modulo `2π` and have linearly independent partial derivatives (the conclusion of
`NormalBand.exists_pos_band`). -/
theorem isBandFamily_curveBand {c v : Fin n → ℝ → F} (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hcp : ∀ i, Function.Periodic (c i) (2 * Real.pi))
    (hvp : ∀ i, Function.Periodic (v i) (2 * Real.pi)) {ε w : ℝ} (hw : 0 < w) (hwε : w ≤ ε)
    (hinj : ∀ (i j : Fin n) (s t a b : ℝ), |a| ≤ ε → |b| ≤ ε →
      c i s + a • v i s = c j t + b • v j t →
        i = j ∧ a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hind : ∀ (i : Fin n) (t a : ℝ), |a| ≤ ε →
      LinearIndependent ℝ ![deriv (c i) t + a • deriv (v i) t, v i t]) :
    IsBandFamily 𝓘(ℝ, F) (curveBand c v w) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have habs : ∀ t : ℝ, |t| ≤ 1 → |w * t| ≤ ε := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le ht).trans hwε
  rw [isBandFamily_iff_fderiv]
  refine ⟨contDiff_curveBand hc hv w, curveBand_add_one hcp hvp w, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_⟩
  · rw [(hasFDerivAt_curveBand hc hv w i (s, t)).fderiv, ContinuousLinearMap.coe_comp]
    refine Function.Injective.comp (NormalBand.bandDeriv_injective ?_)
      (bandScale_injective hpi hw.ne')
    rw [bandScale_apply]
    exact hind i (2 * Real.pi * s) (w * t) (habs t ht)
  · obtain ⟨hij, htt, k, hk⟩ := hinj i j (2 * Real.pi * s) (2 * Real.pi * s') (w * t) (w * t')
      (habs t ht) (habs t' ht') h
    refine ⟨hij, mul_left_cancel₀ hw.ne' htt, -k, ?_⟩
    have h2 : 2 * Real.pi * (s - s') = 2 * Real.pi * k := by linarith
    have h3 : s - s' = k := mul_left_cancel₀ hpi h2
    push_cast
    linarith

/-- If the bands of half-width `w > 0` along curves with a field form a family of pairwise
disjoint embedded annuli, so do the thinner bands. -/
theorem isBandFamily_curveBand_of_le {c v : Fin n → ℝ → F} {w w' : ℝ} (hw' : 0 < w')
    (hle : w' ≤ w) (h : IsBandFamily 𝓘(ℝ, F) (curveBand c v w)) :
    IsBandFamily 𝓘(ℝ, F) (curveBand c v w') := by
  have hw : 0 < w := hw'.trans_le hle
  rw [curveBand_eq_thinBand c v hw.ne' w']
  exact h.thinBand (div_pos hw' hw) ((div_le_one hw).2 hle)

/-- The framed links swept out by the bands of two admissible widths along the same curves with
a field are joined by an isotopy of bands. -/
theorem FramedLink.bandIsotopic_curveBand_of_le {c v : Fin n → ℝ → F} {w w' : ℝ} (hw' : 0 < w')
    (hle : w' ≤ w) (h : IsBandFamily 𝓘(ℝ, F) (curveBand c v w)) {K K' : FramedLink 𝓘(ℝ, F) F}
    (hK : (K : Set F) = bandSet (curveBand c v w))
    (hK' : (K' : Set F) = bandSet (curveBand c v w')) : K.BandIsotopic K' := by
  have hw : 0 < w := hw'.trans_le hle
  rw [curveBand_eq_thinBand c v hw.ne' w'] at hK'
  exact FramedLink.bandIsotopic_thinBand h (div_pos hw' hw) ((div_le_one hw).2 hle) hK hK'

/-- **A deformation of curves with a transverse field is an isotopy of bands.**  Let `C u i`,
`V u i` be closed curves and fields depending smoothly on a parameter `u`, and let `ε > 0` be
such that for every `u ∈ [0, 1]` the maps `(t, a) ↦ C u i t + a • V u i t` with `|a| ≤ ε` are
jointly injective modulo `2π` and have linearly independent partial derivatives.  Then the framed
links swept out by the bands of half-width `w ≤ ε` at `u = 0` and at `u = 1` are joined by an
isotopy of bands. -/
theorem FramedLink.bandIsotopic_curveBand_family {C V : ℝ → Fin n → ℝ → F}
    (hC : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 i p.2)
    (hV : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => V p.1 i p.2)
    (hCp : ∀ u i, Function.Periodic (C u i) (2 * Real.pi))
    (hVp : ∀ u i, Function.Periodic (V u i) (2 * Real.pi)) {ε w : ℝ} (hw : 0 < w) (hwε : w ≤ ε)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ (i j : Fin n) (s t a b : ℝ), |a| ≤ ε → |b| ≤ ε →
        C u i s + a • V u i s = C u j t + b • V u j t →
          i = j ∧ a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      ∀ (i : Fin n) (t a : ℝ), |a| ≤ ε →
        LinearIndependent ℝ ![deriv (C u i) t + a • deriv (V u i) t, V u i t])
    {K K' : FramedLink 𝓘(ℝ, F) F} (hK : (K : Set F) = bandSet (curveBand (C 0) (V 0) w))
    (hK' : (K' : Set F) = bandSet (curveBand (C 1) (V 1) w)) : K.BandIsotopic K' := by
  have hCu : ∀ u i, ContDiff ℝ ∞ (C u i) := fun u i =>
    (hC i).comp (contDiff_const.prodMk contDiff_id)
  have hVu : ∀ u i, ContDiff ℝ ∞ (V u i) := fun u i =>
    (hV i).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨n, fun u => curveBand (C u) (V u) w, fun i => ?_, fun u hu => ?_, hK, hK'⟩
  · refine contMDiff_iff_contDiff.2 ?_
    have e1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, 2 * Real.pi * p.2.1) :=
      contDiff_fst.prodMk (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
    have e2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => w * p.2.2 :=
      contDiff_const.mul (contDiff_snd.comp contDiff_snd)
    exact ((hC i).comp e1).add (e2.smul ((hV i).comp e1))
  · exact isBandFamily_curveBand (hCu u) (hVu u) (hCp u) (hVp u) hw hwε (hband u hu).1
      (hband u hu).2

/-- **Thin bands along an embedded link with a transverse field sweep out framed links.**  Let
`c i` be smooth closed curves of period `2π`, jointly injective modulo the period, with smooth
periodic fields `v i` that are nowhere tangent (the velocity of `c i` and `v i` are linearly
independent).  Then for every small enough `w > 0` the points `c i θ + a • v i θ`, `|a| ≤ w`,
form a framed link. -/
theorem exists_pos_forall_exists_framedLink_curveBand {c v : Fin n → ℝ → F}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hcp : ∀ i, Function.Periodic (c i) (2 * Real.pi))
    (hvp : ∀ i, Function.Periodic (v i) (2 * Real.pi))
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hind : ∀ i t, LinearIndependent ℝ ![deriv (c i) t, v i t]) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      IsBandFamily 𝓘(ℝ, F) (curveBand c v w) ∧ ∃ K : FramedLink 𝓘(ℝ, F) F,
        (K : Set F) = {x | ∃ (i : Fin n) (θ a : ℝ), |a| ≤ w ∧ c i θ + a • v i θ = x} := by
  obtain ⟨ε, hε, hinj', hind'⟩ := NormalBand.exists_pos_band (c := c) (v := v) Real.two_pi_pos
    (fun i => (hc i).of_le (by exact_mod_cast le_top))
    (fun i => (hv i).of_le (by exact_mod_cast le_top)) hcp hvp hinj hind
  refine ⟨ε, hε, fun w hw hwε => ?_⟩
  have hb := isBandFamily_curveBand hc hv hcp hvp hw hwε hinj' hind'
  exact ⟨hb, ⟨bandSet (curveBand c v w), n, _, hb, rfl⟩, bandSet_curveBand c v hw⟩

/-- **Deforming an embedded link with a transverse field gives isotopic framed links.**  Let
`C u i`, `V u i` be closed curves and fields of period `2π` depending smoothly on a parameter
`u`, such that for every `u ∈ [0, 1]` the curves are jointly injective modulo the period and the
fields are nowhere tangent.  Then for every small enough `w > 0`, framed links whose points are
the `C 0 i θ + a • V 0 i θ`, respectively the `C 1 i θ + a • V 1 i θ`, with `|a| ≤ w`, are joined
by an isotopy of bands. -/
theorem FramedLink.exists_pos_forall_bandIsotopic_of_curve_family {C V : ℝ → Fin n → ℝ → F}
    (hC : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 i p.2)
    (hV : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => V p.1 i p.2)
    (hCp : ∀ u i, Function.Periodic (C u i) (2 * Real.pi))
    (hVp : ∀ u i, Function.Periodic (V u i) (2 * Real.pi))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, C u i s = C u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, LinearIndependent ℝ ![deriv (C u i) t, V u i t]) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε → ∀ K K' : FramedLink 𝓘(ℝ, F) F,
      (K : Set F) = {x | ∃ (i : Fin n) (θ a : ℝ), |a| ≤ w ∧ C 0 i θ + a • V 0 i θ = x} →
      (K' : Set F) = {x | ∃ (i : Fin n) (θ a : ℝ), |a| ≤ w ∧ C 1 i θ + a • V 1 i θ = x} →
        K.BandIsotopic K' := by
  obtain ⟨ε, hε, hband⟩ := NormalBand.exists_pos_band_family (c := C) (v := V) Real.two_pi_pos
    (fun i => (hC i).of_le (by exact_mod_cast le_top))
    (fun i => (hV i).of_le (by exact_mod_cast le_top)) hCp hVp hinj hind
  refine ⟨ε, hε, fun w hw hwε K K' hK hK' => ?_⟩
  exact FramedLink.bandIsotopic_curveBand_family hC hV hCp hVp hw hwε hband
    (hK.trans (bandSet_curveBand (C 0) (V 0) hw).symm)
    (hK'.trans (bandSet_curveBand (C 1) (V 1) hw).symm)

end NormedSpace

end Skein
