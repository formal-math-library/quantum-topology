/-
Right sides of the linearised equation of the curve of a disc come from fields along the disc.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointMotion
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.Manifold.SmallSupports
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetChart

/-!
# Right sides along a sheet of a disc

The fields along a disc in a symmetric product of a surface move the points of its tuples.  So they
give right sides of the linearised equation of the curve of these points.  All right sides near
simple points come from such fields.

## Main definition

* `SeibergWitten.HeegaardPlug.lonePart`: the part of a sheet that is alone in a disc.

## Main result

* `SeibergWitten.HeegaardPlug.IsSheetChart.exists_tangent`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold Metric Set SeibergWitten.DiscSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ComplexConjugate ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] {φ φ' : OpenPartialHomeomorph S ℂ}

/-- A simple point of a tuple is alone in a small disc. -/
private theorem exists_radius_lt {p : S} {t : Multiset S} (hp : p ∈ φ.source) (ht : p ∉ t) :
    ∃ r > 0, closedBall (φ p) r ⊆ φ.target ∧ ∀ p' ∈ t, p' ∈ φ.source → r < ‖φ p' - φ p‖ := by
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p' ∈ {p | p ∈ t}, p' ∈ φ.source → r < ‖φ p' - φ p‖ := by
    refine (eventually_all_finite t.finite_toSet).2 fun p' hp' => ?_
    by_cases h : p' ∈ φ.source
    · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2
        fun h' => ht (φ.injOn h hp h' ▸ hp'))))] with r hr _ using hr
    · exact .of_forall fun r h' => (h h').elim
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall (φ p) r ⊆ φ.target := nhdsWithin_le_nhds
    (eventually_closedBall_subset (φ.open_target.mem_nhds (φ.map_source hp)))
  obtain ⟨r, ⟨h1, h2⟩, hr⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨r, hr, h2, h1⟩

/-- Functions on a part of the plane with compact support. -/
private theorem exists_field {E : Type*} [NormedAddCommGroup E] (e : OpenPartialHomeomorph ℂ ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hKe : K ⊆ e.source) {h : ℝ × ℝ → E}
    (hh : ContinuousOn h {t | ⟨t.1, t.2⟩ ∈ e.target})
    (h0 : ∀ t : ℝ × ℝ, ⟨t.1, t.2⟩ ∈ e.target → e.symm ⟨t.1, t.2⟩ ∉ K → h t = 0) :
    ∃ F : ℝ × ℝ → E, Continuous F ∧ HasCompactSupport F ∧
      (∀ t : ℝ × ℝ, ⟨t.1, t.2⟩ ∈ e.target → F t = h t) ∧
        ∀ t : ℝ × ℝ, ⟨t.1, t.2⟩ ∉ e.target → F t = 0 := by
  classical
  let P : ℝ × ℝ ≃ₜ ℂ := equivRealProdCLM.symm.toHomeomorph
  have hP (t : ℝ × ℝ) : P t = ⟨t.1, t.2⟩ := rfl
  set D : Set (ℝ × ℝ) := {t | ⟨t.1, t.2⟩ ∈ e.target}
  have hD : IsOpen D := e.open_target.preimage P.continuous
  have hC : IsCompact (P ⁻¹' (e '' K)) := by
    rw [← P.isCompact_image, P.image_preimage]
    exact hK.image_of_continuousOn (e.continuousOn.mono hKe)
  have h1 (t : ℝ × ℝ) (ht : t ∉ P ⁻¹' (e '' K)) : D.indicator h t = 0 :=
    indicator_apply_eq_zero.2 fun htD => h0 t htD fun htK => ht ⟨_, htK, e.right_inv htD⟩
  have h2 : tsupport (D.indicator h) ⊆ D := by
    refine (closure_minimal (fun t (ht : D.indicator h t ≠ 0) => by_contra fun h' =>
      ht (h1 t h')) hC.isClosed).trans ?_
    rintro t ⟨z, hz, hzt⟩
    exact (show P t ∈ e.target from hzt ▸ e.map_source (hKe hz))
  refine ⟨D.indicator h, continuous_of_tsupport fun t ht => ?_, .intro hC h1,
    fun t ht => indicator_of_mem (s := D) ht h, fun t ht => indicator_of_notMem (s := D) ht h⟩
  exact (hh.continuousAt (hD.mem_nhds (h2 ht))).congr (eventually_of_mem (hD.mem_nhds (h2 ht))
    fun t ht => (indicator_of_mem (s := D) ht h).symm)

variable [ChartedSpace ℂ S] {g : ℕ} {q : ℂ → SymmetricProductSpace S g} {N : Set (ℂ × ℂ)}
  {G : ℂ × ℂ → ℂ × S} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {x : ℂ × ℂ} {c : ℂ} {r : ℝ}

/-- Charts of the surface are smooth. -/
private theorem contMDiffAt_chart (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {s : S}
    (hs : s ∈ φ.source) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ s := by
  have h := contMDiffAt_of_mem_maximalAtlas hφ hs
  exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

private theorem contMDiffAt_symm (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {z : ℂ}
    (hz : z ∈ φ.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm z := by
  have h := contMDiffAt_symm_of_mem_maximalAtlas hφ hz
  exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

variable (q N G φ c r) in
/-- The part of a sheet whose points are the only ones in a disc. -/
def lonePart : Set ℂ :=
  {z | (z, 0) ∈ N ∧ (G (z, 0)).1 ∈ verticalStrip 0 1 ∧ q (G (z, 0)).1 ∈ onePoint φ c r g ∧
    (G (z, 0)).2 ∈ φ.source ∧ ‖φ (G (z, 0)).2 - c‖ < r}

private theorem IsSheetChart.continuousAt (hG : IsSheetChart q N G J) {z : ℂ} (hz : (z, 0) ∈ N) :
    ContinuousAt (fun z => G (z, 0)) z :=
  ContinuousAt.comp (g := G) (hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hz)).continuousAt
    (by fun_prop)

/-- The point of a sheet that is alone in a disc. -/
private theorem IsSheetChart.exists_points_eq (hG : IsSheetChart q N G J) {z : ℂ}
    (hz : z ∈ lonePart φ q N G c r) : ∃ t, points (q (G (z, 0)).1) = (G (z, 0)).2 ::ₘ t ∧
      ∀ p ∈ t, p ∈ φ.source → r < ‖φ p - c‖ := by
  obtain ⟨hN, -, ⟨p, t, hp, -, -, ht⟩, hs, hr⟩ := hz
  have h1 := hG.mem_points z hN
  rw [hp, Multiset.mem_cons] at h1
  exact ⟨t, by rwa [h1.resolve_right fun h => (ht _ h hs).not_gt hr], ht⟩

/-- A point of a sheet that is alone in a disc, in the chart of the disc. -/
theorem IsSheetChart.eq_coordinate (hG : IsSheetChart q N G J) {z : ℂ}
    (hz : z ∈ lonePart φ q N G c r) :
    φ (G (z, 0)).2 = c + coordinate φ c r (q (G (z, 0)).1) := by
  obtain ⟨t, h1, ht⟩ := hG.exists_points_eq hz
  rw [coordinate_eq h1 hz.2.2.2.1 hz.2.2.2.2 ht, add_sub_cancel]

/-- The coordinates of a sheet in a chart of the surface. -/
theorem IsSheetChart.chart_props (hG : IsSheetChart q N G J)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hx : x ∈ N) (hs : (G x).2 ∈ φ.source) :
    ContDiffAt ℝ ∞ (fun x => ((G x).1, φ (G x).2)) x ∧
      Function.Injective (fderiv ℝ (fun x => ((G x).1, φ (G x).2)) x) := by
  have h1 := hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hx)
  have h2 : ContDiffAt ℝ ∞ (fun x => ((G x).1, φ (G x).2)) x :=
    contMDiffAt_iff_contDiffAt.1 (h1.fst.prodMk_space
      (ContMDiffAt.comp x (g := φ) (contMDiffAt_chart hφ hs) h1.snd))
  refine ⟨h2, ?_⟩
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun y : ℂ × ℂ => (y.1, φ.symm y.2)) ((G x).1, φ (G x).2) :=
    contDiffAt_fst.contMDiffAt.prodMk (ContMDiffAt.comp ((G x).1, φ (G x).2) (g := φ.symm)
      (contMDiffAt_symm hφ (φ.map_source hs)) contDiffAt_snd.contMDiffAt)
  have h4 := ((h3.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    (h2.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq (f₁ := G) ?_
  · have h5 := hG.injective_mfderiv x hx
    rw [h4.mfderiv] at h5
    exact Function.Injective.of_comp h5
  · filter_upwards [h1.continuousAt.snd.eventually_mem (φ.open_source.mem_nhds hs)] with y hy
    exact Prod.ext rfl (φ.left_inv hy).symm

private theorem IsSheetChart.hasFDerivAt_prodMk (hG : IsSheetChart q N G J)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {z : ℂ} (hz : (z, 0) ∈ N)
    (hs : (G (z, 0)).2 ∈ φ.source) : HasFDerivAt (fun z => ((G (z, 0)).1, φ (G (z, 0)).2))
      (fderiv ℝ (fun x => ((G x).1, φ (G x).2)) (z, 0) ∘L .inl ℝ ℂ ℂ) z :=
  HasFDerivAt.comp (g := fun x => ((G x).1, φ (G x).2)) z
    ((hG.chart_props hφ hz hs).1.differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_left z 0)

/-- The coordinates of a sheet in two charts of the surface. -/
theorem IsSheetChart.fderiv_chart (hG : IsSheetChart q N G J)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hx : x ∈ N) (hs : (G x).2 ∈ φ.source) (hs' : (G x).2 ∈ φ'.source) (a : ℂ × ℂ) :
    fderiv ℝ (fun x => ((G x).1, φ' (G x).2)) x a =
      ((fderiv ℝ (fun x => ((G x).1, φ (G x).2)) x a).1,
        deriv (φ' ∘ φ.symm) (φ (G x).2) * (fderiv ℝ (fun x => ((G x).1, φ (G x).2)) x a).2) := by
  have h1 := (hG.chart_props hφ hx hs).1.differentiableAt (by simp) |>.hasFDerivAt
  have h2 : HasDerivAt (φ' ∘ φ.symm) (deriv (φ' ∘ φ.symm) (φ (G x).2)) (φ (G x).2) := by
    have h := ContMDiffAt.comp_of_eq (contMDiffAt_of_mem_maximalAtlas hφ' hs')
      (contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hs)) (φ.left_inv hs)
    exact ((contMDiffAt_iff_contDiffAt.1 h).differentiableAt (by simp)).hasDerivAt
  have h3 := h1.fst.prodMk (h2.complexToReal_fderiv.comp x h1.snd)
  have h4 := hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hx) |>.continuousAt.snd.eventually_mem
    (φ.open_source.mem_nhds hs)
  have h5 := h3.congr_of_eventuallyEq (f₁ := fun x => ((G x).1, φ' (G x).2)) (h4.mono fun y hy =>
    Prod.ext rfl (congrArg φ' (φ.left_inv hy).symm))
  rw [h5.fderiv]
  rfl

variable [RiemannSurface S]

private theorem isOpen_lonePart (hG : IsSheetChart q N G J)
    (hq : ContinuousOn q (verticalStrip 0 1)) (hc : closedBall c r ⊆ φ.target) :
    IsOpen (lonePart φ q N G c r) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have h1 := hG.continuousAt hz.1
  have h2 : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage continuous_re
  have h3 : ContinuousAt (fun z => q (G (z, 0)).1) z := ContinuousAt.comp (g := q)
    (hq.continuousAt (h2.mem_nhds hz.2.1)) h1.fst
  have h4 : ContinuousAt (fun z => ‖φ (G (z, 0)).2 - c‖) z := ((ContinuousAt.comp (g := φ)
    (f := fun z => (G (z, 0)).2) (φ.continuousAt hz.2.2.2.1) h1.snd).sub continuousAt_const).norm
  filter_upwards [ContinuousAt.eventually_mem (f := fun z : ℂ => (z, (0 : ℂ))) (by fun_prop)
    (hG.isOpen.mem_nhds hz.1), h1.fst.eventually_mem (h2.mem_nhds hz.2.1),
    h3.eventually_mem ((isOpen_onePoint hc).mem_nhds hz.2.2.1),
    h1.snd.eventually_mem (φ.open_source.mem_nhds hz.2.2.2.1),
    h4.eventually_lt_const hz.2.2.2.2] with z h5 h6 h7 h8 h9 using ⟨h5, h6, h7, h8, h9⟩

variable [Nonempty S]
  (hq : ∀ ζ ∈ verticalStrip 0 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω q ζ)
  (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target)
include hq hφ hc

private theorem contDiffAt_coordinate {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1)
    (h : q ζ ∈ onePoint φ c r g) : ContDiffAt ℝ ∞ (fun ζ => c + coordinate φ c r (q ζ)) ζ := by
  obtain ⟨h1, h2, -⟩ := onePoint_props (d := g) hφ hc
  have h3 := (h2.contMDiffAt (h1.mem_nhds h)).comp ζ (hq ζ hζ)
  exact contDiffAt_const.add (((contMDiffAt_iff_contDiffAt.1 h3).restrict_scalars ℝ).of_le le_top)

/-- A sheet is given by the coordinate of the tuple, so its directions are. -/
theorem IsSheetChart.snd_fderiv (hG : IsSheetChart q N G J) {z : ℂ}
    (hz : z ∈ lonePart φ q N G c r) (a : ℂ) :
    let G' := fderiv ℝ (fun x => ((G x).1, φ (G x).2)) (z, 0)
    (G' (a, 0)).2 = fderiv ℝ (fun ζ => c + coordinate φ c r (q ζ)) (G (z, 0)).1 (G' (a, 0)).1 := by
  intro G'
  have h1 := hG.hasFDerivAt_prodMk hφ hz.1 hz.2.2.2.1
  have h2 := ((contDiffAt_coordinate hq hφ hc hz.2.1 hz.2.2.1).differentiableAt
    (by simp)).hasFDerivAt.comp z h1.fst
  have h3 := (isOpen_lonePart hG (fun ζ hζ => (hq ζ hζ).continuousAt.continuousWithinAt)
    hc).mem_nhds hz
  exact DFunLike.congr_fun (h1.snd.unique (h2.congr_of_eventuallyEq (eventually_of_mem h3
    fun z hz => hG.eq_coordinate hz))) a

/-- The position in the strip is a coordinate of the part of a sheet that is alone in a disc. -/
theorem IsSheetChart.eq_zero_of_fst_fderiv (hG : IsSheetChart q N G J) {z : ℂ}
    (hz : z ∈ lonePart φ q N G c r) {a : ℂ}
    (h : (fderiv ℝ (fun x => ((G x).1, φ (G x).2)) (z, 0) (a, 0)).1 = 0) : a = 0 := by
  have h1 := hG.snd_fderiv hq hφ hc hz a
  simp only [h, map_zero] at h1
  exact congrArg Prod.fst ((hG.chart_props hφ hz.1 hz.2.2.2.1).2
    (a₁ := (a, 0)) (a₂ := 0) ((Prod.ext h h1).trans (map_zero _).symm))

/-- **Right sides** where a sheet is alone in a disc are given by velocities of its points. -/
private theorem IsSheetChart.exists_velocity (hG : IsSheetChart q N G J) {f : ℂ → ℂ}
    (hf : Continuous f) : ∃ v : ℂ → ℂ, ContinuousOn v (lonePart φ q N G c r) ∧
      ∀ z ∈ lonePart φ q N G c r,
        let G' := fderiv ℝ (fun x => ((G x).1, φ (G x).2)) (z, 0)
        (f z = 0 → v z = 0) ∧ ∃ a : ℂ, G' (a, f z) = (0, conj (G' (1, 0)).1 * (I * v z)) := by
  set E : ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun z => fderiv ℝ (fun x => ((G x).1, φ (G x).2)) (z, 0)
  set L : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    fderiv ℝ (fun ζ => c + coordinate φ c r (q ζ)) (G (z, 0)).1
  have h0 {z : ℂ} (hz : z ∈ lonePart φ q N G c r) : conj (E z (1, 0)).1 * I ≠ 0 := mul_ne_zero
    (star_ne_zero.2 fun h => one_ne_zero (hG.eq_zero_of_fst_fderiv hq hφ hc hz h)) I_ne_zero
  refine ⟨fun z => ((E z (0, f z)).2 - L z (E z (0, f z)).1) / (conj (E z (1, 0)).1 * I),
    fun z hz => ContinuousAt.continuousWithinAt ?_, fun z hz => ⟨fun hfz => ?_, ?_⟩⟩
  · have h1 : ContinuousAt E z := ContinuousAt.comp
      (g := fderiv ℝ fun x => ((G x).1, φ (G x).2)) (f := fun z : ℂ => (z, (0 : ℂ)))
      (((hG.chart_props hφ hz.1 hz.2.2.2.1).1.fderiv_right (m := 0) (by simp)).continuousAt)
      (by fun_prop)
    have h2 : ContinuousAt L z := ContinuousAt.comp
      (g := fderiv ℝ fun ζ => c + coordinate φ c r (q ζ)) (f := fun z : ℂ => (G (z, 0)).1)
      (((contDiffAt_coordinate hq hφ hc hz.2.1 hz.2.2.1).fderiv_right (m := 0)
        (by simp)).continuousAt) (hG.continuousAt hz.1).fst
    have h3 : ContinuousAt (fun z => E z (0, f z)) z := h1.clm_apply (by fun_prop)
    exact (h3.snd.sub (h2.clm_apply h3.fst)).div ((continuous_star.continuousAt.comp
      (h1.clm_apply continuousAt_const).fst).mul continuousAt_const) (h0 hz)
  · simp [hfz, ← Prod.zero_eq_mk]
  · let A : ℂ →ₗ[ℝ] ℂ := .fst ℝ ℂ ℂ ∘ₗ (E z : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) ∘ₗ .inl ℝ ℂ ℂ
    have hA : Function.Injective A := (injective_iff_map_eq_zero A).2 fun a ha =>
      hG.eq_zero_of_fst_fderiv hq hφ hc hz ha
    obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.1 hA (-(E z (0, f z)).1)
    have ha : (E z (a, 0)).1 = -(E z (0, f z)).1 := ha
    have h1 : E z (a, f z) = E z (a, 0) + E z (0, f z) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    refine ⟨a, h1.trans (Prod.ext (by simp [ha]) ?_)⟩
    have h2 : (E z (a, 0)).2 = L z (E z (a, 0)).1 := hG.snd_fderiv hq hφ hc hz a
    rw [Prod.snd_add, h2, ha, map_neg, ← mul_assoc, mul_div_cancel₀ _ (h0 hz)]
    ring

omit hq hφ hc

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Tα Tβ : Set (SymmetricProductSpace S g)} {x y : SymmetricProductSpace S g}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

variable (Φ u ξ N G) in
/-- The field `F` along the disc gives the points in the part `K` of a sheet the velocities of the
right side `f`, and it does not move other points. -/
private def IsTangent (K : Set ℂ) (f : ℂ → ℂ) (F : ℝ × ℝ → Fin g → ℂ) : Prop :=
  Continuous F ∧ HasCompactSupport F ∧
    ∀ ζ ∈ verticalStrip 0 1, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
      closedBall c r ⊆ φ.target → stripForm u (ζ.re, ζ.im) ∈ onePoint φ c r g →
      let s := φ.symm (c + coordinate φ c r (stripForm u (ζ.re, ζ.im)))
      let v := pointVelocity Φ φ c r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (F (ζ.re, ζ.im))
      ((∀ z ∈ K, G (z, 0) ≠ (ζ, s)) → v = 0) ∧
      ∀ z, (z, 0) ∈ N → G (z, 0) = (ζ, s) →
        let G' : ℂ × ℂ → ℂ × ℂ := fderiv ℝ (fun x => ((G x).1, φ (G x).2)) (z, 0)
        ∃ a : ℂ, G' (a, f z) = (0, conj (G' (1, 0)).1 * (I * v))

/-- Near a point where a sheet is alone in a disc it is parametrised by the strip. -/
theorem IsSheetChart.exists_homeomorph (hq : ∀ ζ ∈ verticalStrip 0 1,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω q ζ) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) (hG : IsSheetChart q N G J) {z : ℂ}
    (hz : z ∈ lonePart φ q N G c r) : ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧
      e.source ⊆ lonePart φ q N G c r ∧ ∀ z ∈ e.source, e z = (G (z, 0)).1 := by
  have h1 := (hG.chart_props hφ hz.1 hz.2.2.2.1).1
  have h2 : ContDiffAt ℝ ∞ (fun z => (G (z, 0)).1) z :=
    ContDiffAt.comp (g := fun x => (G x).1) (f := fun z : ℂ => (z, (0 : ℂ))) z h1.fst (by fun_prop)
  let A : ℂ →ₗ[ℝ] ℂ := .fst ℝ ℂ ℂ ∘ₗ (fderiv ℝ (fun x => ((G x).1, φ (G x).2)) (z, 0) :
    ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) ∘ₗ .inl ℝ ℂ ℂ
  have hA : Function.Injective A := (injective_iff_map_eq_zero A).2 fun a ha =>
    hG.eq_zero_of_fst_fderiv hq hφ hc hz ha
  have h3 : HasFDerivAt (fun z => (G (z, 0)).1)
      ((LinearEquiv.ofInjectiveEndo A hA).toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) z :=
    (hG.hasFDerivAt_prodMk hφ hz.1 hz.2.2.2.1).fst
  refine ⟨(h2.toOpenPartialHomeomorph _ h3 (by simp)).restrOpen _ (isOpen_lonePart hG
    (fun ζ hζ => (hq ζ hζ).continuousAt.continuousWithinAt) hc),
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source h2 h3 (by simp), hz⟩, fun z hz => hz.2,
    fun z hz => rfl⟩

/-- Right sides with a small support come from fields along the disc. -/
private theorem IsSheetChart.exists_isTangent (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hG : IsSheetChart (fun ζ => stripForm u (ζ.re, ζ.im)) N G J)
    {K : Set ℂ} (hK : IsCompact K) {z₀ : ℂ} (hz₀ : (z₀, 0) ∈ N)
    (hζ₀ : (G (z₀, 0)).1 ∈ verticalStrip 0 1) {t : Multiset S}
    (ht : points (stripForm u ((G (z₀, 0)).1.re, (G (z₀, 0)).1.im)) = (G (z₀, 0)).2 ::ₘ t)
    (ht' : (G (z₀, 0)).2 ∉ t) : ∃ U ∈ 𝓝 z₀, ∀ f : ℂ → ℂ, Continuous f → tsupport f ⊆ U ∩ K →
      ∃ F, IsTangent N G Φ u ξ K f F := by
  set φ := chartAt ℂ (G (z₀, 0)).2
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas _
  have hp₀ : (G (z₀, 0)).2 ∈ φ.source := mem_chart_source _ _
  obtain ⟨r, hr, hc, hrt⟩ := exists_radius_lt hp₀ ht'
  set c := φ (G (z₀, 0)).2
  have hq (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) := contMDiffAt_stripForm hhol hζ
  obtain ⟨e, hze, heO, he⟩ := hG.exists_homeomorph hq hφ hc (z := z₀) ⟨hz₀, hζ₀, ⟨_, t, ht, hp₀,
    by simpa [c] using hr, hrt⟩, hp₀, by simpa [c] using hr⟩
  refine ⟨e.source, e.open_source.mem_nhds hze, fun f hf hfK => ?_⟩
  obtain ⟨v, hv, hv'⟩ := hG.exists_velocity hq hφ hc hf
  obtain ⟨T, hT, hT'⟩ := exists_pointVelocity_eq h hsm hξ hφ hc
  have h0 {ζ : ℂ} (hζ : ζ ∈ e.target) : e.symm ζ ∈
      lonePart φ (fun ζ => stripForm u (ζ.re, ζ.im)) N G c r ∧ (G (e.symm ζ, 0)).1 = ζ :=
    ⟨heO (e.map_target hζ), (he _ (e.map_target hζ)).symm.trans (e.right_inv hζ)⟩
  have h1 (t : ℝ × ℝ) (ht : ⟨t.1, t.2⟩ ∈ e.target) :
      t ∈ {q ∈ openStrip | stripForm u q ∈ onePoint φ c r g} := by
    obtain ⟨⟨-, h1, h2, -⟩, h3⟩ := h0 ht
    rw [h3] at h1 h2
    exact ⟨⟨h1, mem_univ _⟩, h2⟩
  obtain ⟨F, hF, hFc, hF1, hF2⟩ := exists_field e (K := tsupport f)
    (h := fun t => T t (v (e.symm ⟨t.1, t.2⟩))) (hK.of_isClosed_subset (isClosed_tsupport f)
      (hfK.trans inter_subset_right)) (hfK.trans inter_subset_left)
    ((hT.continuousOn.mono h1).clm_apply (hv.comp (e.continuousOn_symm.comp
      equivRealProdCLM.symm.continuous.continuousOn fun t ht => ht) fun t ht => (h0 ht).1))
    fun t ht htf => by
      rw [(hv' _ (h0 ht).1).1 (image_eq_zero_of_notMem_tsupport htf), map_zero]
  refine ⟨F, hF, hFc, fun ζ hζ φ' hφ' c' r' hc' hs => ?_⟩
  intro s w
  have h2 (hw : w = 0) (hz : ∀ z ∈ tsupport f, G (z, 0) ≠ (ζ, s)) :
      ((∀ z ∈ K, G (z, 0) ≠ (ζ, s)) → w = 0) ∧ ∀ z, (z, 0) ∈ N → G (z, 0) = (ζ, s) →
        let G' : ℂ × ℂ → ℂ × ℂ := fderiv ℝ (fun x => ((G x).1, φ' (G x).2)) (z, 0)
        ∃ a : ℂ, G' (a, f z) = (0, conj (G' (1, 0)).1 * (I * w)) := by
    refine ⟨fun _ => hw, fun z _ hz' => ⟨0, ?_⟩⟩
    rw [hw, image_eq_zero_of_notMem_tsupport fun h => hz z h hz']
    simp [← Prod.zero_eq_mk]
  have h3 {z : ℂ} (hz : z ∈ tsupport f) (hz' : G (z, 0) = (ζ, s)) : e z = ζ :=
    (he z (hfK hz).1).trans (congrArg Prod.fst hz')
  by_cases hζe : ζ ∈ e.target
  swap
  · exact h2 (by simp [w, hF2 (ζ.re, ζ.im) hζe]) fun z hz hz' =>
      hζe (h3 hz hz' ▸ e.map_source (hfK hz).1)
  obtain ⟨h4, h5⟩ := h0 hζe
  obtain ⟨t, h6, h7⟩ := hG.exists_points_eq h4
  rw [h5] at h6
  have h8 := hT' (ζ.re, ζ.im) ⟨hζ, mem_univ _⟩ _ t h6 h4.2.2.2.1 h4.2.2.2.2 h7 (v (e.symm ζ))
  have hw : w = pointVelocity Φ φ' c' r' ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))
      (T (ζ.re, ζ.im) (v (e.symm ζ))) := congrArg _ (hF1 (ζ.re, ζ.im) hζe)
  obtain ⟨s', t', h9, h10, h11, h12⟩ := id hs
  have hs' : s = s' := by rw [← φ'.left_inv h10, ← add_sub_cancel c' (φ' s'),
    ← coordinate_eq h9 h10 h11 h12]
  by_cases hss : (G (e.symm ζ, 0)).2 = s
  swap
  · refine h2 (hw.trans (h8.2 φ' hφ' c' r' hc' hs ?_)) fun z hz hz' => hss ?_
    · have h13 : (G (e.symm ζ, 0)).2 ∈ s' ::ₘ t' := h9 ▸ h6 ▸ Multiset.mem_cons_self _ _
      exact h12 _ ((Multiset.mem_cons.1 h13).resolve_left fun h => hss (h.trans hs'.symm))
    · rw [← h3 hz hz', e.left_inv (hfK hz).1, hz']
  have hsG : G (e.symm ζ, 0) = (ζ, s) := Prod.ext h5 hss
  have hφs : s ∈ φ.source ∧ ‖φ s - c‖ < r := hss ▸ h4.2.2.2
  have hφs' : s ∈ φ'.source ∧ ‖φ' s - c'‖ < r' := hs' ▸ ⟨h10, h11⟩
  rw [hss] at h6
  have htt : t = t' := (Multiset.cons_inj_right s).1 (h6.symm.trans (hs' ▸ h9))
  have hζ' : (ζ.re, ζ.im) ∈ strip := ⟨Ioo_subset_Icc_self hζ, mem_univ _⟩
  have h13 := pointVelocity_eq h hφ hc hφ' hc' (q := ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)))
    (h.subset_source ⟨hζ', hξ.mem_ball _⟩) ((congrArg points (hξ.2 _ hζ')).symm.trans h6) hφs hφs'
    (fun p hp => ⟨h7 p hp, h12 p (htt ▸ hp)⟩) (T (ζ.re, ζ.im) (v (e.symm ζ)))
  rw [← hw, h8.1] at h13
  refine ⟨fun hK' => ?_, fun z hz hz' => ?_⟩
  · rw [h13, (hv' _ h4).1 (image_eq_zero_of_notMem_tsupport fun h => hK' _ (hfK h).2 hsG),
      mul_zero]
  · obtain rfl : z = e.symm ζ := hG.injOn hz h4.1 (hz'.trans hsG.symm)
    obtain ⟨a, ha⟩ := (hv' _ h4).2
    have h14 := hG.fderiv_chart hφ hφ' hz h4.2.2.2.1 (hss ▸ hφs'.1)
    refine ⟨a, (h14 _).trans ?_⟩
    rw [h14, ha, h13, hss]
    exact Prod.ext rfl (by ring)

/-- **A right side** in coordinates of a sheet comes from a field along the disc. -/
theorem IsSheetChart.exists_tangent (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hG : IsSheetChart (fun ζ => stripForm u (ζ.re, ζ.im)) N G J)
    {f : ℂ → ℂ} (hf : IsPlaneTest {z | (z, 0) ∈ N} f)
    (hfG : ∀ z ∈ tsupport f, (G (z, 0)).1 ∈ verticalStrip 0 1 ∧
      ∃ t, points (stripForm u ((G (z, 0)).1.re, (G (z, 0)).1.im)) = (G (z, 0)).2 ::ₘ t ∧
        (G (z, 0)).2 ∉ t) :
    ∃ F : ℝ × ℝ → Fin g → ℂ, Continuous F ∧ HasCompactSupport F ∧
      ∀ ζ ∈ verticalStrip 0 1, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
        closedBall c r ⊆ φ.target → stripForm u (ζ.re, ζ.im) ∈ onePoint φ c r g →
        let s := φ.symm (c + coordinate φ c r (stripForm u (ζ.re, ζ.im)))
        let v := pointVelocity Φ φ c r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (F (ζ.re, ζ.im))
        ((∀ z ∈ tsupport f, G (z, 0) ≠ (ζ, s)) → v = 0) ∧
        ∀ z, (z, 0) ∈ N → G (z, 0) = (ζ, s) →
          let G' : ℂ × ℂ → ℂ × ℂ := fderiv ℝ (fun x => ((G x).1, φ (G x).2)) (z, 0)
          ∃ a : ℂ, G' (a, f z) = (0, conj (G' (1, 0)).1 * (I * v)) := by
  have key : ∃ F, IsTangent N G Φ u ξ (tsupport f) f F := by
    refine induction_on_tsupport hf.contDiff.contMDiff hf.hasCompactSupport
      (p := fun f' => ∃ F, IsTangent N G Φ u ξ (tsupport f) f' F) ⟨0, continuous_const, .zero,
        fun ζ hζ φ hφ c r hc hs => ⟨fun _ => map_zero _, fun z hz hz' => ⟨0, ?_⟩⟩⟩ ?_
      fun z hz => ?_
    · simp [← Prod.zero_eq_mk]
    · rintro f₁ f₂ ⟨F₁, h₁⟩ ⟨F₂, h₂⟩
      refine ⟨F₁ + F₂, h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun ζ hζ φ hφ c r hc hs => ?_⟩
      obtain ⟨h3, h4⟩ := h₁.2.2 ζ hζ φ hφ c r hc hs
      obtain ⟨h5, h6⟩ := h₂.2.2 ζ hζ φ hφ c r hc hs
      refine ⟨fun hK => by simp [h3 hK, h5 hK], fun z hz hz' => ?_⟩
      obtain ⟨a₁, h7⟩ := h4 z hz hz'
      obtain ⟨a₂, h8⟩ := h6 z hz hz'
      refine ⟨a₁ + a₂, ?_⟩
      rw [Pi.add_apply, ← Prod.mk_add_mk, map_add, h7, h8, Pi.add_apply, map_add, mul_add I,
        mul_add, Prod.mk_add_mk, add_zero]
    · obtain ⟨hζ, t, ht, ht'⟩ := hfG z hz
      obtain ⟨U, hU, h1⟩ := hG.exists_isTangent h hsm hhol hξ hf.hasCompactSupport
        (hf.tsupport_subset hz) hζ ht ht'
      exact ⟨U, hU, fun f' hf' => h1 f' hf'.continuous⟩
  exact key

end SeibergWitten.HeegaardPlug
