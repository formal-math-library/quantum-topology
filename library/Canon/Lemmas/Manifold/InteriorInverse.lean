/-
The inverse function theorem at interior points of manifolds with boundary, and differentials of
maps of products which preserve a coordinate.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# The inverse function theorem at interior points

Mathlib's inverse function theorem is stated for maps of normed spaces.  This file transports it
to manifolds, possibly with boundary, at interior points, and collects the facts on differentials
of maps of products that are needed to apply it to maps of a collar `[0, ∞) × N`.

## Main results

* `Manifold.eventually_bijective_mfderiv`: the differential of a continuously differentiable map
  stays bijective near a point where it is bijective; boundary points are allowed.
* `Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv`: a map which is `C^n` near an interior
  point and has bijective differential there is a local diffeomorphism at that point.
* `Manifold.injective_mfderiv_iff_of_fst_eq`: for a self-map of a product which preserves the
  first coordinate, the differential is injective exactly when the differential of the induced
  map of the second factor is.
* `Manifold.injective_mfderiv_prodMk_fst_comp_snd`: if `h` fixes a slice `{x₀} × Y` pointwise and
  has injective differential at a point of it, so has `q ↦ ((h q).1, q.2)`.
* `Manifold.isLocalDiffeomorphAt_of_comp_left`: if `j` is injective and a local diffeomorphism at
  `f x`, and `j ∘ f` is a local diffeomorphism at `x`, then `f` is a local diffeomorphism at `x`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The points where the differential of a continuously differentiable map is bijective form a
neighbourhood of each of them. -/
theorem eventually_bijective_mfderiv [IsManifold I 1 M] [IsManifold J 1 N] {f : M → N} {x₀ : M}
    (hf : ContMDiffAt I J 1 f x₀) (h : Bijective (mfderiv I J f x₀)) :
    ∀ᶠ x in 𝓝 x₀, Bijective (mfderiv I J f x) := by
  have hc : ContinuousAt (inTangentCoordinates I J id f (mfderiv I J f) x₀) x₀ :=
    (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have h1 : (chartAt H x₀).source ∈ 𝓝 x₀ := chart_source_mem_nhds H x₀
  have h2 : f ⁻¹' (chartAt G (f x₀)).source ∈ 𝓝 x₀ :=
    hf.continuousAt.preimage_mem_nhds (chart_source_mem_nhds G (f x₀))
  have key1 : ∀ {y z : M} (_ : z ∈ (chartAt H y).source) (v : E),
      (tangentBundleCore I M).coordChange (achart H y) (achart H y) z v = v := fun hz v =>
    (tangentBundleCore I M).coordChange_self (achart H _) _ hz v
  have key2 : ∀ {y z : N} (_ : z ∈ (chartAt G y).source) (w : F),
      (tangentBundleCore J N).coordChange (achart G y) (achart G y) z w = w := fun hz w =>
    (tangentBundleCore J N).coordChange_self (achart G _) _ hz w
  have key3 : ∀ {y y' z : M} (_ : z ∈ (chartAt H y).source) (_ : z ∈ (chartAt H y').source)
      (v : E), (tangentBundleCore I M).coordChange (achart H y') (achart H y) z
        ((tangentBundleCore I M).coordChange (achart H y) (achart H y') z v) = v :=
    fun hz hz' v => ((tangentBundleCore I M).coordChange_comp (achart H _) (achart H _)
      (achart H _) _ ⟨⟨hz, hz'⟩, hz⟩ v).trans (key1 hz v)
  have key4 : ∀ {y y' z : N} (_ : z ∈ (chartAt G y).source) (_ : z ∈ (chartAt G y').source)
      (w : F), (tangentBundleCore J N).coordChange (achart G y') (achart G y) z
        ((tangentBundleCore J N).coordChange (achart G y) (achart G y') z w) = w :=
    fun hz hz' w => ((tangentBundleCore J N).coordChange_comp (achart G _) (achart G _)
      (achart G _) _ ⟨⟨hz, hz'⟩, hz⟩ w).trans (key2 hz w)
  have hx₀ : inTangentCoordinates I J id f (mfderiv I J f) x₀ x₀ = mfderiv I J f x₀ := by
    rw [inTangentCoordinates_eq (I := I) (I' := J) id f (mfderiv I J f)
      (mem_chart_source H x₀) (mem_chart_source G (f x₀))]
    refine ContinuousLinearMap.ext fun v => ?_
    exact (key2 (mem_chart_source G (f x₀)) _).trans
      (congrArg (mfderiv I J f x₀) (key1 (mem_chart_source H x₀) v))
  -- the set of invertible continuous linear maps is open
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E ≃L[ℝ] F, (e₀ : E →L[ℝ] F) = mfderiv I J f x₀ :=
    ⟨ContinuousLinearEquiv.ofBijective (mfderiv I J f x₀) (LinearMap.ker_eq_bot.2 h.1)
      (LinearMap.range_eq_top.2 h.2), by ext v; rfl⟩
  have hopen : IsOpen (range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)) := ContinuousLinearEquiv.isOpen
  have hmem : inTangentCoordinates I J id f (mfderiv I J f) x₀ x₀ ∈
      range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) := by
    rw [hx₀]; exact ⟨e₀, he₀⟩
  have hev := hc.preimage_mem_nhds (hopen.mem_nhds hmem)
  filter_upwards [h1, h2, hev] with x hx1 hx2 hx3
  obtain ⟨e, he⟩ := hx3
  rw [inTangentCoordinates_eq (I := I) (I' := J) id f (mfderiv I J f) hx1 hx2] at he
  -- the two coordinate changes are bijective
  have hA : Bijective ((tangentBundleCore I M).coordChange (achart H x₀) (achart H x) x) :=
    bijective_iff_has_inverse.2
      ⟨(tangentBundleCore I M).coordChange (achart H x) (achart H x₀) x,
        fun v => key3 hx1 (mem_chart_source H x) v, fun v => key3 (mem_chart_source H x) hx1 v⟩
  have hB : Bijective ((tangentBundleCore J N).coordChange (achart G (f x)) (achart G (f x₀))
      (f x)) :=
    bijective_iff_has_inverse.2
      ⟨(tangentBundleCore J N).coordChange (achart G (f x₀)) (achart G (f x)) (f x),
        fun w => key4 (mem_chart_source G (f x)) hx2 w,
        fun w => key4 hx2 (mem_chart_source G (f x)) w⟩
  have hcomp : Bijective (fun v : E => (tangentBundleCore J N).coordChange (achart G (f x))
      (achart G (f x₀)) (f x) (mfderiv I J f x
        ((tangentBundleCore I M).coordChange (achart H x₀) (achart H x) x v))) := by
    have : (fun v : E => (tangentBundleCore J N).coordChange (achart G (f x))
        (achart G (f x₀)) (f x) (mfderiv I J f x
          ((tangentBundleCore I M).coordChange (achart H x₀) (achart H x) x v))) = ⇑e := by
      funext v
      exact (DFunLike.congr_fun he v).symm
    rw [this]
    exact e.bijective
  have h3 : Bijective (fun v : E => mfderiv I J f x
      ((tangentBundleCore I M).coordChange (achart H x₀) (achart H x) x v)) :=
    (Bijective.of_comp_iff' hB _).1 hcomp
  exact (Bijective.of_comp_iff (mfderiv I J f x) hA).1 h3

/-- The inverse function theorem at an interior point of a manifold with boundary: a map that is
`C^n` near an interior point `x`, for some `n ≠ 0`, and whose differential at `x` is bijective, is
a local diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_of_bijective_mfderiv {n : WithTop ℕ∞} [IsManifold I n M]
    [IsManifold J n N] (hn : n ≠ 0) {f : M → N} {x : M} (hx : I.IsInteriorPoint x)
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y) (hbij : Bijective (mfderiv I J f x)) :
    IsLocalDiffeomorphAt I J n f x := by
  have hfx : ContMDiffAt I J n f x := hf.self_of_nhds
  have hz₀ : extChartAt I x x ∈ interior (extChartAt I x).target :=
    ModelWithCorners.isInteriorPoint_iff.1 hx
  have hrange : ∀ z ∈ interior (extChartAt I x).target, range I ∈ 𝓝 z := fun z hz =>
    mem_of_superset (isOpen_interior.mem_nhds hz)
      (interior_subset.trans (extChartAt_target_subset_range x))
  -- the map read in the charts at `x` and `f x`
  set g : E → F := extChartAt J (f x) ∘ f ∘ (extChartAt I x).symm with hg
  -- a neighbourhood of `x` on which `f` is `C^n` and stays in the chart at `f x`
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1
    (show ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y ∧ y ∈ (chartAt H x).source ∧
        f y ∈ (chartAt G (f x)).source by
      filter_upwards [hf, chart_source_mem_nhds H x,
        hfx.continuousAt.preimage_mem_nhds (chart_source_mem_nhds G (f x))] with y h1 h2 h3
      exact ⟨h1, h2, h3⟩)
  have hgdiff : ∀ z ∈ interior (extChartAt I x).target, (extChartAt I x).symm z ∈ O →
      ContDiffAt ℝ n g z := by
    intro z hz hzO
    obtain ⟨h1, h2, h3⟩ := hO _ hzO
    have h4 := ((contMDiffAt_iff_of_mem_source h2 h3).1 h1).2
    rw [(extChartAt I x).right_inv (interior_subset hz)] at h4
    exact h4.contDiffAt (hrange z hz)
  have hxsymm : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hg₀ : ContDiffAt ℝ n g (extChartAt I x x) := hgdiff _ hz₀ (by rw [hxsymm]; exact hxO)
  -- the derivative of the map read in the charts
  have hmf : mfderiv I J f x = fderiv ℝ g (extChartAt I x x) := by
    rw [(hfx.mdifferentiableAt hn).mfderiv]
    exact fderivWithin_of_mem_nhds (hrange _ hz₀)
  have hbij' : Bijective (fderiv ℝ g (extChartAt I x x)) := by rw [← hmf]; exact hbij
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E ≃L[ℝ] F, (e₀ : E →L[ℝ] F) = fderiv ℝ g (extChartAt I x x) :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hbij'.1)
      (LinearMap.range_eq_top.2 hbij'.2), by ext v; rfl⟩
  have hstrict : HasStrictFDerivAt g (e₀ : E →L[ℝ] F) (extChartAt I x x) := by
    rw [he₀]; exact hg₀.hasStrictFDerivAt hn
  set e : OpenPartialHomeomorph E F := hstrict.toOpenPartialHomeomorph g with he
  have hecoe : ⇑e = g := rfl
  have hesrc : extChartAt I x x ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  -- near the point the derivative stays invertible
  have hder : ∀ᶠ z in 𝓝 (extChartAt I x x),
      fderiv ℝ g z ∈ range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) :=
    (hg₀.continuousAt_fderiv hn).preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e₀, he₀⟩)
  have hOpre : ∀ᶠ z in 𝓝 (extChartAt I x x), (extChartAt I x).symm z ∈ O := by
    have hc : ContinuousAt (extChartAt I x).symm (extChartAt I x x) :=
      (continuousOn_extChartAt_symm x).continuousAt
        (mem_of_superset (isOpen_interior.mem_nhds hz₀) interior_subset)
    exact hc.preimage_mem_nhds (by rw [hxsymm]; exact hOo.mem_nhds hxO)
  obtain ⟨S, hS, hSo, hzS⟩ := eventually_nhds_iff.1
    (show ∀ᶠ z in 𝓝 (extChartAt I x x), z ∈ e.source ∧ z ∈ interior (extChartAt I x).target ∧
        (extChartAt I x).symm z ∈ O ∧
        fderiv ℝ g z ∈ range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) by
      filter_upwards [e.open_source.mem_nhds hesrc, isOpen_interior.mem_nhds hz₀, hOpre, hder]
        with z h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩)
  have hSsrc : S ⊆ e.source := fun z hz => (hS z hz).1
  have hStgt : S ⊆ (extChartAt I x).target := fun z hz => interior_subset (hS z hz).2.1
  -- the values of `f` in the chart at `f x`
  have hval : ∀ z ∈ S, extChartAt J (f x) (f ((extChartAt I x).symm z)) = e z := fun z _ => rfl
  have hfsrc : ∀ z ∈ S, f ((extChartAt I x).symm z) ∈ (extChartAt J (f x)).source := by
    intro z hz
    rw [extChartAt_source]
    exact (hO _ (hS z hz).2.2.1).2.2
  refine ⟨{ toFun := f
            invFun := (extChartAt I x).symm ∘ e.symm ∘ extChartAt J (f x)
            source := (extChartAt I x).source ∩ extChartAt I x ⁻¹' S
            target := (extChartAt J (f x)).source ∩ extChartAt J (f x) ⁻¹' (e '' S)
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := ?_
            open_target := ?_
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ⟨mem_extChartAt_source x, hzS⟩, fun _ _ => rfl⟩
  · rintro y ⟨hy1, hy2⟩
    have hy3 : (extChartAt I x).symm (extChartAt I x y) = y := (extChartAt I x).left_inv hy1
    have h1 := hfsrc _ hy2
    have h2 := hval _ hy2
    rw [hy3] at h1 h2
    exact ⟨h1, ⟨_, hy2, h2.symm⟩⟩
  · rintro w ⟨hw1, z, hz, hzw⟩
    have h1 : e.symm (extChartAt J (f x) w) = z := by rw [← hzw]; exact e.left_inv (hSsrc hz)
    simp only [comp_apply, h1]
    exact ⟨(extChartAt I x).map_target (hStgt hz),
      by rw [mem_preimage, (extChartAt I x).right_inv (hStgt hz)]; exact hz⟩
  · rintro y ⟨hy1, hy2⟩
    have hy3 : (extChartAt I x).symm (extChartAt I x y) = y := (extChartAt I x).left_inv hy1
    have h2 := hval _ hy2
    rw [hy3] at h2
    simp only [comp_apply, h2, e.left_inv (hSsrc hy2), hy3]
  · rintro w ⟨hw1, z, hz, hzw⟩
    have h1 : e.symm (extChartAt J (f x) w) = z := by rw [← hzw]; exact e.left_inv (hSsrc hz)
    simp only [comp_apply, h1]
    exact (extChartAt J (f x)).injOn (hfsrc z hz) hw1 ((hval z hz).trans hzw)
  · exact isOpen_extChartAt_preimage' x hSo
  · exact isOpen_extChartAt_preimage' (f x) (e.isOpen_image_of_subset_source hSo hSsrc)
  · rintro y ⟨hy1, hy2⟩
    have hy3 : (extChartAt I x).symm (extChartAt I x y) = y := (extChartAt I x).left_inv hy1
    have := (hO _ (hS _ hy2).2.2.1).1
    rw [hy3] at this
    exact this.contMDiffWithinAt
  · rintro w ⟨hw1, z, hz, hzw⟩
    have h1 : e.symm (extChartAt J (f x) w) = z := by rw [← hzw]; exact e.left_inv (hSsrc hz)
    have hzint := (hS z hz).2.1
    -- the three factors are smooth
    have hA : ContMDiffAt J 𝓘(ℝ, F) n (extChartAt J (f x)) w :=
      contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hw1)
    have hB : ContDiffAt ℝ n e.symm (extChartAt J (f x) w) := by
      obtain ⟨e', he'⟩ := (hS z hz).2.2.2
      have htgt : extChartAt J (f x) w ∈ e.target := by rw [← hzw]; exact e.map_source (hSsrc hz)
      have hgz : ContDiffAt ℝ n g z := hgdiff z hzint (hS z hz).2.2.1
      refine e.contDiffAt_symm (f₀' := e') htgt ?_ ?_
      · rw [h1, he', hecoe]
        exact (hgz.differentiableAt hn).hasFDerivAt
      · rw [h1, hecoe]
        exact hgz
    have hC : ContMDiffAt 𝓘(ℝ, E) I n (extChartAt I x).symm z :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt
        (mem_of_superset (isOpen_interior.mem_nhds hzint) interior_subset)
    have hC' : ContMDiffAt 𝓘(ℝ, E) I n (extChartAt I x).symm (e.symm (extChartAt J (f x) w)) := by
      rw [h1]; exact hC
    exact ((hC'.comp _ hB.contMDiffAt).comp w hA).contMDiffWithinAt

end Inverse

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]

/-- The differential of a self-map of a product which preserves the first coordinate preserves
the first component of tangent vectors. -/
theorem mfderiv_apply_fst_of_fst_eq {Φ : X × Y → X × Y} {p : X × Y}
    (hΦ : MDifferentiableAt (I.prod J) (I.prod J) Φ p) (hfst : ∀ q, (Φ q).1 = q.1)
    (v : E × F) :
    ((mfderiv (I.prod J) (I.prod J) Φ p : E × F →L[ℝ] E × F) v).1 = v.1 := by
  have h2 : mfderiv (I.prod J) I (fun q : X × Y => (Φ q).1) p =
      (mfderiv (I.prod J) I Prod.fst (Φ p)).comp (mfderiv (I.prod J) (I.prod J) Φ p) :=
    mfderiv_comp p mdifferentiableAt_fst hΦ
  have h3 : (fun q : X × Y => (Φ q).1) = Prod.fst := funext hfst
  rw [h3, mfderiv_fst, mfderiv_fst] at h2
  exact (DFunLike.congr_fun h2 v).symm

/-- The differential of a self-map of a product which preserves the second coordinate preserves
the second component of tangent vectors. -/
theorem mfderiv_apply_snd_of_snd_eq {Φ : X × Y → X × Y} {p : X × Y}
    (hΦ : MDifferentiableAt (I.prod J) (I.prod J) Φ p) (hsnd : ∀ q, (Φ q).2 = q.2)
    (v : E × F) :
    ((mfderiv (I.prod J) (I.prod J) Φ p : E × F →L[ℝ] E × F) v).2 = v.2 := by
  have h2 : mfderiv (I.prod J) J (fun q : X × Y => (Φ q).2) p =
      (mfderiv (I.prod J) J Prod.snd (Φ p)).comp (mfderiv (I.prod J) (I.prod J) Φ p) :=
    mfderiv_comp p mdifferentiableAt_snd hΦ
  have h3 : (fun q : X × Y => (Φ q).2) = Prod.snd := funext hsnd
  rw [h3, mfderiv_snd, mfderiv_snd] at h2
  exact (DFunLike.congr_fun h2 v).symm

/-- The differential of a self-map of a product which preserves the first coordinate, on a
vector tangent to the second factor: it is the differential of the map of the second factor
obtained by freezing the first coordinate. -/
theorem mfderiv_apply_inr_of_fst_eq {Φ : X × Y → X × Y} {p : X × Y}
    (hΦ : MDifferentiableAt (I.prod J) (I.prod J) Φ p) (hfst : ∀ q, (Φ q).1 = q.1)
    (w : F) :
    (mfderiv (I.prod J) (I.prod J) Φ p : E × F →L[ℝ] E × F) (0, w) =
      (0, (mfderiv J J (fun y => (Φ (p.1, y)).2) p.2 : F →L[ℝ] F) w) := by
  have hι : MDifferentiableAt J (I.prod J) (fun y : Y => (p.1, y)) p.2 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hΦ' : MDifferentiableAt (I.prod J) (I.prod J) Φ ((fun y : Y => (p.1, y)) p.2) := hΦ
  have hβ : MDifferentiableAt J J (fun y => (Φ (p.1, y)).2) p.2 :=
    mdifferentiableAt_snd.comp p.2 (hΦ'.comp p.2 hι)
  have h1 : mfderiv J (I.prod J) (fun y : Y => Φ (p.1, y)) p.2 =
      (mfderiv (I.prod J) (I.prod J) Φ p).comp (mfderiv J (I.prod J) (fun y : Y => (p.1, y)) p.2) :=
    mfderiv_comp p.2 hΦ' hι
  have h2 : (fun y : Y => Φ (p.1, y)) = fun y : Y => (p.1, (Φ (p.1, y)).2) :=
    funext fun y => Prod.ext (hfst _) rfl
  have h3 : mfderiv J (I.prod J) (fun y : Y => (p.1, (Φ (p.1, y)).2)) p.2 =
      (mfderiv J I (fun _ : Y => p.1) p.2).prod (mfderiv J J (fun y => (Φ (p.1, y)).2) p.2) :=
    mfderiv_prodMk mdifferentiableAt_const hβ
  rw [h2, h3, mfderiv_prod_right, mfderiv_const] at h1
  have h4 := DFunLike.congr_fun h1 w
  exact h4.symm

/-- For a self-map of a product which preserves the first coordinate, the differential at a point
is injective exactly when the differential of the map of the second factor obtained by freezing
the first coordinate is injective. -/
theorem injective_mfderiv_iff_of_fst_eq {Φ : X × Y → X × Y} {p : X × Y}
    (hΦ : MDifferentiableAt (I.prod J) (I.prod J) Φ p) (hfst : ∀ q, (Φ q).1 = q.1) :
    Injective (mfderiv (I.prod J) (I.prod J) Φ p) ↔
      Injective (mfderiv J J (fun y => (Φ (p.1, y)).2) p.2) := by
  constructor
  · intro h
    refine (injective_iff_map_eq_zero
      (mfderiv J J (fun y => (Φ (p.1, y)).2) p.2 : F →L[ℝ] F)).2 fun w hw => ?_
    have h1 := mfderiv_apply_inr_of_fst_eq hΦ hfst w
    rw [hw] at h1
    have h2 : ((0 : E), w) = 0 :=
      (injective_iff_map_eq_zero (mfderiv (I.prod J) (I.prod J) Φ p : E × F →L[ℝ] E × F)).1 h _ h1
    exact congrArg Prod.snd h2
  · intro h
    refine (injective_iff_map_eq_zero
      (mfderiv (I.prod J) (I.prod J) Φ p : E × F →L[ℝ] E × F)).2 fun v hv => ?_
    have h1 := mfderiv_apply_fst_of_fst_eq hΦ hfst v
    rw [hv] at h1
    have hv1 : v.1 = 0 := h1.symm
    have h2 := mfderiv_apply_inr_of_fst_eq hΦ hfst v.2
    have hv' : ((0 : E), v.2) = v := Prod.ext hv1.symm rfl
    rw [hv', hv] at h2
    have h3 : (mfderiv J J (fun y => (Φ (p.1, y)).2) p.2 : F →L[ℝ] F) v.2 = 0 :=
      (congrArg Prod.snd h2).symm
    have hv2 : v.2 = 0 :=
      (injective_iff_map_eq_zero (mfderiv J J (fun y => (Φ (p.1, y)).2) p.2 : F →L[ℝ] F)).1 h _ h3
    exact Prod.ext hv1 hv2

/-- Let `h` be a self-map of a product which fixes every point `(x₀, y)` of the slice through
`q₀ = (x₀, y₀)` and whose differential at `q₀` is injective.  Then the differential at `q₀` of
`q ↦ ((h q).1, q.2)` is injective. -/
theorem injective_mfderiv_prodMk_fst_comp_snd {h : X × Y → X × Y} {q₀ : X × Y}
    (hh : MDifferentiableAt (I.prod J) (I.prod J) h q₀)
    (hinj : Injective (mfderiv (I.prod J) (I.prod J) h q₀))
    (hfix : ∀ y, h (q₀.1, y) = (q₀.1, y)) :
    Injective (mfderiv (I.prod J) (I.prod J) (fun q : X × Y => ((h q).1, q.2)) q₀) := by
  -- the differential of `h` fixes the vectors tangent to the slice
  have hι : MDifferentiableAt J (I.prod J) (fun y : Y => (q₀.1, y)) q₀.2 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hh' : MDifferentiableAt (I.prod J) (I.prod J) h ((fun y : Y => (q₀.1, y)) q₀.2) := hh
  have h1 : mfderiv J (I.prod J) (fun y : Y => h (q₀.1, y)) q₀.2 =
      (mfderiv (I.prod J) (I.prod J) h q₀).comp
        (mfderiv J (I.prod J) (fun y : Y => (q₀.1, y)) q₀.2) :=
    mfderiv_comp q₀.2 hh' hι
  have h2 : (fun y : Y => h (q₀.1, y)) = fun y : Y => (q₀.1, y) := funext hfix
  rw [h2, mfderiv_prod_right] at h1
  have hslice : ∀ w : F, (mfderiv (I.prod J) (I.prod J) h q₀ : E × F →L[ℝ] E × F) (0, w) =
      (0, w) := fun w => (DFunLike.congr_fun h1 w).symm
  -- the differential of the new map
  have hfix₀ : h q₀ = q₀ := hfix q₀.2
  have hD : HasMFDerivAt (I.prod J) (I.prod J) (fun q : X × Y => ((h q).1, q.2)) q₀
      (((ContinuousLinearMap.fst ℝ E F).comp
        (mfderiv (I.prod J) (I.prod J) h q₀ : E × F →L[ℝ] E × F)).prod
        (ContinuousLinearMap.snd ℝ E F)) :=
    ((hasMFDerivAt_fst (I := I) (I' := J) (h q₀)).comp q₀ hh.hasMFDerivAt).prodMk
      (hasMFDerivAt_snd q₀)
  rw [hD.mfderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv1 : ((mfderiv (I.prod J) (I.prod J) h q₀ : E × F →L[ℝ] E × F) v).1 = 0 :=
    congrArg Prod.fst hv
  have hv2 : v.2 = 0 := congrArg Prod.snd hv
  have h3 : (mfderiv (I.prod J) (I.prod J) h q₀ : E × F →L[ℝ] E × F) v =
      (mfderiv (I.prod J) (I.prod J) h q₀ : E × F →L[ℝ] E × F)
        (0, ((mfderiv (I.prod J) (I.prod J) h q₀ : E × F →L[ℝ] E × F) v).2) := by
    rw [hslice]
    exact Prod.ext hv1 rfl
  have h4 : v = (0, ((mfderiv (I.prod J) (I.prod J) h q₀ : E × F →L[ℝ] E × F) v).2) := hinj h3
  have hv0 : v.1 = 0 := by rw [h4]
  exact Prod.ext hv0 hv2

/-- An injective differential of a self-map of a finite-dimensional manifold is bijective. -/
theorem bijective_mfderiv_of_injective [FiniteDimensional ℝ E] {f : X → X} {x : X}
    (h : Injective (mfderiv I I f x)) : Bijective (mfderiv I I f x) :=
  ⟨h, (LinearMap.injective_iff_surjective
    (f := ((show E →L[ℝ] E from mfderiv I I f x) : E →ₗ[ℝ] E))).1 h⟩

end Product

section Cancellation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H₁ : Type*} [TopologicalSpace H₁]
  {H₂ : Type*} [TopologicalSpace H₂]
  {H₃ : Type*} [TopologicalSpace H₃]
  {I : ModelWithCorners 𝕜 E H₁} {J : ModelWithCorners 𝕜 F H₂} {K : ModelWithCorners 𝕜 F' H₃}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H₃ P] {n : WithTop ℕ∞}

/-- Left cancellation: if `j` is injective and a local diffeomorphism at `f x`, and `j ∘ f` is a
local diffeomorphism at `x`, then `f` is a local diffeomorphism at `x`.  No continuity of `f` is
assumed. -/
theorem isLocalDiffeomorphAt_of_comp_left {j : N → P} (hjinj : Injective j) {f : M → N} {x : M}
    (hj : IsLocalDiffeomorphAt J K n j (f x)) (hjf : IsLocalDiffeomorphAt I K n (j ∘ f) x) :
    IsLocalDiffeomorphAt I J n f x := by
  have h1 : IsLocalDiffeomorphAt K J n hj.localInverse (j (f x)) :=
    hj.localInverse_isLocalDiffeomorphAt
  have h2 : IsLocalDiffeomorphAt I J n (hj.localInverse ∘ (j ∘ f)) x :=
    IsLocalDiffeomorphAt.comp J N hjf h1
  apply isLocalDiffeomorphAt_congr_of_eventuallyEq h2
  have hcont : ContinuousAt (j ∘ f) x := hjf.contMDiffAt.continuousAt
  have hsrc : ∀ᶠ x' in 𝓝 x, (j ∘ f) x' ∈ hj.localInverse.source :=
    hcont.preimage_mem_nhds (hj.localInverse.open_source.mem_nhds hj.localInverse_mem_source)
  filter_upwards [hsrc] with x' hx'
  exact hjinj (hj.localInverse_right_inv hx')

end Cancellation

end Manifold
