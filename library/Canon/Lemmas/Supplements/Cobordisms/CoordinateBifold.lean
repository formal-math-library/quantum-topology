/-
Quotients of open sets of Euclidean space by translations as bifolds, from positive coordinates.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.GaugeAnalysis.WebCompactForm
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Bifolds without singular points from coordinates

Let `π` be a local diffeomorphism from an open set of Euclidean space to a manifold whose fibres
consist of translates, such as a diffeomorphism or the covering of a torus.  A family of smooth maps
to the open set with positive Jacobian determinant, which `π` keeps injective and whose images cover
the manifold, makes this an oriented bifold without singular points.  A metric of the open set that
is the same at translates becomes a metric of the bifold.

## Main definitions

* `Supplements.IsTranslationCover`: local diffeomorphisms whose fibres consist of translates.
* `Supplements.IsCoordinateSystem`: families of positive coordinates.
* `Supplements.IsCoordinateSystem.atlas`, `Supplements.IsCoordinateSystem.metric`: the bifold
  and its metrics.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb

noncomputable section

namespace Supplements

variable {n : ℕ} {W ι : Type*} {π : Coord n → W} {O : Set (Coord n)} {D : ι → Set (Coord n)}
  {Φ : ι → Coord n → Coord n}

/-- The maps `Φ i` are positive coordinates on the open sets `D i` with values in the set `O`, their
composites with `π` are injective, and the images of these cover. -/
structure IsCoordinateSystem (π : Coord n → W) (O : Set (Coord n)) (D : ι → Set (Coord n))
    (Φ : ι → Coord n → Coord n) : Prop where
  isOpen (i : ι) : IsOpen (D i)
  contDiffOn (i : ι) : ContDiffOn ℝ ∞ (Φ i) (D i)
  mapsTo (i : ι) : MapsTo (Φ i) (D i) O
  injOn (i : ι) : InjOn (π ∘ Φ i) (D i)
  det_pos (i : ι) : ∀ x ∈ D i, 0 < (jacobian (Φ i) x).det
  exists_eq (p : W) : ∃ i, ∃ x ∈ D i, π (Φ i x) = p

namespace IsCoordinateSystem

variable (h : IsCoordinateSystem π O D Φ)
include h

theorem contDiffAt {i : ι} {x : Coord n} (hx : x ∈ D i) : ContDiffAt ℝ ∞ (Φ i) x :=
  (h.contDiffOn i).contDiffAt ((h.isOpen i).mem_nhds hx)

/-- The differential of a coordinate map is bijective. -/
theorem bijective_fderiv (i : ι) {x : Coord n} (hx : x ∈ D i) :
    Function.Bijective (fderiv ℝ (Φ i) x) := by
  have h0 := h.det_pos i x hx
  rw [GaugeAnalysis.det_jacobian_eq_det_fderiv] at h0
  exact ((fderiv ℝ (Φ i) x).toContinuousLinearEquivOfDetNeZero h0.ne').bijective

/-- A coordinate map has open images and smooth inverses. -/
theorem inverse (i : ι) {V : Set (Coord n)} (hV : IsOpen V) (hVD : V ⊆ D i) :
    IsOpen (Φ i '' V) ∧ ContDiffOn ℝ ∞ (Function.invFunOn (Φ i) V) (Φ i '' V) :=
  Manifold.contDiffOn_invFunOn_of_bijective_fderiv hV ((h.contDiffOn i).mono hVD)
    (fun _ hx _ hy e => h.injOn i (hVD hx) (hVD hy) (congrArg π e))
      fun _ hx => h.bijective_fderiv i (hVD hx)

end IsCoordinateSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W]

/-- On the set `O` the map `π` to a manifold is a local diffeomorphism, and points with the same
image are related by a translation that keeps it. -/
structure IsTranslationCover (I : ModelWithCorners ℝ E H) (π : Coord n → W) (O : Set (Coord n)) :
    Prop where
  isLocalDiffeomorphAt {x : Coord n} : x ∈ O → IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ π x
  translation {x y : Coord n} : x ∈ O → y ∈ O → π x = π y → ∀ᶠ z in 𝓝 x, π (z + (y - x)) = π z

/-- A diffeomorphism is one. -/
theorem isTranslationCover_diffeomorph (e : Coord n ≃ₘ^∞⟮𝓘(ℝ, Coord n), I⟯ W) :
    IsTranslationCover I e univ where
  isLocalDiffeomorphAt _ := e.isLocalDiffeomorph _
  translation _ _ h := by simp [e.injective h]

namespace IsCoordinateSystem

variable {ι : Type} {D : ι → Set (Coord n)} {Φ : ι → Coord n → Coord n}
  (h : IsCoordinateSystem π O D Φ) (hπ : IsTranslationCover I π O)
include h hπ

/-- The bifold of a family of coordinates. -/
def atlas : BifoldAtlas n I W ∅ where
  Index := ι
  axes _ := ∅
  card_axes _ := by simp
  domain := D
  isOpen_domain := h.isOpen
  stable_domain i s hs x hx := by
    rw [FlatModel.mem_signGroup_empty.1 hs]
    simpa using hx
  chart i := π ∘ Φ i
  continuousOn_chart i x hx := ContinuousAt.continuousWithinAt <|
    (hπ.isLocalDiffeomorphAt (h.mapsTo i hx)).contMDiffAt.continuousAt.comp
      (h.contDiffAt hx).continuousAt
  isOpen_image i V hV hVD := by
    rw [image_comp, isOpen_iff_mem_nhds]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [← (hπ.isLocalDiffeomorphAt (h.mapsTo i (hVD hx))).map_nhds_eq']
    exact image_mem_map ((h.inverse i hV hVD).1.mem_nhds ⟨x, hx, rfl⟩)
  chart_eq_iff i x hx y hy := by
    constructor
    · exact fun hxy => ⟨1, FlatModel.one_mem_signGroup _, by simpa using (h.injOn i hx hy hxy).symm⟩
    · rintro ⟨s, hs, rfl⟩
      simp [FlatModel.mem_signGroup_empty.1 hs]
  chart_mem_iff i x _ := by simp [FlatModel.isFree_empty]
  exists_chart := h.exists_eq
  contMDiffAt_chart i x hx _ :=
    (hπ.isLocalDiffeomorphAt (h.mapsTo i hx)).contMDiffAt.comp x (h.contDiffAt hx).contMDiffAt
  bijective_mfderiv i x hx _ := by
    have h1 := hπ.isLocalDiffeomorphAt (h.mapsTo i hx)
    rw [mfderiv_comp x (h1.mdifferentiableAt (by simp))
      ((h.contDiffAt hx).differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv,
      ← h1.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (h1.mfderivToContinuousLinearEquiv (by simp)).bijective.comp (h.bijective_fderiv i hx)
  exists_lift i j x hx y hy hxy := by
    obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1
      (hπ.translation (h.mapsTo i hx) (h.mapsTo j hy) hxy)
    obtain ⟨h1, h2⟩ := h.inverse j (h.isOpen j) subset_rfl
    have hc := (h.contDiffOn i).continuousOn
    have hT : ContDiffOn ℝ ∞ (fun r => Φ i r + (Φ j y - Φ i x)) (D i) :=
      (h.contDiffOn i).add contDiffOn_const
    have hm : Φ i x + (Φ j y - Φ i x) ∈ Φ j '' D j := ⟨y, hy, by simp⟩
    refine ⟨(D i ∩ Φ i ⁻¹' N) ∩ (D i ∩ (fun r => Φ i r + (Φ j y - Φ i x)) ⁻¹' (Φ j '' D j)),
      Function.invFunOn (Φ j) (D j) ∘ fun r => Φ i r + (Φ j y - Φ i x),
      (hc.isOpen_inter_preimage (h.isOpen i) hNo).inter
        (hT.continuousOn.isOpen_inter_preimage (h.isOpen i) h1), ⟨⟨hx, hxN⟩, hx, hm⟩,
      fun r hr => hr.1.1, ?_, fun r hr => Function.invFunOn_mem hr.2.2,
      h2.comp (hT.mono fun r hr => hr.1.1) fun _ hr => hr.2.2, fun r hr => ?_⟩
    · exact h.injOn j (Function.invFunOn_mem hm) hy
        (congrArg π ((Function.invFunOn_eq hm).trans (by simp)))
    · exact (congrArg π (Function.invFunOn_eq hr.2.2)).trans (hN _ hr.1.2)

/-- A change of charts is a change of coordinates. -/
theorem jacobian_lift {i j : (h.atlas hπ).Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (hl : (h.atlas hπ).IsLift i j U ψ) {r : Coord n} (hr : r ∈ U) :
    π (Φ j (ψ r)) = π (Φ i r) ∧ jacobian (Φ j) (ψ r) * jacobian ψ r = jacobian (Φ i) r := by
  have hi := h.contDiffAt (hl.2.1 hr)
  have hj := h.contDiffAt (hl.2.2.1 hr)
  have hψ := hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)
  have e : π (Φ j (ψ r)) = π (Φ i r) := hl.2.2.2.2 r hr
  refine ⟨e, ?_⟩
  obtain ⟨F, hF, hFe⟩ := hπ.isLocalDiffeomorphAt (h.mapsTo j (hl.2.2.1 hr))
  have h1 : ContinuousAt (fun q => Φ i q + (Φ j (ψ r) - Φ i r)) r :=
    hi.continuousAt.add continuousAt_const
  have h2 : ContinuousAt (Φ j ∘ ψ) r := hj.continuousAt.comp hψ.continuousAt
  have h3 : Φ j ∘ ψ =ᶠ[𝓝 r] fun q => Φ i q + (Φ j (ψ r) - Φ i r) := by
    filter_upwards [hl.1.mem_nhds hr, h1 (F.open_source.mem_nhds (by simpa using hF)),
      h2 (F.open_source.mem_nhds hF), hi.continuousAt.eventually
        (hπ.translation (h.mapsTo i (hl.2.1 hr)) (h.mapsTo j (hl.2.2.1 hr)) e.symm)]
      with q h3 h4 h5 h6
    refine F.injOn h5 h4 ?_
    rw [← hFe h5, ← hFe h4, h6]
    exact hl.2.2.2.2 q h3
  rw [← GaugeAnalysis.jacobian_comp (hj.differentiableAt (by simp)) (hψ.differentiableAt (by simp)),
    GaugeAnalysis.jacobian_congr_of_eventuallyEq h3]
  ext a b
  simp [jacobian]

/-- The bifold is oriented. -/
theorem isOriented : (h.atlas hπ).IsOriented := fun i j U ψ hl r hr => by
  have h1 := congrArg Matrix.det (h.jacobian_lift hπ hl hr).2
  rw [Matrix.det_mul] at h1
  exact pos_of_mul_pos_right (h1 ▸ h.det_pos i r (hl.2.1 hr)) (h.det_pos j _ (hl.2.2.1 hr)).le

/-- The metric with the Gram matrices `G` on the open set, in these coordinates. -/
def metric {G : Coord n → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ μ ν, ContDiffOn ℝ ∞ (fun y => G y μ ν) O) (hG' : ∀ y ∈ O, (G y).PosDef)
    (hπG : ∀ x ∈ O, ∀ y ∈ O, π x = π y → G x = G y) : BifoldMetric (h.atlas hπ) where
  gram i x := (jacobian (Φ i) x)ᵀ * G (Φ i x) * jacobian (Φ i) x
  contDiffOn_gram i μ ν := by
    have hJ (a b : Fin n) : ContDiffOn ℝ ∞ (fun q => jacobian (Φ i) q a b) (D i) :=
      contDiffOn_euclidean.1 (((h.contDiffOn i).fderiv_of_isOpen (h.isOpen i) (by simp)).clm_apply
        contDiffOn_const) a
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun a _ => (ContDiffOn.sum fun b _ =>
      (hJ b μ).mul ((hG b a).comp (h.contDiffOn i) (h.mapsTo i))).mul (hJ a ν)
  posDef_gram i x hx := by
    have hu : IsUnit (jacobian (Φ i) x) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (h.det_pos i x hx).ne'.isUnit
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hG' (Φ i x)
      (h.mapsTo i hx)).conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hu)
  gram_lift i j U ψ hl r hr := by
    obtain ⟨h1, h2⟩ := h.jacobian_lift hπ hl hr
    rw [← h2, hπG _ (h.mapsTo j (hl.2.2.1 hr)) _ (h.mapsTo i (hl.2.1 hr)) h1]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

end IsCoordinateSystem

end Supplements

end
