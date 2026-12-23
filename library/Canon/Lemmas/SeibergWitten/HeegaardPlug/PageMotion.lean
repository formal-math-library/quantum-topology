/-
Motions of the points of a holomorphic disc in the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageEquation
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageIntegral
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RightSide

/-!
# Motions in the pages

A motion of the tuples of a holomorphic disc moves the points of its surface in the pages. This is
a normal field of the surface, and the linearised equation of the surface at this field is the
linearised equation of the disc.

## Main definitions

* `SeibergWitten.HeegaardPlug.pageMotion`: the normal field at a point of the surface.
* `SeibergWitten.HeegaardPlug.IsPageSection`: normal sections of the surface in the pages.

## Main results

* `SeibergWitten.HeegaardPlug.exists_pageField_le`: a motion with support in the pages is a normal
  field of bounded norm.
* `SeibergWitten.HeegaardPlug.norm_mul_norm_sub_le`: the error of the linearised equation of the
  surface is at most the one of the linearised equation of the disc.
* `SeibergWitten.HeegaardPlug.curveIntegral_norm_sq_le`: norms of fields along the surface.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ComplexConjugate ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

/-- Vertical lines are null sets. -/
theorem volume_setOf_re_eq (a : ℝ) : volume {z : ℂ | z.re = a} = 0 :=
  ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).comp
      volume_preserving_equiv_real_prod.quasiMeasurePreserving).preimage_null (s := {a}) (by simp)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The derivative of a section along a map to the product. -/
theorem derivMap_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {σ : ℝ → M → ℍ[ℝ]}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => σ p.1 p.2)
    {f : E → ℝ × M} {y z : E} (hf : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓡 3)) f y) {w : ℍ[ℝ]}
    (hw : mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓡 3)) f y z = tangentVector e (f y) w) :
    derivMap e σ (f y) w = fderiv ℝ (fun y => σ (f y).1 (f y).2) y z := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × M => σ p.1 p.2) (f y) :=
    hσ.mdifferentiableAt (by simp)
  rw [derivMap_apply, pathDeriv_eq_mfderiv_apply h1, ← hw, ← mfderiv_eq_fderiv]
  exact (DFunLike.congr_fun (mfderiv_comp y h1 hf) z).symm

/-- The normal fields at a point of the disc in a page, for motions of the tuple. It is the only
point of the tuple in a disc of the chart `φ`. -/
def pageMotion (F : PlugField o ι a b c thin T L) (ε μ : ℝ) (σ : ℝ → M → ℍ[ℝ])
    (Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (ξ : StripSections g p)
    (φ : OpenPartialHomeomorph S ℂ) (c' : ℂ) (r : ℝ) (ζ : ℂ) : (Fin g → ℂ) →L[ℝ] ℍ[ℝ] :=
  (fderiv ℝ (fun y => σ (F.pageMap (narrowPoint ε μ (ζ, φ.symm y))).1
    (F.pageMap (narrowPoint ε μ (ζ, φ.symm y))).2)
    (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))).comp
      (pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)))

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S] [Nonempty S] in
/-- The pages are smooth in charts of the surface. -/
theorem mdifferentiableAt_page (F : PlugField o ι a b c thin T L) {ε μ : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x) {ζ : ℂ}
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {y : ℂ} (hy : y ∈ φ.target)
    (h0 : φ.symm y ≠ c.symm 0) :
    MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun y : ℂ × ℂ => F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))) (ζ, y) ∧
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun y : ℂ => F.pageMap (narrowPoint ε μ (ζ, φ.symm y))) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm y :=
    (contMDiffOn_symm_of_mem_maximalAtlas
      (mem_maximalAtlas_real hφ)).contMDiffAt
        (φ.open_target.mem_nhds hy)
  have h2 := (F.contMDiffAt_pageMap_narrowPoint hε (x := (ζ, φ.symm y)) ⟨hζ, h0⟩ hF)
  refine ⟨?_, ?_⟩
  · refine (h2.comp (ζ, y) (f := fun y : ℂ × ℂ => (y.1, φ.symm y.2)) ?_).mdifferentiableAt (by simp)
    exact contDiff_fst.contMDiff.contMDiffAt.prodMk
      (h1.comp (ζ, y) (f := Prod.snd) contDiff_snd.contMDiff.contMDiffAt)
  · exact (h2.comp y (f := fun y : ℂ => (ζ, φ.symm y))
      (contMDiffAt_const.prodMk h1)).mdifferentiableAt (by simp)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S] [Nonempty S] in
/-- A motion of a point of the disc, in a chart. -/
theorem derivMap_eq_pageMotion_chart (F : PlugField o ι a b c thin T L) {ε μ : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {σ : ℝ → M → ℍ[ℝ]}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => σ p.1 p.2) {ζ : ℂ}
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ}
    (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) {X : Fin g → ℂ} {w : ℍ[ℝ]} :
    let s : ℂ := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
    let v : ℂ := pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X
    let G (y : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))
    φ.symm s ≠ c.symm 0 →
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s) ((0 : ℂ), v) = tangentVector e (G (ζ, s)) w ∨
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => G (ζ, y)) s v = tangentVector e (G (ζ, s)) w →
      derivMap e σ (G (ζ, s)) w = pageMotion F ε μ σ Φ u ξ φ c' r ζ X := by
  intro s v G h0 hw
  obtain ⟨t', h1, h2, h3, h4⟩ := exists_points_eq_cons_coordinate hq rfl
  have h5 : s ∈ φ.target := by
    rw [show s = φ (φ.symm s) from (congrArg (c' + ·) (coordinate_eq h1 h2 h3 h4)).trans
      (add_sub_cancel _ _)]
    exact φ.map_source h2
  obtain ⟨h6, h7⟩ := mdifferentiableAt_page F hε hF hζ hφ h5 h0
  obtain hw | hw := hw
  · rw [derivMap_eq_fderiv hσ h6 hw, pageMotion, ContinuousLinearMap.comp_apply]
    have h8 : DifferentiableAt ℝ (fun y => σ (G y).1 (G y).2) (ζ, s) :=
      mdifferentiableAt_iff_differentiableAt.1 ((hσ.mdifferentiableAt (by simp)).comp _ h6)
    exact DFunLike.congr_fun (h8.hasFDerivAt.comp s (hasFDerivAt_prodMk_right ζ s)).fderiv.symm v
  · exact derivMap_eq_fderiv hσ h7 hw

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S] in
/-- Near a point of a disc in a page. -/
theorem eventually_page (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x) {μ : ℝ} (hμ : 0 < μ) {ζ : ℂ}
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ} (hc : closedBall c' r ⊆ φ.target)
    (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) {Ω : Set (ℝ × M)} (hΩ : IsOpen Ω) :
    let s (ζ : ℂ) : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
    let p (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, s ζ))
    s ζ ≠ c.symm 0 → p ζ ∈ Ω → ContinuousAt p ζ ∧ ∀ᶠ ζ' in 𝓝 ζ,
      ε - μ + (1 - 2 * ε + 2 * μ) * ζ'.re ∈ Ioo ε (1 - ε) ∧
      stripForm u (ζ'.re, ζ'.im) ∈ onePoint φ c' r g ∧ s ζ' ∈ points (stripForm u (ζ'.re, ζ'.im)) ∧
      s ζ' ≠ c.symm 0 ∧ p ζ' ∈ Ω := by
  intro s p h0 hp
  have h1 : ζ.re ∈ Ioo (0 : ℝ) 1 := by
    have := hε.2
    constructor <;> nlinarith [hζ.1, hζ.2]
  have h2 : ContinuousAt (fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) ζ :=
    ((StripDisc.continuousOn_stripForm u).continuousAt (mem_of_superset
      (isOpen_openStrip.mem_nhds (show (ζ.re, ζ.im) ∈ openStrip from ⟨h1, mem_univ _⟩))
        openStrip_subset_strip)).comp (f := fun ζ : ℂ => (ζ.re, ζ.im)) (by fun_prop)
  have h3 := h2.eventually ((isOpen_onePoint hc).mem_nhds hq)
  have h4 : ContinuousAt s ζ := by
    obtain ⟨t, h5, h6, h7, h8⟩ := exists_points_eq_cons_coordinate hq rfl
    have h9 : ContinuousAt (coordinate φ c' r) (stripForm u (ζ.re, ζ.im)) :=
      ((contMDiffOn_coordinate hφ hc).contMDiffAt ((isOpen_onePoint hc).mem_nhds hq)).continuousAt
    refine (φ.continuousAt_symm ?_).comp (continuousAt_const.add
      (h9.comp (f := fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) h2))
    rw [coordinate_eq h5 h6 h7 h8, add_sub_cancel]
    exact φ.map_source h6
  have h5 : ContinuousAt p ζ := (F.contMDiffAt_pageMap_narrowPoint hε (x := (ζ, s ζ)) ⟨hζ, h0⟩
    hF).continuousAt.comp (f := fun ζ => (ζ, s ζ)) (continuousAt_id.prodMk h4)
  have h6 : ContinuousAt (fun ζ : ℂ => ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re) ζ := by fun_prop
  refine ⟨h5, ?_⟩
  filter_upwards [h3, h6.eventually (isOpen_Ioo.mem_nhds hζ), h4.eventually_ne h0,
    h5.eventually (hΩ.mem_nhds hp)] with ζ' k1 k2 k3 k4
  obtain ⟨t, h7, -⟩ := exists_points_eq_cons_coordinate k1 rfl
  exact ⟨k2, k1, h7 ▸ Multiset.mem_cons_self _ _, k3, k4⟩

/-- In the pages the section `σ` is zero on the surface of the disc, and the fields and the frame
are those of `F`. -/
def IsPageSection (F : PlugField o ι a b c thin T L) (ε μ : ℝ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
    (e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y) (v : ℝ → M → Fin 3 → ℝ) (Ω : Set (ℝ × M))
    (σ : ℝ → M → ℍ[ℝ]) : Prop :=
  ∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
    ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), s ≠ c.symm 0 →
      let p := F.pageMap (narrowPoint ε μ (ζ, s))
      p ∈ interior Ω → σ p.1 p.2 = 0 ∧
        ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2

/-- In the pages motions of the tuples move the points of the surface with bounded speed, and its
tangent vectors over the real direction are not zero. -/
theorem exists_norm_pageMotion_le (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ) :
    ∃ K : ℝ, ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
      {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
      {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, μ ∈ Ioc 0 (ε / 2) →
      IsCurveSetting he τ v Ω σ P B d foot R' → IsPageSection F ε μ u e v Ω σ → ∀ {ζ : ℂ},
      ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
      ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
      let s (ζ : ℂ) : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
      let p (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, s ζ))
      s ζ ≠ c.symm 0 → p ζ ∈ interior Ω →
      (∀ X : Fin g → ℂ, ‖pageMotion F ε μ σ Φ u ξ φ c' r ζ X‖ ≤ K * ‖X‖) ∧ ∃ h : ℍ[ℝ], h ≠ 0 ∧
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector e (p ζ) h ∧
          derivMap e σ (p ζ) h = 0 := by
  obtain ⟨K, hK⟩ := F.exists_uprightChart hε hF ha hb hu h hhol hξ hca hz
  have hF' (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) := (hF x hx hx').1
  refine ⟨K, ?_⟩
  intro μ e he v τ Ω σ P B d foot R' hμ hS hσ ζ hζ φ hφ c' r hc hq s p h0 hp
  have hev := (eventually_page F hε hF' hμ.1 hζ hφ hc hq isOpen_interior h0 hp).2
  obtain ⟨r', hr', hQ⟩ := nhds_basis_closedBall.mem_iff.1 hev
  obtain ⟨K', hK'⟩ := hK φ hφ c' r hc ({μ} ×ˢ closedBall ζ r')
    (isCompact_singleton.prod (isCompact_closedBall ζ r')) fun y hy => by
      obtain ⟨h1, h2, -, h3, -⟩ := hQ hy.2
      obtain rfl : y.1 = μ := hy.1
      exact ⟨Ioc_subset_Icc_self hμ, h1, h2, h3⟩
  obtain ⟨k, k', hk, h1⟩ := hK' hμ.1 hS fun ζ' hζ' => by
    obtain ⟨h2, -, h3, h4, h5⟩ := hQ hζ'.2
    exact ⟨h5, hσ ζ' h2 _ h3 h4 h5⟩
  have hζQ : ζ ∈ interior {ζ' | (μ, ζ') ∈ {μ} ×ˢ closedBall ζ r'} := mem_interior_iff_mem_nhds.2
    (mem_of_superset (closedBall_mem_nhds ζ hr') fun x hx => ⟨rfl, hx⟩)
  obtain ⟨h, h2, -, h3, h4, h5⟩ := h1 ζ hζQ
  have h6 : h ≠ 0 := fun h0 => by norm_num [h0] at h2
  have h7 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector e (p ζ) h := by
    simpa using h3 1
  refine ⟨fun X => ?_, h, h6, h7, ?_⟩
  · obtain ⟨w, hw⟩ := surjective_tangentVector (he := he) (p := p ζ)
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun y : ℂ × ℂ => F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2)))
          (ζ, c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
            ((0 : ℂ), pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X))
    rw [← derivMap_eq_pageMotion_chart F hε hF' hS.isNormalSection.contMDiff hζ hφ hq h0
      (.inl hw.symm), ← (h4 _).2 w hw.symm]
    exact h5 X
  · have h8 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ := by
      by_contra h8
      rw [mfderiv_zero_of_not_mdifferentiableAt h8] at h7
      exact tangentVector_ne_zero he h6 h7.symm
    have h9 : (fun ζ => σ (p ζ).1 (p ζ).2) =ᶠ[𝓝 ζ] fun _ => 0 :=
      hev.mono fun ζ' ⟨k1, _, k2, k3, k4⟩ => (hσ ζ' k1 _ k2 k3 k4).1
    rw [derivMap_eq_fderiv hS.isNormalSection.contMDiff h8 h7, h9.fderiv_eq, fderiv_const_apply,
      zero_apply]

/-- **Fields along the surface** of a disc that are bounded in the pages by a function on the strip
with compact support have bounded norm. -/
theorem exists_curveIntegral_norm_sq_le (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    {E : Type*} [NormedAddCommGroup E] {X : ℝ × ℝ → E} (hX : Continuous X)
    (hXc : HasCompactSupport X) {A' : Set ℂ} {μ₂ : ℝ} (hμ₂ : ∀ μ ∈ Icc 0 μ₂, μ ∈ Icc 0 (ε / 2) ∧
      ∀ ζ ∈ A', ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε))
    (hA' : ∀ ζ ∈ A', ζ ∈ verticalStrip 0 1 ∧ (points (stripForm u (ζ.re, ζ.im))).Nodup ∧
      c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im)))
    (hXA : {ζ : ℂ | (ζ.re, ζ.im) ∈ tsupport X} ⊆ interior A') (K₀ : ℝ) :
    ∃ C : ℝ, ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
      {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
      {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, μ ∈ Ioc 0 μ₂ →
      IsCurveSetting he τ v Ω σ P B d foot R' → IsPageSection F ε μ u e v Ω σ →
      (∀ ζ ∈ A', ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
        F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω) →
      ∀ {η : ℝ → M → ℍ[ℝ]}, IsTestField univ η →
        (∀ t y, σ t y = 0 → (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X →
          ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε μ (ζ, s)) ≠ (t, y)) →
            η t y = 0) →
        (∀ ζ ∈ A', ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ),
          closedBall c' r ⊆ φ.target → stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
          let s : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
          let p := F.pageMap (narrowPoint ε μ (ζ, s))
          s ≠ c.symm 0 → p ∈ interior Ω → ‖η p.1 p.2‖ ≤ K₀ * ‖X (ζ.re, ζ.im)‖) →
        curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤ C ^ 2 := by
  have hA : IsCompact {ζ : ℂ | (ζ.re, ζ.im) ∈ tsupport X} :=
    equivRealProdCLM.toHomeomorph.isClosedEmbedding.isCompact_preimage hXc.isCompact
  obtain ⟨K', hK'⟩ := F.exists_curveIntegral_le hε hF ha hb hu h hhol hξ hca hz isCompact_Icc hA hXA
    hμ₂ hA'
  set I := ∫ ζ in verticalStrip 0 1, (K₀ * K' * ‖X (ζ.re, ζ.im)‖) ^ 2 with hI
  refine ⟨1 + g * I, ?_⟩
  intro μ e he v τ Ω σ P B d foot R' hμ hS hσ hΩ η h1 h5 h8
  have hA₂ (ζ : ℂ) (hζ : ζ ∈ A') := (hμ₂ μ ⟨hμ.1.le, hμ.2⟩).2 ζ hζ
  have h9 : HasCompactSupport fun ζ : ℂ => (K₀ * K' * ‖X (ζ.re, ζ.im)‖) ^ 2 :=
    (hXc.comp_isClosedEmbedding equivRealProdCLM.toHomeomorph.isClosedEmbedding).comp_left
      (g := fun v : E => (K₀ * K' * ‖v‖) ^ 2) (by simp)
  have h10 : Continuous fun ζ : ℂ => (K₀ * K' * ‖X (ζ.re, ζ.im)‖) ^ 2 := by fun_prop
  have h11 := hK' (μ := μ) ⟨hμ.1.le, hμ.2⟩ hμ.1 hS (fun ζ hζ s hs => ⟨hΩ ζ hζ s hs, hσ ζ (hA₂ ζ hζ)
    s hs (fun h => (hA' ζ hζ).2.2 (h ▸ hs)) (hΩ ζ hζ s hs)⟩) (J := Empty) (U := fun j => j.elim)
    (K := fun j => j.elim) (F' := fun j => j.elim) (h := fun j => j.elim) (h' := fun j => j.elim)
    (φ₀ := fun t y => ‖η t y‖ ^ 2) (fun j => j.elim) (fun t y => sq_nonneg _)
    (h1.1.continuous.norm.pow 2) (fun t y h0 hy => .inr ?_) (fun ζ => sq_nonneg _)
    (h10.integrable_of_hasCompactSupport h9).integrableOn ?_
  · rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← hI] at h11
    have : 0 ≤ g * I := mul_nonneg g.cast_nonneg (integral_nonneg fun ζ => sq_nonneg _)
    nlinarith
  · by_contra h
    push Not at h
    exact hy (by simp [h5 t y h0 h])
  · intro ζ hζ φ hφ c' r hc hq p h hh hp
    have hζA := interior_subset (hXA hζ)
    obtain ⟨t, k1, -⟩ := exists_points_eq_cons_coordinate hq rfl
    have k2 := k1 ▸ Multiset.mem_cons_self _ t
    have k5 := h8 ζ hζA φ hφ c' r hc hq (fun h => (hA' ζ hζA).2.2 (h ▸ k2)) (hΩ ζ hζA _ k2)
    rw [← mul_pow, mul_right_comm]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul k5 hh (norm_nonneg _) ((norm_nonneg _).trans k5)) 2

/-- **Fields in the pages** for a motion of the tuples, with a bound. -/
theorem exists_pageField_le (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    {X : ℝ × ℝ → Fin g → ℂ} (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) {A' : Set ℂ} {μ₂ : ℝ}
    (hμ₂ : ∀ μ ∈ Icc 0 μ₂, μ ∈ Icc 0 (ε / 2) ∧ ∀ ζ ∈ A',
      ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε))
    (hA' : ∀ ζ ∈ A', ζ ∈ verticalStrip 0 1 ∧ (points (stripForm u (ζ.re, ζ.im))).Nodup ∧
      c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im)))
    (hXA : {ζ : ℂ | (ζ.re, ζ.im) ∈ tsupport X} ⊆ interior A') :
    ∃ C : ℝ, ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
      {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
      {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, μ ∈ Ioc 0 μ₂ →
      IsCurveSetting he τ v Ω σ P B d foot R' → IsPageSection F ε μ u e v Ω σ →
      (∀ ζ ∈ A', ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
        F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω) →
      ∃ η w : ℝ → M → ℍ[ℝ], IsTestField univ η ∧ IsTestField univ w ∧
        (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he τ y)) ∧
        (∀ t y, σ t y = 0 → w t y = curveOperator he τ P B σ (normalField he τ v σ d foot η) t y) ∧
        (∀ t y, σ t y = 0 → (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X →
          ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε μ (ζ, s)) ≠ (t, y)) →
            η t y = 0 ∧ w t y = 0) ∧
        (∀ Ω' : Set (ℝ × M), (∀ p : ℝ × M, ‖σ p.1 p.2‖ < d → (∃ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X ∧
          ∃ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε μ (ζ, s)) = foot p) →
            p ∈ Ω') → IsTestField Ω' (spread σ d foot η)) ∧
        curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤ C ^ 2 ∧
        ∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
          ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
          stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
          let s : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
          let p := F.pageMap (narrowPoint ε μ (ζ, s))
          s ≠ c.symm 0 → p ∈ interior Ω →
            η p.1 p.2 = pageMotion F ε μ σ Φ u ξ φ c' r ζ (X (ζ.re, ζ.im)) := by
  have hF' (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) := (hF x hx hx').1
  obtain ⟨K₀, hK₀⟩ := exists_norm_pageMotion_le F hε hF ha hb hu h hhol hξ hca hz
  obtain ⟨C, hC⟩ := exists_curveIntegral_norm_sq_le F hε hF ha hb hu h hhol hξ hca hz hX.continuous
    hXc hμ₂ hA' hXA K₀
  refine ⟨C, ?_⟩
  intro μ e he v τ Ω σ P B d foot R' hμ hS hσ hΩ
  have hμ' : μ ∈ Ioc 0 (ε / 2) := ⟨hμ.1, (hμ₂ μ ⟨hμ.1.le, hμ.2⟩).1.2⟩
  have hA₂ (ζ : ℂ) (hζ : ζ ∈ A') := (hμ₂ μ ⟨hμ.1.le, hμ.2⟩).2 ζ hζ
  have hXA' (ζ : ℂ) (hζ : (ζ.re, ζ.im) ∈ tsupport X) : ζ ∈ A' := interior_subset (hXA hζ)
  obtain ⟨η, w, h1, h2, h3, h4, h5, h6, h7⟩ := F.exists_pageField hε hF ha hb hu h hhol hξ hca hz
    hμ' hS hσ hX hXc fun ζ hζ => ⟨hA₂ ζ (hXA' ζ hζ), (hA' ζ (hXA' ζ hζ)).2.1, fun s hs =>
      ⟨fun h => (hA' ζ (hXA' ζ hζ)).2.2 (h ▸ hs), hΩ ζ (hXA' ζ hζ) s hs⟩⟩
  have h8 (ζ : ℂ) (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε))
      (φ : OpenPartialHomeomorph S ℂ) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (c' : ℂ) (r : ℝ)
      (hc : closedBall c' r ⊆ φ.target) (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) :
      let s : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
      let p := F.pageMap (narrowPoint ε μ (ζ, s))
      s ≠ c.symm 0 → p ∈ interior Ω →
        η p.1 p.2 = pageMotion F ε μ σ Φ u ξ φ c' r ζ (X (ζ.re, ζ.im)) := by
    intro s p h0 hp
    obtain ⟨w, hw⟩ := surjective_tangentVector (he := he) (p := p)
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => F.pageMap (narrowPoint ε μ (ζ, φ.symm y)))
        (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
          (pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (X (ζ.re, ζ.im))))
    exact (h7 ζ hζ φ hφ c' r hc hq h0 hp w hw.symm).trans (derivMap_eq_pageMotion_chart F hε hF'
      hS.isNormalSection.contMDiff hζ hφ hq h0 (.inr hw.symm))
  exact ⟨η, w, h1, h2, h3, h4, h5, h6, hC hμ hS hσ hΩ h1 (fun t y h0 hy => (h5 t y h0 hy).1)
    fun ζ hζ φ hφ c' r hc hq h0 hp => (congrArg norm (h8 ζ (hA₂ ζ hζ) φ hφ c' r hc hq h0
      hp)).trans_le ((hK₀ hμ' hS hσ (hA₂ ζ hζ) φ hφ c' r hc hq h0 hp).1 _), h8⟩

/-- **The equation in the pages**, up to an error. -/
theorem norm_mul_norm_sub_le (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 (ε / 2)) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he τ v Ω σ P B d foot R') (hσ : IsPageSection F ε μ u e v Ω σ) {ζ : ℂ}
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ} (hc : closedBall c' r ⊆ φ.target)
    (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) {X Y : ℝ × ℝ → Fin g → ℂ}
    (hX : ContDiff ℝ ∞ X) {η w w' : ℝ → M → ℍ[ℝ]} (hη : IsTestField univ η)
    (hηs : IsTestField univ (spread σ d foot η))
    (hηv : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he τ y))
    (hw : ∀ t y, σ t y = 0 → w t y = curveOperator he τ P B σ (normalField he τ v σ d foot η) t y)
    {K₀ : ℝ} (hK₀ : ∀ X, ‖pageMotion F ε μ σ Φ u ξ φ c' r ζ X‖ ≤ K₀ * ‖X‖) :
    let s (ζ : ℂ) : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
    let p (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, s ζ))
    s ζ ≠ c.symm 0 → p ζ ∈ interior Ω →
    (∀ᶠ ζ' in 𝓝 ζ,
      η (p ζ').1 (p ζ').2 = pageMotion F ε μ σ Φ u ξ φ c' r ζ' (X (ζ'.re, ζ'.im))) →
    ∀ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector e (p ζ) h →
      h * w' (p ζ).1 (p ζ).2 = pageMotion F ε μ σ Φ u ξ φ c' r ζ (Y (ζ.re, ζ.im)) →
      ‖w (p ζ).1 (p ζ).2 - w' (p ζ).1 (p ζ).2‖ * ‖h‖ ≤
        K₀ * ‖linearExpr Φ (complexStructurePath _) (CR.rep ξ) X (ζ.re, ζ.im) -
          Y (ζ.re, ζ.im)‖ := by
  intro s p h0 hp hηp h' hh' hw'
  have hF' (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) := (hF x hx hx').1
  have hσ1 := hS.isNormalSection.contMDiff
  obtain ⟨-, h1⟩ := eventually_page F hε hF' hμ.1 hζ hφ hc hq isOpen_interior h0 hp
  have h2 := h1.mono fun ζ' hζ' => hσ ζ' hζ'.1 _ hζ'.2.2.1 hζ'.2.2.2.1 hζ'.2.2.2.2
  obtain ⟨w₁, hw₁⟩ := surjective_tangentVector (he := he) (p := p ζ)
    (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun y : ℂ × ℂ => F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2)))
        (ζ, c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
          ((0 : ℂ), pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))
            (linearExpr Φ (complexStructurePath _) (CR.rep ξ) X (ζ.re, ζ.im))))
  have h3 := F.mul_curveOperator_eq hε hF ha hb hu h hhol hξ hca hz hμ hS hζ hφ hc hq hX hη hηs hηv
    h0 hp (h2.mono fun ζ' hζ' => hζ'.1) h2.self_of_nhds.2 ?_ h' w₁ hh' hw₁.symm
  · rw [← hw _ _ h2.self_of_nhds.1, derivMap_eq_pageMotion_chart F hε hF' hσ1 hζ hφ hq h0
      (.inl hw₁.symm)] at h3
    rw [mul_comm, ← norm_mul, mul_sub, h3, hw', ← map_sub]
    exact hK₀ _
  · filter_upwards [h1, hηp] with ζ' k1 k2 w₂ hw₂
    exact k2.trans (derivMap_eq_pageMotion_chart F hε hF' hσ1 k1.1 hφ k1.2.1 k1.2.2.2.1
      (.inl hw₂)).symm

/-- **The norm of a field along the surface** of a disc that is bounded in the pages by a function
on the strip. The surface has other parts, too. -/
theorem curveIntegral_norm_sq_le (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 (ε / 2)) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he τ v Ω σ P B d foot R') (hσ : IsPageSection F ε μ u e v Ω σ)
    -- the pages
    {E S₀ : Set ℂ} (hS₀ : IsCompact S₀) (hSE : S₀ ⊆ interior E)
    (hE : ∀ ζ ∈ E, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
        s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω)
    {x₁ : ℝ} (hx₁ : μ / (1 - 2 * ε + 2 * μ) < x₁) {w : ℝ → M → ℍ[ℝ]} (hw : IsTestField univ w)
    {f : ℂ → ℝ} (hf : IntegrableOn (fun ζ => f ζ ^ 2) (verticalStrip 0 1))
    (hwf : ∀ ζ ∈ interior E, ζ.re ∈ Ioo x₁ (1 - x₁) → ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
      let p (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ
        (ζ, φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))))
      ∀ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector e (p ζ) h →
        ‖w (p ζ).1 (p ζ).2‖ * ‖h‖ ≤ f ζ)
    -- the other parts
    {J : Type} [Fintype J] {U K : J → Set ℂ} {F' : J → ℂ → ℝ × M} {h' h'' : J → ℂ → ℍ[ℝ]}
    (hJ : ∀ j, IsOpen (U j) ∧ IsCompact (K j) ∧ K j ⊆ U j ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (F' j) (U j) ∧ InjOn (F' j) (U j) ∧
      ∀ z ∈ U j, F' j z ∈ interior Ω ∧ σ (F' j z).1 (F' j z).2 = 0 ∧
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F' j) z (1 : ℂ) = tangentVector e (F' j z) (h' j z) ∧
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F' j) z I = tangentVector e (F' j z) (h'' j z) ∧
        LinearIndependent ℝ ![h' j z, h'' j z])
    (hcov : ∀ t y, σ t y = 0 → w t y ≠ 0 → (∃ j, (t, y) ∈ F' j '' K j) ∨
      ∃ ζ ∈ S₀, ζ.re ∈ Icc x₁ (1 - x₁) ∧ ∃ s ∈ points (stripForm u (ζ.re, ζ.im)),
        F.pageMap (narrowPoint ε μ (ζ, s)) = (t, y)) :
    curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤ g * (∫ ζ in verticalStrip 0 1, f ζ ^ 2) +
      ∑ j, ∫ z in K j, ‖w (F' j z).1 (F' j z).2‖ ^ 2 *
        √(‖h' j z‖ ^ 2 * ‖h'' j z‖ ^ 2 - ⟪h' j z, h'' j z⟫ ^ 2) := by
  have hc₁ : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
  have hμ₁ : 0 < μ / (1 - 2 * ε + 2 * μ) := div_pos hμ.1 hc₁
  have hμc : (1 - 2 * ε + 2 * μ) * (μ / (1 - 2 * ε + 2 * μ)) = μ := mul_div_cancel₀ _ hc₁.ne'
  have hn (ζ : ℂ) (hζ : ζ.re ∈ Ioo (μ / (1 - 2 * ε + 2 * μ)) (1 - μ / (1 - 2 * ε + 2 * μ))) :
      ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) := by
    constructor <;> nlinarith [hζ.1, hζ.2]
  have h01 (ζ : ℂ) (hζ : ζ.re ∈ Ioo (μ / (1 - 2 * ε + 2 * μ)) (1 - μ / (1 - 2 * ε + 2 * μ))) :
      ζ.re ∈ Ioo (0 : ℝ) 1 := ⟨hμ₁.trans hζ.1, by linarith [hζ.2]⟩
  have hx (ζ : ℂ) (hζ : ζ.re ∈ Icc x₁ (1 - x₁)) :
      ζ.re ∈ Ioo (μ / (1 - 2 * ε + 2 * μ)) (1 - μ / (1 - 2 * ε + 2 * μ)) :=
    ⟨hx₁.trans_le hζ.1, by linarith [hζ.2]⟩
  obtain ⟨K', hK'⟩ := F.exists_curveIntegral_le hε hF ha hb hu h hhol hξ hca hz (D := {μ})
    (A := S₀ ∩ {ζ | ζ.re ∈ Icc x₁ (1 - x₁)})
    (A' := E ∩ {ζ | ζ.re ∈ Ioo (μ / (1 - 2 * ε + 2 * μ)) (1 - μ / (1 - 2 * ε + 2 * μ))})
    isCompact_singleton (hS₀.inter_right (isClosed_Icc.preimage continuous_re))
    (fun ζ hζ => mem_interior_iff_mem_nhds.2 (inter_mem (mem_interior_iff_mem_nhds.1 (hSE hζ.1))
      ((isOpen_Ioo.preimage continuous_re).mem_nhds (hx ζ hζ.2))))
    (by
      rintro _ rfl
      exact ⟨Ioc_subset_Icc_self hμ, fun ζ hζ => hn ζ hζ.2⟩)
    (fun ζ hζ => ⟨h01 ζ hζ.2, (hE ζ hζ.1 (hn ζ hζ.2)).1, fun h =>
      ((hE ζ hζ.1 (hn ζ hζ.2)).2 _ h).1 rfl⟩)
  obtain ⟨C, hC⟩ := hw.2.1.exists_bound_of_continuous hw.1.continuous
  -- the two lines
  set D : Set ℂ := {ζ | ζ.re = x₁} ∪ {ζ | ζ.re = 1 - x₁} with hD
  have hD0 : volume D = 0 := measure_union_null (volume_setOf_re_eq _) (volume_setOf_re_eq _)
  have hfD : (fun ζ => f ζ ^ 2) =ᵐ[volume.restrict (verticalStrip 0 1)]
      (fun ζ => f ζ ^ 2) + D.indicator fun _ => C ^ 2 * K' ^ 2 := by
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hD0)] with ζ hζ
    simp [hζ]
  rw [integral_congr_ae hfD]
  refine hK' (μ := μ) rfl hμ.1 hS (fun ζ hζ s' hs' => ?_) hJ (fun t y => sq_nonneg _)
    (hw.1.continuous.norm.pow 2) (fun t y h0 hy => ?_) (fun ζ => ?_) (hf.congr hfD) ?_
  · obtain ⟨h1, h2⟩ := (hE ζ hζ.1 (hn ζ hζ.2)).2 _ hs'
    exact ⟨h2, hσ ζ (hn ζ hζ.2) _ hs' h1 h2⟩
  · obtain h1 | ⟨ζ, h1, h2, h3⟩ := hcov t y h0 fun h => hy (by simp [h])
    · exact .inl h1
    · exact .inr ⟨ζ, ⟨h1, h2⟩, h3⟩
  · exact add_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => by positivity) ζ)
  · intro ζ hζ φ hφ c' r hc hq p h₁ hh₁ hp
    rw [Pi.add_apply, ← mul_pow]
    by_cases hζD : ζ ∈ D
    · rw [indicator_of_mem hζD, ← mul_pow]
      have h1 := mul_le_mul (hC (p ζ)) hh₁ (norm_nonneg _) ((norm_nonneg _).trans (hC (p ζ)))
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans (le_add_of_nonneg_left (sq_nonneg _))
    · rw [indicator_of_notMem hζD, add_zero]
      rw [hD, mem_union, not_or] at hζD
      exact pow_le_pow_left₀ (by positivity) (hwf ζ (hSE hζ.1) ⟨hζ.2.1.lt_of_ne' hζD.1,
        hζ.2.2.lt_of_ne hζD.2⟩ φ hφ c' r hc hq h₁ hp) 2

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S] in
/-- **A right side** in coordinates of a sheet comes from a field along the disc. -/
theorem exists_rightSide_pageMotion (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) {N₀ : Set (ℂ × ℂ)} {G₀ : ℂ × ℂ → ℂ × S}
    {J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hG : IsSheetChart (fun ζ => stripForm u (ζ.re, ζ.im)) N₀ G₀ J₀) {f : ℂ → ℂ}
    (hf : IsPlaneTest {z | (z, 0) ∈ N₀} f)
    (hfG : ∀ z ∈ tsupport f, (G₀ (z, 0)).1 ∈ verticalStrip 0 1 ∧
      (points (stripForm u ((G₀ (z, 0)).1.re, (G₀ (z, 0)).1.im))).Nodup) :
    ∃ Y : ℝ × ℝ → Fin g → ℂ, Continuous Y ∧ HasCompactSupport Y ∧
      ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
        {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
        {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {s : ℝ → M → ℍ[ℝ]},
        μ ∈ Ioc 0 (ε / 2) → IsCurveSetting he τ v Ω σ P B d foot R' →
        IsPageSection F ε μ u e v Ω σ →
        let G₁ (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (G₀ x))
        (∀ t y, σ t y = 0 → s t y ≠ 0 → ∃ z ∈ tsupport f, G₁ (z, 0) = (t, y)) →
        (∀ z ∈ tsupport f, ∀ h h' : ℍ[ℝ],
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z => G₁ (z, 0)) z (1 : ℂ) =
            tangentVector e (G₁ (z, 0)) h →
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (z, 0) ((0 : ℂ), f z) =
            tangentVector e (G₁ (z, 0)) h' →
          h * s (G₁ (z, 0)).1 (G₁ (z, 0)).2 =
            imQ (v (G₁ (z, 0)).1 (G₁ (z, 0)).2) * derivMap e σ (G₁ (z, 0)) h') →
        (∀ z ∈ tsupport f, ε - μ + (1 - 2 * ε + 2 * μ) * (G₀ (z, 0)).1.re ∈ Ioo ε (1 - ε) ∧
          (G₀ (z, 0)).2 ≠ c.symm 0) →
        ∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
        ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
        stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
        let s' (ζ : ℂ) : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
        let p (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, s' ζ))
        s' ζ ≠ c.symm 0 → p ζ ∈ interior Ω → ∀ h : ℍ[ℝ],
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector e (p ζ) h →
          h * s (p ζ).1 (p ζ).2 = pageMotion F ε μ σ Φ u ξ φ c' r ζ (Y (ζ.re, ζ.im)) := by
  have hF' (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) := (hF x hx hx').1
  obtain ⟨Y, hY, hYc, hYs⟩ := hG.exists_rightSide F hε hF h hsm hhol hξ hf hfG
  refine ⟨Y, hY, hYc, ?_⟩
  intro μ e he v τ Ω σ P B d foot R' s hμ hS hσ G₁ hs hs' hfζ ζ hζ φ hφ c' r hc hq s' p h0 hp h' hh'
  have h1 := (eventually_page F hε hF' hμ.1 hζ hφ hc hq isOpen_interior h0 hp).2.mono
    fun ζ' hζ' => hσ ζ' hζ'.1 _ hζ'.2.2.1 hζ'.2.2.2.1 hζ'.2.2.2.2
  obtain ⟨w, hw⟩ := surjective_tangentVector (he := he) (p := p ζ)
    (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun y : ℂ × ℂ => F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2)))
        (ζ, c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
          ((0 : ℂ), pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (Y (ζ.re, ζ.im))))
  exact (hYs hμ hS hs hs' hfζ ζ hζ φ hφ c' r hc hq h0 hp (h1.mono fun _ h => h.1) h1.self_of_nhds.2
    h' w hh' hw.symm).trans (derivMap_eq_pageMotion_chart F hε hF' hS.isNormalSection.contMDiff hζ
      hφ hq h0 (.inl hw.symm))

end SeibergWitten.HeegaardPlug
