import Canon.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The interval as a manifold with corners, and curves on it

The interval `[0, 1]` with the two charts `t ↦ t` and `t ↦ 1 - t` of Mathlib, read in the
quadrant `[0, ∞)` instead of the half-space of dimension one: a compact smooth manifold with
corners of dimension one, whose corners are the two ends.

## Main definitions

* `Manifold.QuadrantArc`: the interval, as a type of its own so that it can carry the charts in
  the quadrant.
* `Manifold.QuadrantArc.curve g`: the curve `t ↦ g t`, `0 ≤ t ≤ 1`, as a map of the arc.
* `Manifold.QuadrantArc.segment a e`: the straight segment `t ↦ a + t e`.

## Main statements

* `Manifold.QuadrantArc.contMDiff_of_halfSpace`, `Manifold.QuadrantArc.mfderiv_eq_halfSpace`:
  smoothness and differentials are those of the half-space charts.
* `Manifold.QuadrantArc.card_filter_chart_eq`: a chart of the atlas has one vanishing coordinate
  at the two ends and none elsewhere.
* `Manifold.QuadrantArc.exists_mfderiv_curve`: the differential of a curve is the velocity, up to
  an isomorphism of the tangent line of the arc with `ℝ`.
* `Manifold.QuadrantArc.normalSpace_curve`: the normal space of a curve is the orthogonal
  complement of its velocity.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The closed half-line, as the half-space of dimension one and as the quadrant of dimension
one. -/
def halfSpaceHomeomorphQuadrant : EuclideanHalfSpace 1 ≃ₜ EuclideanQuadrant 1 where
  toFun x := ⟨x.1, fun i => by rw [Subsingleton.elim i 0]; exact x.2⟩
  invFun x := ⟨x.1, x.2 0⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The interval `[0, 1]` as a compact manifold with corners of dimension one: its two charts
`t ↦ t` on `[0, 1)` and `t ↦ 1 - t` on `(0, 1]` take their values in the quadrant `[0, ∞)`. -/
def QuadrantArc : Type := Icc (0 : ℝ) 1

namespace QuadrantArc

instance : TopologicalSpace QuadrantArc := inferInstanceAs (TopologicalSpace (Icc (0 : ℝ) 1))

instance : CompactSpace QuadrantArc := inferInstanceAs (CompactSpace (Icc (0 : ℝ) 1))

instance : T2Space QuadrantArc := inferInstanceAs (T2Space (Icc (0 : ℝ) 1))

instance : ConnectedSpace QuadrantArc := inferInstanceAs (ConnectedSpace unitInterval)

/-- A point of the arc, as a point of the interval `[0, 1]`. -/
def toIcc (p : QuadrantArc) : Icc (0 : ℝ) 1 := p

/-- A point of the interval `[0, 1]`, as a point of the arc. -/
def ofIcc (t : Icc (0 : ℝ) 1) : QuadrantArc := t

/-- A chart of `[0, 1]` in the half-space, read in the quadrant. -/
def quadrantChart (e : OpenPartialHomeomorph (Icc (0 : ℝ) 1) (EuclideanHalfSpace 1)) :
    OpenPartialHomeomorph QuadrantArc (EuclideanQuadrant 1) :=
  e.trans halfSpaceHomeomorphQuadrant.toOpenPartialHomeomorph

instance : ChartedSpace (EuclideanQuadrant 1) QuadrantArc where
  atlas := quadrantChart '' atlas (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1)
  chartAt p := quadrantChart (chartAt (EuclideanHalfSpace 1) (toIcc p))
  mem_chart_source p := by
    simp only [quadrantChart, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    exact mem_chart_source (EuclideanHalfSpace 1) (toIcc p)
  chart_mem_atlas p := mem_image_of_mem _ (chart_mem_atlas (EuclideanHalfSpace 1) _)

/-- The quadrant and the half-space of dimension one have the same image in the line. -/
theorem range_quadrant_eq :
    range (modelWithCornersEuclideanQuadrant 1) = range (𝓡∂ 1) := by
  change range Subtype.val = range Subtype.val
  rw [range_euclideanQuadrant, range_euclideanHalfSpace]
  ext y
  simp [Fin.forall_fin_one]

/-- On the common image the inverses of the two models agree. -/
theorem symm_quadrant_eq {y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ range (modelWithCornersEuclideanQuadrant 1)) :
    halfSpaceHomeomorphQuadrant.symm ((modelWithCornersEuclideanQuadrant 1).symm y) =
      (𝓡∂ 1).symm y := by
  obtain ⟨z, rfl⟩ := hy
  rw [ModelWithCorners.left_inv]
  exact ((𝓡∂ 1).left_inv (halfSpaceHomeomorphQuadrant.symm z)).symm

/-- On the image of the quadrant, the inverse of the extended chart of a quadrant chart is the
inverse of the extended chart in the half-space. -/
theorem extend_quadrantChart_symm_apply
    (e : OpenPartialHomeomorph (Icc (0 : ℝ) 1) (EuclideanHalfSpace 1))
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ range (modelWithCornersEuclideanQuadrant 1)) :
    ((quadrantChart e).extend (modelWithCornersEuclideanQuadrant 1)).symm y =
      (e.extend (𝓡∂ 1)).symm y := by
  change e.symm (halfSpaceHomeomorphQuadrant.symm
    ((modelWithCornersEuclideanQuadrant 1).symm y)) = e.symm ((𝓡∂ 1).symm y)
  rw [symm_quadrant_eq hy]

instance : IsManifold (modelWithCornersEuclideanQuadrant 1) ∞ QuadrantArc := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have h : ContDiffOn ℝ ∞ ((𝓡∂ 1) ∘ (e.symm.trans e') ∘ (𝓡∂ 1).symm)
      ((𝓡∂ 1).symm ⁻¹' (e.symm.trans e').source ∩ range (𝓡∂ 1)) :=
    ((contDiffGroupoid ∞ (𝓡∂ 1)).compatible he he').1
  refine h.congr_mono ?_ ?_
  · rintro y ⟨-, hr⟩
    change (𝓡∂ 1) (e' (e.symm (halfSpaceHomeomorphQuadrant.symm
      ((modelWithCornersEuclideanQuadrant 1).symm y)))) = (𝓡∂ 1) (e' (e.symm ((𝓡∂ 1).symm y)))
    rw [symm_quadrant_eq hr]
  · rintro y ⟨hy, hr⟩
    have hy' : halfSpaceHomeomorphQuadrant.symm ((modelWithCornersEuclideanQuadrant 1).symm y) ∈
        (e.symm.trans e').source := by
      obtain ⟨h1, h2⟩ := hy
      exact ⟨h1.2, h2.1⟩
    rw [symm_quadrant_eq hr] at hy'
    exact ⟨hy', range_quadrant_eq ▸ hr⟩

section Transfer

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- A map out of `[0, 1]` reads the same in the charts of the quadrant and of the half-space. -/
theorem writtenInExtChartAt_eq (f : QuadrantArc → N) (p : QuadrantArc)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ range (𝓡∂ 1)) :
    writtenInExtChartAt (modelWithCornersEuclideanQuadrant 1) J p f y =
      writtenInExtChartAt (𝓡∂ 1) J (toIcc p) (f ∘ ofIcc) y := by
  have hy' : y ∈ range (modelWithCornersEuclideanQuadrant 1) := range_quadrant_eq ▸ hy
  change extChartAt J (f p) (f (((quadrantChart (chartAt (EuclideanHalfSpace 1) (toIcc p))).extend
    (modelWithCornersEuclideanQuadrant 1)).symm y)) = _
  rw [extend_quadrantChart_symm_apply _ hy']
  rfl

/-- A map out of `[0, 1]` that is `C^n` for the half-space charts is `C^n` for the quadrant
charts. -/
theorem contMDiff_of_halfSpace {n : WithTop ℕ∞} {f : QuadrantArc → N}
    (hf : ContMDiff (𝓡∂ 1) J n (f ∘ ofIcc)) :
    ContMDiff (modelWithCornersEuclideanQuadrant 1) J n f := by
  intro p
  have h := contMDiffAt_iff.1 (hf (toIcc p))
  refine contMDiffAt_iff.2 ⟨h.1, ?_⟩
  rw [range_quadrant_eq]
  refine h.2.congr (fun y hy => writtenInExtChartAt_eq f p hy) ?_
  exact writtenInExtChartAt_eq f p (mem_range_self _)

/-- The differential of a map out of `[0, 1]` is the same for the quadrant charts and for the
half-space charts. -/
theorem mfderiv_eq_halfSpace (f : QuadrantArc → N) (p : QuadrantArc) :
    mfderiv (modelWithCornersEuclideanQuadrant 1) J f p =
      mfderiv (𝓡∂ 1) J (f ∘ ofIcc) (toIcc p) := by
  have hw : ∀ y ∈ range (𝓡∂ 1),
      writtenInExtChartAt (modelWithCornersEuclideanQuadrant 1) J p f y =
        writtenInExtChartAt (𝓡∂ 1) J (toIcc p) (f ∘ ofIcc) y :=
    fun y hy => writtenInExtChartAt_eq f p hy
  have hp : writtenInExtChartAt (modelWithCornersEuclideanQuadrant 1) J p f
      (extChartAt (𝓡∂ 1) (toIcc p) (toIcc p)) =
      writtenInExtChartAt (𝓡∂ 1) J (toIcc p) (f ∘ ofIcc) (extChartAt (𝓡∂ 1) (toIcc p) (toIcc p)) :=
    hw _ (mem_range_self _)
  have hiff : MDifferentiableAt (modelWithCornersEuclideanQuadrant 1) J f p ↔
      MDifferentiableAt (𝓡∂ 1) J (f ∘ ofIcc) (toIcc p) := by
    rw [mdifferentiableAt_iff, mdifferentiableAt_iff, range_quadrant_eq]
    exact and_congr Iff.rfl ⟨fun h => h.congr (fun y hy => (hw y hy).symm) hp.symm,
      fun h => h.congr hw hp⟩
  by_cases h : MDifferentiableAt (𝓡∂ 1) J (f ∘ ofIcc) (toIcc p)
  · rw [(hiff.2 h).mfderiv, h.mfderiv, range_quadrant_eq]
    exact fderivWithin_congr hw hp
  · rw [mfderiv_zero_of_not_mdifferentiableAt h,
      mfderiv_zero_of_not_mdifferentiableAt (fun h' => h (hiff.1 h'))]
    rfl

end Transfer

section Corners

/-- The number of vanishing coordinates of a point of the arc in a chart of its atlas around it:
`1` at the two ends `0` and `1`, and `0` elsewhere. -/
theorem card_filter_chart_eq {φ : OpenPartialHomeomorph QuadrantArc (EuclideanQuadrant 1)}
    (hφ : φ ∈ atlas (EuclideanQuadrant 1) QuadrantArc) {p : QuadrantArc} (hp : p ∈ φ.source) :
    (Finset.univ.filter fun l : Fin 1 => (φ p).1 l = 0).card =
      if (toIcc p : ℝ) = 0 ∨ (toIcc p : ℝ) = 1 then 1 else 0 := by
  have h0 := (toIcc p).2.1
  have h1 := (toIcc p).2.2
  obtain ⟨e, he, rfl⟩ := hφ
  have hp' : toIcc p ∈ e.source := hp.1
  rcases he with rfl | he
  · have hlt : (toIcc p : ℝ) < 1 := hp'
    have hv : ∀ l : Fin 1, (quadrantChart (IccLeftChart 0 1) p).1 l = (toIcc p : ℝ) - 0 :=
      fun _ => rfl
    simp only [hv, sub_zero, Finset.filter_const, hlt.ne, or_false]
    split_ifs <;> simp
  · rw [mem_singleton_iff] at he
    subst he
    have hlt : 0 < (toIcc p : ℝ) := hp'
    have hv : ∀ l : Fin 1, (quadrantChart (IccRightChart 0 1) p).1 l = 1 - (toIcc p : ℝ) :=
      fun _ => rfl
    simp only [hv, sub_eq_zero, Finset.filter_const, hlt.ne', false_or, eq_comm (a := (1 : ℝ))]
    split_ifs <;> simp

/-- The corner condition of a tangle, for a map `f` of the arc into `ℝ^(1 + k)`: the values of
`f` at the two ends have last coordinate `0` or `1`. -/
theorem corner_iff {k : ℕ} (f : QuadrantArc → EuclideanSpace ℝ (Fin (1 + k))) :
    (∀ φ ∈ atlas (EuclideanQuadrant 1) QuadrantArc, ∀ p ∈ φ.source, ∀ i : Fin (1 + k),
      1 + k ≤ i.val + (Finset.univ.filter fun l : Fin 1 => (φ p).1 l = 0).card →
        f p i = 0 ∨ f p i = 1) ↔
      ∀ p : QuadrantArc, (toIcc p : ℝ) = 0 ∨ (toIcc p : ℝ) = 1 →
        ∀ i : Fin (1 + k), i.val = k → f p i = 0 ∨ f p i = 1 := by
  constructor
  · intro h p hp i hi
    refine h _ (chart_mem_atlas (EuclideanQuadrant 1) p) p (mem_chart_source _ p) i ?_
    rw [card_filter_chart_eq (chart_mem_atlas (EuclideanQuadrant 1) p) (mem_chart_source _ p),
      if_pos hp, hi, add_comm]
  · intro h φ hφ p hp i hi
    rw [card_filter_chart_eq hφ hp] at hi
    have hi2 := i.2
    split_ifs at hi with hend
    · exact h p hend i (by omega)
    · omega

end Corners

section Curve

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The curve `t ↦ g t`, `0 ≤ t ≤ 1`, as a map of the arc. -/
def curve (g : ℝ → V) (p : QuadrantArc) : V := g (toIcc p : ℝ)

/-- The straight segment `t ↦ a + t e`, `0 ≤ t ≤ 1`, from `a` to `a + e`, as a map of the arc. -/
def segment (a e : V) : QuadrantArc → V := curve fun s => a + s • e

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem curve_apply (g : ℝ → V) (p : QuadrantArc) : curve g p = g (toIcc p : ℝ) := rfl

theorem segment_apply (a e : V) (p : QuadrantArc) : segment a e p = a + (toIcc p : ℝ) • e := rfl

/-- A smooth curve is a smooth map of the arc. -/
theorem contMDiff_curve {g : ℝ → V} (hg : ContDiff ℝ ∞ g) :
    ContMDiff (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) ∞ (curve g) :=
  contMDiff_of_halfSpace (hg.contMDiff.comp contMDiff_subtypeVal_Icc)

omit [NormedSpace ℝ V] in
/-- A continuous curve that is injective on `[0, 1]` embeds the arc. -/
theorem isEmbedding_curve {g : ℝ → V} (hg : Continuous g) (hinj : InjOn g (Icc 0 1)) :
    Topology.IsEmbedding (curve g) :=
  (Continuous.isClosedEmbedding (hg.comp continuous_subtype_val)
    fun p q h => Subtype.ext (hinj p.2 q.2 h)).isEmbedding

/-- The differential of a curve on the arc sends a tangent vector `v` to a multiple `ℓ v` of the
velocity, for a linear isomorphism `ℓ` of the tangent line of the arc with `ℝ`. -/
theorem exists_mfderiv_curve {g : ℝ → V} {p : QuadrantArc}
    (hg : DifferentiableAt ℝ g (toIcc p : ℝ)) :
    ∃ ℓ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ, Function.Bijective ℓ ∧
      ∀ v, mfderiv (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) (curve g) p v =
        ℓ v • deriv g (toIcc p : ℝ) := by
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (toIcc p) :=
    (contMDiff_subtypeVal_Icc (n := 1) (toIcc p)).mdifferentiableAt one_ne_zero
  set ℓ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (toIcc p) with hℓ
  have hone : ℓ (1 : TangentSpace (𝓡∂ 1) (toIcc p)) = (1 : ℝ) := mfderiv_subtypeVal_Icc_one _
  have hc : ℓ (EuclideanSpace.single 0 1) ≠ 0 := by
    intro h
    have hz : ∀ v : EuclideanSpace ℝ (Fin 1), ℓ v = 0 := by
      intro v
      have hv : v = v 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext i
        rw [Subsingleton.elim i 0]
        simp
      rw [hv, map_smul, h, smul_zero]
    exact one_ne_zero (hone.symm.trans (hz _))
  have hv : ∀ v : EuclideanSpace ℝ (Fin 1), ℓ v = v 0 * ℓ (EuclideanSpace.single 0 1) := by
    intro v
    have hv : v = v 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i
      rw [Subsingleton.elim i 0]
      simp
    conv_lhs => rw [hv, map_smul, smul_eq_mul]
  refine ⟨ℓ, ⟨?_, ?_⟩, fun v => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v h
    rw [hv] at h
    ext i
    rw [Subsingleton.elim i 0]
    simpa using (mul_eq_zero.1 h).resolve_right hc
  · intro r
    refine ⟨(r / ℓ (EuclideanSpace.single 0 1)) • EuclideanSpace.single 0 1, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hc]
  · rw [mfderiv_eq_halfSpace]
    have hcomp : mfderiv (𝓡∂ 1) 𝓘(ℝ, V) (g ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) (toIcc p) =
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, V) g (toIcc p : ℝ)).comp ℓ :=
      mfderiv_comp (toIcc p) hg.mdifferentiableAt hval
    change mfderiv (𝓡∂ 1) 𝓘(ℝ, V) (g ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) (toIcc p) v = _
    rw [hcomp, mfderiv_eq_fderiv]
    exact fderiv_eq_smul_deriv (f := g) (ℓ v)

/-- The differential of a curve on the arc is injective exactly where the velocity is not
zero. -/
theorem injective_mfderiv_curve_iff {g : ℝ → V} {p : QuadrantArc}
    (hg : DifferentiableAt ℝ g (toIcc p : ℝ)) :
    Function.Injective (mfderiv (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) (curve g) p) ↔
      deriv g (toIcc p : ℝ) ≠ 0 := by
  obtain ⟨ℓ, hℓ, h⟩ := exists_mfderiv_curve hg
  constructor
  · intro hinj h0
    obtain ⟨v, hv⟩ := hℓ.2 1
    have h1 : mfderiv (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) (curve g) p v =
        mfderiv (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) (curve g) p 0 :=
      ((h v).trans (by rw [h0, smul_zero]; rfl)).trans
        (mfderiv (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) (curve g) p).map_zero.symm
    have hv0 : v = 0 := hinj h1
    rw [hv0, map_zero] at hv
    exact zero_ne_one hv
  · intro h0
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact (injective_iff_map_eq_zero ℓ).1 hℓ.1 v
      ((smul_eq_zero.1 ((h v).symm.trans hv)).resolve_right h0)

/-- The image of the differential of a curve on the arc is the line spanned by the velocity. -/
theorem range_mfderiv_curve {g : ℝ → V} {p : QuadrantArc}
    (hg : DifferentiableAt ℝ g (toIcc p : ℝ)) :
    LinearMap.range (mfderiv (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) (curve g) p :
      TangentSpace (modelWithCornersEuclideanQuadrant 1) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (curve g p)) =
      (ℝ ∙ deriv g (toIcc p : ℝ) : Submodule ℝ V) := by
  obtain ⟨ℓ, hℓ, h⟩ := exists_mfderiv_curve hg
  refine Submodule.ext fun w => LinearMap.mem_range.trans
    (Iff.trans ?_ (Submodule.mem_span_singleton (R := ℝ) (x := (w : V))).symm)
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨ℓ v, (h v).symm⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨v, rfl⟩ := hℓ.2 r
    exact ⟨v, h v⟩

end Curve

section Segment

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasDerivAt_segment (a e : V) (t : ℝ) : HasDerivAt (fun s : ℝ => a + s • e) e t := by
  simpa using ((hasDerivAt_id t).smul_const e).const_add a

theorem contDiff_segment (a e : V) : ContDiff ℝ ∞ fun s : ℝ => a + s • e :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

/-- A straight segment is a smooth map of the arc. -/
theorem contMDiff_segment (a e : V) :
    ContMDiff (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) ∞ (segment a e) :=
  contMDiff_curve (contDiff_segment a e)

/-- A straight segment with distinct ends embeds the arc. -/
theorem isEmbedding_segment (a : V) {e : V} (he : e ≠ 0) : Topology.IsEmbedding (segment a e) := by
  refine isEmbedding_curve (contDiff_segment a e).continuous fun s _ t _ h => ?_
  have h' : (s - t) • e = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel h
  exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right he)

/-- The differential of a straight segment is injective exactly when its ends are distinct. -/
theorem injective_mfderiv_segment_iff (a e : V) (p : QuadrantArc) :
    Function.Injective
        (mfderiv (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) (segment a e) p) ↔ e ≠ 0 := by
  have h := hasDerivAt_segment a e (toIcc p : ℝ)
  rw [segment, injective_mfderiv_curve_iff h.differentiableAt, h.deriv]

/-- The two ends of the arc. -/
theorem exists_ne : ∃ p q : QuadrantArc, (toIcc p : ℝ) = 0 ∧ (toIcc q : ℝ) = 1 :=
  ⟨ofIcc ⟨0, le_rfl, zero_le_one⟩, ofIcc ⟨1, zero_le_one, le_rfl⟩, rfl, rfl⟩

end Segment

section Normal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The normal space of a curve on the arc is the orthogonal complement of its velocity. -/
theorem normalSpace_curve {g : ℝ → V} {p : QuadrantArc}
    (hg : DifferentiableAt ℝ g (toIcc p : ℝ)) :
    normalSpace (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) (curve g) p =
      ((ℝ ∙ deriv g (toIcc p : ℝ))ᗮ : Submodule ℝ V) := by
  unfold normalSpace Bundle.orthogonalComplement
  beta_reduce
  exact congrArg (Submodule.orthogonal (𝕜 := ℝ) (E := V)) (range_mfderiv_curve hg)

/-- The normal space of a straight segment is the orthogonal complement of its direction. -/
theorem normalSpace_segment (a e : V) (p : QuadrantArc) :
    normalSpace (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) (segment a e) p =
      ((ℝ ∙ e)ᗮ : Submodule ℝ V) := by
  have h := hasDerivAt_segment a e (toIcc p : ℝ)
  rw [segment, normalSpace_curve h.differentiableAt, h.deriv]

end Normal

end QuadrantArc

end Manifold
