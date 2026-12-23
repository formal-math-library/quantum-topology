/-
Canonical neighbourhoods and flows seen on a component.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.Component
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.CylinderSeparators
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Image

/-!
# Restriction of canonical neighbourhoods to a component

The stages of a bubbling-off solution need not be connected, while the distance arguments want a
connected manifold with a metric space structure.  An injective isometric immersion `f` of a
closed manifold into another of the same dimension is an isometry onto a union of components, and
so necks, caps and positive components about a point of the image pull back.

* `Riemannian.ricciTensor_comp_eq`, `Riemannian.Global.lap_scal_add_comp_eq`: isometries between
  open sets preserve the Ricci tensor and `ΔR + 2|Ric|²`.
* `Riemannian.Surgery.pullback_comp_of_isometry`: pullbacks by parametrisations correspond.
* `Riemannian.Surgery.IsCanonicalAt.comap`: canonical neighbourhoods pull back.
* `Riemannian.Surgery.exists_comap_connectedComponent`: the component as a manifold of its own.
-/

open Bundle Set Function Topology Filter
open scoped Manifold ContDiff
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

section Isometry

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {Φ : OpenPartialHomeomorph M N}

/-- The Ricci tensor is preserved by isometries between open sets. -/
theorem ricciTensor_comp_eq (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w) {x : M} (hx : x ∈ Φ.source)
    (v w : TangentSpace (𝓡 n) x) :
    ricciTensor g x v w = ricciTensor h (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) := by
  obtain ⟨h1, h2, h3⟩ := Global.localIsometry_chart_data hΦ hiso hx
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  set c' := chartAt (EuclideanSpace ℝ (Fin n)) (Φ x)
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hc' := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (Φ x)
  have hxc : x ∈ c.source := mem_chart_source _ x
  have hxc' : Φ x ∈ c'.source := mem_chart_source _ _
  have hd : ∀ u, fderiv ℝ (c' ∘ Φ ∘ c.symm) (c x) (mfderiv (𝓡 n) (𝓡 n) c x u) =
      mfderiv (𝓡 n) (𝓡 n) c' (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x u) := by
    intro u
    have hΦd : MDifferentiableAt (𝓡 n) (𝓡 n) Φ x :=
      (hΦ.contMDiffAt (Φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have hτd : MDifferentiableAt (𝓡 n) (𝓡 n) (c' ∘ Φ ∘ c.symm) (c x) :=
      mdifferentiableAt_iff_differentiableAt.2 (h2.differentiableAt (by simp))
    have he : (c' ∘ Φ ∘ c.symm) ∘ c =ᶠ[𝓝 x] c' ∘ Φ := by
      filter_upwards [c.open_source.mem_nhds hxc] with z hz
      simp only [comp_apply, c.left_inv hz]
    have h4 := he.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n)
    rw [mfderiv_comp x hτd (mdifferentiableAt_atlas hc hxc),
      mfderiv_comp x (mdifferentiableAt_atlas hc' hxc') hΦd] at h4
    rw [← mfderiv_eq_fderiv]
    exact congrArg (fun L => L u) h4
  rw [ricciTensor_eq_ricci g hc hxc, ricciTensor_eq_ricci h hc' hxc', ← hd v, ← hd w]
  refine ((ricci_pullback (isMetricOn_chartMetric g hc) (isMetricOn_chartMetric h hc')
    (c.map_source hxc) ?_ (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3 _ _).symm).trans ?_
  · rw [show c x = Global.chartPt x from rfl, h1]
    exact c'.map_source hxc'
  · rw [show c x = Global.chartPt x from rfl, h1]
    rfl

/-- `ΔR + 2|Ric|²` is preserved by isometries between open sets. -/
theorem Global.lap_scal_add_comp_eq (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w) {x : M} (hx : x ∈ Φ.source) :
    Global.lap g (Global.scal g) x + 2 * Global.ricNormSq g x =
      Global.lap h (Global.scal h) (Φ x) + 2 * Global.ricNormSq h (Φ x) := by
  obtain ⟨h1, h2, h3⟩ := Global.localIsometry_chart_data hΦ hiso hx
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  set c' := chartAt (EuclideanSpace ℝ (Fin n)) (Φ x)
  have hm := isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hm' := isMetricOn_chartMetric h (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (Φ x))
  have hy : Global.chartPt x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hy' : (c' ∘ Φ ∘ c.symm) (Global.chartPt x) ∈ c'.target := by
    rw [h1]
    exact c'.map_source (mem_chart_source _ _)
  have hev : Global.scal g ∘ c.symm =ᶠ[𝓝 (Global.chartPt x)]
      (Global.scal h ∘ c'.symm) ∘ (c' ∘ Φ ∘ c.symm) := by
    have hl : c.symm (Global.chartPt x) = x := c.left_inv (mem_chart_source _ x)
    have hP : ∀ᶠ z in 𝓝 x, z ∈ Φ.source ∧ Φ z ∈ c'.source :=
      (Φ.open_source.eventually_mem hx).and ((Φ.continuousAt hx).preimage_mem_nhds
        (c'.open_source.mem_nhds (mem_chart_source _ _)))
    rw [← hl] at hP
    filter_upwards [(c.symm.continuousAt hy).eventually hP] with z hz
    simp only [comp_apply, c'.left_inv hz.2]
    exact Global.scal_comp_eq hΦ hiso hz.1
  have hf : ContDiffAt ℝ 2 (Global.scal h ∘ c'.symm) ((c' ∘ Φ ∘ c.symm) (Global.chartPt x)) := by
    rw [h1]
    exact Global.contDiffAt_comp_symm (WithTop.coe_le_coe.2 le_top) (chart_mem_atlas _ (Φ x))
      (mem_chart_source _ _) ((Global.contMDiff_scal h _).of_le (WithTop.coe_le_coe.2 le_top))
  have e1 := Coord.lap_pullback hm hm' hy hy' (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3 hf hev
  have e2 := Coord.tensorInner_ric_pullback hm hm' hy hy'
    (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3
  rw [h1] at e1 e2
  exact congrArg₂ (· + 2 * ·) e1 e2

end Isometry

namespace Surgery

open Coord (Space)

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace (Space 3) N] [IsManifold (𝓡 3) ∞ N]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : N => TangentSpace (𝓡 3) x)}
  {f : M → N} {ε C : ℝ} {x : M}

/-- The pullback by a parametrisation followed by an isometry. -/
theorem pullback_comp_of_isometry
    (hfg : ∀ x v w, g.inner x v w =
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w))
    {χ : Space 3 → M} {y : Space 3} (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f (χ y))
    (hχ : MDifferentiableAt (𝓡 3) (𝓡 3) χ y) :
    pullback h (f ∘ χ) y = pullback g χ y := by
  ext u v
  show h.inner (f (χ y)) (mfderiv (𝓡 3) (𝓡 3) (f ∘ χ) y u) (mfderiv (𝓡 3) (𝓡 3) (f ∘ χ) y v) =
    g.inner (χ y) (mfderiv (𝓡 3) (𝓡 3) χ y u) (mfderiv (𝓡 3) (𝓡 3) χ y v)
  rw [mfderiv_comp y hf hχ, hfg]
  rfl

variable [T2Space M] [T2Space N] [CompactSpace M]

/-- **Canonical neighbourhoods pull back** under an injective isometric immersion of a closed
manifold. -/
theorem IsCanonicalAt.comap (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (hfg : ∀ x v w, g.inner x v w =
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w))
    (hc : IsCanonicalAt h ε C (f x)) : IsCanonicalAt g ε C x := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨Φ, hΦ, hsrc, htgt, hcl, hsymm⟩ := Geometrisation.exists_partialHomeomorph_comap hf hinj hd
  have hclopen : IsClopen (range f) := ⟨hcl, htgt ▸ Φ.open_target⟩
  have hΦd : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source := by rw [hΦ]; exact hf.contMDiffOn
  have hiso : ∀ z ∈ Φ.source, ∀ v w, h.inner (Φ z) (mfderiv (𝓡 3) (𝓡 3) Φ z v)
      (mfderiv (𝓡 3) (𝓡 3) Φ z w) = g.inner z v w := fun z _ v w => by
    rw [hΦ]; exact (hfg z v w).symm
  have hscal : ∀ z, Global.scal h (f z) = Global.scal g z := fun z => by
    rw [Global.scal_comp_eq hΦd hiso (hsrc ▸ mem_univ z), hΦ]
  have hleft : ∀ z, Φ.symm (f z) = z := fun z => by
    conv_lhs => rw [← hΦ]
    exact Φ.left_inv (hsrc ▸ mem_univ z)
  have hright : ∀ w ∈ range f, f (Φ.symm w) = w := fun w hw => by
    conv_lhs => rw [← hΦ]
    exact Φ.right_inv (htgt ▸ hw)
  -- necks through points of the image pull back
  have hneck : ∀ {Q : ℝ} {φ : Space 3 → N}, IsNeck h ε Q φ → ∀ y₀ ∈ shell 3 ε⁻¹,
      φ y₀ ∈ range f → MapsTo φ (shell 3 ε⁻¹) (range f) ∧ IsNeck g ε Q (Φ.symm ∘ φ) := by
    intro Q φ hφ y₀ hy₀ h0
    have hmaps : MapsTo φ (shell 3 ε⁻¹) (range f) := fun y hy =>
      ((isPreconnected_shell _).image φ hφ.contMDiffOn.continuousOn).subset_isClopen hclopen
        ⟨φ y₀, mem_image_of_mem φ hy₀, h0⟩ (mem_image_of_mem φ hy)
    have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Φ.symm ∘ φ) (shell 3 ε⁻¹) :=
      hsymm.comp hφ.contMDiffOn fun y hy => htgt ▸ hmaps hy
    have heq : EqOn (fun y => Q • pullback g (Φ.symm ∘ φ) y - cylinder y)
        (fun y => Q • pullback h φ y - cylinder y) (shell 3 ε⁻¹) := fun y hy => by
      show Q • pullback g (Φ.symm ∘ φ) y - cylinder y = Q • pullback h φ y - cylinder y
      have hd1 := (hsm.contMDiffAt ((isOpen_shell _ _).mem_nhds hy)).mdifferentiableAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
      have he : f ∘ (Φ.symm ∘ φ) =ᶠ[𝓝 y] φ := by
        filter_upwards [(isOpen_shell _ _).mem_nhds hy] with z hz
        exact hright _ (hmaps hz)
      rw [← pullback_comp_of_isometry hfg
        ((hf _).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)) hd1]
      congr 2
      ext u v
      show h.inner (f (Φ.symm (φ y))) (mfderiv (𝓡 3) (𝓡 3) (f ∘ Φ.symm ∘ φ) y u)
        (mfderiv (𝓡 3) (𝓡 3) (f ∘ Φ.symm ∘ φ) y v) =
        h.inner (φ y) (mfderiv (𝓡 3) (𝓡 3) φ y u) (mfderiv (𝓡 3) (𝓡 3) φ y v)
      rw [he.mfderiv_eq, hright _ (hmaps hy)]
      rfl
    exact ⟨hmaps, hφ.quality_pos, hφ.scale_pos, hsm,
      fun a ha b hb hab => hφ.injOn ha hb (by
        rw [← hright _ (hmaps ha), ← hright _ (hmaps hb)]
        exact congrArg f hab),
      fun j hj y hy => by
        rw [(eventuallyEq_of_mem ((isOpen_shell _ _).mem_nhds hy) heq).iteratedFDeriv
          ℝ j |>.self_of_nhds]
        exact hφ.close j hj y hy⟩
  obtain ⟨hshape, hgrad, htime⟩ := hc
  rw [hscal] at hgrad htime
  refine ⟨?_, ?_, ?_⟩
  · rcases hshape with ⟨Q, φ, hφ, y₀, hy₀, hx₀⟩ |
      ⟨K, Q, φ, hφ, hxK, htop, hin, hout, hK⟩ | hpos
    · refine Or.inl ⟨Q, Φ.symm ∘ φ, (hneck hφ y₀ ?_ ⟨x, hx₀.symm⟩).2, y₀, hy₀, ?_⟩
      · exact mem_shell_of_norm_eq_one (inv_pos.2 hφ.quality_pos) hy₀
      · rw [comp_apply, hx₀, hleft]
    · have hKf : K ⊆ range f := fun z hz => by
        have h1 := (hK z hz).2.2
        rw [Geometrisation.ball_eq_image_comap hf hinj hd hfg] at h1
        exact image_subset_range _ _ h1
      obtain ⟨θ, hθ⟩ := exists_norm_eq (E := Space 3) zero_le_one
      have hθs : θ ∈ Metric.sphere (0 : Space 3) 1 := mem_sphere_zero_iff_norm.2 hθ
      have hrim : φ '' Metric.sphere 0 1 ⊆ K :=
        htop.elim (fun h => h.rim_subset) fun h => h.rim_subset
      obtain ⟨hmaps, hg⟩ := hneck hφ θ (mem_shell_of_norm_eq_one (inv_pos.2 hφ.quality_pos) hθ)
        (hKf (hrim (mem_image_of_mem φ hθs)))
      have hcont : ContinuousOn Φ.symm K := Φ.continuousOn_symm.mono (htgt ▸ hKf)
      have hinjK : InjOn Φ.symm K := fun a ha b hb hab => by
        rw [← hright a (hKf ha), ← hright b (hKf hb), hab]
      refine Or.inr (Or.inl ⟨Φ.symm '' K, Q, Φ.symm ∘ φ, hg, ?_, ?_, ?_, ?_, ?_⟩)
      · exact mem_interior.2 ⟨f ⁻¹' interior K,
          fun z hz => ⟨f z, interior_subset hz, hleft z⟩,
          isOpen_interior.preimage hf.continuous, hxK⟩
      · rw [image_comp]
        exact htop.imp (fun h => h.image hcont hinjK) fun h => h.image hcont hinjK
      · rw [image_comp]
        exact image_mono hin
      · rw [disjoint_left]
        rintro _ ⟨y, hy, rfl⟩ ⟨w, hw, hwy⟩
        refine disjoint_left.1 hout (mem_image_of_mem φ hy) ?_
        rw [comp_apply] at hwy
        rw [← hright _ (hmaps hy.1), ← hwy, hright _ (hKf hw)]
        exact hw
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨h1, h2, h3⟩ := hK w hw
        rw [← hscal (Φ.symm w), hright w (hKf hw)]
        refine ⟨h1, h2, ?_⟩
        rw [Geometrisation.ball_eq_image_comap hf hinj hd hfg] at h3
        obtain ⟨q, hq, rfl⟩ := h3
        rwa [hleft]
    · refine Or.inr (Or.inr fun z hz => ?_)
      obtain ⟨h0, h1, h2, h3⟩ := hpos (f z) ((hf.continuous.image_connectedComponent_subset x)
        (mem_image_of_mem f hz))
      rw [hscal, hscal] at h1 h2
      refine ⟨fun v hv => ?_, h1, h2, ?_⟩
      · rw [ricciTensor_comp_eq hΦd hiso (hsrc ▸ mem_univ z), hΦ]
        exact h0 _ fun h0' => hv (hd z (h0'.trans (map_zero _).symm))
      · rw [hscal, Geometrisation.ball_eq_image_comap hf hinj hd hfg] at h3
        exact hinj.mem_set_image.1 h3
  · refine le_of_eq_of_le ?_ hgrad
    rw [Global.gradInner_comp_eq hΦd hiso (hsrc ▸ mem_univ x)
      ((Global.contMDiff_scal h _).of_le (WithTop.coe_le_coe.2 le_top))
      (Eventually.of_forall fun z => by rw [comp_apply, hΦ, hscal]), hΦ]
  · rw [Global.lap_scal_add_comp_eq hΦd hiso (hsrc ▸ mem_univ x), hΦ]
    exact htime

omit [T2Space M] [CompactSpace M] [T2Space N] in
/-- **The component of a point** of a closed manifold is a closed connected manifold, isometrically
immersed with the induced metric. -/
theorem exists_comap_connectedComponent [CompactSpace N]
    (h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : N => TangentSpace (𝓡 3) x)) (x : N) :
    ∃ (U : TopologicalSpace.Opens N)
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun z : U => TangentSpace (𝓡 3) z)),
      x ∈ U ∧ CompactSpace U ∧ ConnectedSpace U ∧
      (∀ z : U, Injective (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → N) z)) ∧
      ∀ z v w, g.inner z v w = h.inner (z : N) (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → N) z v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → N) z w) := by
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace (Space 3) N
  let U : TopologicalSpace.Opens N := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hinj : ∀ z : U, Injective (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → N) z) := by
    intro z
    have hm := (mdifferentiable_of_mem_atlas (I := 𝓡 3)
      (chart_mem_atlas (Space 3) z)).mfderiv_injective (mem_chart_source _ z)
    rw [show ⇑(chartAt (Space 3) z) = ⇑(chartAt (Space 3) (z : N)) ∘ (Subtype.val : U → N) from rfl,
      mfderiv_comp z (mdifferentiableAt_atlas (chart_mem_atlas (Space 3) (z : N))
          (mem_chart_source _ _))
        ((contMDiff_subtype_val (n := ∞) z).mdifferentiableAt (by simp))] at hm
    exact fun v w hvw => hm (congrArg
      (mfderiv (𝓡 3) (𝓡 3) (chartAt (Space 3) (z : N)) z) hvw)
  obtain ⟨g, hg⟩ := exists_metric_comap h (contMDiff_subtype_val (U := U) (n := ∞)) hinj
  exact ⟨U, g, mem_connectedComponent, isCompact_iff_compactSpace.1
    isClosed_connectedComponent.isCompact, Subtype.connectedSpace isConnected_connectedComponent,
    hinj, hg⟩

end Surgery

end Riemannian

end
