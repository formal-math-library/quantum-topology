import Canon.Other.Proofs.Floer.Heegaard.Moves
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.AxisChart
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# Beta circles pushed by an isotopy of the surface

An isotopy of the surface of a diagram that fixes the base points carries the beta circles to
those of a diagram one beta move away, provided the new circles are still transverse to the alpha
circles; they are so when the end of the isotopy keeps the orientation and the alpha curves.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.IsTransverse.image_beta`;
* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_betaMove_of_push`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard

open Examples (E2)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : ManifoldOrientation (𝓡 2) S}

/-- A diffeomorphism keeping the orientation, followed by a positive chart, is a positive chart. -/
theorem IsPositiveChart.comp_diffeomorph {c : OpenPartialHomeomorph S E2}
    (hc : IsPositiveChart o c) (Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (hΦ : IsOrientationPreserving o o Φ) :
    IsPositiveChart o (Φ.toHomeomorph.toOpenPartialHomeomorph ≫ₕ c) := by
  refine ⟨(Φ.toHomeomorph.toOpenPartialHomeomorph ≫ₕ c).mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hc.1).comp Φ.contMDiff.contMDiffOn fun _ hz => hz.2)
      (Φ.symm.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas hc.1).mono fun _ hz => hz.1)), fun z hz => ?_⟩
  exact PreservesOrientationAt.comp (o'' := standardOrientation 2) (g := c) (f := Φ)
    (hc.2 _ hz.2) (hΦ z) ((contMDiffAt_of_mem_maximalAtlas hc.1 hz.2).mdifferentiableAt (by simp))
    (Φ.contMDiff.mdifferentiableAt (by simp))

namespace CurveSystem

variable {m k : ℕ} {H : CurveSystem S m k}

/-- A diffeomorphism that keeps the orientation and the alpha curves carries the beta curves to
curves transverse to the alpha curves. -/
theorem IsTransverse.image_beta (ht : H.IsTransverse o) (Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S)
    (hΦ : IsOrientationPreserving o o Φ.symm) (ha : ∀ z, Φ z ∈ H.alphaUnion ↔ z ∈ H.alphaUnion) :
    IsTransverse (⟨H.alpha, fun i => Φ '' H.beta i, H.base⟩ : CurveSystem S m k) o := by
  rintro p ⟨hpα, hpβ⟩
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hpβ
  obtain ⟨d⟩ := ht y ⟨(ha y).1 hpα, mem_iUnion.2 ⟨i, hy⟩⟩
  refine ⟨⟨Φ.symm.toHomeomorph.toOpenPartialHomeomorph ≫ₕ d.chart,
    d.isPositive.comp_diffeomorph Φ.symm hΦ, ⟨trivial, ?_⟩, ?_, ?_, fun z hz => ?_,
    fun z hz => ?_⟩⟩
  · show Φ.symm (Φ y) ∈ d.chart.source
    rw [Φ.symm_apply_apply]
    exact d.mem_source
  · show d.chart (Φ.symm (Φ y)) = 0
    rw [Φ.symm_apply_apply]
    exact d.apply_eq_zero
  · exact eq_univ_of_forall fun v => ⟨d.mem_target v, trivial⟩
  · show z ∈ H.alphaUnion ↔ d.chart (Φ.symm z) 1 = 0
    have h := d.alpha_iff (Φ.symm z) hz.2
    rw [← ha] at h
    rwa [Φ.apply_symm_apply] at h
  · refine Iff.trans ?_ (d.beta_iff (Φ.symm z) hz.2)
    simp only [betaUnion, beta_triple, mem_iUnion, mem_image]
    exact exists_congr fun i => ⟨fun ⟨y, hy, e⟩ => by rwa [← e, Φ.symm_apply_apply],
      fun h => ⟨_, h, Φ.apply_symm_apply z⟩⟩

omit [IsManifold (𝓡 2) ∞ S] in
/-- A family of smoothly embedded, pairwise disjoint circles off the points is isotopic to
itself. -/
theorem isCircleIsotopy_self {w : Fin k → S} {a : Fin m → Set S}
    (ha : ∀ i, ∃ f : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = a i)
    (hd : Pairwise (Disjoint on a)) (hw : ∀ i, Disjoint (a i) (range w)) :
    IsCircleIsotopy w a a := by
  choose f hf hr using ha
  exact ⟨fun i p => f i p.2, fun i => (hf i).contMDiff.comp contMDiff_snd, hr, hr,
    fun t _ => ⟨hf, fun i => (hr i).symm ▸ hw i, fun i j hij => by
      show Disjoint (range (f i)) (range (f j))
      rw [hr, hr]
      exact hd hij⟩⟩

end CurveSystem

namespace PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- An isotopy of the surface that fixes the base points pushes the beta circles of a diagram to
those of a diagram one beta move away, if they stay transverse to the alpha circles. -/
theorem exists_betaMove_of_push (H : PointedHeegaardDiagram)
    {Φ : ℝ → H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ H.surface}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × H.surface => Φ p.1 p.2)
    (h0 : ∀ z, Φ 0 z = z) (hw : ∀ t i, Φ t (H.curves.base i) = H.curves.base i)
    {d : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    (hd : d = ⟨H.curves.alpha, fun i => Φ 1 '' H.curves.beta i, H.curves.base⟩)
    (ht : d.IsTransverse H.orientation) :
    ∃ H', H.IsCurveChange d H' ∧ H.IsBetaMove H' := by
  subst hd
  have hbd : ∀ t, Pairwise (Disjoint on fun i => Φ t '' H.curves.beta i) := fun t i j hij =>
    disjoint_image_of_injective (Φ t).injective (H.beta_disjoint hij)
  have hbc : ∀ i, ∃ f : Circle → H.surface,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = Φ 1 '' H.curves.beta i := fun i => by
    obtain ⟨f, hfe, hr⟩ := H.beta_circle i
    exact ⟨Φ 1 ∘ f, isSmoothEmbedding_diffeomorph_comp hfe _, by simp [range_comp, hr]⟩
  set d : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints :=
    ⟨H.curves.alpha, fun i => Φ 1 '' H.curves.beta i, H.curves.base⟩ with hd
  have hu : d.betaUnion = Φ 1 '' H.curves.betaUnion := by
    simp [hd, CurveSystem.betaUnion, image_iUnion]
  have hwc : ∀ i, d.base i ∈ d.complement := fun i => by
    have h := H.base_mem_complement i
    simp only [CurveSystem.complement, hu, mem_compl_iff, mem_union, not_or] at h ⊢
    refine ⟨h.1, fun hi => h.2 ?_⟩
    rw [show d.base i = H.curves.base i from rfl, ← hw 1 i] at hi
    exact (Φ 1).injective.mem_set_image.1 hi
  have hwb : ∀ z ∈ (d.betaUnion)ᶜ,
      ∃! i, d.base i ∈ connectedComponentIn (d.betaUnion)ᶜ z := fun z hz => by
    have e : (d.betaUnion)ᶜ = (Φ 1).toHomeomorph '' (H.curves.betaUnion)ᶜ := by
      rw [hu, image_compl_eq (Φ 1).toHomeomorph.bijective]
      rfl
    rw [e] at hz ⊢
    obtain ⟨y, hy, rfl⟩ := hz
    rw [← Homeomorph.image_connectedComponentIn _ hy]
    refine (existsUnique_congr fun i => ?_).1 (H.existsUnique_base_beta y hy)
    show _ ↔ H.curves.base i ∈ _
    conv_rhs => rw [← hw 1 i]
    exact ((Φ 1).toHomeomorph.injective.mem_set_image).symm
  refine ⟨⟨_, H.orientation, H.genus, H.numBasepoints, H.isSurfaceOfGenus,
    H.numBasepoints_pos, d, H.alpha_circle, hbc, H.alpha_disjoint, hbd 1, ht, hwc,
    fun z hz => H.existsUnique_base_alpha z hz, hwb⟩,
    ⟨_, _, _, _, _, _, _, _, rfl⟩, ?_⟩
  refine ⟨d, ⟨_, _, _, _, _, _, _, _, rfl⟩, rfl, Or.inl ⟨rfl,
    CurveSystem.isCircleIsotopy_self H.alpha_circle H.alpha_disjoint fun i => ?_, ?_⟩⟩
  · rw [Set.disjoint_right]
    rintro _ ⟨l, rfl⟩ h
    exact H.base_mem_complement l (Or.inl (mem_iUnion.2 ⟨i, h⟩))
  · choose f hfe hr using H.beta_circle
    refine ⟨fun i p => Φ p.1 (f i p.2),
      fun i => hΦ.comp (contMDiff_fst.prodMk ((hfe i).contMDiff.comp contMDiff_snd)),
      fun i => ?_, fun i => ?_,
      fun t _ => ⟨fun i => isSmoothEmbedding_diffeomorph_comp (hfe i) (Φ t),
        fun i => ?_, ?_⟩⟩
    · simp [h0, hr]
    · show range (Φ 1 ∘ f i) = _
      simp [hd, range_comp, hr]
    · rw [Set.disjoint_right]
      rintro _ ⟨l, rfl⟩ ⟨z, hz⟩
      rw [← hw t l] at hz
      exact H.base_mem_complement l
        (Or.inr (mem_iUnion.2 ⟨i, hr i ▸ ⟨z, (Φ t).injective hz⟩⟩))
    · show Pairwise (Disjoint on fun i => range (Φ t ∘ f i))
      simp only [range_comp, hr]
      exact hbd t

end PointedHeegaardDiagram

end Canon.Floer.Heegaard

end
