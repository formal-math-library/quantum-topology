/-
The Teichmüller space of a surface as the space of its hyperbolic metrics up to isotopy.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel
import Canon.Lemmas.Surface.OpenSmoothing
import Canon.Lemmas.Teichmuller.FiniteAreaMetric
import Canon.Lemmas.Teichmuller.Penner.MetricClass
import Canon.Riemannian.Isometry

/-!
# Teichmüller space is the space of hyperbolic metrics up to isotopy

The points of the Teichmüller space of a surface are classes of coverings by the upper half-plane.
On a smooth surface they are the classes of complete hyperbolic metrics of finite area up to
diffeomorphisms isotopic to the identity, because every homeomorphism of surfaces is isotopic to a
diffeomorphism.

* `Teichmuller.IsUniformization.exists_isotopicB_isLocalDiffeomorph`: a covering by the upper
  half-plane is smooth after an isotopy.
* `Teichmuller.FiniteAreaSpace.exists_surjective_of_metric`: the comparison.
-/

open UpperHalfPlane Filter
open scoped Manifold ContDiff Topology MatrixGroups

noncomputable section

namespace Teichmuller

open Hyperbolic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- A surface uniformised by a Fuchsian group is a countable union of compact sets. -/
theorem IsUniformization.sigmaCompactSpace {S : Type*} [TopologicalSpace S] {p : ℍ → S}
    {Δ : Subgroup SL(2, ℝ)} (hp : IsUniformization Δ p) : SigmaCompactSpace S :=
  isSigmaCompact_univ_iff.1 (hp.2.1.surjective.range_eq ▸ isSigmaCompact_range hp.2.1.continuous)

/-- A smooth covering by the upper half-plane, carried to another surface by a homeomorphism, is
smooth after an isotopy. -/
theorem exists_isotopicB_isLocalDiffeomorph_comp {S' : Type*} [TopologicalSpace S'] [T2Space S']
    [SigmaCompactSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
    (b : S' ≃ₜ S) {p : ℍ → S'} (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ p) :
    ∃ e : S' ≃ₜ S', e.IsotopicB (Homeomorph.refl S') ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (b ∘ e ∘ p) := by
  obtain ⟨e, he, hb⟩ := Surface.exists_isotopicB_isLocalDiffeomorph b
  exact ⟨e, he, fun z => (hp z).comp (𝓡 2) S (hb (p z))⟩

/-- **Every uniformisation is isotopic to a smooth one**: a covering of a smooth surface by the
upper half-plane becomes a local diffeomorphism after a homeomorphism isotopic to the identity. -/
theorem IsUniformization.exists_isotopicB_isLocalDiffeomorph {p : ℍ → S} {Δ : Subgroup SL(2, ℝ)}
    (hp : IsUniformization Δ p) : ∃ e : S ≃ₜ S, e.IsotopicB (Homeomorph.refl S) ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e ∘ p) := by
  have h := @exists_isotopicB_isLocalDiffeomorph_comp S _ _ _ S _ hp.t2Space hp.sigmaCompactSpace
  obtain ⟨A, hA, hl, -⟩ := hp.exists_isLocalDiffeomorph
  exact @h A hA (Homeomorph.refl S) p hl

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S'] {p : ℍ → S}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : S => TangentSpace (𝓡 2) x)}
  {g' : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : S' => TangentSpace (𝓡 2) x)}

/-- A diffeomorphism is an isometry if it preserves the lengths of tangent vectors. -/
theorem isIsometry_of_inner_self {φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'} (h : ∀ x (v : TangentSpace (𝓡 2) x),
      g'.inner (φ x) (mfderiv (𝓡 2) (𝓡 2) φ x v) (mfderiv (𝓡 2) (𝓡 2) φ x v) = g.inner x v v) :
    Riemannian.IsIsometry g g' φ := fun x v w => by
  have h' := h x (v + w)
  simp only [map_add, add_apply, h, g.symm x w v,
    g'.symm (φ x) (mfderiv (𝓡 2) (𝓡 2) φ x w) (mfderiv (𝓡 2) (𝓡 2) φ x v)] at h'
  linarith

/-- A diffeomorphism is an isometry exactly when it carries a covering by the upper half-plane of
the first metric to one of the second. -/
theorem isIsometry_iff_comp (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ p)
    (hps : Function.Surjective p) (hm : ∀ (z : ℍ) (u : ℂ), g.inner (p z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) = ‖u‖ ^ 2 / z.im ^ 2)
    {φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'} :
    Riemannian.IsIsometry g g' φ ↔ ∀ (z : ℍ) (u : ℂ), g'.inner ((φ ∘ p) z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (φ ∘ p) z u) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (φ ∘ p) z u) =
        ‖u‖ ^ 2 / z.im ^ 2 := by
  have hd : ∀ (z : ℍ) (u : ℂ), mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (φ ∘ p) z u =
      mfderiv (𝓡 2) (𝓡 2) φ (p z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) := fun z u => by
    rw [mfderiv_comp z (φ.mdifferentiable (by simp) (p z)) (hp.mdifferentiable (by simp) z)]
    rfl
  refine ⟨fun h z u => ?_, fun h => isIsometry_of_inner_self fun x v => ?_⟩
  · rw [hd]
    exact (h _ _ _).trans (hm z u)
  obtain ⟨z, rfl⟩ := hps x
  obtain ⟨u, rfl⟩ : ∃ u : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u = v :=
    ((hp z).mfderivToContinuousLinearEquiv (by simp)).surjective v
  rw [← hd, hm]
  exact h z u

variable [T2Space S] [ConnectedSpace S]

/-- A map that pulls a complete hyperbolic metric back to that of the upper half-plane is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_of_inner_mfderiv (hgc : Riemannian.IsComplete g)
    (hg : Riemannian.HasConstantCurvature g (-1)) (hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ p)
    (hm : ∀ (z : ℍ) (u : ℂ), g.inner (p z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) = ‖u‖ ^ 2 / z.im ^ 2) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ p := by
  obtain ⟨Ψ, hΨ⟩ := exists_isDevelopingCover isModel_coordFun g hgc hg
  exact isLocalDiffeomorph_of_isDevelopingCover (hΨ.of_metric_eq
    (contMDiff_comp_planeCoord_symm.2 hp) ((inner_mfderiv_eq_iff_metric hp).1 hm))

/-- **Teichmüller space is the space of hyperbolic metrics up to isotopy.**  Each complete
Riemannian metric of curvature `-1` and finite area on a connected orientable surface gives a point
of the Teichmüller space, that of the maps from the upper half-plane that pull the metric back to
the hyperbolic metric `(dx² + dy²) / y²`.  Every point comes from such a metric, and two metrics
give the same point exactly when a diffeomorphism isotopic to the identity carries one to the
other. -/
theorem FiniteAreaSpace.exists_surjective_of_metric (hS : Manifold.IsOrientableB (𝓡 2) S) :
    ∃ F : {g : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : S => TangentSpace (𝓡 2) x) // Riemannian.IsComplete g ∧
          Riemannian.HasConstantCurvature g (-1) ∧ Riemannian.volume g < ⊤} → FiniteAreaSpace S,
      Function.Surjective F ∧
      (∀ g g', F g = F g' ↔ ∃ φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S,
        φ.toHomeomorph.IsotopicB (Homeomorph.refl S) ∧ Riemannian.IsIsometry g.1 g'.1 φ) ∧
      ∀ g p hp, ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ p → (∀ (z : ℍ) (u : ℂ), g.1.inner (p z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) = ‖u‖ ^ 2 / z.im ^ 2) →
          F g = .mk p hp := by
  choose P hP hPq using fun g : {g : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞
    (EuclideanSpace ℝ (Fin 2)) (fun x : S => TangentSpace (𝓡 2) x) // Riemannian.IsComplete g ∧
      Riemannian.HasConstantCurvature g (-1) ∧ Riemannian.volume g < ⊤} =>
    exists_isFiniteAreaUniformization_forall_iff hS g.2.1 g.2.2.1 g.2.2.2
  have hPm := fun g (γ : ℍ ≃ᵢ ℍ) => (hPq g (P g ∘ γ)).2 ⟨γ, rfl⟩
  have hPl := fun g γ => isLocalDiffeomorph_of_inner_mfderiv g.2.1 g.2.2.1 (hPm g γ).1 (hPm g γ).2
  have hPs : ∀ g, Function.Surjective (P g) := fun g => by
    obtain ⟨Δ, hΔ⟩ := (hP g).1
    exact hΔ.2.1.surjective
  have hF : ∀ g p hp, ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ p → (∀ (z : ℍ) (u : ℂ), g.1.inner (p z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) = ‖u‖ ^ 2 / z.im ^ 2) →
        FiniteAreaSpace.mk (P g) (hP g) = .mk p hp := fun g p hp hc hm => by
    obtain ⟨γ, hγ⟩ := (hPq g p).1 ⟨hc, hm⟩
    exact (FiniteAreaSpace.mk_eq_mk_iff.2 ⟨.refl S, γ, isotopicB_refl, hγ⟩).symm
  refine ⟨fun g => .mk (P g) (hP g), fun x => ?_, fun g g' => FiniteAreaSpace.mk_eq_mk_iff.trans
    ⟨fun ⟨h, γ, hh, e⟩ => ?_, fun ⟨φ, hφ, hi⟩ => ?_⟩, hF⟩
  · obtain ⟨⟨p, hp⟩, rfl⟩ := Quot.exists_rep x
    obtain ⟨Δ, hΔ⟩ := hp.1
    obtain ⟨e, he, hl⟩ := hΔ.exists_isotopicB_isLocalDiffeomorph
    obtain ⟨g, hgc, hg, hv, hm⟩ :=
      (isFiniteAreaUniformization_iff_exists_metric hS hl).1 (hp.homeomorph_comp e)
    exact ⟨⟨g, hgc, hg, hv⟩, (hF _ (e ∘ p) (hp.homeomorph_comp e) hl.contMDiff hm).trans
      (FiniteAreaSpace.mk_eq_mk_iff.2 ⟨e, .refl ℍ, he, rfl⟩).symm⟩
  · have e' : h ∘ P g = P g' ∘ γ := e
    have hl' := hPl g' γ
    have hm' := (hPm g' γ).2
    rw [← e'] at hl' hm'
    have hl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ h := fun x => by
      obtain ⟨z, rfl⟩ := hPs g x
      exact (hPl g (.refl ℍ) z).of_comp_right (hl' z)
    exact ⟨hl.diffeomorphOfBijective h.bijective, hh,
      (isIsometry_iff_comp (hPl g (.refl ℍ)) (hPs g) (hPm g (.refl ℍ)).2).2 hm'⟩
  · obtain ⟨γ, hγ⟩ := (hPq g' (φ ∘ P g)).1 ⟨φ.contMDiff.comp (hPm g (.refl ℍ)).1,
      (isIsometry_iff_comp (hPl g (.refl ℍ)) (hPs g) (hPm g (.refl ℍ)).2).1 hi⟩
    exact ⟨φ.toHomeomorph, γ, hφ, hγ⟩

end Teichmuller
