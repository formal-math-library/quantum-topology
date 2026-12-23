import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Induction
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Stages under diffeomorphisms

A diffeomorphism carries compact sides, spheres that bound balls, retreating discs and injective
edges along, so it carries stages to stages. A stage is a stage in itself.

## Main results

* `Canon.Chartwise.SpheresBoundBalls.image`
* `Canon.Chartwise.IsStage.image`
* `Canon.Chartwise.IsStage.self`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : M → ℝ}

/-- A function regular at a point stays regular when carried along a diffeomorphism. -/
theorem mfderiv_comp_diffeomorph_symm_ne_zero (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) {y : N}
    (hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (Φ.symm y))
    (h0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (Φ.symm y) ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => h (Φ.symm z)) y ≠ 0 := fun hz => h0 <| by
  have hΦ : MDifferentiableAt (𝓡 3) (𝓡 3) Φ.symm y := Φ.symm.mdifferentiable (by simp) y
  have h₁ := hd.hasMFDerivAt.comp y hΦ.hasMFDerivAt
  rw [show (fun z => h (Φ.symm z)) = h ∘ Φ.symm from rfl, h₁.mfderiv] at hz
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := ((Φ.symm.mfderivToContinuousLinearEquiv (by simp) y).surjective) v
  exact DFunLike.congr_fun hz w

/-- A diffeomorphism carries compact sides along. -/
theorem IsCompactSide.image (hh : IsCompactSide h) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :
    IsCompactSide fun y => h (Φ.symm y) where
  contMDiff := hh.contMDiff.comp Φ.symm.contMDiff
  regular := fun _ hy => mfderiv_comp_diffeomorph_symm_ne_zero Φ
    (hh.contMDiff.mdifferentiableAt (by simp)) (hh.regular _ hy)
  isCompact := Φ.symm.toHomeomorph.isCompact_preimage.2 hh.isCompact

/-- A diffeomorphism carries spheres that bound balls along. -/
theorem SpheresBoundBalls.image {O : Set M} (hO : SpheresBoundBalls O)
    (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : SpheresBoundBalls (Φ '' O) := by
  intro U f hU hf hreg hsub ⟨ψ⟩
  have hpre : Φ ⁻¹' {y | y ∈ U ∧ f y = 0} = {x | x ∈ Φ ⁻¹' U ∧ f (Φ x) = 0} := rfl
  have hmem : ∀ x, x ∈ {x | x ∈ Φ ⁻¹' U ∧ f (Φ x) = 0} ↔ Φ.toHomeomorph x ∈ {y | y ∈ U ∧ f y = 0} :=
    fun _ => Iff.rfl
  obtain ⟨e, he, he', ht, hS, hB⟩ := hO (Φ ⁻¹' U) (fun x => f (Φ x))
    (hU.preimage Φ.continuous) (hf.comp Φ.contMDiff.contMDiffOn fun x hx => hx)
    (fun x hx hx0 => by
      exact mfderiv_comp_diffeomorph_symm_ne_zero Φ.symm (h := f) (y := x)
        ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (hreg _ hx hx0))
    (fun x hx => by
      obtain ⟨z, hz, hzx⟩ := hsub (show Φ x ∈ {y | y ∈ U ∧ f y = 0} from hx)
      rwa [← Φ.injective hzx])
    ⟨(Φ.toHomeomorph.subtype hmem).trans ψ⟩
  refine ⟨Φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans e, ?_, ?_, ?_, ?_, ?_⟩
  · exact (he.comp Φ.symm.contMDiff.contMDiffOn fun y hy => hy).mono fun y hy => hy.2
  · exact (Φ.contMDiff.comp_contMDiffOn he').mono fun y hy => hy.1
  · ext v
    simp [ht]
  · have : {y | y ∈ U ∧ f y = 0} = Φ '' {x | x ∈ Φ ⁻¹' U ∧ f (Φ x) = 0} := by
      rw [← hpre]
      exact (image_preimage_eq _ Φ.surjective).symm
    rw [this, hS, image_image]
    rfl
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_image_of_mem Φ (hB (mem_image_of_mem _ hv))

variable {O : Set M}

/-- A diffeomorphism carries stages along. -/
theorem IsStage.image (hs : IsStage O h) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :
    IsStage (Φ '' O) fun y => h (Φ.symm y) := by
  have hset : ∀ p : ℝ → Prop, {y | p (h (Φ.symm y))} = Φ '' {x | p (h x)} := fun p => by
    ext y
    exact ⟨fun hy => ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
  refine ⟨hs.isCompactSide.image Φ, ?_, ?_, ?_, ?_, ?_, ?_, fun y hy => ?_⟩
  · rw [hset (0 ≤ ·)]
    exact hs.isConnected.image _ Φ.continuous.continuousOn
  · rw [hset (0 ≤ ·)]
    exact image_mono hs.subset
  · rw [hset (0 < ·)]
    exact hs.spheresBoundBalls.image Φ
  · intro f hf hfO hfS
    obtain ⟨f', hf', hf'S, he⟩ := hs.discsRetreat (Φ.symm ∘ f)
      (Φ.symm.continuous.comp_continuousOn hf)
      (fun z hz => by obtain ⟨x, hx, hxz⟩ := hfO hz; simpa [← hxz] using hx) fun z hz => hfS hz
    exact ⟨Φ ∘ f', Φ.continuous.comp_continuousOn hf', fun z hz => by simpa using hf'S hz,
      fun z hz => by simp [he hz]⟩
  · intro F γ hF hF0 hγ
    let a : C({x // h x = 0}, {y // h (Φ.symm y) = 0}) :=
      ⟨fun x => ⟨Φ x, by simp [x.2]⟩, (Φ.continuous.comp continuous_subtype_val).subtype_mk fun x =>
        show h (Φ.symm (Φ x)) = 0 by simp [x.2]⟩
    let b : C({y // h (Φ.symm y) = 0}, {x // h x = 0}) :=
      ⟨fun y => ⟨Φ.symm y, y.2⟩, (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have h₁ := (hs.hasInjectiveEdge (Φ.symm ∘ F) (b.comp γ) (Φ.symm.continuous.comp_continuousOn hF)
      hF0 fun p => congrArg Φ.symm (hγ p)).comp_right a
    rwa [show a.comp (b.comp γ) = γ from ContinuousMap.ext fun p => Subtype.ext
      (Φ.apply_symm_apply _)] at h₁
  · obtain ⟨x, hx⟩ := hs.nonempty_edge
    exact ⟨Φ x, show h (Φ.symm (Φ x)) = 0 by simpa using hx⟩
  · refine ⟨fun q => (hs.not_sphere (Φ.symm y) hy).false ?_⟩
    refine ((Φ.toHomeomorph.image _).trans (Homeomorph.setCongr ?_)).trans q
    rw [Φ.toHomeomorph.image_connectedComponentIn (show Φ.symm y ∈ {x | h x = 0} from hy),
      hset (· = 0)]
    exact congrArg _ (Φ.apply_symm_apply y)

/-- A stage is a stage in itself. -/
theorem IsStage.self (hs : IsStage O h) : IsStage {x | 0 ≤ h x} h where
  __ := hs
  subset := subset_rfl
  discsRetreat f hf hfO _ := ⟨f, hf, hfO, fun _ _ => rfl⟩

end Canon.Chartwise

end
