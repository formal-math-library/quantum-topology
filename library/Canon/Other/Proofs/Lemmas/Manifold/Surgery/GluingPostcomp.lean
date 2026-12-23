import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# A surgery gluing followed by a diffeomorphism

An orientation-preserving diffeomorphism of the surgered manifold carries a gluing to a gluing on
the same tubes.

## Main results

* `Canon.IsFramedSurgeryGluing.postcomp_diffeomorph`
* `Canon.Link.IsSurgeryGluing.postcomp_diffeomorph`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Canon.IsFramedSurgeryGluing

variable {M N N' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
  {o : ManifoldOrientation (𝓡 3) M} {o₁ : ManifoldOrientation (𝓡 3) N}
  {o₂ : ManifoldOrientation (𝓡 3) N'} {ι : Type*} {τ : ι → Circle × ℂ → M}
  {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- The gluing followed by an orientation-preserving diffeomorphism is a gluing. -/
theorem postcomp_diffeomorph (h : IsFramedSurgeryGluing o o₁ τ σ ψ) (D : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N')
    (hD : IsOrientationPreserving o₁ o₂ D) :
    IsFramedSurgeryGluing o o₂ τ (fun i => D ∘ σ i) (D ∘ ψ) := by
  have hc : ∀ i, coreCircle (D ∘ σ i) = D '' coreCircle (σ i) := fun i => by
    simp only [coreCircle, ← range_comp]
    rfl
  exact
    { link := h.link
      newTube_isOpenEmbedding := fun i =>
        D.toHomeomorph.isOpenEmbedding.comp (h.newTube_isOpenEmbedding i)
      newTube_isLocalDiffeomorph := fun i q =>
        (h.newTube_isLocalDiffeomorph i q).comp _ _ (D.isLocalDiffeomorph _)
      newTube_disjoint := fun i j hij => by
        simp only [hc]
        exact (disjoint_image_iff D.injective).2 (h.newTube_disjoint hij)
      contMDiffOn := D.contMDiff.comp_contMDiffOn h.contMDiffOn
      injOn := D.injective.comp_injOn h.injOn
      image_compl := by
        rw [image_comp, h.image_compl, image_compl_eq (f := ⇑D) D.bijective, image_iUnion]
        simp only [hc]
      orientation := fun p hp => by
        have hp' : p ∈ (⋃ i, coreCircle (τ i))ᶜ := fun hm => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 hm
          exact hp i hi
        have hD' : PreservesOrientationAt o₁ o₂ D (ψ p) := hD _
        exact hD'.comp (h.preservesOrientationAt hp') (D.contMDiff.mdifferentiableAt (by simp))
          ((h.contMDiffOn.contMDiffAt (h.isOpen_compl_core.mem_nhds
            hp')).mdifferentiableAt (by simp))
      gluing := fun i z x hx => congrArg D (h.gluing i z x hx) }

end Canon.IsFramedSurgeryGluing

namespace Canon.Link.IsSurgeryGluing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A gluing on a link followed by an orientation-preserving diffeomorphism is a gluing on the
same tubes. -/
theorem postcomp_diffeomorph (h : L.IsSurgeryGluing o τ ψ σ) (D : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (hD : IsOrientationPreserving o o' D) :
    L.IsSurgeryGluing o' τ (D ∘ ψ) fun i => D ∘ σ i where
  tubes := h.tubes
  exterior_localDiffeomorph q hq :=
    (h.exterior_localDiffeomorph q hq).comp _ _ (D.isLocalDiffeomorph _)
  exterior_injective := D.injective.comp_injOn h.exterior_injective
  exterior_oriented x hx := by
    have hsph : toSphereThree x ∉ L.sphereImage := fun ⟨y, hy, hyx⟩ => hx (by
      rwa [← ofSphereThree_toSphereThree x, ← hyx, ofSphereThree_toSphereThree])
    have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree) x :=
      ((h.exterior_localDiffeomorph _ hsph).mdifferentiableAt (by simp)).comp x
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    obtain ⟨hr, hp⟩ := hD (ψ (toSphereThree x))
    have h' := (hp _).1 (h.exterior_oriented x hx)
    have hcomp : differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ((D ∘ ψ) ∘ toSphereThree) x =
        (differential (𝓡 3) (𝓡 3) D (ψ (toSphereThree x))).comp
          (differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree) x) :=
      mfderiv_comp x (D.mdifferentiable (by simp) _) hd
    rw [hcomp]
    exact h'
  solid_localDiffeomorph i q :=
    (h.solid_localDiffeomorph i q).comp _ _ (D.isLocalDiffeomorph _)
  solid_periodic i t z := congrArg D (h.solid_periodic i t z)
  gluing i t u r hr := congrArg D (h.gluing i t u r hr)
  core_eq_imp i j s t hst := h.core_eq_imp i j s t (D.injective hst)
  core_notMem i t := fun ⟨q, hq, hqt⟩ => h.core_notMem i t ⟨q, hq, D.injective hqt⟩
  cover y := by
    obtain ⟨z, rfl⟩ := D.surjective y
    rcases h.cover z with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
    exacts [.inl ⟨q, hq, rfl⟩, .inr ⟨i, t, rfl⟩]

end Canon.Link.IsSurgeryGluing

end
