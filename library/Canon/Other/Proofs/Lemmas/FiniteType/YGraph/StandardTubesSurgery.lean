import Canon.Other.Proofs.FiniteType.HomologySphere.YGraph
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SurgeryUnique
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation

/-!
# Surgery on Y-graphs does not depend on the standard tubes

Two standard tubes about one curve of the Y-graph link are Seifert framed in space, so near the
curve they differ by a diffeomorphism of the solid torus with compact support and a reversal. The
Y-graphs carry this into the manifold.

## Main results

* `Canon.IsYGraphFamily.isFramedSurgery_standardTubes`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o₁ : ManifoldOrientation (𝓡 3) N}

/-- Standard tubes, read in the sphere, are Seifert framed. -/
private theorem isSeifertFramedTube_toSphereThree {K : Set (EuclideanSpace ℝ (Fin 3))}
    {θ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertFramedTube (standardOrientation 3) K θ) :
    IsSeifertFramedTube OrientedHomologySphere.sphere.orientation (toSphereThree '' K)
        (toSphereThree ∘ θ) := by
  obtain ⟨hθ, hl⟩ := h
  have hc : coreCircle (toSphereThree ∘ θ) = toSphereThree '' K := by
    rw [← hθ.range_core, coreCircle, ← range_comp]
    rfl
  refine ⟨hc ▸ hθ.comp_of_subset (subset_univ _) isOpenEmbedding_toSphereThree.injective.injOn
    (fun p _ => CircleSurgery.isLocalDiffeomorphAt_toSphereThree p)
    (fun p _ => preservesOrientationAt_toSphereThree p), ?_⟩
  let g : C(↥Kᶜ, ↥(toSphereThree '' K)ᶜ) :=
    ⟨fun x => ⟨toSphereThree x, fun hx =>
      x.2 (isOpenEmbedding_toSphereThree.injective.mem_set_image.1 hx)⟩,
      (continuous_toSphereThree.comp continuous_subtype_val).subtype_mk _⟩
  exact hl.comp g

/-- Surgeries on the images of two families of standard tubes under disjoint Y-graphs give the
same manifolds. -/
theorem IsYGraphFamily.isFramedSurgery_standardTubes {ι : Type} [Finite ι]
    {e : ι → EuclideanSpace ℝ (Fin 3) → M} (he : IsYGraphFamily o e)
    {θ θ' : Bool × Fin 3 → Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hθ : IsStandardYGraphTubes θ) (hθ' : IsStandardYGraphTubes θ')
    (h : IsFramedSurgery o o₁ fun x : ι × Bool × Fin 3 => e x.1 ∘ θ x.2) :
    IsFramedSurgery o o₁ fun x : ι × Bool × Fin 3 => e x.1 ∘ θ' x.2 := by
  choose R D δ hδ hR hRθ hD heq using fun c =>
    (isSeifertFramedTube_toSphereThree (hθ'.1 c).1).exists_germ_eq_near
      (isSeifertFramedTube_toSphereThree (hθ.1 c).1)
  have heq' : ∀ c q, ‖q.2‖ < δ c → θ' c (D c q) = θ c (R c q) := fun c q hq =>
    isOpenEmbedding_toSphereThree.injective (heq c q hq)
  obtain ⟨σ, ψ, g⟩ := h
  have hinj : ∀ i, InjOn (e i) yGraphDomain := fun i p hp q hq h =>
    congrArg Subtype.val ((he.yGraph i).isOpenEmbedding.injective
      (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h)
  have htube : ∀ (i : ι) {K : Set (EuclideanSpace ℝ (Fin 3))}
      {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}, IsOrientedTube (standardOrientation 3) K τ →
      range τ ⊆ yGraphDomain → IsOrientedTube o (coreCircle (e i ∘ τ)) (e i ∘ τ) :=
    fun i K τ hτ hsub => hτ.comp_of_subset hsub (hinj i) (he.yGraph i).isLocalDiffeomorphAt
      (he.yGraph i).orientation
  have hdisj : ∀ {η : Bool × Fin 3 → Circle × ℂ → EuclideanSpace ℝ (Fin 3)},
      (∀ c, range (η c) ⊆ yGraphDomain) →
      (Pairwise fun c d => Disjoint (range (η c)) (range (η d))) →
      Pairwise fun x y : ι × Bool × Fin 3 =>
        Disjoint (range (e x.1 ∘ η x.2)) (range (e y.1 ∘ η y.2)) := fun {η} hsub hd x y hxy => by
    simp only [range_comp]
    by_cases hi : x.1 = y.1
    · rw [← hi]
      exact disjoint_image_image fun a ha b hb hab =>
        (hd fun hc => hxy (Prod.ext hi hc)).ne_of_mem ha hb
          (hinj x.1 (hsub _ ha) (hsub _ hb) hab)
    · exact (he.disjoint hi).mono (image_mono (hsub _)) (image_mono (hsub _))
  have hl' : IsFramedLinkTubes o fun x : ι × Bool × Fin 3 => e x.1 ∘ θ' x.2 :=
    ⟨fun x => htube _ (hθ'.1 x.2).1.1 (hθ'.1 x.2).2, hdisj (fun c => (hθ'.1 c).2) hθ'.2,
      inferInstance⟩
  have hR0 : ∀ c q, (R c q).2 = 0 ↔ q.2 = 0 := fun c => by
    rcases hR c with e | e <;> rw [e]
    · exact fun _ => Iff.rfl
    · exact fun q => by simp [tubeReversal_apply]
  have hRex : ∀ c q, q.2 ≠ 0 → R c (exchangeCircles q) = exchangeCircles (R c q) := fun c => by
    rcases hR c with e | e <;> rw [e]
    · exact fun _ _ => rfl
    · exact fun q hq => tubeReversal_exchangeCircles hq
  have hRr : ∀ c, range (θ c ∘ R c) = range (θ c) := fun c =>
    (R c).surjective.range_comp (θ c)
  have hoR : ∀ c, IsOrientedTube (standardOrientation 3) (coreCircle (θ c ∘ R c)) (θ c ∘ R c) :=
    fun c => by
    rcases hR c with e | e <;> rw [e]
    · have h := (hθ.1 c).1.1
      rwa [← h.range_core] at h
    · exact (hθ.1 c).1.1.comp_tubeReversal
  have hlR : IsFramedLinkTubes o fun x : ι × Bool × Fin 3 => e x.1 ∘ θ x.2 ∘ R x.2 :=
    ⟨fun x => htube _ (hoR x.2) ((hRr _).subset.trans (hθ.1 x.2).2),
      hdisj (η := fun c => θ c ∘ R c) (fun c => (hRr c).subset.trans (hθ.1 c).2)
        fun c d hcd => by simp only [hRr]; exact hθ.2 hcd, inferInstance⟩
  obtain ⟨Φ, hΦ, hΦτ, -⟩ := hl'.exists_diffeomorph_supported (fun x => D x.2) fun x => hD x.2
  have hlΦ : IsFramedLinkTubes o fun x : ι × Bool × Fin 3 => Φ ∘ e x.1 ∘ θ' x.2 :=
    ⟨fun x => (hl'.tube x).comp_of_subset (subset_univ _) Φ.injective.injOn
      (fun p _ => Φ.isLocalDiffeomorph p) fun p _ => hΦ p,
      fun x y hxy => by
        show Disjoint _ _
        simp only [range_comp Φ]
        exact (disjoint_image_iff Φ.injective).2 (hl'.disjoint hxy),
      inferInstance⟩
  have g₁ := g.precomp (fun x => R x.2) (fun x => R x.2) hlR (fun x => hR0 x.2) (fun x => hR0 x.2)
    fun x => hRex x.2
  obtain ⟨σ₂, g₂⟩ := g₁.of_germ hlΦ (δ := fun x => δ x.2) (fun x => hδ x.2) fun x q hq => by
    show Φ (e x.1 (θ' x.2 q)) = e x.1 (θ x.2 (R x.2 q))
    rw [← heq' _ _ hq]
    exact hΦτ x q
  have hΦ' : IsOrientationPreserving o o Φ.symm := fun p => by
    have h' : PreservesOrientationAt o o Φ (Φ.symm p) := hΦ _
    refine h'.of_comp_left ?_ (Φ.contMDiff.mdifferentiableAt (by simp))
      (Φ.symm.contMDiff.mdifferentiableAt (by simp))
    exact (preservesOrientationAt_id p).congr (.of_forall Φ.apply_symm_apply)
  have e' : (fun x : ι × Bool × Fin 3 => Φ.symm ∘ (Φ ∘ e x.1 ∘ θ' x.2)) =
      fun x => e x.1 ∘ θ' x.2 :=
    funext fun x => funext fun q => Φ.symm_apply_apply _
  exact ⟨_, _, e' ▸ g₂.comp_diffeomorph Φ.symm hΦ'⟩

end Canon

end
