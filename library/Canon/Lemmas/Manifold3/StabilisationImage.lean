/-
Heegaard surfaces, stabilisations and ambient isotopies carried along diffeomorphisms.
-/
import Canon.Manifold3.HeegaardSplitting
import Canon.Manifold3.Stabilisation
import Canon.Skein.AmbientIsotopyB
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Images under diffeomorphisms

A diffeomorphism carries smooth handlebodies, smooth Heegaard splittings, Heegaard surfaces,
stabilisations and ambient isotopic subsets to the same, and ambient isotopic subsets are carried
onto one another by a diffeomorphism which moves every subset by an ambient isotopy.

## Main results

* `Manifold3.IsHeegaardSurface.image`, `Manifold3.IsSurfaceStabilisation.image`;
* `Skein.AmbientIsotopic.image`, `Skein.AmbientIsotopic.exists_diffeomorph`;
* `Manifold3.IsSurfaceStabilisation.exists_of_ambientIsotopic`: a stabilisation follows an
  ambient isotopy of the surface.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- A diffeomorphism carries ambient isotopic subsets to ambient isotopic subsets. -/
theorem AmbientIsotopic.image {S T : Set M} (h : AmbientIsotopic I S T) (e : M ≃ₘ⟮I, I⟯ N) :
    AmbientIsotopic I (e '' S) (e '' T) := by
  obtain ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, rfl⟩ := h
  set F := (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr e
  refine ⟨(F.symm.trans Φ).trans F, fun p => ?_, fun x => ?_,
    ⟨e '' K, hK.image e.continuous, fun t x hx => ?_⟩, ?_⟩
  · exact h1 _
  · show F (Φ (0, e.symm x)) = (0, x)
    rw [h0]
    exact Prod.ext rfl (e.apply_symm_apply x)
  · show F (Φ (t, e.symm x)) = (t, x)
    rw [hKΦ t _ fun h => hx ⟨_, h, e.apply_symm_apply x⟩]
    exact Prod.ext rfl (e.apply_symm_apply x)
  · rw [image_image, image_image]
    refine image_congr fun x _ => ?_
    show e (Φ (1, e.symm (e x))).2 = e (Φ (1, x)).2
    rw [e.symm_apply_apply]

/-- Ambient isotopic subsets are carried onto one another by a diffeomorphism which carries each
subset to an ambient isotopic one. -/
theorem AmbientIsotopic.exists_diffeomorph {S T : Set M} (h : AmbientIsotopic I S T) :
    ∃ e : M ≃ₘ⟮I, I⟯ M, e '' S = T ∧ ∀ A, AmbientIsotopic I A (e '' A) := by
  obtain ⟨Φ, h1, h0, hK, rfl⟩ := h
  have hsymm : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← Φ.apply_symm_apply p]
    exact (h1 _).symm
  refine ⟨{ toFun := fun x => (Φ (1, x)).2
            invFun := fun x => (Φ.symm (1, x)).2
            left_inv := fun x => ?_
            right_inv := fun x => ?_
            contMDiff_toFun :=
              contMDiff_snd.comp (Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
            contMDiff_invFun :=
              contMDiff_snd.comp (Φ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) },
    rfl, fun A => ⟨Φ, h1, h0, hK, rfl⟩⟩
  · show (Φ.symm (1, (Φ (1, x)).2)).2 = x
    rw [show ((1 : ℝ), (Φ (1, x)).2) = Φ (1, x) from Prod.ext (h1 (1, x)).symm rfl,
      Φ.symm_apply_apply]
  · show (Φ (1, (Φ.symm (1, x)).2)).2 = x
    rw [show ((1 : ℝ), (Φ.symm (1, x)).2) = Φ.symm (1, x) from Prod.ext (hsymm (1, x)).symm rfl,
      Φ.apply_symm_apply]

end Skein

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {g : ℕ}

/-- A diffeomorphism carries a smooth handlebody to a smooth handlebody. -/
theorem IsSmoothHandlebody.image {H : Set M} (h : IsSmoothHandlebody g H)
    (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : IsSmoothHandlebody g (e '' H) := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  exact ⟨e ∘ f, fun q => IsLocalDiffeomorphAt.comp (𝓡 3) N (hf q) (e.isLocalDiffeomorph _),
    fun a ha b hb hab => hinj ha hb (e.injective hab), image_comp e f _⟩

/-- A diffeomorphism carries a smooth Heegaard splitting to a smooth Heegaard splitting. -/
theorem IsSmoothHeegaardSplitting.image {H₁ H₂ : Set M}
    (h : IsSmoothHeegaardSplitting g H₁ H₂) (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :
    IsSmoothHeegaardSplitting g (e '' H₁) (e '' H₂) where
  isSmoothHandlebody_fst := h.isSmoothHandlebody_fst.image e
  isSmoothHandlebody_snd := h.isSmoothHandlebody_snd.image e
  union_eq_univ := by
    rw [← image_union, h.union_eq_univ, image_univ]
    exact e.surjective.range_eq
  inter_eq_frontier_fst := by
    rw [← image_inter (f := ⇑e) e.injective, h.inter_eq_frontier_fst]
    exact e.toHomeomorph.image_frontier H₁
  inter_eq_frontier_snd := by
    rw [← image_inter (f := ⇑e) e.injective, h.inter_eq_frontier_snd]
    exact e.toHomeomorph.image_frontier H₂

/-- A diffeomorphism carries a Heegaard surface to a Heegaard surface. -/
theorem IsHeegaardSurface.image {S : Set M} (h : IsHeegaardSurface g S)
    (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : IsHeegaardSurface g (e '' S) := by
  obtain ⟨H₁, H₂, hs, rfl⟩ := h
  exact ⟨_, _, hs.image e, (image_inter e.injective).symm⟩

/-- A diffeomorphism carries a stabilisation to a stabilisation. -/
theorem IsStabilisation.image {H₁ H₂ K₁ K₂ : Set M} (h : IsStabilisation H₁ H₂ K₁ K₂)
    (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : IsStabilisation (e '' H₁) (e '' H₂) (e '' K₁) (e '' K₂) := by
  obtain ⟨φ, χ, hχ, hχ', hχ0, hχ1, hφ, hinj, h₁, h₂, rfl, rfl⟩ := h
  refine ⟨e ∘ φ, χ, hχ, hχ', hχ0, hχ1,
    fun q => IsLocalDiffeomorphAt.comp (𝓡 3) N (hφ q) (e.isLocalDiffeomorph _),
    e.injective.comp hinj, ?_, ?_, ?_, ?_⟩
  · rw [preimage_comp, preimage_image_eq (f := ⇑e) _ e.injective, h₁]
  · rw [preimage_comp, preimage_image_eq (f := ⇑e) _ e.injective, h₂]
  · rw [image_union, image_comp]
  · show e.toHomeomorph '' closure _ = _
    rw [e.toHomeomorph.image_closure, e.toHomeomorph.image_compl]
    rfl

/-- A diffeomorphism carries a stabilised surface to a stabilised surface. -/
theorem IsSurfaceStabilisation.image {S T : Set M} (h : IsSurfaceStabilisation S T)
    (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : IsSurfaceStabilisation (e '' S) (e '' T) := by
  obtain ⟨g, H₁, H₂, K₁, K₂, hs, rfl, hK, rfl⟩ := h
  exact ⟨g, _, _, _, _, hs.image e, (image_inter e.injective).symm, hK.image e,
    (image_inter e.injective).symm⟩

/-- A surface ambient isotopic to a Heegaard surface is a Heegaard surface of the same genus. -/
theorem IsHeegaardSurface.of_ambientIsotopic {S S' : Set M} (h : IsHeegaardSurface g S)
    (hS : Skein.AmbientIsotopic (𝓡 3) S S') : IsHeegaardSurface g S' := by
  obtain ⟨e, rfl, -⟩ := hS.exists_diffeomorph
  exact h.image e

/-- A stabilisation of a surface gives one of every surface ambient isotopic to it, ambient
isotopic to the first. -/
theorem IsSurfaceStabilisation.exists_of_ambientIsotopic {S S' T : Set M}
    (h : IsSurfaceStabilisation S T) (hS : Skein.AmbientIsotopic (𝓡 3) S S') :
    ∃ T', IsSurfaceStabilisation S' T' ∧ Skein.AmbientIsotopic (𝓡 3) T T' := by
  obtain ⟨e, rfl, he⟩ := hS.exists_diffeomorph
  exact ⟨e '' T, h.image e, he T⟩

end Manifold3

end
