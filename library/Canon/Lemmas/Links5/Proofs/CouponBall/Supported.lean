/-
Diffeomorphisms of space from families of compact support.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Diffeomorphisms of space from supported families

The last stage of a family of diffeomorphisms of a vector space with compact support gives, read
through an open embedding in space, a diffeomorphism of space which keeps the orientation.

## Main results

* `Links5.exists_diffeomorph_of_isSupportedFamily`
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Links5

open Canon (IsOrientationPreserving PreservesOrientationAt standardOrientation extendById
  extendById_apply extendById_of_notMem contMDiff_extendById)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A smooth injective map of a vector space into space with bijective differentials is an open
embedding. -/
theorem isOpenEmbedding_of_bijective_fderiv {φ : V → EuclideanSpace ℝ (Fin 3)}
    (hφ : ContDiff ℝ ∞ φ) (hinj : Injective φ) (hbij : ∀ q, Bijective (fderiv ℝ φ q)) :
    Topology.IsOpenEmbedding φ := by
  refine .of_continuous_injective_isOpenMap hφ.continuous hinj fun U hU => ?_
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  let L : V ≃L[ℝ] E3 := (LinearEquiv.ofBijective (fderiv ℝ φ q).toLinearMap
    (hbij q)).toContinuousLinearEquiv
  have hL : HasStrictFDerivAt φ (L : V →L[ℝ] E3) q :=
    hφ.contDiffAt.hasStrictFDerivAt (by simp)
  rw [← hL.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (hU.mem_nhds hq)

/-- **The last stage of a supported family, read through an open embedding, is a diffeomorphism of
space** which keeps the orientation and fixes all points far from the image. -/
theorem exists_diffeomorph_of_isSupportedFamily {φ : V → EuclideanSpace ℝ (Fin 3)}
    (hφ : ContDiff ℝ ∞ φ) (hinj : Injective φ) (hbij : ∀ q, Bijective (fderiv ℝ φ q))
    {Θ : ℝ → V → V} {O : Set V} (hΘ : Manifold.IsSupportedFamily O Θ) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) Ψ ∧
      (∀ q, Ψ (φ q) = φ (Θ 1 q)) ∧
      ∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ x ∉ φ '' C, Ψ x = x := by
  obtain ⟨h1, -, ⟨Θ', h2, hinv⟩, C, hC, hCO, hid⟩ := hΘ
  have hid' : ∀ t, ∀ x ∉ C, Θ' t x = x := fun t x hx => by
    have := (hinv t x).1
    rwa [hid t x hx] at this
  have hemb := isOpenEmbedding_of_bijective_fderiv hφ hinj hbij
  have hb : ∀ q, Bijective (mfderiv 𝓘(ℝ, V) (𝓡 3) φ q) := fun q => by
    rw [mfderiv_eq_fderiv]
    exact hbij q
  have hs : ∀ {g : ℝ → V → V}, ContDiff ℝ ∞ (uncurry g) → (∀ s, ∀ q ∉ C, g s q = q) →
      ContMDiff (𝓡 3) (𝓡 3) ∞ (extendById φ (g 1)) := fun hg hgC =>
    (contMDiff_extendById hφ.contMDiff hemb hb hg hC hgC).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hl : ∀ {g g' : ℝ → V → V}, (∀ s q, g s (g' s q) = q) → ∀ x : E3,
      extendById φ (g 1) (extendById φ (g' 1) x) = x := fun {g g'} h x => by
    by_cases hx : x ∈ range φ
    · obtain ⟨q, rfl⟩ := hx
      rw [extendById_apply hinj, extendById_apply hinj, h]
    · simp only [extendById, extend_apply' _ _ _ hx, id]
  let Ψ : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toFun := extendById φ (Θ 1)
      invFun := extendById φ (Θ' 1)
      left_inv := hl fun s q => (hinv s q).1
      right_inv := hl fun s q => (hinv s q).2
      contMDiff_toFun := hs h1 hid
      contMDiff_invFun := hs h2 hid' }
  have hΨ : ∀ x ∉ φ '' C, Ψ x = x := fun x hx => extendById_of_notMem (s := 1) hemb hid hx
  have hCc : IsCompact (φ '' C) := hC.image hφ.continuous
  refine ⟨Ψ, fun x => ?_, extendById_apply hinj (Θ 1), C, hC, hCO, hΨ⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∉ φ '' C := by
    by_contra h
    push Not at h
    exact noncompact_univ E3 (eq_univ_of_forall h ▸ hCc)
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (Ψ.contMDiff y).of_le (by simp))
    (fun y _ => (Ψ.mfderivToContinuousLinearEquiv (by simp) y).bijective) (mem_univ x₀)
    ((Canon.preservesOrientationAt_id _).congr ?_) (mem_univ x)
  filter_upwards [hCc.isClosed.isOpen_compl.mem_nhds hx₀] with y hy using hΨ y hy

end Links5

end
