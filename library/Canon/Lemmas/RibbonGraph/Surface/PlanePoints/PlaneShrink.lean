/-
Bounded copies of the plane in itself and maps close to the identity on them.
-/
import Canon.Lemmas.RibbonGraph.Surface.Pullback
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.InPlanes
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.PairPlanes
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Morphisms of the plane inside a bounded disc

Shrinking the plane into a bounded disc is isotopic to the identity, so the functor that it
induces is fully faithful and every boundary in the disc is a value of it. On a convex set a map
whose differential is close to the identity is an orientation-preserving embedding.

## Main statements

* `RibbonGraphB.exists_near_id`: maps close to the identity.
* `RibbonGraphB.SkeinCat.isEquivalence_induced_centreShrink`: the induced functor.
* `RibbonGraphB.SkeinCat.exists_centreShrinkInduced_obj_eq`: its values on objects.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

/-- Interpolations of two maps whose differentials are close to the identity on a convex set are
embeddings that keep the orientation. -/
theorem exists_near_id : ∃ δ : ℝ, 0 < δ ∧ ∀ {K : Set (ℝ × ℝ)}, Convex ℝ K →
    ∀ {f g : ℝ × ℝ → ℝ × ℝ}, (∀ q ∈ K, DifferentiableAt ℝ f q) →
    (∀ q ∈ K, DifferentiableAt ℝ g q) →
    (∀ q ∈ K, ‖fderiv ℝ f q - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ < δ) →
    (∀ q ∈ K, ‖fderiv ℝ g q - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ < δ) →
    ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun q => (1 - t) • f q + t • g q) K ∧
      ∀ q ∈ K, 0 < ((1 - t) • fderiv ℝ f q + t • fderiv ℝ g q).det := by
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1
    (isOpen_lt (f := fun _ : ℝ × ℝ →L[ℝ] ℝ × ℝ => (0 : ℝ)) continuous_const
      (g := ContinuousLinearMap.det) ContinuousLinearMap.continuous_det)
    (ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (show (0 : ℝ) < (ContinuousLinearMap.id ℝ (ℝ × ℝ)).det by simp [ContinuousLinearMap.det])
  refine ⟨min δ₁ (1 / 2), lt_min hδ₁ (by norm_num), ?_⟩
  intro K hK f g hf hg hf' hg' t ht
  set I₀ := ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hb : ∀ q ∈ K, ‖(1 - t) • fderiv ℝ f q + t • fderiv ℝ g q - I₀‖ < min δ₁ (1 / 2) := by
    intro q hq
    have h := (convex_ball (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) (min δ₁ (1 / 2)))
      (mem_ball_zero_iff.2 (hf' q hq)) (mem_ball_zero_iff.2 (hg' q hq)) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel _ _)
    have e : (1 - t) • (fderiv ℝ f q - I₀) + t • (fderiv ℝ g q - I₀) =
        (1 - t) • fderiv ℝ f q + t • fderiv ℝ g q - I₀ := by module
    rw [e] at h
    exact mem_ball_zero_iff.1 h
  refine ⟨fun p hp q hq h => ?_, fun q hq => hball (mem_ball_iff_norm.2
    ((hb q hq).trans_le (min_le_left _ _)))⟩
  have key := hK.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun q => (1 - t) • f q + t • g q)
    (f' := fun q => (1 - t) • fderiv ℝ f q + t • fderiv ℝ g q) (φ := I₀) (C := 1 / 2)
    (fun q hq => (((hf q hq).hasFDerivAt.const_smul (1 - t)).add
      ((hg q hq).hasFDerivAt.const_smul t)).hasFDerivWithinAt)
    (fun q hq => (hb q hq).le.trans (min_le_right _ _)) hp hq
  simp only [← show (1 - t) • f p + t • g p = (1 - t) • f q + t • g q from h, sub_self, zero_sub,
    norm_neg, I₀, ContinuousLinearMap.id_apply] at key
  have h0 : ‖q - p‖ ≤ 0 := by linarith [norm_nonneg (q - p)]
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h0)).symm

/-- The shrinking as an embedded plane. -/
def shrinkEmbedding (c : ℝ) : PlaneEmbedding (ℝ × ℝ) where
  toFun := centreShrink c
  contMDiff := contMDiff_centreShrink c
  injective := injective_centreShrink c
  det_pos := det_mfderiv_centreShrink_pos c

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The functor induced by the shrinking. -/
abbrev centreShrinkInduced (c : ℝ) :
    SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C) ⥤ SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) :=
  induced k θ (centreShrink c) (fun _ _ => trivial) (injective_centreShrink c).injOn
    fun p _ => det_mfderiv_centreShrink_pos c p

/-- **Shrinking gives an equivalence.** -/
theorem isEquivalence_induced_centreShrink (c : ℝ) :
    (centreShrinkInduced k θ (C := C) c).IsEquivalence := by
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : ℝ × (ℝ × ℝ) => centreShrink (z.1 * c) z.2) :=
    contDiff_uncurry_centreShrink.contMDiff.comp (((contMDiff_fst (I := 𝓘(ℝ, ℝ))
      (J := 𝓘(ℝ, ℝ × ℝ))).mul contMDiff_const).prodMk_space contMDiff_snd)
  have hf : IsEmbeddingIsotopy (fun t => centreShrink (t * c)) (⊤ : Opens (ℝ × ℝ))
      (⊤ : Opens (ℝ × ℝ)) :=
    { contMDiff := hsm
      mapsTo := fun _ _ _ _ => trivial
      injOn := fun _ _ => (injective_centreShrink _).injOn
      det_pos := fun _ _ p _ => det_mfderiv_centreShrink_pos _ p }
  have e := inducedIsoOfIsotopy k θ (C := C) hf (injective_centreShrink _)
    (injective_centreShrink _) (det_mfderiv_centreShrink_pos _) (det_mfderiv_centreShrink_pos _)
  have h0 : (induced k θ (centreShrink (0 * c)) (fun _ _ => trivial)
      (injective_centreShrink (0 * c)).injOn fun p _ => det_mfderiv_centreShrink_pos (0 * c) p :
        SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C) ⥤ SkeinCat k θ (⊤ : Opens (ℝ × ℝ))) = 𝟭 _ := by
    refine (induced_congr k θ (f := centreShrink (0 * c)) (g := id)
      (W := (⊤ : Opens (ℝ × ℝ))) (by rw [zero_mul, centreShrink_zero]) _ _ _ (fun p _ => trivial)
      Function.injective_id.injOn fun p _ => det_mfderiv_id_pos p).trans ?_
    exact (induced_id k θ (le_refl (⊤ : Opens (ℝ × ℝ))) contMDiff_id Function.injective_id
      det_mfderiv_id_pos
      fun _ _ => trivial).trans (inclusion_le_rfl k θ _)
  refine Functor.isEquivalence_of_iso ((eqToIso h0.symm ≪≫ e).trans ?_)
  exact eqToIso (induced_congr k θ (by rw [one_mul]) _ _ _ _ _ _)

/-- The objects with points in the disc are values of the functor of the shrinking. -/
theorem exists_centreShrinkInduced_obj_eq {c : ℝ}
    (B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C)
    (hB : ∀ a ∈ B.pts, c ^ 2 * centreSq a.1.proj < 1) :
    ∃ A, (centreShrinkInduced k θ c).obj (obj k θ A) = obj k θ B := by
  let B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (shrinkEmbedding c).range C :=
    ⟨B.pts, B.finite, fun a ha => ⟨_, centreShrink_centreExpand (hB a ha)⟩, B.framing_ne_zero,
      B.position_injective⟩
  obtain ⟨A, hA'⟩ := B'.exists_map_eq (U := (⊤ : Opens (ℝ × ℝ))) (shrinkEmbedding c).injective
    (shrinkEmbedding c).det_pos (fun p _ => (shrinkEmbedding c).mem_range p)
    fun q ⟨p, hp⟩ => ⟨p, trivial, hp⟩
  have hA : A.map (centreShrink c) ⊤ (fun _ _ => trivial) (injective_centreShrink c).injOn
      (fun p _ => injective_of_det_pos (det_mfderiv_centreShrink_pos c p)) = B :=
    SurfaceBoundary.ext_pts (congrArg (fun X => X.pts) hA' :)
  exact ⟨A, (induced_obj k θ (centreShrink c) (contMDiff_centreShrink c) (injective_centreShrink c)
    (det_mfderiv_centreShrink_pos c) _ A).trans (congrArg (obj k θ) hA)⟩

end SkeinCat

end RibbonGraphB

end
