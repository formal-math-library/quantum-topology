import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CollarLift
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.GluedManifolds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changing a gluing map by an isotopy

Pushing an isotopy of the surface into the collar shows that following the gluing map by the end
of an isotopy does not change the glued manifold.

## Main results

* `Canon.IsGluedAlong.isSurgeryEquivalent_of_isotopy`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [Nonempty F]
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
  [IsManifold (𝓡 3) ∞ A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B]
  [IsManifold (𝓡 3) ∞ B]
  {oA : ManifoldOrientation (𝓡 3) A} {oB : ManifoldOrientation (𝓡 3) B}
  {CA : F × ℝ → A} {CB : F × ℝ → B} {M N : ClosedOrientedManifold 3}

/-- The collar with the isotopy pushed into it between the times `0` and `1`. -/
def collarIsotopy (Φ : ℝ → (F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F))
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × F => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × F => (Φ p.1).symm p.2) :
    (F × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (F × ℝ) where
  toFun q := (Φ (Real.smoothTransition q.2) q.1, q.2)
  invFun q := ((Φ (Real.smoothTransition q.2)).symm q.1, q.2)
  left_inv q := by simp
  right_inv q := by simp
  contMDiff_toFun := (hΦ.comp
    ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk
      contMDiff_snd
  contMDiff_invFun := (hΦ'.comp
    ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk
      contMDiff_snd

omit [Nonempty F] in
/-- Compactly supported isotopies give diffeomorphisms whose lifts to the collar preserve
orientations. -/
theorem IsCompactlyIsotopicToId.exists_collar_isotopy (hA : IsCollar CA) {h : F → F}
    (hh : IsCompactlyIsotopicToId (𝓡 2) h) :
    ∃ (T : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (D : A → A), ⇑T = h ∧
      (∀ q : F × ℝ, PreservesOrientationAt oA oA (collarLift CA (Prod.map T id)) (CA q)) ∧
      Bijective D ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ D ∧
      (∀ a, PreservesOrientationAt oA oA D a) ∧
      ∀ p t, 1 ≤ t → D (CA (p, t)) = CA (h p, t) := by
  obtain ⟨Φ, hΦ, hΦ', h0, h1, -⟩ := hh
  set G := collarIsotopy Φ hΦ hΦ'
  have hG : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ G := G.isLocalDiffeomorph
  have hlow : ∀ q : F × ℝ, q.2 < 0 → G q = q := fun q hq => by
    change (Φ (Real.smoothTransition q.2) q.1, q.2) = q
    rw [Real.smoothTransition.zero_of_nonpos hq.le, h0]
  have hline : ∀ p : F, IsPreconnected ({p} ×ˢ (univ : Set ℝ)) := fun p =>
    isPreconnected_singleton.prod isPreconnected_univ
  have hor : ∀ q, PreservesOrientationAt oA oA (collarLift CA G) (CA q) := fun q =>
    hA.preservesOrientationAt_collarLift oA (hline q.1) (fun p _ => hG p)
      (q₀ := (q.1, -1)) ⟨rfl, mem_univ _⟩ (by
        filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds
          (show ((q.1, -1) : F × ℝ).2 ∈ Iio (0 : ℝ) by norm_num)] with y hy using hlow y hy)
      (q := q) ⟨rfl, mem_univ _⟩
  refine ⟨Φ 1, collarLift CA G, h1, fun q => ?_, hA.bijective_collarLift G.bijective,
    hA.isLocalDiffeomorph_collarLift hG hlow, fun a => ?_, fun p t ht => ?_⟩
  · have hT : ∀ y, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
        (Prod.map (Φ 1) id : F × ℝ → F × ℝ) y :=
      ((Φ 1).prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph
    -- high in the collar the product map is the pushed isotopy
    have heq : collarLift CA (Prod.map (Φ 1) id) =ᶠ[𝓝 (CA (q.1, 2))] collarLift CA G := by
      filter_upwards [hA.isOpenEmbedding.isOpenMap.image_mem_nhds
        ((isOpen_Ioi.preimage continuous_snd).mem_nhds
          (show ((q.1, 2) : F × ℝ).2 ∈ Ioi (1 : ℝ) by norm_num))]
      rintro _ ⟨⟨p, t⟩, ht : 1 < t, rfl⟩
      rw [hA.collarLift_apply, hA.collarLift_apply]
      change CA (Φ 1 p, t) = CA (Φ (Real.smoothTransition t) p, t)
      rw [Real.smoothTransition.one_of_one_le ht.le]
    have hd : ∀ y ∈ CA '' ({q.1} ×ˢ univ), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (collarLift CA (Prod.map (Φ 1) id)) y := by
      rintro _ ⟨y, -, rfl⟩
      exact hA.isLocalDiffeomorphAt_collarLift (hT y)
    exact PreservesOrientationAt.of_isPreconnected
      ((hline q.1).image CA hA.isOpenEmbedding.continuous.continuousOn)
      (fun y hy => (hd y hy).contMDiffAt.of_le (by simp))
      (fun y hy => bijective_differential (hd y hy) (by simp))
      (mem_image_of_mem CA (show (q.1, (2 : ℝ)) ∈ ({q.1} ×ˢ univ : Set (F × ℝ)) from
        ⟨rfl, mem_univ _⟩))
      ((hor _).congr heq) (mem_image_of_mem CA ⟨rfl, mem_univ _⟩)
  · by_cases ha : a ∈ range CA
    · obtain ⟨q, rfl⟩ := ha
      exact hor q
    · exact (preservesOrientationAt_id a).congr (hA.collarLift_eventuallyEq_id hlow ha)
  · rw [hA.collarLift_apply]
    change CA (Φ (Real.smoothTransition t) p, t) = CA (h p, t)
    rw [Real.smoothTransition.one_of_one_le ht, h1]

/-- Following the gluing map by the end of a compactly supported isotopy gives an equivalent
manifold. -/
theorem IsGluedAlong.isSurgeryEquivalent_of_isotopy (hA : IsCollar CA) (hB : IsCollar CB)
    {φ h : F → F} (hh : IsCompactlyIsotopicToId (𝓡 2) h) (hM : IsGluedAlong M oA oB CA CB φ)
    (hN : IsGluedAlong N oA oB CA CB (h ∘ φ)) : IsSurgeryEquivalent M N := by
  obtain ⟨T, D, -, -, hDb, hDl, hDo, hD⟩ := hh.exists_collar_isotopy (oA := oA) hA
  exact hM.isSurgeryEquivalent_of_comparison hB hN hDb hDl hDo (c := 1)
    fun p t ht => hD (φ p) t ht

end Canon
