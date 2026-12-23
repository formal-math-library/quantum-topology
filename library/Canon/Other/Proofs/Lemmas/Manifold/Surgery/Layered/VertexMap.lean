import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph

/-!
# Diffeomorphisms acting on cut systems, and composites of words

A diffeomorphism carries a maximal cut system to a maximal cut system and steps to steps of the
same kind; isotopy steps form an equivalence relation.

## Main definitions

* `CutVertex.map x φ`: the image of a system under a diffeomorphism.

## Main results

* `CutVertex.IsIsotopyStep.map`, `.trans`, `.symm`; `CutVertex.IsNeutralStep.map`
* `TwistWord.toDiffeomorph_append`, `TwistWord.toDiffeomorph_reverse`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A conjugate of a map isotopic to the identity is isotopic to the identity. -/
theorem IsCompactlyIsotopicToId.conj {F' : Type} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] {h : F → F}
    (hh : IsCompactlyIsotopicToId (𝓡 2) h) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') :
    IsCompactlyIsotopicToId (𝓡 2) (φ ∘ h ∘ φ.symm) := by
  obtain ⟨Φ, hΦ, hΦ', h0, rfl, K, hK, hfix⟩ := hh
  refine ⟨fun t => φ.symm.trans ((Φ t).trans φ),
    φ.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk (φ.symm.contMDiff.comp contMDiff_snd))),
    φ.contMDiff.comp (hΦ'.comp (contMDiff_fst.prodMk (φ.symm.contMDiff.comp contMDiff_snd))),
    fun x => ?_, rfl, φ '' K, hK.image φ.contMDiff.continuous, fun t x hx => ?_⟩
  · change φ (Φ 0 (φ.symm x)) = x
    rw [h0, φ.apply_symm_apply]
  · change φ (Φ t (φ.symm x)) = x
    rw [hfix t _ fun hm => hx ⟨_, hm, φ.apply_symm_apply x⟩, φ.apply_symm_apply]

namespace TwistWord

variable [T2Space F]

/-- The composite of two words in a row is that of the second after that of the first. -/
theorem toDiffeomorph_append (u v : List (SignedBand F)) (p : F) :
    toDiffeomorph (u ++ v) p = toDiffeomorph v (toDiffeomorph u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih => exact ih (b.twist p)

/-- The reversed word of inverse letters gives the inverse diffeomorphism. -/
theorem toDiffeomorph_reverse (s : List (SignedBand F)) (p : F) :
    toDiffeomorph (s.reverse.map SignedBand.inverse) p = (toDiffeomorph s).symm p := by
  induction s generalizing p with
  | nil => rfl
  | cons b s ih =>
    rw [List.reverse_cons, List.map_append, toDiffeomorph_append, ih]
    change bandTwist b.isAnnularBand ((-b.sign : ℤˣ) : ℤ) ((toDiffeomorph s).symm p) =
      b.twist.symm ((toDiffeomorph s).symm p)
    rw [Units.val_neg]
    rfl

end TwistWord

namespace CutVertex

variable {n : ℕ}

/-- The image of a maximal cut system under a diffeomorphism. -/
def map {F' : Type} [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
    (x : CutVertex n F) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') : CutVertex n F' where
  curve i := (x.curve i).mapDiffeomorph φ
  isCutSystem := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · simp only [SimpleClosedCurve.range_mapDiffeomorph]
      exact disjoint_image_of_injective φ.injective (x.isCutSystem.1 hij)
    · simp only [SimpleClosedCurve.range_mapDiffeomorph, ← image_iUnion]
      rw [← image_compl_eq (f := ⇑φ) φ.bijective]
      exact x.isCutSystem.2.image φ φ.contMDiff.continuous.continuousOn
  maximal γ hγ hpre := by
    refine x.maximal (γ.mapDiffeomorph φ.symm) (fun i => disjoint_left.2 fun p hp hp' => ?_) ?_
    · obtain ⟨t, rfl⟩ := hp'
      refine disjoint_left.1 (hγ i) ?_ ⟨t, (φ.apply_symm_apply (γ t)).symm⟩
      rw [SimpleClosedCurve.range_mapDiffeomorph]
      exact mem_image_of_mem φ hp
    · convert hpre.image φ.symm φ.symm.contMDiff.continuous.continuousOn using 1
      simp only [SimpleClosedCurve.range_mapDiffeomorph, ← image_iUnion]
      rw [image_sdiff (f := ⇑φ.symm) φ.symm.injective,
        image_compl_eq (f := ⇑φ.symm) φ.symm.bijective, image_image]
      simp only [Diffeomorph.symm_apply_apply, image_id']

/-- The points of the curves of the image. -/
@[simp] theorem range_map_curve {F' : Type} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
    (x : CutVertex n F) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') (i : Fin n) :
    ((x.map φ).curve i).range = φ '' (x.curve i).range :=
  SimpleClosedCurve.range_mapDiffeomorph _ φ

namespace IsIsotopyStep

variable {x y z : CutVertex n F}

/-- Systems with the same sets of points, up to numbering, are an isotopy step apart. -/
theorem of_range_eq (σ : Equiv.Perm (Fin n))
    (h : ∀ i, (x.curve i).range = (y.curve (σ i)).range) : x.IsIsotopyStep y :=
  ⟨id, σ, (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId,
    fun i => by rw [image_id, h]⟩

/-- A system is an isotopy step from itself. -/
protected theorem refl (x : CutVertex n F) : x.IsIsotopyStep x :=
  of_range_eq (Equiv.refl _) fun _ => rfl

/-- Isotopy steps compose. -/
protected theorem trans (h₁ : x.IsIsotopyStep y) (h₂ : y.IsIsotopyStep z) : x.IsIsotopyStep z := by
  obtain ⟨h, σ, hh, hxy⟩ := h₁
  obtain ⟨k, τ, hk, hyz⟩ := h₂
  refine ⟨k ∘ h, σ.trans τ,
    (hk.isIsotopicToIdIn_univ.comp hh.isIsotopicToIdIn_univ).isCompactlyIsotopicToId,
    fun i => ?_⟩
  rw [image_comp, hxy, hyz]
  rfl

/-- Isotopy steps may be reversed. -/
protected theorem symm (h₁ : x.IsIsotopyStep y) : y.IsIsotopyStep x := by
  obtain ⟨h, σ, hh, hxy⟩ := h₁
  obtain ⟨g, hg, hl, -⟩ := hh.isIsotopicToIdIn_univ.exists_inverse
  refine ⟨g, σ.symm, hg.isCompactlyIsotopicToId, fun i => ?_⟩
  have := hxy (σ.symm i)
  rw [Equiv.apply_symm_apply] at this
  rw [← this, hl.image_image]

/-- Diffeomorphisms carry isotopy steps to isotopy steps. -/
protected theorem map {F' : Type} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
    (h₁ : x.IsIsotopyStep y) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') :
    (x.map φ).IsIsotopyStep (y.map φ) := by
  obtain ⟨h, σ, hh, hxy⟩ := h₁
  refine ⟨φ ∘ h ∘ φ.symm, σ, hh.conj φ, fun i => ?_⟩
  simp only [range_map_curve, ← hxy i, image_image, comp_apply, φ.symm_apply_apply]

end IsIsotopyStep

/-- Diffeomorphisms carry disjoint steps to disjoint steps. -/
theorem IsDisjointStepAt.map {F' : Type} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
    {x y : CutVertex n F} {i : Fin n} (h : IsDisjointStepAt i x y) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') :
    IsDisjointStepAt i (x.map φ) (y.map φ) :=
  ⟨by rw [range_map_curve, range_map_curve]; exact disjoint_image_of_injective φ.injective h.1,
    fun j hj => by simp only [range_map_curve, h.2 j hj]⟩

/-- Diffeomorphisms carry neutral steps to neutral steps. -/
theorem IsNeutralStep.map {F' : Type} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
    {x y : CutVertex n F} (h : x.IsNeutralStep y) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') :
    (x.map φ).IsNeutralStep (y.map φ) :=
  h.imp (·.map φ) fun ⟨i, σ, hd, hk⟩ => ⟨i, σ,
    by rw [range_map_curve, range_map_curve]; exact disjoint_image_of_injective φ.injective hd,
    fun j hj => by simp only [range_map_curve, hk j hj]⟩

/-- An isotopy carries a system to one an isotopy step away. -/
theorem isIsotopyStep_map (x : CutVertex n F) {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    (hφ : IsCompactlyIsotopicToId (𝓡 2) φ) : x.IsIsotopyStep (x.map φ) :=
  ⟨φ, Equiv.refl _, hφ, fun i => by rw [range_map_curve, Equiv.refl_apply]⟩

end CutVertex

end Canon
