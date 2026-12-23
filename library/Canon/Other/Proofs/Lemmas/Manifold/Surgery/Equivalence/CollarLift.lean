import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CollarGluing

/-!
# Maps of a collar carried to the piece

A map of the collar, the identity outside a set with closed image, extends by the identity to the
piece. It preserves orientations where a connected set joins the point to one near which it is the
identity.

## Main results

* `Canon.IsCollar.isLocalDiffeomorph_collarLift`
* `Canon.IsCollar.preservesOrientationAt_collarLift`
* `Canon.IsGluedAlong.collarMap_trans_preservesOrientationAt`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} {A : Type} {C : F × ℝ → A}

/-- A map of the collar extended to the piece by the identity. -/
def collarLift (C : F × ℝ → A) (G : F × ℝ → F × ℝ) : A → A := extend C (C ∘ G) id

variable [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]

namespace IsCollar

variable (hC : IsCollar C)
include hC

/-- A lifted map in the coordinates of the collar. -/
theorem collarLift_apply (G : F × ℝ → F × ℝ) (q : F × ℝ) : collarLift C G (C q) = C (G q) :=
  hC.injective.extend_apply _ _ q

omit hC [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [TopologicalSpace A]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A] in
/-- A lifted map fixes the points off the collar. -/
theorem collarLift_of_notMem (G : F × ℝ → F × ℝ) {a : A} (ha : a ∉ range C) :
    collarLift C G a = a :=
  extend_apply' _ _ _ (by rwa [mem_range] at ha)

/-- The lift of a bijection is a bijection. -/
theorem bijective_collarLift {G : F × ℝ → F × ℝ} (hG : Bijective G) :
    Bijective (collarLift C G) := by
  constructor
  · intro a b e
    by_cases ha : a ∈ range C <;> by_cases hb : b ∈ range C
    · obtain ⟨p, rfl⟩ := ha
      obtain ⟨q, rfl⟩ := hb
      rw [hC.collarLift_apply, hC.collarLift_apply] at e
      rw [hG.injective (hC.injective e)]
    · obtain ⟨p, rfl⟩ := ha
      rw [hC.collarLift_apply, collarLift_of_notMem G hb] at e
      exact (hb (e ▸ mem_range_self _)).elim
    · obtain ⟨q, rfl⟩ := hb
      rw [hC.collarLift_apply, collarLift_of_notMem G ha] at e
      exact (ha (e ▸ mem_range_self _)).elim
    · rwa [collarLift_of_notMem G ha, collarLift_of_notMem G hb] at e
  · intro a
    by_cases ha : a ∈ range C
    · obtain ⟨q, rfl⟩ := ha
      obtain ⟨p, rfl⟩ := hG.surjective q
      exact ⟨C p, hC.collarLift_apply G p⟩
    · exact ⟨a, collarLift_of_notMem G ha⟩

/-- At a point of the collar the lift of a local diffeomorphism is one. -/
theorem isLocalDiffeomorphAt_collarLift {G : F × ℝ → F × ℝ} {q : F × ℝ}
    (hG : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ G q) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (collarLift C G) (C q) := by
  refine (hC.isLocalDiffeomorph q).of_comp_right ?_
  rw [show collarLift C G ∘ C = C ∘ G from funext (hC.collarLift_apply G)]
  exact hG.comp _ _ (hC.isLocalDiffeomorph _)

/-- A map of the collar which is the identity at times below `a` lifts to the identity near the
points off the collar. -/
theorem collarLift_eventuallyEq_id {G : F × ℝ → F × ℝ} {a : ℝ}
    (h : ∀ q : F × ℝ, q.2 < a → G q = q) {x : A} (hx : x ∉ range C) :
    collarLift C G =ᶠ[𝓝 x] id := by
  filter_upwards [(hC.isClosed_ends a).isOpen_compl.mem_nhds
    fun h' => hx (image_subset_range _ _ h')] with y hy
  by_cases hyr : y ∈ range C
  · obtain ⟨q, rfl⟩ := hyr
    rw [hC.collarLift_apply, h q (not_le.1 fun h' => hy ⟨q, ⟨mem_univ _, h'⟩, rfl⟩)]
    rfl
  · exact collarLift_of_notMem G hyr

/-- A lifted diffeomorphism which is the identity at times below `a` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collarLift [IsManifold (𝓡 3) ∞ A] {G : F × ℝ → F × ℝ}
    (hG : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ G) {a : ℝ}
    (h : ∀ q : F × ℝ, q.2 < a → G q = q) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (collarLift C G) :=
  fun x => by
    by_cases hx : x ∈ range C
    · obtain ⟨q, rfl⟩ := hx
      exact hC.isLocalDiffeomorphAt_collarLift (hG q)
    · exact ((Diffeomorph.refl (𝓡 3) A ∞).isLocalDiffeomorph x).congr_of_eventuallyEq
        (hC.collarLift_eventuallyEq_id h hx)

/-- A lifted local diffeomorphism preserves orientations on a connected set of collar points
containing one near which it is the identity. -/
theorem preservesOrientationAt_collarLift [IsManifold (𝓡 3) ∞ A]
    (o : ManifoldOrientation (𝓡 3) A) {G : F × ℝ → F × ℝ} {S : Set (F × ℝ)}
    (hS : IsPreconnected S)
    (hG : ∀ q ∈ S, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ G q)
    {q₀ : F × ℝ} (hq₀ : q₀ ∈ S) (h₀ : G =ᶠ[𝓝 q₀] id) {q : F × ℝ} (hq : q ∈ S) :
    PreservesOrientationAt o o (collarLift C G) (C q) := by
  have hd : ∀ y ∈ C '' S, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (collarLift C G) y := by
    rintro _ ⟨p, hp, rfl⟩
    exact hC.isLocalDiffeomorphAt_collarLift (hG p hp)
  refine PreservesOrientationAt.of_isPreconnected
    (hS.image C hC.isOpenEmbedding.continuous.continuousOn)
    (fun y hy => (hd y hy).contMDiffAt.of_le (by simp))
    (fun y hy => bijective_differential (hd y hy) (by simp))
    (mem_image_of_mem C hq₀) ?_ (mem_image_of_mem C hq)
  refine (preservesOrientationAt_id (C q₀)).congr ?_
  obtain ⟨U, hU, hUeq⟩ := h₀.exists_mem
  filter_upwards [hC.isOpenEmbedding.isOpenMap.image_mem_nhds hU]
  rintro _ ⟨p, hp, rfl⟩
  rw [hC.collarLift_apply, hUeq hp]
  rfl

end IsCollar

variable [Nonempty F] [IsManifold (𝓡 3) ∞ A] {B : Type} [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B] [IsManifold (𝓡 3) ∞ B]
  {oA : ManifoldOrientation (𝓡 3) A} {oB : ManifoldOrientation (𝓡 3) B} {CB : F × ℝ → B}

/-- Following the gluing map by a diffeomorphism of the surface which, on the collar of the first
piece, preserves orientations gives a gluing map that preserves orientations. -/
theorem IsGluedAlong.collarMap_trans_preservesOrientationAt {M : ClosedOrientedManifold 3}
    (hA : IsCollar C) (hB : IsCollar CB) {φ T : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    (h : IsGluedAlong M oA oB C CB φ)
    (hT : ∀ q : F × ℝ, PreservesOrientationAt oA oA (collarLift C (Prod.map T id)) (C q)) {b : B}
    (hb : b ∈ (collarMap hA hB (φ.trans T)).source) :
    PreservesOrientationAt oB oA (collarMap hA hB (φ.trans T)) b := by
  rw [collarMap_source] at hb
  obtain ⟨⟨p, t⟩, rfl⟩ := hb
  have he : collarMap hA hB (φ.trans T) =ᶠ[𝓝 (CB (p, t))]
      collarLift C (Prod.map T id) ∘ collarMap hA hB φ := by
    filter_upwards [(collarMap hA hB φ).open_source.mem_nhds
      (collarMap_source hA hB φ ▸ mem_range_self (p, t))] with y hy
    rw [collarMap_source] at hy
    obtain ⟨⟨q, s⟩, rfl⟩ := hy
    rw [comp_apply, collarMap_apply, collarMap_apply, hA.collarLift_apply]
    rfl
  have hs : CB (p, t) ∈ (collarMap hA hB φ).source := collarMap_source hA hB φ ▸ mem_range_self _
  have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (collarLift C (Prod.map T id))
      (collarMap hA hB φ (CB (p, t))) := by
    rw [collarMap_apply]
    exact hA.isLocalDiffeomorphAt_collarLift
      ((T.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph _)
  refine PreservesOrientationAt.congr (f := collarLift C (Prod.map T id) ∘ collarMap hA hB φ) ?_ he
  refine PreservesOrientationAt.comp ?_ (h.collarMap_preservesOrientationAt hA hB hs)
    (hd.mdifferentiableAt (by simp)) ((collarMap hA hB φ).mdifferentiableAt (by simp) hs)
  rw [collarMap_apply]
  exact hT _

end Canon
