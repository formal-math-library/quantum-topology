import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Open.Gluing
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Manifolds glued from two pieces along collars

Two three-manifolds, each with a collar `F × ℝ` whose positive end escapes the piece, are glued
by a diffeomorphism of the surface `F` which also turns the line round.

## Main definitions

* `IsCollar C`: a collar, closed towards its positive end;
* `collarMap hA hB φ`: the gluing map from the collar in the second piece to that in the first;
* `IsGluedAlong M oA oB CA CB φ`: the closed manifold `M` is the union of the two pieces glued by
  `φ`.

## Main results

* `IsCollar.isClosed_image`
* `IsGluedAlong.collarMap_preservesOrientationAt`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B]

/-- An embedded collar of a surface, whose positive end leaves every compact set of the piece. -/
structure IsCollar (C : F × ℝ → A) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C
  injective : Injective C
  isClosed_ends : ∀ a : ℝ, IsClosed (C '' (univ ×ˢ Ici a))

namespace IsCollar

variable {C : F × ℝ → A}

/-- A collar is an open embedding. -/
theorem isOpenEmbedding (h : IsCollar C) : IsOpenEmbedding C :=
  IsLocalHomeomorph.isOpenEmbedding_of_injective h.isLocalDiffeomorph.isLocalHomeomorph h.injective

/-- A closed set of collar points bounded below has closed image. -/
theorem isClosed_image (h : IsCollar C) {S : Set (F × ℝ)} (hS : IsClosed S) {a : ℝ}
    (hSa : S ⊆ univ ×ˢ Ici a) : IsClosed (C '' S) := by
  have e : C '' S = closure (C '' S) ∩ C '' (univ ×ˢ Ici a) := by
    refine (subset_inter subset_closure (image_mono hSa)).antisymm ?_
    rintro _ ⟨hx, q, -, rfl⟩
    refine mem_image_of_mem C ?_
    have : q ∈ closure (C ⁻¹' (C '' S)) := by
      rw [← h.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
        h.isOpenEmbedding.continuous]
      exact hx
    rwa [h.injective.preimage_image, hS.closure_eq] at this
  rw [e]
  exact isClosed_closure.inter (h.isClosed_ends a)

end IsCollar

/-- The diffeomorphism `(p, t) ↦ (φ p, -t)` of the collar. -/
def collarTurn (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) :
    (F × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (F × ℝ) :=
  φ.prodCongr (ContinuousLinearEquiv.neg ℝ).toDiffeomorph

/-- Reversing the line reverses its orientation. -/
theorem preservesOrientationAt_neg_real (t : ℝ) :
    PreservesOrientationAt ManifoldOrientation.real (-ManifoldOrientation.real)
      (fun s : ℝ => -s) t := by
  refine (preservesOrientationAt_or_neg
    (bijective_differential
      ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph t)
      (n := ∞) (by simp))).resolve_left fun h => ?_
  have hd : (differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) t).toLinearMap = -LinearMap.id := by
    rw [differential, mfderiv_eq_fderiv, (show HasFDerivAt (fun s : ℝ => -s)
      (-ContinuousLinearMap.id ℝ ℝ) t from (hasFDerivAt_id t).neg).fderiv]
    rfl
  change PreservesOrientation (differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) t).toLinearMap
    realOrientation realOrientation at h
  rw [hd, preservesOrientation_self_iff_det_pos] at h
  norm_num [LinearMap.det_ring] at h

/-- Turning the line round reverses the product orientation. -/
theorem preservesOrientationAt_collarTurn [IsManifold (𝓡 2) ∞ F]
    {o o' : ManifoldOrientation (𝓡 2) F} {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    (hφ : IsOrientationPreserving o o' φ) (z : F × ℝ) :
    PreservesOrientationAt (o.prod ManifoldOrientation.real)
      (-(o'.prod ManifoldOrientation.real)) (collarTurn φ) z := by
  have h := IsOrientationPreserving.prodMap hφ (fun t => preservesOrientationAt_neg_real t)
    (φ.mdifferentiable (by simp)) ((contDiff_neg (n := ∞)).contMDiff.mdifferentiable (by simp)) z
  have e : (o'.prod (-ManifoldOrientation.real)).orient (φ z.1, -z.2) =
      (-(o'.prod ManifoldOrientation.real)).orient (φ z.1, -z.2) := by
    rw [ManifoldOrientation.neg_orient, ManifoldOrientation.prod_orient,
      ManifoldOrientation.prod_orient, ManifoldOrientation.neg_orient, prodOrientation_neg_right]
  change PreservesOrientation _ _ ((-(o'.prod ManifoldOrientation.real)).orient (φ z.1, -z.2))
  rw [← e]
  exact h

variable [Nonempty F] {CA : F × ℝ → A} {CB : F × ℝ → B} (hA : IsCollar CA) (hB : IsCollar CB)

/-- The gluing map from the second collar to the first. -/
def collarMap (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) : PartialDiffeomorph (𝓡 3) (𝓡 3) B A ∞ :=
  ((hB.isLocalDiffeomorph.toPartialDiffeomorphOfInjective hB.injective).symm.trans
    (collarTurn φ).toPartialDiffeomorph).trans
      (hA.isLocalDiffeomorph.toPartialDiffeomorphOfInjective hA.injective)

/-- The gluing map is defined on the second collar. -/
theorem collarMap_source (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) : (collarMap hA hB φ).source = range CB := by
  simp [collarMap, PartialDiffeomorph.trans, PartialDiffeomorph.symm,
    IsLocalDiffeomorph.toPartialDiffeomorphOfInjective, Diffeomorph.toPartialDiffeomorph,
    OpenPartialHomeomorph.trans]

/-- The gluing map fills the first collar. -/
theorem collarMap_target (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) : (collarMap hA hB φ).target = range CA := by
  simp [collarMap, PartialDiffeomorph.trans, PartialDiffeomorph.symm,
    IsLocalDiffeomorph.toPartialDiffeomorphOfInjective, Diffeomorph.toPartialDiffeomorph,
    OpenPartialHomeomorph.trans]

/-- The gluing map in the coordinates of the collars. -/
theorem collarMap_apply (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (p : F) (t : ℝ) :
    collarMap hA hB φ (CB (p, t)) = CA (φ p, -t) := by
  change CA (collarTurn φ (invFun CB (CB (p, t)))) = _
  rw [leftInverse_invFun hB.injective]
  rfl

variable [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B]

/-- The maps exhibit `M` as the two pieces glued by `φ`. -/
structure IsGlueData (oA : ManifoldOrientation (𝓡 3) A) (oB : ManifoldOrientation (𝓡 3) B)
    (CA : F × ℝ → A) (CB : F × ℝ → B) (φ : F → F) {M : ClosedOrientedManifold 3}
    (jA : A → M.carrier) (jB : B → M.carrier) : Prop where
  isLocalDiffeomorph_left : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ jA
  isLocalDiffeomorph_right : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ jB
  injective_left : Injective jA
  injective_right : Injective jB
  preservesOrientation_left : IsOrientationPreserving oA M.orientation jA
  preservesOrientation_right : IsOrientationPreserving oB M.orientation jB
  cover : range jA ∪ range jB = univ
  eq_iff : ∀ a b, jA a = jB b ↔ ∃ p t, b = CB (p, t) ∧ a = CA (φ p, -t)

/-- The closed manifold is the two pieces glued along their collars by `φ`. -/
def IsGluedAlong (M : ClosedOrientedManifold 3) (oA : ManifoldOrientation (𝓡 3) A)
    (oB : ManifoldOrientation (𝓡 3) B) (CA : F × ℝ → A) (CB : F × ℝ → B) (φ : F → F) : Prop :=
  ∃ (jA : A → M.carrier) (jB : B → M.carrier), IsGlueData oA oB CA CB φ jA jB

variable {oA : ManifoldOrientation (𝓡 3) A} {oB : ManifoldOrientation (𝓡 3) B}

include hA hB in
/-- The gluing map of a glued manifold preserves orientations. -/
theorem IsGluedAlong.collarMap_preservesOrientationAt {M : ClosedOrientedManifold 3}
    {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (h : IsGluedAlong M oA oB CA CB φ) {b : B}
    (hb : b ∈ (collarMap hA hB φ).source) :
    PreservesOrientationAt oB oA (collarMap hA hB φ) b := by
  obtain ⟨jA, jB, g⟩ := h
  have he : jA ∘ collarMap hA hB φ =ᶠ[𝓝 b] jB := by
    filter_upwards [(collarMap hA hB φ).open_source.mem_nhds hb] with y hy
    rw [collarMap_source] at hy
    obtain ⟨⟨p, t⟩, rfl⟩ := hy
    rw [comp_apply, collarMap_apply]
    exact (g.eq_iff _ _).2 ⟨p, t, rfl, rfl⟩
  refine PreservesOrientationAt.of_comp_left (g := jA) (o'' := M.orientation)
    (g.preservesOrientation_left _) ?_
    ((g.isLocalDiffeomorph_left _).mdifferentiableAt (by simp))
    ((collarMap hA hB φ).mdifferentiableAt (by simp) hb)
  exact PreservesOrientationAt.congr (f := jB) (g.preservesOrientation_right b) he

end Canon
