import Canon.Lemmas.MainEquivalence.Reducible.BoundedHeads
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.HeadedGenerators

/-!
# Direct images of the parts of weight zero

Let `F` be the stack of the local systems of a parabolic subgroup, reduced to the Levi subgroup at a
point, and `t : L ⟶ F` the map from the stack of the local systems of the Levi subgroup.  Up to what
the direct images of sheaves of negative weight on `F` generate, the direct image of a sheaf of
weights at most zero is that of the part of weight zero of its inverse image on `L`.

## Main results

* `SatakeTheory.MainEquivalence.AreHeadedGenerators.trW_map`
-/

universe u

open CategoryTheory Limits Pretriangulated Triangulated DerivedGeometry DerivedGeometry.Prestack

open Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence.AreHeadedGenerators

variable {k : Type u} [Field k] [CharZero k] {F L B : Prestack k} {t : L ⟶ F} {I : Type u}
  {G : I → StableHomotopy (isStableCategory_qcoh F)} {d : I → ℤ}

/-- Inverse images on the subspace are bijective on the maps to generators of smaller weight. -/
theorem homBijectiveFrom (h : AreHeadedGenerators t G d) {S} (b : inverseImage t ⊣ S) {i j : I}
    (hij : d i ≤ d j) : (inverseImage t).homBijectiveFrom (G j) (G i) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh F)
    (hD := isStableCategory_qcoh L) (preservesSmallColimits_underlyingPullback_field t)
  intro n
  have h₁ : Function.Bijective ((inverseImage t).map : ((G j)⟦-n⟧ ⟶ G i) → _) := by
    refine (Function.Bijective.of_comp_iff' (b.homEquiv _ _).bijective _).1 ?_
    refine Eq.mp (congrArg Function.Bijective (funext fun a => ?_)) (h.isHead b i j hij (-n))
    simp [Adjunction.homEquiv_unit]
  exact (inverseImage t).map_bijective_of_iso
    ((shiftFunctorCompIsoId _ (-n) n (neg_add_cancel n)).app (G j)) (Iso.refl _)
    ((inverseImage t).map_bijective_shift h₁ n)

/-- **The part of weight zero, after a direct image.** -/
theorem trW_map (h : AreHeadedGenerators t G d)
    (hL : ∀ i, factorsFiniteSums.{u} _ ((inverseImage t).obj (G i))) {q : F ⟶ B} {Q}
    (a : inverseImage q ⊣ Q) [∀ J : Type u, PreservesColimitsOfShape (Discrete J) Q]
    (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh B))) [𝒢.IsLocalizing.{u}]
    (h𝒢 : ∀ i, d i < 0 → 𝒢 (Q.obj (G i))) {Y}
    (hY : SatakeTheory.MainEquivalence.weightsLE G d 0 Y) {A} {f : (inverseImage t).obj Y ⟶ A}
    (hf : (localizing fun i : { i // d i < 0 } => (inverseImage t).obj (G i)).trW f) {S}
    (b : inverseImage t ⊣ S) [∀ J : Type u, PreservesColimitsOfShape (Discrete J) S] :
    𝒢.trW (Q.map (b.homEquiv Y A f)) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh B)
    (hD := isStableCategory_qcoh F) (preservesSmallColimits_underlyingPullback_field q)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh F)
    (hD := isStableCategory_qcoh L) (preservesSmallColimits_underlyingPullback_field t)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh F)
    (isCocomplete_qcoh _)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh L)
    (isCocomplete_qcoh _)
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) (inverseImage t) :=
    FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (isCocomplete_qcoh _)
      (preservesSmallColimits_underlyingPullback_field t) J
  let := a.rightAdjointCommShift ℤ
  have := a.commShift_of_leftAdjoint ℤ
  have := a.isTriangulated_rightAdjoint
  let := b.rightAdjointCommShift ℤ
  have := b.commShift_of_leftAdjoint ℤ
  have := b.isTriangulated_rightAdjoint
  have := h.locallySmall
  have := 𝒢.isLocalizing_inverseImage Q
  obtain ⟨Z, g, δ, hT, hZ⟩ := trW_homEquiv_of_weights h.compact b hL
    (fun i j hij => h.homBijectiveFrom b hij) h.isZero h.weightsLE (𝒢.inverseImage Q) h𝒢
      (localizing_of_weightsLE h.compact h.isZero h.weightsLE hY) hf
  exact ObjectProperty.trW.mk 𝒢 (Q.map_distinguished _ hT) hZ

end SatakeTheory.MainEquivalence.AreHeadedGenerators

end
