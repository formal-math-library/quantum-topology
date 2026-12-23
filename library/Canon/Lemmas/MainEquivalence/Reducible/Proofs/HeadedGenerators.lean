import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.MainEquivalence.Reducible.OppositeWeights
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges

/-!
# Generators of sheaves with heads on a subspace

Let `t : L ⟶ F` be a map of prestacks.  Compact generators `G i` of the sheaves on `F`, with weights
`d i`, are *headed* along `t` if there are no maps from the shifts of the `G j` to the `G i` for
`d i < d j`, and if the maps for `d i ≤ d j` are those of the inverse images on `L`.

For the stack `F` of the local systems of a parabolic subgroup with a reduction to the Levi subgroup
at a point, these are the inverse images of the colours of the Levi subgroup, and `L` is the stack
of its local systems.

## Main definitions

* `SatakeTheory.MainEquivalence.AreHeadedGenerators t G d`

## Main results

* `SatakeTheory.MainEquivalence.AreHeadedGenerators.prop_of_opposite`: direct images from two opposite
  sides.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Triangulated SSet DerivedGeometry
  DerivedGeometry.Prestack

open Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {F F' L B : Prestack k} {t : L ⟶ F} {t' : L ⟶ F'}
  {I : Type u} {G : I → StableHomotopy (isStableCategory_qcoh F)}
  {G' : I → StableHomotopy (isStableCategory_qcoh F')} {d : I → ℤ}

variable (t G d) in
/-- The `G i` are compact generators of the sheaves on `F`, with weights `d i`, and their inverse
images along `t` are their heads. -/
structure AreHeadedGenerators : Prop where
  locallySmall : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh F))
  compact (i) : factorsFiniteSums.{u} _ (G i)
  isZero (Z) (h : ∀ i (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) : IsZero Z
  weightsLE (i) : weightsLE G d (d i) (G i)
  isHead {T} (a : inverseImage t ⊣ T) (i) : IsHead G d (d i) (a.unit.app (G i))

namespace AreHeadedGenerators

/-- Functors that preserve colimits have right adjoints. -/
theorem isLeftAdjoint (h : AreHeadedGenerators t G d) {D : SSet.{u + 1}} (hD : IsStableCategory D)
    [LocallySmall.{u} (StableHomotopy hD)] {Φ : (QCoh F : SSet.{u + 1}) ⟶ D}
    (hΦ : SSet.PreservesSmallColimits.{u} Φ) :
    (StableHomotopy.map (isStableCategory_qcoh F) hD Φ).IsLeftAdjoint := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh F)
    (hD := hD) hΦ
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh F)
    (isCocomplete_qcoh _)
  have := FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh F) (hD := hD) (isCocomplete_qcoh _) hΦ
  have := h.locallySmall
  exact isLeftAdjoint_of_compact_generators G h.compact h.isZero

/-- **Direct images from two opposite sides.** -/
theorem prop_of_opposite (h : AreHeadedGenerators t G d) (h' : AreHeadedGenerators t' G' (-d))
    [LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh L))]
    (hG : ∀ i, Nonempty ((inverseImage t').obj (G' i) ≅ (inverseImage t).obj (G i)))
    {q : F ⟶ B} {q' : F' ⟶ B} (e : Nonempty (inverseImage (t ≫ q) ≅ inverseImage (t' ≫ q')))
    {Q Q'} (a : inverseImage q ⊣ Q) (a' : inverseImage q' ⊣ Q')
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) Q]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) Q']
    (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh B))) [𝒢.IsLocalizing.{u}]
    (h₁ : ∀ i, d i < 0 → 𝒢 (Q.obj (G i))) (h₂ : ∀ i, 0 < d i → 𝒢 (Q'.obj (G' i)))
    (h₀ : ∀ i, d i = 0 → ∀ R, (inverseImage (t ≫ q) ⊣ R) → 𝒢 (R.obj ((inverseImage t).obj (G i))))
    (N : StableHomotopy (isStableCategory_qcoh F)) : 𝒢 (Q.obj N) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh B)
    (hD := isStableCategory_qcoh F) (preservesSmallColimits_underlyingPullback_field q)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh B)
    (hD := isStableCategory_qcoh F') (preservesSmallColimits_underlyingPullback_field q')
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh F)
    (isCocomplete_qcoh _)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh F')
    (isCocomplete_qcoh _)
  let := a.rightAdjointCommShift ℤ
  have := a.commShift_of_leftAdjoint ℤ
  have := a.isTriangulated_rightAdjoint
  let := a'.rightAdjointCommShift ℤ
  have := a'.commShift_of_leftAdjoint ℤ
  have := a'.isTriangulated_rightAdjoint
  have := h.locallySmall
  have := h'.locallySmall
  have := h.isLeftAdjoint (isStableCategory_qcoh L)
    (preservesSmallColimits_underlyingPullback_field t)
  have := h'.isLeftAdjoint (isStableCategory_qcoh L)
    (preservesSmallColimits_underlyingPullback_field t')
  let b := Adjunction.ofIsLeftAdjoint (inverseImage t)
  let b' := Adjunction.ofIsLeftAdjoint (inverseImage t')
  have hq : inverseImage q ⋙ inverseImage t = inverseImage (t ≫ q) :=
    (StableHomotopy.map_comp _ _).symm.trans (congrArg _ (underlyingPullback_comp t q).symm)
  have hq' : inverseImage q' ⋙ inverseImage t' = inverseImage (t' ≫ q') :=
    (StableHomotopy.map_comp _ _).symm.trans (congrArg _ (underlyingPullback_comp t' q').symm)
  let c := (a.comp b).ofNatIsoLeft (eqToIso hq)
  let c' := (a'.comp b').ofNatIsoLeft (eqToIso hq' ≪≫ e.some.symm)
  refine prop_of_opposite_weights h.compact h.isZero h.weightsLE (h.isHead b) h'.compact h'.isZero
    h'.weightsLE (h'.isHead b') Q Q' (fun i => ?_) 𝒢 h₁ h₂ (fun i hi => h₀ i hi _ c) N
  exact ⟨(c'.rightAdjointUniq c).app _ ≪≫
    Q.mapIso ((inverseImage t).rightAdjoint.mapIso (hG i).some)⟩

end AreHeadedGenerators

end SatakeTheory.MainEquivalence

end
