import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftProperties
import Canon.Lemmas.LanglandsSatake.Fibre.CutRestriction
import Canon.Lemmas.LanglandsSatake.HolonomicOperations

/-!
# Direct images along immersions

The direct image of a holonomic complex along an immersion restricts back to the complex, shifted by
the codimension.  It vanishes off the closure of the image and receives no maps from complexes that
live on the boundary.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_derivedInverseImage_directImage_iso`: the restriction.
* `SatakeTheory.MainEquivalence.isZeroOn_homology_directImage`: the support.
* `SatakeTheory.MainEquivalence.eq_zero_of_supportOutside_coborderRange`: complexes on the boundary.
-/

noncomputable section

universe w u v

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsSatake
open ClassicalLanglands.ProperComparison

/-- Direct images along monomorphisms restrict back to the object. -/
theorem ClassicalLanglands.ProperComparison.Operations.nonempty_push_comp_pull_iso {k : Type u}
    [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ]
    [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
    [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
    {X Y : SmoothVariety k} (f : X ⟶ Y) [Mono (toSchemeHom f)] :
    Nonempty (O.push f ⋙ O.pull f ≅ 𝟭 _) := by
  have : IsOpenImmersion (toSchemeHom (𝟙 X)) := inferInstanceAs (IsOpenImmersion (𝟙 X.obj.left))
  obtain ⟨p⟩ := O.push_id X
  obtain ⟨e⟩ := O.baseChange (𝟙 X) (𝟙 X) f f (IsKernelPair.id_of_mono (toSchemeHom f))
  let q : O.pull (𝟙 X) ≅ 𝟭 _ :=
    ((O.openAdj (𝟙 X)).ofNatIsoRight p).leftAdjointUniq Adjunction.id
  exact ⟨e ≪≫ Functor.isoWhiskerRight q _ ≪≫ Functor.leftUnitor _ ≪≫ p⟩

/-- Maps from irreducible schemes have one codimension. -/
theorem ClassicalLanglands.exists_codimension {k : Type u} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) [IrreducibleSpace X.left] :
    ∃ c : ℤ, ∀ p : ℕ × ℕ, dimensionPairLocus f p ≠ ⊥ → (p.1 : ℤ) - p.2 = -c := by
  by_cases h : ∃ p, dimensionPairLocus f p ≠ ⊥
  · obtain ⟨p, hp⟩ := h
    refine ⟨p.2 - p.1, fun q hq => ?_⟩
    obtain rfl : q = p := by
      by_contra hpq
      obtain ⟨x, hx⟩ := nonempty_preirreducible_inter
        (dimensionPairLocus f q).isOpen
        (dimensionPairLocus f p).isOpen
        ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 hq)
        ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 hp)
      exact (pairwise_disjoint_dimensionPairLocus f hpq).le hx
    ring
  · exact ⟨0, fun p hp => (h ⟨p, hp⟩).elim⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {X Y : SmoothVariety k} (f : X ⟶ Y)
  {M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj))}
  (hM : holonomicComplexes X.obj M)

include hM

/-- **The derived inverse image of a direct image** along a monomorphism of constant codimension is
the complex, shifted by the codimension. -/
theorem nonempty_derivedInverseImage_directImage_iso [Mono (toSchemeHom f)] {c : ℤ}
    (hc : ∀ p : ℕ × ℕ, dimensionPairLocus f.hom p ≠ ⊥ → (p.1 : ℤ) - p.2 = -c) :
    Nonempty ((derivedInverseImage f.hom).obj ((directImage f.hom).obj M) ≅ M⟦c⟧) := by
  have := X.property.1
  have := X.property.2.2
  have := Y.property.1
  have : CompactSpace X.obj.left := compactSpace_of_quasiCompact X.obj
  let (p : ℕ × ℕ) := HasDerivedCategory.standard (SheafOfModules.{u}
    (restrictSheafRing (dimensionPairLocus f.hom p) (differentialOperatorSheaf X.obj)))
  obtain ⟨I⟩ := nonempty_holonomicInputs (k := k) holonomicPreservation.{w}
  obtain ⟨e⟩ := I.operations.nonempty_push_comp_pull_iso f
  let σ : shriekPullback f.hom ≅ derivedInverseImage f.hom ⋙ shiftFunctor _ (-c) :=
    Functor.isoWhiskerLeft (derivedInverseImage f.hom)
      (componentShiftCongr (pairwise_disjoint_dimensionPairLocus f.hom)
        (iSup_dimensionPairLocus f.hom) hc ≪≫ componentShiftConstIso _ _ (-c))
  exact ⟨(shiftNegShift _ c).symm ≪≫ (shiftFunctor _ c).mapIso ((σ.app _).symm ≪≫
    (holonomicComplexes X.obj).ι.mapIso (e.app ⟨M, hM⟩))⟩

/-- **A direct image** vanishes on the opens that the map avoids. -/
theorem isZeroOn_homology_directImage {U : Y.obj.left.Opens} (hU : toSchemeHom f ⁻¹ᵁ U = ⊥)
    (n : ℤ) :
    IsZeroOn ((DerivedCategory.homologyFunctor _ n).obj ((directImage f.hom).obj M)) U := by
  obtain ⟨I⟩ := nonempty_holonomicInputs (k := k) holonomicPreservation.{w}
  let A : Hol.{w} X := ⟨M, hM⟩
  exact isZeroOn_homology_of_vanishesOn I (I.operations.vanishesOn_push f (M := A)
    (hU ▸ I.operations.vanishesOn_bot A)) n

/-- **Complexes on the boundary of an immersion** have no maps to direct images. -/
theorem eq_zero_of_supportOutside_coborderRange [IsImmersion (toSchemeHom f)]
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing
      (toSchemeHom f).coborderRange (differentialOperatorSheaf Y.obj)))]
    (hN : supportOutside (toSchemeHom f).coborderRange (differentialOperatorSheaf Y.obj) N)
    (φ : N ⟶ (directImage f.hom).obj M) : φ = 0 := by
  obtain ⟨I⟩ := nonempty_holonomicInputs (k := k) holonomicPreservation.{w}
  let V : Y.obj.left.Opens := (toSchemeHom f).coborderRange
  let i : X ⟶ restrictOpen Y V := ObjectProperty.homMk (Over.homMk
    (toSchemeHom f).liftCoborder
    ((Scheme.Hom.liftCoborder_ι_assoc (toSchemeHom f) Y.obj.hom).trans (Over.w f.hom)))
  have hi : i ≫ openInclusion Y V = f :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Scheme.Hom.liftCoborder_ι (toSchemeHom f)))
  obtain ⟨c⟩ := I.operations.nonempty_pushComp_eq i (openInclusion Y V) hi
  have := Y.property.1
  have := (restrictOpen Y V).property.1
  have := (restrictOpen Y V).property.2.2
  have : IsOpenImmersion (openInclusion Y V).hom.left := inferInstanceAs (IsOpenImmersion V.ι)
  let e : (directImage (openInclusion Y V).hom).obj ((directImage i.hom).obj M) ≅
      (directImage f.hom).obj M :=
    (holonomicComplexes Y.obj).ι.mapIso (c.app ⟨M, hM⟩)
  let V' : TopologicalSpace.Opens Y.obj.left.toTopCat := V
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing V' (differentialOperatorSheaf Y.obj))) := by assumption
  have hz := isZero_shriekPullback_of_isZero_restrict (openInclusion Y V).hom (V := V')
    (fun x => x.2) hN
  have h0 : φ ≫ e.inv = 0 := ((shriekPullbackDirectImageAdjunction
    (openInclusion Y V).hom).homEquiv _ _).symm.injective (hz.eq_of_src _ _)
  exact (cancel_mono e.inv).1 (h0.trans zero_comp.symm)

end SatakeTheory.MainEquivalence

end
