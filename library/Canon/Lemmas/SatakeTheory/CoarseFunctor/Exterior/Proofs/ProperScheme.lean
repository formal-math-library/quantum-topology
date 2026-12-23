import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.Coherence
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualPushforward
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ClassicalPointsEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SpecEquivalence
import Canon.Lemmas.FurtherTheory.DerivedGeometry.ProductOverPoint
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.AdjointableTransfer
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.ProperPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.SchemeStackFinite

/-!
# The stack of a proper scheme is left adjointable over the point

Pushforward from a proper scheme over a field to the point carries perfect sheaves to complexes
with bounded finite-dimensional cohomology, which have duals.  So the map from the stack of the
scheme to the point is universally left adjointable.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.4, 5.1.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isProperMap_schemeStack`
* `SatakeTheory.CoarseFunctor.isUniversallyLeftAdjointable_toPoint_schemeStack`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A map of prestacks induces every map of underlying schemes to a final one. -/
theorem isUnderlyingMap_of_isTerminal {k : Type u} [CommRing k] {X Y : Over (animatedAlgebras k)}
    (φ : X ⟶ Y) {X₀ Y₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {e : (classicalPoints X).left ⟶ schemePointsNerve X₀}
    {e' : (classicalPoints Y).left ⟶ schemePointsNerve Y₀} (he : IsUnderlyingScheme X X₀ e)
    (he' : IsUnderlyingScheme Y Y₀ e') (hY : Limits.IsTerminal Y₀) (f : X₀ ⟶ Y₀) :
    IsUnderlyingMap φ e e' f := by
  have h : (classicalPointsMap φ ≫ e') ≫ schemePointsProjection Y₀ =
      (e ≫ nerveMap (CategoryOfElements.map
        ((Scheme.schemePoints (CommRingCat.of k)).map f))) ≫ schemePointsProjection Y₀ := by
    rw [Category.assoc, he'.1, classicalPointsMap_algebra, ← he.1]
    rfl
  refine (ReducedPoints.isDiscreteLeftFibration_elements_small _).hom_ext h fun v => ?_
  have key : ∀ a b : ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀).Elements, a.1 = b.1 →
      a = b := by
    rintro ⟨R, a⟩ ⟨_, b⟩ rfl
    exact congrArg (Sigma.mk R) (hY.hom_ext a b)
  have hv := congrArg (fun w : ComposableArrows (CommAlgCat.{u} k) 0 => w.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v)
  exact ComposableArrows.ext₀ (key _ _ hv)

variable {k : Type u} [Field k] [CharZero k]
  {F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k}
  {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
  (hθ : ∀ Y, IsUniversalMapTo IsDerivedStack (θ.app Y))

include hθ in
/-- The stack of the final scheme is equivalent to the point. -/
theorem isEquivalence_proj_schemeStack_ground : InfinityCat.IsEquivalence
    (F.obj ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))).proj := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨t, ht, -⟩ := exists_isEquivalence_spec (CommAlgCat.of k k)
    (Prestack.isDerivedStack_spec (isEquivalence_toAnimated k) _) _ (hθ _)
  let V := F.obj ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))
  refine SSet.leftFibrations.isEquivalence_of_isStronglyInitial V.2
    (MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _) V.proj (Category.comp_id _)
    (ht.isStronglyInitial_app (AffineOpenPoints.isStronglyInitial_identityPoint _)) ?_
  exact (congrArg IsStronglyInitial ((ConcreteCategory.congr_hom (NatTrans.congr_app
    (Hom.points_proj t) (op ⦋0⦌)) _).trans (Prestack.Spec.proj_identityPoint _))).mpr
      (isStronglyInitial_ofAlgebraFunctor_ground k)

include hθ in
/-- The stack of a proper scheme has a proper map to a prestack equivalent to the point. -/
theorem exists_isProperMap_schemeStack
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [IsProper X.hom] :
    ∃ (B : Prestack k) (f : F.obj X ⟶ B), IsProperMap f.hom ∧ InfinityCat.IsEquivalence B.proj ∧
      IsSchemeAlmostFiniteType B := by
  have hcl := fun Y => isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hθ Y)
  let E := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))
  have hE : E.hom = 𝟙 _ := Spec.map_id (CommRingCat.of k)
  have : IsIso E.hom := inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))
  let g : X ⟶ E := Over.homMk X.hom ((congrArg (X.hom ≫ ·) hE).trans (Category.comp_id _))
  have : CompactSpace E.left := QuasiCompact.compactSpace_of_compactSpace E.hom
  obtain ⟨e, he, -⟩ := exists_isUnderlyingScheme_of_schemeOnClassicalPoints _ (hcl X)
  obtain ⟨e', he', -⟩ := exists_isUnderlyingScheme_of_schemeOnClassicalPoints _ (hcl E)
  have ht : Limits.IsTerminal E := Over.mkIdTerminal.ofIso (Over.isoMk (Iso.refl _) hE)
  exact ⟨F.obj E, F.map g, ⟨X, E, e, e', g, he, he', isUnderlyingMap_of_isTerminal _ he he' ht g,
    ‹IsProper X.hom›⟩, isEquivalence_proj_schemeStack_ground hθ,
    isSchemeAlmostFiniteType_schemeStack (hθ E) (hcl E)⟩

include hθ in
/-- **The stack of a proper scheme** is universally left adjointable over the point. -/
theorem isUniversallyLeftAdjointable_toPoint_schemeStack
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [IsProper X.hom] :
    IsUniversallyLeftAdjointable (toPoint (F.obj X)) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hcl := isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hθ X)
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have hX := isSchemeAlmostFiniteType_schemeStack (hθ X) hcl
  obtain ⟨B, f, hf, hB, hBf⟩ := exists_isProperMap_schemeStack hθ X
  have hg : IsUniversallyLeftAdjointable f := by
    refine isUniversallyLeftAdjointable_of_dualisable hq f hX.isPerfectArtinStack
      hBf.isPerfectArtinStack fun adj b b' h => ?_
    obtain ⟨G, ⟨adjG⟩⟩ := exists_adjunction_underlyingPullback hq
      exists_isPresentable_moduleCategory isStableCategory_moduleCategory
      exists_adjunction_baseChange f hX.isPerfectArtinStack.2.1.1 hBf.isPerfectArtinStack.2.1.1
      hX.isPerfectArtinStack hBf.isPerfectArtinStack
    exact exists_exactPairing_pushforward_of_coherent hq f hX (isClassical_schemeStack (hθ X) hcl)
      hB adjG (forall_mem_coherentObjects_pushforward _ _ f hX hBf hf _ _ G ⟨adjG⟩) adj b b' h
  have hv : IsUniversallyLeftAdjointable (toPoint B) :=
    LanglandsTheory.Hecke.isUniversallyLeftAdjointable_of_isPointwiseEquivalence
      (isPointwiseEquivalence_of_rlp (trivialFibrations_proj hB))
  rw [FurtherTheory.hom_ext_point (toPoint (F.obj X)) (f ≫ toPoint B)]
  exact IsUniversallyLeftAdjointable.comp (fun A t => hg.isLeftAdjointableAt_field _) hv

end SatakeTheory.CoarseFunctor
