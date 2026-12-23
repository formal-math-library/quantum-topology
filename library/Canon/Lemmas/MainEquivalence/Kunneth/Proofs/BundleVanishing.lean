import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurveVanishing
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundleFields
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundlePoints
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundleValues

/-!
# Hecke actions of one colour on products of bundles

Let a group `G` be the product of two, and let a bundle of the second factor depend on a point of
affine space.  Let one colour of `G` act on a crystal on the bundles of `G`.  When the colour
vanishes at the chains on discs over fields that do not come from the first factor, the value of the
action pulls back to the products of bundles of the first factor with these bundles.

## Main results

* `MainEquivalence.mem_pointsOff_localFibreMap_of_cross`: the discs of chains on the curve.
* `MainEquivalence.isUniversalValue_bundles_module`: the value pulls back.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra DerivedGeometry SSet LanglandsStatement LanglandsStatement.HeckeActionOperad
  LanglandsStatement.ModuleOperation LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  SatakeTheory.HeckeKernel SatakeTheory.Tori
open SatakeTheory.LocalHecke (localFibre colourIdentity)

noncomputable section

namespace MainEquivalence

section Discs

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H₂))} {ρ : ModuleOperation.{u + 1}}
  (hφ : DetTransfer.{u, u + 1} φ) {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))

/-- **The disc of a chain on the curve lifts** only if the chain maps to a lifted chain on discs. -/
theorem mem_pointsOff_localFibreMap_of_cross (hρ : (actingInputs ρ).Subsingleton)
    {x : (rootedCurveFibre L ρ).obj}
    (hx : ∀ F : RootedColourChain.{u, u + 1} k H₁ X, IsField F.point.chain.algebra →
      ∀ m : RootedCrossChain χ x.1 ((rootedColourFunctor X hφ).obj F),
        m.chain.operation.inputsBelow ≠ actingInputs x.1.chain.operation)
    {a : Fin ρ.src.points.index.card} (ha : a ∈ actingInputs ρ)
    {a' : Fin (toFinPtd.obj ρ.src).card} (ha' : a' = algebraEmbedding.toFun _ a)
    {o : ρ.toOperationObj ⟶ (⟨ρ.src, ρ.src, 𝟙 ρ.src, a'⟩ : HeckeOperation.{u})}
    (ho : o.pre = 𝟙 ρ.src) {D : (localFibre hL₂ (colourIdentity ρ.src.points a)).obj}
    (hD : (transportObj (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG) o
        ((SatakeTheory.ModuleFibre.chainInclusion hG ρ).obj x)).1 =
      ((colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (exists_isHomLift_of_leftFibrations hL₂)
        (existsUnique_factor_of_leftFibrations hL₂) ⟨ρ.src, ρ.src, 𝟙 ρ.src, a⟩).obj D).1) :
    D ∈ pointsOff (localFibreMap hφ hL₁ hL₂ (colourIdentity ρ.src.points a)) := by
  intro F hF
  refine ⟨fun g => ?_⟩
  let p := HeckeChain.toBase χ hχ
  let κ : ColourOperation.{u + 1} := ⟨ρ.src, ρ.src, 𝟙 ρ.src, a⟩
  let E := colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (exists_isHomLift_of_leftFibrations hL₂)
    (existsUnique_factor_of_leftFibrations hL₂) κ
  let m := transportHom p (exists_isHomLift_of_leftFibrations hG) o
    ((SatakeTheory.ModuleFibre.chainInclusion hG ρ).obj x) ≫ eqToHom hD ≫ (E.map g).1
  have hm : (p.map m).1 ≍ o := by
    refine fst_map_comp_heq ?_ (fiber_map_fst p (E.map g))
    exact (heq_of_eq (congrArg Prod.fst (map_transportHom p _ o _))).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  exact hx ⟨κ, F.1, F.2⟩ hF m
    (inputsBelow_eq_actingInputs hρ ha ha' ho _ x.2 (by subst ha'; rfl) hm)

end Discs

section Values

open Simplicial Opposite Limits InfinityCat SatakeTheory

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k H H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] {φ₁ : H₁ →ₐc[k] H}
  {φ₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L : StackLine (bunStack X (hopfGroup k H))}
  {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R)
  {ℓ : LineExtension (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) L₁ L} {Y Z : HeckeActionOperad.{u + 1}} {g : Y ⟶ Z}

/-- A colour acts at the chains that are no products. -/
theorem exists_leaf_of_mem_pointsOff {b : (bundleLifts (n := n) e ℓ (toLastPart ⟨Y, Z, g⟩)).obj}
    (hb : b ∈ pointsOff (toBundleLifts e ℓ (toLastPart ⟨Y, Z, g⟩)))
    (hb' : IsField ((bundleLifts e ℓ (toLastPart ⟨Y, Z, g⟩)).p.obj b)) :
    ∃ a ∈ actingInputs ⟨Y, Z, g⟩, ∃ j, (startPart (π := toFinPtd) (σ := ComposableArrows.mk₁ g)
      (modulePosition Z)).leaves.orderEmbOfFin rfl j = algebraEmbedding.toFun Y a := by
  obtain ⟨a, ha⟩ : (actingInputs ⟨Y, Z, g⟩).Nonempty := Set.nonempty_iff_ne_empty.2 fun he =>
    not_mem_pointsOff_toBundleLifts e ℓ he b hb'.nontrivial hb
  exact ⟨a, ha, exists_leaf_eq (f := g) ha.1⟩

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {d : DetExtension.{u, u + 1} (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P)}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {χ : RatioFamily.{u, u + 1} L} (hχ₁ : IsDetRatio χ₁)
  (hχ : IsDetRatio χ) (s : RatioRoot ℓ d χ₁ χ) (hH : IsReductive k H) {φ : H →ₐc[k] H₁}
  (h₂ : (φ : H →ₐ[k] H₁).comp (φ₂ : H₂ →ₐ[k] H) =
    (Algebra.ofId k H₁).comp (Bialgebra.counitAlgHom k H₂)) (hφ : DetTransfer.{u, u + 1} φ)
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {t : partPoints (globalOperations χ hχ) (ComposableArrows.mk₁ g) ⟶ moduleFamily k}
  (ht : IsCorrespondenceSection (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
    (ComposableArrows.mk₁ g) t)
  {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y.points) : SSet.{u + 1}) _⦋0⦌}
  (hx : (globalHeckeSheaves.keepColours χ hχ).app _
    ((globalHeckeSheaves χ hχ).δ 1 ⟨ComposableArrows.mk₁ g, t, ht⟩) = x.1)
  (hV : ∀ a, IsZeroAtFields (pointsOff (localFibreMap hφ hL₁ hL (colourIdentity Y.points a)))
    ((SatakeTheory.LocalHecke.colourCrystal hL hH Y.points a).app _ x))
  (hρ : (actingInputs ⟨Y, Z, g⟩).Subsingleton)

include h₂ hx hV hρ in
/-- The crystal at an input vanishes at the chains that are no products. -/
theorem vanishesAt_leafCrystal_of_mem_pointsOff
    (hG₁ : leftFibrations (nerveMap (HeckeChain.toBase χ₁ hχ₁)))
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {b : (bundleLifts (n := n) e ℓ (toLastPart ⟨Y, Z, g⟩)).obj}
    (hb : b ∈ pointsOff (toBundleLifts e ℓ (toLastPart ⟨Y, Z, g⟩)))
    (hb' : IsField ((bundleLifts e ℓ (toLastPart ⟨Y, Z, g⟩)).p.obj b))
    {a : Fin Y.points.index.card} (ha : a ∈ actingInputs ⟨Y, Z, g⟩)
    (j : Fin (startPart (π := toFinPtd) (σ := ComposableArrows.mk₁ g)
        (modulePosition Z)).leaves.card)
    (hj : (startPart (π := toFinPtd) (σ := ComposableArrows.mk₁ g)
      (modulePosition Z)).leaves.orderEmbOfFin rfl j = algebraEmbedding.toFun Y a) :
    VanishesAt (Prestack.sheafClass (leafCrystal (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
        (ModuleFibre.leftFibrations_globalPoints hG) ht (modulePosition Z) j))
        ((operationTransport (HeckeChain.toBase χ hχ)
          (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
          ((SubOperation.toOperation (ComposableArrows.mk₁ g)).map
            (leafHom (π := toFinPtd) (ρ := ComposableArrows.mk₁ g) (modulePosition Z) j))).obj
          ((bundleLiftsInclusion e hχ₁ hχ s hG₁ hG (toLastPart ⟨Y, Z, g⟩)).obj b).fst) :=
  vanishesAt_leafCrystal hχ hG hL hH ht (modulePosition Z) j hj hx fun D hD =>
    isZeroAtFields_iff_vanishesAt.1 (hV a) D (mem_pointsOff_localFibreMap_of_cross hφ hχ hG
      hL₁ hL hρ (x := b.fst) (fun F hF m hm => not_mem_pointsOff_toBundleLifts_of_cross e ℓ h₂ hφ hρ
        b hF m hm hb) ha hj rfl hD) (by
    have e : (bundleLifts e ℓ (toLastPart ⟨Y, Z, g⟩)).p.obj b =
        (localFibre hL (colourIdentity Y.points a)).p.obj D :=
      (transportObj_snd (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG) _ _).trans
        (congrArg (fun c => ((HeckeChain.toBase χ hχ).obj c).2) hD)
    exact e ▸ hb')

include h₂ hx hV hρ hL₁ in
/-- **Universal values at the module pull back to products of bundles** when the colours vanish at
the chains on discs that do not come from the first factor. -/
theorem isUniversalValue_bundles_module [ConnectedSpace (PrimeSpectrum H₁)] (hH₁ : IsReductive k H₁)
    (hu : IsUniversalValue ht (LanglandsTheory.pushHom (π := toFinPtd)
      (σ := ComposableArrows.mk₁ g) (modulePosition Z)) (𝟙 _)) :
    IsUniversalValue (ht.comp_map (moduleFamilyProj k)
      (dgPointsOverMap (globalCoordinateMap (heckeBundleFunctor_toBase (n := n) e hχ₁ hχ s))
        (globalCoordinateMap_toAlgebras _)) (globalCoordinateMap_operations _)
        (pullback.lift_snd _ _ _)) (LanglandsTheory.pushHom (π := toFinPtd)
          (σ := ComposableArrows.mk₁ g) (modulePosition Z)) (𝟙 _) :=
  have hG₁ := (leftFibrations_chains hH₁).2 L₁ χ₁ hχ₁
  have hG := (leftFibrations_chains hH).2 L χ hχ
  isUniversalValue_heckeBundles e hχ₁ hχ s hG₁ hG ht
    ((isAlgebraDatum_globalCoordinateSpace χ₁ hχ₁ n).leftFibrations_lift hH₁)
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG (ComposableArrows.mk₁ g)
      (modulePosition Z)) (fun a b _ => bijective_toBundleLifts_map e ℓ a b)
    (isUniversallyLeftAdjointable_toBundleLifts e ℓ hH hρ)
    (isSeenAtFields_bundleLifts e ℓ hH₁ hH hρ)
    (fun _ hb hb' => (exists_leaf_of_mem_pointsOff e hb hb').elim fun _ ha => ha.2.imp fun j hj =>
      vanishesAt_leafCrystal_of_mem_pointsOff e hχ₁ hχ s hH h₂ hφ hL₁ hL ht hx hV hρ hG₁ hG hb hb'
        ha.1 j hj) hu

end Values

end MainEquivalence

end
