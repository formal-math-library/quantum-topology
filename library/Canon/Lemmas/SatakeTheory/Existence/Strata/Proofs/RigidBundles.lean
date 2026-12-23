import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.OneLabelMiddle
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.TrivialBundleEdges
import Canon.Lemmas.SatakeTheory.Existence.Steps.Proofs.BundleKernel
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TrivialBundles

/-!
# Rigid sheaves on chains with bundles

Pullback of sheaves on the middle spaces along the trivial bundles is faithful on chains around
separate points.  So classes of sheaves on the middle spaces are rigid when they are given by rigid
classes of crystals on the local Hecke spaces.

## Main definitions and results

* `SatakeTheory.faithful_trivialMiddle`: pullback over one operation.
* `SatakeTheory.trivialPullbackHo`: pullback over one tuple of colours.
* `SatakeTheory.isRigid_trivialPullbackHo`: rigidity.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  ClassicalLanglands FactorisationOperation LanglandsTheory
open SatakeTheory.LocalHecke (colourIdentity)

noncomputable section

namespace SatakeTheory

/-- Labels of a tuple with separate labels do not meet. -/
theorem eq_of_labelsMeet {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {e : (operationTupleFunctor X).Elements} (he : (colour e.1.1).cluster = ⊥)
    {i j : TupleLabel X e} (h : LabelsMeet X e i j) : i = j :=
  by_contra fun hij => h (e.2.down.2 i j fun h' => hij (by rw [he] at h'; exact h'))

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {W : Prestack k}
  {π : Prestack.point k ⟶ W}
  (hπ : ∀ K : Prestack k, (sheafHomotopyMap
    (Prestack.prod.lift (Prestack.toPoint K ≫ π) (𝟙 K))).Faithful)
  (hW : PreservesFiniteProductsOfPoints W.obj)
  (hA : leftFibrations (lift (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  (hM : leftFibrations (lift (middleSpace.toOperation k H (spectralSpace X W))
    (middleSpace.toAlgebras k H (spectralSpace X W))))

include hπ hW in
/-- **On chains around separate points** pullback along the trivial bundles is faithful. -/
theorem faithful_trivialMiddle {ρ : FactorisationOperation.{u + 1}} (hρ : (colour ρ).cluster = ⊥) :
    (sheafHomotopyMap (operationPrestackMap
      (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) _)
      (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) _) hM hA
      ρ)).Faithful := by
  let t : operationPoints (automorphicPoints.toOperation k H X) ρ ⟶ (operationTuples X).left :=
    pullback.snd _ _ ≫ automorphicPoints.toTuples k H X
  have e := automorphicPoints.toTuples_hom k H X
  have ht : t ≫ (operationTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ) := by
    refine (Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·) ?_).trans
      (pullback.condition.symm.trans (SSet.comp_const _ _)))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) e)
  have ht' : t ≫ operationTuples.toAlgebras X = (operationPrestack
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) hA ρ).proj :=
    (Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) e)))
  have hf := isExactFunctor_sheafHomotopyMap (operationPrestackMap
      (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) _)
      (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) _) hM hA ρ)
  have h {Z : SSet.{u + 1}} (f : (automorphicPoints k H X).left ⟶ Z) :=
    middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) f
  let p := operationPrestackMap (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl hA hM ρ
  have hs : operationPrestackMap (h _) (h _) hM hA ρ ≫ p = 𝟙 _ :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (operationPointsMap_section (g := middleSpace.toChains k H (spectralSpace X W)) rfl
        (middleSpace.ofSection_toChains k H (spectralSpace.ofPoint_hom X π)) (h _) ρ))
  have hsb : operationPointsMap (h _) ρ ≫ (pullback.snd _ _ ≫
      middleSpace.toSpace k H (spectralSpace X W)) = t ≫ spectralSpace.ofPoint X π := by
    rw [operationPointsMap_snd_assoc, middleSpace.ofSection, pullback.lift_fst, Category.assoc]
  have key {M N} {φ : M ⟶ N} (hφ) : φ = 0 :=
    eq_zero_of_separate (isLabelling_labelMap ht) ht' (isPullback_toSpace H (spectralSpace X W) ρ)
      hs hsb hπ hW (fun i j x hx => by
        have hl := isLabelling_labelMap ht
        refine (hl.bijective x (hl.isHecke x i)).1 (eq_of_labelsMeet ?_ hx)
        rw [operation_tupleAt ht x]
        exact hρ) hφ
  have := hf.additive
  exact ⟨fun {M N} a b hab => sub_eq_zero.1 (key (by rw [Functor.map_sub, hab, sub_self]))⟩

end

section

variable {k : Type u} [Field k] [CharZero k] {V V' : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {ω' : V' ⟶ nerve FactorisationOperation.{u + 1}} {a' : V' ⟶ animatedAlgebras k}
  (hV : leftFibrations (lift ω a)) (hV' : leftFibrations (lift ω' a')) {g : V' ⟶ V}
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') [InnerFibration (sheafFamily.proj ω a)]
  [InnerFibration (sheafFamily.proj ω' a')]

/-- Pullback of sheaves over one colour is faithful when it is on the points over the colour. -/
theorem faithful_tuplePullbackHo {Y : FactorisationOperad.{u + 1}} {i : Fin Y.index.card}
    (hi : ∀ t, t = i) (h : (colourPullbackHo hV hV' hω ha Y i).Faithful) :
    (tuplePullbackHo hω ha Y).Faithful := by
  have : (Functor.pi' (colourSheafHo hV Y)).IsEquivalence := isEquivalence_pi'_colourSheaf hV Y
  have : (colourSheafHo hV Y i).Faithful := ⟨fun e =>
    (Functor.pi' (colourSheafHo hV Y)).map_injective (funext fun t => hi t ▸ e)⟩
  obtain ⟨j⟩ := nonempty_tuplePullbackHo_comp hV hV' hω ha Y i
  have := Functor.Faithful.of_iso j.symm
  exact Functor.Faithful.of_comp (tuplePullbackHo hω ha Y) (colourSheafHo hV' Y i)

end

section

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)] (hA : HopfAlgebra.IsReductive k A)
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj} (hη : IsClassifyingStack k A η)
  {π : Prestack.point k ⟶ W} (hπ : IsTrivialTorsorPoint k A η π)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (middleSheaves.proj k H (spectralSpace X W))]
  (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  (hq' : IsCoCartesianFibration (middleSheaves.proj k H (spectralSpace X W)))

variable (k H X π) in
/-- Pullback along the trivial bundles over one tuple of colours. -/
@[reducible] def trivialPullbackHo (Y : FactorisationOperad.{u + 1}) :=
  tuplePullbackHo (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π)
    (automorphicPoints.toOperation k H X)) (middleSpace.ofSection_toChains_assoc k H
      (spectralSpace.ofPoint_hom X π) (automorphicPoints.toAlgebras k H X)) Y

include hA hη hπ in
/-- **Sheaves on the middle spaces are rigid** when they are so on the trivial bundles. -/
theorem isRigid_trivialPullbackHo (hP : PreservesFiniteProductsOfPoints W.obj)
    {𝒥 𝒩 : ∀ Y, ObjectProperty (StableHomotopy (isStableCategory_fibreQCat
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) Y))}
    [∀ Y, (𝒥 Y).IsClosedUnderIsomorphisms]
    (h𝒩 : (hasColourStrata_sheafTransport (localLabelledSpace hL hH)
      hq).stratification.IsClosedOnStrata 𝒩)
    (hr : (hasColourStrata_sheafTransport (localLabelledSpace hL hH) hq).stratification.IsRigid
      𝒥 𝒩) :
    (hasColourStrata_sheafTransport (middleLabelledSpace hL hH W hP) hq').stratification.IsRigid
      (fun Y => (𝒥 Y).inverseImage (trivialPullbackHo k H X π Y))
      fun Y => (𝒩 Y).inverseImage (trivialPullbackHo k H X π Y) := by
  refine isRigid_tuplePullbackHo _ _ (middleLabelledSpace hL hH W hP) hq' hq
    (fun _ => isCoCartesianEdge_toChains hH π) (localLabelledSpace hL hH) (fun U ⟨c, hc, hU⟩ => ?_)
    (hasLocalPush_middleSpace hL hH hP hη hπ) h𝒩 hr
  have hf := faithful_trivialMiddle (faithful_trivialBundle hA hη hπ) hP
    (leftFibrations_localPoints hL) (leftFibrations_middleSpace W hL)
    (ρ := colourIdentity U c) hU
  exact faithful_tuplePullbackHo (leftFibrations_middleSpace W hL) (leftFibrations_localPoints hL)
    _ _ hc hf

end

end SatakeTheory
