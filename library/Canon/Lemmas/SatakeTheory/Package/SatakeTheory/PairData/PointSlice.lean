import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowJetChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowPairCuts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowSquares
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.SliceReading

/-!
# Moved classes of the family of a pair, read at a point of the line

At a point `t` of the line the multiplication of the family of windows is a smooth map from the pair
of windows to the lattices of the level.  When each family of classes by codimension along that map
moves classes as a fixed map reads them after an endomorphism, so does each one along the
multiplication of the family, for the classes restricted to `t`.

## Main definitions

* `SatakeTheory.pointMult`: the multiplication at a point.

## Main results

* `SatakeTheory.isMapSlice_familyMult`: it is the value of the multiplication of the family.
* `SatakeTheory.exists_reading_at_point`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake

open scoped Polynomial

open Polynomial (X C)

namespace SatakePackage.SatakeTheory

attribute [local instance] hasModuleExt SheafOfModules.isGrothendieckAbelian
  HasFiniteBiproducts.of_hasFiniteProducts zariskiTopologyPoints smooth_line
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

section Slice

variable {k : Type u} [Field k] [CharZero k] {S S₀ : Over (Spec (CommRingCat.of k))} [Smooth S.hom]
  (p : S ⟶ S₀) (s : Γ(S.left, ⊤)) [(sliceImage p s).Additive]
  [PreservesFiniteLimits (sliceImage p s)] [PreservesFiniteColimits (sliceImage p s)]
  {O : SheafOfModules.{u} (differentialOperatorSheaf S)}
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀)} (r : O ⟶ (modulePullback p).obj O₀)
  [PreservesFiniteLimits (modulePullback p)] [PreservesFiniteColimits (modulePullback p)]

/-- The Gysin map of a slice is bijective when inverse image and following by the cut are. -/
theorem bijective_gysinClass_slice {M : SheafOfModules.{u} (differentialOperatorSheaf S₀)} {n : ℕ}
    (hp : Function.Bijective fun y : Ext.{u} O₀ M n =>
      (Ext.mk₀ r).comp (y.mapExactFunctor (modulePullback p)) (zero_add n))
    (hcut : Function.Bijective fun x : Ext.{u} O ((modulePullback p).obj M) n =>
      x.comp (cut s ((modulePullback p).obj M)) rfl) :
    Function.Bijective (gysinClass (sliceImage p s)
      ((Ext.mk₀ r).comp (cut s ((modulePullback p).obj O₀)) (zero_add 1))
        (N := M) (m := n) rfl) :=
  have : (modulePullback p ⋙ cutTarget s).Additive := inferInstanceAs (sliceImage p s).Additive
  have : PreservesFiniteLimits (modulePullback p ⋙ cutTarget s) :=
    inferInstanceAs (PreservesFiniteLimits (sliceImage p s))
  have : PreservesFiniteColimits (modulePullback p ⋙ cutTarget s) :=
    inferInstanceAs (PreservesFiniteColimits (sliceImage p s))
  bijective_gysinClass_cutClass (shortExact_localisationSequence s) (cutProjection s)
    (modulePullback p) r hp hcut

end Slice

section Parameters

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {A : Type u} [CommRing A] [Algebra k A] (a b : ℕ) (x y : A) (φ : A →ₐ[k] k)

/-- The square of the slices at a point of the parameters with the multiplication of the family. -/
theorem pairSlice_familyMult_point :
    pairSlice ρ a b φ ≫ familyMult ρ a b x =
      (pairSlice ρ a b φ ≫ familyMult ρ a b x ≫ prod.fst) ≫ rationalSlice φ _ := by
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, Category.assoc, rationalSlice, prod.lift_fst,
      Category.comp_id]
  · rw [Category.assoc, familyMult_snd, pairSlice, prod.map_fst_assoc, rationalSlice,
      prod.lift_snd, ← Category.assoc, comp_toBaseOver, Category.assoc, rationalSlice,
      prod.lift_snd, ← Category.assoc, comp_toBaseOver]

variable [Algebra.Smooth k A]
  [Smooth ((graphAmbient ρ a b ⨯ baseOver k A) ⨯ graphAmbient ρ 0 a).hom]
  [Smooth (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a).hom]
  (h0 : φ y = 0) (huniq : ∀ φ' : A →ₐ[k] k, φ' y = 0 → φ' = φ)
  (hd : SmoothOfRelativeDimension 1 (baseOver k A).hom) [CharZero k] [IsAlgClosed k]
  [(sliceImage (pairRetraction ρ a b x φ) (pairParameter ρ a b y)).Additive]
  [PreservesFiniteLimits (sliceImage (pairRetraction ρ a b x φ) (pairParameter ρ a b y))]
  [PreservesFiniteColimits (sliceImage (pairRetraction ρ a b x φ) (pairParameter ρ a b y))]

include h0 huniq hd in
/-- **The multiplication of the family of windows at a point of the parameters.** -/
theorem isMapSlice_familyMult (δ : ℕ) :
    IsMapSlice (pairRetraction ρ a b x φ) (pairParameter ρ a b y) (familyMult ρ a b x)
      (pairSlice ρ a b φ ≫ familyMult ρ a b x ≫ prod.fst) prod.fst
      (parameterFunction (ρ.latticeAmbient b k) y) δ := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  have : Smooth ((graphAmbient ρ a b ⨯ graphAmbient ρ 0 a) ⨯ baseOver k A).hom :=
    (prodVariety (prodVariety (graphVariety ρ a b) (graphVariety ρ 0 a))
      (parameterVariety k A)).property.1
  exact
    { source := ⟨prodVariety (prodVariety (graphVariety ρ a b) (parameterVariety k A))
        (graphVariety ρ 0 a), rfl⟩
      source₀ := ⟨prodVariety (graphVariety ρ a b) (graphVariety ρ 0 a), rfl⟩
      target := ⟨prodVariety (ambientVariety ρ b) (parameterVariety k A), rfl⟩
      target₀ := ⟨ambientVariety ρ b, rfl⟩
      smooth := smooth_familyMult ρ a b x
      smooth₀ := smooth_pairSlice_familyMult ρ a b x φ
      square := (familyMult_sliceRetraction ρ a b x φ).symm
      function := familyMult_appTop_parameterFunction ρ a b x y
      slice := by
        refine ⟨pairSlice ρ a b φ, isClosedImmersion_pairSlice ρ a b φ,
          fun M hM => nonempty_sliceImage_pairSlice_iso_pushforward ρ a b x φ I h0 huniq hd hM,
          preimage_codimensionLocus_of_square _ _ _ (rationalSlice φ _)
            (pairSlice_familyMult_point ρ a b x φ) 1 (fun m z hz => ?_)
            (fun m z hz => mem_dimensionLocus_rationalSlice _ hd hz) δ⟩
        obtain ⟨U, -, -, hU⟩ := exists_pairSliceIso ρ a b x φ
        refine mem_dimensionLocus_of_isIso U.hom ?_
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hU]
        exact mem_dimensionLocus_rationalSlice _ hd hz
      surjective := fun M N hM hN n =>
        (bijective_mapExactFunctor_sliceImage_pairSlice ρ a b x φ I h0 huniq hd hM hN n).2 }

end Parameters

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a b : ℕ) (t : k)

/-- **The multiplication of the family of windows at a point of the line.** -/
abbrev pointMult : graphAmbient ρ a b ⨯ graphAmbient ρ 0 a ⟶ ρ.latticeAmbient b k :=
  pairSlice ρ a b (Polynomial.aeval t : k[X] →ₐ[k] k) ≫ familyMult ρ a b (X : k[X]) ≫ prod.fst

variable [Smooth ((graphAmbient ρ a b ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom]
  [Smooth (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a).hom]

variable [CharZero k] [IsAlgClosed k]
  [PreservesFiniteLimits (modulePullback (familyMult ρ a b (X : k[X])))]
  [PreservesFiniteColimits (modulePullback (familyMult ρ a b (X : k[X])))]
  [PreservesFiniteLimits (modulePullback (pointMult ρ a b t))]
  [PreservesFiniteColimits (modulePullback (pointMult ρ a b t))]
  [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X]))).Additive]
  [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X]))).Linear k]
  [PreservesFiniteLimits (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])))]
  [PreservesFiniteColimits (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])))]
  [PreservesFiniteLimits
    (modulePullback (pairRetraction ρ a b (X : k[X]) (Polynomial.aeval t)))]
  [PreservesFiniteColimits
    (modulePullback (pairRetraction ρ a b (X : k[X]) (Polynomial.aeval t)))]
  [(sliceImage (pairRetraction ρ a b (X : k[X]) (Polynomial.aeval t))
    (pairParameter ρ a b (X - C t : k[X]))).Additive]
  [(sliceImage (pairRetraction ρ a b (X : k[X]) (Polynomial.aeval t))
    (pairParameter ρ a b (X - C t : k[X]))).Linear k]
  [PreservesFiniteLimits (sliceImage (pairRetraction ρ a b (X : k[X]) (Polynomial.aeval t))
    (pairParameter ρ a b (X - C t : k[X])))]
  [PreservesFiniteColimits (sliceImage (pairRetraction ρ a b (X : k[X]) (Polynomial.aeval t))
    (pairParameter ρ a b (X - C t : k[X])))]
  -- the module of the family with its fibre
  {L : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X]))}
  [Mono ((localisationUnit (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X]))).app L)]
  {N : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (hN : IsHolonomicDModule N)
  (θ : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X]))).obj L ≅
    (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X]))).obj N)
  (hc : ∀ n, Function.Bijective (gysinClass
    (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])))
    (sliceClass prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])))
      (N := N) (m := n) rfl))
  -- the family of the source and its fibre
  {K : SheafOfModules.{u}
    (differentialOperatorSheaf ((graphAmbient ρ a b ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a))}
  {K₀ : SheafOfModules.{u}
    (differentialOperatorSheaf (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a))}
  (hK₀ : IsHolonomicDModule K₀) (δ : ℕ)
  {Ψ : ∀ n, Ext ((modulePullback (familyMult ρ a b (X : k[X]))).obj L) K n}
  (hΨ : Ψ ∈ codimensionClasses (familyMult ρ a b (X : k[X])) δ L K)
  {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 a))}
  (z₀ : Z ≅ structureModule (graphAmbient ρ 0 a))
  -- moved classes of the fibre
  (R : (∀ n, Ext (structureModule (ρ.latticeAmbient b k)) N n) →
    ∀ n, Ext (((externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).obj
      (structureModule (graphAmbient ρ a b))).obj Z) K₀ n)
  (hR : ∀ (v : ((externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).obj
      (structureModule (graphAmbient ρ a b))).obj Z ⟶
        (modulePullback (pointMult ρ a b t)).obj (structureModule (ρ.latticeAmbient b k))),
    ∀ Φ ∈ codimensionClasses (pointMult ρ a b t) δ N K₀, ∃ w : N ⟶ N, ∀ ζ,
      gradedPre v (gradedComp (gradedMap (modulePullback (pointMult ρ a b t)) ζ) Φ) =
        R (gradedPost ζ w))

set_option maxHeartbeats 1600000 in
-- the windows are compared with products of varieties by unfolding
include hN hK₀ hΨ z₀ hR in
/-- **Moved classes of the family of a pair are read at a point of the line** as those of the
multiplication at that point are. -/
theorem exists_reading_at_point
    (u : ((externalProduct (graphAmbient ρ a b ⨯ baseOver k k[X]) (graphAmbient ρ 0 a)).obj
        (structureModule (graphAmbient ρ a b ⨯ baseOver k k[X]))).obj Z ⟶
      (modulePullback (familyMult ρ a b (X : k[X]))).obj (structureModule _))
    (r : ((externalProduct (graphAmbient ρ a b ⨯ baseOver k k[X]) (graphAmbient ρ 0 a)).obj
        (structureModule (graphAmbient ρ a b ⨯ baseOver k k[X]))).obj Z ⟶
      (modulePullback (pairRetraction ρ a b (X : k[X]) (Polynomial.aeval t))).obj
        (((externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).obj
          (structureModule (graphAmbient ρ a b))).obj Z))
    (r' : CutHom (pairRetraction ρ a b (X : k[X]) (Polynomial.aeval t))
      (pairParameter ρ a b (X - C t : k[X])) K K₀) (hr : IsIso r) :
    ∃ w : N ⟶ N, ∀ (ξ : ∀ n, Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n)
      (z : ∀ n, Ext (((externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).obj
        (structureModule (graphAmbient ρ a b))).obj Z) K₀ n),
      ClassesRestrictTo (pairRetraction ρ a b (X : k[X]) (Polynomial.aeval t))
        (pairParameter ρ a b (X - C t : k[X])) r r'
        (gradedPre u (gradedComp (gradedMap (modulePullback (familyMult ρ a b (X : k[X]))) ξ) Ψ))
          z →
      z = R (gradedPost ((sliceFactorFibre prod.fst
        (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])) θ hc).restrict ξ) w) := by
  have hO : IsHolonomicDModule (((externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).obj
      (structureModule (graphAmbient ρ a b))).obj Z) :=
    isHolonomicDModule_externalProduct ‹_› isHolonomicDModule_structureModule
      ((IsHolonomicDModule (X := graphAmbient ρ 0 a)).prop_of_iso z₀.symm
        isHolonomicDModule_structureModule)
  have v₀ : ((externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).obj
      (structureModule (graphAmbient ρ a b))).obj Z ≅
        structureModule (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a) :=
    ((externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).obj
      (structureModule (graphAmbient ρ a b))).mapIso z₀ ≪≫
        externalProductStructureIso (graphAmbient ρ a b) (graphAmbient ρ 0 a)
          (structureModule (graphAmbient ρ a b)) ≪≫ transferPullbackEvalIso prod.fst
  exact IsMapSlice.exists_reading
    (S := (graphAmbient ρ a b ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)
    (S₀ := graphAmbient ρ a b ⨯ graphAmbient ρ 0 a)
    (T := ρ.latticeAmbient b k ⨯ baseOver k k[X]) (T₀ := ρ.latticeAmbient b k)
    (f := familyMult ρ a b (X : k[X])) (f₀ := pointMult ρ a b t)
    (p := pairRetraction ρ a b (X : k[X]) (Polynomial.aeval t)) (q := prod.fst)
    (s := parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X]))
    (s' := pairParameter ρ a b (X - C t : k[X])) (δ := δ)
    (isMapSlice_familyMult ρ a b (X : k[X]) (X - C t) (Polynomial.aeval t) (by simp)
    (fun φ hφ => Polynomial.algHom_ext (by
      rw [map_sub, sub_eq_zero] at hφ
      rw [hφ, Polynomial.aeval_X]
      exact φ.commutes t)) (smoothOfRelativeDimension_line k) δ) hN θ hc hK₀ hΨ v₀
    (fun M hM e _ n => bijective_gysinClass_slice _ _ e
      (bijective_comp_mapExactFunctor_pairRetraction ρ a b t hO hM e n)
      (bijective_comp_cut_pairRetraction ρ a b t hM z₀ rfl n)) R hR u r r' hr

end SatakePackage.SatakeTheory

end
