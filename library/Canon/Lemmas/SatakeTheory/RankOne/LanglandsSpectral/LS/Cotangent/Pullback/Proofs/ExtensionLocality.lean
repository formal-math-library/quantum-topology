import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.AtlasSquare
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ExtensionCone
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ExtensionFamilyFlat
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Pullback.Proofs.ClassifyingSquares

/-!
# Classifying stacks are local along extensions by pullback squares of complexes

Let `H` be a smooth affine group over a field of characteristic zero.  The square of a cone shows
that points over `A ⊕ C` are in the image of the atlas of `BH` as soon as their restrictions to
`A` are.  So `BH` is local along the extensions of the semifree algebras under a resolution of a
field `K` by squares of complexes of `K`-vector spaces that are pullbacks along surjections.

## Main results

* `LanglandsSpectral.mem_range_of_complexExtensionFst`: reflection along the augmentations.
* `LanglandsSpectral.isLocalAlong_extensionFamily_of_isClassifyingStack`,
  `LanglandsSpectral.isLocalAlong_extensionFamily_classifyingStack`: the locality.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration
open CommDGAlgCat DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
open scoped ZeroObject

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {K : Type u} [Field K] [Algebra k K]
  {S₀ : StrictSemifree k} (e : S₀.obj.zeroHomology ≃ₐ[k] K)

section Smooth

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  {W : Over (animatedAlgebras k : SSet.{u + 1})} {η : classifyingPoints k H ⟶ W}
  (hη : IsUniversalMapTo IsDerivedStack η)
  (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget W.left) ≫
      arrowSource W.left)
    ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k)))))

include hT hη hloop

/-- The stack is local along the family when the legs reflect the image of the atlas. -/
theorem isLocalAlong_extensionFamily_of_reflects
    (D : WithInitial WalkingCospan ⥤ ChainComplex (ModuleCat.{u} K) ℕ)
    (hpb : ∀ n x y, squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inl) n x =
        squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inr) n y →
      ∃! z, squareMapAt D (WithInitial.homTo WalkingCospan.left) n z = x ∧
        squareMapAt D (WithInitial.homTo WalkingCospan.right) n z = y)
    (hsurj : ∀ n, Function.Surjective
      (squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inl) n))
    (hrefl : ∀ T {j j' : WalkingCospan} (g : j ⟶ j') {x z : W.left _⦋0⦌} (d : Edge x z),
      W.hom.app _ d.edge =
          (resolutionEdge (((extensionFamily e D).obj T).map (WithInitial.incl.map g))).edge →
        z ∈ Set.range ((torsorAtlas η).left.app (op ⦋0⦌)) →
          x ∈ Set.range ((torsorAtlas η).left.app (op ⦋0⦌)))
    (T : Under S₀) :
    SSet.IsLocalAlong (Over.homMk (nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan)) rfl :
        Over.mk (nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan) ≫
          resolvedDiagram ((extensionFamily e D).obj T)) ⟶
          Over.mk (resolvedDiagram ((extensionFamily e D).obj T))) W := by
  refine isLocalAlong_member_of_isClassifyingStack hT hη hloop (extensionFamily e D)
    (extensionUnit e D) (extensionFamily_connective e D)
    (fun l _ _ f _ => isPushout_extensionUnit e f D l)
    (fun l _ _ f hf => isFlatMap_extensionFamily e f D l hf)
    (fun c l _ => exists_retraction_extensionUnit e D c l)
    (fun c => existsUnique_extendedSquares (underZeroMap e c) D hpb hsurj)
    (fun c => surjective_extendedSquares (underZeroMap e c) D hsurj) (fun c => ⟨?_, ?_⟩) hrefl T
  · exact surjective_homologyZeroMap_of_surjective _ (complexExtension_connective k _)
      (surjective_extendedSquares (underZeroMap e c) D hsurj)
  · let g := (extendComplexes (underZeroMap e c)).map
      (D.map (WithInitial.incl.map WalkingCospan.Hom.inl))
    exact isNilpotent_ker_of_mul_eq_zero _ fun x y hx hy =>
      mul_eq_zero_of_homologyZeroMap_map g x y hx hy

/-- **Points over `A ⊕ C` are in the image of the atlas when their restrictions to `A` are.** -/
theorem mem_range_of_complexExtensionFst (C : ChainComplex (ModuleCat.{u} K) ℕ) (T : Under S₀)
    {x z : W.left _⦋0⦌} (d : Edge x z)
    (hd : W.hom.app _ d.edge = (resolutionEdge
      (complexExtensionFst k (extendedComplex (underZeroMap e T) C))).edge)
    (hz : z ∈ Set.range ((torsorAtlas η).left.app (op ⦋0⦌))) :
    x ∈ Set.range ((torsorAtlas η).left.app (op ⦋0⦌)) := by
  have := animatedAlgebras.quasicategory k
  have hW := hη.1
  have hE := rlp_slice_torsorVertex _ η hη.1 (isStronglyInitial_ofAlgebraFunctor_ground k)
  have hp : leftFibrations (torsorAtlas η).left :=
    have := hη.1.innerFibration
    have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
    leftFibrations_sliceEnd _
  let Z : ChainComplex (ModuleCat.{u} K) ℕ := 0
  let F : Under S₀ → ChainComplex (ModuleCat.{u} K) ℕ ⥤ CommDGAlgCat.{u} k := fun c =>
    extendComplexes (underZeroMap e c) ⋙ complexExtensionFunctor k
  have hconn : ∀ c (E : ChainComplex (ModuleCat.{u} K) ℕ), ∀ i < 0, ((F c).obj E).obj.deg i = ⊥ :=
    fun c E => complexExtension_connective k _
  have hc : ∀ c, IsHomologyBijective ((F c).map (0 : coneOf C ⟶ Z)) := fun c =>
    isHomologyBijective_cone_to_zero C (underZeroMap e c)
  -- the classifying stack is local along the square of the cone
  have hloc := isLocalAlong_extensionFamily_of_reflects e hT hη hloop
    (LanglandsSpectral.coneSquare C)
    (fun n x y hxy => by
      let x' : C.X n × shiftTerm C n := x
      refine ⟨x'.1, ⟨Prod.ext rfl (hxy.trans rfl).symm, (subsingleton_zero_term n).elim _ _⟩,
        fun w hw => congrArg Prod.fst hw.1⟩)
    (fun n y => ⟨((0, y) : C.X n × shiftTerm C n), rfl⟩)
    (fun c {j j'} g {x z} d hd hz => by
      match j, j', g with
      | _, _, WalkingCospan.Hom.id i =>
        refine mem_range_of_retraction (torsorAtlas η) hW hp (r := 𝟙 _) ?_ d hd hz
        exact (Category.comp_id _).trans ((congrArg _ (CategoryTheory.Functor.map_id _ _)).trans
          (CategoryTheory.Functor.map_id _ _))
      | _, _, WalkingCospan.Hom.inl =>
        refine mem_range_of_augmentation hW hp (a := (F c).map (0 : coneOf C ⟶ Z))
          (a' := (F c).map (0 : shiftedComplex C ⟶ Z)) ?_ (fun d' hd' hz' =>
            mem_range_of_isHomologyBijective (torsorAtlas η) hW hp (hconn c _) (hconn c _) (hc c)
              d' hd' hz') d hd hz
        exact ((F c).map_comp _ _).symm.trans (congrArg (F c).map ((isZero_zero _).eq_of_tgt _ _))
      | _, _, WalkingCospan.Hom.inr =>
        refine mem_range_of_retraction (torsorAtlas η) hW hp
          (r := (F c).map (0 : shiftedComplex C ⟶ Z)) ?_ d hd hz
        exact ((F c).map_comp _ _).symm.trans ((congrArg (F c).map
          ((isZero_zero _).eq_of_src _ (𝟙 Z))).trans ((F c).map_id _)))
    T
  refine mem_range_of_augmentation hW hp (a := (F T).map (0 : C ⟶ Z))
    (a' := complexExtensionInl k (extendedComplex (underZeroMap e T) Z)) ?_ (fun d' hd' hz' => ?_)
    d hd hz
  · have hz₀ : ∀ n, Subsingleton ((extendedComplex (underZeroMap e T) Z).X n) := fun n =>
      have := subsingleton_zero_term (K := K) n
      subsingleton_extendedModule _ _
    exact hom_ext_apply fun v => TrivSqZeroExt.ext
      ((TrivSqZeroExt.fst_inl _ _).trans (fst_complexAlgHom (AlgHom.id k _) _
        (fun n t c => (((extendComplexes (underZeroMap e T)).map (0 : C ⟶ Z)).f n).hom.map_smul t c)
        v).symm) (ComplexTotal.ext fun n => (hz₀ n).elim _ _)
  · exact mem_range_apex_of_isHomologyBijective
      (hasBackLifts_torsorAtlas η hT hW hloop) hW hp hE
      ((extensionFamily e (LanglandsSpectral.coneSquare C)).obj T)
      (fun l => extensionFamily_connective e _ l T)
      (bijective_homologyZeroMap_coneSquare C (underZeroMap e T)) hloc
      (c := (F T).map (0 : coneOf C ⟶ Z))
      (((F T).map_comp _ _).symm.trans (congrArg (F T).map ((isZero_zero _).eq_of_tgt _ _)))
      (hc T) d' hd' hz'

/-- **A classifying stack is local along the extensions by a pullback square of complexes along
a surjection.** -/
theorem isLocalAlong_extensionFamily_of_isClassifyingStack
    (D : WithInitial WalkingCospan ⥤ ChainComplex (ModuleCat.{u} K) ℕ)
    (hpb : ∀ n x y, squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inl) n x =
        squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inr) n y →
      ∃! z, squareMapAt D (WithInitial.homTo WalkingCospan.left) n z = x ∧
        squareMapAt D (WithInitial.homTo WalkingCospan.right) n z = y)
    (hsurj : ∀ n, Function.Surjective
      (squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inl) n))
    (T : Under S₀) :
    SSet.IsLocalAlong (Over.homMk (nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan)) rfl :
        Over.mk (nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan) ≫
          resolvedDiagram ((extensionFamily e D).obj T)) ⟶
          Over.mk (resolvedDiagram ((extensionFamily e D).obj T))) W := by
  have := animatedAlgebras.quasicategory k
  have hp : leftFibrations (torsorAtlas η).left :=
    have := hη.1.innerFibration
    have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
    leftFibrations_sliceEnd _
  exact isLocalAlong_extensionFamily_of_reflects e hT hη hloop D hpb hsurj
    (fun c {_ _} g {_ _} d hd hz => mem_range_of_augmentation hη.1 hp
      (complexExtensionFunctor_map_fst
        ((extendComplexes (underZeroMap e c)).map (D.map (WithInitial.incl.map g))))
      (fun d' hd' hz' => mem_range_of_complexExtensionFst e hT hη hloop _ c d' hd' hz') d hd hz) T

end Smooth

/-- **The classifying stack of an affine group of finite type is local along the extensions by a
pullback square of complexes along a surjection.** -/
theorem isLocalAlong_extensionFamily_classifyingStack {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
    (hη : IsClassifyingStack k H η)
    (D : WithInitial WalkingCospan ⥤ ChainComplex (ModuleCat.{u} K) ℕ)
    (hpb : ∀ n x y, squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inl) n x =
        squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inr) n y →
      ∃! z, squareMapAt D (WithInitial.homTo WalkingCospan.left) n z = x ∧
        squareMapAt D (WithInitial.homTo WalkingCospan.right) n z = y)
    (hsurj : ∀ n, Function.Surjective
      (squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inl) n))
    (T : Under S₀) :
    SSet.IsLocalAlong (Over.homMk (nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan)) rfl :
        Over.mk (nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan) ≫
          resolvedDiagram ((extensionFamily e D).obj T)) ⟶
          Over.mk (resolvedDiagram ((extensionFamily e D).obj T))) Z.obj :=
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  isLocalAlong_extensionFamily_of_isClassifyingStack e (isEquivalence_toAnimated k) hη
    (isInitialOver_torsorArrows_of_finiteType hη _) D hpb hsurj T

end SatakeTheory.RankOne.LanglandsSpectral

end
