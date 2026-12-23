import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectStackTransfer
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousPush
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.ExteriorInvariants
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ConstantFunctions
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.GeneratingProducts

/-!
# Maps between constant families over the local systems of rank one

The stack `L` of local systems of rank one is the product of a derived point `O` and of perfect
stacks with constant functions.  So inverse images of sheaves along `L × B ⟶ O × B` are full, and
those along `B ⟶ O × B` detect isomorphisms.  Hence a map between inverse images along `L × B ⟶ B`
is invertible if it is so at one local system.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.MainEquivalence.isGenerating_lift_point`: the points of a derived point.
* `SatakeTheory.MainEquivalence.full_pullback_prodMap`: perfect stacks with constant functions.
* `SatakeTheory.MainEquivalence.isIso_of_isIso_constant`: maps between constant families.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsStatement

namespace SatakeTheory.MainEquivalence

section Points

open Simplicial Opposite SSet InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  InfinityCat.SymmetricMonoidalInfinityCategory
open Limits (IsZero zero_comp)

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {L O T V : Prestack k}

/-- Inverse images along a generating map detect isomorphisms. -/
theorem reflectsIsomorphisms_of_isGenerating {g : T ⟶ V} (hg : IsGenerating hm fun _ : Unit => g) :
    (pullbackColourMap hm g).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    obtain ⟨S, adj, -, h⟩ := hg
    let F := pullbackColourMap hm g
    let P : ObjectProperty (ColoursQCoh hm V) := fun M => IsZero (F.obj M)
    have : P.IsStableUnderShift ℤ := ⟨fun n => ⟨fun M hM =>
      ((shiftFunctor _ n).map_isZero hM).of_iso ((F.commShiftIso n).app M)⟩⟩
    obtain ⟨C, a, b, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
    have hC : P C := Pretriangulated.Triangle.isZero₃_of_isIso₁ _ (F.map_distinguished _ hT) hf
    have h₁ := h P.rightOrthogonal inferInstance ⟨fun r h X x hX =>
      (cancel_mono r.i).1 ((h (x ≫ r.i) hX).trans zero_comp.symm)⟩ (fun i N X x hX =>
        ((adj i).homEquiv _ _).symm.injective (hX.eq_of_src _ _)) C
    exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1
      ((IsZero.iff_id_eq_zero _).2 (h₁ (𝟙 C) hC))

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The image of the inclusion of `B` at a point under products with `B`. -/
theorem lift_point_prodMap (t : Prestack.point k ⟶ L) (f : L ⟶ O) (B : Prestack k) :
    prod.lift (toPoint B ≫ t) (𝟙 B) ≫ prod.map f (𝟙 B) = prod.lift (toPoint B ≫ t ≫ f) (𝟙 B) := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst, Category.assoc,
      prod.lift_fst]
  · rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd, prod.lift_snd]

/-- **Every point of a derived point** `O` gives a generating map from `B` to `O × B`. -/
theorem isGenerating_lift_point (D : DerivedPoint hm O) (o : Prestack.point k ⟶ O)
    (B : Prestack k) : IsGenerating hm fun _ : Unit => prod.lift (toPoint B ≫ o) (𝟙 B) := by
  have := animatedAlgebras.quasicategory k
  have hg : IsStronglyInitial (groundPoint k).1.1 :=
    (isEquivalence_toAnimated k).isStronglyInitial_app (isStronglyInitial_groundSemifree k)
  let z : O.points _⦋0⦌ := (Hom.points o).app _ (groundPoint k).1.1
  have h₀ : O.proj.app _ z = (groundPoint k).1.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj o) (op ⦋0⦌)) _
  have hz : IsStronglyInitial (O.proj.app _ z) := h₀ ▸ hg
  -- the point factors through the slice under its vertex
  have hp := pointSlice.leftFibrations_points O z
  obtain ⟨σ, hσ, -⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hp (Hom.points o) hg
    (pointSlice.identityPoint O z) (pointSlice.toBase_identityPoint O z)
  let S := pointSlice O z
  let p : S ⟶ O := pointSlice.toBase O z
  let j : Prestack.point k ⟶ S := ObjectProperty.homMk (Over.homMk σ
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ O.proj) hσ).trans (Hom.points_proj o))))
  have hj : j ≫ p = o := InducedCategory.hom_ext (Over.OverMorphism.ext hσ)
  let e : B ⟶ prod S B := prod.lift (toPoint B ≫ j) (𝟙 B)
  have hE : InfinityCat.IsEquivalence (Hom.points e) := by
    have := quasicategory_of_leftFibrations B.property
    have := quasicategory_of_leftFibrations (prod S B).property
    have hs : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points (prod.snd S B)) :=
      MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
        (LanglandsTheory.isPullback_points_prodFst S B) (rlp_monomorphisms_pointSlice_proj O z hz)
    refine (isEquivalence_of_trivialFibration _ fun n => hs _
      (MorphismProperty.monomorphisms.infer_property _)).of_comp_right ?_
    rw [show Hom.points e ≫ Hom.points (prod.snd S B) = 𝟙 _ from
      congrArg (fun m : B ⟶ B => Hom.points m) (prod.lift_snd (toPoint B ≫ j) (𝟙 B))]
    exact isEquivalence_of_isIso _
  have ha := isAffineMorphism_pointSlice_toBase O z D.exists_initial
  let D' : DerivedPoint hm O := { D with point := z, initial_proj := hz }
  rw [← hj, ← lift_point_prodMap]
  have hu := generatesUnit_of_unitTriangle D'.baseTriangle
    (exists_affineProjection hm D'.baseIncl hp ha).choose_spec.choose_spec
  exact (isGenerating_of_isPullback p hp ha D'.baseAdj hu (prod.fst O B) (prod.map_fst _ _).symm
    (isPullback_prodMap_fst p B).flip).precomp (fun _ => e) fun _ => hE

/-- **Inverse images along products with a perfect stack** with constant functions are full. -/
theorem full_pullback_prodMap {W : Prestack k} (hW : IsPerfectArtinStack W)
    [(sheafPullback (toPoint W)).Full] [(sheafPullback (toPoint W)).Faithful] (D B : Prestack k) :
    (pullbackColourMap hm (prod.map (prod.snd W D) (𝟙 B))).Full := by
  obtain ⟨_, adj, -⟩ := exists_pushforward_toPoint hm W hW.2.1 hW.2.2
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hm (Prestack.point k))
    (D := qcohMonoidal hm W) (isSymMonFunctor_pullback hm (toPoint W)) adj
  let a := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (toPoint W))
  have : (pullbackColourMap hm (toPoint W)).Full := full_colourPullback (toPoint W)
  have : (pullbackColourMap hm (toPoint W)).Faithful := faithful_colourPullback (toPoint W)
  obtain ⟨_, -⟩ := fullyFaithful_pullback_prodSnd a hW inferInstance (prod D B)
  have := CoarseFunctor.isEquivalence_pullbackColourMap_of_isIso (hm := hm) (prodAssoc W D B).hom
  have w : (prodAssoc W D B).hom ≫ prod.snd W (prod D B) = prod.map (prod.snd W D) (𝟙 B) :=
    prod.lift_snd _ _
  exact Functor.Full.of_iso (pullbackColourMapOfEq hm w).symm

/-- Inverse images along products with a composite are full if they are so for both maps. -/
theorem full_prodMap_comp {f : T ⟶ V} {g : V ⟶ O} {B : Prestack k}
    (hf : (pullbackColourMap hm (prod.map f (𝟙 B))).Full)
    (hg : (pullbackColourMap hm (prod.map g (𝟙 B))).Full) :
    (pullbackColourMap hm (prod.map (f ≫ g) (𝟙 B))).Full :=
  Functor.Full.of_iso (pullbackColourMapOfEq hm ((CoarseFunctor.prodMap_comp_prodMap _ _ _ _).trans
    (congrArg (prod.map _) (Category.comp_id _)))).symm

/-- Let inverse images along products with a map to a derived point be full.  Then maps between
constant families over its source are invertible if they are so at one point. -/
theorem isIso_of_derivedPoint {f : L ⟶ O} {B : Prestack k}
    (hf : (pullbackColourMap hm (prod.map f (𝟙 B))).Full) (D : DerivedPoint hm O)
    (t : Prestack.point k ⟶ L) {M N : ColoursQCoh hm B}
    (g : (pullbackColourMap hm (prod.snd L B)).obj M ⟶ (pullbackColourMap hm (prod.snd L B)).obj N)
    (h : IsIso ((pullbackColourMap hm (prod.lift (toPoint B ≫ t) (𝟙 B))).map g)) : IsIso g := by
  let F := pullbackColourMap hm (prod.map f (𝟙 B))
  let i := pullbackColourMapOfEq hm ((prod.map_snd f (𝟙 B)).trans (Category.comp_id _))
  obtain ⟨g', hg⟩ := F.map_surjective (i.inv.app M ≫ g ≫ i.hom.app N)
  have h₁ : IsIso ((F ⋙ pullbackColourMap hm (prod.lift (toPoint B ≫ t) (𝟙 B))).map g') := by
    rw [Functor.comp_map, hg, Functor.map_comp, Functor.map_comp]
    infer_instance
  have := (NatIso.isIso_map_iff (pullbackColourMapOfEq hm (lift_point_prodMap t f B)) g').2 h₁
  have := (reflectsIsomorphisms_of_isGenerating (isGenerating_lift_point D (t ≫ f) B)).reflects g'
  have h₂ : IsIso (i.inv.app M ≫ g ≫ i.hom.app N) := hg ▸ inferInstance
  have := IsIso.of_isIso_comp_left (i.inv.app M) (g ≫ i.hom.app N)
  exact IsIso.of_isIso_comp_right g (i.hom.app N)

end Points

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Z : Prestack k} {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

/-- **Maps between constant families** over the local systems of rank one are invertible if they are
so at one local system. -/
theorem isIso_of_isIso_constant (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    (t : point k ⟶ localSystems X Z) {B : Prestack k} {M N : sheafColours B}
    (g : (colourPullback (prod.snd (localSystems X Z) B)).obj M ⟶
      (colourPullback (prod.snd (localSystems X Z) B)).obj N)
    (h : IsIso ((colourPullback (prod.lift (toPoint B ≫ t) (𝟙 B))).map g)) : IsIso g := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨J, O, Ψ, hΨ, ⟨D⟩, hJ, hJ₁, hJ₂⟩ := Tori.exists_constantFunctions_model hm X hζ
  obtain ⟨j, hj⟩ := FurtherTheory.exists_inverse Ψ hΨ
  have : SplitMonoCategory (Comod.{u, u, u} k (AddMonoidAlgebra k ℤ)) :=
    Comod.splitMonoCategory_monoidAlgebra k ℤ
  obtain ⟨hZ₁, hZ₂⟩ := fullyFaithful_pullback_toPoint hζ
  have : (sheafPullback (toPoint J)).Full := hJ₁
  have : (sheafPullback (toPoint J)).Faithful := hJ₂
  have : (sheafPullback (toPoint Z)).Full := hZ₁
  have : (sheafPullback (toPoint Z)).Faithful := hZ₂
  have hj' : IsPointwiseEquivalence j := isWeakEquivalence_fibre_of_isEquivalence j hj
  have hj' := Tori.isEquivalence_colourPullback
    ((hj'.comp (isPointwiseEquivalence_of_isIso (prodSwap (prod J O) Z).hom)).prodMap B)
  exact isIso_of_derivedPoint (full_prodMap_comp (hm := hm) hj'.full (full_prodMap_comp
    (full_pullback_prodMap (isPerfectArtinStack_of_isClassifyingStack hζ) (prod J O) B)
      (full_pullback_prodMap hJ O B))) D t g h

end SatakeTheory.MainEquivalence

end
