import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.NerveUniversalArrow
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Proofs.UniversalLoops

/-!
# The classifying map is fully faithful when the loops are `G`

If the universal pairs are initial over their sources, the universal maps out of trivial torsors
are universal arrows to the ends of the arrows out of the trivial torsor over the ground ring.
Those arrows form a model of animated algebras, in which the points of `G` embed fully faithfully,
so a map from the classifying points to a left fibration is then fully faithful.

## Main results

* `DerivedGeometry.hasUniversalLoops_of_isInitialOver_torsorArrows`
* `DerivedGeometry.isFullyFaithful_of_hasUniversalLoops`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.LeftLocalization
  SatakeTheory.RankOne.InfinityCat.LeftLocalization InfinityCat.mappingFibration SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

/-- A functor followed by `F` whose image of a universal arrow is universal makes `F` a homotopy
equivalence on the maps from the source of the arrow to the values of the functor. -/
theorem IsUniversalArrow.isHomotopyEquivalence_mapSpaceMap_map {V W X : SSet.{u}} [Quasicategory V]
    [Quasicategory W] [Quasicategory X] {G : X ⟶ W} {F : W ⟶ V} {c : W _⦋0⦌} {d : X _⦋0⦌}
    {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e)
    (he' : IsUniversalArrow (c := F.app _ c) (d := d) (G ≫ F) (e.map F)) (y : X _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F c (G.app _ y)) := by
  obtain ⟨φ, hφ, hφe⟩ := he y
  obtain ⟨σ, h₂, h₀, h₁⟩ := id hφ
  have hm : IsComparisonMap (G ≫ F) (e.map F) y (φ ≫ mapSpaceMap F c (G.app _ y)) := by
    refine ⟨σ ≫ F, ?_, ?_, ?_⟩
    · rw [reassoc_of% h₂, SSet.yonedaEquiv_symm_comp]
      rfl
    · rw [reassoc_of% h₀]
    · rw [reassoc_of% h₁]
      exact ((comp_whiskerRight_assoc _ _ _ _).trans (congrArg (φ ▷ _ ≫ ·)
        (whiskerRight_mapSpaceMap_comp_eval F c (G.app _ y)))).symm
  exact MapSpace.isHomotopyEquivalence_of_comp_left hφe (he'.isHomotopyEquivalence hm)

/-- A functor that is bijective on each set of morphisms is fully faithful on nerves. -/
theorem isFullyFaithful_nerveMap_of_bijective {C D : Type (u + 1)} [Category.{u} C]
    [Category.{u} D] (P : C ⥤ D) (h : ∀ a b : C, Function.Bijective fun f : a ⟶ b => P.map f) :
    InfinityCat.IsFullyFaithful (nerveMap P) := by
  refine isFullyFaithful_iff.2 fun x y => ?_
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  have hu := isUniversalArrow_nerveArrow P (𝟙 (P.obj a))
    (fun w => by simpa only [Category.id_comp] using h a w)
  have key : ∀ {c : (nerve D) _⦋0⦌} (_ : c = (nerveMap P).app (op ⦋0⦌) (nerveEquiv.symm a))
      (e : Edge c ((nerveMap P).app (op ⦋0⦌) (nerveEquiv.symm a))),
      IsUniversalArrow (nerveMap P) e → e.edge = (Edge.id c).edge →
      IsUniversalArrow (nerveMap P)
        (Edge.id ((nerveMap P).app (op ⦋0⦌) (nerveEquiv.symm a))) := by
    rintro _ rfl e he he'
    rwa [Edge.ext he'] at he
  exact (key (nerveMap_app_mk₀ P a).symm _ hu
    (congrArg Edge.edge (nerve.edgeMk_id (P.obj a)))).isHomotopyEquivalence
    (isComparisonMap_id_mapSpaceMap _ _ y)

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {S : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ S)

/-- **Initial universal pairs give universal loops**: the converse of
`isInitialOver_torsorArrows_of_hasUniversalLoops`. -/
theorem hasUniversalLoops_of_isInitialOver_torsorArrows [Quasicategory S.left]
    (h : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫ arrowSource S.left)
      ((torsorArrows η).app _ (universalPair R))) :
    HasUniversalLoops (C := S.left) η.left := by
  intro R
  have hR := h R
  rw [isInitialOver_torsorArrows_iff] at hR
  let v := torsorVertex H η
  let r := torsorImage η R
  have hv : Quasicategory (LeftLocalization.slice v) := by
    have := (leftFibrations_sliceEnd v).innerFibration
    exact quasicategory_of_innerFibration (sliceEnd v)
  let q := (torsorPairs η R).app (op ⦋0⦌) (universalArrow R)
  let σ := pullbackSymmetry (sliceEnd v) (sliceEnd r)
  rw [← isStronglyInitial_app_iff_of_isIso σ.hom] at hR
  let q' := σ.hom.app _ q
  have hσ₂ := snd_pullbackSymmetry_torsorPairs η R
  have hb := sliceEdge_fst_pullbackSymmetry_torsorPairs η R
  obtain ⟨i, hi₁, hi⟩ := exists_sliceEdge_eq (SSet.Edge.id r)
  have hinit := isStronglyInitial_of_sliceEdge_eq_id hi
  obtain ⟨f⟩ :=
    IsStronglyInitial.nonempty_edge hinit ((pullback.fst (sliceEnd r) (sliceEnd v)).app _ q')
  have hend : (sliceEnd r).app _ ((pullback.fst (sliceEnd r) (sliceEnd v)).app _ q') =
      (sliceEnd v).app _ ((pullback.snd (sliceEnd r) (sliceEnd v)).app _ q') :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := sliceEnd r) (g := sliceEnd v)) (op ⦋0⦌)) q'
  have hu := isUniversalArrow_of_isStronglyInitial_pullback (leftFibrations_sliceEnd r) hinit q' f
    ((f.map (sliceEnd r)).ofEq rfl hend) rfl hR
  obtain ⟨s₁⟩ := nonempty_compStruct_upper f
  obtain ⟨s₂⟩ := nonempty_compStruct_lower f
  have key : ∀ {x t : S.left _⦋0⦌} (α : SSet.Edge r x) (β : SSet.Edge x t)
      (δ γ : SSet.Edge r t), x = r → α.edge = (SSet.Edge.id r).edge →
      SSet.Edge.CompStruct α β δ → SSet.Edge.CompStruct (SSet.Edge.id r) γ δ →
      ∀ {d : (LeftLocalization.slice v) _⦋0⦌} (hd : t = (sliceEnd v).app _ d) {x' : S.left _⦋0⦌}
        (e : SSet.Edge x' ((sliceEnd v).app _ d)) (hx' : x' = x), e.edge = β.edge →
        IsUniversalArrow (sliceEnd v) e → IsUniversalArrow (sliceEnd v) (γ.ofEq rfl hd) := by
    intro x t α β δ γ hx hα s s' d hd x' e hx' he hu
    subst hd hx' hx
    obtain rfl : α = SSet.Edge.id r := SSet.Edge.ext hα
    obtain rfl : e = β := SSet.Edge.ext he
    refine IsUniversalArrow.congr_homMk hu ?_
    have e₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩
    have e₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s'⟩
    have hid : ∀ {t : S.left _⦋0⦌} (β : SSet.Edge r t),
        Truncated.HomotopyCategory.homMk (SSet.Edge.id r).toTruncated ≫
          Truncated.HomotopyCategory.homMk β.toTruncated =
            Truncated.HomotopyCategory.homMk β.toTruncated := fun β =>
      (congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id
        (V := (truncation 2).obj S.left) r)).trans (Category.id_comp _)
    exact ((hid e).symm.trans e₁).trans (e₂.symm.trans (hid γ))
  have hu' := key _ _ _ _ hi₁ hi s₁ s₂ hend _ rfl rfl hu
  exact IsUniversalArrow.of_edge_eq hu' hσ₂.symm hb.symm

/-- The projection of the translation category to algebras is bijective on morphisms. -/
theorem bijective_translation_projection (a b : Translation k H) :
    Function.Bijective fun f : a ⟶ b => (Translation.forgetPoint k H ⋙
      (ClassicalPrestack.classifying (affineGroupFunctor k H)).p).map f :=
  ⟨fun _ _ e => Translation.hom_ext e, fun φ => ⟨Translation.homOfBase φ, rfl⟩⟩

/-- **A classifying map with loops `G` is fully faithful.** -/
theorem isFullyFaithful_of_hasUniversalLoops [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hS : leftFibrations S.hom)
    (h : HasUniversalLoops (C := S.left) η.left) : InfinityCat.IsFullyFaithful η.left := by
  have := animatedAlgebras.quasicategory k
  have := hS.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  let v := torsorVertex H η
  have : Quasicategory (LeftLocalization.slice v) := by
    have := (leftFibrations_sliceEnd v).innerFibration
    exact quasicategory_of_innerFibration (sliceEnd v)
  have : Quasicategory (LeftLocalization.slice (originVertex (C := S.left) η.left)) :=
    ‹Quasicategory (slice v)›
  let G := nerveMap (Translation.forgetPoint k H)
  let j : nerve (Translation k H) ⟶ LeftLocalization.slice v := originSlice η.left
  have hjP : j ≫ sliceEnd v ≫ S.hom = nerveMap (Translation.forgetPoint k H ⋙
      (ClassicalPrestack.classifying (affineGroupFunctor k H)).p) ≫
        animatedAlgebras.ofAlgebraFunctor k := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.hom) (originSlice_sliceEnd _))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w η)).trans ?_))
    rfl
  have hsd : InfinityCat.IsFullyFaithful (sliceEnd v ≫ S.hom) :=
    (isEquivalence_of_trivialFibration _ fun _ =>
      rlp_slice_torsorVertex H η hS (isStronglyInitial_ofAlgebraFunctor_ground k) _
        (MorphismProperty.monomorphisms.infer_property _)).isFullyFaithful_mapSpace
  have hj : InfinityCat.IsFullyFaithful j := by
    refine isFullyFaithful_of_comp_right hsd ?_
    rw [hjP]
    exact isFullyFaithful_comp_of_quasicategory
      (isFullyFaithful_nerveMap_of_bijective _ bijective_translation_projection)
      (isFullyFaithful_ofAlgebraFunctor k)
  have : Quasicategory (classifyingPoints k H).left := inferInstanceAs (Quasicategory (nerve _))
  refine isFullyFaithful_iff.2 fun x y => ?_
  obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective y
  let a : Translation k H := Translation.universalObj k H R
  have hG : IsUniversalArrow G (nerveArrow (Translation.forgetPoint k H) (Translation.unitHom R)) :=
    isUniversalArrow_nerveArrow _ _ fun w => (Translation.homEquiv R w).bijective
  have h₁ : IsUniversalArrow (j ≫ sliceEnd v) (d := nerveEquiv.symm a)
      (universalUnitEdge η.left R) :=
    (h R).comp_of_compStruct
      (isUniversalArrow_id_of_isHomotopyEquivalence j fun z => isFullyFaithful_iff.1 hj _ z)
      ((SSet.Edge.map_id _ _).symm ▸ SSet.Edge.CompStruct.compId _)
  have h₂ := h₁.of_functor_eq (originSlice_sliceEnd η.left)
    ((nerveArrow (Translation.forgetPoint k H) (Translation.unitHom R)).map η.left) rfl
  have h₃ := hG.isHomotopyEquivalence_mapSpaceMap_map h₂
    (nerveEquiv.symm (⟨T.base, (1 : (affineGroupFunctor k H).obj T.base)⟩ : Translation k H))
  have hT' : G.app (op ⦋0⦌)
      (nerveEquiv.symm (⟨T.base, (1 : (affineGroupFunctor k H).obj T.base)⟩ : Translation k H)) =
        nerveEquiv.symm T :=
    nerveMap_app_mk₀ _ _
  exact hT' ▸ h₃

end SatakeTheory.RankOne.DerivedGeometry

end
