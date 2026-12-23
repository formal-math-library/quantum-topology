import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.ClosedPush
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairFamily
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairFamilyConstant

/-!
# The lift in a family is constant over the parameters

Source charts of the family of lattices of graphs over the windows of `h` make the lift `L_S A` of
a holonomic module the only cohomology of its complex of sections with support, and the direct
image to the parameters of its products with modules on a second variety constant.

## Main results

* `LanglandsSatake.hasClosedExchange`: smooth charts exchange external products and direct
  images.
* `LanglandsSatake.isZero_homology_familyLift`: the other degrees vanish.
* `LanglandsSatake.exists_constant_push_familyLift`: constancy.
* `LanglandsSatake.constant_push_externalProduct_familyLift`: constancy for pairs.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsStatement Polynomial ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- The standard derived categories of D-modules on the schemes over the field. -/
abbrev standardDModuleDerived {k : Type u} [Field k] : ∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  fun _ => HasDerivedCategory.standard _

section Exchange

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints standardDModuleDerived

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G X' Y S V : SmoothVariety k}
  {q : prodVariety G S ⟶ prodVariety Y S} {e : prodVariety X' S ⟶ prodVariety Y S}
  [IsClosedImmersion (toSchemeHom e)] {D : (prodVariety G S).obj.left.Opens}
  {off U : X'.obj.left.Opens}

attribute [local instance] smooth_smoothVariety smooth_prodObj quasiCompact_prodObj

/-- On a smooth chart external products commute with the direct image of the source. -/
theorem hasClosedExchange {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P)
    (C : SourceChart q e D off U) {A : SheafOfModules.{u} (differentialOperatorSheaf X'.obj)}
    (hA : IsHolonomicDModule A) {B : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
    (hB : IsHolonomicDModule B) (d δ : ℕ) [SmoothOfRelativeDimension δ S.obj.hom]
    (hd : SmoothOfRelativeDimension d C.point₀.hom.left) : HasClosedExchange C A B := by
  have := smoothOfRelativeDimension_prodVarietyFst (S := S) δ C.source
  have : SmoothOfRelativeDimension (δ + d) (toSchemeHom (prodVarietyFst C.source S ≫ C.point₀)) :=
    smoothOfRelativeDimension_comp (n := δ) (m := d) (hg := hd) _ _
  have := C.isClosedImmersion_γ
  exact nonempty_externalProduct_pushforward_iso I C.γ
    (haveI : Smooth (prodVarietyFst C.source S ≫ C.point₀).hom.left :=
      SmoothOfRelativeDimension.smooth (δ + d) (toSchemeHom (prodVarietyFst C.source S ≫ C.point₀))
    isHolonomicDModule_transferPullback (prodVarietyFst C.source S ≫ C.point₀).hom hA) hB

end Exchange

variable {k H R : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) [CommRing R] [Algebra k R] [Algebra.Smooth k R]

attribute [local instance] smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver
  quasiCompact_graphAmbient_baseOver MatrixRealisation.smooth_latticeAmbient

variable {N a B : ℕ} (h f : R[X]) (hh : h.Monic) (hhN : h.natDegree = N) (hf : f.Monic)
  (hfa : f.natDegree = a) (hB : N + a = B)

/-- The map of the lattices of graphs over the parameters, between varieties. -/
abbrev familyLatticeMap : prodVariety (graphVariety ρ a B) (parameterVariety k R) ⟶
    prodVariety (ambientVariety ρ B) (parameterVariety k R) :=
  ObjectProperty.homMk (familyLattice ρ B f hf hfa)

attribute [local instance] standardDModuleDerived

variable (I : HolonomicInputs (holonomicPreservation.{u + 1} (k := k)))
  (E : Closeds (graphAmbient ρ a B ⨯ baseOver k R).left)
  (D : (graphAmbient ρ a B ⨯ baseOver k R).left.Opens) (hDE : D = E.compl)
  {off : (ambientVariety ρ N).obj.left.Opens}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ambientVariety ρ N).obj)}
  (hA : IsHolonomicDModule A)
  (hoff : I.operations.vanishesOn (ambientVariety ρ N) off
    (⟨_, holonomicComplexes_of_module hA⟩ : Hol.{u + 1} (ambientVariety ρ N)))
  (U₀ : (ambientVariety ρ N).obj.left.Opens)
  (hsupp : ∀ o, o ∈ familyOpen (familyLatticeMap ρ f hf hfa)
    (familyInclusionMap ρ hf hfa hB h hh hhN) (prodVarietyFst _ _) U₀ → o ∈ D)
  {κ : Type*} [Finite κ] (U : κ → (ambientVariety ρ N).obj.left.Opens)
  (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
  (F : ∀ i, SourceChart (familyLatticeMap ρ f hf hfa) (familyInclusionMap ρ hf hfa hB h hh hhN)
    D off (U i))
  (δ : ℕ) [SmoothOfRelativeDimension δ (parameterVariety k R).obj.hom]
  (hd : ∀ i, SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (F i).point₀.hom.left)

omit [IsAlgClosed k] in
/-- The chain of functors under a lift does not depend on the spelling of the spaces. -/
private theorem liftChain_eq {W X Y Z X' Y' Z' : Over (Spec (CommRingCat.of k))}
    [Smooth W.hom] [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
    [Smooth X'.hom] [Smooth Y'.hom] [Smooth Z'.hom] [QuasiCompact Z.hom] [QuasiCompact Z'.hom]
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') {p : X ⟶ W} {p' : X' ⟶ W} (hp : p ≍ p')
    {i : X ⟶ Y} {i' : X' ⟶ Y'} (hi : i ≍ i') {q : Z ⟶ Y} {q' : Z' ⟶ Y'} (hq : q ≍ q')
    {E : Closeds Z.left} {E' : Closeds Z'.left} (hE : E ≍ E') (n : ℤ)
    (A : SheafOfModules.{u} (differentialOperatorSheaf W)) :
    HEq ((modulePullback p ⋙ pushforwardDModule i ⋙ singleFunctor _ 0 ⋙ shriekPullback q ⋙
        derivedSupportedSections E (differentialOperatorSheaf Z) ⋙ homologyFunctor _ n).obj A)
      ((homologyFunctor _ n).obj ((derivedSupportedSections E' (differentialOperatorSheaf Z')).obj
        ((shriekPullback q').obj ((singleFunctor _ 0).obj ((pushforwardDModule i').obj
          ((modulePullback p').obj A)))))) := by
  subst hX hY hZ hp hi hq hE
  rfl

omit [IsAlgClosed k] in
/-- The lift in a family is the lift of the family over the parameters. -/
theorem familyLift_obj_eq (A : SheafOfModules.{u}
    (differentialOperatorSheaf (ρ.latticeAmbient N k))) :
    (familyLift ρ h f hh hhN hf hfa hB E).obj A =
      supportedLift (q := familyLatticeMap ρ f hf hfa)
        (e := familyInclusionMap ρ hf hfa hB h hh hhN) E (jetsDimension k H (2 * a)) A := by
  have := (prodVariety (ambientVariety ρ N) (parameterVariety k R)).property.1
  have := (prodVariety (ambientVariety ρ B) (parameterVariety k R)).property.1
  have := (prodVariety (graphVariety ρ a B) (parameterVariety k R)).property.1
  have := (prodVariety (graphVariety ρ a B) (parameterVariety k R)).property.2.2
  -- the functors are compared before they are applied, which is fast
  exact (congrArg (fun G : _ ⥤ _ => G.obj A) (show familyLift ρ h f hh hhN hf hfa hB E =
    modulePullback (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _) ⋙
      pushforwardDModule (familyInclusion ρ hB h f hh hhN hf hfa) ⋙ singleFunctor _ 0 ⋙
        shriekPullback (familyLattice ρ B f hf hfa) ⋙ derivedSupportedSections E _ ⋙
          homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ)) from rfl)).trans
    (eq_of_heq (liftChain_eq (X := ρ.latticeAmbient N k ⨯ baseOver k R)
    (Y := ρ.latticeAmbient B k ⨯ baseOver k R) (Z := graphAmbient ρ a B ⨯ baseOver k R)
    (X' := (prodVariety (ambientVariety ρ N) (parameterVariety k R)).obj)
    (Y' := (prodVariety (ambientVariety ρ B) (parameterVariety k R)).obj)
    (Z' := (prodVariety (graphVariety ρ a B) (parameterVariety k R)).obj)
    rfl rfl rfl (p := prod.fst)
    (p' := (prodVarietyFst (ambientVariety ρ N) (parameterVariety k R)).hom) HEq.rfl
    (i := familyInclusion ρ hB h f hh hhN hf hfa)
    (i' := (familyInclusionMap ρ hf hfa hB h hh hhN).hom) HEq.rfl
    (q := familyLattice ρ B f hf hfa) (q' := (familyLatticeMap ρ f hf hfa).hom) HEq.rfl
    (E := E) (E' := E) HEq.rfl (-(jetsDimension k H (2 * a) : ℤ)) A))

omit [Finite κ] in
include hDE hA hoff U₀ hsupp hcover F δ hd in
/-- **The sections with support of a family have one cohomology module**, the lift. -/
theorem isZero_homology_familyLift (m : ℤ) (hm : m ≠ -(jetsDimension k H (2 * a) : ℤ)) :
    IsZero ((homologyFunctor _ m).obj ((derivedSupportedSections E _).obj
      ((shriekPullback (familyLattice ρ B f hf hfa)).obj ((singleFunctor _ 0).obj
        ((pushforwardDModule (familyInclusion ρ hB h f hh hhN hf hfa)).obj
          ((modulePullback (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _)).obj A)))))) := by
  have hq : familyLatticeMap ρ f hf hfa (R := R) (B := B) ≫ prodVarietySnd _ _ =
      prodVarietySnd _ _ := ObjectProperty.hom_ext _ (prod.lift_snd _ _)
  have he : familyInclusionMap ρ hf hfa hB h hh hhN ≫ prodVarietySnd _ _ = prodVarietySnd _ _ :=
    ObjectProperty.hom_ext _ (familyActHom_snd ρ _ _)
  obtain ⟨b, b'⟩ := isGE_isLE_supportedSections _ I hq he E D hDE (jetsDimension k H (2 * a)) δ
    hoff (inferInstanceAs (((singleFunctor _ 0).obj A).IsGE 0))
    (inferInstanceAs (((singleFunctor _ 0).obj A).IsLE 0)) U₀ hsupp U hcover F hd
  have := (prodVariety (ambientVariety ρ N) (parameterVariety k R)).property.1
  have := (prodVariety (ambientVariety ρ B) (parameterVariety k R)).property.1
  have := (prodVariety (graphVariety ρ a B) (parameterVariety k R)).property.1
  have := (prodVariety (graphVariety ρ a B) (parameterVariety k R)).property.2.2
  exact (isZero_homology_supportedSections_of_ne (q := familyLatticeMap ρ f hf hfa)
    (e := familyInclusionMap ρ hf hfa hB h hh hhN) _ I E hA (jetsDimension k H (2 * a)) δ b b' m
      hm).of_iso (eqToIso (eq_of_heq (liftChain_eq (X := ρ.latticeAmbient N k ⨯ baseOver k R)
    (Y := ρ.latticeAmbient B k ⨯ baseOver k R) (Z := graphAmbient ρ a B ⨯ baseOver k R)
    (X' := (prodVariety (ambientVariety ρ N) (parameterVariety k R)).obj)
    (Y' := (prodVariety (ambientVariety ρ B) (parameterVariety k R)).obj)
    (Z' := (prodVariety (graphVariety ρ a B) (parameterVariety k R)).obj)
    rfl rfl rfl (p := prod.fst)
    (p' := (prodVarietyFst (ambientVariety ρ N) (parameterVariety k R)).hom) HEq.rfl
    (i := familyInclusion ρ hB h f hh hhN hf hfa)
    (i' := (familyInclusionMap ρ hf hfa hB h hh hhN).hom) HEq.rfl
    (q := familyLattice ρ B f hf hfa) (q' := (familyLatticeMap ρ f hf hfa).hom) HEq.rfl
    (E := E) (E' := E) HEq.rfl m A)))

include hDE hA hoff U₀ hsupp hcover F δ hd in
/-- **The lift in a family has constant direct image to the parameters.** -/
theorem exists_constant_push_familyLift
    [(I.operations.pull (toPoint (parameterVariety k R))).Full] :
    ∃ hL : holonomicComplexes (prodVariety (graphVariety ρ a B) (parameterVariety k R)).obj
        ((singleFunctor _ 0).obj ((familyLift ρ h f hh hhN hf hfa hB E).obj A)),
      constantObjects I.operations (parameterVariety k R)
        ((holonomicPreservation.holPush (prodVarietySnd (graphVariety ρ a B) _)).obj ⟨_, hL⟩) := by
  have key := constant_push_supportedLift (q := familyLatticeMap ρ f hf hfa)
    (e := familyInclusionMap ρ hf hfa hB h hh hhN) _ I
    (ObjectProperty.hom_ext _ (prod.lift_snd _ _))
    (ObjectProperty.hom_ext _ (familyActHom_snd ρ _ _)) E D hDE hA (jetsDimension k H (2 * a)) δ
    hoff U₀ hsupp U hcover F hd
  rw [← familyLift_obj_eq ρ h f hh hhN hf hfa hB E A] at key
  exact key

variable {V : SmoothVariety k} {M : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
  (hM : IsHolonomicDModule M)

omit [IsAlgClosed k] [CharZero k] in
/-- A module as a complex on a space that is given in another way. -/
private theorem singleFunctor_obj_heq {T T' : Over (Spec (CommRingCat.of k))} (hT : T = T')
    {K : SheafOfModules.{u} (differentialOperatorSheaf T)}
    {K' : SheafOfModules.{u} (differentialOperatorSheaf T')} (hK : HEq K K') :
    HEq ((singleFunctor _ 0).obj K) ((singleFunctor _ 0).obj K') := by
  subst hT hK
  rfl

include hDE hA hoff U₀ hsupp hcover δ hd hM in
/-- **The module of a family of pairs has constant direct image to the parameters.** -/
theorem constant_push_externalProduct_familyLift
    [(I.operations.pull (toPoint (parameterVariety k R))).Full]
    (K : Hol.{u + 1} (prodVariety (prodVariety (graphVariety ρ a B) (parameterVariety k R))
      V))
    (hK : K.obj = (singleFunctor _ 0).obj
      (((externalProduct (prodVariety (graphVariety ρ a B) (parameterVariety k R)).obj
        V.obj).obj ((familyLift ρ h f hh hhN hf hfa hB E).obj A)).obj M)) :
    constantObjects I.operations (parameterVariety k R)
      ((holonomicPreservation.holPush (prodVarietyFst _ V ≫
        prodVarietySnd (graphVariety ρ a B) _)).obj K) := by
  have e₀ := familyLift_obj_eq ρ h f hh hhN hf hfa hB E A
  rw [e₀] at hK
  exact constant_push_externalProduct_supportedLift (V := V)
    (q := familyLatticeMap ρ f hf hfa) (e := familyInclusionMap ρ hf hfa hB h hh hhN) (A := A)
    (B := M) I hA hM (jetsDimension k H (2 * a)) δ (ObjectProperty.hom_ext _ (prod.lift_snd _ _))
    (ObjectProperty.hom_ext _ (familyActHom_snd ρ _ _)) E hDE hoff U₀ hsupp U hcover F hd
    (fun i => hasClosedExchange I (F i) hA hM (jetsDimension k H (2 * a)) δ (hd i)) K
    (hK.trans (eq_of_heq (by refine singleFunctor_obj_heq ?_ ?_ <;> rfl)))

end SatakePackage.LanglandsSatake

end
