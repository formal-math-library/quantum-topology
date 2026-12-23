import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.Morita.SymmetricMonoidal

/-!
# The constant homomorphism to the ground ring

For every symmetric monoidal bicategory `M`, the homomorphism to the Morita bicategory of a
commutative ring `k` with value `k` on every object and the identity bimodule on every 1-cell is
symmetric monoidal, with the multiplication `k ⊗ k ≃ k` as comparison.

## Main definitions

* `Morita.Alg2.constHom`: the constant symmetric monoidal homomorphism.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Morita.Alg2

set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4000000

variable (k : Type u) [CommRing k] (M : SymMonBicat.{w, v, u₁})

/-- The ground ring as the unit object of the Morita bicategory. -/
abbrev ground : Alg2.{u} k :=
  (tensorUnit k).unit

/-- The constant pseudofunctor at `k`. -/
abbrev constPseudofunctor : M.carrier ⥤ᵖ Alg2.{u} k where
  obj _ := (ground k)
  map _ := 𝟙 (ground k)
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ (𝟙 (ground k))).symm
  map₂_whisker_left _ := by intros; simp
  map₂_whisker_right _ _ := by simp
  map₂_associator _ _ _ := eq_of_preserves _ _
  map₂_left_unitor _ := eq_of_preserves _ _
  map₂_right_unitor _ := eq_of_preserves _ _

/-- The source `(F, F) ⊗` of the comparison. -/
abbrev constSource : M.carrier × M.carrier ⥤ᵖ Alg2.{u} k :=
  ((constPseudofunctor k M).prod (constPseudofunctor k M)).comp (tensorAssociator k).tensor

/-- The target `F (⊗)` of the comparison. -/
abbrev constTarget : M.carrier × M.carrier ⥤ᵖ Alg2.{u} k :=
  M.monoidal.tensor.comp (constPseudofunctor k M)

/-- The naturality square of the comparison: `(1 ⊗ 1) ≫ l ≅ l ≫ 1`. -/
def constChiNat :
    (tensorAssociator k).tensorHom (𝟙 (ground k)) (𝟙 (ground k)) ≫ (tensorUnit k).lApp (ground k) ≅
      (tensorUnit k).lApp (ground k) ≫ 𝟙 (ground k) :=
  whiskerRightIso ((tensorAssociator k).tensorIdIso (ground k) (ground k)) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm

instance : Preserves (constChiNat k).hom := by
  unfold constChiNat
  infer_instance

variable {M} {a b c : M.carrier} {x y z : M.carrier × M.carrier}

instance based_constSourceMap (f : x ⟶ y) : Based ((constSource k M).map f) :=
  Based.tensorHom' (𝟙 (ground k)) (𝟙 (ground k))

instance cyclic_constSourceMap (f : x ⟶ y) : Cyclic ((constSource k M).map f) :=
  Based.cyclic_tensorHom' (𝟙 (ground k)) (𝟙 (ground k))

instance based_constTargetMap (f : x ⟶ y) : Based ((constTarget k M).map f) := Based.id (ground k)

instance cyclic_constTargetMap (f : x ⟶ y) : Cyclic ((constTarget k M).map f) :=
  Based.cyclic_id (ground k)

instance preserves_constSourceMap₂ {f g : x ⟶ y} (η : f ⟶ g) :
    Preserves ((constSource k M).map₂ η) :=
  Preserves.map₂ (𝟙 (𝟙 (ground k))) (𝟙 (𝟙 (ground k)))

instance preserves_constTargetMap₂ {f g : x ⟶ y} (η : f ⟶ g) :
    Preserves ((constTarget k M).map₂ η) :=
  ⟨rfl⟩

instance preserves_constSourceMapId (p : M.carrier × M.carrier) :
    Preserves ((constSource k M).mapId p).hom :=
  ⟨rfl⟩

instance preserves_constTargetMapId (p : M.carrier × M.carrier) :
    Preserves ((constTarget k M).mapId p).hom :=
  ⟨rfl⟩

instance preserves_constSourceMapComp (f : x ⟶ y) (g : y ⟶ z) :
    Preserves ((constSource k M).mapComp f g).hom :=
  ⟨rfl⟩

instance preserves_constTargetMapComp (f : x ⟶ y) (g : y ⟶ z) :
    Preserves ((constTarget k M).mapComp f g).hom :=
  ⟨rfl⟩

variable (M) in
/-- The component `k ⊗ k → k` of the comparison. -/
def constChiApp (p : M.carrier × M.carrier) : (constSource k M).obj p ⟶ (constTarget k M).obj p :=
  (tensorUnit k).lApp (ground k)

instance based_constChiApp (p : M.carrier × M.carrier) : Based (constChiApp k M p) :=
  Based.lApp (ground k)

instance cyclic_constChiApp (p : M.carrier × M.carrier) : Cyclic (constChiApp k M p) :=
  Based.cyclic_lApp (ground k)

/-- The naturality square of the comparison at a 1-cell. -/
def constChiSquare (f : x ⟶ y) :
    (constSource k M).map f ≫ constChiApp k M y ≅ constChiApp k M x ≫ (constTarget k M).map f :=
  constChiNat k

instance preserves_constChiSquare (f : x ⟶ y) : Preserves (constChiSquare k f).hom :=
  ⟨Preserves.map_base (η := (constChiNat k).hom)⟩

variable (M) in
/-- The comparison `k ⊗ k → k`. -/
def constChiHom : constSource k M ⟶ constTarget k M where
  app := constChiApp k M
  naturality := constChiSquare k
  naturality_naturality _ := eq_of_preserves _ _
  naturality_id _ := eq_of_preserves _ _
  naturality_comp _ _ := eq_of_preserves _ _

variable (M) in
/-- The component `k → k ⊗ k` of the inverse of the comparison. -/
def constChiInvApp (p : M.carrier × M.carrier) :
    (constTarget k M).obj p ⟶ (constSource k M).obj p :=
  companion (leftEquiv (k := k) (ground k)).symm

instance based_constChiInvApp (p : M.carrier × M.carrier) : Based (constChiInvApp k M p) :=
  Based.companion (leftEquiv (k := k) (ground k)).symm

instance cyclic_constChiInvApp (p : M.carrier × M.carrier) : Cyclic (constChiInvApp k M p) :=
  Based.cyclic_companion (leftEquiv (k := k) (ground k)).symm

/-- The naturality square of the inverse of the comparison at a 1-cell. -/
def constChiInvSquare (f : x ⟶ y) :
    (constTarget k M).map f ≫ constChiInvApp k M y ≅
      constChiInvApp k M x ≫ (constSource k M).map f :=
  show 𝟙 (ground k) ≫ companion (leftEquiv (k := k) (ground k)).symm ≅
      companion (leftEquiv (k := k) (ground k)).symm ≫
        (tensorAssociator k).tensorHom (𝟙 (ground k)) (𝟙 (ground k)) from
    λ_ _ ≪≫ (ρ_ _).symm ≪≫
      whiskerLeftIso _ ((tensorAssociator k).tensorIdIso (ground k) (ground k)).symm

instance preserves_constChiInvSquare (f : x ⟶ y) : Preserves (constChiInvSquare k f).hom :=
  ⟨Preserves.map_base (η := (λ_ (companion (leftEquiv (k := k) (ground k)).symm) ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ ((tensorAssociator k).tensorIdIso (ground k) (ground k)).symm).hom)⟩

variable (M) in
/-- The inverse of the comparison. -/
def constChiInv : constTarget k M ⟶ constSource k M where
  app := constChiInvApp k M
  naturality := constChiInvSquare k
  naturality_naturality _ := eq_of_preserves _ _
  naturality_id _ := eq_of_preserves _ _
  naturality_comp _ _ := eq_of_preserves _ _

/-- The multiplication `k ⊗ k ≃ k` marks the left unitor at the unit. -/
def mulMarking : Marking ((tensorUnit k).lApp (ground k)) (leftEquiv (k := k) (ground k)) :=
  Marking.refl (f := (tensorUnit k).lApp (ground k)) (leftEquiv (k := k) (ground k))

instance preserves_mulMarking : Preserves (mulMarking k).hom :=
  Preserves.markingRefl (leftEquiv (k := k) (ground k))

/-- `1 ≅ l ≫ l⁻¹` at the unit. -/
def constUnitCell : 𝟙 ((tensorAssociator k).tensorObj (ground k) (ground k)) ≅
    (tensorUnit k).lApp (ground k) ≫ companion (leftEquiv (k := k) (ground k)).symm :=
  Marking.cell (Marking.id _)
    (Marking.comp (mulMarking k) (Marking.refl (leftEquiv (k := k) (ground k)).symm))
    (LinearMap.ext fun x => ((leftEquiv (k := k) (ground k)).symm_apply_apply x).symm)

/-- `l⁻¹ ≫ l ≅ 1` at the unit. -/
def constCounitCell :
    companion (leftEquiv (k := k) (ground k)).symm ≫ (tensorUnit k).lApp (ground k) ≅
      𝟙 (ground k) :=
  Marking.cell (Marking.comp (Marking.refl (leftEquiv (k := k) (ground k)).symm) (mulMarking k))
    (Marking.id _)
    (LinearMap.ext fun x => (leftEquiv (k := k) (ground k)).apply_symm_apply x)

instance preserves_constUnitCell : Preserves (constUnitCell k).hom := by
  unfold constUnitCell
  infer_instance

instance preserves_constCounitCell : Preserves (constCounitCell k).hom := by
  unfold constCounitCell
  infer_instance

/-- The comparison followed by its inverse is the identity. -/
def constChiUnitApp (p : M.carrier × M.carrier) :
    𝟙 ((constSource k M).obj p) ≅ constChiApp k M p ≫ constChiInvApp k M p :=
  constUnitCell k

/-- The inverse followed by the comparison is the identity. -/
def constChiCounitApp (p : M.carrier × M.carrier) :
    constChiInvApp k M p ≫ constChiApp k M p ≅ 𝟙 ((constTarget k M).obj p) :=
  constCounitCell k

instance preserves_constChiUnitApp (p : M.carrier × M.carrier) :
    Preserves (constChiUnitApp k p).hom :=
  ⟨Preserves.map_base (η := (constUnitCell k).hom)⟩

instance preserves_constChiCounitApp (p : M.carrier × M.carrier) :
    Preserves (constChiCounitApp k p).hom :=
  ⟨Preserves.map_base (η := (constCounitCell k).hom)⟩

variable (M) in
/-- The comparison as an adjoint equivalence. -/
def constChi : Bicategory.Equivalence (constSource k M) (constTarget k M) where
  hom := constChiHom k M
  inv := constChiInv k M
  unit := Pseudofunctor.StrongTrans.isoMk (constChiUnitApp k) (fun {a b} f => by
    change (constSource k M).map f ◁ (constChiUnitApp k b).hom ≫
        ((α_ _ _ _).inv ≫ (constChiSquare k f).hom ▷ constChiInvApp k M b ≫ (α_ _ _ _).hom ≫
          constChiApp k M a ◁ (constChiInvSquare k f).hom ≫ (α_ _ _ _).inv) =
      ((ρ_ ((constSource k M).map f)).hom ≫ (λ_ ((constSource k M).map f)).inv) ≫
        (constChiUnitApp k a).hom ▷ (constSource k M).map f
    exact eq_of_preserves _ _)
  counit := Pseudofunctor.StrongTrans.isoMk (constChiCounitApp k) (fun {a b} f => by
    change (constTarget k M).map f ◁ (constChiCounitApp k b).hom ≫
        ((ρ_ ((constTarget k M).map f)).hom ≫ (λ_ ((constTarget k M).map f)).inv) =
      ((α_ _ _ _).inv ≫ (constChiInvSquare k f).hom ▷ constChiApp k M b ≫ (α_ _ _ _).hom ≫
          constChiInvApp k M a ◁ (constChiSquare k f).hom ≫ (α_ _ _ _).inv) ≫
        (constChiCounitApp k a).hom ▷ (constTarget k M).map f
    exact eq_of_preserves _ _)
  left_triangle := by
    refine Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext (fun p => ?_))
    change leftZigzag (constChiUnitApp k p).hom (constChiCounitApp k p).hom =
      (λ_ (constChiApp k M p)).hom ≫ (ρ_ (constChiApp k M p)).inv
    unfold leftZigzag
    exact eq_of_preserves _ _

/-- The multiplication `k ⊗ k ≃ k`. -/
abbrev mulEquiv := leftEquiv (k := k) (ground k)

/-- The identity of `k`. -/
abbrev idEquiv := AlgEquiv.refl (R := k) (A₁ := (ground k).carrier)

/-- The associativity of the multiplication of `k` as an equation between isomorphisms. -/
theorem constOmega_equiv :
    ((tensorEquiv (mulEquiv k) (idEquiv k)).trans
      ((mulEquiv k).trans (idEquiv k))).toLinearMap =
    ((assocEquiv (k := k) (ground k) (ground k) (ground k)).trans
      ((tensorEquiv (idEquiv k) (mulEquiv k)).trans
        (mulEquiv k))).toLinearMap :=
  TensorProduct.ext_threefold fun (a : k) (b : k) (c : k) => mul_assoc a b c

/-- The left unit law of the comparison as an equation between isomorphisms. -/
theorem constGamma_equiv :
    (mulEquiv k).toLinearMap =
    ((tensorEquiv (idEquiv k) (idEquiv k)).trans
      ((mulEquiv k).trans (idEquiv k))).toLinearMap :=
  TensorProduct.ext' fun _ _ => rfl

/-- The right unit law of the comparison as an equation between isomorphisms. -/
theorem constDelta_equiv :
    ((tensorEquiv (idEquiv k) (idEquiv k)).trans
      ((mulEquiv k).trans (idEquiv k))).toLinearMap =
    (rightEquiv (k := k) (ground k)).toLinearMap :=
  TensorProduct.ext' fun (a : k) (b : k) => mul_comm a b

/-- The commutativity of the multiplication of `k` as an equation between isomorphisms. -/
theorem constBraid_equiv :
    ((braidEquiv (k := k) (ground k) (ground k)).trans (mulEquiv k)).toLinearMap =
    ((mulEquiv k).trans (idEquiv k)).toLinearMap :=
  TensorProduct.ext' fun (a : k) (b : k) => mul_comm b a

/-- The associativity cell at the unit. -/
def constOmegaCell :
    (tensorAssociator k).tensorHom ((tensorUnit k).lApp (ground k)) (𝟙 (ground k)) ≫
        (tensorUnit k).lApp (ground k) ≫ 𝟙 (ground k) ≅
      (tensorAssociator k).assocApp (ground k) (ground k) (ground k) ≫
        (tensorAssociator k).tensorHom (𝟙 (ground k)) ((tensorUnit k).lApp (ground k)) ≫
          (tensorUnit k).lApp (ground k) :=
  Marking.cell
    (Marking.comp (Marking.tensor (mulMarking k) (Marking.id (ground k)))
      (Marking.comp (mulMarking k) (Marking.id (ground k))))
    (Marking.comp
      (Marking.refl (f := (tensorAssociator k).assocApp (ground k) (ground k) (ground k))
        (assocEquiv (k := k) (ground k) (ground k) (ground k)))
      (Marking.comp (Marking.tensor (Marking.id (ground k)) (mulMarking k)) (mulMarking k)))
    (constOmega_equiv k)

/-- The left unit cell at the unit. -/
def constGammaCell : (tensorUnit k).lApp (ground k) ≅
    (tensorAssociator k).tensorHom (𝟙 (ground k)) (𝟙 (ground k)) ≫
      (tensorUnit k).lApp (ground k) ≫ 𝟙 (ground k) :=
  Marking.cell (mulMarking k)
    (Marking.comp (Marking.tensor (Marking.id (ground k)) (Marking.id (ground k)))
      (Marking.comp (mulMarking k) (Marking.id (ground k))))
    (constGamma_equiv k)

/-- The right unit cell at the unit. -/
def constDeltaCell :
    (tensorAssociator k).tensorHom (𝟙 (ground k)) (𝟙 (ground k)) ≫
        (tensorUnit k).lApp (ground k) ≫ 𝟙 (ground k) ≅
      (tensorUnit k).rApp (ground k) :=
  Marking.cell
    (Marking.comp (Marking.tensor (Marking.id (ground k)) (Marking.id (ground k)))
      (Marking.comp (mulMarking k) (Marking.id (ground k))))
    (Marking.refl (f := (tensorUnit k).rApp (ground k)) (rightEquiv (k := k) (ground k)))
    (constDelta_equiv k)

/-- The braiding cell at the unit. -/
def constBraidCell : (braiding k).bApp (ground k) (ground k) ≫ (tensorUnit k).lApp (ground k) ≅
    (tensorUnit k).lApp (ground k) ≫ 𝟙 (ground k) :=
  Marking.cell
    (Marking.comp
      (Marking.refl (f := (braiding k).bApp (ground k) (ground k))
        (braidEquiv (k := k) (ground k) (ground k)))
      (mulMarking k))
    (Marking.comp (mulMarking k) (Marking.id (ground k)))
    (constBraid_equiv k)

instance preserves_constOmegaCell : Preserves (constOmegaCell k).hom := by
  unfold constOmegaCell
  infer_instance

instance preserves_constGammaCell : Preserves (constGammaCell k).hom := by
  unfold constGammaCell
  infer_instance

instance preserves_constDeltaCell : Preserves (constDeltaCell k).hom := by
  unfold constDeltaCell
  infer_instance

instance preserves_constBraidCell : Preserves (constBraidCell k).hom := by
  unfold constBraidCell
  infer_instance

open TensorComparison

instance based_rInvApp : Based ((tensorUnit k).rInvApp (ground k)) :=
  Based.companion (rightEquiv (k := k) (ground k)).symm

instance cyclic_rInvApp : Cyclic ((tensorUnit k).rInvApp (ground k)) :=
  Based.cyclic_companion (rightEquiv (k := k) (ground k)).symm

instance preserves_rCounitIso : Preserves ((tensorUnit k).rCounitIso (ground k)).hom :=
  Preserves.transportCounit (A := (tensorAssociator k).tensorObj (ground k) (ground k))
    (B := ground k) (rightEquiv (k := k) (ground k))

instance preserves_μFig : Preserves ((twoUnitors k).μFig (ground k) (ground k)).hom := by
  unfold TwoUnitors.μFig
  infer_instance

/-- The associativity cell is natural. -/
theorem constOmega_natural :
    AssocCellNatural (S' := tensorAssociator k) (constChiHom k M)
      (fun _ _ _ => constOmegaCell k) :=
  fun _ _ _ => by
    delta constChiHom constChiApp constChiSquare constSource constTarget tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The left unit cell is natural. -/
theorem constGamma_natural :
    LeftUnitCellNatural (S' := tensorAssociator k) (U := M.monoidal.tensorUnit)
      (U' := tensorUnit k) (constChiHom k M) (𝟙 (ground k)) (fun _ => constGammaCell k) :=
  fun _ => by
    delta constChiHom constChiApp constChiSquare constSource constTarget tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The right unit cell is natural. -/
theorem constDelta_natural :
    RightUnitCellNatural (S' := tensorAssociator k) (U := M.monoidal.tensorUnit)
      (U' := tensorUnit k) (constChiHom k M) (𝟙 (ground k)) (fun _ => constDeltaCell k) :=
  fun _ => by
    delta constChiHom constChiApp constChiSquare constSource constTarget tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The axiom (HTA1) of the constant homomorphism. -/
theorem const_hta1 :
    HTA1 (S' := tensorAssociator k) (constChiHom k M) (fun _ _ _ => constOmegaCell k)
      M.monoidal.pentagonator (pentagonator k) :=
  fun _ _ _ _ => by
    delta hta1Left hta1Right hta1Source hta1Target ωFig TensorAssociator.tensorIso33 constChiHom
      constChiApp constChiSquare constSource constTarget tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The axiom (HTA2) of the constant homomorphism. -/
theorem const_hta2 :
    HTA2 (S' := tensorAssociator k) (U := M.monoidal.tensorUnit)
      (U' := tensorUnit k) (constChiHom k M) (𝟙 (ground k)) (fun _ _ _ => constOmegaCell k)
      (fun _ => constGammaCell k) (fun _ => constDeltaCell k)
      M.monoidal.twoUnitors (twoUnitors k) :=
  fun _ _ => by
    delta hta2Left hta2Right hta2Source ωFig γFig δFig TensorAssociator.tensorIso33
      TensorAssociator.tensorIso13 constChiHom constChiApp constChiSquare constSource constTarget
      tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The braided structure of the Morita bicategory, unbundled. -/
abbrev moritaBraided : BraidedMonoidalBicategory (tensorAssociator k) (pentagonator k)
    (associahedron k) (tensorUnit k) (twoUnitors k) where
  unitLaws := ⟨rfl, (monoidalBicategory k).unitPrism₂, (monoidalBicategory k).unitPrism₃⟩
  braiding := braiding k
  hexagonators := hexagonators k
  shuffleOneThree := shuffleOneThree k
  shuffleThreeOne := shuffleThreeOne k
  shuffleTwoTwo := shuffleTwoTwo k
  breenPolytope := breenPolytope k

/-- The braiding cell is natural. -/
theorem constBraid_natural :
    BraidingCellNatural (Br := M.sylleptic.toBraidedMonoidalBicategory)
      (Br' := moritaBraided k) (constChiHom k M) (fun _ _ => constBraidCell k) :=
  fun _ _ => by
    delta constChiHom constChiApp constChiSquare constSource constTarget
      tensorComparisonNat Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod
      PrelaxFunctor.comp χApp χNat Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso
      PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The axiom (BHA1) of the constant homomorphism. -/
theorem const_bha1 (A B C : M.carrier) :
    (bha1a (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := moritaBraided k)
      (constChiHom k M) (fun _ _ _ => constOmegaCell k) (fun _ _ => constBraidCell k) A B C).hom =
    (bha1b (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := moritaBraided k)
      (constChiHom k M) (fun _ _ _ => constOmegaCell k) 
      (fun _ _ => constBraidCell k) A B C).hom := by
    delta bha1a bha1b constChiHom constChiApp constChiSquare constSource constTarget
      tensorComparisonNat Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod
      PrelaxFunctor.comp χApp χNat Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso
      PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The axiom (BHA2) of the constant homomorphism. -/
theorem const_bha2 (A B C : M.carrier) :
    (bha2a (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := moritaBraided k)
      (constChiHom k M) (fun _ _ _ => constOmegaCell k) (fun _ _ => constBraidCell k) A B C).hom =
    (bha2b (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := moritaBraided k)
      (constChiHom k M) (fun _ _ _ => constOmegaCell k) 
      (fun _ _ => constBraidCell k) A B C).hom := by
    delta bha2a bha2b ωStar constChiHom constChiApp constChiSquare constSource constTarget
      tensorComparisonNat Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod
      PrelaxFunctor.comp χApp χNat Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso
      PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The sylleptic structure of the Morita bicategory, unbundled. -/
abbrev moritaSylleptic : SyllepticMonoidalBicategory (tensorAssociator k) (pentagonator k)
    (associahedron k) (tensorUnit k) (twoUnitors k) where
  toBraidedMonoidalBicategory := moritaBraided k
  syllepsis := syllepsis k
  compatR := compatR k
  compatS := compatS k

/-- The axiom (SHA1) of the constant homomorphism. -/
theorem const_sha1 :
    SyllepsisCompatible (Sy := M.sylleptic) (Sy' := moritaSylleptic k) (χ := constChiHom k M)
      (fun _ _ => constBraidCell k) :=
  fun _ _ => by
    delta constChiHom constChiApp constChiSquare constSource constTarget
      tensorComparisonNat Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod
      PrelaxFunctor.comp χApp χNat Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso
      PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

variable (M) in
/-- The constant symmetric monoidal homomorphism at `k`. -/
def constHom : SymmetricMonoidalHomomorphism M (symMonBicat.{u} k) where
  toPseudofunctor := constPseudofunctor k M
  χ := constChi k M
  ι := Bicategory.Equivalence.id (ground k)
  ω _ _ _ := constOmegaCell k
  ω_naturality := constOmega_natural k
  γ _ := constGammaCell k
  γ_naturality := constGamma_natural k
  δ _ := constDeltaCell k
  δ_naturality := constDelta_natural k
  hta1 := const_hta1 k
  hta2 := const_hta2 k
  u _ _ := constBraidCell k
  u_naturality := constBraid_natural k
  bha1 := const_bha1 k
  bha2 := const_bha2 k
  sha1 := const_sha1 k

end Morita.Alg2
