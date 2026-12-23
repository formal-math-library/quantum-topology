import Canon.Lemmas.LanglandsSatake.Weight.ClosedPieceSequence

/-!
# Extension by zero in compactly supported cohomology is functorial

The maps `H_c^j(Z, -) ⟶ H_c^j(Z', -)` of the open pieces of closed subsets compose, and restriction
from de Rham cohomology to a closed subset factors through restriction to a larger one.

## Main results

* `SatakeTheory.compactDeRhamMap_self`, `SatakeTheory.compactDeRhamMap_comp`
* `SatakeTheory.deRhamRestriction_comp_restrictionToRest`
-/

universe w v u u₀

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake

noncomputable section

namespace SatakeTheory

section Sheaves

variable {k : Type u} [CommRing k] {X : TopCat.{u₀}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u₀}} [Linear k (SheafOfModules.{u₀} R)]
  [HasExt.{w} (SheafOfModules.{u₀} R)] (O : SheafOfModules.{u₀} R) {Z Z' Z'' : Set X}
  {hZ : IsLocallyClosed Z} {hZ' : IsLocallyClosed Z'} {hZ'' : IsLocallyClosed Z''} (n : ℕ) (j : ℤ)

theorem equivariantMap_id :
    SupportDual.equivariantMap (k := k) O (𝟙 (extendByZero (R := R) hZ)) n j = 𝟙 _ :=
  NatTrans.ext <| funext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun φ => Subtype.ext <|
    LinearMap.ext fun b => congrArg φ.1 (IntExt.precomp_id O _ b)

theorem equivariantMap_comp (η : extendByZero (R := R) hZ ⟶ extendByZero hZ')
    (η' : extendByZero (R := R) hZ' ⟶ extendByZero hZ'') :
    SupportDual.equivariantMap (k := k) O η n j ≫ SupportDual.equivariantMap O η' n j =
      SupportDual.equivariantMap O (η ≫ η') n j :=
  NatTrans.ext <| funext fun M => ModuleCat.hom_ext <| LinearMap.ext fun φ => Subtype.ext <|
    LinearMap.ext fun b => congrArg φ.1
      (IntExt.precomp_comp (k := k) (η.app M) (η'.app M) O _ b).symm

/-- Restriction to a closed subset followed by a canonical map to a smaller one is restriction. -/
theorem equivariantOfExt_comp (hZ : IsClosed Z) (hZ' : IsClosed Z') (hsub : Z' ⊆ Z)
    (η : extendByZero (R := R) hZ.isLocallyClosed ⟶ extendByZero hZ'.isLocallyClosed)
    (hη : ∀ M, IsCanonical (η.app M)) :
    SupportDual.equivariantOfExt (k := k) O hZ n j ≫ SupportDual.equivariantMap O η n j =
      SupportDual.equivariantOfExt O hZ' n j :=
  NatTrans.ext <| funext fun M => ModuleCat.hom_ext <| LinearMap.ext fun a => Subtype.ext <|
    LinearMap.ext fun b => congrArg (IntExt.comp (k := k) O M _ _ (2 * n) (by push_cast; ring) a)
      ((IntExt.precomp_comp (k := k) (restrictToClosed M hZ) (η.app M) O _ b).symm.trans
        (congrArg (fun f => IntExt.precomp (k := k) f O _ b)
          ((hη M).restrictToClosed_comp hZ hZ' hsub)))

omit [HasExt.{w} (SheafOfModules.{u₀} R)] in
/-- The map of extensions by zero from a closed subset to itself is the identity. -/
theorem extendByZeroOpen_self (hZ : IsClosed Z) (h : IsClosed (Z \ Z)) :
    extendByZeroOpen (R := R) hZ.isLocallyClosed hZ h = 𝟙 _ :=
  NatTrans.ext <| funext fun _ => (isCanonical_extendByZeroOpen _ hZ h).eq isCanonical_id

omit [HasExt.{w} (SheafOfModules.{u₀} R)] in
/-- The maps of extensions by zero from open pieces compose. -/
theorem extendByZeroOpen_comp (hZ' : IsClosed Z') (hZ'' : IsClosed Z'') (h₁ : IsClosed (Z' \ Z))
    (h₂ : IsClosed (Z'' \ Z')) (h : IsClosed (Z'' \ Z)) (hsub : Z ∩ Z'' ⊆ Z') :
    extendByZeroOpen (R := R) hZ hZ' h₁ ≫ extendByZeroOpen hZ'.isLocallyClosed hZ'' h₂ =
      extendByZeroOpen hZ hZ'' h :=
  NatTrans.ext <| funext fun _ => ((isCanonical_extendByZeroOpen hZ hZ' h₁).comp
    (isCanonical_extendByZeroOpen _ hZ'' h₂) hsub).eq (isCanonical_extendByZeroOpen hZ hZ'' h)

end Sheaves

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsProper X.hom] {Z Z' Z'' : Set X.left} (j : ℤ)

/-- The map of compactly supported cohomology given by a map of extensions by zero. -/
abbrev compactDeRhamOf {hZ : IsLocallyClosed Z} {hZ' : IsLocallyClosed Z'}
    (η : extendByZero (R := differentialOperatorSheaf X) hZ ⟶ extendByZero hZ') :
    compactDeRham X hZ j ⟶ compactDeRham X hZ' j :=
  moduleProductMap fun n => SupportDual.equivariantMap (k := k) (R := differentialOperatorSheaf X)
    (structureModuleOfDim X n) η n j

theorem compactDeRhamOf_id (hZ : IsLocallyClosed Z) :
    compactDeRhamOf X j (𝟙 (extendByZero hZ)) = 𝟙 (compactDeRham X hZ j) :=
  NatTrans.ext <| funext fun M => ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun n =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (NatTrans.congr_app (equivariantMap_id (structureModuleOfDim X n) n j) M)) (x n)

theorem compactDeRhamOf_comp {hZ : IsLocallyClosed Z} {hZ' : IsLocallyClosed Z'}
    {hZ'' : IsLocallyClosed Z''}
    (η : extendByZero (R := differentialOperatorSheaf X) hZ ⟶ extendByZero hZ')
    (η' : extendByZero (R := differentialOperatorSheaf X) hZ' ⟶ extendByZero hZ'') :
    compactDeRhamOf X j η ≫ compactDeRhamOf X j η' = compactDeRhamOf X j (η ≫ η') :=
  NatTrans.ext <| funext fun M => ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun n =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (NatTrans.congr_app (equivariantMap_comp (structureModuleOfDim X n) n j η η') M)) (x n)

/-- Restriction to a closed subset followed by restriction to the rest of a piece is restriction. -/
theorem deRhamRestriction_comp_restrictionToRest (hZ' : IsClosed Z') (hopen : IsClosed (Z' \ Z)) :
    deRhamRestriction X hZ' j ≫ restrictionToRest X hZ' hopen j = deRhamRestriction X hopen j :=
  NatTrans.ext <| funext fun M => ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun n =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app
      (equivariantOfExt_comp (structureModuleOfDim X n) n j hZ' hopen Set.sdiff_subset _
        fun _ => isCanonical_extendByZeroTrans _ _) M)) (x n)

/-- The map from a closed subset to itself is the identity. -/
theorem compactDeRhamMap_self (hZ : IsClosed Z) (h : IsClosed (Z \ Z)) :
    compactDeRhamMap X hZ.isLocallyClosed hZ h j = 𝟙 _ :=
  (congrArg (compactDeRhamOf X j) (extendByZeroOpen_self hZ h)).trans (compactDeRhamOf_id X j _)

/-- **The maps of compactly supported cohomology from open pieces compose.** -/
theorem compactDeRhamMap_comp (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z') (hZ'' : IsClosed Z'')
    (h₁ : IsClosed (Z' \ Z)) (h₂ : IsClosed (Z'' \ Z')) (h : IsClosed (Z'' \ Z))
    (hsub : Z ∩ Z'' ⊆ Z') :
    compactDeRhamMap X hZ hZ' h₁ j ≫ compactDeRhamMap X hZ'.isLocallyClosed hZ'' h₂ j =
      compactDeRhamMap X hZ hZ'' h j :=
  (compactDeRhamOf_comp X j _ _).trans
    (congrArg (compactDeRhamOf X j) (extendByZeroOpen_comp hZ' hZ'' h₁ h₂ h hsub))

end SatakeTheory
