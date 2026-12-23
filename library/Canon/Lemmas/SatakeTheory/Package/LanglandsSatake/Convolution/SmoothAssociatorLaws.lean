import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothPentagon
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Associator

/-!
# Associators over smooth spaces

The associativity of products of smooth spaces, and the fact that maps taking `m ⊠ (n ⊠ l)` to
`(m ⊠ n) ⊠ l` commute with maps of the factors that take products of sections to products of
sections.

## Main results

* `LanglandsSatake.IsPairingAssociator.square`: associators commute with maps of the factors.
* `LanglandsSatake.SmoothSpace.associator`: the associativity of products of smooth spaces.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Square

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k] {A B C P R Q L : Over (Spec (CommRingCat.of k))}
  [Smooth L.hom] {pA : P ⟶ A} {pB : P ⟶ B} {qP : R ⟶ P} {qC : R ⟶ C} {rB : Q ⟶ B} {rC : Q ⟶ C}
  {sA : L ⟶ A} {sQ : L ⟶ Q} {F : R ⟶ L}
  {MA MA' : SheafOfModules.{u} (differentialOperatorSheaf A)}
  {MB MB' : SheafOfModules.{u} (differentialOperatorSheaf B)}
  {MC MC' : SheafOfModules.{u} (differentialOperatorSheaf C)}
  {EP EP' : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {ER ER' : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {EQ EQ' : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {EL EL' : SheafOfModules.{u} (differentialOperatorSheaf L)}
  {φ : DModulePairing pA pB MA MB EP} {ψ : DModulePairing qP qC EP MC ER}
  {φ' : DModulePairing rB rC MB MC EQ} {ψ' : DModulePairing sA sQ MA EQ EL}
  {φ₁ : DModulePairing pA pB MA' MB' EP'} {ψ₁ : DModulePairing qP qC EP' MC' ER'}
  {φ₁' : DModulePairing rB rC MB' MC' EQ'} {ψ₁' : DModulePairing sA sQ MA' EQ' EL'}

/-- Associators commute with maps that take products of sections to products of sections. -/
theorem IsPairingAssociator.square {θ : (modulePullback F).obj EL ⟶ ER}
    {θ₁ : (modulePullback F).obj EL' ⟶ ER'} (hA : qP ≫ pA = F ≫ sA)
    (hB : qP ≫ pB = F ≫ sQ ≫ rB) (hC : qC = F ≫ sQ ≫ rC)
    (hφ' : IsGeneratedBy EQ (pairingSections φ' Set.univ Set.univ))
    (hψ' : IsGeneratedBy EL (pairingSections ψ' Set.univ Set.univ))
    (hθ : IsPairingAssociator F φ ψ φ' ψ' θ) (hθ₁ : IsPairingAssociator F φ₁ ψ₁ φ₁' ψ₁' θ₁)
    (a : MA ⟶ MA') (b : MB ⟶ MB') (c : MC ⟶ MC') {gQ : EQ ⟶ EQ'} {gL : EL ⟶ EL'}
    {gP : EP ⟶ EP'} {gR : ER ⟶ ER'}
    (hQ : ∀ V W n l, gQ.val.app (op _) (φ'.app V W n l) =
      φ₁'.app V W (b.val.app (op V) n) (c.val.app (op W) l))
    (hL : ∀ U T m z, gL.val.app (op _) (ψ'.app U T m z) =
      ψ₁'.app U T (a.val.app (op U) m) (gQ.val.app (op T) z))
    (hP : ∀ U V m n, gP.val.app (op _) (φ.app U V m n) =
      φ₁.app U V (a.val.app (op U) m) (b.val.app (op V) n))
    (hR : ∀ T W z l, gR.val.app (op _) (ψ.app T W z l) =
      ψ₁.app T W (gP.val.app (op T) z) (c.val.app (op W) l)) :
    (modulePullback F).map gL ≫ θ₁ = θ ≫ gR := by
  refine Carries.square_ext (IsGeneratedBy.pairing ψ' (isGeneratedBy_univ MA) hφ' hψ') ?_
  rintro _ ⟨⟨U, m⟩, -, _, ⟨⟨V, n⟩, -, ⟨W, l⟩, -, rfl⟩, rfl⟩
  dsimp only
  have eL := (hL U _ m (φ'.app V W n l)).trans
    (congrArg (fun z => ψ₁'.app U _ (a.val.app (op U) m) z) (hQ V W n l))
  have eR := (hR _ W (φ.app U V m n) l).trans
    (congrArg (fun z => ψ₁.app _ W z (c.val.app (op W) l)) (hP U V m n))
  refine ⟨_, _, _, Carries.associator hθ hA hB hC m n l, ?_, eR⟩
  rw [eL]
  exact Carries.associator hθ₁ hA hB hC _ _ _

end Square

namespace SmoothSpace

open _root_.LanglandsSatake.SmoothSpace

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]

/-- An isomorphism over the field is smooth. -/
theorem smooth_left {X Y : Over (Spec (CommRingCat.of k))} (e : X ≅ Y) : Smooth e.hom.left :=
  haveI : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
  inferInstance

/-- The associativity of products of smooth spaces. -/
def associator (P Q R : SmoothSpace k) : (P.prod Q).prod R ⟶ P.prod (Q.prod R) :=
  ⟨(Limits.prod.associator P.toOver Q.toOver R.toOver).hom, smooth_left _⟩

/-- The associativity is natural. -/
theorem associator_naturality {P' P Q' Q R' R : SmoothSpace k} (f : P' ⟶ P) (g : Q' ⟶ Q)
    (h : R' ⟶ R) :
    tensorMap (tensorMap f g) h ≫ associator P Q R =
      associator P' Q' R' ≫ tensorMap f (tensorMap g h) :=
  hom_ext (by
    change (tensorMap (tensorMap f g) h).map ≫ _ = _ ≫ (tensorMap f (tensorMap g h)).map
    rw [tensorMap_map, tensorMap_map, tensorMap_map, tensorMap_map]
    simp [associator])

end SmoothSpace

end SatakePackage.LanglandsSatake

end
