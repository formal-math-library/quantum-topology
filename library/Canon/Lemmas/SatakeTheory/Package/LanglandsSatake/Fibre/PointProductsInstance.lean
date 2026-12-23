import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothAssociatorSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PointIota

/-!
# The products out of the point of smooth spaces

In a system of external products with pairings of sections, products of the inverse images of the
functions of the point that take the generator `1` to `1 ⊠ 1` commute with products of maps and
with every associativity that takes `x ⊠ (y ⊠ z)` to `(x ⊠ y) ⊠ z`, as both sides take `1` to the
same sections. For the external products of D-modules on smooth spaces these are the products
`pointIota`, and they are invertible: they are the products out of the point over which the classes
on windows of graphs multiply.

## Main definitions

* `LanglandsSatake.PointProducts.ofPairing`, `LanglandsSatake.smoothPointProducts`

## Main results

* `LanglandsSatake.carriesPairing_smoothAssociatorSystem`, `LanglandsSatake.isIso_pointIota`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Generic

universe v v' u₁ u'

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ} {pt : V} (T : IsTerminal pt)
  (O : M pt) (π : ∀ P, P ⟶ pt)
  (iota : ∀ P Q, (Φ.pull (π ((E.tensor.obj P).obj Q))).obj O ⟶
    ((E.ext P Q).obj ((Φ.pull (π P)).obj O)).obj ((Φ.pull (π Q)).obj O))

/-- The products commute with inverse images along a product of maps. -/
def IotaTheta {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) : Prop :=
  (Φ.compMap (E.tmap f g) (π _) (π _) (T.hom_ext _ _)).app O ≫
      (Φ.pull (E.tmap f g)).map (iota U W) ≫ E.theta f g _ _ =
    iota P Q ≫ E.emap ((Φ.compMap f (π U) (π P) (T.hom_ext _ _)).app O)
      ((Φ.compMap g (π W) (π Q) (T.hom_ext _ _)).app O)

/-- The products commute with the associativity on a threefold product. -/
def IotaAssoc (N : AssociatorSystem E) (P Q R : V) : Prop :=
  (Φ.compMap (N.assocV P Q R) (π _) (π _) (T.hom_ext _ _)).app O ≫
      (Φ.pull (N.assocV P Q R)).map (iota P _ ≫ E.emap (𝟙 _) (iota Q R)) ≫ N.assocM _ _ _ =
    iota _ R ≫ E.emap (iota P Q) (𝟙 _)

/-- Products out of a final space, written with named maps to it. -/
def PointProducts.ofMaps (N : AssociatorSystem E)
    (htheta : ∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W), IotaTheta T O π iota f g)
    (hassoc : ∀ P Q R : V, IotaAssoc T O π iota N P Q R) : PointProducts N := by
  obtain rfl : π = fun P => T.from P := funext fun P => T.hom_ext _ _
  exact ⟨pt, T, O, iota, htheta, hassoc⟩

end Generic

attribute [local instance] sectionsAlgebra

section Sections

variable {k : Type u} [Field k] {X Y A B : Over (Spec (CommRingCat.of k))} {f : X ⟶ Y}
  {p : X ⟶ A} {q : X ⟶ B}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf A)}
  {N N' : SheafOfModules.{u} (differentialOperatorSheaf B)}
  {P P' : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A map of a pairing carries products to the products of what the maps of the factors carry. -/
theorem Carries.postcomp_pairing {α : (modulePullback f).obj E ⟶ P} {V : Y.left.Opens}
    {s : DSections E V} {φ : DModulePairing p q M N P} {φ' : DModulePairing p q M' N' P'}
    {η : P ⟶ P'} {a : M ⟶ M'} {b : N ⟶ N'} {U : A.left.Opens} {W : B.left.Opens}
    {x : DSections M U} {y : DSections N W} (h : Carries f α s (φ.app U W x y))
    (hη : η.val.app (op (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ W)) (φ.app U W x y) =
      φ'.app U W (a.val.app (op U) x) (b.val.app (op W) y))
    {U' : A.left.Opens} {hU : U ≤ U'} {x' : DSections M' U'}
    (ha : a.val.app (op U) x = restrictDSection M' hU x')
    {W' : B.left.Opens} {hW : W ≤ W'} {y' : DSections N' W'}
    (hb : b.val.app (op W) y = restrictDSection N' hW y') :
    Carries f (α ≫ η) s (φ'.app U' W' x' y') := by
  obtain ⟨h₁, e₁⟩ := h.postcomp η
  have h₂ : p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ W ≤ p.left ⁻¹ᵁ U' ⊓ q.left ⁻¹ᵁ W' :=
    inf_le_inf ((Opens.map p.left.base).map (homOfLE hU)).le
      ((Opens.map q.left.base).map (homOfLE hW)).le
  refine ⟨h₁.trans h₂, e₁.trans ?_⟩
  rw [hη, ha, hb, φ'.app_restrict hU hW x' y']
  exact restrictDSection_restrictDSection (M := P') h₂ h₁ _

end Sections

open SmoothSpace

variable {k : Type u} [Field k] [CharZero k]

/-- The inverse image of the section `1` of the functions of the point. -/
abbrev smoothUnitSection (P : SmoothSpace k) :
    DSections (((smoothPullbackSystem k).pull (toPoint P)).obj (pointModule k))
      ((toPoint P).map.left ⁻¹ᵁ ⊤) :=
  transferUnitOn (toPoint P).map (pointModule k) le_rfl (oneSection (point k).toOver ⊤)

section Abstract

variable {E : ExternalSystem (smoothPullbackSystem k)}
  {fstV : ∀ P Q : SmoothSpace k, ((E.tensor.obj P).obj Q).toOver ⟶ P.toOver}
  {sndV : ∀ P Q : SmoothSpace k, ((E.tensor.obj P).obj Q).toOver ⟶ Q.toOver}

/-- An associativity takes `x ⊠ (y ⊠ z)` to `(x ⊠ y) ⊠ z`. -/
def AssociatorSystem.CarriesPairing (N : AssociatorSystem E)
    (pair : ∀ (P Q : SmoothSpace k) (A : P.Modules) (B : Q.Modules),
      DModulePairing (fstV P Q) (sndV P Q) A B (((E.ext P Q).obj A).obj B)) : Prop :=
  ∀ {P Q R : SmoothSpace k} (A : P.Modules) (B : Q.Modules) (C : R.Modules)
    {U : P.toOver.left.Opens} (x : DSections A U) {V : Q.toOver.left.Opens} (y : DSections B V)
    {W : R.toOver.left.Opens} (z : DSections C W),
    Carries (N.assocV P Q R).map (N.assocM A B C)
      ((pair P _ A _).app U _ x ((pair Q R B C).app V W y z))
      ((pair _ R _ C).app _ W ((pair P Q A B).app U V x y) z)

variable {pair : ∀ (P Q : SmoothSpace k) (A : P.Modules) (B : Q.Modules),
    DModulePairing (fstV P Q) (sndV P Q) A B (((E.ext P Q).obj A).obj B)}
  (hnat : ∀ {P Q : SmoothSpace k} {A A' : P.Modules} {B B' : Q.Modules} (a : A ⟶ A') (b : B ⟶ B')
    (U : P.toOver.left.Opens) (W : Q.toOver.left.Opens) (x : DSections A U) (y : DSections B W),
    (E.emap a b).val.app (op _) ((pair P Q A B).app U W x y) =
      (pair P Q A' B').app U W (a.val.app (op U) x) (b.val.app (op W) y))
  {iota : ∀ P Q : SmoothSpace k,
    ((smoothPullbackSystem k).pull (toPoint ((E.tensor.obj P).obj Q))).obj (pointModule k) ⟶
      ((E.ext P Q).obj (((smoothPullbackSystem k).pull (toPoint P)).obj (pointModule k))).obj
        (((smoothPullbackSystem k).pull (toPoint Q)).obj (pointModule k))}
  (hiota : ∀ P Q : SmoothSpace k,
    Carries (toPoint ((E.tensor.obj P).obj Q)).map (iota P Q) (oneSection (point k).toOver ⊤)
      ((pair P Q _ _).app _ _ (smoothUnitSection P) (smoothUnitSection Q)))

include hnat hiota

/-- A product followed by a map of each factor takes `1` to the product of their values. -/
private theorem carries_iota_emap {P Q : SmoothSpace k} {A : P.Modules} {B : Q.Modules}
    (a : ((smoothPullbackSystem k).pull (toPoint P)).obj (pointModule k) ⟶ A)
    (b : ((smoothPullbackSystem k).pull (toPoint Q)).obj (pointModule k) ⟶ B)
    {U : P.toOver.left.Opens} {x : DSections A U}
    (ha : Carries (toPoint P).map a (oneSection (point k).toOver ⊤) x) {W : Q.toOver.left.Opens}
    {y : DSections B W} (hb : Carries (toPoint Q).map b (oneSection (point k).toOver ⊤) y) :
    Carries (toPoint ((E.tensor.obj P).obj Q)).map (iota P Q ≫ E.emap a b)
      (oneSection (point k).toOver ⊤) ((pair P Q A B).app U W x y) := by
  obtain ⟨hU, ea⟩ := ha
  obtain ⟨hW, eb⟩ := hb
  exact (hiota P Q).postcomp_pairing (hnat a b _ _ _ _) ea eb

variable {N : AssociatorSystem E} (hN : N.CarriesPairing pair)

include hN in
/-- The products are associative: both bracketings take `1` to `(1 ⊠ 1) ⊠ 1`. -/
private theorem iotaAssoc_of_carries (P Q R : SmoothSpace k) :
    IotaAssoc (pointIsTerminal k) (pointModule k) (@toPoint k _) iota N P Q R := by
  refine Carries.hom_ext (isGeneratedBy_one (point k).toOver) ?_
  rintro _ rfl
  exact ⟨_, _,
    Carries.comp (isPullbackComposition_compMap k (N.assocV P Q R) _
        ((pointIsTerminal k).hom_ext _ _) (pointModule k))
      (carries_iota_emap hnat hiota _ _ (carries_id _ _ _) (hiota Q R))
      (hN _ _ _ (smoothUnitSection P) (smoothUnitSection Q) (smoothUnitSection R)),
    carries_iota_emap hnat hiota _ _ (hiota P Q) (carries_id _ _ _)⟩

variable
  (hfst : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W),
    fstV P Q ≫ f.map = (E.tmap f g).map ≫ fstV U W)
  (hsnd : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W),
    sndV P Q ≫ g.map = (E.tmap f g).map ≫ sndV U W)
  (hθ : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) (A : U.Modules) (B : W.Modules),
    IsPairingPullback (E.tmap f g).map (pair U W A B)
      (pair P Q ((modulePullback f.map).obj A) ((modulePullback g.map).obj B))
      (fun _ => transferUnitOn f.map A le_rfl) (fun _ => transferUnitOn g.map B le_rfl)
      (E.theta f g A B))

omit hnat hiota in
/-- The comparison of maps to the point takes `1` to `1 ⊗ 1`. -/
private theorem carries_compMap_one {P U : SmoothSpace k} (f : P ⟶ U) :
    Carries (toPoint P).map
      (((smoothPullbackSystem k).compMap f (toPoint U) (toPoint P)
        ((pointIsTerminal k).hom_ext _ _)).app (pointModule k))
      (oneSection (point k).toOver ⊤)
      (transferUnitOn f.map _ le_rfl (smoothUnitSection U)) :=
  have hle : (toPoint P).map.left ⁻¹ᵁ (⊤ : (point k).toOver.left.Opens) ≤
      f.map.left ⁻¹ᵁ ((toPoint U).map.left ⁻¹ᵁ ⊤) := fun _ _ => trivial
  ⟨hle, (isPullbackComposition_compMap k f (toPoint U) _ (pointModule k) _ _ _
    le_rfl hle).trans (restrict_transferUnitOn f.map _ le_rfl hle _).symm⟩

include hfst hsnd hθ in
/-- The products commute with products of maps. -/
private theorem iotaTheta_of_carries {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) :
    IotaTheta (pointIsTerminal k) (pointModule k) (@toPoint k _) iota f g := by
  refine Carries.hom_ext (isGeneratedBy_one (point k).toOver) ?_
  rintro _ rfl
  exact ⟨_, _,
    Carries.comp (isPullbackComposition_compMap k (E.tmap f g) _
        ((pointIsTerminal k).hom_ext _ _) (pointModule k))
      (hiota U W) ((hθ f g _ _).carries (hfst f g) (hsnd f g) _ _),
    carries_iota_emap hnat hiota _ _ (carries_compMap_one f) (carries_compMap_one g)⟩

include hfst hsnd hθ in
/-- **The products out of the point of a system with pairings of sections.** -/
def PointProducts.ofPairing (hN : N.CarriesPairing pair) : PointProducts N :=
  PointProducts.ofMaps (pointIsTerminal k) (pointModule k) (@toPoint k _) iota N
    (iotaTheta_of_carries hnat hiota hfst hsnd hθ) (iotaAssoc_of_carries hnat hiota hN)

omit hnat hiota in
/-- An associativity fixed on products of sections carries them. -/
theorem AssociatorSystem.carriesPairing_of_isPairingAssociator
    (h₁ : ∀ P Q R, fstV ((E.tensor.obj P).obj Q) R ≫ fstV P Q =
      (N.assocV P Q R).map ≫ fstV P ((E.tensor.obj Q).obj R))
    (h₂ : ∀ P Q R, fstV ((E.tensor.obj P).obj Q) R ≫ sndV P Q =
      (N.assocV P Q R).map ≫ sndV P ((E.tensor.obj Q).obj R) ≫ fstV Q R)
    (h₃ : ∀ P Q R, sndV ((E.tensor.obj P).obj Q) R =
      (N.assocV P Q R).map ≫ sndV P ((E.tensor.obj Q).obj R) ≫ sndV Q R)
    (hM : ∀ {P Q R : SmoothSpace k} (A : P.Modules) (B : Q.Modules) (C : R.Modules),
      IsPairingAssociator (N.assocV P Q R).map (pair P Q A B) (pair _ R _ C) (pair Q R B C)
        (pair P _ A _) (N.assocM A B C)) : N.CarriesPairing pair :=
  fun {P Q R} A B C _ x _ y _ z =>
    Carries.associator (hM A B C) (h₁ P Q R) (h₂ P Q R) (h₃ P Q R) x y z

end Abstract

/-- **The products out of the point of smooth spaces**, for any associativity of external
products that takes `x ⊠ (y ⊠ z)` to `(x ⊠ y) ⊠ z`. -/
def smoothPointProducts (N : AssociatorSystem (smoothExternalSystem k))
    (hN : N.CarriesPairing (fstV := fun _ _ => prod.fst) (sndV := fun _ _ => prod.snd)
      fun P Q A B => externalPairing P.toOver Q.toOver A B) : PointProducts N :=
  PointProducts.ofPairing (E := smoothExternalSystem k) (fstV := fun _ _ => prod.fst)
    (sndV := fun _ _ => prod.snd)
    (pair := fun P Q A B => externalPairing P.toOver Q.toOver A B) emap_externalPairing
    (iota := @pointIota k _ _) carries_pointIota (fun f g => SmoothSpace.tensorMap_fst f g)
    (fun f g => SmoothSpace.tensorMap_snd f g) (fun f g A B => isPairingPullback_theta f g A B) hN

/-- The associativity of external products takes `x ⊠ (y ⊠ z)` to `(x ⊠ y) ⊠ z`: the input of
`smoothPointProducts` at `smoothAssociatorSystem`. -/
theorem carriesPairing_smoothAssociatorSystem :
    (smoothAssociatorSystem k).CarriesPairing (fstV := fun _ _ => prod.fst)
      (sndV := fun _ _ => prod.snd) fun P Q A B => externalPairing P.toOver Q.toOver A B :=
  AssociatorSystem.carriesPairing_of_isPairingAssociator (E := smoothExternalSystem k)
    (N := smoothAssociatorSystem k) (fun _ _ _ => associator_fst rfl)
    (fun _ _ _ => associator_snd_fst rfl) (fun _ _ _ => associator_snd_snd rfl)
    fun A B C => isPairingAssociator_assocM A B C

/-- The comparisons for identities are invertible. -/
theorem isIso_idMap_app (P : SmoothSpace k) (Z : P.Modules) :
    IsIso (((smoothPullbackSystem k).idMap P).app Z) :=
  ((transferPullbackCongr (id_map P) ≪≫ transferPullbackIdIso P.toOver).app Z).isIso_hom

/-- **The product of the units is invertible.** -/
theorem isIso_pointIota (P Q : SmoothSpace k) : IsIso (pointIota P Q) := by
  have e : (smoothExternalSystem k).tmap (toPoint P) (toPoint Q) ≫
      toPoint ((point k).prod (point k)) = toPoint (P.prod Q) := (pointIsTerminal k).hom_ext _ _
  have h : IsIso (((smoothPullbackSystem k).compMap
      ((smoothExternalSystem k).tmap (toPoint P) (toPoint Q))
      (toPoint ((point k).prod (point k))) (toPoint (P.prod Q)) e).app (pointModule k)) :=
    ((transferPullbackCompareIso ((smoothExternalSystem k).tmap (toPoint P) (toPoint Q)).map
      (toPoint ((point k).prod (point k))).map (congrArg Hom.map e)).app (pointModule k)).isIso_hom
  have h' : IsIso (((smoothPullbackSystem k).pull
      ((smoothExternalSystem k).tmap (toPoint P) (toPoint Q))).map (pointSquareUnit k).hom) :=
    Functor.map_isIso _ (pointSquareUnit k).hom
  have H := IsIso.comp_isIso' h
    (IsIso.comp_isIso' h' (isIso_theta (toPoint P) (toPoint Q) (pointModule k) (pointModule k)))
  unfold pointIota
  refine Eq.mp (congrArg (fun z => IsIso z) (eq_of_heq ?_)) H
  exact heq_comp_of_category_eq rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (heq_comp_of_category_eq rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      (heq_map_of_category_eq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
        (Iso.heq_hom_of_category_eq rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl))
      HEq.rfl)

end SatakePackage.LanglandsSatake

end
