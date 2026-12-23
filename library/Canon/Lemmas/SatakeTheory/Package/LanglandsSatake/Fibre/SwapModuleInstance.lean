import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PairLink
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.TwistedCharts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CoprimeSource
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairInvariance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairLowest
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapModule
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwappedBox
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TorsorFibres

/-!
# The module of the family of pairs of two Satake modules

For objects of the Satake category of levels `N` and `a` the sections with support on the torsor of
the family over the line, of the transfer of the exterior product of their modules, have at the
origin the fibre `L ⊠ B`, `L` the lift to graphs, which has the charts of twisted pairs, and near
every point their direct image to pairs is a product with the line. So there is a module of the
family of pairs: holonomic on the windows of the product times the line, without submodule or
quotient at the origin, with fibre there the direct image of the lowest cohomology of the twisted
product and, off the origin, the direct image by the sum of lattices of the exterior product.

## Main results

* `LanglandsSatake.nonempty_supportedSections_box_iso`
* `LanglandsSatake.nonempty_pull_originSlice_pairSections_iso`: the fibre at the origin.
* `LanglandsSatake.exists_satake_swap_module`
-/

noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated Opposite AlgebraicGeometry TopologicalSpace
  LanglandsStatement ClassicalLanglands DerivedGeometry HopfAlgebra
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

open scoped Polynomial

open Polynomial (X C monic_X_pow natDegree_X_pow)

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] smooth_smoothVariety smooth_prodObj quasiCompact_prodObj

section General

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

section Spelling

omit [IsAlgClosed k]

variable {T X Y W W₀ W₁ : Over (Spec (CommRingCat.of k))} [Smooth T.hom] [Smooth X.hom]
  [Smooth Y.hom] [Smooth W.hom] [Smooth W₀.hom] [Smooth W₁.hom]

/-- The box of a complex that is a shift of a module, the product in any spelling. -/
private theorem nonempty_box_shift_iso (hW : W = (X ⨯ T))
    (B : SheafOfModules.{u} (differentialOperatorSheaf T))
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)} {n : ℤ}
    (e : N ≅ ((singleFunctor _ 0).obj L)⟦n⟧)
    {N' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf W))}
    (hN : HEq N' (((externalProduct X T).flip.obj B).mapDerivedCategory.obj N))
    {K : SheafOfModules.{u} (differentialOperatorSheaf W)}
    (hK : HEq K (((externalProduct X T).obj L).obj B)) :
    Nonempty (N' ≅ ((singleFunctor _ 0).obj K)⟦n⟧) := by
  subst hW
  cases hN
  cases hK
  exact ⟨((externalProduct X T).flip.obj B).mapDerivedCategory.mapIso e ≪≫
    (((externalProduct X T).flip.obj B).mapDerivedCategory.commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso
      ((((externalProduct X T).flip.obj B).mapDerivedCategorySingleFunctor 0).app L)⟩

/-- The transfer of a module, through the direct image of modules. -/
private theorem nonempty_pull_push_iso_of_single [QuasiCompact W.hom] (g : W ⟶ W₁) (e : W₀ ⟶ W₁)
    [IsClosedImmersion e.left] {K₀ : SheafOfModules.{u} (differentialOperatorSheaf W₀)}
    {K₁ : SheafOfModules.{u} (differentialOperatorSheaf W₁)}
    {N₀ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf W₀))}
    (eN : N₀ ≅ (singleFunctor _ 0).obj K₀) (h : Nonempty (K₁ ≅ (pushforwardDModule e).obj K₀))
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf W))}
    (h' : Nonempty ((shriekPullback g).obj ((singleFunctor _ 0).obj K₁) ≅ A)) :
    Nonempty ((shriekPullback g).obj ((directImage e).obj N₀) ≅ A) := by
  obtain ⟨x⟩ := h
  obtain ⟨b⟩ := h'
  obtain ⟨s⟩ := nonempty_directImage_singleObj_iso e K₀
  exact ⟨(shriekPullback g).mapIso
    ((directImage e).mapIso eN ≪≫ s ≪≫ (singleFunctor _ 0).mapIso x.symm) ≪≫ b⟩

omit [CharZero k] in
/-- The inverse image of a module, the varieties in another spelling. -/
private theorem nonempty_pull_single_iso_of_heq {W' W₁' : Over (Spec (CommRingCat.of k))}
    [Smooth W'.hom] [Smooth W₁'.hom] [QuasiCompact W.hom] [QuasiCompact W'.hom] (hW : W = W')
    (hW₁ : W₁ = W₁') {g : W ⟶ W₁} {g' : W' ⟶ W₁'} (hg : HEq g g')
    {K : SheafOfModules.{u} (differentialOperatorSheaf W₁)}
    {K' : SheafOfModules.{u} (differentialOperatorSheaf W₁')} (hK : HEq K K')
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf W))}
    {A' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf W'))} (hA : HEq A A')
    (h : Nonempty ((shriekPullback g).obj ((singleFunctor _ 0).obj K) ≅ A)) :
    Nonempty ((shriekPullback g').obj ((singleFunctor _ 0).obj K') ≅ A') := by
  subst hW hW₁
  cases hg
  cases hK
  cases hA
  exact h

omit [CharZero k] [Smooth T.hom] [Smooth Y.hom]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Boxes of isomorphic modules, the product in any spelling. -/
private theorem nonempty_box_iso_of_iso (hW : W = (Y ⨯ T))
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (e : M' ≅ M)
    {B : SheafOfModules.{u} (differentialOperatorSheaf T)}
    {K : SheafOfModules.{u} (differentialOperatorSheaf (Y ⨯ T))}
    {K' K₁ : SheafOfModules.{u} (differentialOperatorSheaf W)} (hK : HEq K' K)
    (hK₁ : HEq K₁ (((externalProduct Y T).obj M).obj B))
    (h : Nonempty (((externalProduct Y T).obj M').obj B ≅ K)) : Nonempty (K₁ ≅ K') := by
  subst hW
  cases hK
  cases hK₁
  obtain ⟨x⟩ := h
  exact ⟨((externalProduct Y T).mapIso e.symm).app B ≪≫ x⟩

omit [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [Smooth T.hom] [Smooth X.hom] [Smooth Y.hom] [Smooth W.hom] [Smooth W₀.hom] [Smooth W₁.hom] in
/-- A commutative square of varieties from one of schemes in another spelling. -/
private theorem comp_eq_comp_of_heq {A B C D : SmoothVariety k} {f₁ : X ⟶ Y} {g₁ : Y ⟶ T}
    {f₁' : X ⟶ W} {g₁' : W ⟶ T} (h : f₁ ≫ g₁ = f₁' ≫ g₁') (hA : A.obj = X) (hB : B.obj = Y)
    (hC : C.obj = W) (hD : D.obj = T) {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C} {g' : C ⟶ D}
    (hf : HEq f.hom f₁) (hg : HEq g.hom g₁) (hf' : HEq f'.hom f₁') (hg' : HEq g'.hom g₁') :
    f ≫ g = f' ≫ g' := by
  subst hA hB hC hD
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hf'
  obtain rfl := eq_of_heq hg'
  exact ObjectProperty.hom_ext _ h

omit [Smooth T.hom] [Smooth X.hom] [Smooth Y.hom] [Smooth W.hom] [Smooth W₀.hom] [Smooth W₁.hom] in
/-- An inverse image that is a shift, through its complex. -/
private theorem nonempty_pull_iso_shift {Z Z₁ : SmoothVariety k} {f : Z ⟶ Z₁} {A A' : Hol.{w} Z₁}
    {Q : Hol.{w} Z} (h : Nonempty ((P.holPull f).obj A ≅ Q)) (hA : A = A')
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))} {n : ℤ}
    (e : Q.obj ≅ K⟦n⟧) {E : Hol.{w} Z} (eE : E.obj ≅ K) :
    Nonempty ((P.holPull f).obj A' ≅ E⟦n⟧) := by
  subst hA
  obtain ⟨h⟩ := h
  exact ⟨(holonomicComplexes _).fullyFaithfulι.preimageIso ((holonomicComplexes _).ι.mapIso h ≪≫
    e ≪≫ (shiftFunctor _ n).mapIso eE.symm ≪≫
        (((holonomicComplexes _).ι.commShiftIso n).app E).symm)⟩

omit [Smooth T.hom] [Smooth X.hom] [Smooth Y.hom] [Smooth W₀.hom] [Smooth W₁.hom] in
/-- A holonomic module as a holonomic complex, the variety in any spelling. -/
private theorem exists_hol_single {Z : SmoothVariety k} (hZ : W = Z.obj)
    {M : SheafOfModules.{u} (differentialOperatorSheaf W)} (hM : IsHolonomicDModule M)
    {M' : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)} (h : HEq M M') :
    ∃ A : Hol.{w} Z, Nonempty (A.obj ≅ (singleFunctor _ 0).obj M') := by
  subst hZ
  cases h
  exact ⟨⟨_, holonomicComplexes_single _ hM⟩, ⟨Iso.refl _⟩⟩

omit [CharZero k] [Smooth T.hom] [Smooth X.hom] [Smooth Y.hom] [Smooth W.hom] [Smooth W₀.hom]
  [Smooth W₁.hom] in
/-- A holonomic complex that is a module, the module in another spelling. -/
private theorem nonempty_iso_single_of_heq {Z : SmoothVariety k} {A : Hol.{w} Z}
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
    (e : A.obj ≅ (singleFunctor _ 0).obj M) (h : HEq M M') :
    Nonempty (A.obj ≅ (singleFunctor _ 0).obj M') := by
  cases h
  exact ⟨e⟩

end Spelling

include I in
/-- **A transfer along a family restricts to a slice** of the family. -/
theorem nonempty_holPull_slice_transfer_iso {Z Z₀ B B₀ W V : SmoothVariety k} (i : Z₀ ⟶ Z)
    (iB : B₀ ⟶ B) (iW : V ⟶ W) (q : Z ⟶ B) (q₀ : Z₀ ⟶ B₀) (hq : i ≫ q = q₀ ≫ iB) (e : W ⟶ B)
    (e₀ : V ⟶ B₀)
    (he : IsPullback (toSchemeHom iW) (toSchemeHom e₀) (toSchemeHom e) (toSchemeHom iB))
    (p : W ⟶ V) (hp : iW ≫ p = 𝟙 V) (X₀ : Hol.{w} V) :
    Nonempty ((P.holPull i).obj ((P.holPull q).obj ((P.holPush e).obj ((P.holPull p).obj X₀))) ≅
      (P.holPull q₀).obj ((P.holPush e₀).obj X₀)) := by
  obtain ⟨c₁⟩ := I.operations.pullComp i q
  obtain ⟨c₂⟩ := I.operations.pullComp q₀ iB
  obtain ⟨c₃⟩ := I.operations.pullComp iW p
  obtain ⟨u⟩ := I.operations.pull_id V
  obtain ⟨bc⟩ := I.operations.baseChange iW e₀ e iB he
  let D := (P.holPush e).obj ((P.holPull p).obj X₀)
  let s : (P.holPull iW).obj ((P.holPull p).obj X₀) ≅ X₀ :=
    c₃.app X₀ ≪≫ (eqToIso (congrArg I.operations.pull hp) ≪≫ u).app X₀
  exact ⟨c₁.app D ≪≫ eqToIso (congrArg (fun f => (P.holPull f).obj D) hq) ≪≫ (c₂.app D).symm ≪≫
    (P.holPull q₀).mapIso (bc.app _ ≪≫ (P.holPush e₀).mapIso s)⟩

include I in
/-- **The sections of a box with support over `E`**: if those of `N` are a shift of a module `L`,
those of `N ⊠ B` are the shift of `L ⊠ B`. -/
theorem nonempty_supportedSections_box_iso {Z V : SmoothVariety k}
    (E : Closeds Z.obj.left.toTopCat) (N : Hol.{w} Z)
    {B : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hB : IsHolonomicDModule B)
    {L : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)} (n : ℤ)
    (e : (holSupportedSections E N).obj ≅ ((singleFunctor _ 0).obj L)⟦n⟧)
    (N' : Hol.{w} (prodVariety Z V))
    (e' : N'.obj ≅ ((externalProduct Z.obj V.obj).flip.obj B).mapDerivedCategory.obj N.obj) :
    Nonempty ((holSupportedSections
        (E.preimage (toSchemeHom (prodVarietyFst Z V)).continuous) N').obj ≅
      ((singleFunctor _ 0).obj (((externalProduct Z.obj V.obj).obj L).obj B))⟦n⟧) := by
  obtain ⟨u⟩ := I.operations.pull_id (prodVariety Z V)
  obtain ⟨c⟩ := nonempty_supportedSections_pull_holBox_iso P I hB (𝟙 (prodVariety Z V)) _
    (Category.id_comp _) E N N'
    ((holonomicComplexes _).fullyFaithfulι.preimageIso (X := N')
      (Y := ⟨_, holonomicComplexes_box hB N.property⟩) e' ≪≫
        (u.app ⟨_, holonomicComplexes_box hB N.property⟩).symm)
  obtain ⟨v⟩ := nonempty_box_shift_iso (W := (prodVariety Z V).obj) rfl B e
    (N' := (⟨_, holonomicComplexes_box hB (holSupportedSections E N).property⟩ :
      Hol.{w} (prodVariety Z V)).obj) HEq.rfl
    (K := ((externalProduct Z.obj V.obj).obj L).obj B) HEq.rfl
  exact ⟨(holonomicComplexes _).ι.mapIso (c ≪≫ u.app _) ≪≫ v⟩

include I in
/-- **Sections with support at a slice**: if an inverse image of `T` is `T₀`, that of its sections
with support is the sections of `T₀` with support on the preimage. -/
theorem nonempty_pull_supportedSections_iso_of_iso {Z Z₀ : SmoothVariety k} (i : Z₀ ⟶ Z)
    (E : Closeds Z.obj.left.toTopCat) (E₀ : Closeds Z₀.obj.left.toTopCat)
    (hE : ∀ p, p ∈ E₀ ↔ toSchemeHom i p ∈ E) {T : Hol.{w} Z} {T₀ : Hol.{w} Z₀}
    (c : (P.holPull i).obj T ≅ T₀) :
    Nonempty ((P.holPull i).obj (holSupportedSections E T) ≅ holSupportedSections E₀ T₀) := by
  obtain ⟨sp⟩ := nonempty_shriekPullback_supportedSections_iso P I i E E₀ hE T.property
  exact ⟨(holonomicComplexes _).fullyFaithfulι.preimageIso (sp ≪≫
    (derivedSupportedSections E₀ (differentialOperatorSheaf Z₀.obj)).mapIso
      ((holonomicComplexes _).ι.mapIso c))⟩

include I in
/-- **The transfer of a box is the box of the transfer** of the first factor: along a smooth `g`
and a closed immersion `γ` beside a second factor. -/
theorem nonempty_transfer_box_iso {Z X Y V : SmoothVariety k} (g : Z ⟶ Y) (γ : X ⟶ Y)
    [IsClosedImmersion (toSchemeHom γ)] [Smooth g.hom.left]
    {A : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hA : IsHolonomicDModule A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hB : IsHolonomicDModule B)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
    (eM : (pushforwardDModule γ.hom).obj A ≅ M) {X₀ : Hol.{w} (prodVariety X V)}
    (eX : X₀.obj ≅ (singleFunctor _ 0).obj (((externalProduct X.obj V.obj).obj A).obj B)) :
    Nonempty (((P.holPull (prodVarietyMap g V)).obj
        ((P.holPush (prodVarietyMap γ V)).obj X₀)).obj ≅
      ((externalProduct Z.obj V.obj).flip.obj B).mapDerivedCategory.obj
        ((shriekPullback g.hom).obj ((singleFunctor _ 0).obj M))) := by
  have : IsClosedImmersion (prodVarietyMap γ V).hom.left := isClosedImmersion_prodVarietyMap γ V
  have : Smooth (prod.map g.hom (𝟙 V.obj)).left :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_prodVarietyFst _ _ V g) ‹_›
  exact nonempty_pull_push_iso_of_single (prodVarietyMap g V).hom (prodVarietyMap γ V).hom eX
    (nonempty_box_iso_of_iso (W := (prodVariety Y V).obj) rfl eM HEq.rfl HEq.rfl
      (nonempty_externalProduct_pushforward_iso I γ (Y := V) hA hB))
    (nonempty_pull_single_iso_of_heq (W := Z.obj ⨯ V.obj) (W' := (prodVariety Z V).obj)
      (W₁ := Y.obj ⨯ V.obj) (W₁' := (prodVariety Y V).obj) rfl rfl HEq.rfl HEq.rfl HEq.rfl
      (nonempty_shriekPullback_box_iso B g.hom M))

include I in
/-- **The sections with support of a transfer of a box** along a smooth map and a closed immersion
beside a second factor are the box of those of the transfer of the first factor. -/
theorem nonempty_supportedSections_transfer_box_iso {Z X Y V : SmoothVariety k} (g : Z ⟶ Y)
    (γ : X ⟶ Y) [IsClosedImmersion (toSchemeHom γ)] [Smooth g.hom.left]
    {A : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hA : IsHolonomicDModule A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hB : IsHolonomicDModule B)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hM : IsHolonomicDModule M)
    (eM : (pushforwardDModule γ.hom).obj A ≅ M) {X₀ : Hol.{w} (prodVariety X V)}
    (eX : X₀.obj ≅ (singleFunctor _ 0).obj (((externalProduct X.obj V.obj).obj A).obj B))
    (E : Closeds Z.obj.left.toTopCat)
    {L : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)} (n : ℤ)
    (σ : (derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
      ((shriekPullback g.hom).obj ((singleFunctor _ 0).obj M)) ≅
        ((singleFunctor _ 0).obj L)⟦n⟧) :
    Nonempty ((holSupportedSections (E.preimage (toSchemeHom (prodVarietyFst Z V)).continuous)
        ((P.holPull (prodVarietyMap g V)).obj ((P.holPush (prodVarietyMap γ V)).obj X₀))).obj ≅
      ((singleFunctor _ 0).obj (((externalProduct Z.obj V.obj).obj L).obj B))⟦n⟧) := by
  obtain ⟨e'⟩ := nonempty_transfer_box_iso I (P := P) g γ hA hB eM eX
  exact nonempty_supportedSections_box_iso I E
    ((P.holPull g).obj ⟨_, holonomicComplexes_single _ hM⟩)
    hB n σ _ e'

include I in
/-- **A shift of the module moves to the direct image** of the sections with support of its
transfer. -/
theorem nonempty_push_sections_shift_iso {G X Y S T : SmoothVariety k}
    {q : prodVariety G S ⟶ prodVariety Y S} {e : prodVariety X S ⟶ prodVariety Y S}
    [IsClosedImmersion (toSchemeHom e)] (E : Closeds (prodVariety G S).obj.left.toTopCat)
    (X₀ : Hol.{w} X) (π : prodVariety G S ⟶ T) (j m n : ℤ) (h : j + m = n) :
    Nonempty (((P.holPush π).obj
        (holSupportedSections E (familyTransfer P (q := q) (e := e) X₀)))⟦n⟧ ≅
      ((P.holPush π).obj
        (holSupportedSections E (familyTransfer P (q := q) (e := e) (X₀⟦j⟧))))⟦m⟧) := by
  have t : familyTransfer P (q := q) (e := e) (X₀⟦j⟧) ≅
      (familyTransfer P (q := q) (e := e) X₀)⟦j⟧ :=
    (P.holPull q).mapIso ((P.holPush e).mapIso
        (((P.holPull (prodVarietyFst X S)).commShiftIso j).app X₀) ≪≫
      ((P.holPush e).commShiftIso j).app _) ≪≫ ((P.holPull q).commShiftIso j).app _
  obtain ⟨e₁⟩ := nonempty_shift_supportedSections_iso P I E _ _ j t
  exact ⟨(shiftFunctorAdd' _ j m n h).app _ ≪≫
    (shiftFunctor _ m).mapIso (((P.holPush π).commShiftIso j).app _).symm ≪≫
      (shiftFunctor _ m).mapIso ((P.holPush π).mapIso e₁.symm)⟩

omit [IsAlgClosed k] in
/-- Equal inverse images of a complex give equal inverse images of its shifts. -/
theorem nonempty_pull_shift_iso {A B : SmoothVariety k} {f g : A ⟶ B} {M : Hol.{w} B}
    (h : Nonempty ((P.holPull f).obj M ≅ (P.holPull g).obj M)) (j : ℤ) :
    Nonempty ((P.holPull f).obj (M⟦j⟧) ≅ (P.holPull g).obj (M⟦j⟧)) :=
  h.map fun e => ((P.holPull f).commShiftIso j).app M ≪≫ (shiftFunctor _ j).mapIso e ≪≫
    (((P.holPull g).commShiftIso j).app M).symm

omit [IsAlgClosed k] [CharZero k] in
/-- Sections with support of inverse images along equal maps, at equal modules, are equal. -/
theorem sectionsPullback_heq {X X' Y Y' : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth X'.hom] [Smooth Y.hom] [Smooth Y'.hom] [QuasiCompact X.hom] [QuasiCompact X'.hom]
    (hX : X = X') (hY : Y = Y') {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (hf : HEq f f') {E : Closeds X.left.toTopCat} {E' : Closeds X'.left.toTopCat}
    (hE : HEq E E') {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf Y')} (hM : HEq M M') :
    HEq ((derivedSupportedSections E (differentialOperatorSheaf _)).obj
        ((shriekPullback f).obj ((singleFunctor _ 0).obj M)))
      ((derivedSupportedSections E' (differentialOperatorSheaf _)).obj
        ((shriekPullback f').obj ((singleFunctor _ 0).obj M'))) := by
  subst hX hY
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hE
  obtain rfl := eq_of_heq hM
  exact HEq.rfl

omit [IsAlgClosed k] [CharZero k] in
/-- Shifts of equal modules in degree zero are equal. -/
theorem singleShift_heq {X X' : Over (Spec (CommRingCat.of k))} (hX : X = X')
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf X')} (hM : HEq M M') (n : ℤ) :
    HEq (((singleFunctor _ 0).obj M)⟦n⟧) (((singleFunctor _ 0).obj M')⟦n⟧) := by
  subst hX
  obtain rfl := eq_of_heq hM
  exact HEq.rfl

omit [IsAlgClosed k] [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Exterior products of equal modules are equal. -/
theorem externalProduct_heq {X X' V V' : Over (Spec (CommRingCat.of k))} (hX : X = X') (hV : V = V')
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf X')} (hM : HEq M M')
    {N : SheafOfModules.{u} (differentialOperatorSheaf V)}
    {N' : SheafOfModules.{u} (differentialOperatorSheaf V')} (hN : HEq N N') :
    HEq (((externalProduct X V).obj M).obj N) (((externalProduct X' V').obj M').obj N') := by
  subst hX hV
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hN
  exact HEq.rfl

omit [IsAlgClosed k] [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A property of maps to `T` with a module on their source holds of equal data. -/
theorem holds_of_heq {T S S' : SmoothVariety k} (h : S = S') {π : S ⟶ T} {π' : S' ⟶ T}
    (hπ : HEq π π') {E : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
    {E' : SheafOfModules.{u} (differentialOperatorSheaf S'.obj)} (hE : HEq E E')
    (Q : ∀ {S₁ : SmoothVariety k}, (S₁ ⟶ T) →
      SheafOfModules.{u} (differentialOperatorSheaf S₁.obj) → Prop) (hQ : Q π E) : Q π' E' := by
  subst h
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hE
  exact hQ

/-- Sections with support on `E` map to an equal complex, invertibly at the points of `E`. -/
theorem exists_sectionsι_congr {Z : SmoothVariety k} (E : Closeds Z.obj.left.toTopCat)
    {A T T' : Hol.{w} Z} (hA : A = holSupportedSections E T) (h : T = T') (D : Z.obj.left.Opens)
    (hD : ∀ q, q ∉ D → q ∈ E) :
    ∃ α : A ⟶ T', ∀ x : point (k := k) ⟶ Z, pointImage x ∉ D → IsIso ((P.holPull x).map α) := by
  subst hA h
  exact ⟨holSupportedSectionsι E T,
    fun x hx => isIso_holPull_map_supportedSectionsι P E T x (hD _ hx)⟩

omit [IsAlgClosed k] in
/-- The transfer along a family as a composite. -/
theorem familyTransfer_eq {G Y X S : SmoothVariety k} {q : prodVariety G S ⟶ prodVariety Y S}
    {e : prodVariety X S ⟶ prodVariety Y S} (M : Hol.{w} X) :
    familyTransfer P (q := q) (e := e) M =
      (P.holPull q).obj ((P.holPush e).obj ((P.holPull (prodVarietyFst X S)).obj M)) :=
  rfl

omit [IsAlgClosed k] in
/-- A map to a transfer is one to the transfer along equal maps. -/
theorem exists_hom_transfer_congr {Z Z' Y Y' W W' V : SmoothVariety k} {q : Z ⟶ Y} {q' : Z' ⟶ Y'}
    {e : W ⟶ Y} {e' : W' ⟶ Y'} {p : W ⟶ V} {p' : W' ⟶ V} {A : Hol.{w} Z} {A' : Hol.{w} Z'}
    {M : Hol.{w} V} {D : Z.obj.left.Opens} {D' : Z'.obj.left.Opens}
    (h : ∃ α : A ⟶ (P.holPull q).obj ((P.holPush e).obj ((P.holPull p).obj M)),
      ∀ x : point (k := k) ⟶ Z, pointImage x ∉ D → IsIso ((P.holPull x).map α))
    (hZ : Z = Z') (hY : Y = Y') (hW : W = W') (hq : HEq q q') (he : HEq e e') (hp : HEq p p')
    (hA : HEq A A') (hD : HEq D D') :
    ∃ α : A' ⟶ (P.holPull q').obj ((P.holPush e').obj ((P.holPull p').obj M)),
      ∀ x : point (k := k) ⟶ Z', pointImage x ∉ D' → IsIso ((P.holPull x).map α) := by
  subst hZ hY hW
  cases hq
  cases he
  cases hp
  cases hA
  cases hD
  exact h

/-- The lowest part of a family over a product, the product in any spelling. -/
theorem exists_lowest_of_eq {T T' S : SmoothVariety k} (hT : T = T') {K : Hol.{w} (prodVariety T S)}
    {K' : Hol.{w} (prodVariety T' S)} (hK : HEq K K')
    (h : ∃ (L G : Hol.{w} (prodVariety T S)) (b : L ⟶ K) (b' : K ⟶ G) (d : G ⟶ L⟦(1 : ℤ)⟧),
      Triangle.mk b b' d ∈ distTriang _ ∧ K.obj.IsGE 0 ∧ L.obj.IsLE 0 ∧ L.obj.IsGE 0 ∧
        G.obj.IsGE 1 ∧ constantObjects I.operations S ((P.holPush (prodVarietySnd _ _)).obj L) ∧
        ∀ p : point ⟶ S, ((P.holPull (pointSlice _ p)).obj L).obj.IsLE 1 ∧
          ((P.holPull (pointSlice _ p)).obj L).obj.IsGE 1 ∧
            ((P.holPull (pointSlice _ p)).obj G).obj.IsGE 2) :
    ∃ (L G : Hol.{w} (prodVariety T' S)) (b : L ⟶ K') (b' : K' ⟶ G) (d : G ⟶ L⟦(1 : ℤ)⟧),
      Triangle.mk b b' d ∈ distTriang _ ∧ L.obj.IsLE 0 ∧ G.obj.IsGE 1 ∧
        constantObjects I.operations S ((P.holPush (prodVarietySnd _ _)).obj L) ∧
        ∀ p : point ⟶ S, ((P.holPull (pointSlice _ p)).obj L).obj.IsLE 1 ∧
          ((P.holPull (pointSlice _ p)).obj L).obj.IsGE 1 ∧
            ((P.holPull (pointSlice _ p)).obj G).obj.IsGE 2 := by
  subst hT
  cases hK
  obtain ⟨L, G, b, b', d, hd, -, hle, -, hge, hc, hp⟩ := h
  exact ⟨L, G, b, b', d, hd, hle, hge, hc, hp⟩

omit [IsAlgClosed k] in
/-- Shifted direct images along equal maps of equal complexes. -/
theorem nonempty_iso_push_of_heq {O O' T T' : SmoothVariety k} (hO : O = O') (h : T = T')
    {π : O ⟶ T} {π' : O' ⟶ T'} (hπ : HEq π π') {A : Hol.{w} O} {A' : Hol.{w} O'} (hA : HEq A A')
    {n : ℤ} {K : Hol.{w} T} {K' : Hol.{w} T'} (hK : HEq K K')
    (e : K' ≅ ((P.holPush π').obj A')⟦n⟧) : Nonempty (K ≅ ((P.holPush π).obj A)⟦n⟧) := by
  subst hO h
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hK
  exact ⟨e⟩

omit [IsAlgClosed k] in
/-- An isomorphism of shifted direct images, at equal data. -/
theorem nonempty_shift_push_iso_of_heq {O O' T : SmoothVariety k} (h : O = O') {π : O ⟶ T}
    {π' : O' ⟶ T}
    (hπ : HEq π π') {A B : Hol.{w} O} {A' B' : Hol.{w} O'} (hA : HEq A A') (hB : HEq B B')
    {j m : ℤ} (e : ((P.holPush π).obj A)⟦j⟧ ≅ ((P.holPush π).obj B)⟦m⟧) :
    Nonempty (((P.holPush π').obj A')⟦j⟧ ≅ ((P.holPush π').obj B')⟦m⟧) := by
  subst h
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hB
  exact ⟨e⟩

omit [IsAlgClosed k] in
/-- Sections with support of equal data are equal. -/
theorem supportedSections_heq {Z Z' : SmoothVariety k} (h : Z = Z')
    {E : Closeds Z.obj.left.toTopCat} {E' : Closeds Z'.obj.left.toTopCat} (hE : HEq E E')
    {T : Hol.{w} Z} {T' : Hol.{w} Z'} (hT : HEq T T') :
    HEq (holSupportedSections E T) (holSupportedSections E' T') := by
  subst h
  obtain rfl := eq_of_heq hE
  obtain rfl := eq_of_heq hT
  exact HEq.rfl

end General

section Satake

attribute [local instance] smooth_line smooth_coordinates smooth_ambientPair smooth_graphAmbient
  smooth_prod smooth_baseOver MatrixRealisation.smooth_latticeAmbient standardDModuleDerived

/-- The map `e` of the family as a map of schemes. -/
private theorem familyEMap_hom {k R H : Type u} [Field k] [CommRing R] [Algebra k R]
    [Algebra.Smooth k R] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {N a b : ℕ}
    {f : R[X]} (hf : f.Monic) (hfa : f.natDegree = a) (hb : N + a = b) (h : R[X]) (hh : h.Monic)
    (hhN : h.natDegree = N) : (familyEMap ρ hf hfa hb h hh hhN).hom =
      familyInclusionProd ρ hb h f hh hhN hf hfa :=
  rfl

/-- The slice at the origin is cartesian over that of the target. -/
private theorem isPullback_originSlice {k : Type u} [Field k] {A B : SmoothVariety k}
    (e : prodVariety A (parameterVariety k k[X]) ⟶ prodVariety B (parameterVariety k k[X]))
    (he : e ≫ prodVarietySnd _ _ = prodVarietySnd _ _) (e₀ : A ⟶ B)
    (h : originSlice A ≫ e = e₀ ≫ originSlice B) :
    IsPullback (toSchemeHom (originSlice A)) (toSchemeHom e₀) (toSchemeHom e)
      (toSchemeHom (originSlice B)) :=
  isPullback_rationalSlice (Polynomial.aeval (R := k) (0 : k)) e.hom (congrArg (·.hom) he) e₀.hom
    (congrArg (·.hom) h)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (B : BorelTorus k H Λ)
  (ρ : MatrixRealisation k H) {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P)
  (N a : ℕ)

/-- The graphs of the torsor of the family over the line, beside a second lattice. -/
abbrev torsorPairs : Closeds (familyGraphs (R := k[X]) ρ a (N + a)).obj.left.toTopCat :=
  (familyTorsor ρ a (N + a) N (X : k[X])).preimage
    (toSchemeHom (parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a)
      (parameterVariety k k[X]))).continuous

/-- The sections with support on the torsor of the transfer of a complex on pairs to the family
of pairs over the line. -/
abbrev pairSections (X₀ : Hol.{u + 1} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))) :
    Hol.{u + 1} (familyGraphs (R := k[X]) ρ a (N + a)) :=
  holSupportedSections (torsorPairs ρ N a) (familyTransfer P
    (q := familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
      (natDegree_rootPolynomial _ _))
    (e := familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
      (rfl : N + a = N + a) (X ^ N) (monic_X_pow N) (natDegree_X_pow N)) X₀)

variable {A₀ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  {B₀ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + a) k))}

include hG B in
/-- **The sections with support on the locus of graphs** of a module of the added level are its
lift in degree `-d`. -/
theorem nonempty_graphSections_iso {b : ℕ} (hb : N + a = b)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : IsHolonomicDModule M) (hV : VanishesOffLevel ρ B N b M) :
    Nonempty ((derivedSupportedSections (graphLocus ρ a b) (differentialOperatorSheaf _)).obj
        ((shriekPullback (graphLattice ρ a b)).obj ((singleFunctor _ 0).obj M)) ≅
      ((singleFunctor _ 0).obj ((graphLift ρ a b).obj M))⟦(jetsDimension k H (2 * a) : ℤ)⟧) := by
  let K := (derivedSupportedSections (graphLocus ρ a b) (differentialOperatorSheaf _)).obj
    ((shriekPullback (graphLattice ρ a b)).obj ((singleFunctor _ 0).obj M))
  let d : ℤ := jetsDimension k H (2 * a)
  have hz := fun m (hm : m ≠ -d) =>
    isZero_homology_graphSections_windowLevelHom.{u + 1} hG B ρ hb hM hV hm
  have : K.IsGE (-d) := (isGE_iff _ _).2 fun m hm => hz m hm.ne
  have : K.IsLE (-d) := (isLE_iff _ _).2 fun m hm => hz m hm.ne'
  obtain ⟨Y, ⟨y⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE K (-d)
  let y' : (graphLift ρ a b).obj M ≅ Y := (homologyFunctor _ (-d)).mapIso y ≪≫
    (singleFunctorCompHomologyFunctorIso _ (-d)).app Y
  exact ⟨y ≪≫ (singleFunctor _ (-d)).mapIso y'.symm ≪≫
    (((singleFunctors _).shiftIso d (-d) 0 (add_neg_cancel d)).app _).symm⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
include I in
/-- **The transfer to the family over the line at the origin** is the transfer along the map of
graphs and the inclusion of windows, beside the second lattice. -/
theorem nonempty_pull_originSlice_transfer_iso
    (X₀ : Hol.{u + 1} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))) :
    Nonempty ((P.holPull (originSlice _)).obj (familyTransfer P
        (q := familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
          (natDegree_rootPolynomial _ _))
        (e := familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
          (rfl : N + a = N + a) (X ^ N) (monic_X_pow N) (natDegree_X_pow N)) X₀) ≅
      (P.holPull (prodVarietyMap (ObjectProperty.homMk (graphLattice ρ a (N + a)) :
          graphVariety ρ a (N + a) ⟶ ambientVariety ρ (N + a)) (ambientVariety ρ a))).obj
        ((P.holPush (prodVarietyMap (ObjectProperty.homMk (windowLevelHom ρ N a) :
          ambientVariety ρ N ⟶ ambientVariety ρ (N + a)) (ambientVariety ρ a))).obj X₀)) := by
  have ef : (rootPolynomial (X : k[X]) a).map
      (Polynomial.aeval (R := k) (0 : k)).toRingHom = X ^ a := by
    simp [rootPolynomial]
  have eh : (X ^ N : (k[X])[X]).map (Polynomial.aeval (R := k) (0 : k)).toRingHom = X ^ N := by
    simp
  exact nonempty_holPull_slice_transfer_iso I (originSlice _) (originSlice _) (originSlice _)
    (familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
      (natDegree_rootPolynomial _ _))
    (prodVarietyMap (ObjectProperty.homMk (graphLattice ρ a (N + a)) :
      graphVariety ρ a (N + a) ⟶ ambientVariety ρ (N + a)) (ambientVariety ρ a))
    (comp_eq_comp_of_heq
      (rationalSlice_familyQ ρ (Polynomial.aeval (R := k) (0 : k))
          (monic_rootPolynomial (X : k[X]) a)
        (natDegree_rootPolynomial _ _) ef) rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl)
    (familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
      (rfl : N + a = N + a) (X ^ N) (monic_X_pow N) (natDegree_X_pow N))
    (prodVarietyMap (ObjectProperty.homMk (windowLevelHom ρ N a) :
      ambientVariety ρ N ⟶ ambientVariety ρ (N + a)) (ambientVariety ρ a))
    (isPullback_originSlice _ (ObjectProperty.hom_ext _ (prod.lift_snd _ _)) _
      (comp_eq_comp_of_heq
        (rationalSlice_familyInclusionProd ρ (Polynomial.aeval (R := k) (0 : k)) (monic_X_pow N)
          (natDegree_X_pow N) (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
          eh ef) rfl rfl rfl rfl HEq.rfl (heq_of_eq (familyEMap_hom ρ _ _ _ _ _ _)) HEq.rfl
              HEq.rfl))
    (prodVarietyFst _ (parameterVariety k k[X])) (originSlice_fst _) X₀

include hG B in
/-- The origin of the torsor of the family, beside a second lattice, is the locus of graphs. -/
theorem mem_graphLocus_iff_originSlice_mem_torsorPairs
    (p : (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a)).obj.left) :
    p ∈ (graphLocus ρ a (N + a)).preimage (toSchemeHom
        (prodVarietyFst (graphVariety ρ a (N + a)) (ambientVariety ρ a))).continuous ↔
      toSchemeHom (originSlice _) p ∈ torsorPairs ρ N a := by
  refine (mem_graphLocus_iff_rationalSlice_mem_familyTorsor ρ hG B rfl (Polynomial.aeval_X 0)
    (lineTorsor_inter_closedPoints hG B ρ) _).trans ?_
  refine Iff.of_eq (congrArg (· ∈ familyTorsor ρ a (N + a) N (X : k[X])) ?_)
  let Z := graphVariety ρ a (N + a)
  let V := ambientVariety ρ a
  have h : originSlice (prodVariety Z V) ≫ parameterFst Z V (parameterVariety k k[X]) =
      prodVarietyFst Z V ≫ originSlice Z := by
    refine ObjectProperty.hom_ext _ ?_
    change rationalSlice (Polynomial.aeval (R := k) (0 : k)) (Z.obj ⨯ V.obj) ≫
      prod.map prod.fst (𝟙 _) = prod.fst ≫ rationalSlice (Polynomial.aeval (R := k) (0 : k)) Z.obj
    rw [rationalSlice, prod.lift_map, Category.id_comp, Category.comp_id, rationalSlice,
      prod.comp_lift, Category.comp_id, ← Category.assoc, comp_toBaseOver]
  exact (congrArg (fun f => toSchemeHom f p) h).symm

include hG B I in
/-- **The fibre at the origin** of the sections with support on the torsor of the transfer of
`A ⊠ B` is `L ⊠ B` in degree `-d`, for `L` the lift of the direct image `M` of `A`. -/
theorem nonempty_pull_originSlice_pairSections_iso (hA : IsHolonomicDModule A₀)
    (hB : IsHolonomicDModule B₀)
    (eM : (pushforwardDModule (windowLevelHom ρ N a)).obj A₀ ≅ M) (hM : IsHolonomicDModule M)
    (hV : VanishesOffLevel ρ B N (N + a) M)
    {X₀ : Hol.{u + 1} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}
    (eX : X₀.obj ≅ (singleFunctor _ 0).obj
      (((externalProduct (ambientVariety ρ N).obj (ambientVariety ρ a).obj).obj A₀).obj B₀))
    (E : Hol.{u + 1} (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a)))
    (eE : E.obj ≅ (singleFunctor _ 0).obj (((externalProduct (graphVariety ρ a (N + a)).obj
      (ambientVariety ρ a).obj).obj ((graphLift ρ a (N + a)).obj M)).obj B₀)) :
    Nonempty ((P.holPull (originSlice _)).obj (pairSections ρ N a (P := P) X₀) ≅
      E⟦(jetsDimension k H (2 * a) : ℤ)⟧) := by
  obtain ⟨c⟩ := nonempty_pull_originSlice_transfer_iso ρ I N a (P := P) X₀
  have : IsClosedImmersion (toSchemeHom
      (ObjectProperty.homMk (windowLevelHom ρ N a) :
        ambientVariety ρ N ⟶ ambientVariety ρ (N + a))) := isClosedImmersion_windowLevelHom ρ N a
  have : Smooth (ObjectProperty.homMk (graphLattice ρ a (N + a)) :
      graphVariety ρ a (N + a) ⟶ ambientVariety ρ (N + a)).hom.left :=
    smooth_graphLattice ρ a (N + a)
  obtain ⟨σ⟩ := nonempty_graphSections_iso hG B ρ N a rfl hM hV
  have h₁ := sectionsPullback_heq (X := (graphVariety ρ a (N + a)).obj)
    (X' := graphAmbient ρ a (N + a))
    (Y := (ambientVariety ρ (N + a)).obj) (Y' := ρ.latticeAmbient (N + a) k) rfl rfl
    (f := (ObjectProperty.homMk (graphLattice ρ a (N + a)) :
      graphVariety ρ a (N + a) ⟶ ambientVariety ρ (N + a)).hom) (f' := graphLattice ρ a (N + a))
    HEq.rfl (E := graphLocus ρ a (N + a)) (E' := graphLocus ρ a (N + a)) HEq.rfl
    (M := M) (M' := M) HEq.rfl
  have h₂ := singleShift_heq (X := graphAmbient ρ a (N + a)) (X' := (graphVariety ρ a (N + a)).obj)
    rfl (M := (graphLift ρ a (N + a)).obj M) (M' := (graphLift ρ a (N + a)).obj M) HEq.rfl
    (jetsDimension k H (2 * a) : ℤ)
  obtain ⟨β⟩ := nonempty_supportedSections_transfer_box_iso I (P := P)
    (ObjectProperty.homMk (graphLattice ρ a (N + a)) :
      graphVariety ρ a (N + a) ⟶ ambientVariety ρ (N + a))
    (ObjectProperty.homMk (windowLevelHom ρ N a) : ambientVariety ρ N ⟶ ambientVariety ρ (N + a))
    hA hB hM eM eX (graphLocus ρ a (N + a)) (jetsDimension k H (2 * a) : ℤ)
    (eqToIso (eq_of_heq h₁) ≪≫ σ ≪≫ eqToIso (eq_of_heq h₂))
  exact nonempty_pull_iso_shift (nonempty_pull_supportedSections_iso_of_iso I
    (originSlice (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a)))
    (torsorPairs ρ N a) _
    (mem_graphLocus_iff_originSlice_mem_torsorPairs hG B ρ N a) c)
    (A' := pairSections ρ N a (P := P) X₀) rfl β eE

include hG B in
/-- **The twisted product has the charts of the exterior product**, whatever the order of the
levels in its window. -/
theorem hasPairCharts_windowProduct [Algebra.Smooth k (JetAlgebra k H (2 * a))] {b : ℕ}
    (hb : N + a = b) {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : ρ.IsSatakeModule B b M) (hV : VanishesOffLevel ρ B N b M)
    (hB : ρ.IsSatakeModule B a B₀) :
    HasPairCharts ρ B (pairVarietyHom ρ a b : graphPairs ρ a b ⟶ ambientPair ρ b b)
      ⟨affineJetScheme k H (2 * a), smoothSeparated_baseOver (JetAlgebra k H (2 * a))⟩
      (jetsDimension k H (2 * a)) a
      (((externalProduct _ _).obj ((graphLift ρ a b).obj M)).obj B₀) := by
  obtain rfl : b = a + N := hb.symm.trans (Nat.add_comm N a)
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  have := hG.1
  obtain ⟨S, hS⟩ := hM.2.1
  obtain ⟨S', hS'⟩ := hB.2.1
  have hcl : ∀ (n : ℕ) (T : Finset (Λ →+ ℤ)), IsClosed (⋃ l ∈ T, ρ.schubertVariety B n l) :=
    fun n T => T.finite_toSet.isClosed_biUnion fun l _ => isClosed_closure
  exact ⟨_, isHolonomicDModule_externalProduct (ambientPair ρ (a + N) a).property.1 hM.1 hB.1,
    isInvariantAlong_jets_externalProduct ρ B hM hB,
    ⟨S, S', fun V hV => isZeroOn_externalProduct (hcl (a + N) S) (hcl a S') hS hS' V hV⟩,
    hasTwistedCharts_externalProduct ρ hG B I hM.1 hV.isZeroOn_boundedPoints_compl hB.1 hB.2.2⟩

variable [Algebra.Smooth k (JetAlgebra k H (2 * a))]

variable {X₀ : Hol.{u + 1} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}
  (hX : I.operations.vanishesOn (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
    (toSchemeHom (prodVarietyFst (ambientVariety ρ N) (ambientVariety ρ a)) ⁻¹ᵁ loopFreeOpen ρ N)
    X₀)
  (hjet : Nonempty ((P.holPull (ObjectProperty.homMk
      (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj X₀ ≅
    (P.holPull (ObjectProperty.homMk (prod.map (𝟙 (ambientVariety ρ N).obj)
      (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj X₀))

omit [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
variable (X₀) in
include I in
/-- The sections on the torsor vanish off it. -/
theorem vanishesOn_pairSections :
    I.operations.vanishesOn (familyGraphs (R := k[X]) ρ a (N + a))
      (toSchemeHom (parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a)
        (parameterVariety k k[X])) ⁻¹ᵁ torsorFreeOpen ρ N a)
      (pairSections ρ N a (P := P) X₀) :=
  vanishesOn_holSupportedSections P I (torsorPairs ρ N a) _ rfl _

omit [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
variable (X₀) in
/-- At the points of the torsor the sections with support are the transfer. -/
theorem isIso_pull_pairSectionsι (x : point (k := k) ⟶ familyGraphs (R := k[X]) ρ a (N + a))
    (hx : pointImage x ∉ toSchemeHom (parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a)
      (parameterVariety k k[X])) ⁻¹ᵁ torsorFreeOpen ρ N a) :
    IsIso ((P.holPull x).map (holSupportedSectionsι (torsorPairs ρ N a) (familyTransfer P
      (q := familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
        (natDegree_rootPolynomial _ _))
      (e := familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
        (rfl : N + a = N + a) (X ^ N) (monic_X_pow N) (natDegree_X_pow N)) X₀))) :=
  isIso_holPull_map_supportedSectionsι P (torsorPairs ρ N a) _ x (not_not.1 hx)

omit [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
variable (X₀) in
/-- The sections on the torsor map to the transfer, invertibly at the points of the torsor. -/
theorem exists_pairSectionsHom :
    ∃ α : pairSections ρ N a (P := P) X₀ ⟶
        (P.holPull (familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a)
          (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _))).obj
        ((P.holPush (familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
          (rfl : N + a = N + a) (X ^ N) (monic_X_pow N) (natDegree_X_pow N))).obj
            ((P.holPull (prodVarietyFst _ _)).obj X₀)),
      ∀ x : point (k := k) ⟶ familyGraphs (R := k[X]) ρ a (N + a),
        pointImage x ∉ toSchemeHom (parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a)
          (parameterVariety k k[X])) ⁻¹ᵁ torsorFreeOpen ρ N a →
        IsIso ((P.holPull x).map α) := by
  exact exists_hom_transfer_congr (exists_sectionsι_congr (P := P)
    (Z := prodVariety (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a))
      (parameterVariety k k[X])) (torsorPairs ρ N a)
    (A := pairSections ρ N a (P := P) X₀) rfl (familyTransfer_eq X₀) _ fun q hq => not_not.1 hq)
    rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

include hG B I hX hjet in
/-- **Products with the line near every point** of the direct image to pairs. -/
theorem exists_local_product_pairSections
    (t : point ⟶ prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X])) :
    ∃ W : (prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X])).obj.left.Opens,
      pointImage t ∈ W ∧
      (IsZero ((P.holPull (openInclusion _ W)).obj
          (linePairs ρ N a (P := P) (A := pairSections ρ N a (P := P) X₀))) ∨
        ∃ (T₁ V₁ : SmoothVariety k) (ι : T₁ ⟶ restrictOpen _ W) (f : T₁ ⟶ V₁)
          (K₁ : Hol.{u + 1} V₁), IsClosedImmersion (toSchemeHom ι) ∧
          IsPullback (toSchemeHom f)
            (toSchemeHom (ι ≫ openInclusion _ W ≫ prodVarietySnd _ _))
            (toSchemeHom (toPoint V₁)) (toSchemeHom (toPoint (parameterVariety k k[X]))) ∧
          Nonempty ((P.holPull (openInclusion _ W)).obj
              (linePairs ρ N a (P := P) (A := pairSections ρ N a (P := P) X₀)) ≅
            (P.holPush ι).obj ((P.holPull f).obj K₁))) := by
  let F := fun j => (FDComod.exists_weightFrame B.torus (ρ.isComatrix j)).some
  obtain ⟨κ, _, U, Ch, hcover, hCh⟩ := exists_torsorPairCharts hG ρ F a
    (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _) P I hjet
  exact exists_local_product_of_familyCharts (π := linePairMap ρ N a)
    (base := prodVarietySnd _ _) (c := rootInclusionMap ρ a (monic_rootPolynomial (X : k[X]) a)
      (natDegree_rootPolynomial _ _))
    (l := prodVarietyFst _ _)
    (p := parameterFst (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))
      (parameterVariety k k[X]))
    P I hX (A := pairSections ρ N a (P := P) X₀) _ (vanishesOn_pairSections ρ I N a X₀)
    (isIso_pull_pairSectionsι ρ N a X₀) (loopFreeOpen ρ N)
    (fun o ho => mem_parameterFst_torsorFreeOpen_of_mem_familyOpen hG ρ F a
      (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) ho)
    U hcover Ch (fun i => (hCh i).2) (fun i => (hCh i).1) _ _ (Iso.refl _) t

set_option maxHeartbeats 1000000 in
include hG B I hX hjet in
/-- **The lowest part** of the direct image to pairs, for a complex on pairs in degrees at least
one. -/
theorem exists_lowest_pairSections (hge : X₀.obj.IsGE 1)
    {K : Hol.{u + 1} (prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X]))}
    (eK : K ≅ ((P.holPush (linePairMap ρ N a)).obj
      (pairSections ρ N a (P := P) X₀))⟦-(2 * jetsDimension k H (2 * a) : ℤ)⟧) :
    ∃ (L₂ G₂ : Hol.{u + 1}
        (prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X])))
      (u : L₂ ⟶ K) (v : K ⟶ G₂) (t : G₂ ⟶ L₂⟦(1 : ℤ)⟧),
      Triangle.mk u v t ∈ distTriang _ ∧ L₂.obj.IsLE 0 ∧ G₂.obj.IsGE 1 ∧
        constantObjects I.operations (parameterVariety k k[X])
          ((P.holPush (prodVarietySnd _ _)).obj L₂) ∧
        ∀ p : point ⟶ parameterVariety k k[X],
          ((P.holPull (pointSlice _ p)).obj L₂).obj.IsLE 1 ∧
            ((P.holPull (pointSlice _ p)).obj L₂).obj.IsGE 1 ∧
              ((P.holPull (pointSlice _ p)).obj G₂).obj.IsGE 2 := by
  obtain ⟨eK'⟩ := nonempty_iso_push_of_heq (P := P)
    (T := familySources (R := k[X]) ρ (N + a) (N + a))
    (T' := prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X])) rfl rfl
    (π := familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) (monic_rootPolynomial _ _)
      (natDegree_rootPolynomial _ _)) (π' := linePairMap ρ N a) HEq.rfl
    (A := pairSections ρ N a (P := P) X₀) (A' := pairSections ρ N a (P := P) X₀) HEq.rfl
    (K := K) (K' := K) HEq.rfl eK
  refine Exists.elim ?_ fun α hα => exists_lowest_of_eq I
    (T := prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a)))
    (T' := ambientPair ρ (N + a) (N + a)) rfl (K' := K) HEq.rfl
    (exists_lowest_torsorPairs
      (N := N) hG ρ (fun j => (FDComod.exists_weightFrame B.torus (ρ.isComatrix j)).some) a
      (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) P I (M := X₀) hX 1 hge hjet
      (A := pairSections ρ N a (P := P) X₀) α (vanishesOn_pairSections ρ I N a X₀)
      hα (-(2 * jetsDimension k H (2 * a) : ℤ)) (by omega) (K := K) eK')
  exact exists_hom_transfer_congr (exists_pairSectionsHom ρ N a (P := P) X₀) rfl rfl rfl HEq.rfl
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl

variable {R' : Type u} [CommRing R'] [Algebra k R']
  [Algebra k[X] R'] [IsScalarTower k k[X] R'] [IsLocalization.Away (X : k[X]) R']
  [Algebra.Smooth k R'] [Nontrivial R'] (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X))
  {r q : R'[X]} (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q)
  {A A' : ρ.SatakeCategory B} (hA : HasSatakeLevel ρ B A N) (hA' : HasSatakeLevel ρ B A' a)

include hG in
/-- A module with the charts of pairs as a holonomic complex, with the bounds and the costalks of
its direct image. -/
private theorem exists_hol_of_hasPairCharts {M M' n d : ℕ} {S J : SmoothVariety k}
    [SmoothOfRelativeDimension d J.obj.hom] {π : S ⟶ ambientPair ρ M M'}
    {E₀ : SheafOfModules.{u} (differentialOperatorSheaf S.obj)} (hE₀ : IsHolonomicDModule E₀)
    (hc : HasPairCharts ρ B π J d n E₀) :
    ∃ (E : Hol.{u + 1} S) (_ : E.obj ≅ (singleFunctor _ 0).obj E₀)
      (T : Finset ((Λ →+ ℤ) × (Λ →+ ℤ))), ((P.holPush π).obj E).obj.IsGE (-(d : ℤ)) ∧
        (∀ p ∈ T, B.IsDominant p.1 ∧ B.IsDominant p.2) ∧
        ∀ i : ℤ, HasPairCostalks ρ B P T (pushHomology (P := P) π E i) ∧
          HasPairCostalks ρ B P T ((P.holDual _).obj (op (pushHomology (P := P) π E i))) := by
  have hE := (bounds_of_hasPairCharts (P := P) ρ B hG hE₀ hc).1
  obtain ⟨E₀', hE₀', hinv, ⟨T, T', hsupp⟩, hch⟩ := hc
  obtain ⟨S₀, hS, hprof⟩ := exists_hasPairCostalks_pushHomology (P := P) ρ hG B hE₀' hinv T T'
    hsupp hch hE₀
  exact ⟨⟨_, holonomicComplexes_single _ hE₀⟩, Iso.refl _, S₀, hE, hS, hprof⟩

set_option maxHeartbeats 800000 in
include hG I hA hA' in
/-- **The fibre at the origin of two objects of the Satake category**: it is in degrees at least
`-d` on pairs, with the costalks of twisted pairs. -/
theorem exists_satake_originFibre :
    ∃ (X₀ : Hol.{u + 1} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)))
      (_ : X₀.obj ≅ (singleFunctor _ 0).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a)))
      (E : Hol.{u + 1} (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a)))
      (_ : E.obj ≅ (singleFunctor _ 0).obj (((externalProduct (graphVariety ρ a (N + a)).obj
        (ambientVariety ρ a).obj).obj
          ((graphLift ρ a (N + a)).obj (StableSystem.obj A.obj (N + a)))).obj
            (StableSystem.obj A'.obj a)))
      (_ : (P.holPull (originSlice _)).obj (pairSections ρ N a (P := P) X₀) ≅
        E⟦(jetsDimension k H (2 * a) : ℤ)⟧)
      (S : Finset ((Λ →+ ℤ) × (Λ →+ ℤ))),
      IsHolonomicDModule (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
        (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a)) ∧
      I.operations.vanishesOn (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
        (toSchemeHom (prodVarietyFst (ambientVariety ρ N) (ambientVariety ρ a)) ⁻¹ᵁ
          loopFreeOpen ρ N) X₀ ∧
      Nonempty ((P.holPull (ObjectProperty.homMk
          (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom) :
            prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
              prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj X₀ ≅
        (P.holPull (ObjectProperty.homMk (prod.map (𝟙 (ambientVariety ρ N).obj)
          (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom) :
            prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
              prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj X₀) ∧
      ((P.holPush (graphPairMap ρ N a)).obj E).obj.IsGE (-(jetsDimension k H (2 * a) : ℤ)) ∧
      (∀ p ∈ S, B.IsDominant p.1 ∧ B.IsDominant p.2) ∧
      ∀ n : ℤ, HasPairCostalks ρ B P S (pushHomology (P := P) (graphPairMap ρ N a) E n) ∧
        HasPairCostalks ρ B P S
          ((P.holDual _).obj (op (pushHomology (P := P) (graphPairMap ρ N a) E n))) := by
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨hA₁, -⟩ := hA.2 N le_rfl
  obtain ⟨hM, hV⟩ := hA.2 (N + a) (Nat.le_add_right N a)
  obtain ⟨hB₁, -⟩ := hA'.2 a le_rfl
  obtain ⟨eM⟩ := nonempty_pushforward_windowLevelHom_iso ρ A.obj hA.1 a
  have hN₁ := isHolonomicDModule_externalProduct (Y := ρ.latticeAmbient N k)
    (Z := ρ.latticeAmbient a k)
    (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).property.1 hA₁.1 hB₁.1
  obtain ⟨X₀, ⟨eX⟩⟩ : ∃ X₀ : Hol.{u + 1} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)),
      Nonempty (X₀.obj ≅ (singleFunctor _ 0).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a))) :=
    exists_hol_single rfl hN₁ HEq.rfl
  have := smoothOfRelativeDimension_jets (k := k) (H := H) hG (2 * a)
  -- the fibre at the origin and its charts
  obtain ⟨E, eE, S, hE, hS, hprof⟩ := exists_hol_of_hasPairCharts hG B ρ (P := P)
    (isHolonomicDModule_externalProduct (Y := (graphVariety ρ a (N + a)).obj)
      (Z := (ambientVariety ρ a).obj)
      (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a)).property.1
      (isHolonomicDModule_graphLift ρ hM.1) hB₁.1)
    (holds_of_heq (T := ambientPair ρ (N + a) (N + a))
      (S := graphPairs ρ a (N + a))
      (S' := prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a)) rfl
      (π := pairVarietyHom ρ a (N + a)) (π' := graphPairMap ρ N a) HEq.rfl
      (externalProduct_heq (X := graphAmbient ρ a (N + a)) (X' := (graphVariety ρ a (N + a)).obj)
        (V := ρ.latticeAmbient a k) (V' := (ambientVariety ρ a).obj) rfl rfl
        (M := (graphLift ρ a (N + a)).obj (StableSystem.obj A.obj (N + a)))
        (M' := (graphLift ρ a (N + a)).obj (StableSystem.obj A.obj (N + a))) HEq.rfl
        (N := StableSystem.obj A'.obj a) (N' := StableSystem.obj A'.obj a) HEq.rfl)
      (fun π E => HasPairCharts ρ B π
        ⟨affineJetScheme k H (2 * a), smoothSeparated_baseOver (JetAlgebra k H (2 * a))⟩
        (jetsDimension k H (2 * a)) a E)
      (hasPairCharts_windowProduct hG B ρ N a rfl hM hV hB₁))
  obtain ⟨eX'⟩ := nonempty_iso_single_of_heq eX
    (externalProduct_heq (X := ρ.latticeAmbient N k) (X' := (ambientVariety ρ N).obj)
      (V := ρ.latticeAmbient a k) (V' := (ambientVariety ρ a).obj) rfl rfl
      (M := StableSystem.obj A.obj N) (M' := StableSystem.obj A.obj N) HEq.rfl
      (N := StableSystem.obj A'.obj a) (N' := StableSystem.obj A'.obj a) HEq.rfl)
  obtain ⟨eA⟩ := nonempty_pull_originSlice_pairSections_iso hG B ρ I N a hA₁.1 hB₁.1 eM hM.1 hV
    eX' E eE
  exact ⟨X₀, eX, E, eE, eA, S, hN₁,
    vanishesOn_externalProduct_pair ρ hA₁.1 hB₁.1 P eX' I (isZeroOn_loopFreeOpen ρ hA₁),
    nonempty_holPull_externalProduct_jetAct_iso ρ hG hA₁.1 hB₁.1 hB₁.2.2 P eX', hE, hS, hprof⟩

set_option maxHeartbeats 1000000 in
include hG I hA hA' in
/-- **The module of the family of pairs of two objects of the Satake category.** -/
theorem exists_satake_swap_module :
    ∃ (E : Hol.{u + 1} (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a)))
      (_ : E.obj ≅ (singleFunctor _ 0).obj (((externalProduct (graphVariety ρ a (N + a)).obj
        (ambientVariety ρ a).obj).obj
          ((graphLift ρ a (N + a)).obj (StableSystem.obj A.obj (N + a)))).obj
            (StableSystem.obj A'.obj a)))
      (L : SheafOfModules.{u} (differentialOperatorSheaf
        (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj))
      (N₀ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + a) k))),
      IsHolonomicDModule L ∧ IsHolonomicDModule N₀ ∧
      (∃ (X₁ : Hol.{u + 1} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)))
        (_ : X₁.obj ≅ (singleFunctor _ (1 : ℤ)).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a)))
        (K L₂ G₂ : Hol.{u + 1}
          (prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X])))
        (_ : K ≅ ((P.holPush (linePairMap ρ N a)).obj
          (pairSections ρ N a (P := P) X₁))⟦-(2 * jetsDimension k H (2 * a) : ℤ)⟧)
        (u : L₂ ⟶ K) (v : K ⟶ G₂) (t : G₂ ⟶ L₂⟦(1 : ℤ)⟧),
          Triangle.mk u v t ∈ distTriang _ ∧ L₂.obj.IsLE 0 ∧ G₂.obj.IsGE 1 ∧
          constantObjects I.operations (parameterVariety k k[X])
            ((P.holPush (prodVarietySnd _ _)).obj L₂) ∧
          (∀ p : point ⟶ parameterVariety k k[X],
            ((P.holPull (pointSlice _ p)).obj L₂).obj.IsLE 1 ∧
              ((P.holPull (pointSlice _ p)).obj L₂).obj.IsGE 1 ∧
                ((P.holPull (pointSlice _ p)).obj G₂).obj.IsGE 2) ∧
          Nonempty (((P.holPush (prodVarietyMap (pairSnd ρ (N + a) (N + a))
            (parameterVariety k k[X]))).obj L₂).obj ≅ (singleFunctor _ 0).obj L)) ∧
      (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (f : Q ⟶ L), Mono f →
        isQuasicoherentDModule (prodVariety (ambientVariety ρ (N + a))
          (parameterVariety k k[X])).obj Q →
        IsZero (Q.over (puncture (ambientVariety ρ (N + a)) (X : k[X]))) → IsZero Q) ∧
      (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (p : L ⟶ Q), Epi p →
        isQuasicoherentDModule (prodVariety (ambientVariety ρ (N + a))
          (parameterVariety k k[X])).obj Q →
        IsZero (Q.over (puncture (ambientVariety ρ (N + a)) (X : k[X]))) → IsZero Q) ∧
      Nonempty ((shriekPullback (originSlice (ambientVariety ρ (N + a))).hom).obj
        ((singleFunctor _ 0).obj L) ≅ (singleFunctor _ (1 : ℤ)).obj N₀) ∧
      Nonempty (((P.holPush (pairSnd ρ (N + a) (N + a))).obj
          (pushHomology (P := P) (graphPairMap ρ N a) E
            (-(jetsDimension k H (2 * a) : ℤ)))).obj ≅ (singleFunctor _ 0).obj N₀) ∧
      haveI : IsOpenImmersion (familyChange (IsScalarTower.toAlgHom k k[X] R')
          (ambientVariety ρ (N + a))).hom.left :=
        isOpenImmersion_parameterChange_away (R' := R') (X : k[X]) _
      Nonempty ((restrictDModules
          (familyChange (IsScalarTower.toAlgHom k k[X] R') (ambientVariety ρ (N + a))).hom).obj L ≅
        (pushforwardDModule (familySumAmbient ρ
            (slotRootSplit ρ N a (N + a) (IsScalarTower.toAlgHom k k[X] R' X) r q)
            fun j => (exists_inverse_slotRootSplit ρ hs hq rfl j).imp fun _ e => e.1)).obj
          ((modulePullback (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯
            baseOver k R' ⟶ _)).obj
            (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
              (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a)))) := by
  let F := fun j => (FDComod.exists_weightFrame B.torus (ρ.isComatrix j)).some
  obtain ⟨X₀, eX, E, eE, eA, S, hN₁, hX, hjet, hE, hS, hprof⟩ :=
    exists_satake_originFibre hG B ρ I N a hA hA'
  -- the lowest part, with the module on pairs in degree one
  have eX₁ : (X₀⟦(-1 : ℤ)⟧).obj ≅ (singleFunctor _ (1 : ℤ)).obj
      (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
        (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a)) :=
    ((holonomicComplexes _).ι.commShiftIso (-1 : ℤ)).app X₀ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso eX ≪≫
      ((singleFunctors _).shiftIso (-1 : ℤ) 1 0 (by omega)).app _
  obtain ⟨eK⟩ := nonempty_push_sections_shift_iso I (torsorPairs ρ N a) X₀ (linePairMap ρ N a)
    (-1) (-(2 * jetsDimension k H (2 * a) : ℤ)) (-(2 * (jetsDimension k H (2 * a)) + 1 : ℤ))
    (by omega)
    (q := familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
      (natDegree_rootPolynomial _ _))
    (e := familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
      (rfl : N + a = N + a) (X ^ N) (monic_X_pow N) (natDegree_X_pow N))
  obtain ⟨eK₁⟩ := nonempty_shift_push_iso_of_heq (P := P)
    (O := prodVariety (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a))
      (parameterVariety k k[X]))
    (O' := familyGraphs (R := k[X]) ρ a (N + a)) rfl (π' := linePairMap ρ N a) HEq.rfl
    (A' := pairSections ρ N a (P := P) X₀) (B' := pairSections ρ N a (P := P) (X₀⟦(-1 : ℤ)⟧))
    (supportedSections_heq (Z := prodVariety (prodVariety (graphVariety ρ a (N + a))
      (ambientVariety ρ a)) (parameterVariety k k[X])) (Z' := familyGraphs (R := k[X]) ρ a (N + a))
      rfl (E := torsorPairs ρ N a) (E' := torsorPairs ρ N a) HEq.rfl
      (T := familyTransfer P (q := familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a)
        (monic_rootPolynomial _ _)
        (natDegree_rootPolynomial _ _))
        (e := familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
        (rfl : N + a = N + a) (X ^ N) (monic_X_pow N) (natDegree_X_pow N)) X₀)
      (T' := familyTransfer P (q := familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a)
        (monic_rootPolynomial _ _)
        (natDegree_rootPolynomial _ _))
        (e := familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
        (rfl : N + a = N + a) (X ^ N) (monic_X_pow N) (natDegree_X_pow N)) X₀) HEq.rfl)
    (supportedSections_heq (Z := prodVariety (prodVariety (graphVariety ρ a (N + a))
      (ambientVariety ρ a)) (parameterVariety k k[X])) (Z' := familyGraphs (R := k[X]) ρ a (N + a))
      rfl (E := torsorPairs ρ N a) (E' := torsorPairs ρ N a) HEq.rfl
      (T := familyTransfer P (q := familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a)
        (monic_rootPolynomial _ _)
        (natDegree_rootPolynomial _ _))
        (e := familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
        (rfl : N + a = N + a) (X ^ N) (monic_X_pow N) (natDegree_X_pow N)) (X₀⟦(-1 : ℤ)⟧))
      (T' := familyTransfer P (q := familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a)
        (monic_rootPolynomial _ _)
        (natDegree_rootPolynomial _ _))
        (e := familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
        (rfl : N + a = N + a) (X ^ N) (monic_X_pow N) (natDegree_X_pow N)) (X₀⟦(-1 : ℤ)⟧)) HEq.rfl)
    eK
  have hge₁ : (X₀⟦(-1 : ℤ)⟧).obj.IsGE 1 :=
    @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ eX₁.symm 1
      (inferInstanceAs (((singleFunctor _ (1 : ℤ)).obj _).IsGE 1))
  obtain ⟨L₂, G₂, u, v, t, hd, hle, hge, hconst, hbounds⟩ := exists_lowest_pairSections hG B ρ I
    N a (X₀ := X₀⟦(-1 : ℤ)⟧) (vanishesOn_shift I.operations hX (-1))
    (nonempty_pull_shift_iso hjet (-1))
    hge₁ (K := linePairs ρ N a (P := P) (A := pairSections ρ N a (P := P) X₀)) eK₁
  obtain ⟨α, hα⟩ := exists_pairSectionsHom ρ N a (P := P) X₀
  obtain ⟨L, N₀, hL₂, hL, hN₀, h⟩ := exists_swap_module_of_lowest ρ N a I B hG hS hs hq hN₁
    eX hX (A := pairSections ρ N a (P := P) X₀) α (vanishesOn_pairSections ρ I N a X₀) hα
    (pointImage_mem_loopFreeOpen_of_coprimeTorsorMap hG ρ F _ hs hq)
    (mem_torsorFreeOpen_or_mem_range_coprimeTorsorMap hG ρ F _ hs hq) hjet E eA hE hprof
    (exists_local_product_pairSections hG B ρ I N a hX hjet) (L₂ := L₂) (G := G₂) hd hle hge
  exact ⟨E, eE, L, N₀, hL, hN₀,
    ⟨X₀⟦(-1 : ℤ)⟧, eX₁, _, L₂, G₂, eK₁, u, v, t, hd, hle, hge, hconst, hbounds, hL₂⟩, h⟩

end Satake

end SatakePackage.LanglandsSatake

end
