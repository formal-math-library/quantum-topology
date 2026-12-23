import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.TransferData
import Canon.Lemmas.LanglandsSatake.Fibre.SignedClasses
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionLift
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicOperations
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.FibreDescentDirectImage
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme

/-!
# Classes moved at the generic fibre are pulled back

In the setting of a generic fibre, `π γ = ι h` with `π` smooth and `h` the projection from the
product with a connected smooth affine variety of dimension `d`, let `j : U ⟶ S` be open and closed
with `π j` of relative dimension `D`. The unit of `h^*` gives maps from `(π j)^* ι_*` to
`j^* γ_* h^*` of degree `D - d` natural on holonomic complexes, so commuting with all classes up
to sign. So every class of that degree `n` moves the image of a class `y` of `N` of degree `m`
along `(π j)^* ι_*` to `(-1)^(n m)` times one fixed class followed by the image of `y` and an
endomorphism independent of `m` along `γ_* h^*`, restricted to `U`.

## Main results

* `LanglandsSatake.nonempty_pushDerived_iso`
* `LanglandsSatake.map_comp_eq_signed_of_adjunct`
* `LanglandsSatake.exists_genericTransfer_eq`
-/

universe w u t t' v v' u₁ u₂ w₁ w₂ w₃ w₄ t₁ t₂ t₃ t₄

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  ClassicalLanglands.SixOperations DerivedCategory CategoryTheory.Abelian

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt DerivedCategory.kInjectiveDerivedCommShift

section Adjunct

variable {B : Type u₁} [Category.{v} B] [Abelian B] [HasDerivedCategory.{t} B]
  {B' : Type u₂} [Category.{v'} B'] [Abelian B'] [HasDerivedCategory.{t'} B']
  (H₀ : B ⥤ B') [H₀.Additive] [PreservesFiniteLimits H₀] [PreservesFiniteColimits H₀]

/-- An exact functor reaching all endomorphisms of the value at a module reaches them in degree
zero of the derived categories. -/
theorem exists_mapDerivedCategory_map_eq (M : B)
    (h₀ : Function.Surjective (H₀.map : (M ⟶ M) → _))
    (v : H₀.mapDerivedCategory.obj ((singleFunctor B 0).obj M) ⟶
      H₀.mapDerivedCategory.obj ((singleFunctor B 0).obj M)) :
    ∃ g, H₀.mapDerivedCategory.map g = v := by
  let c := (H₀.mapDerivedCategorySingleFunctor 0).app M
  obtain ⟨v₀, hv₀⟩ := (singleFunctor B' 0).map_surjective (c.inv ≫ v ≫ c.hom)
  obtain ⟨g₀, rfl⟩ := h₀ v₀
  refine ⟨(singleFunctor B 0).map g₀, (cancel_mono c.hom).1 ?_⟩
  have hn := (H₀.mapDerivedCategorySingleFunctor 0).hom.naturality g₀
  dsimp [c] at hn hv₀ ⊢
  rw [hn, hv₀, Iso.hom_inv_id_app_assoc]

/-- The value of an exact functor at a module in degree zero is in degrees at least zero. -/
theorem isGE_mapDerived_single (M : B) :
    (H₀.mapDerivedCategory.obj ((singleFunctor B 0).obj M)).IsGE 0 :=
  have : ((singleFunctor B' 0).obj (H₀.obj M)).IsGE 0 := inferInstance
  TStructure.t.isGE_of_iso (show (singleFunctor B' 0).obj (H₀.obj M) ≅ _ from
    ((H₀.mapDerivedCategorySingleFunctor 0).app M).symm) 0

/-- Shifting down raises the lower bound of the values of an exact functor. -/
theorem isGE_mapDerived_shift {X : DerivedCategory B} {i : ℤ}
    (hX : (H₀.mapDerivedCategory.obj X).IsGE i) :
    (H₀.mapDerivedCategory.obj (X⟦(-1 : ℤ)⟧)).IsGE (i + 1) :=
  have : ((H₀.mapDerivedCategory.obj X)⟦(-1 : ℤ)⟧).IsGE (i + 1) :=
    TStructure.t.isGE_shift (H₀.mapDerivedCategory.obj X) i (-1) (i + 1) (by omega)
  TStructure.t.isGE_of_iso (show (H₀.mapDerivedCategory.obj X)⟦(-1 : ℤ)⟧ ≅ _ from
    ((H₀.mapDerivedCategory.commShiftIso (-1 : ℤ)).app X).symm) (i + 1)

variable {DA DC : Type*} [Category DA] [Category DC] [Preadditive DA] [Preadditive DC]
  [HasZeroObject DA] [HasZeroObject DC] [HasShift DA ℤ] [HasShift DC ℤ]
  [∀ a : ℤ, (shiftFunctor DA a).Additive] [∀ a : ℤ, (shiftFunctor DC a).Additive]
  [Pretriangulated DA] [Pretriangulated DC]
  (G : DerivedCategory B ⥤ DA) [G.CommShift ℤ] [G.IsTriangulated]
  (F : DA ⥤ DC) [F.CommShift ℤ] [F.IsTriangulated]
  (Z : DerivedCategory B' ⥤ DC) [Z.CommShift ℤ] [Z.IsTriangulated]
  {R : DerivedCategory B' ⥤ DerivedCategory B} (adjH : H₀.mapDerivedCategory ⊣ R)
  {R' : DC ⥤ DA} (adjF : F ⊣ R')
  {PB : ObjectProperty (DerivedCategory B)} [PB.IsTriangulated] [PB.IsClosedUnderIsomorphisms]
  {PB' : ObjectProperty (DerivedCategory B')} [PB'.IsTriangulated] [PB'.IsClosedUnderIsomorphisms]
  {n : ℤ}
  (hp : ∀ X, PB' X → ∃ p : G.obj (R.obj X) ⟶ R'.obj ((Z.obj X)⟦n⟧), IsSplitEpi p)
  (hfull : ∀ X Y, PB X → PB' Y → ∀ a : G.obj X ⟶ G.obj (R.obj Y), ∃ u, G.map u = a)
  (α : ∀ X, (PB ⊓ PB'.inverseImage H₀.mapDerivedCategory) X →
    ShiftedHom ((G ⋙ F).obj X) ((H₀.mapDerivedCategory ⋙ Z).obj X) n)
  (hnat : ∀ {X Y} (hX : (PB ⊓ PB'.inverseImage H₀.mapDerivedCategory) X) hY (f : X ⟶ Y),
    (G ⋙ F).map f ≫ α Y hY = α X hX ≫ ((H₀.mapDerivedCategory ⋙ Z).map f)⟦n⟧' )

include adjH adjF hp hfull hnat in
/-- **Maps natural from a unit commute with classes up to a sign.** For an exact `H₀` the adjuncts
land among maps from lower to higher degrees, so natural maps from the unit of its adjunction
commute with classes of every degree between modules up to sign. -/
theorem map_comp_eq_signed_of_adjunct {O N : B}
    (hO : (PB ⊓ PB'.inverseImage H₀.mapDerivedCategory) ((singleFunctor B 0).obj O))
    (hN : (PB ⊓ PB'.inverseImage H₀.mapDerivedCategory) ((singleFunctor B 0).obj N)) (m : ℕ)
    (y : ShiftedHom ((singleFunctor B 0).obj O) ((singleFunctor B 0).obj N) (m : ℤ)) {l : ℤ}
    (hl : n + m = l) (hl' : (m : ℤ) + n = l) :
    (y.map (G ⋙ F)).comp (α _ hN) hl =
      (n * m).negOnePow • (α _ hO).comp (y.map (H₀.mapDerivedCategory ⋙ Z)) hl' := by
  let Q := PB ⊓ PB'.inverseImage H₀.mapDerivedCategory
  have hQs : ∀ X, Q X → ∀ a : ℤ, Q (X⟦a⟧) := fun X hX a =>
    ⟨PB.le_shift a _ hX.1, PB'.prop_of_iso ((H₀.mapDerivedCategory.commShiftIso a).app X).symm
      (PB'.le_shift a _ hX.2)⟩
  have hzero : ∀ {i j : ℤ} {X Y : DerivedCategory B},
      (Q X ∧ (H₀.mapDerivedCategory.obj X).IsGE i) → (Q Y ∧ Y.IsLE j) → j ≤ i →
      ∀ x : ((G ⋙ F).obj Y)⟦(1 : ℤ)⟧ ⟶ ((H₀.mapDerivedCategory ⋙ Z).obj X)⟦n⟧, x = 0 := by
    intro i j X Y ⟨hX, hXi⟩ ⟨hY, hYj⟩ hij x
    obtain ⟨p, hp'⟩ := hp _ hX.2
    refine (cancel_epi (((G ⋙ F).commShiftIso (1 : ℤ)).app Y).hom).1
      (Eq.trans ?_ comp_zero.symm)
    refine eq_zero_of_isSplitEpi_adjunct adjF p (fun a => ?_) _
    obtain ⟨u, rfl⟩ := hfull _ _ (PB.le_shift (1 : ℤ) _ hY.1) hX.2 a
    have := TStructure.t.isLE_shift Y j 1 (j - 1) (by omega)
    have := Adjunction.isLE_mapDerivedCategory_obj (F := H₀) (Y⟦(1 : ℤ)⟧) (j - 1)
    have hu : u = 0 := (adjH.homEquiv _ _).symm.injective
      ((TStructure.t.zero _ (j - 1) i (by omega)).trans
        (TStructure.t.zero _ (j - 1) i (by omega)).symm)
    rw [hu, Functor.map_zero]
  refine map_comp_eq_negOnePow_smul_comp (G ⋙ F) (H₀.mapDerivedCategory ⋙ Z) α hnat
    (fun T hT h₁ h₃ => ⟨PB.ext_of_isTriangulatedClosed₂ T hT h₁.1 h₃.1,
      PB'.ext_of_isTriangulatedClosed₂ _ (H₀.mapDerivedCategory.map_distinguished T hT) h₁.2 h₃.2⟩)
    (fun i X => Q X ∧ (H₀.mapDerivedCategory.obj X).IsGE i) (fun j Y => Q Y ∧ Y.IsLE j)
    (fun h => h.1) (fun h => h.1)
    (fun {i X} ⟨hX, hXi⟩ => ⟨hQs _ hX (-1), isGE_mapDerived_shift H₀ hXi⟩)
    (fun {j Y} a ⟨hY, hYj⟩ => ⟨hQs _ hY (a : ℤ),
      TStructure.t.isLE_shift Y j (a : ℤ) (j - a) (by omega)⟩)
    hzero (i := 0) (j := 0) ⟨hO, isGE_mapDerived_single H₀ O⟩ ⟨hN, inferInstance⟩
    (fun hm => by omega) y hl hl'

end Adjunct

/-- A map of functors that is a split epimorphism at every object. -/
def IsSplitEpiAtAll {A B : Type*} [Category A] [Category B] {F G : A ⥤ B} (τ : F ⟶ G) : Prop :=
  ∀ X, IsSplitEpi (τ.app X)

/-- The inverse of an isomorphism of functors is a split epimorphism at every object. -/
theorem isSplitEpiAtAll_inv {A B : Type*} [Category A] [Category B] {F G : A ⥤ B} (c : F ≅ G) :
    IsSplitEpiAtAll c.inv :=
  fun _ => inferInstance

/-- A functor takes the objects of a property to those of a property stable under shifts if one of
its shifts does. -/
theorem prop_obj_of_shift_iso {A B : Type*} [Category A] [Category B] [HasShift B ℤ]
    {Q : ObjectProperty A} {PB : ObjectProperty B} [PB.IsClosedUnderIsomorphisms]
    [PB.IsStableUnderShift ℤ] {R : A ⥤ B} {p : Q.FullSubcategory ⥤ PB.FullSubcategory} {d : ℤ}
    (e : Q.ι ⋙ R ⋙ shiftFunctor B d ≅ p ⋙ PB.ι) {Y : A} (hY : Q Y) : PB (R.obj Y) :=
  PB.prop_of_iso ((shiftFunctor _ (-d)).mapIso (e.app ⟨_, hY⟩).symm ≪≫
      (shiftFunctorCompIsoId _ d (-d) (by omega)).app _)
    (PB.le_shift _ _ (p.obj ⟨_, hY⟩).property)

section Unit

variable {A A₀ B B₀ C C₀ D D₀ U U₀ : Type*} [Category A] [Category A₀] [Category B] [Category B₀]
  [Category C] [Category C₀] [Category D] [Category D₀] [Category U] [Category U₀]
  [HasShift U ℤ] [HasShift C ℤ] [HasShift D₀ ℤ]

/-- Right adjoints that are shifted direct images on subcategories map the images of exact functors
into each other by split epimorphisms, when the second image is restricted to a part. -/
theorem exists_shifted_unit_map (n : ℤ) (a b : ℤ) (D' : ℤ) (hb : b + a = 0) (hn : D' + a = n)
    {iA : A₀ ⥤ A} {iB : B₀ ⥤ B} {iU : U₀ ⥤ U} {iC : C₀ ⥤ C} {iD : D ⥤ D₀}
    {F : A ⥤ B} {J : B ⥤ U} {FJ : A ⥤ U} (e : FJ ≅ F ⋙ J) {R : U ⥤ C} [R.CommShift ℤ]
    {G' : D₀ ⥤ C} [G'.CommShift ℤ] {R' : A ⥤ D₀}
    {p : A₀ ⥤ B₀} {L : B₀ ⥤ U₀} {L' : U₀ ⥤ B₀} {p₂ : U₀ ⥤ C₀} {r : B₀ ⥤ C₀} {p₃ : A₀ ⥤ D}
    {p₄ : D ⥤ C₀} {q : A₀ ⥤ C₀} (eF : iA ⋙ F ≅ p ⋙ iB) (eJ : iB ⋙ J ≅ L ⋙ iU)
    (e₄ : iD ⋙ G' ≅ p₄ ⋙ iC)
    (e₂ : iU ⋙ R ⋙ shiftFunctor C D' ≅ p₂ ⋙ iC)
    (e₃ : iA ⋙ R' ⋙ shiftFunctor D₀ b ≅ p₃ ⋙ iD)
    (adj : L ⊣ L') [IsIso adj.counit] (adj' : L' ⊣ L) [IsIso adj'.unit]
    (c₁ : p ⋙ r ≅ q) (c₂ : p₃ ⋙ p₄ ≅ q) (c₃ : L' ⋙ r ≅ p₂) :
    ∃ τ : iA ⋙ R' ⋙ G' ⟶ iA ⋙ FJ ⋙ shiftFunctor U n ⋙ R, IsSplitEpiAtAll τ := by
  obtain ⟨c, hc⟩ := exists_insert_unit adj (fun X => isSplitEpi_unit_app adj adj' X)
    (c₂ ≪≫ c₁.symm) c₃
  exact exists_shifted_comp_map n a b D' hb hn (compLiftIso e eF eJ) e₄ e₂ e₃ c hc

end Unit

section Exact

variable {B : Type*} [Category B] [Abelian B] [HasExt.{w₁} B] [HasDerivedCategory.{t₁} B]
  {A : Type*} [Category A] [Abelian A] [HasExt.{w₂} A] [HasDerivedCategory.{t₂} A]
  {C : Type*} [Category C] [Abelian C] [HasExt.{w₃} C] [HasDerivedCategory.{t₃} C]
  {B' : Type*} [Category B'] [Abelian B'] [HasExt.{w₄} B'] [HasDerivedCategory.{t₄} B']
  (G : B ⥤ A) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (F : A ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (H : B ⥤ B') [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (Z : B' ⥤ C) [Z.Additive] [PreservesFiniteLimits Z] [PreservesFiniteColimits Z]
  {R : DerivedCategory B' ⥤ DerivedCategory B} (adj : H.mapDerivedCategory ⊣ R)
  {R' : DerivedCategory C ⥤ DerivedCategory A} (adj' : F.mapDerivedCategory ⊣ R')
  {PB : ObjectProperty (DerivedCategory B)} [PB.IsTriangulated] [PB.IsClosedUnderIsomorphisms]
  {PB' : ObjectProperty (DerivedCategory B')} [PB'.IsTriangulated] [PB'.IsClosedUnderIsomorphisms]
  {PA : ObjectProperty (DerivedCategory A)} {n : ℕ} {d : ℤ}
  {τ : PB'.ι ⋙ R ⋙ G.mapDerivedCategory ⟶
    PB'.ι ⋙ Z.mapDerivedCategory ⋙ shiftFunctor _ (n : ℤ) ⋙ R'} (hτ : IsSplitEpiAtAll τ)
  {p : PB.FullSubcategory ⥤ PA.FullSubcategory} (hp : p.Full)
  (eG : PB.ι ⋙ G.mapDerivedCategory ≅ p ⋙ PA.ι)
  {r : PB'.FullSubcategory ⥤ PB.FullSubcategory} (eR : PB'.ι ⋙ R ⋙ shiftFunctor _ d ≅ r ⋙ PB.ι)
  {O N : B} (hO : PB ((singleFunctor B 0).obj O)) (hO' : PB' ((singleFunctor B' 0).obj (H.obj O)))
  (hN : PB ((singleFunctor B 0).obj N)) (hN' : PB' ((singleFunctor B' 0).obj (H.obj N)))
  (hH : Function.Surjective (H.map : (N ⟶ N) → (H.obj N ⟶ H.obj N)))

include adj adj' hτ hp eG eR hO hO' hN hN' hH in
/-- **Classes moved along exact functors with adjoints.** When the images under `G` of the right
adjoint of `H` map onto those of `Z` under the right adjoint of `F` by natural split epimorphisms,
one class `b` serves all classes `φ`, and one endomorphism `g` the classes `y` of every degree. -/
theorem exists_mapExactFunctor_comp_eq_of_isSplitEpi :
    ∃ b : Ext.{w₃} (F.obj (G.obj O)) (Z.obj (H.obj O)) n,
      ∀ φ : Ext.{w₃} (F.obj (G.obj N)) (Z.obj (H.obj N)) n, ∃ g : N ⟶ N,
        ∀ (m : ℕ) (y : Ext.{w₁} O N m) (l : ℕ) (h : m + n = l),
          ((y.mapExactFunctor G).mapExactFunctor F).comp φ h =
            ((-1 : ℤ) ^ (n * m)) • b.comp
              (((y.comp (Ext.mk₀ g) (add_zero m)).mapExactFunctor H).mapExactFunctor Z)
              (show n + m = l by omega) := by
  let Q : ObjectProperty (DerivedCategory B) := PB ⊓ PB'.inverseImage H.mapDerivedCategory
  have hQ : ∀ {M : B}, PB ((singleFunctor B 0).obj M) → PB' ((singleFunctor B' 0).obj (H.obj M)) →
      Q ((singleFunctor B 0).obj M) := fun {M} h h' =>
    ⟨h, PB'.prop_of_iso ((H.mapDerivedCategorySingleFunctor 0).app M).symm h'⟩
  have hfull : ∀ X Y, PB X → PB' Y → ∀ a : G.mapDerivedCategory.obj X ⟶
      G.mapDerivedCategory.obj (R.obj Y), ∃ u, G.mapDerivedCategory.map u = a := fun X Y hX hY =>
    exists_map_eq_of_restrictIso eG hX (prop_obj_of_shift_iso eR hY)
  obtain ⟨β, hnat, hβ⟩ := exists_natural_adjunct adj (G := G.mapDerivedCategory) adj'
    (Z := Z.mapDerivedCategory ⋙ shiftFunctor _ (n : ℤ)) (Q := Q)
    (restrictCompNatTrans (fun X => X.property.2) τ)
    fun X => hτ ⟨H.mapDerivedCategory.obj X.obj, X.property.2⟩
  have hQO := hQ hO hO'
  have hQN := hQ hN hN'
  refine exists_mapExactFunctor_comp_eq_of_signed G F H Z (β ⟨_, hQO⟩) (β ⟨_, hQN⟩)
    (fun m y l hl hl' => map_comp_eq_signed_of_adjunct H G.mapDerivedCategory F.mapDerivedCategory
      Z.mapDerivedCategory adj adj' (PB := PB) (PB' := PB') (n := (n : ℤ))
      (fun X hX => ⟨τ.app ⟨X, hX⟩, hτ ⟨X, hX⟩⟩) hfull
      (fun X hX => β ⟨X, hX⟩) (fun {X Y} hX hY f => hnat (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) f)
      hQO hQN m y hl hl')
    (fun f => hβ ⟨_, hQN⟩ (hfull _ _ hN hQN.2) (exists_mapDerivedCategory_map_eq _ N hH) f)

end Exact

/-- The maps of modules out of the transfer bimodule of `f`. -/
abbrev sheafHomTransfer {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) :=
  (transferBimodule f).sheafHom

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {S T S₀ T₀ U : SmoothVariety k} (π : S ⟶ T) (γ : S₀ ⟶ S) (ι : T₀ ⟶ T) (h : S₀ ⟶ T₀)
  (hcomm : γ ≫ π = h ≫ ι) [IsClosedImmersion (toSchemeHom γ)] [IsClosedImmersion (toSchemeHom ι)]
  (j : U ⟶ S) [IsOpenImmersion (toSchemeHom j)] [IsClosedImmersion (toSchemeHom j)]
  [Smooth S.obj.hom] [Smooth T.obj.hom] [Smooth S₀.obj.hom] [Smooth T₀.obj.hom] [Smooth U.obj.hom]
  {D d n : ℕ} [SmoothOfRelativeDimension D (j ≫ π).hom.left]
  [SmoothOfRelativeDimension d h.hom.left] (hn : n + d = D)
  [PreservesFiniteLimits (pushforwardDModule γ.hom)]
  [PreservesFiniteColimits (pushforwardDModule γ.hom)]
  [PreservesFiniteLimits (pushforwardDModule ι.hom)]
  [PreservesFiniteColimits (pushforwardDModule ι.hom)]
  [PreservesFiniteLimits (pushforwardDModule γ.hom ⋙ restrictDModules j.hom)]
  [PreservesFiniteColimits (pushforwardDModule γ.hom ⋙ restrictDModules j.hom)]

omit [IsAlgClosed k] in
/-- On holonomic complexes the direct image along a closed immersion is the derived functor of the
pushforward of modules. -/
theorem nonempty_pushDerived_iso (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k}
    (g : X ⟶ Y) [IsClosedImmersion (toSchemeHom g)]
    [PreservesFiniteLimits (pushforwardDModule g.hom)]
    [PreservesFiniteColimits (pushforwardDModule g.hom)] :
    Nonempty ((holonomicComplexes X.obj).ι ⋙ (pushforwardDModule g.hom).mapDerivedCategory ≅
      P.holPush g ⋙ (holonomicComplexes Y.obj).ι) := by
  have := X.property.1
  have := Y.property.1
  have : IsClosedImmersion g.hom.left := ‹IsClosedImmersion (toSchemeHom g)›
  have hf : Topology.IsClosedEmbedding g.hom.left.base := (toSchemeHom g).isClosedEmbedding
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g.hom
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  exact ⟨restrictLiftIso (fun _ h => h.1.2) (directImageIsoEmbeddingImage g.hom hf hflat).symm
    fun M => P.push g _ M.property⟩

variable [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf U.obj))).IsLeftAdjoint]
  [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf S₀.obj))).IsLeftAdjoint]

omit [IsAlgClosed k] in
/-- On holonomic complexes the derived functor of the restriction to an open is the inverse
image. -/
theorem nonempty_restrictDerived_iso (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k}
    (g : X ⟶ Y) [IsOpenImmersion (toSchemeHom g)] :
    Nonempty ((holonomicComplexes Y.obj).ι ⋙ (restrictDModules g.hom).mapDerivedCategory ≅
      P.holPull g ⋙ (holonomicComplexes X.obj).ι) := by
  have := X.property.1
  have := Y.property.1
  have := X.property.2.2
  have : IsOpenImmersion g.hom.left := ‹IsOpenImmersion (toSchemeHom g)›
  exact ⟨Functor.isoWhiskerLeft _ (shriekPullbackOpenIso g.hom).symm⟩

/-- On holonomic complexes the derived maps out of the transfer bimodule of a smooth map are the
shifted direct image. -/
theorem nonempty_transferHomDerived_iso (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k}
    (g : X ⟶ Y) [Smooth X.obj.hom] [Smooth Y.obj.hom] (d : ℕ)
    [SmoothOfRelativeDimension d g.hom.left]
    [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X.obj))).IsLeftAdjoint] :
    Nonempty ((holonomicComplexes X.obj).ι ⋙ kInjectiveDerived (sheafHomTransfer g.hom) ⋙
      shiftFunctor _ (d : ℤ) ≅ P.holPush g ⋙ (holonomicComplexes Y.obj).ι) :=
  (nonempty_minus_derivedSheafHom_iso_directImage g.hom d).map fun e =>
    restrictLiftIso (fun _ h => h.1.2) e fun M => P.push g _ M.property

include I hcomm hn in
/-- **The direct image of the generic fibre, on holonomic complexes**, maps onto that of its part
on `U`. -/
theorem exists_kInjectiveDerived_pushDerived_map :
    ∃ τ : (holonomicComplexes S₀.obj).ι ⋙ kInjectiveDerived (sheafHomTransfer h.hom) ⋙
        (pushforwardDModule ι.hom).mapDerivedCategory ⟶
      (holonomicComplexes S₀.obj).ι ⋙
        (pushforwardDModule γ.hom ⋙ restrictDModules j.hom).mapDerivedCategory ⋙
        shiftFunctor _ (n : ℤ) ⋙ kInjectiveDerived (sheafHomTransfer (j ≫ π).hom),
      IsSplitEpiAtAll τ := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf U.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf S₀.obj)
  obtain ⟨adjc, hadjc⟩ := I.closedAdj j ‹IsClosedImmersion (toSchemeHom j)›
  have eγ := (nonempty_pushDerived_iso P γ).some
  have ej := (nonempty_restrictDerived_iso P j).some
  have eι := (nonempty_pushDerived_iso P ι).some
  have epπ := (nonempty_transferHomDerived_iso P (j ≫ π) D).some
  have eph := (nonempty_transferHomDerived_iso P h d).some
  have c₁ : P.holPush γ ⋙ P.holPush π ≅ P.holPush (h ≫ ι) :=
    hcomm ▸ (I.nonempty_pushComp γ π).some
  exact exists_shifted_unit_map (n : ℤ) (-(d : ℤ)) (d : ℤ) (D : ℤ) (by omega) (by omega)
    (Functor.mapDerivedComp (pushforwardDModule γ.hom) (restrictDModules j.hom)) eγ ej eι epπ eph
    (P.holOpenAdjunction j) adjc c₁ (I.nonempty_pushComp h ι).some (I.nonempty_pushComp j π).some

variable {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (q : S₀.obj.left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback (toSchemeHom h) q T₀.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  [PreservesFiniteLimits (modulePullback (j ≫ π).hom)]
  [PreservesFiniteColimits (modulePullback (j ≫ π).hom)]
  [PreservesFiniteLimits (modulePullback h.hom)] [PreservesFiniteColimits (modulePullback h.hom)]
  {O N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
  (hO : IsHolonomicDModule O) (hN : IsHolonomicDModule N)

set_option maxHeartbeats 400000 in
include I hcomm hn ε q hq hO hN in
/-- **Classes moved at the generic fibre.** One class `b` serves all, and for each class `φ` of
degree `n = D - d` one endomorphism `g` serves the classes `y` of every degree `m`: following
`(π j)^* ι_* y` by `φ` is `(-1) ^ (n m)` times `b` followed by `j^* γ_* h^*` of `y` and `g`. -/
theorem exists_genericTransfer_eq :
    ∃ b : Ext ((modulePullback (j ≫ π).hom).obj ((pushforwardDModule ι.hom).obj O))
        ((pushforwardDModule γ.hom ⋙ restrictDModules j.hom).obj ((modulePullback h.hom).obj O)) n,
      ∀ φ : Ext ((modulePullback (j ≫ π).hom).obj ((pushforwardDModule ι.hom).obj N))
        ((pushforwardDModule γ.hom ⋙ restrictDModules j.hom).obj ((modulePullback h.hom).obj N)) n,
      ∃ g : N ⟶ N, ∀ (m : ℕ) (y : Ext O N m) (l : ℕ) (hl : m + n = l),
        ((y.mapExactFunctor (pushforwardDModule ι.hom)).mapExactFunctor
          (modulePullback (j ≫ π).hom)).comp φ hl =
        ((-1 : ℤ) ^ (n * m)) • b.comp (((y.comp (Ext.mk₀ g) (add_zero m)).mapExactFunctor
          (modulePullback h.hom)).mapExactFunctor
            (pushforwardDModule γ.hom ⋙ restrictDModules j.hom))
            (show n + m = l by omega) := by
  obtain ⟨τ, hτ⟩ := exists_kInjectiveDerived_pushDerived_map I π γ ι h hcomm j hn
  have : Smooth h.hom.left := SmoothOfRelativeDimension.smooth d _
  obtain ⟨adjι, hι⟩ := I.closedAdj ι ‹_›
  exact exists_mapExactFunctor_comp_eq_of_isSplitEpi
    (B := SheafOfModules.{u} (differentialOperatorSheaf T₀.obj))
    (A := SheafOfModules.{u} (differentialOperatorSheaf T.obj))
    (C := SheafOfModules.{u} (differentialOperatorSheaf U.obj))
    (B' := SheafOfModules.{u} (differentialOperatorSheaf S₀.obj)) (pushforwardDModule ι.hom)
    (modulePullback (j ≫ π).hom) (modulePullback h.hom)
    (pushforwardDModule γ.hom ⋙ restrictDModules j.hom)
    RelativeBimodule.derivedSheafTensorAdjunction RelativeBimodule.derivedSheafTensorAdjunction
    hτ adjι.fullyFaithfulLOfIsIsoUnit.full (nonempty_pushDerived_iso P ι).some
    (nonempty_transferHomDerived_iso P h d).some (holonomicComplexes_single _ hO)
    (holonomicComplexes_single _ (isHolonomicDModule_transferPullback h.hom hO))
    (holonomicComplexes_single _ hN)
    (holonomicComplexes_single _ (isHolonomicDModule_transferPullback h.hom hN))
    (bijective_map_transferPullback h.hom d ε q hq N hN.isQuasicoherent).2

end SatakePackage.LanglandsSatake

end
