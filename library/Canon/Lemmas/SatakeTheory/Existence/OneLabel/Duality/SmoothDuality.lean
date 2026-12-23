import Canon.Lemmas.LanglandsSatake.Convolution.GraphProductLinear
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.CoherentInverseImage
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.IrreducibleProducts
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SimpleCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.CellModules
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.ProductDuality
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.ProductLifts
import Canon.Lemmas.SatakeTheory.PairData.ProjectionUnits
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.LayerLine

/-!
# Self-dualities of external products of D-modules

Over an algebraically closed field of characteristic zero the duality of D-modules, the inverse
images along smooth maps and the external products have the data for self-dualities of products: the
spaces are the smooth, separated, quasi-compact and irreducible schemes, and the cell objects are
the simple intermediate extensions of structure sheaves.

## Main definitions

* `SatakeTheory.IsGoodSpace`

## Main results

* `SatakeTheory.exists_smoothProductDuality`
-/

noncomputable section

universe w w₁ w₂ w₃ t v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake

namespace ExtExternal

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {D : Type u₃} [Category.{v₃} D]

/-- Whether products give all classes does not depend on the proofs in the abelian structures. -/
theorem bijective_product_of_abelian_eq {a₁ b₁ : Abelian C₁} {a₂ b₂ : Abelian C₂}
    {a₃ b₃ : Abelian D}
    {l₁ : @Linear k _ C₁ _ a₁.toPreadditive} {m₁ : @Linear k _ C₁ _ b₁.toPreadditive}
    {l₂ : @Linear k _ C₂ _ a₂.toPreadditive} {m₂ : @Linear k _ C₂ _ b₂.toPreadditive}
    {l₃ : @Linear k _ D _ a₃.toPreadditive} {m₃ : @Linear k _ D _ b₃.toPreadditive}
    {x₁ : @HasExt.{w₁} C₁ _ a₁} {y₁ : @HasExt.{w₁} C₁ _ b₁} {x₂ : @HasExt.{w₂} C₂ _ a₂}
    {y₂ : @HasExt.{w₂} C₂ _ b₂} {x₃ : @HasExt.{w₃} D _ a₃} {y₃ : @HasExt.{w₃} D _ b₃}
    {F : C₁ ⥤ C₂ ⥤ D} {X X' : C₁} {Y Y' : C₂} {n : ℕ} {p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈}
    (h : Function.Bijective (@product k _ C₁ _ a₁ l₁ x₁ C₂ _ a₂ l₂ x₂ D _ a₃ l₃ x₃ F p₁ p₂ p₃ p₄
      p₅ p₆ p₇ p₈ X' Y Y' X n)) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (e₁ : HEq l₁ m₁)
    (e₂ : HEq l₂ m₂) (e₃ : HEq l₃ m₃) {q₁ q₂ q₅ q₆} :
    Function.Bijective (@product k _ C₁ _ b₁ m₁ y₁ C₂ _ b₂ m₂ y₂ D _ b₃ m₃ y₃ F q₁ q₂ p₃ p₄ q₅ q₆
      p₇ p₈ X' Y Y' X n) := by
  subst h₁ h₂ h₃
  obtain rfl := eq_of_heq e₁
  obtain rfl := eq_of_heq e₂
  obtain rfl := eq_of_heq e₃
  exact h

end ExtExternal

namespace SatakeTheory

section Spelling

attribute [local instance] SheafOfModules.hasExt

attribute [local instance 0] hasExt_modules univLE_of_max

variable {k : Type u} [Field k] [CharZero k]

section Over

variable {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
  (hZ : Z = (X ⨯ Y)) {F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z)} (hF : HEq F (externalProduct X Y))

include hZ hF

/-- The inverse image along the first projection, for any spelling of the external product. -/
theorem nonempty_flip_obj_structureModule_iso {p : Z ⟶ X}
    (hp : HEq p (prod.fst : X ⨯ Y ⟶ X)) :
    Nonempty (F.flip.obj (structureModule Y) ≅ modulePullback p) := by
  subst hZ
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hp
  obtain ⟨e, -⟩ := exists_fstProductIso X Y (Iso.refl (structureModule Y))
  exact ⟨e.symm⟩

/-- The inverse image along the second projection, for any spelling of the external product. -/
theorem nonempty_obj_structureModule_iso {p : Z ⟶ Y} (hp : HEq p (prod.snd : X ⨯ Y ⟶ Y)) :
    Nonempty (F.obj (structureModule X) ≅ modulePullback p) := by
  subst hZ
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hp
  obtain ⟨e, -⟩ := exists_sndProductIso X Y (Iso.refl (structureModule X))
  exact ⟨e.symm⟩

/-- The Künneth formula, for any spelling of the external product. -/
theorem bijective_product_of_heq [QuasiCompact X.hom] [QuasiCompact Y.hom]
    [∀ A, (F.obj A).Additive] [∀ A, (F.obj A).Linear k]
    [∀ A, PreservesFiniteLimits (F.obj A)] [∀ A, PreservesFiniteColimits (F.obj A)]
    [∀ B, (F.flip.obj B).Additive] [∀ B, (F.flip.obj B).Linear k]
    [∀ B, PreservesFiniteLimits (F.flip.obj B)] [∀ B, PreservesFiniteColimits (F.flip.obj B)]
    {A A' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {B B' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hA : IsCoherentDModule A)
    (hA' : IsCoherentDModule A') (hB : IsCoherentDModule B) (hB' : IsCoherentDModule B') (n : ℕ) :
    Function.Bijective (ExtExternal.product (k := k) F A' B B' A n) := by
  subst hZ
  obtain rfl := eq_of_heq hF
  exact bijective_product_of_isCoherent hA hB hA'.1 hB'.1 n

end Over

variable {P Q R : SmoothSpace k} (hR : R.toOver = (P.toOver ⨯ Q.toOver))
  {F : P.Modules ⥤ Q.Modules ⥤ R.Modules} (hF : HEq F (externalProduct P.toOver Q.toOver))

include hR hF in
/-- The Künneth formula for modules on smooth spaces. -/
theorem bijective_product_modules [QuasiCompact P.toOver.hom] [QuasiCompact Q.toOver.hom]
    [∀ A, (F.obj A).Additive] [∀ A, (F.obj A).Linear k]
    [∀ A, PreservesFiniteLimits (F.obj A)] [∀ A, PreservesFiniteColimits (F.obj A)]
    [∀ B, (F.flip.obj B).Additive] [∀ B, (F.flip.obj B).Linear k]
    [∀ B, PreservesFiniteLimits (F.flip.obj B)] [∀ B, PreservesFiniteColimits (F.flip.obj B)]
    {A A' : P.Modules} {B B' : Q.Modules} (hA : IsCoherentDModule A) (hA' : IsCoherentDModule A')
    (hB : IsCoherentDModule B) (hB' : IsCoherentDModule B') (n : ℕ) :
    Function.Bijective (ExtExternal.product (k := k) F A' B B' A n) :=
  bijective_product_of_heq hR hF hA hA' hB hB' n

end Spelling

/-- The smooth spaces that are separated, quasi-compact and irreducible. -/
structure IsGoodSpace {k : Type u} [Field k] (P : SmoothSpace k) : Prop where
  irreducible : IrreducibleSpace P.toOver.left
  separated : IsSeparated P.toOver.hom
  quasiCompact : QuasiCompact P.toOver.hom

section Fields

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Products of these spaces are of the same kind. -/
theorem IsGoodSpace.prod {P Q : SmoothSpace k} (hP : IsGoodSpace P) (hQ : IsGoodSpace Q) :
    IsGoodSpace (P.prod Q) where
  irreducible :=
    have := hP.irreducible
    have := hQ.irreducible
    irreducibleSpace_prod P.toOver Q.toOver
  separated :=
    have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @IsSeparated.{u}
    ObjectProperty.prop_prod (MorphismProperty.overObj @IsSeparated.{u}) _ _ hP.separated
      hQ.separated
  quasiCompact :=
    have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @QuasiCompact.{u}
    ObjectProperty.prop_prod (MorphismProperty.overObj @QuasiCompact.{u}) _ _ hP.quasiCompact
      hQ.quasiCompact

variable [CharZero k]

omit [IsAlgClosed k] in
/-- Modules isomorphic to cell modules are cell modules. -/
theorem IsCellModule.of_iso {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsCellModule X M) (e : M ≅ N) :
    IsCellModule X N := by
  obtain ⟨hS, Z, hZ, hZi, hI⟩ := hM
  exact ⟨isSimpleDModule_of_iso e hS, Z, hZ, hZi, hI.of_iso e⟩

attribute [local instance] SheafOfModules.hasExt

attribute [local instance 0] hasExt_modules univLE_of_max

/-- **The test class** of a cell module. -/
theorem exists_testClass_of_eq {Φ : ∀ {P Q : SmoothSpace k} (_ : P ⟶ Q), Q.Modules ⥤ P.Modules}
    [∀ {P Q : SmoothSpace k} (f : P ⟶ Q), (Φ f).Additive]
    [∀ {P Q : SmoothSpace k} (f : P ⟶ Q), PreservesFiniteLimits (Φ f)]
    [∀ {P Q : SmoothSpace k} (f : P ⟶ Q), PreservesFiniteColimits (Φ f)]
    (hΦ : ∀ {P Q : SmoothSpace k} (f : P ⟶ Q), Φ f = modulePullback f.map) {P : SmoothSpace k}
    (hP : IsGoodSpace P) {A : P.Modules} (hA : IsCellModule P.toOver A) :
    ∃ (c : ℕ) (x : Ext.{u} A (structureModule P.toOver) c),
      ∀ {Q : SmoothSpace k} (_ : IsGoodSpace Q) (f : Q ⟶ P) (e : (Φ f).obj A ⟶ (Φ f).obj A),
        (Ext.mk₀ e).comp (x.mapExactFunctor (Φ f)) (zero_add c) = 0 → e = 0 := by
  obtain rfl : @Φ = fun {P Q} f => modulePullback f.map := by
    funext P Q f
    exact hΦ f
  have := hP.separated
  have := hP.quasiCompact
  obtain ⟨hS, Z, hZ, hZi, hI⟩ := hA
  obtain ⟨c, t, -, -, h⟩ := exists_testClass hZ hZi hI hS
  refine ⟨c, t, fun {Q} hQ f e he => ?_⟩
  have := hQ.separated
  have := hQ.quasiCompact
  have := hQ.irreducible
  have := SmoothSpace.preservesFiniteLimits_pullback f
  have := SmoothSpace.preservesFiniteColimits_pullback f
  exact h f.map e he

/-- **Inverse images keep transposes.** -/
theorem nonempty_lift_of_eq [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {P Q : SmoothSpace k} [IrreducibleSpace P.toOver.left] (f : P ⟶ Q) {F : Q.Modules ⥤ P.Modules}
    (hF : F = modulePullback f.map) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] :
    Nonempty ((dualTransposition Q.toOver).Lift (dualTransposition P.toOver) F) := by
  subst hF
  exact nonempty_lift_of_irreducibleSpace f.map

section Products

variable {P Q R : SmoothSpace k} (hR : R = P.prod Q) {F : P.Modules ⥤ Q.Modules ⥤ R.Modules}
  (hF : HEq F (externalProduct P.toOver Q.toOver))

include hR hF

omit [IsAlgClosed k] in
/-- The product with the functions is the inverse image along the first projection. -/
theorem exists_flip_obj_iso : ∃ p : R ⟶ P,
    Nonempty (F.flip.obj (structureModule Q.toOver) ≅ modulePullback p.map) := by
  obtain ⟨p, hp⟩ : ∃ p : R ⟶ P, HEq p.map (prod.fst : P.toOver ⨯ Q.toOver ⟶ P.toOver) := by
    subst hR
    exact ⟨fstHom P Q, HEq.rfl⟩
  exact ⟨p, nonempty_flip_obj_structureModule_iso (congrArg SmoothSpace.toOver hR) hF hp⟩

omit [IsAlgClosed k] in
/-- The product with the functions is the inverse image along the second projection. -/
theorem exists_obj_iso : ∃ p : R ⟶ Q,
    Nonempty (F.obj (structureModule P.toOver) ≅ modulePullback p.map) := by
  obtain ⟨p, hp⟩ : ∃ p : R ⟶ Q, HEq p.map (prod.snd : P.toOver ⨯ Q.toOver ⟶ Q.toOver) := by
    subst hR
    exact ⟨sndHom P Q, HEq.rfl⟩
  exact ⟨p, nonempty_obj_structureModule_iso (congrArg SmoothSpace.toOver hR) hF hp⟩

/-- External products of cell modules are cell modules. -/
theorem isCellModule_ext_obj_obj (hP : IsGoodSpace P) (hQ : IsGoodSpace Q) {A : P.Modules}
    {B : Q.Modules} (hA : IsCellModule P.toOver A) (hB : IsCellModule Q.toOver B) :
    IsCellModule R.toOver ((F.obj A).obj B) := by
  subst hR
  obtain rfl := eq_of_heq hF
  have := (hP.prod hQ).quasiCompact
  have := compactSpace_of_quasiCompact (P.toOver ⨯ Q.toOver)
  exact hA.externalProduct hB

end Products

/-- The data for self-dualities of products, for any spelling of the system. -/
theorem exists_productDuality_of_eq {M : SmoothSpace k → Type (u + 1)}
    (hM : M = SmoothSpace.Modules) [c : ∀ P, Category.{u} (M P)]
    (hc : HEq c fun P : SmoothSpace k => (inferInstance : Category P.Modules))
    [a : ∀ P, Abelian (M P)]
    (ha : HEq a fun P : SmoothSpace k => (inferInstance : Abelian P.Modules))
    [h : ∀ P, HasExt.{u} (M P)] [l : ∀ P, Linear k (M P)]
    (hl : HEq l fun P : SmoothSpace k => (inferInstance : Linear k P.Modules))
    {Φ : PullbackSystem M} (hΦ : ∀ {P Q : SmoothSpace k} (f : P ⟶ Q),
      HEq (Φ.pull f) (modulePullback f.map)) {E : ExternalSystem Φ}
    (hT : ∀ P Q, (E.tensor.obj P).obj Q = P.prod Q)
    (hE : ∀ P Q, HEq (E.ext P Q) (externalProduct P.toOver Q.toOver))
    [∀ {P Q : SmoothSpace k} (A : M P), ((E.ext P Q).obj A).Linear k]
    [∀ {P Q : SmoothSpace k} (B : M Q), ((E.ext P Q).flip.obj B).Linear k] :
    ∃ D : ProductDuality.{u, u + 1} E k, (∀ P, IsGoodSpace P → D.good P) ∧
      ∀ {P : SmoothSpace k} (A : M P) (A' : P.Modules), HEq A A' → IsCellModule P.toOver A' →
        D.cell A := by
  subst hM
  delta inferInstance at hc ha hl
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hl
  let : ∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    fun _ => HasDerivedCategory.standard _
  obtain rfl : h = fun P : SmoothSpace k =>
    SheafOfModules.hasExt (differentialOperatorSheaf P.toOver) := rfl
  replace hΦ {P Q : SmoothSpace k} (f : P ⟶ Q) : Φ.pull f = modulePullback f.map :=
    eq_of_heq (hΦ f)
  obtain ⟨one, hone⟩ : ∃ one : ∀ P : SmoothSpace k, P.Modules,
    ∀ P, one P = structureModule P.toOver := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT'⟩ : ∃ T : ∀ P : SmoothSpace k, Transposition.{u, u + 1} k P.Modules,
    ∀ P, T P = dualTransposition P.toOver := ⟨_, fun _ => rfl⟩
  have ℓ {P Q : SmoothSpace k} (hP : IsGoodSpace P) (f : P ⟶ Q) :
      Nonempty ((T Q).Lift (T P) (Φ.pull f)) := by
    rw [hT', hT']
    have := hP.irreducible
    exact nonempty_lift_of_eq f (hΦ f)
  have i₁ (P Q : SmoothSpace k) : ∃ p : (E.tensor.obj P).obj Q ⟶ P,
      Nonempty ((E.ext P Q).flip.obj (one Q) ≅ Φ.pull p) := by
    obtain ⟨p, ⟨e⟩⟩ := exists_flip_obj_iso (hT P Q) (hE P Q)
    exact ⟨p, ⟨(E.ext P Q).flip.mapIso (eqToIso (hone Q)) ≪≫ e ≪≫ eqToIso (hΦ p).symm⟩⟩
  have i₂ (P Q : SmoothSpace k) : ∃ p : (E.tensor.obj P).obj Q ⟶ Q,
      Nonempty ((E.ext P Q).obj (one P) ≅ Φ.pull p) := by
    obtain ⟨p, ⟨e⟩⟩ := exists_obj_iso (hT P Q) (hE P Q)
    exact ⟨p, ⟨(E.ext P Q).mapIso (eqToIso (hone P)) ≪≫ e ≪≫ eqToIso (hΦ p).symm⟩⟩
  choose fst i₁ using i₁
  choose snd i₂ using i₂
  refine ⟨{
    trans := T
    good := IsGoodSpace
    good_tensor := fun {P Q} hP hQ => ?_
    lift := fun hP f => (ℓ hP f).some
    one := one
    fst := fst
    snd := snd
    fstIso := fun P Q => (i₁ P Q).some
    sndIso := fun P Q => (i₂ P Q).some
    cell := fun {P} A => IsCellModule P.toOver A
    cell_one := fun {P} hP => ?_
    cell_ext := fun {P Q} hP hQ {A B} hA hB => ?_
    cell_pull_one := fun {P Q} hP f => ?_
    nonempty_dual := fun {P} hP {A} hA => ?_
    exists_smul_id := fun _ _ hA e => hA.exists_smul_id_eq e
    not_isZero := fun _ _ hA => hA.not_isZero
    exists_class := fun {P} hP {A} hA => ?_
    exists_test := fun {P} hP {A} hA => ?_
    tame := fun A => IsCoherentDModule A
    tame_of_cell := fun _ _ hA => hA.isHolonomicDModule.1
    tame_pull := fun {P Q} _ f {A} hA => ?_
    bijective_product := fun {P Q} hP hQ {A A' B B'} hA hA' hB hB' n => ?_ }, fun _ h => h, ?_⟩
  · rw [hT]
    exact hP.prod hQ
  · have := hP.irreducible
    rw [hone]
    exact isCellModule_structureModule
  · exact isCellModule_ext_obj_obj (hT P Q) (hE P Q) hP hQ hA hB
  · have := hP.irreducible
    rw [hone, hΦ]
    exact isCellModule_structureModule.of_iso (transferPullbackEvalIso f.map).symm
  · have := hP.quasiCompact
    have := compactSpace_of_quasiCompact P.toOver
    rw [hT']
    exact hA.nonempty_dual
  · have := hP.separated
    have := hP.quasiCompact
    rw [hone]
    exact hA.exists_ext
  · rw [hone]
    exact exists_testClass_of_eq (@hΦ) hP hA
  · rw [hΦ]
    exact isCoherentDModule_transferPullback f.map hA
  · have := hP.quasiCompact
    have := hQ.quasiCompact
    exact ExtExternal.bijective_product_of_abelian_eq
      (bijective_product_modules (congrArg SmoothSpace.toOver (hT P Q)) (hE P Q) hA hA' hB hB' n)
      rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl
  · rintro P A _ ⟨⟩ h
    exact h

end Fields

/-- **External products of D-modules have self-dualities.** -/
theorem exists_smoothProductDuality (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ D : ProductDuality.{u, u + 1} (smoothExternalSystem k) k, (∀ P, IsGoodSpace P → D.good P) ∧
      ∀ {P : SmoothSpace k} (M : P.Modules), IsCellModule P.toOver M → D.cell M := by
  obtain ⟨D, h, h'⟩ := exists_productDuality_of_eq (by rfl) (by rfl) (by rfl) (by rfl)
    (Φ := smoothPullbackSystem k) (fun _ => HEq.rfl) (E := smoothExternalSystem k)
    (fun _ _ => rfl) (fun _ _ => HEq.rfl)
  exact ⟨D, h, fun M hM => h' M M HEq.rfl hM⟩

end SatakeTheory

end
