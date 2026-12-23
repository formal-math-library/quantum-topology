import Canon.Lemmas.LanglandsSatake.Fibre.InvarianceWindows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PointProductsInstance
import Canon.Lemmas.SatakeTheory.PairData.CarriesProducts

/-!
# Products of classes along a chart, out of any units

Along the chart `(X × J) × A' ⟶ X × A` given by a map `A' ⟶ A` and an action of `J` on `A`, under
which the classes of a module are invariant, products of classes are carried to products.  Here the
classes are out of any objects isomorphic to the inverse images of the functions of the point.

## Main definitions

* `SatakeTheory.HasSndUnit`, `SatakeTheory.HasFstUnit`: inverse image along a projection is the product
  with the functions of the other factor.
* `SatakeTheory.InvariantClassesAlong`: invariance of the classes of a module.

## Main results

* `SatakeTheory.carriesProducts_chart`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LanglandsSatake
  SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

section Units

variable {C₀ : Type*} [Category* C₀] {C₁ : Type*} [Category* C₁] {C₂ : Type*} [Category* C₂]
  {D : Type*} [Category* D]

/-- **A functor of the second factor is the product with the functions** `j O` of the first factor,
and takes the functions `a O` to the product `ι` of functions. -/
def HasSndUnit (B : C₁ ⥤ C₂ ⥤ D) (p : C₂ ⥤ D) (j : C₀ ⥤ C₁) (a : C₀ ⥤ C₂) {r : C₀ ⥤ D}
    (c : r ⟶ a ⋙ p) (O : C₀) (ι : r.obj O ⟶ (B.obj (j.obj O)).obj (a.obj O)) : Prop :=
  ∃ lam : p ≅ B.obj (j.obj O), c.app O ≫ lam.hom.app (a.obj O) = ι

/-- **A functor of the first factor is the product with the functions** `a O` of the second factor,
and takes the functions `j O` to the product `ι` of functions. -/
def HasFstUnit (B : C₁ ⥤ C₂ ⥤ D) (p : C₁ ⥤ D) (j : C₀ ⥤ C₁) (a : C₀ ⥤ C₂) {r : C₀ ⥤ D}
    (c : r ⟶ j ⋙ p) (O : C₀) (ι : r.obj O ⟶ (B.obj (j.obj O)).obj (a.obj O)) : Prop :=
  ∃ kap : p ≅ B.flip.obj (a.obj O), c.app O ≫ kap.hom.app (j.obj O) = ι

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ} {N : AssociatorSystem E}

variable (Φ) in
/-- The inverse image of an object. -/
def pulled {P Q : V} (f : P ⟶ Q) (O : M Q) : M P := (Φ.pull f).obj O

/-- Inverse image along a second projection is the product with the functions of the point. -/
def SndUnitAlong (U : PointProducts N) {J A : V} (p : (E.tensor.obj J).obj A ⟶ A) : Prop :=
  HasSndUnit (E.ext J A) (Φ.pull p) (Φ.pull (U.terminal.from J)) (Φ.pull (U.terminal.from A))
    (Φ.compMap p _ _ (U.terminal.hom_ext _ _)) U.O (U.iota J A)

/-- Inverse image along a first projection is the product with the functions of the point. -/
def FstUnitAlong (U : PointProducts N) {J A : V} (p : (E.tensor.obj J).obj A ⟶ J) : Prop :=
  HasFstUnit (E.ext J A) (Φ.pull p) (Φ.pull (U.terminal.from J)) (Φ.pull (U.terminal.from A))
    (Φ.compMap p _ _ (U.terminal.hom_ext _ _)) U.O (U.iota J A)

variable {pt : V} {T : IsTerminal pt} {O : M pt} {π : ∀ P, P ⟶ pt}
  {iota : ∀ P Q, (Φ.pull (π ((E.tensor.obj P).obj Q))).obj O ⟶
    ((E.ext P Q).obj ((Φ.pull (π P)).obj O)).obj ((Φ.pull (π Q)).obj O)}
  (htheta : ∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W), IotaTheta T O π iota f g)
  (hassoc : ∀ P Q R : V, IotaAssoc T O π iota N P Q R) {J A : V}

/-- The comparison along the second projection over products written with named maps. -/
theorem sndUnitAlong_ofMaps {p : (E.tensor.obj J).obj A ⟶ A}
    (h : HasSndUnit (E.ext J A) (Φ.pull p) (Φ.pull (π J)) (Φ.pull (π A))
      (Φ.compMap p _ _ (T.hom_ext _ _)) O (iota J A)) :
    SndUnitAlong (PointProducts.ofMaps T O π iota N htheta hassoc) p := by
  obtain rfl : π = fun P => T.from P := funext fun P => T.hom_ext _ _
  exact h

/-- The comparison along the first projection over products written with named maps. -/
theorem fstUnitAlong_ofMaps {p : (E.tensor.obj J).obj A ⟶ J}
    (h : HasFstUnit (E.ext J A) (Φ.pull p) (Φ.pull (π J)) (Φ.pull (π A))
      (Φ.compMap p _ _ (T.hom_ext _ _)) O (iota J A)) :
    FstUnitAlong (PointProducts.ofMaps T O π iota N htheta hassoc) p := by
  obtain rfl : π = fun P => T.from P := funext fun P => T.hom_ext _ _
  exact h

end Units

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  {N : AssociatorSystem E} (U : PointProducts N)

/-- **Invariance of the classes of a module**: one isomorphism of its inverse images along two maps
carries the inverse images of classes to each other. -/
def InvariantClassesAlong {S A : V} (act pr : S ⟶ A) (B : M A) : Prop :=
  ∃ i : (Φ.pull act).obj B ≅ (Φ.pull pr).obj B,
    ∀ y : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from A)).obj U.O) B n,
      Φ.actClasses U.O act (U.terminal.from A) (U.terminal.from S) (U.terminal.hom_ext _ _)
          (gradedOf i.hom) y =
        Φ.actClasses U.O pr (U.terminal.from A) (U.terminal.from S) (U.terminal.hom_ext _ _)
          (gradedOf (𝟙 ((Φ.pull pr).obj B))) y

variable [∀ P, EnoughInjectives (M P)]

omit [∀ P, EnoughInjectives (M P)] in
/-- Products of classes followed by a map of the second target. -/
theorem gradedPost_extClasses_right {P Q : V} {A A' : M P} {B B' B'' : M Q}
    (x : ∀ n, Ext.{w} A A' n) (y : ∀ n, Ext.{w} B B' n) (g : B' ⟶ B'') :
    gradedPost (E.extClasses x y) (E.emap (𝟙 A') g) = E.extClasses x (gradedPost y g) := by
  simp only [ExternalSystem.extClasses, ExternalSystem.emap, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp]
  rw [gradedMap_gradedPost, gradedComp_gradedPost]

variable
  [hc : ∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  [hid : ∀ (P : V) (K : M P), IsIso ((Φ.idMap P).app K)]
  [hθ : ∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W), IsIso (E.theta f g A B)]
  [hN : ∀ {P Q R : V} (A : M P) (B : M Q) (C : M R), IsIso (N.assocM A B C)]
  [∀ P Q, IsIso (U.iota P Q)] {X J A A' : V}
  {act prA : (E.tensor.obj J).obj A ⟶ A} {prX : (E.tensor.obj X).obj J ⟶ X}
  (hA : SndUnitAlong U prA) (hX : FstUnitAlong U prX)
  {B : M A} (hB : InvariantClassesAlong U act prA B)
  (g : A' ⟶ A) {h : (E.tensor.obj ((E.tensor.obj X).obj J)).obj A' ⟶ (E.tensor.obj X).obj A}
  (hh : E.tmap (𝟙 _) g ≫ N.assocV X J A ≫ E.tmap (𝟙 X) act = h)
  -- the units
  {OX : M X} (aX : pulled Φ (U.terminal.from X) U.O ≅ OX)
  {OA : M A} (aA : pulled Φ (U.terminal.from A) U.O ≅ OA)
  {OXA : M ((E.tensor.obj X).obj A)} (v : OXA ≅ ((E.ext X A).obj OX).obj OA)
  {OXJ : M ((E.tensor.obj X).obj J)} (eX : (Φ.pull prX).obj OX ≅ OXJ)
  {OA' : M A'} (eA : (Φ.pull g).obj OA ≅ OA') {B' : M A'} (θ : (Φ.pull g).obj B ≅ B')

include hA hX hB hh aX aA in
/-- **Products of classes along a chart**, out of units isomorphic to those of the point. -/
theorem carriesProducts_chart (C : M X) :
    CarriesProducts (Φ.pull h) (E.ext X A) (E.ext ((E.tensor.obj X).obj J) A') (Φ.pull prX)
      (Φ.pull g) C v eX eA θ := by
  obtain ⟨lam, hlam⟩ := hA
  obtain ⟨kap, hkap⟩ := hX
  obtain ⟨i, hi⟩ := hB
  change (Φ.pull (U.terminal.from X)).obj U.O ≅ OX at aX
  change (Φ.pull (U.terminal.from A)).obj U.O ≅ OA at aA
  obtain ⟨w, m, hw, hm, H⟩ :=
    U.exists_gradedPost_gradedMap_extClasses_eq_comp lam hlam kap hkap i.hom hi g hh C
  let a : OXA ⟶ _ := v.hom ≫ E.emap aX.inv aA.inv
  let b := E.emap ((Φ.pull prX).map aX.hom) ((Φ.pull g).map aA.hom)
  let c := E.emap eX.inv eA.inv
  have ha : IsIso a := by unfold a ExternalSystem.emap; infer_instance
  have hb : IsIso b := by unfold b ExternalSystem.emap; infer_instance
  have hcc : IsIso c := by unfold c ExternalSystem.emap; infer_instance
  refine ⟨c ≫ inv ((Φ.pull h).map a ≫ w ≫ b), m ≫ E.emap (𝟙 _) θ.hom, inferInstance, ?_,
    fun x y => ?_⟩
  · unfold ExternalSystem.emap; infer_instance
  have hxy : gradedPre v.hom (E.extClasses x y) =
      gradedPre a (E.extClasses (gradedPre aX.hom x) (gradedPre aA.hom y)) := by
    rw [E.extClasses_gradedPre, gradedPre_gradedPre]
    congr 1
    simp [a, ExternalSystem.emap]
  change gradedPre _ (gradedPost (gradedMap (Φ.pull h) (gradedPre v.hom (E.extClasses x y))) _) =
    E.extClasses (gradedPre eX.inv (gradedMap (Φ.pull prX) x))
      (gradedPre eA.inv (gradedPost (gradedMap (Φ.pull g) y) θ.hom))
  rw [hxy, gradedMap_gradedPre, gradedPre_gradedPost, ← gradedPost_gradedPost, H,
    gradedPre_gradedPost, gradedPost_extClasses_right, gradedMap_gradedPre, gradedMap_gradedPre,
    gradedPre_gradedPost, E.extClasses_gradedPre, E.extClasses_gradedPre]
  simp only [gradedPre_gradedPre]
  congr 1
  simp [b, c]

set_option linter.checkUnivs false in
/-- An abelian category, for comparing its structure at once. -/
structure AbelianCategory where
  /-- The objects. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]

include hA hX hB hh aX aA in
omit v eX eA θ OXA OXJ OA' B' in
/-- **Products of classes along a chart**, for functors equal to those of the system between
categories equal to its categories. -/
theorem carriesProducts_chart_of_eq {𝓧 𝓐 𝓐' K K₁ K' : Type u} [Category.{v} 𝓧] [Abelian 𝓧]
    [HasExt.{w} 𝓧] [Category.{v} 𝓐] [Abelian 𝓐] [HasExt.{w} 𝓐] [Category.{v} 𝓐'] [Abelian 𝓐']
    [HasExt.{w} 𝓐'] [Category.{v} K] [Abelian K] [HasExt.{w} K] [Category.{v} K₁] [Abelian K₁]
    [HasExt.{w} K₁] [Category.{v} K'] [Abelian K'] [HasExt.{w} K']
    (e𝓧 : (⟨𝓧⟩ : AbelianCategory) = ⟨M X⟩) (e𝓐 : (⟨𝓐⟩ : AbelianCategory) = ⟨M A⟩)
    (e𝓐' : (⟨𝓐'⟩ : AbelianCategory) = ⟨M A'⟩)
    (eK : (⟨K⟩ : AbelianCategory) = ⟨M ((E.tensor.obj X).obj A)⟩)
    (eK₁ : (⟨K₁⟩ : AbelianCategory) = ⟨M ((E.tensor.obj X).obj J)⟩)
    (eK' : (⟨K'⟩ : AbelianCategory) = ⟨M ((E.tensor.obj ((E.tensor.obj X).obj J)).obj A')⟩)
    {F : K ⥤ K'} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {T : 𝓧 ⥤ 𝓐 ⥤ K} [∀ Z, (T.obj Z).Additive]
    [∀ Z, PreservesFiniteLimits (T.obj Z)] [∀ Z, PreservesFiniteColimits (T.obj Z)]
    [∀ Y, (T.flip.obj Y).Additive]
    [∀ Y, PreservesFiniteLimits (T.flip.obj Y)] [∀ Y, PreservesFiniteColimits (T.flip.obj Y)]
    {T' : K₁ ⥤ 𝓐' ⥤ K'} [∀ Z, (T'.obj Z).Additive]
    [∀ Z, PreservesFiniteLimits (T'.obj Z)] [∀ Z, PreservesFiniteColimits (T'.obj Z)]
    [∀ Y, (T'.flip.obj Y).Additive]
    [∀ Y, PreservesFiniteLimits (T'.flip.obj Y)] [∀ Y, PreservesFiniteColimits (T'.flip.obj Y)]
    {p : 𝓧 ⥤ K₁} [p.Additive] [PreservesFiniteLimits p] [PreservesFiniteColimits p]
    {r : 𝓐 ⥤ 𝓐'} [r.Additive] [PreservesFiniteLimits r] [PreservesFiniteColimits r]
    (hF : HEq F (Φ.pull h)) (hT : HEq T (E.ext X A))
    (hT' : HEq T' (E.ext ((E.tensor.obj X).obj J) A')) (hp : HEq p (Φ.pull prX))
    (hr : HEq r (Φ.pull g)) {PX C : 𝓧} (hPX : HEq PX OX) {PA B₀ : 𝓐} (hPA : HEq PA OA)
    (hB₀ : HEq B₀ B) {OXA : K} {OXJ : K₁} {OA' B' : 𝓐'} (v : OXA ≅ (T.obj PX).obj PA)
    (eX : p.obj PX ≅ OXJ) (eA : r.obj PA ≅ OA') (θ : r.obj B₀ ≅ B') :
    CarriesProducts F T T' p r C v eX eA θ := by
  cases e𝓧
  cases e𝓐
  cases e𝓐'
  cases eK
  cases eK₁
  cases eK'
  cases hF
  cases hT
  cases hT'
  cases hp
  cases hr
  cases hPX
  cases hPA
  cases hB₀
  exact carriesProducts_chart U hA hX hB g hh aX aA v eX eA θ C

end SatakePackage.SatakeTheory

end
