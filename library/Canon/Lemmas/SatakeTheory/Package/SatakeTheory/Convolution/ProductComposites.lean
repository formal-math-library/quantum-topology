import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.UniversalOfSquares

/-!
# Following the product of an object with a universal family

Over smooth spaces let `ψ` be universal along `μ : P ⟶ U` among the families graded by codimension.
Following its product with an object on either side is a bijection from the classes graded by
codimension along a map `f` to those along the composite of `f` with the product of `μ`, when the
images of the cohomology along this product are bounded.

## Main definitions

* `SatakeTheory.codimensionFamilies`, `SatakeTheory.AreEvenAlong`, `SatakeTheory.IsUniversalAlong`
* `SatakeTheory.IsBoundedImage`, `SatakeTheory.IsBoundedComposite`

## Main results

* `SatakeTheory.bijOn_comp_productHomLeft`, `SatakeTheory.bijOn_comp_productHomRight`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsSatake SatakePackage.LanglandsSatake
  LanglandsSatake.PullbackSystem LanglandsSatake.PullbackSystem.Classes

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback SheafOfModules.hasExt

section Congr

universe v

variable {A B : Type*} [Category* A] [Category* B] {D D' : Type u} {i : Category.{v} D}
  {i' : Category.{v} D'}
  {G : A ⥤ B ⥤ D} {G' : A ⥤ B ⥤ D'} {p : 𝟭 D ⟶ 𝟭 D} {p' : 𝟭 D' ⟶ 𝟭 D'}

/-- A value of a functor of two variables that takes a map to a component of a transformation, for
an equal functor. The functors are variables, so that they are not compared by unfolding. -/
private theorem map_eq_app_congr {X : A} {Y : B} {φ : Y ⟶ Y}
    (h : (G.obj X).map φ = p.app ((G.obj X).obj Y)) (hD : D = D') (hi : i ≍ i') (hG : G ≍ G')
    (hp : p ≍ p') : (G'.obj X).map φ = p'.app ((G'.obj X).obj Y) := by
  subst hD
  cases hi
  cases hG
  cases hp
  exact h

/-- The same for the first variable. -/
private theorem map_flip_eq_app_congr {X : B} {Y : A} {φ : Y ⟶ Y}
    (h : (G.flip.obj X).map φ = p.app ((G.flip.obj X).obj Y)) (hD : D = D') (hi : i ≍ i')
    (hG : G ≍ G') (hp : p ≍ p') : (G'.flip.obj X).map φ = p'.app ((G'.flip.obj X).obj Y) := by
  subst hD
  cases hi
  cases hG
  cases hp
  exact h

end Congr

variable {k : Type u} [Field k]

/-- A variety is a compact space. -/
theorem compactSpace_of_smoothSeparated {X : Over (Spec (CommRingCat.of k))}
    (hX : smoothSeparated k X) : CompactSpace X.left :=
  have := hX.2.2
  compactSpace_of_quasiCompact X

variable [CharZero k] {P' U' Q P U D : SmoothSpace k}

/-- The families graded by codimension along a map, as families of the system of inverse images. -/
def codimensionFamilies (f : U' ⟶ D) (δ : ℕ) (W : D.Modules) (A : U'.Modules) :
    Set (∀ n, Abelian.Ext (((smoothPullbackSystem k).pull f).obj W) A n) :=
  SetLike.coe (codimensionClasses f.map δ W A)

/-- There is a family graded by codimension, zero. -/
theorem exists_mem_codimensionFamilies (f : U' ⟶ D) (δ : ℕ) (W : D.Modules) (A : U'.Modules) :
    ∃ x, x ∈ codimensionFamilies f δ W A :=
  ⟨0, (codimensionClasses f.map δ W A).zero_mem⟩

/-- The families graded by codimension along a map are even. -/
def AreEvenAlong (f : U' ⟶ D) (δ : ℕ) (W : D.Modules) (A : U'.Modules) : Prop :=
  ∀ x ∈ codimensionFamilies f δ W A, IsEven x

/-- A family universal for all modules among those graded by codimension. -/
def IsUniversalAlong (μ : P ⟶ U) (δ : ℕ) {V : U.Modules} {K : P.Modules}
    (ψ : ∀ n, Abelian.Ext (((smoothPullbackSystem k).pull μ).obj V) K n) : Prop :=
  ψ ∈ codimensionFamilies μ δ V K ∧ ∀ W, Set.BijOn
    (fun h : W ⟶ V => gradedPre (((smoothPullbackSystem k).pull μ).map h) ψ) Set.univ
      (codimensionFamilies μ δ W K)

/-- The product of varieties is one. -/
theorem smoothSeparated_tensor (hP : smoothSeparated k P.toOver) (hQ : smoothSeparated k Q.toOver) :
    smoothSeparated k (((smoothExternalSystem k).tensor.obj P).obj Q).toOver :=
  smoothSeparated_prod hP hQ

variable [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]

/-- The image of a module along a map is in degrees at least `-δ`, and bounded above. -/
def IsBoundedImage (f : U' ⟶ D) (K : U'.Modules) (δ : ℕ) : Prop :=
  ((directImage f.map).obj ((singleFunctor _ 0).obj K)).IsGE (-(δ : ℤ)) ∧
    ∃ b : ℤ, ((directImage f.map).obj ((singleFunctor _ 0).obj K)).IsLE b

/-- The images along `f` of the cohomology of the image of a module along `g` are in degrees at
least `-δ`. -/
def IsBoundedComposite (g : P' ⟶ U') (f : U' ⟶ D) (K : P'.Modules) (δ : ℕ) : Prop :=
  ∀ q, ((directImage f.map).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
    ((directImage g.map).obj ((singleFunctor _ 0).obj K))))).IsGE (-(δ : ℤ))

/-- The bounds of a bounded composite. -/
theorem IsBoundedComposite.isGE {g : P' ⟶ U'} {f : U' ⟶ D} {K : P'.Modules} {δ : ℕ}
    (h : IsBoundedComposite g f K δ) (q : ℤ) :
    ((directImage f.map).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage g.map).obj ((singleFunctor _ 0).obj K))))).IsGE (-(δ : ℤ)) :=
  h q

variable [IsAlgClosed k] [∀ T : Over (Spec (CommRingCat.of k)),
    (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint]
  (hP : smoothSeparated k P.toOver) (hU : smoothSeparated k U.toOver)
  (hQ : smoothSeparated k Q.toOver) (μ : P ⟶ U) {K : P.Modules}
  (hK : isQuasicoherentDModule P.toOver K) {δ δ' : ℕ} (hb : IsBoundedImage μ K δ') {V : U.Modules}
  {ψ : ∀ n, Abelian.Ext (((smoothPullbackSystem k).pull μ).obj V) K n} (hψ : IsEven ψ)
  (hu : IsUniversalAlong μ δ' ψ)

include hP hU hQ hK hb hu in
/-- **Following the product of an object on the left with a universal family and then an
isomorphism is a bijection.** -/
theorem bijOn_comp_productHomLeft (f : ((smoothExternalSystem k).tensor.obj Q).obj U ⟶ D)
    {h : P' ⟶ D} (e : P' ⟶ ((smoothExternalSystem k).tensor.obj Q).obj P) [IsIso e.map.left]
    (eh : e ≫ (smoothExternalSystem k).tmap (𝟙 Q) μ ≫ f = h)
    {A : Q.Modules} (hA : isQuasicoherentDModule Q.toOver A) {B : P'.Modules}
    (m : ((smoothPullbackSystem k).pull e).obj
      ((((smoothExternalSystem k).ext Q P).obj A).obj K) ⟶ B) [IsIso m]
    (hq : IsBoundedComposite ((smoothExternalSystem k).tmap (𝟙 Q) μ) f
      ((((smoothExternalSystem k).ext Q P).obj A).obj K) δ) {W : D.Modules}
    (heven : AreEvenAlong f δ W ((((smoothExternalSystem k).ext Q U).obj A).obj V)) {ε : ℕ}
    (hε : δ' + δ = ε) :
    Set.BijOn (fun p => p ≫ productHomLeft (smoothExternalSystem k) μ ψ hψ A ≫
        classHom e (gradedOf m) (isEven_gradedOf m))
      (familyHoms f (codimensionFamilies f δ W ((((smoothExternalSystem k).ext Q U).obj A).obj V)))
      (familyHoms h (codimensionFamilies h ε W B)) := by
  subst hε
  have := hP.2.1
  have := hP.2.2
  have := hU.2.1
  have := hQ.2.1
  have := compactSpace_of_smoothSeparated hP
  have := compactSpace_of_smoothSeparated (smoothSeparated_tensor hQ hP)
  have := compactSpace_of_smoothSeparated (smoothSeparated_tensor hQ hU)
  have := hb.1
  obtain ⟨b, hb⟩ := hb.2
  exact bijOn_comp_classHom_square_iso μ ((smoothExternalSystem k).tmap (𝟙 Q) μ) f
    ((smoothExternalSystem k).thetaRight μ A) (K := K) (V := V) e eh (B := B) m δ δ' (bd := b)
    (fun r => map_eq_app_congr (map_clopenProjection_tmap_right μ A K r) rfl HEq.rfl HEq.rfl
      HEq.rfl) (fun _ => relativeDimensionPart_tmap_ne_bot_right μ)
    (fun r => isIso_app_congr (isInvertibleMate_thetaRight μ hA
      (isQuasicoherentDModule_extendFromOpen_of_isClosed
        (isClosed_relativeDimensionPart μ.map r.1) hK) (r.1 - (δ' : ℤ))) rfl rfl HEq.rfl rfl)
    hu.1 hu.2 hq.isGE (isEven_thetaRight_gradedMap (smoothExternalSystem k) μ hψ A) heven

/-- The same for a variable external product, so that the functors are not compared by unfolding. -/
private theorem bijOn_comp_flip (E : ExternalSystem (smoothPullbackSystem k)) (μ : P ⟶ U)
    {K : P.Modules} {δ δ' : ℕ} {V : U.Modules}
    {ψ : ∀ n, Abelian.Ext (((smoothPullbackSystem k).pull μ).obj V) K n} (hψ : IsEven ψ)
    [CompactSpace P.toOver.left] [CompactSpace ((E.tensor.obj P).obj Q).toOver.left]
    [CompactSpace ((E.tensor.obj U).obj Q).toOver.left] (f : (E.tensor.obj U).obj Q ⟶ D)
    {C : Q.Modules} (hp : ∀ r : ℤ, ((E.ext P Q).flip.obj C).map
        ((clopenProjection (differentialOperatorSheaf P.toOver)
          (isClosed_relativeDimensionPart μ.map r)).app K) =
      (clopenProjection (differentialOperatorSheaf ((E.tensor.obj P).obj Q).toOver)
        (isClosed_relativeDimensionPart (E.tmap μ (𝟙 Q)).map r)).app
          (((E.ext P Q).flip.obj C).obj K))
    (hne : ∀ r, relativeDimensionPart (E.tmap μ (𝟙 Q)).map r ≠ ⊥ →
      relativeDimensionPart μ.map r ≠ ⊥)
    (hθ : ∀ r : PartIndex μ.map, IsInvertibleMate μ (E.tmap μ (𝟙 Q)) (E.thetaLeft μ C)
      ((extendFromOpen (relativeDimensionPart μ.map r.1)
        (differentialOperatorSheaf P.toOver)).obj K) (r.1 - (δ' : ℤ)))
    (hb : IsBoundedImage μ K δ') (hu : IsUniversalAlong μ δ' ψ)
    (hq : IsBoundedComposite (E.tmap μ (𝟙 Q)) f (((E.ext P Q).flip.obj C).obj K) δ)
    {W : D.Modules} (heven : AreEvenAlong f δ W (((E.ext U Q).flip.obj C).obj V)) :
    Set.BijOn (fun p => p ≫ productHomFlip E μ ψ hψ C)
      (familyHoms f (codimensionFamilies f δ W (((E.ext U Q).flip.obj C).obj V)))
      (familyHoms (E.tmap μ (𝟙 Q) ≫ f) (codimensionFamilies (E.tmap μ (𝟙 Q) ≫ f) (δ' + δ) W
        (((E.ext P Q).flip.obj C).obj K))) := by
  have := hb.1
  obtain ⟨b, hb⟩ := hb.2
  exact bijOn_comp_classHom_square μ (E.tmap μ (𝟙 Q)) f (E.thetaLeft μ C) (K := K) (V := V) δ δ'
    (bd := b) hp hne (fun r => isIso_app_congr (hθ r) rfl rfl HEq.rfl rfl) hu.1 hu.2 hq.isGE
    (isEven_thetaLeft_gradedMap E μ hψ C) heven

include hP hU hQ hK hb hu in
/-- The same in the flipped spelling, for an object on the right. -/
theorem bijOn_comp_productHomFlip (f : ((smoothExternalSystem k).tensor.obj U).obj Q ⟶ D)
    {C : Q.Modules} (hC : isQuasicoherentDModule Q.toOver C)
    (hq : IsBoundedComposite ((smoothExternalSystem k).tmap μ (𝟙 Q)) f
      ((((smoothExternalSystem k).ext P Q).flip.obj C).obj K) δ) {W : D.Modules}
    (heven : AreEvenAlong f δ W ((((smoothExternalSystem k).ext U Q).flip.obj C).obj V)) :
    Set.BijOn (fun p => p ≫ productHomFlip (smoothExternalSystem k) μ ψ hψ C)
      (familyHoms f (codimensionFamilies f δ W
        ((((smoothExternalSystem k).ext U Q).flip.obj C).obj V)))
      (familyHoms ((smoothExternalSystem k).tmap μ (𝟙 Q) ≫ f)
        (codimensionFamilies ((smoothExternalSystem k).tmap μ (𝟙 Q) ≫ f) (δ' + δ) W
          ((((smoothExternalSystem k).ext P Q).flip.obj C).obj K))) := by
  have := hP.2.1
  have := hP.2.2
  have := hU.2.1
  have := hQ.2.1
  have := compactSpace_of_smoothSeparated hP
  have := compactSpace_of_smoothSeparated (smoothSeparated_tensor hP hQ)
  have := compactSpace_of_smoothSeparated (smoothSeparated_tensor hU hQ)
  exact bijOn_comp_flip (smoothExternalSystem k) μ hψ f
    (fun r => map_flip_eq_app_congr (map_clopenProjection_tmap_left μ K C r) rfl HEq.rfl HEq.rfl
      HEq.rfl) (fun _ => relativeDimensionPart_tmap_ne_bot_left μ)
    (fun r => isInvertibleMate_thetaLeft μ hC (isQuasicoherentDModule_extendFromOpen_of_isClosed
      (isClosed_relativeDimensionPart μ.map r.1) hK) (r.1 - (δ' : ℤ))) hb hu hq heven

include hP hU hQ hK hb hu in
/-- **Following the product of a universal family with an object on the right is a bijection.** -/
theorem bijOn_comp_productHomRight (f : ((smoothExternalSystem k).tensor.obj U).obj Q ⟶ D)
    {C : Q.Modules} (hC : isQuasicoherentDModule Q.toOver C)
    (hq : IsBoundedComposite ((smoothExternalSystem k).tmap μ (𝟙 Q)) f
      ((((smoothExternalSystem k).ext P Q).obj K).obj C) δ) {W : D.Modules}
    (heven : AreEvenAlong f δ W ((((smoothExternalSystem k).ext U Q).obj V).obj C)) :
    Set.BijOn (fun p => p ≫ productHomRight (smoothExternalSystem k) μ ψ hψ C)
      (familyHoms f (codimensionFamilies f δ W ((((smoothExternalSystem k).ext U Q).obj V).obj C)))
      (familyHoms ((smoothExternalSystem k).tmap μ (𝟙 Q) ≫ f)
        (codimensionFamilies ((smoothExternalSystem k).tmap μ (𝟙 Q) ≫ f) (δ' + δ) W
          ((((smoothExternalSystem k).ext P Q).obj K).obj C))) :=
  bijOn_comp_productHomRight_of_flip (E := smoothExternalSystem k) codimensionFamilies
    (bijOn_comp_productHomFlip hP hU hQ μ hK hb hψ hu f hC
      (prop_flip (E := smoothExternalSystem k) (p := fun A =>
        IsBoundedComposite ((smoothExternalSystem k).tmap μ (𝟙 Q)) f A δ) hq)
      (prop_flip (E := smoothExternalSystem k) (p := fun A => AreEvenAlong f δ W A) heven))

end SatakePackage.SatakeTheory

end
