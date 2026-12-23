import Canon.Lemmas.LanglandsSatake.Convolution.ClassHomsComposite
import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesWhisker
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.IsoComposite
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SquareComposite
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothSystemInstances

/-!
# Following the product of an object with a universal class of D-modules

Over smooth spaces let `p` be the class of a family universal along `μ : P ⟶ U` among those graded
by codimension, and `A` a module on `Q`. When the comparison along `1 × μ` has an invertible
derived mate at the parts, following the product of `A` with `p` is a bijection from the classes
graded by codimension along `f : Q × U ⟶ D` to those along `(1 × μ) ≫ f`, and following a map
along an isomorphism by an isomorphism on after it one to those along the composite.

## Main results

* `LanglandsSatake.bijOn_comp_classHom_square`, `LanglandsSatake.bijOn_comp_classHom_iso`
* `LanglandsSatake.bijOn_comp_classHom_square_iso`, `LanglandsSatake.prodHom_id_classHom`
-/

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

open PullbackSystem PullbackSystem.Classes

section Abstract

variable {V : Type*} [Category* V] {M : V → Type*} [∀ P, Category* (M P)] [∀ P, Abelian (M P)]
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)] {Φ : PullbackSystem M}
  (E : ExternalSystem Φ) {P U Q : V} (μ : P ⟶ U) {Z : M U} {K : M P}
  {x : ∀ n, Abelian.Ext ((Φ.pull μ).obj Z) K n} (hx : IsEven x) (A : M Q)

omit [∀ P, EnoughInjectives (M P)] in
include hx in
/-- The family of a product with an object on the left is even. -/
theorem isEven_thetaRight_gradedMap :
    IsEven (gradedPre ((E.thetaRight μ A).app Z) (LanglandsSatake.gradedMap ((E.ext Q P).obj A)
        x)) :=
  (hx.gradedMap _).gradedPre _

/-- The product of an object with the map of a family is the map of the family of the product. -/
theorem prodHom_id_classHom :
    E.prodHom (𝟙 (⟨Q, A⟩ : Φ.Classes)) (classHom μ x hx : (⟨U, Z⟩ : Φ.Classes) ⟶ ⟨P, K⟩) =
      classHom (E.tmap (𝟙 Q) μ) (gradedPre ((E.thetaRight μ A).app Z)
        (LanglandsSatake.gradedMap ((E.ext Q P).obj A) x)) (isEven_thetaRight_gradedMap E μ hx A) :=
  Hom.ext' rfl ((E.cls_prodHom_id_left μ hx A).trans (gradedPre_id _).symm)

variable {W Y : V} (f : Y ⟶ W) (g : P ⟶ Y) {Z' : M W} {A' : M Y} {B' : M P}

/-- Following the map of a family is a bijection of maps where it is one of families. -/
theorem bijOn_comp_classHom {z : ∀ n, Abelian.Ext ((Φ.pull g).obj A') B' n} (hz : IsEven z)
    {s : Set (∀ n, Abelian.Ext ((Φ.pull f).obj Z') A' n)}
    {t : Set (∀ n, Abelian.Ext ((Φ.pull (g ≫ f)).obj Z') B' n)} (hs : ∀ x ∈ s, IsEven x)
    (hb : Set.BijOn (fun x => gradedPre ((Φ.compMap g f (g ≫ f) rfl).app Z')
      (gradedComp (LanglandsSatake.gradedMap (Φ.pull g) x) z)) s t) :
    Set.BijOn (fun p : (⟨W, Z'⟩ : Φ.Classes) ⟶ ⟨Y, A'⟩ => p ≫ classHom g z hz)
      {p | ∃ x, ∃ hx : IsEven x, x ∈ s ∧ p = classHom f x hx}
      {p | ∃ x, ∃ hx : IsEven x, x ∈ t ∧ p = classHom (g ≫ f) x hx} :=
  bijOn_comp_classHoms f (classHom g z hz) hs hb

end Abstract

attribute [local instance] preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-- The maps of graded classes along `f` of the families graded by codimension. -/
private abbrev codimensionHoms {Y W : SmoothSpace k} (f : Y ⟶ W) (δ : ℕ) (Z : W.Modules)
    (A : Y.Modules) :
    Set ((⟨W, Z⟩ : (smoothPullbackSystem k).Classes) ⟶ ⟨Y, A⟩) :=
  {p | ∃ x, ∃ hx : IsEven x, x ∈ codimensionClasses f.map δ Z A ∧ p = classHom f x hx}

omit [IsAlgClosed k] in
/-- The comparison of composites of the system of D-modules is invertible. -/
theorem isIso_compMap_app {Q P W : SmoothSpace k} (g : Q ⟶ P) (f : P ⟶ W) {h : Q ⟶ W}
    (e : g ≫ f = h) (Z : W.Modules) :
    IsIso (((smoothPullbackSystem k).compMap g f h e).app Z) :=
  ((transferPullbackCompareIso g.map f.map (congrArg SmoothSpace.Hom.map e)).app Z).isIso_hom

variable [∀ T : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  {P U P' U' D : SmoothSpace k} [CompactSpace P.toOver.left] [CompactSpace P'.toOver.left]
  [CompactSpace U'.toOver.left] (μ : P ⟶ U) (g : P' ⟶ U') (f : U' ⟶ D)
  {a : U.Modules ⥤ U'.Modules} [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : P.Modules ⥤ P'.Modules} [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  (θ : a ⋙ (smoothPullbackSystem k).pull g ⟶ (smoothPullbackSystem k).pull μ ⋙ b)
  {K : P.Modules} {V : U.Modules}

/-- **Following the class of the image of a universal family along a square is a bijection.** -/
theorem bijOn_comp_classHom_square (δ δ' : ℕ)
    (hp : ∀ r : ℤ, b.map ((clopenProjection (differentialOperatorSheaf P.toOver)
        (isClosed_relativeDimensionPart μ.map r)).app K) =
      (clopenProjection (differentialOperatorSheaf P'.toOver)
        (isClosed_relativeDimensionPart g.map r)).app (b.obj K))
    (hne : ∀ r, relativeDimensionPart g.map r ≠ ⊥ → relativeDimensionPart μ.map r ≠ ⊥)
    (hθ : ∀ r : PartIndex μ.map, IsIso ((derivedMate
      (transferBimodule μ.map).sheafTensorHomAdjunction
      (transferBimodule g.map).sheafTensorHomAdjunction θ).app (((singleFunctor _ 0).obj
        ((extendFromOpen (relativeDimensionPart μ.map r.1)
          (differentialOperatorSheaf P.toOver)).obj K))⟦r.1 - (δ' : ℤ)⟧)))
    [((directImage μ.map).obj ((singleFunctor _ 0).obj K)).IsGE (-(δ' : ℤ))] {bd : ℤ}
    [((directImage μ.map).obj ((singleFunctor _ 0).obj K)).IsLE bd]
    {ψ : ∀ n, Abelian.Ext (((smoothPullbackSystem k).pull μ).obj V) K n}
    (hψ : ψ ∈ codimensionClasses μ.map δ' V K)
    (huniv : ∀ W, Set.BijOn (fun h : W ⟶ V => gradedPre ((modulePullback μ.map).map h) ψ) Set.univ
      (codimensionClasses μ.map δ' W K : Set _))
    (hq : ∀ q, ((directImage f.map).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage g.map).obj ((singleFunctor _ 0).obj (b.obj K)))))).IsGE (-(δ : ℤ)))
    (hψe : IsEven (gradedPre (θ.app V) (LanglandsSatake.gradedMap b ψ)))
    {W : D.Modules} (heven : ∀ x ∈ codimensionClasses f.map δ W (a.obj V), IsEven x) :
    Set.BijOn (fun p => p ≫ (classHom g (gradedPre (θ.app V) (LanglandsSatake.gradedMap b ψ)) hψe :
        (⟨U', a.obj V⟩ : (smoothPullbackSystem k).Classes) ⟶ ⟨P', b.obj K⟩))
      (codimensionHoms f δ W (a.obj V)) (codimensionHoms (g ≫ f) (δ' + δ) W (b.obj K)) := by
  let γ : (modulePullback (g.map ≫ f.map)).obj W ⟶
      (modulePullback g.map).obj ((modulePullback f.map).obj W) :=
    ((smoothPullbackSystem k).compMap g f (g ≫ f) rfl).app W
  have : IsIso γ := isIso_compMap_app g f rfl W
  exact bijOn_comp_classHom (Φ := smoothPullbackSystem k) f g hψe heven
    (bijOn_gradedComp_codimensionClasses_of_square μ.map g.map f.map θ δ δ' hp hne hθ (bd := bd) hψ
        huniv hq W γ)

/-- The families graded by codimension along the composite of a square with a map are even when
those along the map and the image of the universal family are. -/
theorem isEven_of_mem_codimensionClasses_square (δ δ' : ℕ)
    (hp : ∀ r : ℤ, b.map ((clopenProjection (differentialOperatorSheaf P.toOver)
        (isClosed_relativeDimensionPart μ.map r)).app K) =
      (clopenProjection (differentialOperatorSheaf P'.toOver)
        (isClosed_relativeDimensionPart g.map r)).app (b.obj K))
    (hne : ∀ r, relativeDimensionPart g.map r ≠ ⊥ → relativeDimensionPart μ.map r ≠ ⊥)
    (hθ : ∀ r : PartIndex μ.map, IsIso ((derivedMate
      (transferBimodule μ.map).sheafTensorHomAdjunction
      (transferBimodule g.map).sheafTensorHomAdjunction θ).app (((singleFunctor _ 0).obj
        ((extendFromOpen (relativeDimensionPart μ.map r.1)
          (differentialOperatorSheaf P.toOver)).obj K))⟦r.1 - (δ' : ℤ)⟧)))
    [((directImage μ.map).obj ((singleFunctor _ 0).obj K)).IsGE (-(δ' : ℤ))] {bd : ℤ}
    [((directImage μ.map).obj ((singleFunctor _ 0).obj K)).IsLE bd]
    {ψ : ∀ n, Abelian.Ext (((smoothPullbackSystem k).pull μ).obj V) K n}
    (hψ : ψ ∈ codimensionClasses μ.map δ' V K)
    (huniv : ∀ W, Set.BijOn (fun h : W ⟶ V => gradedPre ((modulePullback μ.map).map h) ψ) Set.univ
      (codimensionClasses μ.map δ' W K : Set _))
    (hq : ∀ q, ((directImage f.map).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage g.map).obj ((singleFunctor _ 0).obj (b.obj K)))))).IsGE (-(δ : ℤ)))
    (hψe : IsEven (gradedPre (θ.app V) (LanglandsSatake.gradedMap b ψ)))
    {W : D.Modules} (heven : ∀ x ∈ codimensionClasses f.map δ W (a.obj V), IsEven x) :
    ∀ x ∈ codimensionClasses (g ≫ f).map (δ' + δ) W (b.obj K), IsEven x :=
        zeta% reduceProj% clean% by
  intro x hx
  let γ : (modulePullback (g.map ≫ f.map)).obj W ⟶
      (modulePullback g.map).obj ((modulePullback f.map).obj W) :=
    ((smoothPullbackSystem k).compMap g f (g ≫ f) rfl).app W
  have : IsIso γ := isIso_compMap_app g f rfl W
  obtain ⟨y, hy, rfl⟩ := (bijOn_gradedComp_codimensionClasses_of_square μ.map g.map f.map θ δ δ'
    hp hne hθ (bd := bd) hψ huniv hq W γ).surjOn hx
  let z : ∀ n, Abelian.Ext ((modulePullback g.map).obj (a.obj V)) (b.obj K) n :=
    gradedPre (θ.app V) (LanglandsSatake.gradedMap b ψ)
  have hz : IsEven z := hψe
  exact IsEven.gradedPre γ
    (IsEven.gradedComp ((heven y hy).gradedMap (modulePullback g.map)) hz)

omit [IsAlgClosed k] [CompactSpace P.toOver.left] [CompactSpace P'.toOver.left]
  [CompactSpace U'.toOver.left] [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))] in
/-- **Following a map along an isomorphism by an isomorphism is a bijection.** -/
theorem bijOn_comp_classHom_iso (e : P' ⟶ P) [IsIso e.map.left] (f : P ⟶ D) {δ : ℕ}
    {B : P'.Modules} (m : ((smoothPullbackSystem k).pull e).obj K ⟶ B) [IsIso m] {W : D.Modules}
    (heven : ∀ x ∈ codimensionClasses f.map δ W K, IsEven x) :
    Set.BijOn (fun p => p ≫ (classHom e (gradedOf m) (isEven_gradedOf m) :
        (⟨P, K⟩ : (smoothPullbackSystem k).Classes) ⟶ ⟨P', B⟩))
      (codimensionHoms f δ W K) (codimensionHoms (e ≫ f) δ W B) := by
  let γ : (modulePullback (e.map ≫ f.map)).obj W ⟶
      (modulePullback e.map).obj ((modulePullback f.map).obj W) :=
    ((smoothPullbackSystem k).compMap e f (e ≫ f) rfl).app W
  have : IsIso γ := isIso_compMap_app e f rfl W
  let m' : (modulePullback e.map).obj K ⟶ B := m
  have : IsIso m' := ‹IsIso m›
  refine bijOn_comp_classHom (Φ := smoothPullbackSystem k) f e (isEven_gradedOf m) heven ?_
  exact (bijOn_gradedPost_gradedMap_codimensionClasses e.map f.map (δ := δ) (M := W) m' γ).congr
    fun x _ => congrArg (gradedPre γ) (gradedComp_gradedOf _ m').symm

/-- **Following the class of the image of a universal family along a square and then an
isomorphism is a bijection**, as for a product with an object followed by the associativity. -/
theorem bijOn_comp_classHom_square_iso {P'' : SmoothSpace k} (e : P'' ⟶ P') [IsIso e.map.left]
    {h : P'' ⟶ D} (eh : e ≫ g ≫ f = h) {B : P''.Modules}
    (m : ((smoothPullbackSystem k).pull e).obj (b.obj K) ⟶ B) [IsIso m] (δ δ' : ℕ)
    (hp : ∀ r : ℤ, b.map ((clopenProjection (differentialOperatorSheaf P.toOver)
        (isClosed_relativeDimensionPart μ.map r)).app K) =
      (clopenProjection (differentialOperatorSheaf P'.toOver)
        (isClosed_relativeDimensionPart g.map r)).app (b.obj K))
    (hne : ∀ r, relativeDimensionPart g.map r ≠ ⊥ → relativeDimensionPart μ.map r ≠ ⊥)
    (hθ : ∀ r : PartIndex μ.map, IsIso ((derivedMate
      (transferBimodule μ.map).sheafTensorHomAdjunction
      (transferBimodule g.map).sheafTensorHomAdjunction θ).app (((singleFunctor _ 0).obj
        ((extendFromOpen (relativeDimensionPart μ.map r.1)
          (differentialOperatorSheaf P.toOver)).obj K))⟦r.1 - (δ' : ℤ)⟧)))
    [((directImage μ.map).obj ((singleFunctor _ 0).obj K)).IsGE (-(δ' : ℤ))] {bd : ℤ}
    [((directImage μ.map).obj ((singleFunctor _ 0).obj K)).IsLE bd]
    {ψ : ∀ n, Abelian.Ext (((smoothPullbackSystem k).pull μ).obj V) K n}
    (hψ : ψ ∈ codimensionClasses μ.map δ' V K)
    (huniv : ∀ W, Set.BijOn (fun h : W ⟶ V => gradedPre ((modulePullback μ.map).map h) ψ) Set.univ
      (codimensionClasses μ.map δ' W K : Set _))
    (hq : ∀ q, ((directImage f.map).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage g.map).obj ((singleFunctor _ 0).obj (b.obj K)))))).IsGE (-(δ : ℤ)))
    (hψe : IsEven (gradedPre (θ.app V) (LanglandsSatake.gradedMap b ψ)))
    {W : D.Modules} (heven : ∀ x ∈ codimensionClasses f.map δ W (a.obj V), IsEven x) :
    Set.BijOn (fun p => p ≫ (classHom g (gradedPre (θ.app V) (LanglandsSatake.gradedMap b ψ)) hψe :
        (⟨U', a.obj V⟩ : (smoothPullbackSystem k).Classes) ⟶ ⟨P', b.obj K⟩) ≫
      classHom e (gradedOf m) (isEven_gradedOf m))
      (codimensionHoms f δ W (a.obj V)) (codimensionHoms h (δ' + δ) W B) := by
  subst eh
  exact ((bijOn_comp_classHom_iso e (g ≫ f) m (isEven_of_mem_codimensionClasses_square μ g f θ δ δ'
    hp hne hθ hψ (bd := bd) huniv hq hψe heven)).comp
      (bijOn_comp_classHom_square μ g f θ δ δ' hp hne hθ hψ (bd := bd) huniv hq hψe heven)).congr
    fun _ _ => Category.assoc _ _ _

end SatakePackage.LanglandsSatake

end
