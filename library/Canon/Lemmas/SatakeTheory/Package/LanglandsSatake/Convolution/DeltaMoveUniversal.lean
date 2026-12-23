import Canon.Lemmas.LanglandsSatake.Convolution.ClassCategoryUniversal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.DeltaMoveRight
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphClassCategory

/-!
# The delta move on the right of a product of the windows

In the pairing data of lifted windows the universal classes with one window fixed are natural
universal families.  So for the product of the windows on the graphs given by universal classes the
product with the member of delta is the inclusion of windows.

## Main results

* `LanglandsSatake.AssociatorSystem.exists_universal_families_flip`
* `LanglandsSatake.nonempty_product_delta_iso`

## Implementation notes

Universal families are a definition, and the families of the system are carried over to those of
the graphs along an equation of maps and functors, so that no functor is opened in a comparison.
-/

noncomputable section

universe w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

namespace DeltaMove

section Family

variable {𝓝 : Type u'} [Category.{v'} 𝓝] {𝓜 : Type u} [Category.{v} 𝓜]
  {𝒮 𝒵 : Type u''} [Category.{v''} 𝒮] [Category.{v''} 𝒵]

/-- **Natural universal families**: the values of a functor represent given families of classes out
of images of modules, naturally. -/
def IsUniversalFamily [Abelian 𝓜] [HasExt.{w} 𝓜] (p : 𝓝 ⥤ 𝓜)
    (K : ∀ (A : 𝓝) (B : 𝓜), Set (∀ n, Ext.{w} (p.obj A) B n)) (L : 𝒵 ⥤ 𝓝) (G : 𝒮 ⥤ 𝓜)
    (F : 𝒮 ⥤ 𝒵) : Prop :=
  ∃ ψ : ∀ X n, Ext.{w} (p.obj (L.obj (F.obj X))) (G.obj X) n,
    (∀ X Z, Set.BijOn (fun g : Z ⟶ F.obj X => gradedPre (p.map (L.map g)) (ψ X)) Set.univ
      (K (L.obj Z) (G.obj X))) ∧
    ∀ {X X' : 𝒮} (g : X ⟶ X'),
      gradedPre (p.map (L.map (F.map g))) (ψ X') = gradedPost (ψ X) (G.map g)

set_option linter.checkUnivs false in
/-- A functor of two variables. -/
structure BifunctorData (𝒜 ℬ : Type u') [Category.{v'} 𝒜] [Category.{v'} ℬ] where
  {𝓜 : Type u}
  {m : Category.{v} 𝓜}
  E : 𝒜 ⥤ ℬ ⥤ 𝓜

/-- The products of the values of a functor with a fixed one. -/
def productsWith {𝒜 ℬ 𝒟 : Type u'} [Category.{v'} 𝒜] [Category.{v'} ℬ] [Category.{v''} 𝒟]
    (E : 𝒜 ⥤ ℬ ⥤ 𝓜) (A : 𝒮 ⥤ 𝒜) (D : 𝒟 ⥤ ℬ) (Y : 𝒟) : 𝒮 ⥤ 𝓜 :=
  Functor.prod' A ((Functor.const _).obj Y ⋙ D) ⋙ Functor.uncurry.obj E

end Family

end DeltaMove

namespace AssociatorSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b))
  (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)
  (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n))

open PullbackSystem PullbackSystem.Classes

/-- **With one window fixed, universal classes are natural universal families.** -/
theorem exists_universal_families_flip
    (hpent : ∀ X Y Z T : Φ.Classes,
      E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
          E.prodHom (N.assoc X Y Z) (𝟙 T) =
        N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T)
    (hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
      x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y)
    (hpost : ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y')
      {x}, x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y')
    (U : (N.classCategory O L μ K hpent hpre hpost).pairing.Universal) {a b c : ℕ} (Y : S a b)
    (heven : ∀ (Z : S a c) (X : S b c), ∀ x ∈ K Z X Y, IsEven x) :
    ∃ ψ : ∀ X : S b c, ∀ n, Ext
        ((Φ.pull (μ a b c)).obj ((L a c).obj (((U.product.tensor a b c).flip.obj Y).obj X)))
        (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n,
      (∀ X Z, Set.BijOn (fun f : Z ⟶ ((U.product.tensor a b c).flip.obj Y).obj X =>
          gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) (ψ X)) Set.univ (K Z X Y)) ∧
      ∀ {X X' : S b c} (g : X ⟶ X'),
        gradedPre ((Φ.pull (μ a b c)).map ((L a c).map
          (((U.product.tensor a b c).flip.obj Y).map g))) (ψ X') =
          gradedPost (ψ X) (E.emap ((L b c).map g) ((L a b).map (𝟙 Y))) := by
  choose ψ hev hK heq using fun X : S b c => (U.class' X Y).2
  refine ⟨ψ, fun X Z => ?_, fun {X X'} g => ?_⟩
  · refine (N.bijective_pre_iff_bijOn O L μ K hpent hpre hpost (hev X) (hK X) Z
      fun x hx => heven Z X x hx).1 ?_
    convert U.bijective X Y Z using 2 with f
    exact congrArg (Window.Pairing.pre _ f) (Subtype.ext (heq X).symm)
  · have h : (Φ.moduleMap (O a c)).map ((L a c).map (U.mapL g Y)) ≫ (U.class' X' Y).1 =
        (U.class' X Y).1 ≫ E.prodHom ((Φ.moduleMap (O b c)).map ((L b c).map g))
          ((Φ.moduleMap (O a b)).map ((L a b).map (𝟙 Y))) := by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact congrArg Subtype.val (U.pre_lift
        ((N.classCategory O L μ K hpent hpre hpost).pairing.postL g (U.class' X Y)))
    exact eq_of_heq (Hom.mk.inj ((moduleMap_comp_classHom _ _ (hev X')).symm.trans
      ((congrArg (fun p => (Φ.moduleMap (O a c)).map ((L a c).map (U.mapL g Y)) ≫ p)
          (heq X').symm).trans
        (h.trans ((congrArg₂ (fun p q => p ≫ q) (heq X) (E.prodHom_moduleMap _ _)).trans
          (classHom_comp_moduleMap _ (hev X) _)))))).2

end AssociatorSystem

namespace DeltaMove

section Flip

open AssociatorSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type (u + 1)} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)
  {S : ℕ → ℕ → Type (u + 1)} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b))
  (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)

/-- **With one window fixed, universal classes along maps are a natural universal family.** -/
theorem isUniversalFamily_flip
    {K : ∀ {P Q : V} (f : P ⟶ Q) (_ : ℕ) (A : M Q) (B : M P), Set (∀ n, Ext ((Φ.pull f).obj A) B n)}
    {d : ℕ → ℕ} {C : Window.ClassCategory S Φ.Classes} (U : C.pairing.Universal)
    {hpent : N.IsPentagon} {hpre : IsPreStable E O L μ (kindsAlong E O L μ K d)}
    {hpost : IsPostStable E O L μ (kindsAlong E O L μ K d)}
    (hC : C = stableClassCategory O L μ N hpent hpre hpost) {a b c : ℕ} (Y : S a b)
    (heven : ∀ (A : M (O a c)) (B : M ((E.tensor.obj (O b c)).obj (O a b))),
      ∀ x ∈ K (μ a b c) (d b) A B, IsEven x) :
    IsUniversalFamily (Φ.pull (μ a b c)) (K (μ a b c) (d b)) (L a c)
      (productsWith (E.ext (O b c) (O a b)) (L b c) (L a b) Y)
      ((U.product.tensor a b c).flip.obj Y) := by
  subst hC
  exact N.exists_universal_families_flip O L μ _ hpent hpre hpost U Y fun _ _ x hx => heven _ _ x hx

end Flip

open AlgebraicGeometry _root_.AlgebraicGeometry DerivedGeometry _root_.DerivedGeometry
  ClassicalLanglands _root_.ClassicalLanglands LanglandsStatement _root_.LanglandsStatement

section Over

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k]

set_option linter.checkUnivs false in
/-- A map of schemes with functors to the modules on its target and products of modules on its
source. -/
structure ProductData (𝒮 𝒵 : Type u'') [Category.{v''} 𝒮] [Category.{v''} 𝒵] where
  {S T : Over (Spec (CommRingCat.of k))}
  f : S ⟶ T
  L : 𝒵 ⥤ SheafOfModules.{u} (differentialOperatorSheaf T)
  {𝒜 ℬ 𝒟 : Type u'}
  {a : Category.{v'} 𝒜}
  {b : Category.{v'} ℬ}
  {d : Category.{v''} 𝒟}
  E : 𝒜 ⥤ ℬ ⥤ SheafOfModules.{u} (differentialOperatorSheaf S)
  A : 𝒮 ⥤ 𝒜
  B : 𝒟 ⥤ ℬ
  Y : 𝒟

variable [CharZero k] {𝒮 𝒵 : Type u''} [Category.{v''} 𝒮] [Category.{v''} 𝒵]

/-- **A natural universal family graded by codimension, along an equal map.** -/
theorem IsUniversalFamily.exists_families {P Q : SmoothSpace k} {f : P ⟶ Q} {δ : ℕ}
    {L : 𝒵 ⥤ Q.Modules} {𝒜 ℬ 𝒟 : Type u'} {_ : Category.{v'} 𝒜} {_ : Category.{v'} ℬ}
    {_ : Category.{v''} 𝒟} {R : ObjectProperty 𝒟} {E : 𝒜 ⥤ ℬ ⥤ P.Modules} {A : 𝒮 ⥤ 𝒜}
    {D : R.FullSubcategory ⥤ ℬ} {Y : R.FullSubcategory} {F : 𝒮 ⥤ 𝒵}
    (h : IsUniversalFamily ((smoothPullbackSystem k).pull f) (smoothCodimensionClasses f δ) L
      (productsWith E A D Y) F) {B : 𝒟 ⥤ ℬ} (hD : D = R.ι ⋙ B)
    {S T : Over (Spec (CommRingCat.of k))} [Smooth S.hom] [Smooth T.hom] {f' : S ⟶ T}
    {L' : 𝒵 ⥤ SheafOfModules.{u} (differentialOperatorSheaf T)} {𝒜' ℬ' 𝒟' : Type u'}
    {_ : Category.{v'} 𝒜'} {_ : Category.{v'} ℬ'} {_ : Category.{v''} 𝒟'}
    {E' : 𝒜' ⥤ ℬ' ⥤ SheafOfModules.{u} (differentialOperatorSheaf S)} {A' : 𝒮 ⥤ 𝒜'} {B' : 𝒟' ⥤ ℬ'}
    {Y' : 𝒟'} (e : ProductData.mk (k := k) f.map L E A B Y.obj = ProductData.mk f' L' E' A' B' Y')
    {G : 𝒮 ⥤ SheafOfModules.{u} (differentialOperatorSheaf S)} {𝓜 : Type (u + 1)}
    {_ : Category.{u} 𝓜} {E₁ : 𝒜' ⥤ ℬ' ⥤ 𝓜}
    (hG : HEq G (Functor.prod' A' ((Functor.const _).obj Y' ⋙ B') ⋙ Functor.uncurry.obj E₁))
    (hE : BifunctorData.mk E₁ = BifunctorData.mk E') :
    ∃ ψ : ∀ X n, Ext ((modulePullback f').obj (L'.obj (F.obj X))) (G.obj X) n,
      (∀ X Z, Set.BijOn
        (fun g : Z ⟶ F.obj X => gradedPre ((modulePullback f').map (L'.map g)) (ψ X)) Set.univ
        (codimensionClasses f' δ (L'.obj Z) (G.obj X) : Set _)) ∧
      ∀ {X X' : 𝒮} (g : X ⟶ X'), gradedPre ((modulePullback f').map (L'.map (F.map g))) (ψ X') =
        gradedPost (ψ X) (G.map g) := by
  subst hD
  cases hE
  cases hG
  cases e
  exact h

/-- The families graded by codimension are even if the codimensions are. -/
theorem isEven_of_mem_smoothCodimensionClasses {P Q : SmoothSpace k} {f : P ⟶ Q} {δ : ℕ}
    {M : Q.Modules} {N : P.Modules} {x} (hx : x ∈ smoothCodimensionClasses f δ M N)
    (h : ∀ n, ∀ z ∈ codimensionLocus f.map δ n, Even n) : IsEven x :=
  isEven_of_mem_codimensionClasses h hx

end Over

end DeltaMove

open AlgebraicGeometry _root_.AlgebraicGeometry DerivedGeometry _root_.DerivedGeometry
  ClassicalLanglands _root_.ClassicalLanglands LanglandsStatement _root_.LanglandsStatement
  DeltaMove

section Windows

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H Λ)
  (N : AssociatorSystem (smoothExternalSystem k))
  (hpent : ∀ X Y Z T : (smoothPullbackSystem k).Classes,
    (smoothExternalSystem k).prodHom (𝟙 X) (N.assoc Y Z T) ≫
        N.assoc X ((smoothExternalSystem k).prodObj Y Z) T ≫
          (smoothExternalSystem k).prodHom (N.assoc X Y Z) (𝟙 T) =
      N.assoc X Y ((smoothExternalSystem k).prodObj Z T) ≫
        N.assoc ((smoothExternalSystem k).prodObj X Y) Z T)
  (U : (graphClassCategory ρ P N hpent).pairing.Universal)

include hG in
set_option maxHeartbeats 800000 in
-- the system of smooth spaces is compared with the graphs
/-- **The product with the member of delta is the inclusion of windows.** -/
theorem nonempty_product_delta_iso {a b : ℕ} (hab : a ≤ b) {one : ρ.SatakeCategory P}
    (hone : satakeLevel ρ P one = 0) (hδ : IsDeltaAtBasePoint ρ P one) :
    Nonempty ((U.product.tensor 0 a b).flip.obj
        ((satakeMember ρ P 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
      windowModulesInclusion ρ P a b) := by
  rw [satakeMember_eq ρ P (Nat.zero_le a)]
  obtain ⟨ψ, huniv, hnat⟩ := (isUniversalFamily_flip N (graphSpace ρ) (moduleWindowLift ρ P)
    (graphMult ρ) (K := smoothCodimensionClasses) (d := fun b => jetsDimension k H (2 * b)) U
    (hpent := hpent)
    (hpre := gradedPre_mem_codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ) _)
    (hpost := gradedPost_mem_codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ) _)
    rfl (c := b) ((memberFunctor ρ P (Nat.zero_le a)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
    fun _ _ _ hx => isEven_of_mem_smoothCodimensionClasses hx fun n z hz =>
      even_of_mem_codimensionLocus_graphComp ρ 0 a b (δ := jetsDimension k H (2 * a)) (n := n)
        (even_jetsDimension_two_mul (k := k) (H := H) a) (x := z) hz).exists_families
      (B := graphLift ρ 0 a) rfl (f' := graphComp ρ 0 a b) (L' := moduleWindowLift ρ P 0 b)
      (E' := externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a))
      (A' := (windowModules ρ P a b).ι ⋙ graphLift ρ a b) (B' := graphLift ρ 0 a)
      (Y' := StableSystem.obj one.obj a) rfl (G := liftLiftTimes ρ (windowModules ρ P a b).ι
        ((Functor.const _).obj (StableSystem.obj one.obj a))) HEq.rfl rfl
  exact nonempty_windowProduct_delta_iso ρ hG hab hone hδ _ ψ huniv hnat

end Windows

end SatakePackage.LanglandsSatake

end
