import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesWindows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphSpaces
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothSystemInstances

/-!
# The pairing data of the windows on the graphs

With the graphs as spaces, their compositions as multiplications and the families graded by
codimension as classes, the lifts of the windows are pairing data in the graded classes of
D-modules on smooth spaces, for any associativity of their external products with the pentagon.
The windows contain zero, and the lifts of a window out of order vanish.

## Main definitions

* `LanglandsSatake.graphClassCategory`

## Implementation notes

The kinds of families are built over an abstract system from classes along single maps, and the
classes graded by codimension are compared with those of the system for variable spaces only.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient_prod

attribute [local instance 10000] hasSheafify_smooth wEqualsLocallyBijective_smooth

namespace AssociatorSystem

universe w v v' u' v'' u''

open PullbackSystem

/-- The associativity of a system satisfies the pentagon on its graded classes. -/
def IsPentagon {V : Type u'} [Category.{v'} V] {M : V → Type (u + 1)} [∀ P, Category.{v} (M P)]
    [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
    {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E) : Prop :=
  ∀ X Y Z T : Φ.Classes,
    E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
        E.prodHom (N.assoc X Y Z) (𝟙 T) =
      N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T

variable {V : Type u'} [Category.{v'} V] {M : V → Type (u + 1)} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} (E : ExternalSystem Φ)
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b)) (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)

section Stable

variable
  (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (∀ n, Abelian.Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n))

/-- Kinds of families on lifted windows are stable under maps before them. -/
def IsPreStable : Prop :=
  ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
    x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y

/-- Kinds of families on lifted windows are stable under maps after them. -/
def IsPostStable : Prop :=
  ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y') {x},
    x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y'

variable {E K}

/-- The pairing data of lifted windows with stable kinds of families. -/
@[reducible] def stableClassCategory [∀ P, EnoughInjectives (M P)] (N : AssociatorSystem E)
    (hpent : N.IsPentagon) (hpre : IsPreStable E O L μ K) (hpost : IsPostStable E O L μ K) :
    Window.ClassCategory S Φ.Classes :=
  N.classCategory O L μ K hpent hpre hpost

end Stable

section Along

variable (K : ∀ {P Q : V} (f : P ⟶ Q) (_ : ℕ) (A : M Q) (B : M P),
    Set (∀ n, Abelian.Ext ((Φ.pull f).obj A) B n))
  (d : ℕ → ℕ)

/-- The kinds of families on lifted windows given by classes along maps. -/
def kindsAlong {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b) :
    Set (∀ n, Abelian.Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n) :=
  K (μ a b c) (d b) ((L a c).obj Z) (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y))

variable {K}

theorem isPreStable_kindsAlong
    (h : ∀ {P Q : V} (f : P ⟶ Q) (δ : ℕ) {A A' : M Q} {B : M P} (g : A' ⟶ A) {x},
      x ∈ K f δ A B → gradedPre ((Φ.pull f).map g) x ∈ K f δ A' B) :
    IsPreStable E O L μ (kindsAlong E O L μ K d) :=
  fun {_ b _ _ _ _ _} f {_} hx => h (μ _ _ _) (d b) ((L _ _).map f) hx

theorem isPostStable_kindsAlong
    (h : ∀ {P Q : V} (f : P ⟶ Q) (δ : ℕ) {A : M Q} {B B' : M P} (g : B ⟶ B') {x},
      x ∈ K f δ A B → gradedPost x g ∈ K f δ A B') :
    IsPostStable E O L μ (kindsAlong E O L μ K d) :=
  fun {_ b _ _ _ _ _ _} _ _ {_} hx => h (μ _ _ _) (d b) _ hx

end Along

end AssociatorSystem

section Kinds

variable {k : Type u} [Field k] [CharZero k]

/-- The families graded by codimension along a map of smooth spaces, as classes of the system. -/
def smoothCodimensionClasses {P Q : SmoothSpace k} (f : P ⟶ Q) (δ : ℕ) (A : Q.Modules)
    (B : P.Modules) : Set (∀ n, Abelian.Ext (((smoothPullbackSystem k).pull f).obj A) B n) :=
  SetLike.coe (codimensionClasses f.map δ A B)

theorem gradedPre_mem_smoothCodimensionClasses {P Q : SmoothSpace k} (f : P ⟶ Q) (δ : ℕ)
    {A A' : Q.Modules} {B : P.Modules} (g : A' ⟶ A) {x}
    (hx : x ∈ smoothCodimensionClasses f δ A B) :
    gradedPre (((smoothPullbackSystem k).pull f).map g) x ∈ smoothCodimensionClasses f δ A' B :=
  gradedPre_mem_codimensionClasses (f := f.map) (δ := δ) (M := A) (M' := A') _ hx

theorem gradedPost_mem_smoothCodimensionClasses {P Q : SmoothSpace k} (f : P ⟶ Q) (δ : ℕ)
    {A : Q.Modules} {B B' : P.Modules} (g : B ⟶ B') {x}
    (hx : x ∈ smoothCodimensionClasses f δ A B) :
    gradedPost x g ∈ smoothCodimensionClasses f δ A B' :=
  gradedPost_mem_codimensionClasses _ hx

universe v'' u''

variable {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → SmoothSpace k)
  (L : ∀ a b, S a b ⥤ (O a b).Modules)
  (μ : ∀ a b c, ((smoothExternalSystem k).tensor.obj (O b c)).obj (O a b) ⟶ O a c) (d : ℕ → ℕ)

/-- The families graded by codimension along the multiplications, as classes of the system. -/
def codimensionKinds {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b) :
    Set (∀ n, Abelian.Ext (((smoothPullbackSystem k).pull (μ a b c)).obj ((L a c).obj Z))
      ((((smoothExternalSystem k).ext (O b c) (O a b)).obj ((L b c).obj X)).obj ((L a b).obj Y))
        n) :=
  AssociatorSystem.kindsAlong (smoothExternalSystem k) O L μ smoothCodimensionClasses d Z X Y

/-- They are stable under maps before them. -/
theorem gradedPre_mem_codimensionKinds :
    AssociatorSystem.IsPreStable (smoothExternalSystem k) O L μ (codimensionKinds O L μ d) :=
  AssociatorSystem.isPreStable_kindsAlong (smoothExternalSystem k) O L μ d
    gradedPre_mem_smoothCodimensionClasses

/-- They are stable under maps after them. -/
theorem gradedPost_mem_codimensionKinds :
    AssociatorSystem.IsPostStable (smoothExternalSystem k) O L μ (codimensionKinds O L μ d) :=
  AssociatorSystem.isPostStable_kindsAlong (smoothExternalSystem k) O L μ d
    gradedPost_mem_smoothCodimensionClasses

/-- The pairing data of lifted windows by families graded by codimension. -/
@[reducible] def codimensionClassCategory (N : AssociatorSystem (smoothExternalSystem k))
    (hpent : N.IsPentagon) : Window.ClassCategory S (smoothPullbackSystem k).Classes :=
  AssociatorSystem.stableClassCategory O L μ N hpent (gradedPre_mem_codimensionKinds O L μ d)
    (gradedPost_mem_codimensionKinds O L μ d)

end Kinds

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H Λ)

/-- The lifts of a window out of order vanish. -/
theorem isZero_moduleWindowLift_of_not_le {a b : ℕ} (hab : ¬a ≤ b)
    (X : (windowModules ρ P a b).FullSubcategory) : IsZero ((moduleWindowLift ρ P a b).obj X) :=
  (graphLift ρ a b).map_isZero (X.property.2.2.resolve_left hab)

/-- **The pairing data of the windows on the graphs.** -/
@[reducible] def graphClassCategory (N : AssociatorSystem (smoothExternalSystem k))
    (hpent : N.IsPentagon) :
    Window.ClassCategory (fun a b => (windowModules ρ P a b).FullSubcategory)
      (smoothPullbackSystem k).Classes :=
  codimensionClassCategory (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
    (fun b => jetsDimension k H (2 * b)) N hpent

end SatakePackage.LanglandsSatake

end
