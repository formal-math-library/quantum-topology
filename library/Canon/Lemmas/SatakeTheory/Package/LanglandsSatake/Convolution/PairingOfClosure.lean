import Canon.Lemmas.LanglandsSatake.Window.Monoidal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.AssociatedClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PairingOfFamilies
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SatakeRealisation

/-!
# The convolution pairing of universal classes on the graphs

In a closed realisation of universal classes of the windows on the graphs the families of the
products, extended by zero, are a convolution pairing for the monoidal structure of the closure.

## Main results

* `LanglandsSatake.exists_isConvolutionPairing_closure`

## Implementation notes

The categories of modules on a product of spaces of the system and on the product over the field
are equal by definition but spelled differently. A family over the field is compared with that of
the system by `LanglandsSatake.IsMemberFamily`, and what the families of the system satisfy is
carried over along one equation of the data of a window, over variable systems. So the two
spellings of a module are never compared by unfolding.
-/

noncomputable section

universe w v u v₁ u₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  Opposite

open CategoryTheory.Abelian (Ext)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Lifts

variable {𝒟 𝒟₁ 𝒟₂ : Type (u + 1)} [Category.{u} 𝒟] [Category.{u} 𝒟₁] [Category.{u} 𝒟₂]

variable (𝒟 𝒟₁ 𝒟₂) in
/-- A functor to an abelian category with lifts to its source and products of lifts in its
target. -/
structure LiftData where
  {𝒲 𝒞 𝒜 ℬ : Type (u + 1)}
  [w : Category.{u} 𝒲]
  [c : Category.{u} 𝒞]
  [a : Category.{u} 𝒜]
  [b : Category.{u} ℬ]
  [ab : Abelian 𝒞]
  p : 𝒲 ⥤ 𝒞
  G : 𝒟 ⥤ 𝒲
  F : 𝒜 ⥤ ℬ ⥤ 𝒞
  A : 𝒟₁ ⥤ 𝒜
  B : 𝒟₂ ⥤ ℬ

variable {𝒲 𝒞 𝒜 ℬ 𝒲' 𝒞' 𝒜' ℬ' : Type (u + 1)} {_ : Category.{u} 𝒲} {_ : Category.{u} 𝒞}
  {_ : Category.{u} 𝒜} {_ : Category.{u} ℬ} {_ : Abelian 𝒞} {_ : HasExt.{u} 𝒞}
  {_ : Category.{u} 𝒲'} {_ : Category.{u} 𝒞'} {_ : Category.{u} 𝒜'} {_ : Category.{u} ℬ'}
  {_ : Abelian 𝒞'} {_ : HasExt.{u} 𝒞'} {p : 𝒲 ⥤ 𝒞} {G : 𝒟 ⥤ 𝒲} {F : 𝒜 ⥤ ℬ ⥤ 𝒞} {A : 𝒟₁ ⥤ 𝒜}
  {B : 𝒟₂ ⥤ ℬ} {p' : 𝒲' ⥤ 𝒞'} {G' : 𝒟 ⥤ 𝒲'} {F' : 𝒜' ⥤ ℬ' ⥤ 𝒞'} {A' : 𝒟₁ ⥤ 𝒜'} {B' : 𝒟₂ ⥤ ℬ'}
  {S S₁ S₂ : Type (u + 1)} [Category.{u} S] [Category.{u} S₁] [Category.{u} S₂]
  {J : S ⥤ 𝒟} {J₁ : S₁ ⥤ 𝒟₁} {J₂ : S₂ ⥤ 𝒟₂} {L : S ⥤ 𝒲} {L₁ : S₁ ⥤ 𝒜} {L₂ : S₂ ⥤ ℬ}

private theorem exists_family_heq (e : LiftData.mk p G F A B = LiftData.mk p' G' F' A' B')
    (hL : L = J ⋙ G) (h₁ : L₁ = J₁ ⋙ A) (h₂ : L₂ = J₂ ⋙ B) {X : S} {Y : S₁} {Z : S₂}
    {X' : 𝒟} {Y' : 𝒟₁} {Z' : 𝒟₂} (hX : J.obj X = X') (hY : J₁.obj Y = Y') (hZ : J₂.obj Z = Z')
    (x : ∀ n, Ext.{u} (p.obj (L.obj X)) ((F.obj (L₁.obj Y)).obj (L₂.obj Z)) n) :
    ∃ x' : ∀ n, Ext.{u} (p'.obj (G'.obj X')) ((F'.obj (A'.obj Y')).obj (B'.obj Z')) n,
      HEq x x' := by
  subst hL h₁ h₂ hX hY hZ
  cases e
  exact ⟨x, HEq.rfl⟩

private theorem gradedPre_eq_of_heq (e : LiftData.mk p G F A B = LiftData.mk p' G' F' A' B')
    (hL : L = J ⋙ G) (h₁ : L₁ = J₁ ⋙ A) (h₂ : L₂ = J₂ ⋙ B) {X₀ X : S} {Y₀ Y : S₁} {Z₀ Z : S₂}
    {t : X₀ ⟶ X} {s : Y₀ ⟶ Y} {r : Z₀ ⟶ Z}
    {x₀ : ∀ n, Ext.{u} (p.obj (L.obj X₀)) ((F.obj (L₁.obj Y₀)).obj (L₂.obj Z₀)) n}
    {x : ∀ n, Ext.{u} (p.obj (L.obj X)) ((F.obj (L₁.obj Y)).obj (L₂.obj Z)) n}
    (h : gradedPre (p.map (L.map t)) x =
      gradedPost x₀ ((F.map (L₁.map s)).app _ ≫ (F.obj _).map (L₂.map r)))
    {X₀' X' : 𝒟} {Y₀' Y' : 𝒟₁} {Z₀' Z' : 𝒟₂} (hX₀ : J.obj X₀ = X₀') (hY₀ : J₁.obj Y₀ = Y₀')
    (hZ₀ : J₂.obj Z₀ = Z₀') (hX : J.obj X = X') (hY : J₁.obj Y = Y') (hZ : J₂.obj Z = Z')
    {t' : X₀' ⟶ X'} {s' : Y₀' ⟶ Y'} {r' : Z₀' ⟶ Z'} (ht : HEq (J.map t) t')
    (hs : HEq (J₁.map s) s') (hr : HEq (J₂.map r) r')
    {x₀' : ∀ n, Ext.{u} (p'.obj (G'.obj X₀')) ((F'.obj (A'.obj Y₀')).obj (B'.obj Z₀')) n}
    {x' : ∀ n, Ext.{u} (p'.obj (G'.obj X')) ((F'.obj (A'.obj Y')).obj (B'.obj Z')) n}
    (hx₀ : HEq x₀ x₀') (hx : HEq x x') :
    gradedPre (p'.map (G'.map t')) x' =
      gradedPost x₀' ((F'.map (A'.map s')).app _ ≫ (F'.obj _).map (B'.map r')) := by
  subst hL h₁ h₂ hX₀ hY₀ hZ₀ hX hY hZ ht hs hr
  cases e
  cases hx₀
  cases hx
  exact h

end Lifts

/-- A family of classes represents given classes out of images of modules. -/
def IsUniversalFor {ℛ 𝒲 𝒞 : Type*} [Category ℛ] [Category 𝒲] [Category 𝒞] [Abelian 𝒞]
    [HasExt.{w} 𝒞] (p : 𝒲 ⥤ 𝒞) (L : ℛ ⥤ 𝒲) {X : ℛ} {N : 𝒞} (x : ∀ n, Ext (p.obj (L.obj X)) N n)
    (Y : ℛ) (K : Set (∀ n, Ext (p.obj (L.obj Y)) N n)) : Prop :=
  Set.BijOn (fun f : Y ⟶ X => gradedPre (p.map (L.map f)) x) Set.univ K

/-- A universal family among the modules of a full subcategory. -/
theorem IsUniversalFor.bijOn {ℛ 𝒟 𝒲 𝒞 : Type*} [Category ℛ] [Category 𝒟] [Category 𝒲] [Category 𝒞]
    [Abelian 𝒞] [HasExt.{w} 𝒞] {p : 𝒲 ⥤ 𝒞} {J : ℛ ⥤ 𝒟} {G : 𝒟 ⥤ 𝒲} {X : ℛ} {N : 𝒞}
    {x : ∀ n, Ext (p.obj ((J ⋙ G).obj X)) N n} {Y : ℛ}
    {K : Set (∀ n, Ext (p.obj ((J ⋙ G).obj Y)) N n)} (h : IsUniversalFor p (J ⋙ G) x Y K)
    (hJ : J.FullyFaithful) :
    Set.BijOn (fun f : J.obj Y ⟶ J.obj X => gradedPre (p.map (G.map f)) x) Set.univ K :=
  (h.comp (Set.bijOn_univ.2 (hJ.homEquiv (X := Y) (Y := X)).symm.bijective)).congr fun f _ =>
    congrArg (fun f => gradedPre (p.map (G.map f)) x) (hJ.map_preimage f)

/-- The composites of two pairs of families, in any spelling of the modules, agree. -/
def AreAssociatedAs {V : Type v} [Category.{v₁} V] {M : V → Type (u + 1)}
    [∀ P, Category.{u} (M P)] [∀ P, Abelian (M P)] [∀ P, HasExt.{u} (M P)]
    [∀ P, EnoughInjectives (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
    (N : AssociatorSystem E) {P Q R U T W : V} (μPQ : (E.tensor.obj P).obj Q ⟶ U)
    (μUR : (E.tensor.obj U).obj R ⟶ W) (μQR : (E.tensor.obj Q).obj R ⟶ T)
    (μPT : (E.tensor.obj P).obj T ⟶ W)
    (hμ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPT = E.tmap μPQ (𝟙 R) ≫ μUR)
    (MP : M P) (MQ : M Q) (MR : M R) (MU : M U) (MT : M T) (MW MW' : M W)
    {F₁ F₂ F₃ F₄ F₅ : Type u} (x : F₁) (y : F₂) (x' : F₃) (y' : F₄) (α : F₅) : Prop :=
  ∃ (x₀ : ∀ i, Ext.{u} ((Φ.pull μPQ).obj MU) (((E.ext P Q).obj MP).obj MQ) i)
    (y₀ : ∀ i, Ext.{u} ((Φ.pull μUR).obj MW) (((E.ext U R).obj MU).obj MR) i)
    (x₁ : ∀ i, Ext.{u} ((Φ.pull μQR).obj MT) (((E.ext Q R).obj MQ).obj MR) i)
    (y₁ : ∀ i, Ext.{u} ((Φ.pull μPT).obj MW') (((E.ext P T).obj MP).obj MT) i) (α₀ : MW ⟶ MW'),
    (HEq x₀ x ∧ HEq y₀ y ∧ HEq x₁ x' ∧ HEq y₁ y' ∧ HEq α₀ α) ∧
      AreAssociated N μPQ μUR μQR μPT hμ x₀ y₀ x₁ y₁ α₀

section MemberLifts

variable {V : Type v} {M : V → Type (u + 1)} [∀ P, Category.{u} (M P)]
  {S : ℕ → ℕ → Type (u + 1)} [∀ a b, Category.{u} (S a b)] {O : ℕ → ℕ → V}
  {C : Type u₂} [Category.{w} C] {lev : C → ℕ}

/-- The lift of a member of an object at a window. -/
def memberLift (L : ∀ a b, S a b ⥤ M (O a b))
    (L' : ∀ {a b : ℕ}, a ≤ b → (Window.Below lev (b - a) ⥤ S a b)) {a b : ℕ} (h : a ≤ b)
    (A : Window.Below lev (b - a)) : M (O a b) :=
  (L a b).obj ((L' h).obj A)

/-- The lift of a member of a map at a window. -/
def memberLiftMap (L : ∀ a b, S a b ⥤ M (O a b))
    (L' : ∀ {a b : ℕ}, a ≤ b → (Window.Below lev (b - a) ⥤ S a b)) {a b : ℕ} (h : a ≤ b)
    {A B : Window.Below lev (b - a)} (f : A ⟶ B) : memberLift L L' h A ⟶ memberLift L L' h B :=
  (L a b).map ((L' h).map f)

variable (u) in
/-- A functor out of a category. -/
structure FunctorData (𝒟 : Type (u + 1)) [Category.{u} 𝒟] where
  {𝒲 : Type (u + 1)}
  [w : Category.{u} 𝒲]
  G : 𝒟 ⥤ 𝒲

variable {L : ∀ a b, S a b ⥤ M (O a b)}
  {L' : ∀ {a b : ℕ}, a ≤ b → (Window.Below lev (b - a) ⥤ S a b)} {a b : ℕ} {h : a ≤ b}
  {𝒟 𝒲' : Type (u + 1)} {_ : Category.{u} 𝒟} {_ : Category.{u} 𝒲'} {J : S a b ⥤ 𝒟}
  {G : 𝒟 ⥤ M (O a b)} {G' : 𝒟 ⥤ 𝒲'}

/-- The lift of a member in another spelling of the modules. -/
theorem memberLift_heq (e : FunctorData.mk G = FunctorData.mk G') (hL : L a b = J ⋙ G)
    {A : Window.Below lev (b - a)} {X : 𝒟} (hX : J.obj ((L' h).obj A) = X) :
    HEq (memberLift L L' h A) (G'.obj X) := by
  subst hX
  cases e
  exact heq_of_eq (congrArg (fun F : S a b ⥤ M (O a b) => F.obj ((L' h).obj A)) hL)

/-- The lift of a member of a map in another spelling of the modules. -/
theorem memberLiftMap_heq (e : FunctorData.mk G = FunctorData.mk G') (hL : L a b = J ⋙ G)
    {A B : Window.Below lev (b - a)} {f : A ⟶ B} {X Y : 𝒟} {g : X ⟶ Y}
    (hX : J.obj ((L' h).obj A) = X) (hY : J.obj ((L' h).obj B) = Y)
    (hg : HEq (J.map ((L' h).map f)) g) : HEq (memberLiftMap L L' h f) (G'.map g) := by
  subst hX hY hg
  cases e
  have map_heq : ∀ {F F' : S a b ⥤ M (O a b)}, F = F' →
      HEq (F.map ((L' h).map f)) (F'.map ((L' h).map f)) := by
    rintro F _ rfl
    rfl
  exact map_heq hL

end MemberLifts

section Members

open AssociatorSystem Window

variable {V : Type v} [Category.{v₁} V] {M : V → Type (u + 1)} [∀ P, Category.{u} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{u} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)
  {S : ℕ → ℕ → Type (u + 1)} [∀ a b, Category.{u} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b))
  (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)
  (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n))
  (hpent : N.IsPentagon) (hpre : AssociatorSystem.IsPreStable E O L μ K)
  (hpost : AssociatorSystem.IsPostStable E O L μ K)
  {U : (N.classCategory O L μ K hpent hpre hpost).pairing.Universal}
  {C : Type u₂} [Category.{w} C] {R : Window.Realisation U.product C} (T : R.Closure)
  {L' : ∀ {a b : ℕ}, a ≤ b → (Window.Below R.lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h)

/-- The family of classes of the product of two objects, in any spelling of the modules. -/
def IsMemberFamily {A B : C} {a b c : ℕ} (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c)
    {F : Type u} (x : F) : Prop :=
  HEq (N.memberFamily O L μ K hpent hpre hpost T η hB hA) x

variable {A A' B B' D : C} {a b c d : ℕ} {𝒟 𝒟₁ 𝒟₂ : Type (u + 1)} {_ : Category.{u} 𝒟}
  {_ : Category.{u} 𝒟₁} {_ : Category.{u} 𝒟₂} {J : S a c ⥤ 𝒟} {J₁ : S b c ⥤ 𝒟₁} {J₂ : S a b ⥤ 𝒟₂}
  {G : 𝒟 ⥤ M (O a c)} {G₁ : 𝒟₁ ⥤ M (O b c)} {G₂ : 𝒟₂ ⥤ M (O a b)}
  {𝒲' 𝒞' 𝒜' ℬ' : Type (u + 1)} {_ : Category.{u} 𝒲'} {_ : Category.{u} 𝒞'} {_ : Category.{u} 𝒜'}
  {_ : Category.{u} ℬ'} {_ : Abelian 𝒞'} {_ : HasExt.{u} 𝒞'}
  {p' : 𝒲' ⥤ 𝒞'} {G' : 𝒟 ⥤ 𝒲'} {F' : 𝒜' ⥤ ℬ' ⥤ 𝒞'} {A₀ : 𝒟₁ ⥤ 𝒜'} {B₀ : 𝒟₂ ⥤ ℬ'}

/-- The families of the products are universal. -/
theorem isUniversalFor_memberFamily (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c) (Y : S a c)
    (heven : ∀ x ∈ K Y ((L' (Realisation.Closure.le_of_gap_le hA)).obj ⟨A, R.lev_le_sub hA⟩)
      ((L' (Realisation.Closure.le_of_gap_le hB)).obj ⟨B, R.lev_le_sub hB⟩), IsEven x) :
    IsUniversalFor (Φ.pull (μ a b c)) (L a c)
      (N.memberFamily O L μ K hpent hpre hpost T η hB hA) Y
      (K Y ((L' (Realisation.Closure.le_of_gap_le hA)).obj ⟨A, R.lev_le_sub hA⟩)
        ((L' (Realisation.Closure.le_of_gap_le hB)).obj ⟨B, R.lev_le_sub hB⟩)) :=
  N.bijOn_memberFamily O L μ K hpent hpre hpost T η hB hA Y heven

/-- The families of the products exist in every spelling. -/
theorem exists_isMemberFamily (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c)
    (e : LiftData.mk (Φ.pull (μ a b c)) G (E.ext (O b c) (O a b)) G₁ G₂ =
      LiftData.mk p' G' F' A₀ B₀)
    (hL : L a c = J ⋙ G) (h₁ : L b c = J₁ ⋙ G₁) (h₂ : L a b = J₂ ⋙ G₂) {X' : 𝒟} {Y' : 𝒟₁}
    {Z' : 𝒟₂}
    (hX : J.obj ((L' (Realisation.Closure.le_of_gap_le_gap hB hA)).obj
      ⟨T.obj A B, T.lev_obj_le_sub hB hA⟩) = X')
    (hY : J₁.obj ((L' (Realisation.Closure.le_of_gap_le hA)).obj ⟨A, R.lev_le_sub hA⟩) = Y')
    (hZ : J₂.obj ((L' (Realisation.Closure.le_of_gap_le hB)).obj ⟨B, R.lev_le_sub hB⟩) = Z') :
    ∃ x : ∀ n, Ext.{u} (p'.obj (G'.obj X')) ((F'.obj (A₀.obj Y')).obj (B₀.obj Z')) n,
      IsMemberFamily N O L μ K hpent hpre hpost T η hB hA x :=
  exists_family_heq e hL h₁ h₂ hX hY hZ (N.memberFamily O L μ K hpent hpre hpost T η hB hA)

variable {N O L μ K hpent hpre hpost T η}

/-- Families that agree with those of the products at the windows with large gaps are the families
of the products there. -/
theorem exists_heq_memberFamily {F : C → C → ℕ → ℕ → ℕ → Type u}
    {Q : (∀ A B a b c, F A B a b c) → Prop}
    {φ : ∀ A B a b c, a + R.gap B ≤ b → b + R.gap A ≤ c → F A B a b c}
    (hφ : ∀ A B a b c hB hA,
      IsMemberFamily N O L μ K hpent hpre hpost T η hB hA (φ A B a b c hB hA))
    (h : ∃ ψ, Q ψ ∧ ∀ A B a b c hB hA, ψ A B a b c = φ A B a b c hB hA) :
    ∃ ψ, Q ψ ∧ ∀ A B a b c (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c),
      HEq (ψ A B a b c) (N.memberFamily O L μ K hpent hpre hpost T η hB hA) :=
  h.imp fun _ h => ⟨h.1, fun A B a b c hB hA =>
    (heq_of_eq (h.2 A B a b c hB hA)).trans (HEq.symm (hφ A B a b c hB hA))⟩

/-- The families of the products are natural in every spelling. -/
theorem IsMemberFamily.gradedPre_eq {hB : a + R.gap B ≤ b} {hA : b + R.gap A ≤ c}
    {hB' : a + R.gap B' ≤ b} {hA' : b + R.gap A' ≤ c} {X₀ X₁ : 𝒟} {Y₀ Y₁ : 𝒟₁} {Z₀ Z₁ : 𝒟₂}
    {x : ∀ n, Ext.{u} (p'.obj (G'.obj X₀)) ((F'.obj (A₀.obj Y₀)).obj (B₀.obj Z₀)) n}
    {x' : ∀ n, Ext.{u} (p'.obj (G'.obj X₁)) ((F'.obj (A₀.obj Y₁)).obj (B₀.obj Z₁)) n}
    (hx : IsMemberFamily N O L μ K hpent hpre hpost T η hB hA x)
    (hx' : IsMemberFamily N O L μ K hpent hpre hpost T η hB' hA' x') (f : A ⟶ A') (g : B ⟶ B')
    (e : LiftData.mk (Φ.pull (μ a b c)) G (E.ext (O b c) (O a b)) G₁ G₂ =
      LiftData.mk p' G' F' A₀ B₀)
    (hL : L a c = J ⋙ G) (h₁ : L b c = J₁ ⋙ G₁) (h₂ : L a b = J₂ ⋙ G₂)
    (hX₀ : J.obj ((L' (Realisation.Closure.le_of_gap_le_gap hB hA)).obj
      ⟨T.obj A B, T.lev_obj_le_sub hB hA⟩) = X₀)
    (hY₀ : J₁.obj ((L' (Realisation.Closure.le_of_gap_le hA)).obj ⟨A, R.lev_le_sub hA⟩) = Y₀)
    (hZ₀ : J₂.obj ((L' (Realisation.Closure.le_of_gap_le hB)).obj ⟨B, R.lev_le_sub hB⟩) = Z₀)
    (hX₁ : J.obj ((L' (Realisation.Closure.le_of_gap_le_gap hB hA)).obj
      ⟨T.obj A' B', T.lev_obj_le_sub hB' hA'⟩) = X₁)
    (hY₁ : J₁.obj ((L' (Realisation.Closure.le_of_gap_le hA)).obj ⟨A', R.lev_le_sub hA'⟩) = Y₁)
    (hZ₁ : J₂.obj ((L' (Realisation.Closure.le_of_gap_le hB)).obj ⟨B', R.lev_le_sub hB'⟩) = Z₁)
    {t : X₀ ⟶ X₁} {s : Y₀ ⟶ Y₁} {r : Z₀ ⟶ Z₁}
    (ht : HEq (J.map ((L' (Realisation.Closure.le_of_gap_le_gap hB hA)).map
      (X := ⟨_, T.lev_obj_le_sub hB hA⟩) (Y := ⟨_, T.lev_obj_le_sub hB' hA'⟩)
      (ObjectProperty.homMk (T.tensorHom f g)))) t)
    (hs : HEq (J₁.map ((L' (Realisation.Closure.le_of_gap_le hA)).map
      (X := ⟨A, R.lev_le_sub hA⟩) (Y := ⟨A', R.lev_le_sub hA'⟩) (ObjectProperty.homMk f))) s)
    (hr : HEq (J₂.map ((L' (Realisation.Closure.le_of_gap_le hB)).map
      (X := ⟨B, R.lev_le_sub hB⟩) (Y := ⟨B', R.lev_le_sub hB'⟩) (ObjectProperty.homMk g))) r) :
    gradedPre (p'.map (G'.map t)) x' =
      gradedPost x ((F'.map (A₀.map s)).app _ ≫ (F'.obj _).map (B₀.map r)) :=
  gradedPre_eq_of_heq e hL h₁ h₂
    (N.gradedPre_memberFamily O L μ K hpent hpre hpost T η f g hB hA hB' hA') hX₀ hY₀ hZ₀ hX₁ hY₁
    hZ₁ ht hs hr hx hx'

/-- The families of the products are associated in every spelling. -/
theorem IsMemberFamily.areAssociatedAs {hD : a + R.gap D ≤ b} {hB : b + R.gap B ≤ c}
    {hA : c + R.gap A ≤ d} {F₁ F₂ F₃ F₄ F₅ : Type u} {x : F₁} {y : F₂} {x' : F₃} {y' : F₄} {α : F₅}
    (hx : IsMemberFamily N O L μ K hpent hpre hpost T η hB hA x)
    (hy : IsMemberFamily N O L μ K hpent hpre hpost T η hD (T.gap_obj_le hB hA) y)
    (hx' : IsMemberFamily N O L μ K hpent hpre hpost T η hD hB x')
    (hy' : IsMemberFamily N O L μ K hpent hpre hpost T η (T.gap_obj_le hD hB) hA y')
    (hμ : N.assocV (O c d) (O b c) (O a b) ≫ E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d =
      E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d)
    (hα : HEq (memberLiftMap L L' (Realisation.Closure.le_of_gap_le_gap hD (T.gap_obj_le hB hA))
      (A := ⟨_, T.lev_obj_le_sub hD (T.gap_obj_le hB hA)⟩)
      (B := ⟨_, T.lev_obj_le_sub (T.gap_obj_le hD hB) hA⟩)
      (ObjectProperty.homMk (T.associator A B D).hom)) α) :
    AreAssociatedAs N (μ b c d) (μ a b d) (μ a b c) (μ a c d) hμ
      (memberLift L L' (Realisation.Closure.le_of_gap_le hA) ⟨A, R.lev_le_sub hA⟩)
      (memberLift L L' (Realisation.Closure.le_of_gap_le hB) ⟨B, R.lev_le_sub hB⟩)
      (memberLift L L' (Realisation.Closure.le_of_gap_le hD) ⟨D, R.lev_le_sub hD⟩)
      (memberLift L L' (Realisation.Closure.le_of_gap_le_gap hB hA)
        ⟨T.obj A B, T.lev_obj_le_sub hB hA⟩)
      (memberLift L L' (Realisation.Closure.le_of_gap_le_gap hD hB)
        ⟨T.obj B D, T.lev_obj_le_sub hD hB⟩)
      (memberLift L L' (Realisation.Closure.le_of_gap_le_gap hD (T.gap_obj_le hB hA))
        ⟨_, T.lev_obj_le_sub hD (T.gap_obj_le hB hA)⟩)
      (memberLift L L' (Realisation.Closure.le_of_gap_le_gap hD (T.gap_obj_le hB hA))
        ⟨_, T.lev_obj_le_sub (T.gap_obj_le hD hB) hA⟩) x y x' y' α :=
  ⟨_, _, _, _, _, ⟨hx, hy, hx', hy', hα⟩,
    areAssociated_memberFamily N O L μ K hpent hpre hpost T η hD hB hA hμ⟩

end Members

attribute [local instance] SheafOfModules.hasExt

section Windows

variable {k : Type u} [Field k] {𝒟 𝒟₁ 𝒟₂ : Type (u + 1)} [Category.{u} 𝒟] [Category.{u} 𝒟₁]
  [Category.{u} 𝒟₂]

variable (k 𝒟 𝒟₁ 𝒟₂) in
/-- A map of schemes with lifts to the modules on its target and products of lifts to the modules
on its source. -/
structure WindowData where
  {S T : Over (Spec (CommRingCat.of k))}
  f : S ⟶ T
  {𝒜 ℬ : Type (u + 1)}
  [a : Category.{u} 𝒜]
  [b : Category.{u} ℬ]
  G : 𝒟 ⥤ SheafOfModules.{u} (differentialOperatorSheaf T)
  E : 𝒜 ⥤ ℬ ⥤ SheafOfModules.{u} (differentialOperatorSheaf S)
  A : 𝒟₁ ⥤ 𝒜
  B : 𝒟₂ ⥤ ℬ

variable [CharZero k] {P Q : SmoothSpace k} {f : P ⟶ Q} {𝒜 ℬ : Type (u + 1)}
  {_ : Category.{u} 𝒜} {_ : Category.{u} ℬ} {S₀ S₁ S₂ : Type (u + 1)} [Category.{u} S₀]
  [Category.{u} S₁] [Category.{u} S₂] {J : S₀ ⥤ 𝒟} {J₁ : S₁ ⥤ 𝒟₁} {J₂ : S₂ ⥤ 𝒟₂}
  {L : S₀ ⥤ Q.Modules} {L₁ : S₁ ⥤ 𝒜} {L₂ : S₂ ⥤ ℬ}
  {G : 𝒟 ⥤ Q.Modules} {E : 𝒜 ⥤ ℬ ⥤ P.Modules} {A : 𝒟₁ ⥤ 𝒜} {B : 𝒟₂ ⥤ ℬ}
  {S T : Over (Spec (CommRingCat.of k))} {f' : S ⟶ T} {𝒜' ℬ' : Type (u + 1)}
  {_ : Category.{u} 𝒜'} {_ : Category.{u} ℬ'}
  {G' : 𝒟 ⥤ SheafOfModules.{u} (differentialOperatorSheaf T)}
  {E' : 𝒜' ⥤ ℬ' ⥤ SheafOfModules.{u} (differentialOperatorSheaf S)} {A' : 𝒟₁ ⥤ 𝒜'} {B' : 𝒟₂ ⥤ ℬ'}

set_option maxHeartbeats 400000 in
-- the two spellings of the modules are unified
/-- **Universal families of the system over equal schemes.** -/
theorem IsUniversalFor.of_heq {δ : ℕ} {X V : S₀} {Y : S₁} {Z : S₂}
    {x : ∀ n, Ext (((smoothPullbackSystem k).pull f).obj (L.obj X))
      ((E.obj (L₁.obj Y)).obj (L₂.obj Z)) n}
    (h : IsUniversalFor ((smoothPullbackSystem k).pull f) L x V
      (smoothCodimensionClasses f δ (L.obj V) ((E.obj (L₁.obj Y)).obj (L₂.obj Z))))
    (hJ : J.FullyFaithful)
    (e : WindowData.mk f.map G E A B = WindowData.mk f' G' E' A' B')
    (hL : L = J ⋙ G) (h₁ : L₁ = J₁ ⋙ A) (h₂ : L₂ = J₂ ⋙ B)
    {X' V' : 𝒟} {Y' : 𝒟₁} {Z' : 𝒟₂} (hX : J.obj X = X') (hV : J.obj V = V')
    (hY : J₁.obj Y = Y') (hZ : J₂.obj Z = Z') [Smooth S.hom] [Smooth T.hom]
    {x' : ∀ n, Ext ((modulePullback f').obj (G'.obj X')) ((E'.obj (A'.obj Y')).obj (B'.obj Z')) n}
    (hx : HEq x x') :
    Set.BijOn (fun g : V' ⟶ X' => gradedPre ((modulePullback f').map (G'.map g)) x') Set.univ
      (codimensionClasses f' δ (G'.obj V') ((E'.obj (A'.obj Y')).obj (B'.obj Z')) : Set _) := by
  subst hL h₁ h₂ hX hV hY hZ
  cases e
  cases hx
  exact h.bijOn hJ

end Windows

section Codimension

variable {k : Type u} [Field k] [CharZero k] {S : ℕ → ℕ → Type (u + 1)}
  [∀ a b, Category.{u} (S a b)] (O : ℕ → ℕ → SmoothSpace k) (L : ∀ a b, S a b ⥤ (O a b).Modules)
  (μ : ∀ a b c, ((smoothExternalSystem k).tensor.obj (O b c)).obj (O a b) ⟶ O a c) (δ : ℕ → ℕ)
  (hpent : (smoothAssociatorSystem k).IsPentagon)
  {U : (codimensionClassCategory O L μ δ (smoothAssociatorSystem k) hpent).pairing.Universal}
  {C : Type u₂} [Category.{w} C] {R : Window.Realisation U.product C} (T : R.Closure)
  {L' : ∀ {a b : ℕ}, a ≤ b → (Window.Below R.lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h) {A B D : C} {a b c d : ℕ}
  {𝒟 𝒟₁ 𝒟₂ : Type (u + 1)} [Category.{u} 𝒟] [Category.{u} 𝒟₁] [Category.{u} 𝒟₂]
  {J : S a c ⥤ 𝒟} {J₁ : S b c ⥤ 𝒟₁} {J₂ : S a b ⥤ 𝒟₂} {G : 𝒟 ⥤ (O a c).Modules}
  {G₁ : 𝒟₁ ⥤ (O b c).Modules} {G₂ : 𝒟₂ ⥤ (O a b).Modules}
  {X Y : Over (Spec (CommRingCat.of k))} {f' : X ⟶ Y} {𝒜' ℬ' : Type (u + 1)}
  {_ : Category.{u} 𝒜'} {_ : Category.{u} ℬ'}
  {G' : 𝒟 ⥤ SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E' : 𝒜' ⥤ ℬ' ⥤ SheafOfModules.{u} (differentialOperatorSheaf X)} {A' : 𝒟₁ ⥤ 𝒜'} {B' : 𝒟₂ ⥤ ℬ'}

variable {O L μ δ hpent T η}

open Window in
/-- The families of the products represent the families graded by codimension. -/
theorem IsMemberFamily.bijOn {hB : a + R.gap B ≤ b} {hA : b + R.gap A ≤ c} {X' V' : 𝒟} {Y' : 𝒟₁}
    {Z' : 𝒟₂}
    {x : ∀ n, Ext ((modulePullback f').obj (G'.obj X')) ((E'.obj (A'.obj Y')).obj (B'.obj Z')) n}
    (hx : IsMemberFamily (smoothAssociatorSystem k) O L μ (@codimensionKinds k _ _ S _ O L μ δ)
      hpent (gradedPre_mem_codimensionKinds O L μ δ) (gradedPost_mem_codimensionKinds O L μ δ) T η
      hB hA x) (hJ : J.FullyFaithful) (e : WindowData.mk (μ a b c).map G
      ((smoothExternalSystem k).ext (O b c) (O a b)) G₁ G₂ = WindowData.mk f' G' E' A' B')
    (hL : L a c = J ⋙ G) (h₁ : L b c = J₁ ⋙ G₁) (h₂ : L a b = J₂ ⋙ G₂) (V : S a c)
    (hX : J.obj ((L' (Realisation.Closure.le_of_gap_le_gap hB hA)).obj
      ⟨T.obj A B, T.lev_obj_le_sub hB hA⟩) = X') (hV : J.obj V = V')
    (hY : J₁.obj ((L' (Realisation.Closure.le_of_gap_le hA)).obj ⟨A, R.lev_le_sub hA⟩) = Y')
    (hZ : J₂.obj ((L' (Realisation.Closure.le_of_gap_le hB)).obj ⟨B, R.lev_le_sub hB⟩) = Z')
    [Smooth X.hom] [Smooth Y.hom]
    (heven : ∀ n, ∀ z ∈ codimensionLocus (μ a b c).map (δ b) n, Even n) :
    Set.BijOn (fun g : V' ⟶ X' => gradedPre ((modulePullback f').map (G'.map g)) x) Set.univ
      (codimensionClasses f' (δ b) (G'.obj V') ((E'.obj (A'.obj Y')).obj (B'.obj Z')) : Set _) :=
  (isUniversalFor_memberFamily (smoothAssociatorSystem k) O L μ
    (@codimensionKinds k _ _ S _ O L μ δ) hpent (gradedPre_mem_codimensionKinds O L μ δ)
    (gradedPost_mem_codimensionKinds O L μ δ) T η hB hA V
    fun _ hz => isEven_of_mem_codimensionClasses heven hz).of_heq hJ e hL h₁ h₂ hX hV hY hZ hx

end Codimension

attribute [local instance] smooth_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

variable {k : Type u} [Field k] [CharZero k]

/-- **Associated families of the system are associated pairings.** -/
theorem AreAssociatedAs.isAssociatedPairings {P Q R U V W : SmoothSpace k}
    {p q r u v w : Over (Spec (CommRingCat.of k))}
    [Smooth p.hom] [Smooth q.hom] [Smooth r.hom] [Smooth u.hom] [Smooth v.hom]
    [Smooth (p ⨯ q).hom] [Smooth (q ⨯ r).hom]
    {μPQ : ((smoothExternalSystem k).tensor.obj P).obj Q ⟶ U}
    {μUR : ((smoothExternalSystem k).tensor.obj U).obj R ⟶ W}
    {μQR : ((smoothExternalSystem k).tensor.obj Q).obj R ⟶ V}
    {μPV : ((smoothExternalSystem k).tensor.obj P).obj V ⟶ W}
    {hμ : (smoothAssociatorSystem k).assocV P Q R ≫
        (smoothExternalSystem k).tmap (𝟙 P) μQR ≫ μPV =
      (smoothExternalSystem k).tmap μPQ (𝟙 R) ≫ μUR}
    {m₁ : p ⨯ q ⟶ u} {m₂ : u ⨯ r ⟶ w} {m₃ : q ⨯ r ⟶ v} {m₄ : p ⨯ v ⟶ w}
    {hm : (prod.associator p q r).hom ≫ prod.map (𝟙 p) m₃ ≫ m₄ = prod.map m₁ (𝟙 r) ≫ m₂}
    {MP : P.Modules} {MQ : Q.Modules} {MR : R.Modules} {MU : U.Modules} {MV : V.Modules}
    {MW MW' : W.Modules} {NP : SheafOfModules.{u} (differentialOperatorSheaf p)}
    {NQ : SheafOfModules.{u} (differentialOperatorSheaf q)}
    {NR : SheafOfModules.{u} (differentialOperatorSheaf r)}
    {NU : SheafOfModules.{u} (differentialOperatorSheaf u)}
    {NV : SheafOfModules.{u} (differentialOperatorSheaf v)}
    {NW NW' : SheafOfModules.{u} (differentialOperatorSheaf w)}
    {x : ∀ i, Ext ((modulePullback m₁).obj NU) (((LanglandsSatake.externalProduct p q).obj NP).obj
        NQ) i}
    {y : ∀ i, Ext ((modulePullback m₂).obj NW) (((LanglandsSatake.externalProduct u r).obj NU).obj
        NR) i}
    {x' : ∀ i, Ext ((modulePullback m₃).obj NV) (((LanglandsSatake.externalProduct q r).obj NQ).obj
        NR) i}
    {y' : ∀ i, Ext ((modulePullback m₄).obj NW') (((LanglandsSatake.externalProduct p v).obj NP).obj
        NV) i}
    {α : NW ⟶ NW'}
    (h : AreAssociatedAs (smoothAssociatorSystem k) μPQ μUR μQR μPV hμ MP MQ MR MU MV MW MW'
      x y x' y' α)
    (hP : P.toOver = p := by rfl) (hQ : Q.toOver = q := by rfl) (hR : R.toOver = r := by rfl)
    (hU : U.toOver = u := by rfl) (hV : V.toOver = v := by rfl) (hW : W.toOver = w := by rfl)
    (h₁ : HEq μPQ.map m₁ := by rfl) (h₂ : HEq μUR.map m₂ := by rfl)
    (h₃ : HEq μQR.map m₃ := by rfl) (h₄ : HEq μPV.map m₄ := by rfl)
    (eP : HEq MP NP := by rfl) (eQ : HEq MQ NQ := by rfl) (eR : HEq MR NR := by rfl)
    (eU : HEq MU NU := by rfl) (eV : HEq MV NV := by rfl) (eW : HEq MW NW := by rfl)
    (eW' : HEq MW' NW' := by rfl) :
    IsAssociatedPairings LanglandsSatake.externalProduct (fun X Y => externalPairing X
        Y) m₁ m₂ m₃ m₄ hm x y x'
      y' α :=
  h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
    isAssociatedPairings_of_classes hμ h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2 h.2 hP hQ hR
      hU hV hW h₁ h₂ h₃ h₄ eP eQ eR eU eV eW eW'

variable [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}

omit [IsAlgClosed k] in
/-- The multiplications of the graph spaces are associative in the system. -/
theorem assocV_comp_graphMult (a b c d : ℕ) :
    (smoothAssociatorSystem k).assocV (graphSpace ρ c d) (graphSpace ρ b c) (graphSpace ρ a b) ≫
        (smoothExternalSystem k).tmap (𝟙 _) (graphMult ρ a b c) ≫ graphMult ρ a c d =
      (smoothExternalSystem k).tmap (graphMult ρ b c d) (𝟙 _) ≫ graphMult ρ a b d :=
  SmoothSpace.hom_ext <| by
    change _ ≫ ((smoothExternalSystem k).tmap (𝟙 _) (graphMult ρ a b c)).map ≫ _ =
      ((smoothExternalSystem k).tmap (graphMult ρ b c d) (𝟙 _)).map ≫ _
    rw [smoothAssociatorSystem_assocV, smoothExternalSystem_tmap_map, smoothExternalSystem_tmap_map]
    exact (graphComp_assoc ρ a b c d).symm

variable {hpent : (smoothAssociatorSystem k).IsPentagon}
  {U : (graphClassCategory ρ P (smoothAssociatorSystem k) hpent).pairing.Universal}
  {one : ρ.SatakeCategory P} {hone : satakeLevel ρ P one = 0}
  {β : ∀ {a b : ℕ} (_ : 0 < a) (_ : a < b),
    (U.product.tensor 0 a b).flip.obj
        ((satakeMember ρ P 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
      windowModulesInclusion ρ P a b}
  {step : ∀ (b : ℕ) (_ : 0 < b) (A : ρ.SatakeCategory P) (hA : satakeLevel ρ P A ≤ b - 0),
    U.product.prod ((satakeMember ρ P b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
        ((satakeMember ρ P 0 b).obj ⟨A, hA⟩) ≅
      (satakeMember ρ P 0 (b + 1)).obj
        ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩}
  {step_naturality : ∀ (b : ℕ) (hb : 0 < b)
    (A B : Window.Below (satakeLevel ρ P) (b - 0)) (f : A ⟶ B),
    U.product.wl _ ((satakeMember ρ P 0 b).map f) ≫ (step b hb B.1 B.2).hom =
      (step b hb A.1 A.2).hom ≫
        (satakeMember ρ P 0 (b + 1)).map (ObjectProperty.homMk f.hom)}
  (T : (satakeRealisation ρ P U.product one hone β step step_naturality).Closure)

omit [IsAlgClosed k] in
set_option maxHeartbeats 800000 in
-- the two spellings of the modules are unified
/-- The data of the windows of the system are those over the field. -/
theorem windowData_eq (ρ : MatrixRealisation k H) (a b c : ℕ) :
    WindowData.mk (S := SmoothSpace.toOver
        (((smoothExternalSystem k).tensor.obj (graphSpace ρ b c)).obj (graphSpace ρ a b)))
      (T := SmoothSpace.toOver (graphSpace ρ a c))
      (@SmoothSpace.Hom.map _ _
        (((smoothExternalSystem k).tensor.obj (graphSpace ρ b c)).obj (graphSpace ρ a b))
        (graphSpace ρ a c) (graphMult ρ a b c))
      (graphLift ρ a c) ((smoothExternalSystem k).ext (graphSpace ρ b c) (graphSpace ρ a b))
      (graphLift ρ b c) (graphLift ρ a b) =
    WindowData.mk (graphComp ρ a b c) (graphLift ρ a c)
      (LanglandsSatake.externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)) (graphLift ρ b c)
      (graphLift ρ a b) := by
  rfl

omit [CharZero k] [IsAlgClosed k] in
/-- The lift of a window of the system is that over the field. -/
theorem functorData_eq (ρ : MatrixRealisation k H) (a b : ℕ) :
    FunctorData.mk (𝒲 := (graphSpace ρ a b).Modules) (graphLift ρ a b) =
      FunctorData.mk (graphLift ρ a b) := by
  rfl

omit [IsAlgClosed k] in
set_option maxHeartbeats 800000 in
-- the two spellings of the modules are unified
/-- The lifts of the windows of the system are those over the field. -/
theorem liftData_eq (ρ : MatrixRealisation k H) (a b c : ℕ) :
    LiftData.mk (𝒲 := (graphSpace ρ a c).Modules)
      (𝒞 := (((smoothExternalSystem k).tensor.obj (graphSpace ρ b c)).obj
        (graphSpace ρ a b)).Modules)
      ((smoothPullbackSystem k).pull (graphMult ρ a b c)) (graphLift ρ a c)
      ((smoothExternalSystem k).ext (graphSpace ρ b c) (graphSpace ρ a b)) (graphLift ρ b c)
      (graphLift ρ a b) =
    LiftData.mk (modulePullback (graphComp ρ a b c)) (graphLift ρ a c)
      (LanglandsSatake.externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)) (graphLift ρ b c)
      (graphLift ρ a b) := by
  rfl

set_option maxHeartbeats 1600000 in
-- the families of the system are compared with those over the field
/-- **The monoidal structure of a closure has a convolution pairing**, given at the windows with
large gaps by the families of the products. -/
theorem exists_isConvolutionPairing_closure :
    letI := T.monoidalCategory
    ∃ ψ, IsConvolutionPairing ρ P ψ ∧
      ∀ A B a b c (hB : a + (satakeLevel ρ P B + 2) ≤ b) (hA : b + (satakeLevel ρ P A + 2) ≤ c),
        HEq (ψ A B a b c)
          ((smoothAssociatorSystem k).memberFamily (graphSpace ρ)
            (moduleWindowLift ρ P) (graphMult ρ)
            (@codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
              (graphMult ρ) fun b => jetsDimension k H (2 * b))
            hpent (@gradedPre_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ)
              (moduleWindowLift ρ P) (graphMult ρ) fun b => jetsDimension k H (2 * b))
            (@gradedPost_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
              (graphMult ρ) fun b => jetsDimension k H (2 * b))
            T (L' := fun {_ _} h => memberFunctor ρ P h) (fun h => satakeMemberIso ρ P h)
            (A := A) (B := B) (a := a) (b := b) (c := c) hB hA) := by
  let := T.monoidalCategory
  have hex : ∀ (A B : ρ.SatakeCategory P) (a b c : ℕ)
      (hB : a + (satakeLevel ρ P B + 2) ≤ b) (hA : b + (satakeLevel ρ P A + 2) ≤ c),
      ∃ x : ∀ n, Ext ((modulePullback (graphComp ρ a b c)).obj
          ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n,
        IsMemberFamily (smoothAssociatorSystem k) (graphSpace ρ) (moduleWindowLift ρ P)
          (graphMult ρ) (@codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
            (graphMult ρ) fun b => jetsDimension k H (2 * b)) hpent
          (gradedPre_mem_codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ) _)
          (gradedPost_mem_codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ) _) T
          (L' := @memberFunctor _ _ _ _ _ _ _ _ _ _ _ ρ P)
          (@satakeMemberIso _ _ _ _ _ _ _ _ _ _ _ ρ P) hB hA x := fun A B a b c hB hA =>
    exists_isMemberFamily _ _ _ _ _ _ _ _ T _ hB hA (p' := modulePullback (graphComp ρ a b c))
      (G' := graphLift ρ a c) (F' := LanglandsSatake.externalProduct (graphAmbient ρ b c)
          (graphAmbient ρ a b))
      (A₀ := graphLift ρ b c) (B₀ := graphLift ρ a b) (liftData_eq ρ a b c) rfl rfl rfl
      (X' := StableSystem.obj (A ⊗ B).obj c) (Y' := StableSystem.obj A.obj c)
      (Z' := StableSystem.obj B.obj b) rfl rfl rfl
  choose φ hφ using hex
  have hlev : ∀ A B : ρ.SatakeCategory P, ∀ a b c, a + (satakeLevel ρ P B + 2) ≤ b →
      b + (satakeLevel ρ P A + 2) ≤ c → satakeLevel ρ P (A ⊗ B) ≤ c - a :=
    fun A B a b c hB hA => T.lev_obj_le_sub hB hA
  exact (exists_heq_memberFamily (T := T) (F := fun A B a b c => ∀ n,
      Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n)
    (Q := IsConvolutionPairing ρ P) hφ (exists_isConvolutionPairing_of_families ρ P hlev φ
    (fun A A' B B' f g a b c hB hA hB' hA' =>
      (hφ A B a b c hB hA).gradedPre_eq (hφ A' B' a b c hB' hA') f g (liftData_eq ρ a b c) rfl rfl
        rfl rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl)
    (fun A B a b c hB hA Y hY hY' =>
      (hφ A B a b c hB hA).bijOn (windowModules ρ P a c).fullyFaithfulι (windowData_eq ρ a b c)
        rfl rfl rfl ⟨Y, (windowModules_iff (P := P) (show a ≤ c by omega)).2 ⟨hY, hY'⟩⟩ rfl rfl rfl
        rfl fun n z hz => even_of_mem_codimensionLocus_graphComp ρ a b c
          (δ := jetsDimension k H (2 * b)) (n := n)
          (even_jetsDimension_two_mul (k := k) (H := H) b) (x := z) hz)
    (fun A B D a b c e hD hB hA hAB hBD =>
      ((hφ A B b c e hB hA).areAssociatedAs (hφ (A ⊗ B) D a b e hD hAB) (hφ B D a b c hD hB)
        (hφ A (B ⊗ D) a c e hBD hA) (assocV_comp_graphMult a b c e)
        (memberLiftMap_heq (functorData_eq ρ a e) rfl (X := StableSystem.obj ((A ⊗ B) ⊗ D).obj e)
          (Y := StableSystem.obj (A ⊗ (B ⊗ D)).obj e)
          (g := memberMap ρ P (hlev (A ⊗ B) D a b e hD hAB) (hlev A (B ⊗ D) a c e hBD hA)
            (α_ A B D).hom) rfl rfl HEq.rfl)).isAssociatedPairings rfl rfl rfl rfl rfl rfl
        HEq.rfl HEq.rfl HEq.rfl HEq.rfl
        (memberLift_heq (functorData_eq ρ c e) rfl rfl)
        (memberLift_heq (functorData_eq ρ b c) rfl rfl)
        (memberLift_heq (functorData_eq ρ a b) rfl rfl)
        (memberLift_heq (functorData_eq ρ b e) rfl rfl)
        (memberLift_heq (functorData_eq ρ a c) rfl rfl)
        (memberLift_heq (functorData_eq ρ a e) rfl rfl)
        (memberLift_heq (functorData_eq ρ a e) rfl rfl))) :)

end SatakePackage.LanglandsSatake

end
