import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.MonoidalInputs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.MultFamily

/-!
# Windows from families with named types

The fields of pairings on windows get names as types of families over arbitrary spaces, and the
inputs of the monoidal structure on cohomology are restated for such families. At concrete
families the statements are then compared head by head, without unfolding the record of windows.

## Main definitions

* `LanglandsSatake.PairingWindows.PsiFamily` and the laws `IsAssociativeMult`, `IsEvenFamily`,
  `IsNaturalFamily`, `IsAssociativeFamily`
* `LanglandsSatake.PairingWindows.ofFamilies`
* `LanglandsSatake.PairingWindows.FamilyBottom`

## Main results
-/

noncomputable section

universe w v v' v'' u u₁ u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation

open CategoryTheory.FibreFunctor

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

namespace PairingWindows

open _root_.LanglandsSatake.PairingWindows

section Families

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} (E : ExternalSystem Φ)

variable {E} [∀ P, HasExt.{w} (M P)]

/-- Associativity of a family of multiplications. -/
def IsAssociativeMult (N : AssociatorSystem E) {space : ℕ → ℕ → V}
    (mult : MultFamily E space) : Prop :=
  ∀ a b c e : ℕ, N.assocV (space c e) (space b c) (space a b) ≫
      E.tmap (𝟙 _) (mult a b c) ≫ mult a c e =
    E.tmap (mult b c e) (𝟙 _) ≫ mult a b e

variable {C : Type u''} [Category.{v''} C] [MonoidalCategory C] {space : ℕ → ℕ → V}

/-- Families of classes of a pairing on the windows. -/
def PsiFamily (mult : MultFamily E space) (obj : C → ∀ a b, M (space a b)) :=
  ∀ (A B : C) (a b c n : ℕ), Ext.{w} ((Φ.pull (mult a b c)).obj (obj (A ⊗ B) a c))
    (((E.ext _ _).obj (obj A b c)).obj (obj B a b)) n

variable {mult : MultFamily E space} {obj : C → ∀ a b, M (space a b)}

/-- The classes are even. -/
def IsEvenFamily (psi : PsiFamily mult obj) : Prop :=
  ∀ (A B : C) (a b c : ℕ), IsEven (psi A B a b c)

/-- The classes are natural from some gap on. -/
def IsNaturalFamily (hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b)
    (psi : PsiFamily mult obj) : Prop :=
  ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
    ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      gradedPre ((Φ.pull (mult a b c)).map (hom (f ⊗ₘ g) a c)) (psi A' B' a b c) =
        gradedPost (psi A B a b c) (E.emap (hom f b c) (hom g a b))

variable {N : AssociatorSystem E} [∀ P, EnoughInjectives (M P)]

/-- The classes are associative from some gap on. -/
def IsAssociativeFamily (hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b)
    (h : IsAssociativeMult N mult) (psi : PsiFamily mult obj) : Prop :=
  ∀ A B D : C, ∃ n, ∀ a b c e, a + n ≤ b → b + n ≤ c → c + n ≤ e →
    gradedComp (gradedPre
        ((Φ.compMap (E.tmap (mult b c e) (𝟙 (space a b))) (mult a b e) _ rfl).app _)
        (LanglandsSatake.gradedMap (Φ.pull (E.tmap (mult b c e) (𝟙 (space a b))))
            (psi (A ⊗ B) D a b e)))
      (gradedPre (E.theta (mult b c e) (𝟙 (space a b)) (obj (A ⊗ B) b e) (obj D a b))
        (E.extClasses (psi A B b c e) (gradedOf ((Φ.idMap _).app (obj D a b))))) =
    gradedPre ((Φ.pull (E.tmap (mult b c e) (𝟙 (space a b)) ≫ mult a b e)).map
          (hom (α_ A B D).hom a e) ≫
        (Φ.compMap (N.assocV _ _ _) (E.tmap (𝟙 (space c e)) (mult a b c) ≫ mult a c e) _
          (h a b c e)).app _)
      (gradedPost (LanglandsSatake.gradedMap (Φ.pull (N.assocV _ _ _))
        (gradedComp (gradedPre
            ((Φ.compMap (E.tmap (𝟙 (space c e)) (mult a b c)) (mult a c e) _ rfl).app _)
            (LanglandsSatake.gradedMap (Φ.pull (E.tmap (𝟙 (space c e)) (mult a b c)))
              (psi A (B ⊗ D) a c e)))
          (gradedPre (E.theta (𝟙 (space c e)) (mult a b c) (obj A c e) (obj (B ⊗ D) a c))
            (E.extClasses (gradedOf ((Φ.idMap _).app (obj A c e))) (psi B D a b c)))))
        (N.assocM _ _ _))

/-- Windows from families with their types named. -/
def ofFamilies (U : PointProducts N) (mult : MultFamily E space)
    (hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b)
    (h : IsAssociativeMult N mult) (psi : PsiFamily mult obj) (he : IsEvenFamily psi)
    (hn : IsNaturalFamily hom psi) (ha : IsAssociativeFamily hom h psi) : PairingWindows U C where
  space := space
  mult := mult
  mult_assoc := h
  obj := obj
  hom := hom
  psi := psi
  psi_even := he
  psi_natural := hn
  psi_assoc := ha

end Families

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

variable [MonoidalCategory (ρ.SatakeCategory P)]

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N}
  [∀ Q R, IsIso (U.iota Q R)] [∀ {Q R S : V} (g : Q ⟶ R) (f : R ⟶ S) (h : Q ⟶ S) (e : g ≫ f = h)
      (K : M S), IsIso ((Φ.compMap g f h e).app K)]
  {space : ℕ → ℕ → V} {mult : MultFamily E space} {obj : ρ.SatakeCategory P → ∀ a b, M (space a b)}
  {hom : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  [∀ (A B D : ρ.SatakeCategory P) a b c e,
    IsIso (N.assocM (obj A c e) (obj B b c) (obj D a b))]
  [∀ a b c e, IsIso (N.assocV (space c e) (space b c) (space a b))]
  (h : IsAssociativeMult N mult) {psi : PsiFamily mult obj} (he : IsEvenFamily psi)
  (hn : IsNaturalFamily hom psi) (ha : IsAssociativeFamily hom h psi)

variable (U obj) in
/-- Cohomology as classes on the bottom spaces of families. -/
abbrev FamilyBottom := ∀ A b, (ρ.cohomology P γ).obj A →ₗ[k] ∀ n,
  Ext.{w} ((Φ.pull (U.terminal.from (space 0 b))).obj U.O) (obj A 0 b) n

variable (bottom : FamilyBottom P ρ γ U obj)
    (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))

/-- `HasPairTransports` at the windows of families. -/
def HasFamilyTransports : Prop :=
  (ofFamilies U mult hom h psi he hn ha).HasPairTransports P ρ γ bottom

/-- `IsLeftNormalised` at the windows of families. -/
def IsLeftNormalisedFamily : Prop :=
  (ofFamilies U mult hom h psi he hn ha).IsLeftNormalised P ρ γ bottom unit

/-- `AddsDegrees` at the windows of families. -/
def FamilyAddsDegrees : Prop :=
  (ofFamilies U mult hom h psi he hn ha).AddsDegrees P ρ γ bottom unit

/-- `RestrictsWeights` at the windows of families. -/
def FamilyRestrictsWeights : Prop :=
  (ofFamilies U mult hom h psi he hn ha).RestrictsWeights P ρ γ bottom unit

/-- `LiftsExchange` at the windows of families. -/
def FamilyLiftsExchange : Prop :=
  (ofFamilies U mult hom h psi he hn ha).LiftsExchange P ρ γ bottom unit

end PairingWindows

end SatakePackage.LanglandsSatake

end
