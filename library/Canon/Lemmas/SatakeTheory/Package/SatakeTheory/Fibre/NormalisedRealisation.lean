import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphClassCategory
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.LeftNormalisedOfStep
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.StepNormalised

/-!
# Realisations with a normalised step

A closure has a monoidal structure, whose left unit is normalised if the step of the realisation is
normalised. The pairing of the windows is a variable, for proofs that write it in different ways.

## Main definitions

* `SatakeTheory.AreFamiliesOfClosure`

## Main results

* `SatakeTheory.isLeftNormalisedFamily_of_hasNormalisedStep`
-/

noncomputable section

universe w v v' v'' v₁ u u₁ u₂ u₃ u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake SatakePackage.LanglandsSatake LanglandsSatake.PairingWindows
  SatakePackage.LanglandsSatake.PairingWindows

namespace SatakePackage.SatakeTheory

open SatakePackage

section

variable {V : Type u'} [Category.{v'} V] {M : V → Type (u₁ + 1)} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)]
  (N : AssociatorSystem E) (pts : PointProducts N)
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b)) (μ : MultFamily E O)
  (K : ∀ {a b c : ℕ} (Z : S a c) (Y : S b c) (Y' : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj Y)).obj ((L a b).obj Y')) n))
  {W : Window.ClassCategory S Φ.Classes} {U : W.pairing.Universal}
  {C : Type u₂} [Category.{v₁} C] {R : Window.Realisation U.product C}
  {L' : ∀ {a b : ℕ}, a ≤ b → (Window.Below R.lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h)

/-- The pairing `W` is that of the kinds `K`, and the families `psi` are, from some gap between the
levels on, those of the products of the closure. -/
def AreFamiliesOfClosure [MonoidalCategory C] {space : ℕ → ℕ → V} {mult : MultFamily E space}
    {obj : C → ∀ a b, M (space a b)} (T : R.Closure) (psi : PsiFamily mult obj) : Prop :=
  ∃ (hpent : N.IsPentagon) (hpre : AssociatorSystem.IsPreStable E O L μ K)
    (hpost : AssociatorSystem.IsPostStable E O L μ K)
    (hW : N.classCategory O L μ K hpent hpre hpost = W), by
  subst hW
  exact ∀ A B : C, ∃ n, ∀ a b c (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c),
    a + n ≤ b → b + n ≤ c →
      psi A B a b c ≍ N.memberFamily O L μ K hpent hpre hpost T η hB hA

end

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  {V : Type u'} [Category.{v'} V] {M : V → Type (u₁ + 1)} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {pts : PointProducts N}
  [∀ Q R, IsIso (pts.iota Q R)] [∀ {Q R S : V} (g : Q ⟶ R) (f : R ⟶ S) (h : Q ⟶ S)
    (e : g ≫ f = h) (K : M S), IsIso ((Φ.compMap g f h e).app K)]
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] {O : ℕ → ℕ → V}
  {L : ∀ a b, S a b ⥤ M (O a b)} {μ : MultFamily E O}
  {K : ∀ {a b c : ℕ} (Z : S a c) (Y : S b c) (Y' : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj Y)).obj ((L a b).obj Y')) n)}
  {W : Window.ClassCategory S Φ.Classes} {U : W.pairing.Universal}
  {R : Window.Realisation U.product (ρ.SatakeCategory P)}
  {L' : ∀ {a b : ℕ}, a ≤ b → (Window.Below R.lev (b - a) ⥤ S a b)}
  {η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h} {D : ∀ c, M (O c (c + 1))}
  {space : ℕ → ℕ → V} (hspace : space = O) {mult : MultFamily E space} (hmult : mult ≍ μ)
  (hass : IsAssociativeMult N mult) {obj : ρ.SatakeCategory P → ∀ a b, M (space a b)}
  {hom : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  (hobjL : ∀ {a b : ℕ} (h : a ≤ b) (A : ρ.SatakeCategory P) (hA : R.lev A ≤ b - a),
    (L a b).obj ((L' h).obj ⟨A, hA⟩) ≍ obj A a b)
  (hhom : ∀ {A B : ρ.SatakeCategory P} (f : A ⟶ B), ∃ n, ∀ a b (h : a ≤ b)
    (hA : R.lev A ≤ b - a) (hB : R.lev B ≤ b - a), n ≤ b →
      (L a b).map ((L' h).map (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) (ObjectProperty.homMk f)) ≍ hom f a b)
  [∀ (A B D : ρ.SatakeCategory P) a b c e,
    IsIso (N.assocM (obj A c e) (obj B b c) (obj D a b))]
  [∀ a b c e, IsIso (N.assocV (space c e) (space b c) (space a b))]
  [Mon : MonoidalCategory (ρ.SatakeCategory P)] {psi : PsiFamily mult obj} (he : IsEvenFamily psi)
  (hn : IsNaturalFamily hom psi) (ha : IsAssociativeFamily hom hass psi)

include hG hγ hspace hmult hobjL hhom in
/-- **The normalisation of the left unit** of the monoidal structure of a closure whose realisation
has a normalised step. -/
theorem isLeftNormalisedFamily_of_hasNormalisedStep (T : R.Closure)
    (hT : Mon = T.monoidalCategory) (hψ : AreFamiliesOfClosure N O L μ K η T psi)
    (bottom : FamilyBottom P ρ γ pts obj)
    (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))
    (good : ∀ Q : V, ObjectProperty (M Q))
    (hext : ∀ {Q Q' : V} {A : M Q} {B : M Q'}, good Q A → good Q' B →
      good ((E.tensor.obj Q).obj Q') (((E.ext Q Q').obj A).obj B))
    (hKb : ∀ {Q Q' : V} {A : M Q} {B : M Q'}, good Q A → good Q' B → ∀ n,
      Function.Bijective (ExtExternal.product (k := k) (E.ext Q Q') A
        ((Φ.pull (pts.terminal.from Q')).obj pts.O) B
        ((Φ.pull (pts.terminal.from Q)).obj pts.O) n))
    (hobj : ∀ A : ρ.SatakeCategory P, ∃ n, ∀ a b, a + n ≤ b → good (space a b) (obj A a b))
    (bottom_natural : ∀ {A B : ρ.SatakeCategory P} (f : A ⟶ B), ∃ n, ∀ b, n ≤ b → ∀ x,
      gradedPostLinear k _ (hom f 0 b) (bottom A b x) =
        bottom B b (((ρ.cohomology P γ).map f).hom x))
    (bottom_injective : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Injective (bottom A b))
    (unit_bijective : Function.Bijective fun r : k => r • unit)
    (transport : HasFamilyTransports P ρ γ hass he hn ha bottom)
    (hD : ∀ c, good (O c (c + 1)) (D c))
    (hassoc : ∀ c {Q Q' : V} (B : M Q) (B' : M Q'), IsIso (N.assocM (D c) B B'))
    (hstep : HasNormalisedStep N pts O L μ K η D fun A b x => bottom A b x) :
    IsLeftNormalisedFamily P ρ γ hass he hn ha bottom unit := by
  subst hT
  obtain ⟨hpent, hpre, hpost, hW, hψ⟩ := hψ
  have hW' : N.classCategory O L μ K hpent hpre hpost = W := hW
  subst hW'
  obtain ⟨_, _, _, _, s, κ, w, hs, hκ, hw, hbot⟩ := hstep
  exact isLeftNormalisedFamily_of_step_of_eq hG P ρ γ hγ O L μ @K hpent @hpre @hpost @η T D κ hκ w
    hw s hs hspace hmult hass obj @hom @hobjL @hhom he hn ha hψ bottom unit good hext hKb hobj
    bottom_natural bottom_injective unit_bijective transport ⟨0, fun c _ => hD c⟩ hassoc hbot

end SatakePackage.SatakeTheory

end
