import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PairingOfClosure
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowSystem
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.FamiliesAssociative
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.GraphFamilies
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.NormalisedRealisation

/-!
# The families of convolution are those of the closure

The families of convolution on the windows of graphs are, from some gap between the levels on, the
families of the products of the closure.  The last clause is written for the pairing of the graphs
as it stands, so that it can be handed on without spelling out the kinds of families.

## Main results

* `SatakeTheory.exists_graphFamilies_areFamiliesOfClosure`
-/

noncomputable section

universe w v v' v'' v₁ u u' u'' u₁ u₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake LanglandsSatake.PairingWindows
  SatakePackage.LanglandsSatake.PairingWindows

open CategoryTheory.Abelian (Ext)

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

section

variable {V : Type u'} [Category.{v'} V] {M : V → Type (u₁ + 1)} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)] {N : AssociatorSystem E}
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] {O : ℕ → ℕ → V}
  {L : ∀ a b, S a b ⥤ M (O a b)} {μ : MultFamily E O}
  {K : ∀ {a b c : ℕ} (Z : S a c) (Y : S b c) (Y' : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj Y)).obj ((L a b).obj Y')) n)}
  {hpent : N.IsPentagon} {hpre : AssociatorSystem.IsPreStable E O L μ K}
  {hpost : AssociatorSystem.IsPostStable E O L μ K}
  {U : (N.classCategory O L μ K hpent hpre hpost).pairing.Universal} {C : Type u₂} [Category.{v₁} C]
  {R : Window.Realisation U.product C}
  {L' : ∀ {a b : ℕ}, a ≤ b → (Window.Below R.lev (b - a) ⥤ S a b)}
  {η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h} {T : R.Closure} {space : ℕ → ℕ → V}
  {mult : MultFamily E space} {obj : C → ∀ a b, M (space a b)}
  {χ : C → C → ℕ → ℕ → ℕ → Type w} {IsPairing : (∀ A B a b c, χ A B a b c) → Prop}

/-- Let a pairing be given by the families of the products of a closure, and let families spell it
from some gap between the levels on. Then these are associative and those of the closure. The
spaces, modules and properties are variables, so that nothing is unfolded in comparing them. -/
theorem exists_areFamiliesOfClosure {Mon : MonoidalCategory C} (hMon : Mon = T.monoidalCategory)
    {P₁ P₂ : PsiFamily mult obj → Prop}
    (hψ : ∃ ψ : ∀ A B a b c, χ A B a b c, IsPairing ψ ∧
      ∀ A B a b c (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c),
        ψ A B a b c ≍ N.memberFamily O L μ K hpent hpre hpost T η hB hA)
    (hpsi : ∀ {ψ : ∀ A B a b c, χ A B a b c}, IsPairing ψ → ∃ psi, P₁ psi ∧ P₂ psi ∧
      ∀ A B : C, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → psi A B a b c ≍ ψ A B a b c)
    (hspace : space = O) (hmult : mult ≍ μ) (hass : IsAssociativeMult N mult)
    {hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
    (hobj : ∀ {a b : ℕ} (h : a ≤ b) (A : C) (hA : R.lev A ≤ b - a),
      (L a b).obj ((L' h).obj ⟨A, hA⟩) ≍ obj A a b)
    (hhom : ∀ {A B : C} (f : A ⟶ B), ∃ n, ∀ a b (h : a ≤ b) (hA : R.lev A ≤ b - a)
      (hB : R.lev B ≤ b - a), n ≤ b →
        (L a b).map ((L' h).map (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) (ObjectProperty.homMk f)) ≍
          hom f a b) :
    ∃ (ψ : ∀ A B a b c, χ A B a b c) (psi : PsiFamily mult obj), IsPairing ψ ∧ P₁ psi ∧ P₂ psi ∧
      IsAssociativeFamily hom hass psi ∧
      (∀ A B : C, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → psi A B a b c ≍ ψ A B a b c) ∧
      AreFamiliesOfClosure N O L μ K η T psi := by
  subst hMon
  obtain ⟨ψ, hψ, hψT⟩ := hψ
  obtain ⟨psi, h₁, h₂, h⟩ := hpsi hψ
  have h' : ∀ A B : C, ∃ n, ∀ a b c (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c),
      a + n ≤ b → b + n ≤ c →
        psi A B a b c ≍ N.memberFamily O L μ K hpent hpre hpost T η hB hA :=
    fun A B => (h A B).imp fun _ hn a b c hB hA hb hc =>
      (hn a b c hb hc).trans (hψT A B a b c hB hA)
  exact ⟨ψ, psi, hψ, h₁, h₂, isAssociativeFamily_of_closure_of_eq N O L μ K hpent hpre hpost η T
    hspace hmult hass obj hom hobj hhom h', h, hpent, hpre, hpost, rfl, h'⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  {hpent : (smoothAssociatorSystem k).IsPentagon}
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

/-- **The families of convolution on the windows of graphs** are even, natural and associative,
spell a convolution pairing, and are those of the closure. -/
theorem exists_graphFamilies_areFamiliesOfClosure :
    letI := T.monoidalCategory
    ∃ (ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
        Ext ((modulePullback (graphComp ρ a b c)).obj
          ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n)
      (psi : PsiFamily (systemMult ρ) (windowObj ρ P)),
      IsConvolutionPairing ρ P ψ ∧ IsEvenFamily psi ∧ IsNaturalFamily (windowHom ρ P) psi ∧
      IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi ∧
      (∀ A B : ρ.SatakeCategory P, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
        psi A B a b c ≍ ψ A B a b c) ∧
      AreFamiliesOfClosure (smoothAssociatorSystem k) (graphSpace ρ) (moduleWindowLift ρ P)
        (graphMult ρ)
        (codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
          fun b => jetsDimension k H (2 * b))
        (R := satakeRealisation ρ P U.product one hone β step step_naturality)
        (L' := fun {_ _} h => memberFunctor ρ P h) (fun h => satakeMemberIso ρ P h) T psi := by
  let := T.monoidalCategory
  exact exists_areFamiliesOfClosure rfl (exists_isConvolutionPairing_closure T)
    (exists_psiFamily_of_pairing ρ P) rfl HEq.rfl _ (by intros; rfl) (windowHom_heq ρ P)

end SatakePackage.SatakeTheory

end
