import Canon.Lemmas.LanglandsSatake.Fibre.TransportDegrees
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairingFamilies

/-!
# Degrees of the products from pieces of the classes of families

On windows of families let the classes have independent pieces by degree, which the bottom classes
keep, which the pairing lowers by a number depending on the middle level, and which products add and
reflect as soon as they are injective. Then every monoidal structure on cohomology with the formula
of the pairing adds degrees.

## Main results

* `SatakeTheory.familyAddsDegrees_of_parts`
-/

noncomputable section

universe w v v' u u₁ u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X] [_root_.Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  [MonoidalCategory (ρ.SatakeCategory P)]
  {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N}
  {space : ℕ → ℕ → V} {mult : PairingWindows.MultFamily E space}
  {obj : ρ.SatakeCategory P → ∀ a b, M (space a b)}
  {hom : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  (h : PairingWindows.IsAssociativeMult N mult) {psi : PairingWindows.PsiFamily mult obj}
  (he : PairingWindows.IsEvenFamily psi) (hn : PairingWindows.IsNaturalFamily hom psi)
  (ha : PairingWindows.IsAssociativeFamily hom h psi)
  (bottom : PairingWindows.FamilyBottom P ρ γ U obj)
  (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))
  (deg : ∀ Q : V, ℤ → ∀ A B : M Q, Submodule k (∀ n, Ext.{w} A B n))

omit [∀ Q, EnoughInjectives (M Q)] in
/-- **The products on cohomology add degrees** when the classes on the spaces have independent
pieces of one degree, the bottom classes keep degrees, the pairing lowers them by `j` of the middle
level and products add them and, when injective, reflect them. -/
theorem familyAddsDegrees_of_parts (hunit : unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) 0)
    (j : ℕ → ℤ) (hj : j 0 = 0) (hind : ∀ Q A B, iSupIndep fun e => deg Q e A B)
    (hbottom : ∀ A, ∃ n, ∀ b, n ≤ b → ∀ e, ∀ x ∈ (ρ.cohomologyGrading P γ).part A e,
      bottom A b x ∈ deg _ e _ _)
    (hpair : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ e
      (z : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from (space 0 c))).obj U.O) (obj (A ⊗ B) 0 c) n),
      z ∈ deg _ e _ _ → Φ.actClasses U.O (mult 0 b c) _ (U.terminal.from _)
          (U.terminal.hom_ext _ _) (psi A B 0 b c) z ∈
        deg _ (e - j b) _ _)
    (hbox : ∀ {S R : V} {A : M S} {B : M R}
      (x : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from S)).obj U.O) A n)
      {y : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from R)).obj U.O) B n} {e e' : ℤ},
      y ∈ deg R e' _ B →
      (x ∈ deg S e _ A → E.pointBox (U.iota S R) x y ∈ deg _ (e + e') _ _) ∧
      ((Function.Injective fun x : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from S)).obj U.O) A n =>
          E.pointBox (U.iota S R) x y) →
        E.pointBox (U.iota S R) x y ∈ deg _ (e + e') _ _ → x ∈ deg S e _ A)) :
    PairingWindows.FamilyAddsDegrees P ρ γ h he hn ha bottom unit := by
  intro lift hspec hcancel hinj μ hε hμ
  refine isMonoidal_of_parts (ρ.cohomologyGrading P γ)
    (cl := fun A a b => ∀ n, Ext.{w} ((Φ.pull (U.terminal.from (space a b))).obj U.O) (obj A a b) n)
    (cl₂ := fun A B a b c => ∀ n, Ext.{w}
      ((Φ.pull (U.terminal.from ((E.tensor.obj (space b c)).obj (space a b)))).obj U.O)
      (((E.ext _ _).obj (obj A b c)).obj (obj B a b)) n)
    (fun A B b c x y => E.pointBox (A := obj A b c) (B := obj B 0 b) (U.iota _ _) x y)
    (fun A B b c => Φ.actClassesLinear k U.O (mult 0 b c) _ _ (U.terminal.hom_ext _ _)
      (psi A B 0 b c))
    bottom (fun A b c => lift A b c) unit hspec hinj
    (fun A a b i => deg _ (i - j a) _ _) (fun A B a b c i => deg _ (i - j a - j b) _ _)
    (fun A B a b c => (hind _ _ _).comp fun i i' e => by simpa using e)
    (fun A => ?_) (fun A B => ?_) (fun A B => ⟨0, fun b c _ _ i i' x hx y hy => ?_⟩) (fun A => ?_)
    ?_ μ hε hμ
  · obtain ⟨n, hn'⟩ := hbottom A
    exact ⟨n, fun b hb i x hx => by simpa [hj] using hn' b hb i x hx⟩
  · obtain ⟨n, hn'⟩ := hpair A B
    refine ⟨n, fun b c hb hc i z hz => ?_⟩
    exact hn' b c hb hc (i - j 0) z hz
  · rw [show i + i' - j 0 - j b = (i - j b) + (i' - j 0) by omega]
    exact (hbox x hy).1 hx
  · obtain ⟨n₁, h₁⟩ := hcancel A
    obtain ⟨n₂, h₂⟩ := hbottom (𝟙_ _)
    refine ⟨n₁ + n₂, fun b c hb hc i x hx => ?_⟩
    refine (hbox x (h₂ b (by omega) 0 unit hunit)).2 (h₁ b c (by omega) (by omega)) ?_
    simpa [hj] using hx
  · refine Eq.mp (congrArg (fun e : ℤ => unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) e) ?_) hunit
    rfl

end SatakePackage.SatakeTheory

end
