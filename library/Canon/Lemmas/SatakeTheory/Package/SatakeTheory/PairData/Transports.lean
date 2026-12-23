import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.Readings

/-!
# Transports from readings

When eventually every pair, and its first object with the unit, has a reading along one transport,
the pairs have transports.

## Main results

* `SatakeTheory.hasFamilyTransports_of_readings`
-/

noncomputable section

universe w v v' u u₁ u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows

open CategoryTheory.FibreFunctor

namespace SatakePackage.SatakeTheory

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)) [MonoidalCategory (ρ.SatakeCategory P)]
  {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N} {space : ℕ → ℕ → V} {mult : MultFamily E space}
  {obj : ρ.SatakeCategory P → ∀ a b, M (space a b)}
  {hom : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  (h : IsAssociativeMult N mult) {psi : PsiFamily mult obj} (he : IsEvenFamily psi)
  (hn : IsNaturalFamily hom psi) (ha : IsAssociativeFamily hom h psi)
  (bottom : FamilyBottom P ρ γ U obj)

omit [ConnectedSpace (PrimeSpectrum H)] [∀ Q, EnoughInjectives (M Q)] in
/-- **Transports from readings.** -/
theorem hasFamilyTransports_of_readings
    (hr : ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      ∃ T : FactorTransport.{u, w} k ((ρ.cohomology P γ).obj A)
          (∀ n, Ext.{w} ((Φ.pull (U.terminal.from (space b c))).obj U.O) (obj A b c) n),
        (∃ r, IsPairReading (F := ρ.cohomology P γ) bottom h he hn ha (B := B) T r) ∧
          ∃ r, IsPairReading (F := ρ.cohomology P γ) bottom h he hn ha (B := 𝟙_ _) T r) :
    HasFamilyTransports P ρ γ h he hn ha bottom := fun A B =>
  (hr A B).imp fun _ hr b c hb hc => (hr b c hb hc).imp fun _ hT =>
    ⟨hT.1.elim fun _ hS => hS.elim fun S _ => ⟨S⟩, hT.2.elim fun _ hS => hS.elim fun S _ => ⟨S⟩⟩

end SatakePackage.SatakeTheory

end
