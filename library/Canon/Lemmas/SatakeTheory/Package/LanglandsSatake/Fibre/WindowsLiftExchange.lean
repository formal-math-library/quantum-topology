import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.MonoidalInputs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapExchangeStep
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.CohomologyExact

/-!
# The exchange lifts when the readings of the transports are exchanged

For windows given abstractly let, eventually, transports of two objects and of the unit serve the
pairs in both orders and let morphisms of the pairs exchange their readings at the generic fibre.
Then the exchange of the two factors lifts, up to twists.

## Main results

* `LanglandsSatake.PairingWindows.liftsExchange_of_exchanged`
-/

noncomputable section

universe w v v' u u₁ u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

open CategoryTheory.FibreFunctor

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake.PairingWindows

open _root_.LanglandsSatake

open SatakePackage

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

variable [MonoidalCategory (ρ.SatakeCategory P)]

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N}
  (W : PairingWindows U (ρ.SatakeCategory P))
  (bottom : W.Bottom P ρ γ) (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))

omit [∀ Q, EnoughInjectives (M Q)] in
include hG hγ in
/-- **The exchange lifts**, from transports at late levels with exchanged readings. -/
theorem liftsExchange_of_exchanged (hunit : Function.Bijective fun r : k => r • unit)
    (hcancel : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun x => W.box k A (𝟙_ _) 0 b c x (bottom (𝟙_ _) b unit))
    (hexchanged : ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      ∃ (TA : FactorTransport.{u, w} k ((ρ.cohomology P γ).obj A) (W.cl k A b c))
        (TB : FactorTransport.{u, w} k ((ρ.cohomology P γ).obj B) (W.cl k B (c - b) c))
        (T₁ : FactorTransport.{u, w} k ((ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))
          (W.cl k (𝟙_ _) (c - b) c))
        (T₁' : FactorTransport.{u, w} k ((ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))
          (W.cl k (𝟙_ _) b c)),
        W.IsExchanged bottom TA TB ∧ W.IsExchanged bottom TA T₁ ∧ W.IsExchanged bottom TB T₁' ∧
        Nonempty (PairTransport T₁ (W.bottomBox k bottom (𝟙_ _) (𝟙_ _) (c - b) c)
          (W.pair k (𝟙_ _) (𝟙_ _) 0 (c - b) c ∘ₗ bottom (𝟙_ _ ⊗ 𝟙_ _) c)) ∧
        Nonempty (PairTransport T₁' (W.bottomBox k bottom (𝟙_ _) (𝟙_ _) b c)
          (W.pair k (𝟙_ _) (𝟙_ _) 0 b c ∘ₗ bottom (𝟙_ _ ⊗ 𝟙_ _) c))) :
    W.LiftsExchange P ρ γ bottom unit := by
  intro lift hlift μ _ hμ A B
  have := finite_cohomology hG P ρ γ hγ
  let := μ
  exact W.exists_twisted_swaps bottom unit hunit lift hlift hcancel hμ A B (hexchanged A B)

end SatakePackage.LanglandsSatake.PairingWindows

end
