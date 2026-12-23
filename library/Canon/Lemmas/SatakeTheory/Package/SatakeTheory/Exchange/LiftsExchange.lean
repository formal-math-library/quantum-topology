import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowsLiftExchange

/-!
# The exchange lifts from transports at opposite points

For windows given abstractly let one transport serve each object at two levels and each point
other than zero, and let, at late levels `b + b' = c`, the transport of `A` at `t` and that of `B`
at `-t` have exchanged readings.  Used at `1` and `-1`, also with the unit, these lift the exchange
of the two factors.

## Main results

* `SatakeTheory.Exchange.liftsExchange_of_transports`
-/

noncomputable section

universe w v v' u u₁ u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake

open CategoryTheory.FibreFunctor

open scoped TensorProduct

namespace SatakePackage.SatakeTheory.Exchange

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
/-- **The exchange lifts**, from transports whose pairs at opposite points have exchanged
readings. -/
theorem liftsExchange_of_transports (hunit : Function.Bijective fun r : k => r • unit)
    (hcancel : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun x => W.box k A (𝟙_ _) 0 b c x (bottom (𝟙_ _) b unit))
    (T : ∀ (A : ρ.SatakeCategory P) (b c : ℕ), k →
      FactorTransport.{u, w} k ((ρ.cohomology P γ).obj A) (W.cl k A b c))
    (hexch : ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ b b' c, n ≤ b → n ≤ b' → b + b' = c →
      ∀ t : k, t ≠ 0 → W.IsExchanged bottom (T A b c t) (T B b' c (-t))) :
    W.LiftsExchange P ρ γ bottom unit := by
  refine W.liftsExchange_of_exchanged hG P ρ γ hγ bottom unit hunit hcancel fun A B => ?_
  choose n hn using hexch
  refine ⟨n A B + n A (𝟙_ _) + n B (𝟙_ _) + n (𝟙_ _) (𝟙_ _), fun b c hb hc =>
    ⟨T A b c 1, T B (c - b) c (-1), T (𝟙_ _) (c - b) c (-1), T (𝟙_ _) b c 1,
      hn A B b (c - b) c (by omega) (by omega) (by omega) 1 one_ne_zero,
      hn A (𝟙_ _) b (c - b) c (by omega) (by omega) (by omega) 1 one_ne_zero, ?_, ?_⟩⟩
  · simpa only [neg_neg] using
      hn B (𝟙_ _) (c - b) b c (by omega) (by omega) (by omega) (-1) (neg_ne_zero.2 one_ne_zero)
  · obtain ⟨S, S', -⟩ :=
      hn (𝟙_ _) (𝟙_ _) b (c - b) c (by omega) (by omega) (by omega) 1 one_ne_zero
    exact ⟨⟨S'⟩, ⟨S⟩⟩

end SatakePackage.SatakeTheory.Exchange

end
