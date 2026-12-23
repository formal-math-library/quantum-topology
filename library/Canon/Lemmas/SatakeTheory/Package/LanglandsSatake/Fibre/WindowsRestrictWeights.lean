import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Fibre.SwapTransport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LevelGrading
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.MonoidalInputs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightGermRestrictions

/-!
# Weights restrict in products from the readings of the transports

For windows given abstractly let, at some late levels, a transport of the first object serve the
pair and the pair with the unit, and let the families that read at the generic fibre as a product
of degrees or of weights have their sum as degree or weight. Then the twist keeps degrees and the
twisted products of weights restrict to zero on the other closures.

## Main results

* `LanglandsSatake.PairingWindows.exists_twist_of_readings`
* `LanglandsSatake.PairingWindows.restrictsWeights_of_readings`
-/

noncomputable section

universe w v v' u u₁ u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

open CategoryTheory.FibreFunctor

open scoped TensorProduct DirectSum

namespace SatakePackage.LanglandsSatake.PairingWindows

open _root_.LanglandsSatake _root_.LanglandsSatake.PairingWindows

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

include hG hγ in
/-- A class that has weight `l` where it has that degree restricts to zero, at late levels, on the
other closures of the degree. -/
private theorem exists_restrictions_eq_zero (A : ρ.SatakeCategory P) (l : X →+ ℤ)
    (z : (ρ.cohomology P γ).obj A)
    (hz : z ∈ (ρ.cohomologyGrading P γ).part A (l P.twoRho) →
      z ∈ ρ.closureWeightPart P γ A l) :
    ∃ n₀, ∀ L, n₀ ≤ L →
      ∀ (hL : StableSystem.start A.obj ≤ L)
        (v : (pointPushforward (ρ.latticeAmbient L k) (l P.twoRho)).obj
          (StableSystem.obj A.obj L)),
      cohomologyLevel γ A hL (DirectSum.lof k ℤ (fun e =>
        ((pointPushforward (ρ.latticeAmbient L k) e).obj
          (StableSystem.obj A.obj L) : Type u)) (l P.twoRho) v) = z →
      ∀ m : X →+ ℤ, m ≠ l → m P.twoRho = l P.twoRho →
        ((deRhamRestriction (ρ.latticeAmbient L k) (ρ.isClosed_semiInfiniteClosure P L m)
          (l P.twoRho)).app (StableSystem.obj A.obj L)).hom v = 0 := by
  by_cases hmem : z ∈ (ρ.cohomologyGrading P γ).part A (l P.twoRho)
  · exact exists_deRhamRestriction_eq_zero_of_mem_closureWeightPart hG P ρ γ hγ A (hz hmem)
  · refine ⟨0, fun L _ hL w hw => absurd ?_ hmem⟩
    rw [← hw]
    exact cohomologyLevel_mem_cohomologyGrading ρ γ A hL _ ⟨w, rfl⟩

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
set_option maxHeartbeats 1600000 in
-- the classes of the windows are compared with cohomology
/-- **The twist of a transport**: it keeps degrees and its products of weights have the sum as
weight where they have its degree, when the families of the transport say so. -/
theorem exists_twist_of_readings (hunit : Function.Bijective fun r : k => r • unit)
    (hunit₀ : unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) 0)
    {A B : ρ.SatakeCategory P} {b c : ℕ} (lA : (ρ.cohomology P γ).obj A →ₗ[k] W.cl k A b c)
    (hlift : ∀ x, W.pair k A (𝟙_ _) 0 b c
        (bottom (A ⊗ 𝟙_ _) c (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
      W.box k A (𝟙_ _) 0 b c (lA x) (bottom (𝟙_ _) b unit))
    (hcancel : Function.Injective fun x => W.box k A (𝟙_ _) 0 b c x (bottom (𝟙_ _) b unit))
    (μ : (ρ.cohomology P γ).Monoidal)
    (hμ : ∀ D, (D = B ∨ D = 𝟙_ (ρ.SatakeCategory P)) → ∀ x y,
      W.pair k A D 0 b c (bottom (A ⊗ D) c ((μ.toLaxMonoidal.μ A D).hom (x ⊗ₜ y))) =
        W.box k A D 0 b c (lA x) (bottom D b y))
    (T : FactorTransport.{u, w} k ((ρ.cohomology P γ).obj A) (W.cl k A b c))
    (hS : ∀ D, (D = B ∨ D = 𝟙_ (ρ.SatakeCategory P)) →
      ∃ (S : PairTransport T (W.bottomBox k bottom A D b c)
          (W.pair k A D 0 b c ∘ₗ bottom (A ⊗ D) c))
        (φ : (ρ.cohomology P γ).obj (A ⊗ D) →
          (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj D),
        (∀ v, S.res₀ (S.family v) = W.pair k A D 0 b c (bottom (A ⊗ D) c v)) ∧
        (∀ v, S.res₁ (S.family v) = S.box₁ (T.source.rTensor _ (φ v))) ∧
        (∀ (e e' : ℤ), ∀ x ∈ (ρ.cohomologyGrading P γ).part A e,
          ∀ y ∈ (ρ.cohomologyGrading P γ).part D e', ∀ v, φ v = x ⊗ₜ y →
          v ∈ (ρ.cohomologyGrading P γ).part (A ⊗ D) (e + e')) ∧
        ∀ (i j : X →+ ℤ), ∀ x ∈ ρ.closureWeightPart P γ A i,
          ∀ y ∈ ρ.closureWeightPart P γ D j, ∀ v, φ v = x ⊗ₜ y →
          v ∈ (ρ.cohomologyGrading P γ).part (A ⊗ D) ((i + j) P.twoRho) →
          v ∈ ρ.closureWeightPart P γ (A ⊗ D) (i + j)) :
    ∃ θ : (ρ.cohomology P γ).obj A ≃ₗ[k] (ρ.cohomology P γ).obj A,
      (∀ e, ∀ x ∈ (ρ.cohomologyGrading P γ).part A e,
        θ x ∈ (ρ.cohomologyGrading P γ).part A e) ∧
      ∀ D, (D = B ∨ D = 𝟙_ (ρ.SatakeCategory P)) → ∀ (i j : X →+ ℤ),
      ∀ x ∈ ρ.closureWeightPart P γ A i, ∀ y ∈ ρ.closureWeightPart P γ D j,
        (μ.toLaxMonoidal.μ A D).hom (θ x ⊗ₜ[k] y) ∈
            (ρ.cohomologyGrading P γ).part (A ⊗ D) ((i + j) P.twoRho) →
          (μ.toLaxMonoidal.μ A D).hom (θ x ⊗ₜ[k] y) ∈
            ρ.closureWeightPart P γ (A ⊗ D) (i + j) := by
  have := finite_cohomology hG P ρ γ hγ
  obtain ⟨SU, φU, hresU, hgenU, hdegU, -⟩ := hS _ (Or.inr rfl)
  let e₁ := ((ρ.cohomology P γ).mapIso (ρ_ A)).toLinearEquiv
  have hlift' : ∀ x, (W.pair k A (𝟙_ _) 0 b c ∘ₗ bottom (A ⊗ 𝟙_ _) c) (e₁.symm x) =
      W.bottomBox k bottom A (𝟙_ _) b c (lA x ⊗ₜ unit) := hlift
  obtain ⟨hlA, θ, ξ, hξ₁, hξ₀⟩ := SU.exists_twist unit hunit e₁ lA hlift' hcancel
  have key : ∀ D, (D = B ∨ D = 𝟙_ (ρ.SatakeCategory P)) →
      ∀ (S : PairTransport T (W.bottomBox k bottom A D b c)
          (W.pair k A D 0 b c ∘ₗ bottom (A ⊗ D) c))
        (φ : (ρ.cohomology P γ).obj (A ⊗ D) →
          (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj D),
      (∀ v, S.res₀ (S.family v) = W.pair k A D 0 b c (bottom (A ⊗ D) c v)) →
      (∀ v, S.res₁ (S.family v) = S.box₁ (T.source.rTensor _ (φ v))) →
      ∀ x y, ∃ v, φ v = x ⊗ₜ y ∧ (μ.toLaxMonoidal.μ A D).hom (θ x ⊗ₜ y) = v := by
    intro D hD S φ hres hgen x y
    obtain ⟨R, hR⟩ := S.exists_restriction hξ₁ hξ₀
    refine ⟨R.symm (x ⊗ₜ y), ?_, ?_⟩
    · obtain ⟨v', hv'⟩ := R.surjective (φ (R.symm (x ⊗ₜ y)))
      have h := (hgen _).trans ((congrArg _ (congrArg _ hv'.symm)).trans (hR v').1.symm)
      rw [← hv', ← S.family_injective (S.res₁_injective h), R.apply_symm_apply]
    · refine S.conditions.1 ((hμ D hD _ _).trans
        (Eq.trans ?_ ((hR (R.symm (x ⊗ₜ y))).2.symm.trans (hres _))))
      rw [R.apply_symm_apply]
      simp [bottomBox]
  refine ⟨θ, fun e x hx => ?_, fun D hD i j x hx y hy hmem => ?_⟩
  · obtain ⟨v, hφ, hv⟩ := key _ (Or.inr rfl) SU φU hresU hgenU x unit
    have hmap : e₁.symm (θ x) = v :=
      (SU.conditions.1 ((hlift' (θ x)).trans (hμ _ (Or.inr rfl) (θ x) unit).symm)).trans hv
    have hv' : v ∈ (ρ.cohomologyGrading P γ).part (A ⊗ 𝟙_ _) e :=
      Int.add_zero e ▸ hdegU e 0 x hx unit hunit₀ v hφ
    have h : e₁ v ∈ (ρ.cohomologyGrading P γ).part A e :=
      (ρ.cohomologyGrading P γ).map_mem (ρ_ A).hom hv'
    rwa [← hmap, LinearEquiv.apply_symm_apply] at h
  obtain ⟨S, φ, hres, hgen, -, hread⟩ := hS D hD
  obtain ⟨v, hφ, hv⟩ := key D hD S φ hres hgen x y
  rw [hv] at hmem ⊢
  exact hread i j x hx y hy v hφ hmem

omit [∀ Q, EnoughInjectives (M Q)] in
include hG hγ in
set_option maxHeartbeats 1600000 in
-- the classes of the windows are compared with cohomology
/-- **Products of weights restrict to zero on the other closures**, from transports at some late
levels and their readings. -/
theorem restrictsWeights_of_readings (hunit : Function.Bijective fun r : k => r • unit)
    (hunit₀ : unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) 0)
    (hcancel : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun x => W.box k A (𝟙_ _) 0 b c x (bottom (𝟙_ _) b unit))
    (hdata : ∀ lift : ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k] W.cl k A b c,
      (∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
        W.pair k A (𝟙_ _) 0 b c (bottom (A ⊗ 𝟙_ _) c (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
          W.box k A (𝟙_ _) 0 b c (lift A b c x) (bottom (𝟙_ _) b unit)) →
      ∀ A B : ρ.SatakeCategory P,
      (∃ r, ∀ e, (ρ.cohomologyGrading P γ).part A e ≠ ⊥ → Even (e - r)) →
      (∃ r, ∀ e, (ρ.cohomologyGrading P γ).part B e ≠ ⊥ → Even (e - r)) →
      ∀ n, ∃ b c, n ≤ b ∧ b + n ≤ c ∧
      ∃ T : FactorTransport.{u, w} k ((ρ.cohomology P γ).obj A) (W.cl k A b c),
        ∀ D, (D = B ∨ D = 𝟙_ (ρ.SatakeCategory P)) →
          ∃ (S : PairTransport T (W.bottomBox k bottom A D b c)
              (W.pair k A D 0 b c ∘ₗ bottom (A ⊗ D) c))
            (φ : (ρ.cohomology P γ).obj (A ⊗ D) →
              (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj D),
            (∀ v, S.res₀ (S.family v) = W.pair k A D 0 b c (bottom (A ⊗ D) c v)) ∧
            (∀ v, S.res₁ (S.family v) = S.box₁ (T.source.rTensor _ (φ v))) ∧
            (∀ (e e' : ℤ), ∀ x ∈ (ρ.cohomologyGrading P γ).part A e,
              ∀ y ∈ (ρ.cohomologyGrading P γ).part D e', ∀ v, φ v = x ⊗ₜ y →
              v ∈ (ρ.cohomologyGrading P γ).part (A ⊗ D) (e + e')) ∧
            ∀ (i j : X →+ ℤ), ∀ x ∈ ρ.closureWeightPart P γ A i,
              ∀ y ∈ ρ.closureWeightPart P γ D j, ∀ v, φ v = x ⊗ₜ y →
              v ∈ (ρ.cohomologyGrading P γ).part (A ⊗ D) ((i + j) P.twoRho) →
              v ∈ ρ.closureWeightPart P γ (A ⊗ D) (i + j)) :
    W.RestrictsWeights P ρ γ bottom unit := by
  intro lift hl μ _ hμ A B hA hB
  obtain ⟨n₁, h₁⟩ := hl A
  obtain ⟨n₂, h₂⟩ := hcancel A
  obtain ⟨n₃, h₃⟩ := hμ A B
  obtain ⟨n₄, h₄⟩ := hμ A (𝟙_ _)
  obtain ⟨b, c, hb, hc, T, hS⟩ := hdata lift hl A B hA hB (n₁ + n₂ + n₃ + n₄)
  obtain ⟨θ, hdeg, hθ⟩ := W.exists_twist_of_readings hG P ρ γ hγ bottom unit hunit hunit₀
    (lift A b c) (h₁ b c (by omega) (by omega)) (h₂ b c (by omega) (by omega)) μ
    (fun D hD => by
      rcases hD with rfl | rfl
      exacts [h₃ b c (by omega) (by omega), h₄ b c (by omega) (by omega)]) T hS
  exact ⟨θ, hdeg, fun D hD i j x hx y hy =>
    exists_restrictions_eq_zero hG P ρ γ hγ (A ⊗ D) _ _ (hθ D hD i j x hx y hy)⟩

end SatakePackage.LanglandsSatake.PairingWindows

end
