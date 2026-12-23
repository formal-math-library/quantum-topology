import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SatakeRealisation
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.StepKappa
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.StepPointProducts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowKunnethSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowSystem
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.GraphFamilies
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.NormalisedRealisation

/-!
# The normalisation of the left unit at the windows of graphs

For a closure of the realisation of the Satake category along the windows of graphs whose step is
normalised, the left unit of the monoidal structure on cohomology is normalised.

## Main results

* `SatakeTheory.isLeftNormalisedFamily_graph`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake
  LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows

open CategoryTheory.Abelian (Ext)

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod
  LanglandsSatake.smooth_rationalPoint

section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The functions at the graph of the unit are quasi-coherent. -/
theorem quasicoherentModules_stepPointModule (c : ℕ) :
    quasicoherentModules (graphSpace ρ c (c + 1)) (stepPointModule ρ c) := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  let T : SmoothVariety k := ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))),
    LanglandsSatake.smooth_rationalPoint, inferInstanceAs (IsSeparated (Spec.map _)),
    inferInstanceAs (QuasiCompact (Spec.map _))⟩
  let i : T ⟶ graphVariety ρ c (c + 1) := ObjectProperty.homMk (stepBasePoint ρ c)
  have : IsClosedImmersion (jetEmbedding ρ c 1).left := isClosedImmersion_jetEmbedding ρ c 1
  have : IsClosedImmersion (jetUnitPoint (k := k) (H := H) c).left :=
    isClosedImmersion_jetUnitPoint c
  have : IsClosedImmersion (toSchemeHom i) :=
    inferInstanceAs (IsClosedImmersion ((jetUnitPoint c).left ≫ (jetEmbedding ρ c 1).left))
  exact ⟨quasiCompact_graphAmbient ρ c (c + 1), isSeparated_graphAmbient ρ c (c + 1),
    (isHolonomicDModule_pushforward i (isHolonomicDModule_structureModule
      (X := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))))).isQuasicoherent⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [_root_.Module.Free ℤ X] [_root_.Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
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
  [Mon : MonoidalCategory (ρ.SatakeCategory P)] {psi : PsiFamily (systemMult ρ) (windowObj ρ P)}
  (he : IsEvenFamily psi) (hn : IsNaturalFamily (windowHom ρ P) psi)
  (ha : IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi)

include hG in
set_option maxHeartbeats 1600000 in
-- the inputs are read in the spelling of the system
/-- **The normalisation of the left unit** at the windows of graphs. -/
theorem isLeftNormalisedFamily_graph
    (T : (satakeRealisation ρ P U.product one hone β step step_naturality).Closure)
    (hT : Mon = T.monoidalCategory)
    (hfam : AreFamiliesOfClosure (smoothAssociatorSystem k) (graphSpace ρ) (moduleWindowLift ρ P)
      (graphMult ρ)
      (codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
        fun b => jetsDimension k H (2 * b))
      (R := satakeRealisation ρ P U.product one hone β step step_naturality)
      (L' := fun {_ _} h => memberFunctor ρ P h) (fun h => satakeMemberIso ρ P h) T psi)
    (hstep : HasNormalisedStep (smoothAssociatorSystem k) (systemPoints k) (graphSpace ρ)
      (moduleWindowLift ρ P) (graphMult ρ)
      (codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
        fun b => jetsDimension k H (2 * b))
      (R := satakeRealisation ρ P U.product one hone β step step_naturality)
      (L' := fun {_ _} h => memberFunctor ρ P h) (fun h => satakeMemberIso ρ P h)
      (fun c => stepPointModule ρ c) (space := windowSpace ρ) (obj := windowObj ρ P)
      fun A b x => windowBottom ρ γ hγ (fun b => SmoothSpace.toPoint (windowSpace ρ 0 b)) A b x)
    (transport : HasFamilyTransports P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
      (systemBottom P ρ γ hγ))
    (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))
    (hunit : Function.Bijective fun r : k => r • unit) :
    IsLeftNormalisedFamily P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
      (systemBottom P ρ γ hγ) unit := by
  have h₁ : ∀ Q R, IsIso ((systemPoints k).iota Q R) := isIso_systemPoints_iota
  have h₂ : ∀ a b c e, IsIso ((smoothAssociatorSystem k).assocV (windowSpace ρ c e)
      (windowSpace ρ b c) (windowSpace ρ a b)) := fun _ _ _ _ => isIso_smoothAssocV _ _ _
  have h₃ : ∀ (A B D : ρ.SatakeCategory P) a b c e,
      IsIso ((smoothAssociatorSystem k).assocM (P := windowSpace ρ c e) (Q := windowSpace ρ b c)
        (R := windowSpace ρ a b) (windowObj ρ P A c e) (windowObj ρ P B b c)
        (windowObj ρ P D a b)) := fun _ _ _ _ _ _ _ => isIso_assocM _ _ _
  have h₄ : ∀ {Q R S : SmoothSpace k} (g : Q ⟶ R) (f : R ⟶ S) (h : Q ⟶ S) (e : g ≫ f = h)
      (K : S.Modules), IsIso (((smoothPullbackSystem k).compMap g f h e).app K) :=
    fun g f h e K =>
      ((transferPullbackCompareIso g.map f.map (congrArg SmoothSpace.Hom.map e)).app K).isIso_hom
  exact isLeftNormalisedFamily_of_hasNormalisedStep hG P ρ γ hγ (N := smoothAssociatorSystem k)
    (pts := systemPoints k) (O := graphSpace ρ) (μ := graphMult ρ) (L := moduleWindowLift ρ P)
    (L' := fun {_ _} h => memberFunctor ρ P h) (space := windowSpace ρ) rfl (mult := systemMult ρ)
    HEq.rfl (isAssociativeMult_systemMult ρ) (obj := windowObj ρ P) (hom := windowHom ρ P)
    (by intros; rfl) (by exact fun f => windowHom_heq ρ P f)
    (psi := psi) he @hn ha T hT (by exact hfam)
    (systemBottom P ρ γ hγ) unit quasicoherentModules
    (by exact fun hA hB => quasicoherentModules_ext hA hB) (by
      exact KunnethBijective.bijective_product (systemPoints k) rfl HEq.rfl
        kunnethBijective_smoothExternalSystem)
    (by exact exists_quasicoherentModules_windowObj)
    (by exact fun f => exists_windowBottom_natural ρ γ hγ _ f)
    (by exact fun A => (exists_bijective_windowBottom ρ γ hγ _ hG A).imp fun _ h b hb =>
      (h b hb).1)
    (by exact hunit) (by exact transport)
    (by exact fun c => quasicoherentModules_stepPointModule ρ c)
    (by exact fun c _ _ B B' => isIso_assocM _ B B') (by exact hstep)

end SatakePackage.SatakeTheory

end
