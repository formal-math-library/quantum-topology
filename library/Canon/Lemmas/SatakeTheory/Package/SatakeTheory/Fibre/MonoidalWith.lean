import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindowsDerivation
import Canon.Lemmas.LanglandsSatake.Fibre.SwapTwist
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.MonoidalPackage
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairingFamilies
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TripleInstance

/-!
# The monoidal structure on cohomology with its formula

The monoidal structure that convolution puts on cohomology is characterised by classes on windows.
Besides the adding of degrees and weights, the derivations and the exchange, it has every property
that holds for all monoidal structures with that formula.

## Main results

* `SatakeTheory.exists_monoidal_cohomology_with`: at windows given abstractly.
* `SatakeTheory.exists_monoidal_cohomology_of_families_with`: at windows given by families.
-/

noncomputable section

universe w v v' u u₁ u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake
  LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows

open CategoryTheory.FibreFunctor

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

section Windows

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
  (hdelta : IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)))

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N}
  [∀ Q R, IsIso (U.iota Q R)] [∀ {Q R S : V} (g : Q ⟶ R) (f : R ⟶ S) (h : Q ⟶ S) (e : g ≫ f = h)
      (K : M S), IsIso ((Φ.compMap g f h e).app K)]
  (W : PairingWindows U (ρ.SatakeCategory P))
  [∀ (A B D : ρ.SatakeCategory P) a b c e,
    IsIso (N.assocM (W.obj A c e) (W.obj B b c) (W.obj D a b))]
  [∀ a b c e, IsIso (N.assocV (W.space c e) (W.space b c) (W.space a b))]

variable (bottom : W.Bottom P ρ γ) (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))

variable
  -- the class of modules
  (good : ∀ Q : V, ObjectProperty (M Q))
  (hext : ∀ {Q R : V} {A : M Q} {B : M R}, good Q A → good R B →
    good ((E.tensor.obj Q).obj R) (((E.ext Q R).obj A).obj B))
  (hKb : ∀ {Q R : V} {A : M Q} {B : M R}, good Q A → good R B → ∀ n,
    Function.Bijective (ExtExternal.product (k := k) (E.ext Q R) A
      ((Φ.pull (U.terminal.from R)).obj U.O) B ((Φ.pull (U.terminal.from Q)).obj U.O) n))
  (hbound : ∀ {Q : V} {A : M Q}, good Q A → ∃ d, ∀ n, d ≤ n →
    Subsingleton (Ext.{w} ((Φ.pull (U.terminal.from Q)).obj U.O) A n))
  (hobj : ∀ A : ρ.SatakeCategory P, ∃ n, ∀ a b, a + n ≤ b → good (W.space a b) (W.obj A a b))
  (bottom_natural : ∀ {A B : ρ.SatakeCategory P} (f : A ⟶ B), ∃ n, ∀ b, n ≤ b → ∀ x,
    W.map k f 0 b (bottom A b x) = bottom B b (((ρ.cohomology P γ).map f).hom x))
  (bottom_bijective : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Bijective (bottom A b))
  (unit_bijective : Function.Bijective fun r : k => r • unit)
  (transport : W.HasPairTransports P ρ γ bottom)
  (left_normalised : W.IsLeftNormalised P ρ γ bottom unit)
  (hdegree : W.AddsDegrees P ρ γ bottom unit)
  -- the classes of the determinant lines
  (c : Fin ρ.count → ∀ a b n, Ext.{w} ((Φ.pull (U.terminal.from (W.space a b))).obj U.O)
    ((Φ.pull (U.terminal.from (W.space a b))).obj U.O) n)
  (hc : ∀ i a b, IsEven (c i a b))
  (c₁ c₂ : Fin ρ.count → ∀ a b c' n, Ext.{w}
    ((Φ.pull (U.terminal.from ((E.tensor.obj (W.space b c')).obj (W.space a b)))).obj U.O)
    ((Φ.pull (U.terminal.from ((E.tensor.obj (W.space b c')).obj (W.space a b)))).obj U.O) n)
  (hmult : ∀ i b c',
    gradedPre ((Φ.compMap (W.mult 0 b c') _ _ (U.terminal.hom_ext _ _)).app U.O)
        (gradedMap (Φ.pull (W.mult 0 b c')) (c i 0 c')) =
      gradedPost (c₁ i 0 b c' + c₂ i 0 b c')
        ((Φ.compMap (W.mult 0 b c') _ _ (U.terminal.hom_ext _ _)).app U.O))
  (hfst : ∀ i a b c', gradedPre (U.iota (W.space b c') (W.space a b))
      (E.extClasses (c i b c') (gradedOf (𝟙 _))) =
    gradedPost (c₁ i a b c') (U.iota (W.space b c') (W.space a b)))
  (hsnd : ∀ i a b c', gradedPre (U.iota (W.space b c') (W.space a b))
      (E.extClasses (gradedOf (𝟙 _)) (c i a b)) =
    gradedPost (c₂ i a b c') (U.iota (W.space b c') (W.space a b)))
  (hcup : ∀ i A, ∃ n, ∀ b, n ≤ b → ∀ x, bottom A b
    (((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)).app A).hom x) =
      gradedComp (c i 0 b) (bottom A b x))
  (hres : W.RestrictsWeights P ρ γ bottom unit)
  (hexchange : W.LiftsExchange P ρ γ bottom unit)
  -- one more property of the monoidal structures with the formula
  {Q : (ρ.cohomology P γ).Monoidal → Prop}
  (hQ : ∀ lift : ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k] W.cl k A b c,
    (∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      W.pair k A (𝟙_ _) 0 b c (bottom (A ⊗ 𝟙_ _) c (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
        W.box k A (𝟙_ _) 0 b c (lift A b c x) (bottom (𝟙_ _) b unit)) →
    (∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c)) →
    ∀ μ : (ρ.cohomology P γ).Monoidal, μ.toLaxMonoidal.ε.hom (1 : k) = unit →
      (∀ A B, ∃ n, ∀ b c', n ≤ b → b + n ≤ c' → ∀ x y,
        W.pair k A B 0 b c' (bottom (A ⊗ B) c' ((μ.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
          W.box k A B 0 b c' (lift A b c' x) (bottom B b y)) →
      Q μ)

include hG hγ hdelta hext hKb hbound hobj bottom_natural bottom_bijective unit_bijective transport
  left_normalised hdegree hc hmult hfst hsnd hcup hres hexchange hQ in
/-- **The monoidal structure on cohomology of convolution, with every property that follows from
its formula on the windows.** -/
theorem exists_monoidal_cohomology_with :
    ∃ μ : (ρ.cohomology P γ).Monoidal,
      (ρ.cohomologyGrading P γ).IsMonoidal ∧
      (∀ wt : (ρ.cohomology P γ).Grading (X →+ ℤ),
        (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
      (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
        (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
      (∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
        Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
          (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A) ∧
      Q μ := by
  have := additive_cohomology ρ P γ
  have := linear_cohomology ρ P γ
  have := finite_cohomology hG P ρ γ hγ
  have := faithful_cohomology hG P ρ γ hγ
  obtain ⟨lift, hl, hcancel, hcancelL, hbox, htriple⟩ := W.exists_lifts_and_cancellation good hext
    hobj bottom unit hKb hbound unit_bijective
    (fun A => (bottom_bijective A).imp fun _ h b hb => (h b hb).1)
    ((bottom_bijective _).imp fun _ h b hb => (h b hb).2) transport
  have decomposition := W.decomposition_of_transport bottom unit unit_bijective lift hl hcancel
    hbox transport
  have hinj : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c) := fun A B =>
    (decomposition A B).imp fun _ h b c hb hc => (h b c hb hc).1
  obtain ⟨μ, hε, hμ⟩ := W.exists_monoidal bottom bottom_natural unit unit_bijective lift hl
    (left_normalised lift hl) hcancel hcancelL decomposition htriple
  have hgrading := hdegree lift hl hcancel hinj μ hε hμ
  refine ⟨μ, hgrading, fun wt hwt => ?_, fun i => ?_, fun A B => ?_, hQ lift hl hinj μ hε hμ⟩
  · exact isMonoidal_of_twist_of_restrictions hG P ρ γ hγ hdelta hgrading (hres lift hl μ hε hμ)
      wt hwt
  · exact W.isMonoidalDerivation (F := ρ.cohomology P γ) bottom lift unit hl hcancel hinj μ hε hμ
      (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))
      (c i) (hc i) (c₁ i) (c₂ i) (hmult i) (hfst i) (hsnd i) (hcup i)
      (hε ▸ cohomologyCupMap_unit_eq_zero hG P ρ γ hγ hdelta hgrading i)
  · obtain ⟨_, _⟩ := exact_cohomology hG P ρ γ hγ
    have : Algebra.Smooth k H := hG.1
    have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
    obtain ⟨hnm, hne, hfp, _, _⟩ := abelian_axioms_satakeCategory ρ P
    let _ : Abelian (ρ.SatakeCategory P) :=
      { toIsNormalMonoCategory := hnm
        toIsNormalEpiCategory := hne
        has_finite_products := hfp }
    obtain ⟨θA, θB, θ₁, θ₁', hA, hB, hAB⟩ := hexchange lift hl μ hε hμ A B
    exact exists_swap_of_twisted_swaps (ρ.cohomology P γ) θA θB θ₁ θ₁' hA hB hAB

end Windows

section Families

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
  (hdelta : IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)))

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

variable (bottom : FamilyBottom P ρ γ U obj)
    (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))

variable
  -- the class of modules
  (good : ∀ Q : V, ObjectProperty (M Q))
  (hext : ∀ {Q R : V} {A : M Q} {B : M R}, good Q A → good R B →
    good ((E.tensor.obj Q).obj R) (((E.ext Q R).obj A).obj B))
  (hKb : ∀ {Q R : V} {A : M Q} {B : M R}, good Q A → good R B → ∀ n,
    Function.Bijective (ExtExternal.product (k := k) (E.ext Q R) A
      ((Φ.pull (U.terminal.from R)).obj U.O) B ((Φ.pull (U.terminal.from Q)).obj U.O) n))
  (hbound : ∀ {Q : V} {A : M Q}, good Q A → ∃ d, ∀ n, d ≤ n →
    Subsingleton (Ext.{w} ((Φ.pull (U.terminal.from Q)).obj U.O) A n))
  (hobj : ∀ A : ρ.SatakeCategory P, ∃ n, ∀ a b, a + n ≤ b → good (space a b) (obj A a b))
  (bottom_natural : ∀ {A B : ρ.SatakeCategory P} (f : A ⟶ B), ∃ n, ∀ b, n ≤ b → ∀ x,
    gradedPostLinear k _ (hom f 0 b) (bottom A b x) = bottom B b (((ρ.cohomology P γ).map f).hom x))
  (bottom_bijective : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Bijective (bottom A b))
  (unit_bijective : Function.Bijective fun r : k => r • unit)
  (transport : HasFamilyTransports P ρ γ h he hn ha bottom)
  (left_normalised : IsLeftNormalisedFamily P ρ γ h he hn ha bottom unit)
  (hdegree : FamilyAddsDegrees P ρ γ h he hn ha bottom unit)
  -- the classes of the determinant lines
  (c : Fin ρ.count → ∀ a b n, Ext.{w} ((Φ.pull (U.terminal.from (space a b))).obj U.O)
    ((Φ.pull (U.terminal.from (space a b))).obj U.O) n)
  (hc : ∀ i a b, IsEven (c i a b))
  (c₁ c₂ : Fin ρ.count → ∀ a b c' n, Ext.{w}
    ((Φ.pull (U.terminal.from ((E.tensor.obj (space b c')).obj (space a b)))).obj U.O)
    ((Φ.pull (U.terminal.from ((E.tensor.obj (space b c')).obj (space a b)))).obj U.O) n)
  (hmult : ∀ i b c',
    gradedPre ((Φ.compMap (mult 0 b c') _ _ (U.terminal.hom_ext _ _)).app U.O)
        (gradedMap (Φ.pull (mult 0 b c')) (c i 0 c')) =
      gradedPost (c₁ i 0 b c' + c₂ i 0 b c')
        ((Φ.compMap (mult 0 b c') _ _ (U.terminal.hom_ext _ _)).app U.O))
  (hfst : ∀ i a b c', gradedPre (U.iota (space b c') (space a b))
      (E.extClasses (c i b c') (gradedOf (𝟙 _))) =
    gradedPost (c₁ i a b c') (U.iota (space b c') (space a b)))
  (hsnd : ∀ i a b c', gradedPre (U.iota (space b c') (space a b))
      (E.extClasses (gradedOf (𝟙 _)) (c i a b)) =
    gradedPost (c₂ i a b c') (U.iota (space b c') (space a b)))
  (hcup : ∀ i A, ∃ n, ∀ b, n ≤ b → ∀ x, bottom A b
    (((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)).app A).hom x) =
      gradedComp (c i 0 b) (bottom A b x))
  (hres : FamilyRestrictsWeights P ρ γ h he hn ha bottom unit)
  (hexchange : FamilyLiftsExchange P ρ γ h he hn ha bottom unit)
  -- one more property of the monoidal structures with the formula
  {Q : (ρ.cohomology P γ).Monoidal → Prop}
  (hQ : ∀ lift : ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k]
      (ofFamilies U mult hom h psi he hn ha).cl k A b c,
    (∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      (ofFamilies U mult hom h psi he hn ha).pair k A (𝟙_ _) 0 b c
          (bottom (A ⊗ 𝟙_ _) c (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
        (ofFamilies U mult hom h psi he hn ha).box k A (𝟙_ _) 0 b c (lift A b c x)
          (bottom (𝟙_ _) b unit)) →
    (∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective
        ((ofFamilies U mult hom h psi he hn ha).pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c)) →
    ∀ μ : (ρ.cohomology P γ).Monoidal, μ.toLaxMonoidal.ε.hom (1 : k) = unit →
      (∀ A B, ∃ n, ∀ b c', n ≤ b → b + n ≤ c' → ∀ x y,
        (ofFamilies U mult hom h psi he hn ha).pair k A B 0 b c'
            (bottom (A ⊗ B) c' ((μ.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
          (ofFamilies U mult hom h psi he hn ha).box k A B 0 b c' (lift A b c' x) (bottom B b y)) →
      Q μ)

include hG hγ hdelta hext hKb hbound hobj bottom_natural bottom_bijective unit_bijective transport
  left_normalised hdegree hc hmult hfst hsnd hcup hres hexchange hQ in
/-- **The monoidal structure on cohomology of convolution from families, with every property that
follows from its formula.** -/
theorem exists_monoidal_cohomology_of_families_with :
    ∃ μ : (ρ.cohomology P γ).Monoidal,
      (ρ.cohomologyGrading P γ).IsMonoidal ∧
      (∀ wt : (ρ.cohomology P γ).Grading (X →+ ℤ),
        (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
      (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
        (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
      (∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
        Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
          (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A) ∧
      Q μ :=
  haveI : ∀ (A B D : ρ.SatakeCategory P) a b c e,
      IsIso (N.assocM ((ofFamilies U mult hom h psi he hn ha).obj A c e)
        ((ofFamilies U mult hom h psi he hn ha).obj B b c)
        ((ofFamilies U mult hom h psi he hn ha).obj D a b)) := fun A B D a b c e =>
    inferInstanceAs (IsIso (N.assocM (obj A c e) (obj B b c) (obj D a b)))
  haveI : ∀ a b c e, IsIso (N.assocV ((ofFamilies U mult hom h psi he hn ha).space c e)
      ((ofFamilies U mult hom h psi he hn ha).space b c)
      ((ofFamilies U mult hom h psi he hn ha).space a b)) := fun a b c e =>
    inferInstanceAs (IsIso (N.assocV (space c e) (space b c) (space a b)))
  exists_monoidal_cohomology_with hG P ρ γ hγ hdelta (ofFamilies U mult hom h psi he hn ha) bottom
    unit good hext hKb hbound hobj bottom_natural bottom_bijective unit_bijective transport
    left_normalised hdegree c hc c₁ c₂ hmult hfst hsnd hcup hres hexchange hQ

end Families

end SatakePackage.SatakeTheory

end
