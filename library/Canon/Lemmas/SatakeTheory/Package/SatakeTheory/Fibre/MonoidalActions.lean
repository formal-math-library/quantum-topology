import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.PairedGrassmannian
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.MonoidalWith
import Canon.Lemmas.SatakeTheory.PinningPart2.Commute.Windows

/-!
# The monoidal structure of convolution and the actions of classes on the affine Grassmannian

When the actions of the classes on the affine Grassmannian respect the classes of the determinant
lines on the windows, they commute, on the value at a product, with the cup on either factor.

## Main results

* `SatakeTheory.exists_monoidal_cohomology_of_families_actions`
-/

noncomputable section

universe w v v' u u₁ u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation LanglandsSatake LanglandsSatake.PairingWindows
  SatakePackage.LanglandsSatake.PairingWindows

open CategoryTheory.FibreFunctor

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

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
  (hrespects : ∀ (i : Fin ρ.count) (e : ℕ) (x : Paired.LevelClasses ρ e) η,
      Paired.IsActionOf ρ γ P x η →
    RespectsWindowClasses (k := k) (ofFamilies U mult hom h psi he hn ha) bottom (c₁ i) (c₂ i) η)

include hG hγ hdelta hext hKb hbound hobj bottom_natural bottom_bijective unit_bijective transport
  left_normalised hdegree hc hmult hfst hsnd hcup hres hexchange hrespects in
/-- **The monoidal structure of convolution, with the actions of classes commuting with the
factors of the cups.** -/
theorem exists_monoidal_cohomology_of_families_actions :
    ∃ _ : (ρ.cohomology P γ).Monoidal,
      (ρ.cohomologyGrading P γ).IsMonoidal ∧
      (∀ wt : (ρ.cohomology P γ).Grading (X →+ ℤ),
        (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
      (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
        (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
      (∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
        Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
          (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A) ∧
      ∀ (i : Fin ρ.count) (e : ℕ) (x : Paired.LevelClasses ρ e) η, Paired.IsActionOf ρ γ P x η →
        ∀ A B : ρ.SatakeCategory P,
          let F := ρ.cohomology P γ
          let e' := ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)
          let t := Functor.LaxMonoidal.μ F A B ≫ η.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B
          t ≫ (e'.app A ▷ F.obj B) = (e'.app A ▷ F.obj B) ≫ t ∧
            t ≫ (F.obj A ◁ e'.app B) = (F.obj A ◁ e'.app B) ≫ t := by
  obtain ⟨μ, h₁, h₂, h₃, h₄, h₅⟩ := exists_monoidal_cohomology_of_families_with hG P ρ γ hγ hdelta
    h he hn ha bottom unit good hext hKb hbound hobj bottom_natural bottom_bijective unit_bijective
    transport left_normalised hdegree c hc c₁ c₂ hmult hfst hsnd hcup hres hexchange
    (Q := fun μ => ∀ (i : Fin ρ.count) (e : ℕ) (x : Paired.LevelClasses ρ e) η,
        Paired.IsActionOf ρ γ P x η →
      (ρ.cohomology P γ).IsMonoidalDerivation
        (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)) →
      ∀ A B : ρ.SatakeCategory P,
        let F := ρ.cohomology P γ
        let e' := ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)
        let t := Functor.LaxMonoidal.μ F A B ≫ η.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B
        t ≫ (e'.app A ▷ F.obj B) = (e'.app A ▷ F.obj B) ≫ t ∧
          t ≫ (F.obj A ◁ e'.app B) = (F.obj A ◁ e'.app B) ≫ t)
    (fun lift _ hinj _μ _ hμ i e x η hη hder A B =>
      commute_tensor_factors_of_pairingWindows (ofFamilies U mult hom h psi he hn ha) bottom (c₁ i)
        (c₂ i) lift hinj hμ _ hder (c i) (hc i) (hmult i) (hsnd i) (hcup i) η
        (hrespects i e x η hη) A B)
  exact ⟨μ, h₁, h₂, h₃, h₄, fun i e x η hη => h₅ i e x η hη (h₃ i)⟩

end Families

end SatakePackage.SatakeTheory

end
