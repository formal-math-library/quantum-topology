import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TripleInstance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowsRestrictWeights
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.Readings

/-!
# Weights restrict in products from readings of pairs

On windows of families let, at some late levels, one transport of the first object of a pair have
readings of the pair and of the first object with the unit which add degrees, and weights where
they have the degree of their sum.  If the Künneth formula holds, the product with the bottom
class of the unit cancels, and products of weights restrict to zero on the other closures.

## Main definitions

* `SatakeTheory.AddsWeights`: the maps to products of classes that add degrees and weights.

## Main results

* `SatakeTheory.familyRestrictsWeights_of_readings`
-/

noncomputable section

universe w v v' u u₁ u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X] [_root_.Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

variable [MonoidalCategory (ρ.SatakeCategory P)]

/-- A map from the cohomology of a product to products of classes **adds weights** when the
elements going to a product of two degrees have their sum as degree, and those going to a product
of two weights have their sum as weight, provided they have its degree. -/
structure AddsWeights {A B : ρ.SatakeCategory P}
    (r : (ρ.cohomology P γ).obj (A ⊗ B) →
      (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B) : Prop where
  degree : ∀ (i j : ℤ), ∀ x ∈ (ρ.cohomologyGrading P γ).part A i,
    ∀ y ∈ (ρ.cohomologyGrading P γ).part B j, ∀ v, r v = x ⊗ₜ y →
    v ∈ (ρ.cohomologyGrading P γ).part (A ⊗ B) (i + j)
  weight : ∀ (i j : X →+ ℤ), ∀ x ∈ ρ.closureWeightPart P γ A i,
    ∀ y ∈ ρ.closureWeightPart P γ B j, ∀ v, r v = x ⊗ₜ y →
    v ∈ (ρ.cohomologyGrading P γ).part (A ⊗ B) ((i + j) P.twoRho) →
    v ∈ ρ.closureWeightPart P γ (A ⊗ B) (i + j)

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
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
  (bottom : FamilyBottom P ρ γ U obj) (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))

omit [∀ Q, EnoughInjectives (M Q)] [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)] in
/-- **The product with the bottom class of the unit cancels** where the Künneth formula holds. -/
theorem exists_injective_familyBox_unit (hunit : Function.Bijective fun r : k => r • unit)
    (hiota : ∀ Q R, IsIso (U.iota Q R)) (good : ∀ Q : V, ObjectProperty (M Q))
    (hKb : ∀ {Q R : V} {A : M Q} {B : M R}, good Q A → good R B → ∀ n,
      Function.Bijective (ExtExternal.product (k := k) (E.ext Q R) A
        ((Φ.pull (U.terminal.from R)).obj U.O) B ((Φ.pull (U.terminal.from Q)).obj U.O) n))
    (hobj : ∀ A : ρ.SatakeCategory P, ∃ n, ∀ a b, a + n ≤ b → good (space a b) (obj A a b))
    (hbottom : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Bijective (bottom A b)) (A : ρ.SatakeCategory P) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun x => (ofFamilies U mult hom h psi he hn ha).box k A (𝟙_ _) 0 b c x
        (bottom (𝟙_ _) b unit) := by
  refine (ofFamilies U mult hom h psi he hn ha).cancel_box_of_kunneth good
    (fun hA hB n => (hKb hA hB n).1) hobj bottom unit ?_ A
  obtain ⟨n, h⟩ := hbottom (𝟙_ _)
  exact ⟨n, fun b hb h0 => one_ne_zero (hunit.1 (a₁ := (1 : k)) (a₂ := 0) ((h b hb).1
    (((congrArg _ (one_smul k unit)).trans h0).trans
      ((congrArg _ (zero_smul k unit)).trans (map_zero _)).symm)))⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (hγ : ∀ n, IsFundamentalClass (γ n))

omit [∀ Q, EnoughInjectives (M Q)] in
include hG hγ in
/-- **Products of weights restrict to zero on the other closures** where the Künneth formula
holds, from readings of the pairs at some late levels that add weights. -/
theorem familyRestrictsWeights_of_readings (hunit : Function.Bijective fun r : k => r • unit)
    (hunit₀ : unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) 0)
    (hiota : ∀ Q R, IsIso (U.iota Q R)) (good : ∀ Q : V, ObjectProperty (M Q))
    (hKb : ∀ {Q R : V} {A : M Q} {B : M R}, good Q A → good R B → ∀ n,
      Function.Bijective (ExtExternal.product (k := k) (E.ext Q R) A
        ((Φ.pull (U.terminal.from R)).obj U.O) B ((Φ.pull (U.terminal.from Q)).obj U.O) n))
    (hobj : ∀ A : ρ.SatakeCategory P, ∃ n, ∀ a b, a + n ≤ b → good (space a b) (obj A a b))
    (hbottom : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Bijective (bottom A b))
    (hdata : ∀ A B : ρ.SatakeCategory P,
      (∃ r, ∀ e, (ρ.cohomologyGrading P γ).part A e ≠ ⊥ → Even (e - r)) →
      (∃ r, ∀ e, (ρ.cohomologyGrading P γ).part B e ≠ ⊥ → Even (e - r)) →
      ∀ n, ∃ b c, n ≤ b ∧ b + n ≤ c ∧
      ∃ T : FactorTransport.{u, w} k ((ρ.cohomology P γ).obj A)
          (∀ n, Ext.{w} ((Φ.pull (U.terminal.from (space b c))).obj U.O) (obj A b c) n),
        ∀ D, (D = B ∨ D = 𝟙_ (ρ.SatakeCategory P)) →
          ∃ r, IsPairReading (F := ρ.cohomology P γ) bottom h he hn ha (B := D) T r ∧
            AddsWeights r) :
    FamilyRestrictsWeights P ρ γ h he hn ha bottom unit :=
  restrictsWeights_of_readings hG P ρ γ hγ (ofFamilies U mult hom h psi he hn ha) bottom
    unit hunit hunit₀
    (exists_injective_familyBox_unit h he hn ha bottom unit hunit hiota good hKb hobj hbottom)
    fun _ _ A B hA hB n => (hdata A B hA hB n).imp fun _ h => h.imp fun _ h =>
      ⟨h.1, h.2.1, h.2.2.imp fun _ hT D hD => (hT D hD).elim fun r h => h.1.elim fun S hS =>
        ⟨S, r, hS.1, hS.2, h.2.degree, h.2.weight⟩⟩

end SatakePackage.SatakeTheory

end
