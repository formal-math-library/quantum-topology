import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphProductLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapPairLevels
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowKunnethSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowSystem
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.AddsWeights
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.Exchanges
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.FamilyReads

/-!
# Weights restrict in products when all pairs are read

On windows of families let all pairs with one first object be read along one transport of it.  If
the readings at late levels add weights and the Künneth formula holds, products of weights restrict
to zero on the other closures.  At the windows of graphs the readings of pairs are of this kind.

## Main results

* `SatakeTheory.HasFamilyReads.familyRestrictsWeights`
* `SatakeTheory.familyRestrictsWeights_of_pairReads`: at the windows of graphs.
-/

noncomputable section

universe w v v' u u₁ u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake
  LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows

open scoped Polynomial TensorProduct

open Polynomial (X C)

namespace SatakePackage.SatakeTheory

open SatakePackage

section Families

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

variable [MonoidalCategory (ρ.SatakeCategory P)]
  {unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P))}
  (hunit : Function.Bijective fun r : k => r • unit)
  (hunit₀ : unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) 0)

include hunit hunit₀ in
/-- The cohomology of the unit lies in degrees of one parity when it is spanned in degree zero. -/
theorem exists_even_of_unit :
    ∃ s, ∀ e, (ρ.cohomologyGrading P γ).part (𝟙_ (ρ.SatakeCategory P)) e ≠ ⊥ → Even (e - s) := by
  have htop : (ρ.cohomologyGrading P γ).part (𝟙_ (ρ.SatakeCategory P)) 0 = ⊤ :=
    eq_top_iff.2 fun x _ => (hunit.2 x).elim fun r hr => hr ▸ Submodule.smul_mem _ r hunit₀
  refine ⟨0, fun e he => ?_⟩
  obtain rfl : e = 0 := by
    by_contra hne
    exact he (disjoint_top.1
      (htop ▸ ((ρ.cohomologyGrading P γ).independent _).pairwiseDisjoint hne))
  exact ⟨0, rfl⟩

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N} {space : ℕ → ℕ → V} {mult : MultFamily E space}
  {obj : ρ.SatakeCategory P → ∀ a b, M (space a b)}
  {hom : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  {h : IsAssociativeMult N mult} {psi : PsiFamily mult obj} {he : IsEvenFamily psi}
  {hn : IsNaturalFamily hom psi} {ha : IsAssociativeFamily hom h psi}
  {bottom : FamilyBottom P ρ γ U obj}
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (hγ : ∀ n, IsFundamentalClass (γ n))

omit [∀ Q, EnoughInjectives (M Q)] in
include hG hγ hunit hunit₀ in
/-- **Weights restrict in products when all pairs are read** by readings that add weights, if the
Künneth formula holds. -/
theorem HasFamilyReads.familyRestrictsWeights
    {n : ρ.SatakeCategory P → ρ.SatakeCategory P → ℕ}
    {reads : ∀ A B : ρ.SatakeCategory P, ℕ → ℕ → k → ((ρ.cohomology P γ).obj (A ⊗ B) →
      (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B) → Prop}
    (H : HasFamilyReads (F := ρ.cohomology P γ) bottom h he hn ha n reads)
    (hadd : ∀ (A B : ρ.SatakeCategory P) (a l : ℕ) (r), HasSatakeLevel ρ P A l →
      HasSatakeLevel ρ P B a → HasSatakeLevel ρ P (A ⊗ B) (l + a) →
      (∃ r, ∀ e, (ρ.cohomologyGrading P γ).part A e ≠ ⊥ → Even (e - r)) →
      (∃ r, ∀ e, (ρ.cohomologyGrading P γ).part B e ≠ ⊥ → Even (e - r)) →
      reads A B a l 1 r → Function.Injective r → AddsWeights r)
    (hiota : ∀ Q R, IsIso (U.iota Q R)) {pt : V} {O : M pt} {good : ∀ Q : V, ObjectProperty (M Q)}
    (hpt : U.pt = pt) (hO : U.O ≍ O) (hK : KunnethBijective k E O good)
    (hobj : ∀ A : ρ.SatakeCategory P, ∃ n, ∀ a b, a + n ≤ b → good (space a b) (obj A a b))
    (hbottom : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Bijective (bottom A b)) :
    FamilyRestrictsWeights P ρ γ h he hn ha bottom unit := by
  subst hpt
  cases hO
  refine familyRestrictsWeights_of_readings h he hn ha bottom unit hG hγ hunit hunit₀ hiota good
    (hK _ _) hobj hbottom fun A B hA hB m => ?_
  let l := satakeLevel ρ P A + satakeLevel ρ P B + satakeLevel ρ P (𝟙_ _) +
    satakeLevel ρ P (A ⊗ B) + satakeLevel ρ P (A ⊗ 𝟙_ _) + n A B + n A (𝟙_ _) + m
  obtain ⟨T, hT⟩ := H.exists_transport A B l l 1 one_ne_zero (by omega) (by omega)
  refine ⟨l, l + l, by omega, by omega, T, fun D hD => ?_⟩
  have hl : satakeLevel ρ P A ≤ l ∧ satakeLevel ρ P D ≤ l ∧ satakeLevel ρ P (A ⊗ D) ≤ l + l ∧
      n A D ≤ l := by rcases hD with rfl | rfl <;> omega
  have hpar : ∃ s, ∀ e, (ρ.cohomologyGrading P γ).part D e ≠ ⊥ → Even (e - s) := by
    rcases hD with rfl | rfl
    exacts [hB, exists_even_of_unit hunit hunit₀]
  exact (hT D hl.2.2.2 hl.2.2.2).imp fun r hr => ⟨hr.1, hadd A D l l r
    ((hasSatakeLevel_satakeLevel ρ P A).mono hl.1) ((hasSatakeLevel_satakeLevel ρ P D).mono hl.2.1)
    ((hasSatakeLevel_satakeLevel ρ P (A ⊗ D)).mono hl.2.2.1) hA hpar hr.2
    hr.1.injective_and_finrank_le.1⟩

end Families

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_line smooth_latticeAmbient_baseOver smooth_prod
  smooth_coordinates smooth_graphAmbient_baseOver quasiCompact_graphAmbient_baseOver
  smooth_smoothVariety smooth_prodObj quasiCompact_prodObj HasFiniteBiproducts.of_hasFiniteProducts
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback smooth_prodVariety
  quasiCompact_prodVariety smooth_ambientPair smooth_baseOver preservesFiniteLimits_latticeSlice
  preservesFiniteColimits_latticeSlice additive_latticeSlice linear_latticeSlice
  preservesFiniteLimits_levelSlice preservesFiniteColimits_levelSlice additive_levelSlice
  linear_levelSlice

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) {ρ : MatrixRealisation k H}
  {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {hγ : ∀ n, IsFundamentalClass (γ n)} [MonoidalCategory (ρ.SatakeCategory P)]
  {psi : PsiFamily (space := windowSpace ρ) (systemMult ρ) (windowObj ρ P)}
  {he : IsEvenFamily psi} {hn : IsNaturalFamily (windowHom ρ P) psi}
  {ha : IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi}
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
  [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R']
  {Z : ∀ b, SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
  {κ₀ : ∀ b, Z b ⟶ (modulePullback (graphLattice ρ 0 b)).obj
    (structureModule (ρ.latticeAmbient b k))}
  [∀ b, IsIso (κ₀ b)] (eZ : ∀ b, structureModule (graphAmbient ρ 0 b) ≅ Z b)
  {γ₀ : ∀ b, Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X]))
    ((sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj (Z b)) 1}
  (hγ₀ : ∀ b, γ₀ b = (sliceClass (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).comp
    (Ext.mk₀ ((sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).map (eZ b).hom)) (add_zero 1))
  {unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P))}
  (hunit : Function.Bijective fun r : k => r • unit)
  (hunit₀ : unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) 0)

include hG hγ₀ hunit hunit₀ in
/-- **Weights restrict in products when all pairs are read.** -/
theorem familyRestrictsWeights_of_pairReads {n : ρ.SatakeCategory P → ρ.SatakeCategory P → ℕ}
    (hread : HasFamilyReads (F := ρ.cohomology P γ) (systemBottom P ρ γ hγ)
      (isAssociativeMult_systemMult ρ) he hn ha n
      fun A B a N t r => PairReads ρ γ hγ R' A B N a (N + a) t (κ₀ (N + a)) (γ₀ (N + a)) r) :
    FamilyRestrictsWeights P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
      (systemBottom P ρ γ hγ) unit :=
  hread.familyRestrictsWeights hunit hunit₀ hG hγ
    (fun A B a l r hA hB hAB hpA hpB hr hinj =>
      hr.addsWeights hG one_ne_zero (eZ _) (hγ₀ _) hA hB hAB hpA hpB hinj)
    isIso_systemPoints_iota (O := SmoothSpace.pointModule k) rfl HEq.rfl
    (@kunnethBijective_smoothExternalSystem k _ _ _ _ _ _)
    (by exact exists_quasicoherentModules_windowObj)
    (by exact fun A => exists_bijective_windowBottom ρ γ hγ _ hG A)

end SatakePackage.SatakeTheory

end
