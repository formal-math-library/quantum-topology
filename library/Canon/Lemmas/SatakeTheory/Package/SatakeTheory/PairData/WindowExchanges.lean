import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphProductLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapPairLevels
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowKunnethSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowSystem
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Exchange.PairReads
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.Exchanges
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.FamilyReads
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.Transports

/-!
# Transports and the exchange when all pairs are read

On windows of families let all pairs with one first object be read along one transport of it.  Then
the pairs have transports, and if morphisms exchange the readings of a pair at a point with those of
its opposite at the opposite point, the exchange of the factors lifts.  At the windows of graphs the
readings of pairs are exchanged so.

## Main results

* `SatakeTheory.HasFamilyReads.hasFamilyTransports`
* `SatakeTheory.HasFamilyReads.familyLiftsExchange`
* `SatakeTheory.familyLiftsExchange_of_pairReads`: at the windows of graphs.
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

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N} {space : ℕ → ℕ → V} {mult : MultFamily E space}
  {obj : ρ.SatakeCategory P → ∀ a b, M (space a b)}
  {hom : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  {h : IsAssociativeMult N mult} {psi : PsiFamily mult obj} {he : IsEvenFamily psi}
  {hn : IsNaturalFamily hom psi} {ha : IsAssociativeFamily hom h psi}
  {bottom : FamilyBottom P ρ γ U obj} {n : ρ.SatakeCategory P → ρ.SatakeCategory P → ℕ}
  {reads : ∀ A B : ρ.SatakeCategory P, ℕ → ℕ → k → ((ρ.cohomology P γ).obj (A ⊗ B) →
    (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B) → Prop}

/-- **Transports of pairs when all pairs are read.** -/
theorem HasFamilyReads.hasFamilyTransports
    (H : HasFamilyReads (F := ρ.cohomology P γ) bottom h he hn ha n reads) :
    HasFamilyTransports P ρ γ h he hn ha bottom := by
  refine hasFamilyTransports_of_readings P ρ γ h he hn ha bottom fun A B =>
    ⟨n A B + n A (𝟙_ _), fun b c hb hc => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l, c = l + b := ⟨c - b, by omega⟩
  refine (H.exists_transport A B b l 1 one_ne_zero (by omega) (by omega)).imp fun T hT => ⟨?_, ?_⟩
  · exact (hT B (by omega) (by omega)).imp fun _ h => h.1
  · exact (hT _ (by omega) (by omega)).imp fun _ h => h.1

/-- **The exchange lifts when all pairs are read** by readings which morphisms exchange, if the
Künneth formula holds. -/
theorem HasFamilyReads.familyLiftsExchange [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) (hγ : ∀ n, IsFundamentalClass (γ n))
    [∀ Q R, IsIso (U.iota Q R)]
    {unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P))}
    (hunit : Function.Bijective fun r : k => r • unit)
    (hr : HasFamilyReads (F := ρ.cohomology P γ) bottom h he hn ha n reads)
    (hswap : ∀ (A B : ρ.SatakeCategory P) (a l : ℕ) (t : k), t ≠ 0 → HasSatakeLevel ρ P A l →
      HasSatakeLevel ρ P B a → HasSatakeLevel ρ P (A ⊗ B) (l + a) →
      HasSatakeLevel ρ P (B ⊗ A) (l + a) → ∀ r r', reads A B a l t r → reads B A l a (-t) r' →
        (Function.Injective r ∧
          _root_.Module.finrank k ((ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B) ≤
            _root_.Module.finrank k ((ρ.cohomology P γ).obj (A ⊗ B))) →
        (Function.Injective r' ∧
          _root_.Module.finrank k ((ρ.cohomology P γ).obj B ⊗[k] (ρ.cohomology P γ).obj A) ≤
            _root_.Module.finrank k ((ρ.cohomology P γ).obj (B ⊗ A))) →
        ∃ f : A ⊗ B ⟶ B ⊗ A, ∀ x, r' (((ρ.cohomology P γ).map f).hom x) =
          TensorProduct.comm k _ _ (r x))
    {pt : V} {O : M pt} {good : ∀ Q : V, ObjectProperty (M Q)} (hpt : U.pt = pt) (hO : U.O ≍ O)
    (hK : KunnethBijective k E O good)
    (hobj : ∀ A : ρ.SatakeCategory P, ∃ n, ∀ a b, a + n ≤ b → good (space a b) (obj A a b))
    (hbottom : ∃ n, ∀ b, n ≤ b → Function.Bijective (bottom (𝟙_ _) b)) :
    FamilyLiftsExchange P ρ γ h he hn ha bottom unit := by
  subst hpt
  cases hO
  have H := hr.mono (n' := fun A B => n A B + satakeLevel ρ P A + satakeLevel ρ P B +
    satakeLevel ρ P (A ⊗ B) + satakeLevel ρ P (B ⊗ A)) fun A B => by omega
  refine familyLiftsExchange_of_readings hG P ρ γ hγ h he hn ha bottom unit good (hK _ _) hobj
    hbottom hunit _ reads (fun A B₀ a N t => H.exists_transport A B₀ a N t)
    fun A B a N t ht ha' hN _ _ r r' hr hr' hi hi' => ?_
  exact hswap A B a N t ht ((hasSatakeLevel_satakeLevel ρ P A).mono (by omega))
    ((hasSatakeLevel_satakeLevel ρ P B).mono (by omega))
    ((hasSatakeLevel_satakeLevel ρ P (A ⊗ B)).mono (by omega))
    ((hasSatakeLevel_satakeLevel ρ P (B ⊗ A)).mono (by omega)) r r' hr hr' hi hi'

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

include hG hγ₀ in
/-- **Some morphism exchanges the readings of a pair and its opposite** at opposite points. -/
theorem exists_exchange_of_pairReads_levels (A B : ρ.SatakeCategory P) (a l : ℕ) (t : k)
    (ht : t ≠ 0) (hA : HasSatakeLevel ρ P A l) (hB : HasSatakeLevel ρ P B a)
    (hAB : HasSatakeLevel ρ P (A ⊗ B) (l + a)) (hBA : HasSatakeLevel ρ P (B ⊗ A) (l + a))
    (r : (ρ.cohomology P γ).obj (A ⊗ B) → (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B)
    (r' : (ρ.cohomology P γ).obj (B ⊗ A) → (ρ.cohomology P γ).obj B ⊗[k] (ρ.cohomology P γ).obj A)
    (h : PairReads ρ γ hγ R' A B l a (l + a) t (κ₀ (l + a)) (γ₀ (l + a)) r)
    (h' : PairReads ρ γ hγ R' B A a l (a + l) (-t) (κ₀ (a + l)) (γ₀ (a + l)) r')
    (hr : Function.Injective r ∧
      _root_.Module.finrank k ((ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B) ≤
        _root_.Module.finrank k ((ρ.cohomology P γ).obj (A ⊗ B)))
    (hr' : Function.Injective r' ∧
      _root_.Module.finrank k ((ρ.cohomology P γ).obj B ⊗[k] (ρ.cohomology P γ).obj A) ≤
        _root_.Module.finrank k ((ρ.cohomology P γ).obj (B ⊗ A))) :
    ∃ f : A ⊗ B ⟶ B ⊗ A, ∀ x, r' (((ρ.cohomology P γ).map f).hom x) =
      TensorProduct.comm k _ _ (r x) := by
  have h'' : PairReads ρ γ hγ R' B A a l (l + a) (-t) (κ₀ (l + a)) (γ₀ (l + a)) r' :=
    Eq.mp (congrArg (fun b => PairReads ρ γ hγ R' B A a l b (-t) (κ₀ b) (γ₀ b) r')
      (Nat.add_comm a l)) h'
  have hM := (hAB.2 (l + a) le_rfl).1
  have hM' := (hBA.2 (l + a) le_rfl).1
  exact exists_exchange_of_pairReads hG ρ γ hγ (κ₀ (l + a)) hA hB hAB.1 hBA.1
    (supportedModules_of_isSatakeModule ρ hM) (supportedModules_of_isSatakeModule ρ hM')
    (isHolonomicDModule_graphLift ρ hM.1) (isHolonomicDModule_graphLift ρ hM'.1) ht (eZ (l + a))
    (hγ₀ (l + a)) h h'' hr hr'

include hG hγ₀ hunit in
/-- **The exchange lifts when all pairs are read.** -/
theorem familyLiftsExchange_of_pairReads {n : ρ.SatakeCategory P → ρ.SatakeCategory P → ℕ}
    (hread : HasFamilyReads (F := ρ.cohomology P γ) (systemBottom P ρ γ hγ)
      (isAssociativeMult_systemMult ρ) he hn ha n
      fun A B a N t r => PairReads ρ γ hγ R' A B N a (N + a) t (κ₀ (N + a)) (γ₀ (N + a)) r) :
    FamilyLiftsExchange P ρ γ (isAssociativeMult_systemMult ρ) he hn ha
      (systemBottom P ρ γ hγ) unit :=
  have hi : ∀ Q R, IsIso ((systemPoints k).iota Q R) := isIso_systemPoints_iota
  hread.familyLiftsExchange hG hγ hunit
    (fun A B a l t ht hA hB hAB hBA r r' h h' hr hr' =>
      exists_exchange_of_pairReads_levels hG eZ hγ₀ A B a l t ht hA hB hAB hBA r r' h h' hr hr')
    (O := SmoothSpace.pointModule k) rfl HEq.rfl
    (@kunnethBijective_smoothExternalSystem k _ _ _ _ _ _)
    (by exact exists_quasicoherentModules_windowObj)
    (by exact exists_bijective_windowBottom ρ γ hγ _ hG (𝟙_ _))

end SatakePackage.SatakeTheory

end
