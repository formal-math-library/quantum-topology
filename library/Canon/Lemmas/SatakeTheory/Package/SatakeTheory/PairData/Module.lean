import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProductFactorFibre
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProductFamilyModule
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SatakeGenericFibre

/-!
# The module of the family of a pair with its fibres at two points

The module of the family of pairs of two objects of the Satake category on the lattices times the
line, with what the transports read of it: the comparison of its cut at the origin with the slice
of the window of the product, its classes along the multiplication, and at a point apart the
comparison of its cut with the direct image by the sum of lattices and the Künneth equivalence
with the cohomology of the two objects, all on the products over the field.  The facts on products
of varieties are moved there along equalities of spaces, so that no class is compared by unfolding.

## Main results

* `SatakeTheory.exists_pairModule`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian MonoidalCategory DerivedGeometry
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation HopfAlgebra LanglandsSatake SatakePackage.LanglandsSatake

open scoped Polynomial TensorProduct

open Polynomial (X C monic_X_pow natDegree_X_pow)

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.SatakeTheory

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian
  zariskiTopologyPoints smooth_line smooth_baseOver smooth_prod smooth_smoothVariety
  smooth_latticeAmbient isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_baseOver
  smooth_latticeAmbient_baseOver HasFiniteBiproducts.of_hasFiniteProducts
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

section Values

universe v₁ v₂ u₁ u₂

/-- Values of equal functors at equal objects are equal, for two spellings of the categories. -/
private theorem obj_heq {C C' : Type u₁} {D D' : Type u₂} {iC : Category.{v₁} C}
    {iC' : Category.{v₁} C'} {iD : Category.{v₂} D} {iD' : Category.{v₂} D'} {F : C ⥤ D}
    {F' : C' ⥤ D'} {M : C} {M' : C'} (hC : C = C') (hD : D = D') (hiC : iC ≍ iC') (hiD : iD ≍ iD')
    (hF : F ≍ F') (hM : M ≍ M') : F.obj M ≍ F'.obj M' := by
  subst hC hD
  cases hiC
  cases hiD
  cases hF
  cases hM
  rfl

end Values

section Spelling

variable {k : Type u} [Field k] [CharZero k] {Z T Z₀ T₀ : Over (Spec (CommRingCat.of k))}
  {s : Γ(Z.left, ⊤)} {s' : Γ(T.left, ⊤)}
  {L : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {L' : SheafOfModules.{u} (differentialOperatorSheaf T)}

/-- Bijectivity of following by a cut passes to an equal space. -/
private theorem bijective_comp_cut_of_eq [Smooth Z.hom] [Smooth T.hom] {m : ℕ}
    (H : Function.Bijective fun x : Ext.{u} (structureModule Z) L m => x.comp (cut s L) rfl)
    (h : Z = T) (hs : s ≍ s') (hL : L ≍ L') :
    Function.Bijective fun x : Ext.{u} (structureModule T) L' m => x.comp (cut s' L') rfl := by
  subst h
  cases hs
  cases hL
  exact H

/-- Injectivity of a module into its localisation passes to an equal space. -/
private theorem mono_localisationUnit_of_eq {_ : Smooth Z.hom} {_ : Smooth T.hom}
    (H : Mono ((localisationUnit s).app L)) (h : Z = T) (hs : s ≍ s') (hL : L ≍ L') :
    Mono ((localisationUnit s').app L') := by
  subst h
  cases hs
  cases hL
  exact H

/-- A family of classes by codimension moving those of the functions injectively passes to equal
spaces. -/
private theorem exists_moved_of_eq [Smooth Z.hom] [Smooth T.hom] {δ : ℕ} {f : Z₀ ⟶ Z} {f' : T₀ ⟶ T}
    [Smooth f.left] [Smooth f'.left]
    {K : SheafOfModules.{u} (differentialOperatorSheaf Z₀)}
    {K' : SheafOfModules.{u} (differentialOperatorSheaf T₀)}
    (H : ∃ Ψ ∈ codimensionClasses f δ L K, ∀ O : SheafOfModules.{u} (differentialOperatorSheaf Z),
      (O ≅ structureModule _) → Function.Injective fun x : ∀ m, Ext.{u} O L m =>
        gradedComp (gradedMap (modulePullback f) x) Ψ)
    (h : Z = T) (h₀ : Z₀ = T₀) (hff : f ≍ f') (hL : L ≍ L') (hK : K ≍ K') :
    ∃ Ψ ∈ codimensionClasses f' δ L' K',
      Function.Injective fun x : ∀ m, Ext.{u} (structureModule T) L' m =>
        gradedComp (gradedMap (modulePullback f') x) Ψ := by
  subst h h₀
  cases hff
  cases hL
  cases hK
  exact H.imp fun _ hΨ => ⟨hΨ.1, hΨ.2 _ (Iso.refl _)⟩

omit [CharZero k] in
/-- A comparison of a restriction to an open passes to equal spaces. -/
private theorem nonempty_restrict_iso_of_eq {j : Z₀ ⟶ Z} {j' : T₀ ⟶ T}
    [IsOpenImmersion j.left] [IsOpenImmersion j'.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z₀)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf T₀)}
    (e : (restrictDModules j).obj L ≅ M) (h : Z = T) (h₀ : Z₀ = T₀) (hjj : j ≍ j') (hL : L ≍ L')
    (hM : M ≍ M') : Nonempty ((restrictDModules j').obj L' ≅ M') := by
  subst h h₀
  cases hjj
  cases hL
  cases hM
  exact ⟨e⟩

end Spelling

section Origin

variable {k : Type u} [Field k] [CharZero k]

/-- A module on a variety times the line whose fibre at the origin is a module in degree one
injects into its localisation at the parameter. -/
private theorem mono_localisationUnit_origin [IsAlgClosed k]
    [∀ S : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf S))]
    {Q : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs Q) (A : SmoothVariety k)
    {s : Γ((prodVariety A (parameterVariety k k[X])).obj.left, ⊤)}
    (hs : s = parameterFunction A.obj (X : k[X]))
    {L : SheafOfModules.{u}
      (differentialOperatorSheaf (prodVariety A (parameterVariety k k[X])).obj)}
    (hol : IsHolonomicDModule L) {N : SheafOfModules.{u} (differentialOperatorSheaf A.obj)}
    (e : (shriekPullback (originSlice A).hom).obj ((singleFunctor _ 0).obj L) ≅
      (singleFunctor _ (1 : ℤ)).obj N) : Mono ((localisationUnit s).app L) :=
  have : IsClosedImmersion (toSchemeHom (originSlice A)) :=
    isClosedImmersion_rationalSlice (Polynomial.aeval (0 : k)) _
  mono_localisationUnit_of_shriekPullback I (originSlice A) s
    (by subst hs; exact preimage_rationalSlice_basicOpen _ (by simp) _)
    (by
      subst hs
      exact exists_comp_rationalSlice_eq _ (fun φ' h => Polynomial.algHom_ext (by simpa using h)) A)
    hol e

end Origin

section Kunneth

variable {k : Type u} [Field k] [CharZero k] {Y Y' S : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom] [Smooth Y'.hom] [Smooth S.hom] (h : Y = Y') {σ : S ⟶ Y} {σ' : S ⟶ Y'}
  (hσ : σ ≍ σ') [PreservesFiniteLimits (pushforwardDModule σ)]
  [PreservesFiniteColimits (pushforwardDModule σ)] [PreservesFiniteLimits (pushforwardDModule σ')]
  [PreservesFiniteColimits (pushforwardDModule σ')]
  {M : SheafOfModules.{u} (differentialOperatorSheaf S)}

include h hσ in
/-- A Künneth equivalence read along a map passes to an equal target. -/
private theorem exists_kunneth_of_eq {V : Sort*} {H₁ H₂ T : Type*} [AddCommGroup T] [Module k T]
    (tm : H₁ → H₂ → T) (F : V → H₁ → H₂ → ∀ l, Ext.{u} (structureModule S) M l)
    (H : ∃ v : V, ∃ G : ∀ m, Ext.{u} (structureModule Y)
        ((pushforwardDModule σ).obj (structureModule S)) m,
      (∀ M, Function.Bijective fun x : ∀ l, Ext.{u} (structureModule S) M l =>
        gradedComp G (gradedMap (pushforwardDModule σ) x)) ∧
      (∀ m : ℕ, gradedPost G ((pushforwardDModule σ).map (dimensionProjection S m)) ∈
        degreeClasses (-(m : ℤ)) (structureModule Y)
          ((pushforwardDModule σ).obj (structureModule S))) ∧
      ∃ κ : T ≃ₗ[k] ∀ n, Ext.{u} (structureModule Y) ((pushforwardDModule σ).obj M) n,
        ∀ x y, κ (tm x y) = gradedComp G (gradedMap (pushforwardDModule σ) (F v x y))) :
    ∃ v : V, ∃ G : ∀ m, Ext.{u} (structureModule Y')
        ((pushforwardDModule σ').obj (structureModule S)) m,
      (∀ M, Function.Bijective fun x : ∀ l, Ext.{u} (structureModule S) M l =>
        gradedComp G (gradedMap (pushforwardDModule σ') x)) ∧
      (∀ m : ℕ, gradedPost G ((pushforwardDModule σ').map (dimensionProjection S m)) ∈
        degreeClasses (-(m : ℤ)) (structureModule Y')
          ((pushforwardDModule σ').obj (structureModule S))) ∧
      ∃ κ : T ≃ₗ[k] ∀ n, Ext.{u} (structureModule Y') ((pushforwardDModule σ').obj M) n,
        ∀ x y, κ (tm x y) = gradedComp G (gradedMap (pushforwardDModule σ') (F v x y)) := by
  subst h
  cases hσ
  exact H

end Kunneth

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P)]
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
  {N a : ℕ} [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
  [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R'] [Nontrivial R']
  (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X)) {r q : R'[X]}
  (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q)
  [IsOpenImmersion (parameterChange (IsScalarTower.toAlgHom k k[X] R')
    (ρ.latticeAmbient (N + a) k)).left]
  (σ₀ : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ ρ.latticeAmbient (N + a) k)
  [IsClosedImmersion σ₀.left] [PreservesFiniteLimits (pushforwardDModule σ₀)]
  [PreservesFiniteColimits (pushforwardDModule σ₀)]
  [Smooth (familyMult ρ a (N + a) (X : k[X])).left]
  (φ : R' →ₐ[k] k) {t : k} (hφ : φ (IsScalarTower.toAlgHom k k[X] R' X) = t)
  (hσ₀ : rationalSlice φ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
    lineSum ρ N a hs hq ≫ prod.fst = σ₀)
  {A B : ρ.SatakeCategory P} (hA : HasSatakeLevel ρ P A N) (hB : HasSatakeLevel ρ P B a)
  (huniv : IsUniversalFromZero ψ A B a (N + a))

set_option maxHeartbeats 1600000 in
-- the conclusion is a large conjunction to elaborate
include hG hγ hs hq hφ hσ₀ hA hB huniv in
/-- **The module of the family of a pair**: its fibre at the origin is the window of the product,
its classes along the multiplication move those of the functions injectively, and at `t` its fibre
is the direct image by the sum of lattices with its Künneth equivalence. -/
theorem exists_pairModule :
    ∃ L : SheafOfModules.{u}
        (differentialOperatorSheaf (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])),
      IsHolonomicDModule L ∧
      (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (f : Q ⟶ L), Mono f →
        isQuasicoherentDModule _ Q →
          IsZero (Q.over (puncture (ambientVariety ρ (N + a)) (X : k[X]))) → IsZero Q) ∧
      (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (p : L ⟶ Q), Epi p →
        isQuasicoherentDModule _ Q →
          IsZero (Q.over (puncture (ambientVariety ρ (N + a)) (X : k[X]))) → IsZero Q) ∧
      Nonempty ((restrictDModules (parameterChange (IsScalarTower.toAlgHom k k[X] R')
          (ρ.latticeAmbient (N + a) k))).obj L ≅
        (pushforwardDModule (lineSum ρ N a hs hq)).obj
          ((modulePullback (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯
            baseOver k R' ⟶ _)).obj
            (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
              (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a)))) ∧
      Nonempty ((cutTarget (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))).obj L ≅
        (sliceImage ((prod.fst : ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X] ⟶ _) ≫
          inverseLattice ρ (N + a)) (parameterFunction (ρ.latticeAmbient (N + a) k)
            (X : k[X]))).obj (windowObj ρ P (A ⊗ B) 0 (N + a))) ∧
      Mono ((localisationUnit
        (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))).app L) ∧
      (∀ n, Function.Bijective fun x : Ext.{u}
          (structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])) L n =>
        x.comp (cut (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X])) L) rfl) ∧
      (∃ Ψ ∈ codimensionClasses
            (X := (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)
            (Y := ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X]) (familyMult ρ a (N + a) (X : k[X]))
          (jetsDimension k H (2 * a)) L
          (((externalProduct (graphAmbient ρ a (N + a) ⨯ baseOver k k[X])
            (graphAmbient ρ 0 a)).obj
              ((familyLift ρ ((X : (k[X])[X]) ^ N) (rootPolynomial (X : k[X]) a) (monic_X_pow N)
                (natDegree_X_pow N) (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) rfl
                (familyTorsor ρ a (N + a) N (X : k[X]))).obj (StableSystem.obj A.obj N))).obj
                  (windowObj ρ P B 0 a)),
        Function.Injective fun x : ∀ n, Ext.{u}
            (structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])) L n =>
          gradedComp (gradedMap (modulePullback
            (X := (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)
            (Y := ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])
            (familyMult ρ a (N + a) (X : k[X]))) x) Ψ) ∧
      Nonempty ((cutTarget
          (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X]))).obj L ≅
        (sliceImage (prod.fst : ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X] ⟶ _)
          (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X]))).obj
            ((pushforwardDModule σ₀).obj
              (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
                (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a)))) ∧
      Mono ((localisationUnit
        (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X]))).app L) ∧
      (∀ n, Function.Bijective fun x : Ext.{u}
          (structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])) L n =>
        x.comp (cut (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X])) L) rfl) ∧
      ∃ v : structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≅
          ((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (structureModule (ρ.latticeAmbient N k))).obj (structureModule (ρ.latticeAmbient a k)),
      ∃ G : ∀ m, Ext.{u} (structureModule (ρ.latticeAmbient (N + a) k))
          ((pushforwardDModule σ₀).obj
            (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))) m,
        (∀ M, Function.Bijective fun x : ∀ l,
            Ext.{u} (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)) M l =>
          gradedComp G (gradedMap (pushforwardDModule σ₀) x)) ∧
        (∀ m : ℕ, gradedPost G ((pushforwardDModule σ₀).map
            (dimensionProjection (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) m)) ∈
          degreeClasses (-(m : ℤ)) (structureModule (ρ.latticeAmbient (N + a) k))
            ((pushforwardDModule σ₀).obj
              (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)))) ∧
        ∃ κ : (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B ≃ₗ[k]
            ∀ n, Ext.{u} (structureModule (ρ.latticeAmbient (N + a) k))
              ((pushforwardDModule σ₀).obj
                (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
                  (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a))) n,
          ∀ x y, κ (x ⊗ₜ y) = gradedComp G (gradedMap (pushforwardDModule σ₀)
            (gradedPre v.hom (productClasses.{u, u} k
              (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
              (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
              (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj B.obj a)
              (cohomologyClasses ρ γ hγ A N x) (cohomologyClasses ρ γ hγ B a y)))) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  have : Smooth (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj.hom :=
    smooth_latticeAmbient_baseOver ρ (N + a)
  have hX : ((ambientVariety ρ (N + a)).obj ⨯ baseOver k k[X] : Over _) =
      (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X] : Over _) := rfl
  have : Smooth (ObjectProperty.homMk (familyMult ρ a (N + a) (X : k[X])) :
      multiplicationSource ρ k[X] a (N + a) ⟶ prodVariety (ambientVariety ρ (N + a))
        (parameterVariety k k[X])).hom.left := smooth_familyMult ρ a (N + a) (X : k[X])
  refine (exists_satake_product_module hG P ρ N a I hs hq hA hB (b := N + a) rfl).elim
    fun E h => h.elim fun eE h => h.elim fun L h => h.elim fun N₀ h => h.elim fun hL h => ?_
  obtain ⟨-, hN₀, he, hsub, hquot, hcut₀, hKc, hΨ, hR⟩ := h
  have h₀ := nonempty_cutTarget_product_iso (a := a) (b := N + a) hG ρ P ψ A B huniv (L := L) hL
    holonomicPreservation E eE N₀ hN₀.some he.some
  have : IsOpenImmersion (prod.map (𝟙 (ambientVariety ρ (N + a)).obj)
      (baseMap k (IsScalarTower.toAlgHom k k[X] R'))).left :=
    isOpenImmersion_parameterChange_away (R' := R') (X : k[X]) _
  have : IsOpenImmersion (familyChange (IsScalarTower.toAlgHom k k[X] R')
      (ambientVariety ρ (N + a))).hom.left := this
  have eR : Nonempty ((restrictDModules (prod.map (𝟙 (ambientVariety ρ (N + a)).obj)
      (baseMap k (IsScalarTower.toAlgHom k k[X] R')))).obj L ≅
    (pushforwardDModule (lineSum ρ N a hs hq)).obj
      ((modulePullback (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯
        baseOver k R' ⟶ _)).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a)))) :=
    nonempty_restrict_iso_of_eq hR.some rfl rfl HEq.rfl HEq.rfl HEq.rfl
  have hK := exists_satakePairFactor_kunneth ρ N a hs hq φ hG γ hγ hφ A B (hA.2 N le_rfl).1
    (hB.2 a le_rfl).1 hA.1 hB.1 I (L := L) hL eR.some hKc σ₀ hσ₀
  exact ⟨L, hL, hsub, hquot, nonempty_restrict_iso_of_eq eR.some rfl rfl HEq.rfl HEq.rfl HEq.rfl,
    nonempty_cutTarget_iso_sliceImage_of_eq hX HEq.rfl HEq.rfl HEq.rfl h₀.some,
    mono_localisationUnit_of_eq
      (mono_localisationUnit_origin I (ambientVariety ρ (N + a)) rfl hL he.some) rfl HEq.rfl
      HEq.rfl,
    fun n => bijective_comp_cut_of_eq (hcut₀ n) rfl HEq.rfl HEq.rfl,
    by
      refine exists_moved_of_eq hΨ rfl rfl HEq.rfl HEq.rfl ?_
      refine obj_heq rfl rfl HEq.rfl HEq.rfl ?_ HEq.rfl
      refine obj_heq rfl rfl HEq.rfl HEq.rfl HEq.rfl ?_
      exact obj_heq rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl,
    nonempty_cutTarget_iso_sliceImage_of_eq hX HEq.rfl HEq.rfl HEq.rfl hK.1.some,
    mono_localisationUnit_of_eq hK.2.1 rfl HEq.rfl HEq.rfl,
    fun n => bijective_comp_cut_of_eq (hK.2.2.1 n) rfl HEq.rfl HEq.rfl,
    exists_kunneth_of_eq (Y := (ambientVariety ρ (N + a)).obj) (Y' := ρ.latticeAmbient (N + a) k)
      rfl (σ := σ₀) (σ' := σ₀) HEq.rfl _ _ hK.2.2.2⟩

end SatakePackage.SatakeTheory

end
