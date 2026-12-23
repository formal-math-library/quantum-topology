import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CupWeights
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.Equivalence
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.WeightSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.Assembly
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.WeightSupports
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.BoundaryExtensionDual
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.BoundaryVanishing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.Rank
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.SystemExtension
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.Clauses
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.PrimitiveClauses
import Canon.Lemmas.Semisimple.Projective

/-!
# The pinned equivalence from its geometric inputs

The formal part of geometric Satake with the pinned dual group. For one realisation with its
adjoint place and one family of classes, given a monoidal structure by convolution, a monoidal
structure on cohomology for which the weights add and the cup is a derivation, morphisms lifting
the exchange of factors and the non-vanishing of the cup on the lowest weights of the objects
`IC`, the category is semisimple, so the weight functors count components, and it is that of the
representations of the dual group, uniquely with the pinning.  The clauses on primitive classes
hold when actions of classes raise degrees and commute with the cup, classes acting by zero are
zero and the homogeneous vectors of the centraliser of the principal nilpotent are images.

## Main results

* `LanglandsSatake.isSplitMono_of_mono`: monomorphisms split in the semisimple category.
* `LanglandsSatake.pinning_clauses`: the clauses for one realisation.
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry

namespace SatakePackage.LanglandsSatake

open SatakePackage

open LanglandsStatement _root_.LanglandsStatement

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

/-- In a semisimple abelian category monomorphisms split. -/
theorem isSplitMono_of_mono {C : Type w} [Category.{v} C] [Abelian C] [IsSemisimpleCategory C]
    {Y Z : C} (i : Y ⟶ Z) [Mono i] : IsSplitMono i := by
  have hC : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := fun X => by
    obtain ⟨n, S, b, hS, hb, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
    exact ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩
  obtain ⟨s⟩ := Semisimple.nonempty_splitting_of_shortExact hC
    (ShortComplex.mk i (cokernel.π i) (cokernel.condition i))
    { exact := ShortComplex.exact_cokernel i }
  exact IsSplitMono.mk' ⟨s.r, s.f_r⟩

/-- A transformation that raises degrees by the natural number two raises them by two. -/
theorem mem_part_add_two {C : Type w} [Category.{v} C] {k : Type u} [Field k]
    {F : C ⥤ ModuleCat.{u} k} (G : F.Grading ℤ) {c : F ⟶ F}
    (h : ∀ A e, ∀ x ∈ G.part A e, (c.app A).hom x ∈ G.part A (e + ((2 : ℕ) : ℤ))) :
    ∀ A e, ∀ x ∈ G.part A e, (c.app A).hom x ∈ G.part A (e + 2) := by
  simpa only [Nat.cast_ofNat] using h

/-- In a semisimple Satake category the weight functors count components. -/
theorem finite_and_finrank_weightFunctor_of_isSemisimpleCategory {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) {X : Type u}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X)
    (ρ : MatrixRealisation k H) (hss : IsSemisimpleCategory (ρ.SatakeCategory P)) {N : ℕ}
    {m : X →+ ℤ} (hm : P.IsDominant m)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N m A) (l : X →+ ℤ) :
    Finite (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ∧
      Module.Finite k ((ρ.weightFunctor P N l).obj A) ∧
      Module.finrank k ((ρ.weightFunctor P N l).obj A) =
        Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) :=
  finite_and_finrank_weightFunctor_eq_card hG P ρ hm hA l fun _ =>
    vanishBelow_boundary_stratum_of_subsingleton_ext hG P ρ hm hA (l := l) fun _ hQ hQW =>
      subsingleton_ext_one_intersectionCohomology hG P ρ hm hA
        (bijective_restriction_of_isSemisimpleCategory hG P ρ hss hm hA) hQ hQW

/-- The objects `IC_l` are closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_isIntersectionCohomologySystem {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) (l : X →+ ℤ) :
    (ρ.IsIntersectionCohomologySystem P l).IsClosedUnderIsomorphisms where
  of_iso {A B} e hA := by
    obtain ⟨a, hA⟩ := hA
    obtain ⟨c, hc⟩ := StableSystemCat.exists_iso_of_iso ((ObjectProperty.ι _).mapIso e)
    refine ⟨a + c, fun n hn => ?_⟩
    obtain ⟨i⟩ := hc n (by omega)
    exact ⟨(hA n (by omega)).1, (hA n (by omega)).2.of_iso i⟩

/-- When the homogeneous vectors of the centraliser of the principal nilpotent are images, a
primitive class of degree two acts as the pinned endomorphism and has the principal nilpotent as
its image. -/
theorem exists_primitive_principalNilpotent {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {P : HopfAlgebra.Pinning k H X}
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)]
    {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ X)} (hdual : P.IsDual Pd)
    {ρ : MatrixRealisation k H}
    [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
    [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
    {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
      (d n)}
    [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
    [SymmetricCategory (ρ.SatakeCategory P.toBorelTorus)]
    [(ρ.cohomology P.toBorelTorus γ).Braided]
    {W : ∀ A, Module.Dual ℤ X → Submodule k ((ρ.cohomology P.toBorelTorus γ).obj A)}
    {c : ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ}
    {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
    {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
    (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ) W c Pd.torus Pd.principalNilpotent
      S β)
    (hder : (ρ.cohomology P.toBorelTorus γ).IsMonoidalDerivation c)
    (hsurj : ∀ ξ : HopfAlgebra.PointDerivation k Hd, ξ ∈ SatakeTheory.principalCentralizer Pd →
      ξ ∈ SatakeTheory.rhoEigenspace Pd.torus (SatakeTheory.evalDegree k P.twoRho) ((2 : ℕ) : k) →
      ∃ x ∈ SatakeTheory.Paired.grassmannianCohomology ρ γ 2,
        SatakeTheory.Paired.IsLieAlgebraImage ρ γ P.toBorelTorus S β x ξ) :
    ∃ x : SatakeTheory.Paired.LevelClasses ρ 2,
      SatakeTheory.Paired.IsPrimitiveClass ρ γ P.toBorelTorus x ∧
        SatakeTheory.Paired.IsActionOf ρ γ P.toBorelTorus x c ∧
        SatakeTheory.Paired.IsLieAlgebraImage ρ γ P.toBorelTorus S β x Pd.principalNilpotent := by
  obtain ⟨x, hx, η, hη, hi⟩ := hsurj Pd.principalNilpotent (LinearMap.mem_ker.2 (lie_self _))
    (by rw [Nat.cast_ofNat]; exact SatakeTheory.principalNilpotent_mem_rhoEigenspace hG hGd hdual)
  have := hS.isEquivalence
  obtain rfl : η = c := NatTrans.ext (funext fun A => by
    have key : ∀ V, η.app (S.obj V) = c.app (S.obj V) := fun V =>
      (cancel_mono (β.hom.app V)).1 ((hi V).trans (hS.map_endomorphism V).symm)
    let i := S.objObjPreimageIso A
    rw [← cancel_epi ((ρ.cohomology P.toBorelTorus γ).map i.hom), η.naturality, c.naturality,
      key])
  exact ⟨x, ⟨hx, η, hη, hder⟩, hη, η, hη, hi⟩

set_option maxHeartbeats 400000 in
-- the instances on the category of germs are found by unfolding
/-- The clauses of the pinned equivalence for one realisation and one family of fundamental
classes, from the monoidal structures, the exchange, the cup on the lowest weights and the
actions of the classes on the affine Grassmannian. -/
theorem pinning_clauses {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : HopfAlgebra.Pinning k H X)
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ X)) (hdual : P.IsDual Pd)
    (ρ : MatrixRealisation k H) (j : Fin ρ.count)
    [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
    [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
    (γ : ∀ n, Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj
        (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) (d n))
    (hγ : ∀ n, IsFundamentalClass (γ n))
    (hne : ∀ (μ y : X →+ ℤ) (A : ρ.SatakeCategory P.toBorelTorus), P.IsDominant μ →
      P.IsDominant (-y) → P.grassmannianPoint y ∈ P.arcOrbit μ →
      (∃ β ∈ P.simpleRoots, y β < 0) → ρ.IsIntersectionCohomologySystem P.toBorelTorus μ A →
        ∃ v ∈ ρ.closureWeightPart P.toBorelTorus γ A y,
          ((ρ.cohomologyCupMap P.toBorelTorus
            (ρ.commutesWithCup_determinantClass j γ)).app A).hom v ≠ 0)
    (M : MonoidalCategory (ρ.SatakeCategory P.toBorelTorus))
    (hlin : ∃ _ : MonoidalPreadditive (ρ.SatakeCategory P.toBorelTorus),
      MonoidalLinear k (ρ.SatakeCategory P.toBorelTorus))
    (hconv : ρ.IsConvolutionProduct P.toBorelTorus (fun A B => A ⊗ B))
    (μ : (ρ.cohomology P.toBorelTorus γ).Monoidal)
    (hwtmon : (weightGrading ρ P.toBorelTorus γ hG hγ).IsMonoidal)
    (hder : (ρ.cohomology P.toBorelTorus γ).IsMonoidalDerivation
      (ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ)))
    (hswap : ∀ A B : ρ.SatakeCategory P.toBorelTorus, ∃ s : A ⊗ B ⟶ B ⊗ A,
      Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) A B ≫
          (ρ.cohomology P.toBorelTorus γ).map s =
        (β_ ((ρ.cohomology P.toBorelTorus γ).obj A) ((ρ.cohomology P.toBorelTorus γ).obj B)).hom ≫
          Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) B A)
    (hgrad : ∀ (a : ℕ) (x : SatakeTheory.Paired.LevelClasses ρ a) η,
      SatakeTheory.Paired.IsActionOf ρ γ P.toBorelTorus x η →
      ∀ (A : ρ.SatakeCategory P.toBorelTorus) (e : ℤ),
        ∀ v ∈ (ρ.cohomologyGrading P.toBorelTorus γ).part A e,
          (η.app A).hom v ∈ (ρ.cohomologyGrading P.toBorelTorus γ).part A (e + a))
    (hcomm : ∀ (a : ℕ) (x : SatakeTheory.Paired.LevelClasses ρ a) η,
      SatakeTheory.Paired.IsActionOf ρ γ P.toBorelTorus x η →
      η ≫ ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ) =
        ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ) ≫ η)
    (hclasses : ∀ (_ : SymmetricCategory (ρ.SatakeCategory P.toBorelTorus))
      (hbr : ∀ A B : ρ.SatakeCategory P.toBorelTorus,
        Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) A B ≫
            (ρ.cohomology P.toBorelTorus γ).map (β_ A B).hom =
          (β_ ((ρ.cohomology P.toBorelTorus γ).obj A) ((ρ.cohomology P.toBorelTorus γ).obj B)).hom ≫
            Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) B A),
      letI : (ρ.cohomology P.toBorelTorus γ).Braided := { μ with braided := hbr }
      ∀ (S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus) [S.Braided]
        (β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule),
        IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
          (fun A (l : Module.Dual ℤ X) =>
            (weightGrading ρ P.toBorelTorus γ hG hγ).part A l.toAddMonoidHom)
          (ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ)) Pd.torus
          Pd.principalNilpotent S β →
        (∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k Hd,
          Simple V → Pd.IsHighestWeight V l →
            ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (S.obj V)) →
        (∀ (a : ℕ), ∀ x ∈ SatakeTheory.Paired.grassmannianCohomology ρ γ a,
          SatakeTheory.Paired.IsActionOf ρ γ P.toBorelTorus x 0 → x = 0) ∧
        ∀ (a : ℕ) (ξ : HopfAlgebra.PointDerivation k Hd),
          ξ ∈ SatakeTheory.principalCentralizer Pd →
          ξ ∈ SatakeTheory.rhoEigenspace Pd.torus (SatakeTheory.evalDegree k P.twoRho) (a : k) →
          ∃ x ∈ SatakeTheory.Paired.grassmannianCohomology ρ γ a,
            SatakeTheory.Paired.IsLieAlgebraImage ρ γ P.toBorelTorus S β x ξ) :
    ∃ (hc : ρ.CommutesWithCup γ (fun n => ρ.determinantClass j n))
      (M : MonoidalCategory (ρ.SatakeCategory P.toBorelTorus))
      (_ : SymmetricCategory (ρ.SatakeCategory P.toBorelTorus))
      (_ : (ρ.cohomology P.toBorelTorus γ).Braided)
      (wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ)),
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P.toBorelTorus),
        MonoidalLinear k (ρ.SatakeCategory P.toBorelTorus)) ∧
      ρ.IsConvolutionProduct P.toBorelTorus (fun A B => A ⊗ B) ∧
      (∀ A l, wt.part A l = ρ.cohomologyWeightPart P.toBorelTorus γ A l) ∧ wt.IsMonoidal ∧
      let IsPair := IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
        (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom)
        (ρ.cohomologyCupMap P.toBorelTorus hc) Pd.torus Pd.principalNilpotent
      (∃ (S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus) (_ : S.Braided)
          (β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule),
        IsPair S β ∧
        (∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k Hd,
          Simple V → Pd.IsHighestWeight V l →
            ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (S.obj V)) ∧
        (∃ x : SatakeTheory.LevelClasses ρ 2,
          SatakeTheory.IsPrimitiveClass ρ γ P.toBorelTorus x ∧
            SatakeTheory.IsActionOf ρ γ P.toBorelTorus x
                (ρ.cohomologyCupMap P.toBorelTorus hc) ∧
            SatakeTheory.IsLieAlgebraImage ρ γ P.toBorelTorus S β x Pd.principalNilpotent) ∧
        (∀ (a : ℕ), ∀ x ∈ SatakeTheory.grassmannianCohomology ρ γ a,
          ∃ η, SatakeTheory.IsActionOf ρ γ P.toBorelTorus x η) ∧
        (∀ (a : ℕ) (x : SatakeTheory.LevelClasses ρ a),
          SatakeTheory.IsPrimitiveClass ρ γ P.toBorelTorus x →
            ∃ ξ, SatakeTheory.IsLieAlgebraImage ρ γ P.toBorelTorus S β x ξ) ∧
        (∀ (s : Finset ℕ) (x : ∀ a, SatakeTheory.LevelClasses ρ a)
            (ξ : ℕ → HopfAlgebra.PointDerivation k Hd),
          (∀ a ∈ s, SatakeTheory.IsPrimitiveClass ρ γ P.toBorelTorus (x a) ∧
            SatakeTheory.IsLieAlgebraImage ρ γ P.toBorelTorus S β (x a) (ξ a)) →
          ∑ a ∈ s, ξ a = 0 → ∀ a ∈ s, x a = 0) ∧
        ∀ ζ : HopfAlgebra.PointDerivation k Hd, ⁅ζ, Pd.principalNilpotent⁆ = 0 ↔
          ∃ (s : Finset ℕ) (x : ∀ a, SatakeTheory.LevelClasses ρ a)
            (ξ : ℕ → HopfAlgebra.PointDerivation k Hd),
            (∀ a ∈ s, SatakeTheory.IsPrimitiveClass ρ γ P.toBorelTorus (x a) ∧
              SatakeTheory.IsLieAlgebraImage ρ γ P.toBorelTorus S β (x a) (ξ a)) ∧
            ζ = ∑ a ∈ s, ξ a) ∧
      ∀ (S S' : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus) [S.Braided] [S'.Braided]
        (β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule)
        (β' : S' ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule),
        IsPair S β → IsPair S' β' →
          ∃! θ : S ≅ S', θ.hom.IsMonoidal ∧
            Functor.whiskerRight θ.hom (ρ.cohomology P.toBorelTorus γ) ≫ β'.hom = β.hom := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨hnm, hnepi, hfp, _, _⟩ := abelian_axioms_satakeCategory ρ P.toBorelTorus
  let A₁ : Abelian (ρ.SatakeCategory P.toBorelTorus) :=
    { toIsNormalMonoCategory := hnm
      toIsNormalEpiCategory := hnepi
      has_finite_products := hfp }
  have := additive_cohomology ρ P.toBorelTorus γ
  have := linear_cohomology ρ P.toBorelTorus γ
  have := faithful_cohomology hG P.toBorelTorus ρ γ hγ
  have := finite_cohomology hG P.toBorelTorus ρ γ hγ
  obtain ⟨_, _⟩ := exact_cohomology hG P.toBorelTorus ρ γ hγ
  have hdeg := biSup_closureWeightPart_eq ρ P.toBorelTorus γ hG hγ
  have hle : ∀ (A : ρ.SatakeCategory P.toBorelTorus) (l : X →+ ℤ),
      (weightGrading ρ P.toBorelTorus γ hG hγ).part A l ≤
        (ρ.cohomologyGrading P.toBorelTorus γ).part A (l P.twoRho) := fun A l => by
    rw [← hdeg A]
    exact le_iSup₂_of_le l rfl le_rfl
  have hcdeg := mem_part_add_two (ρ.cohomologyGrading P.toBorelTorus γ)
    (classCupMap_mem_part ρ P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ))
  rw [← ρ.cohomologyCupMap_eq P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ)] at hcdeg
  have hcentral : ∀ (c : X →+ ℤ) (A : ρ.SatakeCategory P.toBorelTorus),
      (∀ α ∈ P.positiveRoots, c α = 0) →
      ρ.IsIntersectionCohomologySystem P.toBorelTorus c A →
        Module.finrank k ((ρ.cohomology P.toBorelTorus γ).obj A) = 1 ∧
          (weightGrading ρ P.toBorelTorus γ hG hγ).part A c ≠ ⊥ := fun c A hcc hA => by
    have hd := (isDominant_neg_of_orthogonal P.toBorelTorus hcc).1
    have hne' := closureWeightPart_self_ne_bot hG P.toBorelTorus ρ γ hγ hd hA
    have htop' : ρ.closureWeightPart P.toBorelTorus γ A c = ⊤ :=
      eq_top_iff.2 <| ((weightGrading ρ P.toBorelTorus γ hG hγ).iSup_eq_top A).ge.trans <|
        iSup_le fun a => by
          change ρ.closureWeightPart P.toBorelTorus γ A a ≤ _
          by_cases ha : ρ.closureWeightPart P.toBorelTorus γ A a = ⊥
          · exact ha ▸ bot_le
          · rw [eq_of_grassmannianPoint_mem_central hG P.toBorelTorus ρ hcc
              (mem_closure_of_closureWeightPart_ne_bot hG P.toBorelTorus ρ γ hγ hd hA ha)]
    have hle' := finrank_closureWeightPart_le_one hG P.toBorelTorus ρ γ hγ hcc hA
    have hge := Submodule.one_le_finrank_iff.2 hne'
    rw [htop', finrank_top] at hle' hge
    exact ⟨le_antisymm hle' hge, hne'⟩
  have hcup : ∀ (A : ρ.SatakeCategory P.toBorelTorus) (l : X →+ ℤ),
      ∀ v ∈ (weightGrading ρ P.toBorelTorus γ hG hγ).part A l,
        ((ρ.cohomologyCupMap P.toBorelTorus
          (ρ.commutesWithCup_determinantClass j γ)).app A).hom v ∈
          ⨆ (b : X →+ ℤ) (_ : b P.twoRho = l P.twoRho + 2),
            (weightGrading ρ P.toBorelTorus γ hG hγ).part A b :=
    determinantCup_mem_biSup_twoRho ρ P.toBorelTorus (weightGrading ρ P.toBorelTorus γ hG hγ)
      hdeg j
  have hsupp : ∀ (m l : X →+ ℤ) (A : ρ.SatakeCategory P.toBorelTorus), P.IsDominant m →
      ρ.IsIntersectionCohomologySystem P.toBorelTorus m A →
        (weightGrading ρ P.toBorelTorus γ hG hγ).part A l ≠ ⊥ →
          P.grassmannianPoint l ∈ closure (P.arcOrbit m) := fun m l A hm hA hl =>
    mem_closure_of_closureWeightPart_ne_bot hG P.toBorelTorus ρ γ hγ hm hA hl
  have hss := isSemisimpleCategory_satakeCategory hG P.toBorelTorus ρ
    (ρ.cohomology P.toBorelTorus γ) (weightGrading ρ P.toBorelTorus γ hG hγ) hwtmon
    (J := PUnit.{1})
    (fun _ => ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ))
    (fun _ => hder)
    (fun _ => hcup) hsupp
    (fun m A hm hA => closureWeightPart_self_ne_bot hG P.toBorelTorus ρ γ hγ hm hA)
    (fun c A hcc hA => finrank_closureWeightPart_le_one hG P.toBorelTorus ρ γ hγ hcc hA)
    (fun l A hl hne' hA =>
      exists_two_closureWeightPart_ne_bot hG P.toBorelTorus ρ γ hγ hl hne' hA)
    (fun m y A hm hy hyμ hneg hA => ⟨PUnit.unit, hne m y A hm hy hyμ hneg hA⟩) hswap
  obtain ⟨sym, hbr, hpin⟩ := exists_pinnedEquivalence (ρ.cohomology P.toBorelTorus γ) hG hGd hdual
    (fun i => isSplitMono_of_mono i) hswap
    (fun L hL => exists_tensor_inverse_of_faithful hG P.toBorelTorus ρ
      (ρ.cohomology P.toBorelTorus γ) (weightGrading ρ P.toBorelTorus γ hG hγ) hcentral
      (fun l A hl hne' hA =>
        exists_two_closureWeightPart_ne_bot hG P.toBorelTorus ρ γ hγ hl hne' hA)
      hwtmon L hL)
    (weightGrading ρ P.toBorelTorus γ hG hγ) hwtmon (ρ.cohomologyGrading P.toBorelTorus γ) hle
    (ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ)) hder hcdeg
    (ρ.IsIntersectionCohomologySystem P.toBorelTorus)
    (isClosedUnderIsomorphisms_isIntersectionCohomologySystem P.toBorelTorus ρ)
    (fun l hl => MatrixRealisation.exists_isIntersectionCohomologySystem hG P.toBorelTorus ρ hl)
    (fun l A hl hA =>
      MatrixRealisation.simple_intersectionCohomologySystem hG P.toBorelTorus ρ hl hA)
    (fun A hA =>
      MatrixRealisation.exists_isIntersectionCohomologySystem_of_simple hG P.toBorelTorus ρ A)
    (fun m A hm hA χ => closureWeightPart_ne_bot_iff hG P.toBorelTorus ρ hγ hm hA χ
      fun _ _ hN => finite_and_finrank_weightFunctor_of_isSemisimpleCategory hG P.toBorelTorus ρ
        hss hm hN χ)
    (fun m A A' hm hA hA' => (MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hG
      P.toBorelTorus ρ hm hm hA hA').2 rfl)
    (fun m A y hm hA hy hyμ hneg => hne m y A hm hy hyμ hneg hA)
  let br : (ρ.cohomology P.toBorelTorus γ).Braided := { μ with braided := hbr }
  obtain ⟨⟨S, hSb, β, hS, hIC⟩, huniq⟩ := hpin
  obtain ⟨hinj, hsurj⟩ := hclasses sym hbr S β hS hIC
  have := SatakeTheory.primitive_clauses hG hGd hdual hγ
    (weightGrading ρ P.toBorelTorus γ hG hγ) (fun A l => rfl) hS hgrad hcomm hinj hsurj
  exact ⟨ρ.commutesWithCup_determinantClass j γ, M, sym, br,
    weightGrading ρ P.toBorelTorus γ hG hγ, hlin, hconv,
    fun A l => (cohomologyWeightPart_eq_closureWeightPart hG γ A l).symm, hwtmon,
    ⟨S, hSb, β, hS, hIC, SatakeTheory.clauses_of_paired hG hγ hconv hS.isEquivalence hS.isMonoidal
      (exists_primitive_principalNilpotent hG hGd hdual hS hder (hsurj 2)) this⟩, huniq⟩

end SatakePackage.LanglandsSatake

end
