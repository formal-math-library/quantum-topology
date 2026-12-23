import Canon.Lemmas.LanglandsSatake.Pinning.Equivalence
import Canon.Lemmas.LanglandsSatake.Pinning.WeightSupport
import Canon.Lemmas.LanglandsSatake.Semisimple.SatakeSemisimple
import Canon.Lemmas.LanglandsSatake.Weight.FromSemisimple
import Canon.Lemmas.Semisimple.Projective

/-!
# The Satake equivalence from convolution on cohomology

Let the Satake category of a connected reductive group be monoidal, with a monoidal structure on
cohomology for which the weights add and the cup with the class of a determinant line is a
derivation, and with morphisms that lift the exchange of factors.  If the cup does not kill the
lowest weights of the objects `IC`, then the category is that of the representations of the dual
group, by an equivalence that is unique with the pinning.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `SatakeTheory.isDominant_of_isHighestWeight`: highest weights of the dual group are dominant
  cocharacters.
* `SatakeTheory.exists_pinnedEquivalence_classCupMap`: the equivalence, for any family of classes.
* `SatakeTheory.exists_pinnedEquivalence_cohomology`: for a determinant class.
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsSatake

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

/-- Monomorphisms of a semisimple abelian category split. -/
theorem isSplitMono_of_isSemisimpleCategory {C : Type w} [Category.{v} C] [Abelian C]
    [IsSemisimpleCategory C] {Y Z : C} (i : Y ⟶ Z) [Mono i] : IsSplitMono i := by
  obtain ⟨s⟩ := Semisimple.nonempty_splitting_of_shortExact (fun X => by
      obtain ⟨n, S, b, hS, hb, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
      exact ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩)
    (ShortComplex.mk i (cokernel.π i) (cokernel.condition i))
    { exact := ShortComplex.exact_cokernel i }
  exact IsSplitMono.mk' ⟨s.r, s.f_r⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The objects `IC` of a cocharacter are closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_isIntersectionCohomologySystem (P : HopfAlgebra.BorelTorus k H X)
    (ρ : MatrixRealisation k H) (l : X →+ ℤ) :
    (ρ.IsIntersectionCohomologySystem P l).IsClosedUnderIsomorphisms where
  of_iso {A B} e hA := by
    obtain ⟨a, hA⟩ := hA
    obtain ⟨c, hc⟩ := StableSystemCat.exists_iso_of_iso ((ObjectProperty.ι _).mapIso e)
    refine ⟨a + c, fun n hn => ?_⟩
    obtain ⟨i⟩ := hc n (by omega)
    exact ⟨(hA n (by omega)).1, (hA n (by omega)).2.of_iso i⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.Pinning k H X}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ X)} (hdual : P.IsDual Pd)

include hG hGd hdual

/-- **Highest weights of the dual group are dominant cocharacters.** -/
theorem isDominant_of_isHighestWeight {V : FDComod.{u, u} k Hd} [Simple V] {μ : Module.Dual ℤ X}
    (h : Pd.IsHighestWeight V μ) : P.IsDominant μ.toAddMonoidHom := by
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hdual
  have := hGd.1
  have : Algebra.FiniteType k Hd := inferInstance
  obtain ⟨-, hdom, -⟩ := P.toBorelTorus.cocharacter_data hG hev hR
  exact (hdom μ).2 fun i =>
    ((SatakeCategory.weightSpace_of_isHighestWeight hGd hRd h).2.2 i).trans_eq (hev _ _)

variable (ρ : MatrixRealisation k H) (j : Fin ρ.count)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hγ

/-- **The Satake equivalence from convolution on cohomology**, for a family of classes of degree
two whose cup product is a derivation. -/
theorem exists_pinnedEquivalence_classCupMap
    {c : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient n k))
      (structureModule (ρ.latticeAmbient n k)) 2} (hc : ρ.CommutesWithCup γ c)
    (hne : ∀ (μ y : X →+ ℤ) (A : ρ.SatakeCategory P.toBorelTorus), P.IsDominant μ →
      P.IsDominant (-y) → P.grassmannianPoint y ∈ P.arcOrbit μ →
      (∃ β ∈ P.simpleRoots, y β < 0) → ρ.IsIntersectionCohomologySystem P.toBorelTorus μ A →
        ∃ v ∈ ρ.closureWeightPart P.toBorelTorus γ A y,
          ((ρ.classCupMap P.toBorelTorus hc).app A).hom v ≠ 0)
    [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
    [(ρ.cohomology P.toBorelTorus γ).Monoidal]
    (hwtmon : (weightGrading ρ P.toBorelTorus γ hG hγ).IsMonoidal)
    (hder : ∀ i, (ρ.cohomology P.toBorelTorus γ).IsMonoidalDerivation
      (ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass i γ)))
    (hderc : (ρ.cohomology P.toBorelTorus γ).IsMonoidalDerivation
      (ρ.classCupMap P.toBorelTorus hc))
    (hswap : ∀ A B : ρ.SatakeCategory P.toBorelTorus, ∃ s : A ⊗ B ⟶ B ⊗ A,
      Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) A B ≫
          (ρ.cohomology P.toBorelTorus γ).map s =
        (β_ ((ρ.cohomology P.toBorelTorus γ).obj A) ((ρ.cohomology P.toBorelTorus γ).obj B)).hom ≫
          Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) B A) :
    ∃ (_ : SymmetricCategory (ρ.SatakeCategory P.toBorelTorus))
      (hbr : ∀ A B : ρ.SatakeCategory P.toBorelTorus,
        Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) A B ≫
            (ρ.cohomology P.toBorelTorus γ).map (β_ A B).hom =
          (β_ ((ρ.cohomology P.toBorelTorus γ).obj A) ((ρ.cohomology P.toBorelTorus γ).obj B)).hom ≫
            Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) B A),
      letI : (ρ.cohomology P.toBorelTorus γ).Braided := { braided := hbr }
      let IsPair := IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
        (fun A (l : Module.Dual ℤ X) =>
          (weightGrading ρ P.toBorelTorus γ hG hγ).part A l.toAddMonoidHom)
        (ρ.classCupMap P.toBorelTorus hc) Pd.torus Pd.principalNilpotent
      (∃ (S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus) (_ : S.Braided)
          (β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule),
        IsPair S β ∧
        ∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k Hd,
          Simple V → Pd.IsHighestWeight V l →
            ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (S.obj V)) ∧
      ∀ (S S' : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus) [S.Braided] [S'.Braided]
        (β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule)
        (β' : S' ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule),
        IsPair S β → IsPair S' β' →
          ∃! θ : S ≅ S', θ.hom.IsMonoidal ∧
            Functor.whiskerRight θ.hom (ρ.cohomology P.toBorelTorus γ) ≫ β'.hom = β.hom := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨hnm, hnepi, hfp, _, _⟩ := abelian_axioms_satakeCategory ρ P.toBorelTorus
  let _ : Abelian (ρ.SatakeCategory P.toBorelTorus) :=
    { toIsNormalMonoCategory := hnm
      toIsNormalEpiCategory := hnepi
      has_finite_products := hfp }
  have := additive_cohomology ρ P.toBorelTorus γ
  have := linear_cohomology ρ P.toBorelTorus γ
  have := faithful_cohomology hG P.toBorelTorus ρ γ hγ
  have := finite_cohomology hG P.toBorelTorus ρ γ hγ
  obtain ⟨_, _⟩ := exact_cohomology hG P.toBorelTorus ρ γ hγ
  have hle (A : ρ.SatakeCategory P.toBorelTorus) (l : X →+ ℤ) :
      (weightGrading ρ P.toBorelTorus γ hG hγ).part A l ≤
        (ρ.cohomologyGrading P.toBorelTorus γ).part A (l P.twoRho) := by
    rw [← biSup_closureWeightPart_eq ρ P.toBorelTorus γ hG hγ A]
    exact le_iSup₂_of_le l rfl le_rfl
  have hcentral (c : X →+ ℤ) (A : ρ.SatakeCategory P.toBorelTorus)
      (hcc : ∀ α ∈ P.positiveRoots, c α = 0)
      (hA : ρ.IsIntersectionCohomologySystem P.toBorelTorus c A) :
      Module.finrank k ((ρ.cohomology P.toBorelTorus γ).obj A) = 1 ∧
        (weightGrading ρ P.toBorelTorus γ hG hγ).part A c ≠ ⊥ := by
    have hd := (isDominant_neg_of_orthogonal P.toBorelTorus hcc).1
    have hne' := closureWeightPart_self_ne_bot hG P.toBorelTorus ρ γ hγ hd hA
    have htop : ρ.closureWeightPart P.toBorelTorus γ A c = ⊤ :=
      eq_top_iff.2 <| ((weightGrading ρ P.toBorelTorus γ hG hγ).iSup_eq_top A).ge.trans <|
        iSup_le fun a => by
          change ρ.closureWeightPart P.toBorelTorus γ A a ≤ _
          by_cases ha : ρ.closureWeightPart P.toBorelTorus γ A a = ⊥
          · exact ha ▸ bot_le
          · rw [eq_of_grassmannianPoint_mem_central hG P.toBorelTorus ρ hcc
              (mem_closure_of_closureWeightPart_ne_bot hG P.toBorelTorus ρ γ hγ hd hA ha)]
    have hle := finrank_closureWeightPart_le_one hG P.toBorelTorus ρ γ hγ hcc hA
    have hge := Submodule.one_le_finrank_iff.2 hne'
    rw [htop, finrank_top] at hle hge
    exact ⟨le_antisymm hle hge, hne'⟩
  have hss := isSemisimpleCategory_of_monoidal_cohomology hG P.toBorelTorus ρ γ hγ hwtmon hder hswap
  have hcard {m : X →+ ℤ} (hm : P.IsDominant m) {N : ℕ}
      {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
      (hN : ρ.IsIntersectionCohomology P.toBorelTorus N m A) (χ : X →+ ℤ) :=
    finite_and_finrank_weightFunctor_eq_card hG P.toBorelTorus ρ hm hN χ fun _ =>
      vanishBelow_boundary_stratum_of_subsingleton_ext hG P.toBorelTorus ρ hm hN (l := χ)
        fun _ hQ hQW => subsingleton_ext_one_intersectionCohomology hG P.toBorelTorus ρ hm hN
          (bijective_restriction_of_isSemisimpleCategory hG P.toBorelTorus ρ hss hm hN) hQ hQW
  exact exists_pinnedEquivalence (ρ.cohomology P.toBorelTorus γ) hG hGd hdual
    (fun i => isSplitMono_of_isSemisimpleCategory i) hswap
    (fun L hL => exists_tensor_inverse_of_faithful hG P.toBorelTorus ρ
      (ρ.cohomology P.toBorelTorus γ) (weightGrading ρ P.toBorelTorus γ hG hγ) hcentral
      (fun l A hl hne' hA =>
        exists_two_closureWeightPart_ne_bot hG P.toBorelTorus ρ γ hγ hl hne' hA)
      hwtmon L hL)
    (weightGrading ρ P.toBorelTorus γ hG hγ) hwtmon (ρ.cohomologyGrading P.toBorelTorus γ)
    hle (ρ.classCupMap P.toBorelTorus hc) hderc
    (fun A e x hx => by
      simpa only [Nat.cast_ofNat] using classCupMap_mem_part ρ P.toBorelTorus hc A e x hx)
    (ρ.IsIntersectionCohomologySystem P.toBorelTorus) (fun _ => inferInstance)
    (fun l hl => MatrixRealisation.exists_isIntersectionCohomologySystem hG P.toBorelTorus ρ hl)
    (fun l A hl hA =>
      MatrixRealisation.simple_intersectionCohomologySystem hG P.toBorelTorus ρ hl hA)
    (fun A hA =>
      MatrixRealisation.exists_isIntersectionCohomologySystem_of_simple hG P.toBorelTorus ρ A)
    (fun m A hm hA χ => closureWeightPart_ne_bot_iff hG P.toBorelTorus ρ hγ hm hA χ
      fun _ _ hN => hcard hm hN χ)
    (fun m A A' hm hA hA' => (MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hG
      P.toBorelTorus ρ hm hm hA hA').2 rfl)
    (fun m A y hm hA hy hyμ hneg => hne m y A hm hy hyμ hneg hA)

/-- **The Satake equivalence from convolution on cohomology.** -/
theorem exists_pinnedEquivalence_cohomology
    (hne : ∀ (μ y : X →+ ℤ) (A : ρ.SatakeCategory P.toBorelTorus), P.IsDominant μ →
      P.IsDominant (-y) → P.grassmannianPoint y ∈ P.arcOrbit μ →
      (∃ β ∈ P.simpleRoots, y β < 0) → ρ.IsIntersectionCohomologySystem P.toBorelTorus μ A →
        ∃ v ∈ ρ.closureWeightPart P.toBorelTorus γ A y,
          ((ρ.cohomologyCupMap P.toBorelTorus
            (ρ.commutesWithCup_determinantClass j γ)).app A).hom v ≠ 0)
    [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
    [(ρ.cohomology P.toBorelTorus γ).Monoidal]
    (hwtmon : (weightGrading ρ P.toBorelTorus γ hG hγ).IsMonoidal)
    (hder : ∀ i, (ρ.cohomology P.toBorelTorus γ).IsMonoidalDerivation
      (ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass i γ)))
    (hswap : ∀ A B : ρ.SatakeCategory P.toBorelTorus, ∃ s : A ⊗ B ⟶ B ⊗ A,
      Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) A B ≫
          (ρ.cohomology P.toBorelTorus γ).map s =
        (β_ ((ρ.cohomology P.toBorelTorus γ).obj A) ((ρ.cohomology P.toBorelTorus γ).obj B)).hom ≫
          Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) B A) :
    ∃ (_ : SymmetricCategory (ρ.SatakeCategory P.toBorelTorus))
      (hbr : ∀ A B : ρ.SatakeCategory P.toBorelTorus,
        Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) A B ≫
            (ρ.cohomology P.toBorelTorus γ).map (β_ A B).hom =
          (β_ ((ρ.cohomology P.toBorelTorus γ).obj A) ((ρ.cohomology P.toBorelTorus γ).obj B)).hom ≫
            Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) B A),
      letI : (ρ.cohomology P.toBorelTorus γ).Braided := { braided := hbr }
      let IsPair := IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
        (fun A (l : Module.Dual ℤ X) =>
          (weightGrading ρ P.toBorelTorus γ hG hγ).part A l.toAddMonoidHom)
        (ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ)) Pd.torus
        Pd.principalNilpotent
      (∃ (S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus) (_ : S.Braided)
          (β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule),
        IsPair S β ∧
        ∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k Hd,
          Simple V → Pd.IsHighestWeight V l →
            ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (S.obj V)) ∧
      ∀ (S S' : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus) [S.Braided] [S'.Braided]
        (β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule)
        (β' : S' ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule),
        IsPair S β → IsPair S' β' →
          ∃! θ : S ≅ S', θ.hom.IsMonoidal ∧
            Functor.whiskerRight θ.hom (ρ.cohomology P.toBorelTorus γ) ≫ β'.hom = β.hom := by
  have hderj := hder j
  simp only [MatrixRealisation.cohomologyCupMap_eq] at hderj hne ⊢
  exact exists_pinnedEquivalence_classCupMap hG hGd hdual ρ γ hγ
    (ρ.commutesWithCup_determinantClass j γ) hne hwtmon hder hderj hswap

end SatakeTheory

end
