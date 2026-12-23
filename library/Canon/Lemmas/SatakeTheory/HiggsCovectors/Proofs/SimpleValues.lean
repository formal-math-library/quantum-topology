import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicImages
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.ValueActions
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SimpleSummands

/-!
# Covectors of the values of representations

Representations act as sums of simple ones on half-twisted crystals.  So the covectors of the value
of a representation are covectors of values of simple ones.

## Main definition and results

* `SatakeTheory.MainEquivalence.IsCovectorOf.exists_of_sum_eq_id`: covectors of sums.
* `SatakeTheory.MainEquivalence.exists_isSimpleSheaf_isCovectorOf`
* `SatakeTheory.MainEquivalence.HasNilpotentValues`: representations that keep nilpotent crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands HopfAlgebra LanglandsStatement DerivedGeometry InfinityCat SSet
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor LanglandsSpectral LanglandsTheory
  SatakeTheory.Tori SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.Prestack (QCoh underlyingPullback isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

/-- **Covectors of sums**: if the identity of a crystal is a sum of maps through other crystals, its
covectors are covectors of these. -/
theorem IsCovectorOf.exists_of_sum_eq_id {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {Y : ClassicalPrestack k} {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K]
    {F : StableHomotopy (isStableCategory_qcoh Y.deRham)} {ι : Type*} [Fintype ι]
    {G : ι → StableHomotopy (isStableCategory_qcoh Y.deRham)} (π : ∀ i, F ⟶ G i) (ρ : ∀ i, G i ⟶ F)
    (h : ∑ i, π i ≫ ρ i = 𝟙 F) {α : K →ₐ[k] End F} {β : ∀ i, K →ₐ[k] End (G i)}
    (hρ : ∀ i a, β i a ≫ ρ i = ρ i ≫ α a) {x : Y.obj} {ξ : Covector x} (hξ : IsCovectorOf α ξ) :
    ∃ i, IsCovectorOf (β i) ξ := by
  obtain ⟨hx, hx', χ, w, hw, n, c, g, _, i, h₁⟩ := hξ
  let _ := hx.toField
  have := additive_chartCohomology (X := Y) w i
  have h₂ : ⨆ j, LinearMap.range ((chartCohomology w i).map (ρ j)).hom = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have h₃ := congrArg (chartCohomology w i).map h
    simp only [Functor.map_sum, Functor.map_comp, CategoryTheory.Functor.map_id] at h₃
    have h₄ : ∑ j, ((chartCohomology w i).map (ρ j)).hom (((chartCohomology w i).map (π j)).hom y) =
        y := by simpa [ModuleCat.hom_sum] using ConcreteCategory.congr_hom h₃ y
    exact h₄ ▸ sum_mem fun j _ => Submodule.mem_iSup_of_mem j ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := c.exists_isCharacteristic_of_iSup_range_eq_top h₂
    (β := fun j => chartAction (β j) c i)
    (fun j a => ((chartCohomology w i).map_comp _ _).symm.trans
      ((congrArg _ (hρ j a)).trans ((chartCohomology w i).map_comp _ _))) h₁
  exact ⟨j, hx, hx', χ, w, hw, n, c, g, ‹_›, i, hj⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}

/-- **Covectors of the value of a representation** are covectors of values of simple ones. -/
theorem exists_isSimpleSheaf_isCovectorOf (hH : HopfAlgebra.IsReductive k H)
    (hHd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hb : IsColourValue hS hG' b) {N : HoHalfTwisted L} {K : Type u} [CommRing K]
    [IsNoetherianRing K] [Algebra k K] {α : K →ₐ[k] End ((onGerbe L).obj N)}
    (O : RepresentationSheaf X η)
    {β : K →ₐ[k] End ((onGerbeProd L (pointsStack X (Labels.{u} 0))).obj
      ((StableHomotopy.map _ _ (lift (SSet.const O.1) (𝟙 _) ≫ b)).obj N))}
    (hβ : ∀ a, ∃ f : N ⟶ N, (onGerbe L).map f = α a ∧ (onGerbeProd L _).map
      ((StableHomotopy.map _ _ (lift (SSet.const O.1) (𝟙 _) ≫ b)).map f) = β a)
    {x : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj} {ζ : Covector x}
    (hζ : IsCovectorOf β ζ) : ∃ O' : RepresentationSheaf X η, IsSimpleSheaf O' ∧
      ∃ β' : K →ₐ[k] End ((onGerbeProd L (pointsStack X (Labels.{u} 0))).obj
        ((StableHomotopy.map _ _ (lift (SSet.const O'.1) (𝟙 _) ≫ b)).obj N)),
        (∀ a, ∃ f : N ⟶ N, (onGerbe L).map f = α a ∧ (onGerbeProd L _).map
          ((StableHomotopy.map _ _ (lift (SSet.const O'.1) (𝟙 _) ≫ b)).map f) = β' a) ∧
          IsCovectorOf β' ζ := by
  obtain ⟨m, O', hO', π, ι, hπ⟩ := exists_isSimpleSheaf_summands hH hHd hη hb O
  choose β' hβ' using fun i => exists_valueAction hH hb (O' i).1 α
  have hι : PreservesSmallColimits.{u} (halfTwistedProd L (pointsStack X (Labels.{u} 0))).ι :=
    preservesSmallColimits_negatedSheaves_ι (prodNegCentre (k := .of k) L _)
      (prodNegCentre_mul_self (k := .of k) L _)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0)))
    (hD := isStableCategory_qcoh _) hι
  have h₁ : ∑ i, (onGerbeProd L _).map ((π i).app N) ≫ (onGerbeProd L _).map ((ι i).app N) =
      𝟙 ((onGerbeProd L (pointsStack X (Labels.{u} 0))).obj
        ((StableHomotopy.map _ _ (lift (SSet.const O.1) (𝟙 _) ≫ b)).obj N)) := by
    have h₂ := congrArg (fun φ => (onGerbeProd L _).map (NatTrans.app φ N)) hπ
    simpa only [NatTrans.app_sum, NatTrans.comp_app, Functor.map_sum, Functor.map_comp,
      NatTrans.id_app, CategoryTheory.Functor.map_id] using h₂
  have h₂ (i a) : β' i a ≫ (onGerbeProd L _).map ((ι i).app N) =
      (onGerbeProd L _).map ((ι i).app N) ≫ β a := by
    obtain ⟨f, hf, hfβ⟩ := hβ a
    obtain ⟨f', hf', hfβ'⟩ := hβ' i a
    have := (isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
    have : (onGerbe L).Faithful := (OneLabel.full_faithful_fullSubcomplex_ι _).2
    obtain rfl : f = f' := (onGerbe L).map_injective (hf.trans hf'.symm)
    rw [← hfβ, ← hfβ', ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ ((ι i).naturality f)
  obtain ⟨i, hi⟩ := hζ.exists_of_sum_eq_id _ _ h₁ h₂
  exact ⟨O' i, hO' i, β' i, hβ' i, hi⟩

variable (η b) in
/-- The values of a representation at nilpotent crystals have covectors that are nilpotent along the
bundles and vanish along the curve. -/
def HasNilpotentValues (O : RepresentationSheaf X η) : Prop :=
  ∀ ⦃N : HoHalfTwisted L⦄ ⦃K : Type u⦄ [CommRing K] [IsNoetherianRing K] [Algebra k K]
    {α : K →ₐ[k] End ((onGerbe L).obj N)},
    (∀ ⦃y : (squareRootGerbe L).obj⦄ (ξ : Covector y), IsCovectorOf α ξ → IsNilpotent ξ) →
    ∀ {β : K →ₐ[k] End ((onGerbeProd L (pointsStack X (Labels.{u} 0))).obj
      ((StableHomotopy.map _ _ (lift (SSet.const O.1) (𝟙 _) ≫ b)).obj N))},
    (∀ a, ∃ f : N ⟶ N, (onGerbe L).map f = α a ∧ (onGerbeProd L _).map
      ((StableHomotopy.map _ _ (lift (SSet.const O.1) (𝟙 _) ≫ b)).map f) = β a) →
    ∀ ⦃x : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄ (ζ : Covector x),
      IsCovectorOf β ζ → ∃ ξ : Covector x.fst, IsNilpotent ξ ∧
        ∀ ⦃w : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄ (g : w ⟶ x)
          (D : tangentVectors ((squareRootGerbe L).p.map g.fst).hom),
            ζ.toFun g D = ξ.toFun g.fst D

/-- It is enough to know the values of simple representations. -/
theorem hasNilpotentValues_of_isSimpleSheaf (hH : HopfAlgebra.IsReductive k H)
    (hHd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hb : IsColourValue hS hG' b) (h : ∀ O, IsSimpleSheaf O → HasNilpotentValues η b O)
    (O : RepresentationSheaf X η) : HasNilpotentValues η b O := by
  intro N K _ _ _ α hα β hβ x ζ hζ
  obtain ⟨O', hO', β', hβ', hζ'⟩ := exists_isSimpleSheaf_isCovectorOf hH hHd hη hb O hβ hζ
  exact h O' hO' hα hβ' ζ hζ'

end SatakeTheory.MainEquivalence

end
