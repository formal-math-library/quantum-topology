import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepVectors
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorPairs
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.UnitColour
import Canon.Lemmas.MainEquivalence.Reducible.ShiftedSections
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.LineSections

/-!
# Sections with values in lines of large degree

Let `Γ` be the direct image from the local systems on the cone of a dominant weight `ω`. Its values
at the lines of degree `n` have, for large `n`, no cohomology with values in a half-twisted crystal
without constant terms below `n ω`. With values in a crystal that is zero at the bundles below `n ω`
the sections are the maps from the values of two representations of highest weights `a ω` and `b ω`,
`a + b = n`.

## Main results

* `SatakeTheory.MainEquivalence.eventually_section_eq_zero`: crystals without maps to deep ones.
* `SatakeTheory.MainEquivalence.eventually_bijective_pairs`: deep crystals.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack Limits Pretriangulated LanglandsStatement LanglandsTheory
  LanglandsSpectral LanglandsSpectral.RankOne ClassicalLanglands HopfAlgebra SatakeTheory
  SatakeTheory.DerivedFoundations SatakeTheory.Parabolic PositiveGradedBialgebra
  SatakeTheory.CoarseFunctor _root_.MainEquivalence MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal Filter

open LanglandsTheory.BunPicard (inducedFunctor)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftPullback
  isTriangulated_pullbackColourMap monoidalPreadditiveColours commShiftLeftColours

section Colours

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Inverse images of colours have a right adjoint if those of sheaves have one. -/
theorem isLeftAdjoint_pullbackColourMap_of_inverseImage {Y Y' : Prestack k} {f : Y ⟶ Y'}
    (h : (inverseImage f).IsLeftAdjoint) : (pullbackColourMap hm f).IsLeftAdjoint := by
  rw [← Functor.isLeftAdjoint_comp_iff_right (CoarseFunctor.toColours hm _)]
  exact Functor.isLeftAdjoint_of_iso (toColoursPull hm f)

/-- Maps of colours from shifts of the unit to a product, read on sheaves. -/
theorem subsingleton_unit_colours {Y : Prestack k} {V V' : ColoursQCoh hm Y} (e : V ≅ V')
    {T : StableHomotopy (isStableCategory_qcoh Y)} {a : ℤ}
    (h : Subsingleton ((unitObject Y)⟦a⟧ ⟶ (hoTensor (toSkeleton V)).obj T)) :
    Subsingleton ((𝟙_ _)⟦a⟧ ⟶ V' ⊗ (CoarseFunctor.toColours hm Y).obj T) := by
  obtain ⟨j⟩ := nonempty_tensorClass_comp_toColours_iso (hm := hm) V rfl
  let := commShiftToColours hm Y
  have h' : Subsingleton ((CoarseFunctor.toColours hm Y).obj ((unitObject Y)⟦a⟧) ⟶
      (CoarseFunctor.toColours hm Y).obj ((hoTensor (toSkeleton V)).obj T)) :=
    (Functor.FullyFaithful.ofFullyFaithful
      (CoarseFunctor.toColours hm Y)).homEquiv.symm.subsingleton
  exact @Equiv.subsingleton _ _ ((((CoarseFunctor.toColours hm Y).commShiftIso a).app _ ≪≫
    (shiftFunctor _ a).mapIso (unitColour hm Y)).symm.homFromEquiv.trans
      (whiskerRightIso e.symm _ ≪≫ (j.app T).symm).homToEquiv) h'

/-- Products of exterior products with a map that is zero. -/
theorem exteriorMul_zero {BG BL : Prestack k} {K₁ K₂ K₃ : ColoursQCoh hm BL} (c : K₁ ⊗ K₂ ⟶ K₃)
    {X₁ X₂ X₃ : ColoursQCoh hm BG} : exteriorMul (pullbackColourMap hm (prod.snd BG BL))
      (pullbackColourMap hm (prod.fst BG BL)) c (0 : X₁ ⊗ X₂ ⟶ X₃) = 0 := by
  have : (pullbackColourMap hm (prod.fst BG BL)).PreservesZeroMorphisms :=
    inferInstanceAs (pullbackColourMap hm _).PreservesZeroMorphisms
  rw [exteriorMul_eq_comp, Functor.map_zero, MonoidalPreadditive.whiskerLeft_zero, comp_zero]

end Colours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {l : Module.Dual ℤ Λ →+ ℤ} (x : point k ⟶ schemeDeRham X)
  {ω : Module.Dual ℤ Λ} {d : Hd} {g : GroupLike k (ParabolicFunctions Pd.torus l)}
  (hl : Pd.toBorelTorus.IsDominant l) (hl₀ : ∃ α ∈ Pd.toBorelTorus.roots, l α ≠ 0)
  (hd : IsCellFunction Pd.torus l d g) (hdω : Pd.torus d = AddMonoidAlgebra.single ω 1)
  (hlω : ∀ α ∈ Pd.toBorelTorus.positiveRoots, ∀ c, Pd.toBorelTorus.IsCoroot α c →
    (l α = 0 ↔ c ω = 0))
  {BL : Prestack k} {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
  (hηL : IsClassifyingStack k _ ηL) [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {t : ℤ} (ht : Scheme.Modules.HasLineDegree X.hom θ t)
  -- the multiples of the highest weight
  {V : ℕ → FDComod.{u, u} k Hd} [∀ n, Simple (V n)] {v₀ : ∀ n, V n} (hv : ∀ n, v₀ n ≠ 0)
  (hvg : ∀ n, (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction Pd.torus) l)).toLinearMap.lTensor
    (V n) ((V n).coact (v₀ n)) =
      v₀ n ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions Pd.torus l))
  {𝒱 : ℕ → ColoursQCoh hm BG}
  (h𝒱 : ∀ n, IsRepresentationClass η (degreeZero (V n)) (toSkeleton (𝒱 n)))
  {χ : ℕ → ColoursQCoh hm BL} (hχ : ∀ n : ℕ, IsRepresentationClass ηL
    (degreeZero (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
      (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (toSkeleton (χ n)))
  (i : 𝟙_ _ ≅ χ 0)
  -- the cone
  {Z : Prestack k} {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
    (graphHom (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l))
      g)))).animatedPoints ⟶ Z.obj} {f : Z ⟶ prod BG BL}
  (hf : IsAffineQuotient (productClassifyingMap η ηL) (invariantCoaction (graphHom
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l)) g)) ζ' f)
  {𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
  {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
  (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
    (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α)
  {Γ : ColoursQCoh hm (localSystems X (prod BG BL)) ⥤ ColoursQCoh hm (localSystems X BG)}
  (aΓ : pullbackColourMap hm (localSystemsMap X (prod.fst BG BL)) ⊣ Γ)
  -- open parts of the bundles
  {U : ℕ → ObjectProperty (bunStack X (hopfGroup k H)).obj}

section Zero

include hθ hθω hGd hdual hη hL hS hcoeff hc hc' hl hl₀ hd hdω hlω hηL ht hχ hf hα aΓ i

/-- Crystals without maps to deep ones have no sections with values in lines of large degree. -/
theorem eventually_section_eq_zero
    (hU : ∀ᶠ n : ℕ in atTop, ∀ T, (vanishingHalfTwisted L (U n)).leftOrthogonal T →
      ∀ (M : BunPoint X (leviGroup (innerAction P.torus) ω.toAddMonoidHom))
        [Algebra.Smooth k M.algebra], HasBorelDegree (leviBorelTorus hG P.toBorelTorus _) M
          (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ) - n • ω.toAddMonoidHom) →
        HasNoConstantTerm P.torus _ T M) (a b : ℤ) :
    ∀ᶠ n in atTop, ∀ T, (halfTwistedTStructure hG L).le b T →
      (vanishingHalfTwisted L (U n)).leftOrthogonal T → ∀ f : (𝟙_ _)⟦a⟧ ⟶
        Γ.obj (𝓜 ⊗ (pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))).obj
          ((pullbackColourMap hm (evaluationAt x BL)).obj (χ n))) ⊗
            (CoarseFunctor.toColours hm _).obj ((StableHomotopy.map (isStableCategory_halfTwisted L)
              (isStableCategory_qcoh (localSystems X BG)) c).obj T), f = 0 := by
  obtain ⟨N, hN, hK⟩ := exists_isColour_structureSheaf BL x
  have h₀ : toSkeleton (χ 0) = 1 := CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i.symm⟩
  obtain ⟨n₀, h⟩ := exists_forall_eq_zero_of_hasNoConstantTerm hθ hθω hG hGd hdual hη hL hS hcoeff
    hc hc' x hl hl₀ hd hdω hlω hηL hf hα aΓ ht hχ (fun _ => 0) hN (h₀.symm ▸ hK) b a
  filter_upwards [hU, eventually_ge_atTop n₀] with n hn hn₀ T hT hT' f
  have := subsingleton_unit_colours (Γ.mapIso (whiskerLeftIso 𝓜 ((pullbackColourMap hm
    (localSystemsMap X (prod.snd BG BL))).mapIso (whiskerLeftIso _ (unitColour hm _) ≪≫ ρ_ _))))
      (h n hn₀ T hT fun M _ hM => hn T hT' M (by simpa using hM))
  exact Subsingleton.elim _ _

end Zero

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hl hl₀ hd hdω hlω hηL ht hv hvg h𝒱 hχ hf hα

/-- The sections with values in a deep crystal, for products of two representations. -/
theorem eventually_bijective_pairs [∀ M N, IsIso (aΓ.projectionMapRight M N)]
    (hU : ∀ᶠ n in atTop, (bunStack X (hopfGroup k H)).IsOpenPart (U n))
    (hU₂ : ∀ᶠ n : ℕ in atTop, ∀ {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.toBorelTorus.borel},
      (∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) →
      ∀ {V : BunPoint X P.toBorelTorus.torusGroup}, (∀ χ, HasFibreDegree
        (V.torsor.associatedBundle (FDComod.character k χ)) ((t • ∑ᶠ β ∈
          P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ) - n • ω.toAddMonoidHom) χ)) →
      ∀ E : BundlesOfType X (groupMap r) V, Function.Bijective (algebraMap k E.right.algebra) →
        ¬ U n ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E.right) →
          ∃ W : BunPoint X (leviBorelTorus hG P.toBorelTorus ω.toAddMonoidHom).borelGroup, Nonempty
            (E.right ≅ (inducedFunctor X (groupMap
              (leviBorelInclusion P.toBorelTorus hG ω.toAddMonoidHom))).obj W))
    (hU₃ : ∀ᶠ n : ℕ in atTop, ∀ {a b : ℕ} (_ : a + b = n) {f : 𝒱 a ⊗ 𝒱 b ⟶ 𝒱 n}, f ≠ 0 →
      ∀ T, vanishingHalfTwisted L (U n) T → Function.Bijective fun g : e.obj _ ⟶ T =>
        e.map ((CoarseFunctor.toColours hm _).inv.map
          ((pullbackColourMap hm (evaluationAt x BG)).map f)) ≫ g)
    {κ : ∀ n, 𝟙_ _ ⟶ (pullbackColourMap hm f).obj
      ((pullbackColourMap hm (prod.snd BG BL)).obj (χ n) ⊗
        (pullbackColourMap hm (prod.fst BG BL)).obj (𝒱 n))} (hκ : ∀ n, κ n ≠ 0) {w : ℕ}
    (b : ∀ n, χ n ⊗ χ w ≅ χ (w + n)) :
    let v := pullbackColourMap hm (evaluationAt x BG)
    let v' := pullbackColourMap hm (evaluationAt x BL)
    let G := pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))
    ∀ {z : ∀ n, 𝟙_ _ ⟶ Γ.obj (𝓜 ⊗ G.obj (v'.obj (χ (w + n)))) ⊗ v.obj (𝒱 n) ⊗ v.obj (𝒱 w)},
      (∀ (n : ℕ) (π : 𝒱 n ⊗ 𝒱 w ⟶ 𝒱 (w + n)) {j : 𝟙_ _ ⟶ 𝓜 ⊗ _},
        (pullbackColourMap hm (localSystemsMap X f)).map j ≫ functionsMap α _ =
          Functor.OplaxMonoidal.η (pullbackColourMap hm (localSystemsMap X f)) ≫ valueVector x
            (((λ_ _).inv ≫ (κ n ⊗ₘ κ w) ≫ μ (pullbackColourMap hm f) _ _) ≫
              (pullbackColourMap hm f).map (exteriorMul (pullbackColourMap hm (prod.snd BG BL))
                (pullbackColourMap hm (prod.fst BG BL)) (b n).hom π)) →
        z n ≫ _ ◁ (μ v _ _ ≫ v.map π) = _root_.MainEquivalence.imageVector G aΓ (j ≫ 𝓜 ◁
          (exteriorIso (evaluationIso x (prod.fst BG BL)) (evaluationIso x (prod.snd BG BL))
            (χ (w + n)) (𝒱 (w + n))).hom)) →
      ∀ a b : ℤ, ∀ᶠ n in atTop, ∀ T, (halfTwistedTStructure hG L).le b T →
        vanishingHalfTwisted L (U (w + n)) T → Function.Bijective
          fun f : (v.obj (𝒱 n) ⊗ v.obj (𝒱 w)) ⊗ (𝟙_ _)⟦a⟧ ⟶ (CoarseFunctor.toColours hm _).obj
              ((StableHomotopy.map (isStableCategory_halfTwisted L)
                (isStableCategory_qcoh (localSystems X BG)) c).obj T) =>
            (λ_ _).inv ≫ z n ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ f := by
  intro v v' G z hz a b'
  have : Algebra.Smooth k (AddMonoidAlgebra k ℤ) := (isReductive_addMonoidAlgebra k ℤ).1
  have : Algebra.FiniteType k (Hd ⊗[k] AddMonoidAlgebra k ℤ) :=
    .trans (S := Hd) inferInstance inferInstance
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  have hηB := isClassifyingStack_productClassifyingMap hη hηL
  have hf' := hasPerfectFibres_of_isAffineMorphism (isAffineMorphism_localSystemsMap (X := X)
    hf.leftFibrations_points (hf.isAffineMorphism hηB))
  have hw : Tendsto (fun n => w + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n w) tendsto_id
  obtain ⟨n₀, h₀⟩ := exists_forall_bijective_imageVector hθ hθω hG hGd hdual hη hL hS hcoeff hc
    hc' hl hl₀ hd hdω hlω hηL ht hf hα aΓ h𝒱 hχ x (b' + a)
  filter_upwards [hw.eventually hU, hw.eventually hU₂, hw.eventually hU₃, eventually_ge_atTop n₀]
    with n h₁ h₂ h₃ hn T' hT₀ hT₀'
  -- the shift
  have := isStableUnderShift_vanishingHalfTwisted L h₁.of_hom
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  let := commShiftToColours hm (localSystems X BG)
  let S₀ := StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c ⋙ CoarseFunctor.toColours hm (localSystems X BG)
  refine bijective_shift_unit ((S₀.commShiftIso a).symm.app (T'⟦-a⟧) ≪≫
    S₀.mapIso ((shiftFunctorCompIsoId _ (-a) a (neg_add_cancel a)).app T')) ?_
  generalize hT₁ : T'⟦-a⟧ = T
  have hT : (halfTwistedTStructure hG L).le (b' + a) T :=
    hT₁ ▸ (halfTwistedTStructure hG L).le_shift b' (-a) (b' + a) (by omega) T' hT₀
  have hT' : vanishingHalfTwisted L (U (w + n)) T :=
    hT₁ ▸ ObjectProperty.le_shift _ (-a) _ hT₀'
  obtain ⟨π, hπ⟩ := exists_exteriorProduct_ne_zero hGd hη hηL hl hf hv hvg h𝒱 hχ (Nat.add_comm n w)
    (b n) (hκ n) (hκ w)
  obtain ⟨j, hj, -⟩ := existsUnique_functionsMap_eq (x := x) hf' hα _
  have h₄ := h₀ (w + n) (by omega) hπ hj h₁ h₂ T hT hT'
  have hπ₀ : π ≠ 0 := by
    rintro rfl
    exact hπ (by rw [exteriorMul_zero, Functor.map_zero, comp_zero])
  have h₅ := bijective_comp_of_adjunction
    ((CoarseFunctor.toColours hm _).asEquivalence.symm.toAdjunction.comp adj)
      (h₃ (Nat.add_comm n w) hπ₀ T hT')
  have h₆ := ((Functor.Monoidal.μIso v (𝒱 n) (𝒱 w)).homFromEquiv.symm.bijective).comp h₅
  refine (Function.Bijective.of_comp_iff _ h₆).1 ?_
  refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_)) h₄
  refine (congrArg (· ≫ _ ◁ g) (hz n π hj)).symm.trans ?_
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

end SatakeTheory.MainEquivalence
