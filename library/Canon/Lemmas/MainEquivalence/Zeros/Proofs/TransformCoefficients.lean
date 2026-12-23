import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DirectImageCoefficients

/-!
# Coefficients of half-twisted crystals by degrees

Let `T` be a half-twisted crystal on the stack of `G`-bundles on a curve.  Multiply the functions on
the cone of highest weight vectors of the dual group, over its local systems, with the value of the
Langlands functor at `T` and with the Poincaré kernel.  The direct image on the stack of lines is a
crystal that receives jointly universal invariant arrows from sheaves on tuples of points.  At the
ordered zeros of sections of lines these sheaves are the coefficients of `T`.

See more: Frenkel, Gaitsgory and Vilonen, *On the geometric Langlands conjecture*, Section 5.

## Main results

* `SatakeTheory.MainEquivalence.exists_isZerosCoefficient_tuples`: these arrows.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
open ClassicalLanglands HopfAlgebra SatakeTheory.DerivedFoundations SatakeTheory.Parabolic
open _root_.MainEquivalence
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H Λ Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG BL Z : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : IsReductive k H) {P : Pinning k H Λ} (hGd : IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hL : IsDetLine L) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {l : Module.Dual ℤ Λ →+ ℤ} {μ : Module.Dual ℤ Λ} {d : Hd}
  {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hl : Pd.toBorelTorus.IsDominant l)
  (hl₀ : ∃ α ∈ Pd.toBorelTorus.roots, l α ≠ 0) (hd : IsCellFunction Pd.torus l d g)
  (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1)
  (hlμ : ∀ α ∈ Pd.toBorelTorus.positiveRoots, ∀ c, Pd.toBorelTorus.IsCoroot α c →
    (l α = 0 ↔ c μ = 0))
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj} (hηL : IsClassifyingStack k _ ηL)
  {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction (graphHom
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l))
      g)))).animatedPoints ⟶ Z.obj} {f : Z ⟶ prod BG BL}
  (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
  {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
  (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
    (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α) {χ : ColoursQCoh hm BL}
  (hχ : IsRepresentationClass ηL (degreeZero (characterComodule (AddMonoidAlgebra.single 1 (1 : k))
    (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (toSkeleton χ))

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' hl hl₀ hd hdμ hlμ hηL hf hα hχ

/-- **Half-twisted crystals have coefficients by degrees**: the sheaves on tuples of points from
which the transform of the functions on the cone receives universal invariant arrows. -/
theorem exists_isZerosCoefficient_tuples :
    ∃ (M : (QCoh (schemeDeRham X) : SSet.{u + 1}) _⦋0⦌)
      (K : SheafClasses (prod (localSystems X BL) (bunStack X (lineUnits k)).deRham))
      (r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.toBorelTorus.borel)
      (c₁ : Contraction P.toBorelTorus.borelGroup) (c₂ : Contraction P.toBorelTorus.torusGroup)
      (rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj)
      (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅
        LanglandsTheory.BunPicard.inducedFunctor X P.toBorelTorus.borelInclusion)
      (F₀ : SchemeTorsor P.toBorelTorus.torusGroup X)
      (ψ₀ : ∀ E : BundlesOfType X (groupMap r) (constantType F₀), E.right.algebra) (q₀ : ℤ),
      IsLineBundle (schemeDeRham X) M ∧
      (∀ (κ : Type u) [Fintype κ], pullbackClass (Prestack.prod.map (𝟙 _) (divisorOfTuple X κ)) K =
        valuesClass (Tori.universalMap X BL) fun _ => toSkeleton χ) ∧
      (∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) ∧
      c₂.act = CartesianMonoidalCategory.snd _ _ ∧ c₁.IsCompatible c₂ (groupMap r) ∧
      c₁.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k μ.toAddMonoidHom).comp
        P.toBorelTorus.torusRestriction) ∧ IsRhoTorsor P.toBorelTorus θ F₀ ∧
      (∀ {E E' : BundlesOfType X (groupMap r) (constantType F₀)} (m : E ⟶ E'),
        m.right.map (ψ₀ E) = ψ₀ E') ∧
      ∀ N₀ : ℕ, ∃ (ν : Λ →+ ℤ) (c₃ : Contraction P.toBorelTorus.torusGroup),
        (∀ β ∈ P.toBorelTorus.positiveRoots, μ β + N₀ ≤ ν β) ∧
        c₃.act = CartesianMonoidalCategory.snd _ _ ∧
        c₃.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k ν) ∧
        ∀ (T : StableHomotopy (isStableCategory_halfTwisted L))
          (A : (QCoh (bunStack X (lineUnits k)).deRham : SSet.{u + 1}) _⦋0⦌),
          IsImageClass (prod.snd (localSystems X (prod BG BL)) (bunStack X (lineUnits k)).deRham)
            (pullbackClass (prod.fst _ _) (toSkeleton 𝓜 * pullbackClass
              (localSystemsMap X (prod.fst BG BL)) (sheafClass (c.app _ T.as.as))) *
                pullbackClass (Prestack.prod.map (localSystemsMap X (prod.snd BG BL)) (𝟙 _)) K)
            (sheafClass A) →
          ∃ (N : ∀ m : ℕ, TupleSheaf X (ULift.{u} (Fin m)))
            (τ : ∀ m, (N m).obj ⟶ (colourPullback (divisorOfTuple X (ULift.{u} (Fin m)))).obj
              ((toSheafColours _).obj (hoObj A))),
            IsUniversalInvariant (fun m => (N m).onArrows fun σ =>
              colourPullback_of_comp (tuplesDiagonal_divisorOfTuple σ)) τ ∧
            ∀ m : ℕ, 2 * curveGenus X < m → IsZerosCoefficient i c₁ c₂ c₃ ψ₀ (N m) T
              (μ P.toBorelTorus.twoRho * m + q₀) (sheafClass M) := by
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k (AddMonoidAlgebra k ℤ)
    (isEquivalence_toAnimated k) ηL
  obtain ⟨L₁, hL₁, hL₂⟩ := Tori.exists_standardLine hηL
  have hχ₁ : toSkeleton χ = Prestack.sheafClass L₁ := IsRepresentationClass.unique hηL hχ
    (hL₂ _ (isWeightLine_characterComodule _))
  obtain ⟨E, hE⟩ := exists_weightClass hηL
  let u := E.toHomUnits (.ofAdd (-1))
  have hc₁ : IsRepresentationClass ηL _ (u : SheafClasses BL) :=
    hE _ _ (isWeightLine_characterComodule
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) (-1 : ℤ)))
  have hc₀ : (u : SheafClasses BL) * toSkeleton χ = 1 := by
    rw [IsRepresentationClass.unique hηL hχ (hE 1 _ (isWeightLine_characterComodule _))]
    exact (map_mul E _ _).symm.trans (map_one E)
  have := hGd.1
  have := (isReductive_addMonoidAlgebra k ℤ).1
  have hV := isPerfectArtinStack_localSystems (X := X) hGd hη
  obtain ⟨b, β, D, A₀, t, hβ, hA₀, ht₁⟩ := exists_functionDegrees_cone (X := X) hGd hη hηL hl hl₀ hd
    hdμ hlμ hf hc₁ hα
  obtain ⟨K, hK, hS₁⟩ := exists_kernel_isUniversalInvariant hηL hL₁ π (hχ₁ ▸ hc₀) hV
    (isPerfectArtinStack_localSystems (isReductive_addMonoidAlgebra k ℤ) hηL)
  obtain ⟨M, r, c₁, c₂, rt, i, F₀, ψ₀, q₀, hM, hr, hc₂, hc₁, hcμ, hF₀, hψ₀, h⟩ :=
    exists_isZerosCoefficient_directImage hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' hl hd hdμ hηL
      hf hc₁ D π
  refine ⟨M, K, r, c₁, c₂, rt, i, F₀, ψ₀, q₀, hM, fun κ _ => (hK κ).trans (by rw [hχ₁]), hr, hc₂,
    hc₁, hcμ, hF₀, hψ₀, fun N₀ => ?_⟩
  obtain ⟨ν, c₃, hν, hc₃, hcν, h⟩ := h N₀
  refine ⟨ν, c₃, hν, hc₃, hcν, fun T A hA => ?_⟩
  choose N α' hN hN' using fun m : ℕ => ActedSheaf.exists_directImage
    (s := fun σ : Equiv.Perm (ULift.{u} (Fin m)) => tuplesDiagonal X σ)
    (fun σ τ => (tuplesDiagonal_comp X τ σ).symm) hV
      (D.timesAtPoint π ((toSheafColours _).obj (hoObj (c.app _ T.as.as))) m)
  obtain ⟨τ, hτ⟩ := hS₁ D ht₁ _ N hN hN' (P := (toSheafColours _).obj (hoObj A))
    (by rw [hA₀]; exact hA)
  exact ⟨N, τ, hτ, fun m hm => h T m hm (N m) (hN m) (hN' m)⟩

end SatakeTheory.MainEquivalence

end
