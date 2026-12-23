import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.ConeVectors
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ConstantValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepTuples
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.VectorImages
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.ConstantPoints

/-!
# Sections with values in crystals near the bundles of large degree

Let a half-twisted crystal be zero near those bundles of a degree linear in `n` that do not come
from a Levi subgroup. For large `n` the sections of the value of an irreducible representation at a
point, times the value of the Langlands functor at this crystal, are the functions of degree `n` at
the point on the local systems of a cone of highest weight vectors, times this value. So the maps
from the value of the dual representation are the products with the image of a vector on the cone.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_bijective_parts`: functions on the cone.
* `SatakeTheory.MainEquivalence.exists_forall_bijective_imageVector`: vectors on the cone.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory AlgebraicGeometry Simplicial Opposite SSet InfinityCat
open DerivedGeometry LanglandsTheory
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
open ClassicalLanglands HopfAlgebra SatakeTheory.DerivedFoundations SatakeTheory.Parabolic
open SatakeTheory.CoarseFunctor PositiveGradedBialgebra _root_.MainEquivalence
open LanglandsTheory.BunPicard (inducedFunctor)
open SatakeTheory.Tori (entryPoint)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

section Pullbacks

variable {k : Type u} [Field k] [CharZero k] {Y Y' W : Prestack k} (p : Y ≅ Y') {y : Y ⟶ W}
  {y' : Y' ⟶ W} (h : p.hom ≫ y' = y) {M N : sheafColours W}

include h

/-- Identities after inverse image along an isomorphism. -/
theorem map_eq_eqToHom_of_iso {m : M ⟶ N} (hm : ∃ e, (colourPullback y).map m = eqToHom e) :
    ∃ e, (colourPullback y').map m = eqToHom e := by
  obtain ⟨e, hm⟩ := hm
  have h₁ := colourPullback_of_comp ((Iso.inv_comp_eq p).2 h.symm)
  have h₂ := Functor.congr_hom h₁.symm m
  rw [Functor.comp_map, hm, eqToHom_map, eqToHom_trans, eqToHom_trans] at h₂
  exact ⟨_, h₂⟩

/-- Sections of inverse images along an isomorphism. -/
theorem bijective_comp_map_of_iso {m : M ⟶ N}
    (hm : Function.Bijective fun g : 𝟙_ _ ⟶ (colourPullback y').obj M =>
      g ≫ (colourPullback y').map m) :
    Function.Bijective fun g : 𝟙_ _ ⟶ (colourPullback y).obj M => g ≫ (colourPullback y).map m := by
  let P := colourPullback p.hom
  have : P.IsEquivalence :=
    SatakeTheory.Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso _)
  have h₁ := colourPullback_of_comp h
  let φ (A : sheafColours W) : (𝟙_ _ ⟶ (colourPullback y').obj A) ≃
      (𝟙_ _ ⟶ (colourPullback y).obj A) :=
    (Functor.FullyFaithful.ofFullyFaithful P).homEquiv.trans
      ((Functor.Monoidal.εIso P).symm.homCongr (eqToIso (Functor.congr_obj h₁ A)))
  refine (Function.Bijective.of_comp_iff _ (φ M).bijective).1 ?_
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp ((φ N).bijective.comp hm)
  have h₂ := Functor.congr_hom h₁ m
  rw [Functor.comp_map] at h₂
  simp [φ, P, h₂]

end Pullbacks

/-- The inverse of the class of the standard line. -/
theorem exists_mul_sheafClass_eq_one {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {BL : Prestack k} {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
    (hη : IsClassifyingStack k _ η) {c : (SheafClasses BL)ˣ}
    (hc : IsRepresentationClass η (degreeZero (characterComodule (AddMonoidAlgebra.single (-1 : ℤ)
      (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (c : SheafClasses BL)) :
    ∃ M : (QCoh BL : SSet.{u + 1}) _⦋0⦌, IsGeneratingLineBundle BL M ∧
      (c : SheafClasses BL) * Prestack.sheafClass M = 1 := by
  obtain ⟨M, hM, hM'⟩ := Tori.exists_standardLine hη
  obtain ⟨E, hE⟩ := exists_weightClass hη
  have h₀ (n : ℤ) := hE n _ (isWeightLine_characterComodule
    (AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) n))
  have h := hM' _ (isWeightLine_characterComodule
    (AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) (1 : ℤ)))
  have h₁ := IsRepresentationClass.unique hη hc (h₀ (-1))
  have h₂ := IsRepresentationClass.unique hη h (h₀ 1)
  exact ⟨M, hM, h₁ ▸ h₂ ▸ (map_mul E _ _).symm.trans (map_one E)⟩

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

attribute [local instance] preadditiveColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H Λ Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG BL : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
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
  {t : ℤ} (ht : Scheme.Modules.HasLineDegree X.hom θ t)
  {Z : Prestack k} {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction (graphHom
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l))
      g)))).animatedPoints ⟶ Z.obj} {f : Z ⟶ prod BG BL}
  (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)

section Functions

variable {x₀ : (algSpec (.of k)).obj (op (.of k k)) ⟶ X}
  (p : point k ≅ schemeDeRham ((algSpec (.of k)).obj (op (.of k k))))
  {x : point k ⟶ tuplesDeRham X PUnit.{u + 1}}
  (hx : ∀ ι : Type u, p.hom ≫ _root_.MainEquivalence.tupleMap (fun _ : ι => x₀) =
    x ≫ tuplesDiagonal X fun _ => default)
  {e : (SheafClasses BL)ˣ} (he : IsRepresentationClass ηL (degreeZero (characterComodule
    (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
      (e : SheafClasses BL))
  {A₀ : qcohHo.obj (op (localSystems X (prod BG BL)))}
  {α₀ : (sheafPullback (localSystemsMap X f)).obj A₀ ⟶ Tori.unitSheaf (localSystems X Z)}
  (hα₀ : ∀ N, Function.Bijective fun φ : N ⟶ A₀ =>
    (sheafPullback (localSystemsMap X f)).map φ ≫ α₀)

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' hl hl₀ hd hdμ hlμ hηL ht hf p hx he hα₀

/-- **Functions of large degree with values in a crystal**: the sections of the value of a
representation at a point, times the value at a half-twisted crystal, if this crystal is zero near
those bundles of the degree that do not come from the Levi subgroup. -/
theorem exists_forall_bijective_parts (a : ℤ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {U : ObjectProperty (bunStack X (hopfGroup k H)).obj},
      (bunStack X (hopfGroup k H)).IsOpenPart U →
      (∀ {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.toBorelTorus.borel},
        (∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) →
        ∀ {V : BunPoint X P.toBorelTorus.torusGroup}, (∀ χ, HasFibreDegree
          (V.torsor.associatedBundle (FDComod.character k χ)) ((t • ∑ᶠ β ∈
            P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ) - n • μ.toAddMonoidHom) χ)) →
        ∀ E : BundlesOfType X (groupMap r) V, Function.Bijective (algebraMap k E.right.algebra) →
          ¬ U ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E.right) →
            ∃ W : BunPoint X (leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom).borelGroup,
              Nonempty (E.right ≅ (inducedFunctor X (groupMap
                (leviBorelInclusion P.toBorelTorus hG μ.toAddMonoidHom))).obj W)) →
      ∀ T, (halfTwistedTStructure hG L).le a T → vanishingHalfTwisted L U T →
        ∀ {A : qcohHo.obj (op (prod BG BL))} {w : (sheafPullback f).obj A ⟶ Tori.unitSheaf Z}
          (_ : IsDegreePart f (prod.fst BG BL)
            (pullbackClass (prod.snd BG BL) ((e ^ n : (SheafClasses BL)ˣ) : SheafClasses BL)) w)
          {𝒱 : sheafColours BG} {χ : sheafColours BL}
          (_ : toSkeleton χ * ((e ^ n : (SheafClasses BL)ˣ) : SheafClasses BL) = 1)
          (ψ : (colourPullback (prod.fst BG BL)).obj 𝒱 ≅
            (toSheafColours _).obj A ⊗ (colourPullback (prod.snd BG BL)).obj χ)
          {s : (sheafPullback (evaluationAt (x ≫ entryPoint X default) (prod BG BL))).obj A ⟶ A₀}
          (_ : (sheafPullback (localSystemsMap X f)).map s ≫ α₀ =
            pullFunctions (evaluationAt_comp X x default f) w)
          {ψ' : (colourPullback (localSystemsMap X (prod.fst BG BL))).obj
              ((colourPullback (evaluationAt (x ≫ entryPoint X default) BG)).obj 𝒱) ⟶
            (toSheafColours _).obj ((sheafPullback (evaluationAt (x ≫ entryPoint X default)
              (prod BG BL))).obj A) ⊗ (colourPullback (localSystemsMap X (prod.snd BG BL))).obj
                ((colourPullback (evaluationAt (x ≫ entryPoint X default) BL)).obj χ)}
          (_ : IsProductImage (colourPullback (evaluationAt (x ≫ entryPoint X default)
            (prod BG BL))) ψ.hom ψ'),
          Function.Bijective fun g : 𝟙_ (sheafColours (localSystems X BG)) ⟶
              (colourPullback (evaluationAt (x ≫ entryPoint X default) BG)).obj 𝒱 ⊗
                (toSheafColours _).obj (hoObj (c.app _ T.as.as)) =>
            (colourPullback (localSystemsMap X (prod.fst BG BL))).map g ≫
              Functor.OplaxMonoidal.δ _ _ _ ≫ (ψ' ≫ (toSheafColours _).map s ▷ _) ▷
                (colourPullback (localSystemsMap X (prod.fst BG BL))).obj
                  ((toSheafColours _).obj (hoObj (c.app _ T.as.as))) := by
  obtain ⟨π, -⟩ := exists_isTrivialTorsorPoint k (AddMonoidAlgebra k ℤ)
    (isEquivalence_toAnimated k) ηL
  obtain ⟨L₁, hL₁, hL₂⟩ := exists_mul_sheafClass_eq_one hηL he
  obtain ⟨hΓ, hΓ'⟩ := isReductive_tensorProduct hGd (isReductive_addMonoidAlgebra k ℤ)
  have := hGd.1
  have := hΓ.1
  have : Algebra.FiniteType k (Hd ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := Hd) ‹_› inferInstance
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  have hη₂ := isClassifyingStack_productClassifyingMap hη hηL
  have hV := isPerfectArtinStack_localSystems (X := X) hGd hη
  -- the functions on the cone
  obtain ⟨b, β, D, τ₀, hβ, hτ₀, hτ₀'⟩ := exists_functionDegrees_localSystems (X := X) hGd hη hηL hl
    hl₀ hd hdμ hlμ hf he hα₀
  obtain ⟨n₀, hn₀⟩ := exists_forall_bijective_constantTuple hθ hθω hG hGd hdual hη hL hS hcoeff hc
    hc' hl hd hdμ hηL ht hf he D π a
  refine ⟨n₀ + 1, fun n hn U hU hEU T hT hUT => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- the sheaves on tuples
  choose N γ hγ hγ' using fun m : ℕ => ActedSheaf.exists_directImage
    (s := fun σ : Equiv.Perm (ULift.{u} (Fin m)) => tuplesDiagonal X σ)
    (fun σ τ => (tuplesDiagonal_comp X τ σ).symm) hV
      (D.timesAtPoint π ((toSheafColours _).obj (hoObj (c.app _ T.as.as))) m)
  obtain ⟨Q, τ, hτ, hQ⟩ := exists_isUniversalInvariant_constantTuples hη₂ hΓ
    (isPerfectArtinStack_localSystems hΓ hη₂) hη hGd hV D hf.isUniversalMapTo.2.1
      hf.leftFibrations_points (hf.isAffineMorphism hη₂) hηL hL₁ π hL₂ hα₀ hτ₀ hτ₀' _ N hγ hγ'
  obtain ⟨h₁, h₂⟩ := hQ m (fun _ => default) x
  exact @h₂ (bijective_comp_map_of_iso p (hx _) (hn₀ _ (by omega) hU hEU T hT hUT hγ hγ' hτ p
    fun σ => map_eq_eqToHom_of_iso p (hx _) (h₁ σ)))

end Functions

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
  {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
  (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
    (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α)
  {Γ : ColoursQCoh hm (localSystems X (prod BG BL)) ⥤ ColoursQCoh hm (localSystems X BG)}
  (aΓ : pullbackColourMap hm (localSystemsMap X (prod.fst BG BL)) ⊣ Γ)
  [∀ M N, IsIso (aΓ.projectionMapRight M N)]
  -- the multiples of the highest weight
  {V : ℕ → FDComod.{u, u} k Hd} [∀ n, Simple (V n)] {𝒱 : ℕ → ColoursQCoh hm BG}
  (h𝒱 : ∀ n, IsRepresentationClass η (degreeZero (V n)) (toSkeleton (𝒱 n)))
  {χ : ℕ → ColoursQCoh hm BL} (hχ : ∀ n : ℕ, IsRepresentationClass ηL
    (degreeZero (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
      (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (toSkeleton (χ n)))
  (x : point k ⟶ schemeDeRham X)

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' hl hl₀ hd hdμ hlμ hηL ht hf hα h𝒱 hχ

/-- **Products with the image of a vector on the cone** are the maps from the value of a
representation of large highest weight at a point to the value at a half-twisted crystal, if this
crystal is zero near those bundles of the degree that do not come from the Levi subgroup. -/
theorem exists_forall_bijective_imageVector (a : ℤ) :
    let v := pullbackColourMap hm (evaluationAt x BG)
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj
        ((pullbackColourMap hm (prod.snd BG BL)).obj (χ n) ⊗
          (pullbackColourMap hm (prod.fst BG BL)).obj (𝒱 n))}, κ ≠ 0 →
      ∀ {j : 𝟙_ _ ⟶ 𝓜 ⊗ _}, (pullbackColourMap hm (localSystemsMap X f)).map j ≫
          functionsMap α _ = Functor.OplaxMonoidal.η (pullbackColourMap hm (localSystemsMap X f)) ≫
            valueVector x κ →
      ∀ {U : ObjectProperty (bunStack X (hopfGroup k H)).obj},
        (bunStack X (hopfGroup k H)).IsOpenPart U →
        (∀ {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.toBorelTorus.borel},
          (∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) →
          ∀ {V : BunPoint X P.toBorelTorus.torusGroup}, (∀ χ, HasFibreDegree
            (V.torsor.associatedBundle (FDComod.character k χ)) ((t • ∑ᶠ β ∈
              P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ) - n • μ.toAddMonoidHom) χ)) →
          ∀ E : BundlesOfType X (groupMap r) V, Function.Bijective (algebraMap k E.right.algebra) →
            ¬ U ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E.right) →
              ∃ W : BunPoint X (leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom).borelGroup,
                Nonempty (E.right ≅ (inducedFunctor X (groupMap
                  (leviBorelInclusion P.toBorelTorus hG μ.toAddMonoidHom))).obj W)) →
        ∀ T, (halfTwistedTStructure hG L).le a T → vanishingHalfTwisted L U T →
          Function.Bijective fun g : v.obj (𝒱 n) ⟶ (CoarseFunctor.toColours hm _).obj
              ((StableHomotopy.map (isStableCategory_halfTwisted L)
                (isStableCategory_qcoh (localSystems X BG)) c).obj T) =>
            imageVector (pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))) aΓ
              (j ≫ 𝓜 ◁ (exteriorIso (evaluationIso x (prod.fst BG BL))
                (evaluationIso x (prod.snd BG BL)) (χ n) (𝒱 n)).hom) ≫ _ ◁ g := by
  intro v
  obtain ⟨E, hE⟩ := exists_weightClass hηL
  let e := E.toHomUnits (.ofAdd (-1))
  have he : IsRepresentationClass ηL _ (e : SheafClasses BL) :=
    hE _ _ (isWeightLine_characterComodule
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) (-1 : ℤ)))
  have he' (n : ℕ) : toSkeleton (χ n) * ((e ^ n : (SheafClasses BL)ˣ) : SheafClasses BL) = 1 := by
    rw [IsRepresentationClass.unique hηL (hχ n) (hE n _ (isWeightLine_characterComodule _)),
      ← map_pow]
    refine (map_mul E _ _).symm.trans ((congrArg E ?_).trans (map_one E))
    rw [← ofAdd_nsmul, ← ofAdd_add]
    simp
  obtain ⟨hΓ, hΓ'⟩ := isReductive_tensorProduct hGd (isReductive_addMonoidAlgebra k ℤ)
  have := hΓ.1
  have : Algebra.FiniteType k (Hd ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := Hd) ‹_› inferInstance
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  have haf := isAffineMorphism_localSystemsMap (X := X) hf.leftFibrations_points
    (hf.isAffineMorphism (isClassifyingStack_productClassifyingMap hη hηL))
  obtain ⟨A₀, α₀, hα₀⟩ := exists_functions_of_isAffineMorphism haf
  obtain ⟨x₀, p, x', rfl, hp⟩ := exists_tupleMap_eq x
  obtain ⟨n₀, hn₀⟩ := exists_forall_bijective_parts hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' hl
    hl₀ hd hdμ hlμ hηL ht hf p hp he hα₀ a
  refine ⟨n₀, fun n hn κ hκ j hj U hU hEU T hT hUT => ?_⟩
  obtain ⟨𝒱', ⟨_⟩⟩ := exists_exactPairing_sheaf hη (h𝒱 n)
  let _ : ExactPairing 𝒱' (𝒱 n) := BraidedCategory.exactPairing_swap _ _
  have h₃ := he' n
  rw [← zpow_natCast] at h₃
  obtain ⟨A, ψ, w, hw, hv⟩ := exists_isDegreePart_mateVector (𝒱' := 𝒱') hGd hη hηL hl hf he (h𝒱 _)
    h₃ hκ
  rw [zpow_natCast] at hw
  exact bijective_imageVector_of_isProductImage x' (hasPerfectFibres_of_isAffineMorphism haf) hα aΓ
    hv hj hα₀ fun hs _ hψ' => hn₀ n hn hU hEU T hT hUT hw (he' n) ψ hs hψ'

end SatakeTheory.MainEquivalence
