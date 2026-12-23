import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ClassesAlong
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.CoefficientsOfDegreeTwo
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.FunctionalSections
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.VanishingCoefficients
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.NilpotentSections
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.PoincareDuality
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.TraceFunctionals
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.OfficialEigenvalues

/-!
# Singular support of sheaves on which the universal derivation acts

Let an operator on a coherent sheaf on local systems continue the universal derivation of
representations at a point of a curve.  If tensor products of the sheaf with representations at the
point have no endomorphisms of high degree, its singular support is nilpotent.

A point of the singular support gives eigenvalues of the operators at this point.  They come from a
horizontal section of the coadjoint bundle, nilpotent at the point of the curve, so everywhere.

## Main results

* `SatakeTheory.MainEquivalence.exists_nilpotentSection`: the section.
* `SatakeTheory.MainEquivalence.functionalPoint_mem_nilpotentSupport_of_continuesDerivation`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite AlgebraicGeometry DerivedGeometry
  InfinityCat DerivedGeometry.Prestack CommDGAlgCat DerivedGeometry.DG LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori SatakeTheory.CoarseFunctor HopfAlgebra
open SSet (hoObj Quasicategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Maps with coefficients are linear in these. -/
def withCoefficientsLinear (k : Type*) {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D] [Semiring k]
    [Linear k D] [MonoidalLinear k D] (W : C ⥤ D) [W.Monoidal] {V M E : C} (b : V ⟶ M ⊗ E) (L : D) :
    (W.obj E ⟶ L) →ₗ[k] (W.obj V ⟶ W.obj M ⊗ L) where
  toFun := withCoefficients W b
  map_add' κ κ' := by simp [withCoefficients]
  map_smul' r κ := by simp [withCoefficients]

/-- The slice under a point over the ground field has a point. -/
theorem nonempty_point_pointSlice {k : Type u} [Field k] {Y : Prestack k} {σ : Y.points _⦋0⦌}
    {K : CommAlgCat.{u} k} (hK : Function.Bijective (algebraMap k K))
    (hσ : Y.proj.app _ σ = constantVertex K) : Nonempty (point k ⟶ pointSlice Y σ) := by
  have h : IsStronglyInitial (constantVertex K) := isStronglyInitial_constantVertex hK
  obtain ⟨r, hr, -⟩ := (pointSlice Y σ).property.exists_map_of_isStronglyInitial (point k).proj h
    (pointSlice.identityPoint Y σ) ((proj_identityPoint Y σ).trans hσ)
  exact ⟨ObjectProperty.homMk (Over.homMk r hr)⟩

attribute [local instance] preadditiveColours hasShiftColours monoidalPreadditiveColours
  linearColours monoidalLinearColours

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}
  {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (QCohTensor BG : SSet.{u + 1})}
  (hη : IsClassifyingStack k H η) (hG : IsRealisation η G)
  {w : NaturalDerivation (𝟭 (FDComod.{u, u} k H)) (coadjointComodule k H)}
  {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}} {F : sheafColours (tuplesDeRham X PUnit.{u + 1})}
  {ℓ : sheafColours (point k)} {τ : 𝟙_ _ ⟶ F} {χ : F ⟶ (constantColour _).obj ℓ}
  (hℓ : Nonempty (ℓ ≅ (MainEquivalence.toColours _).obj ((hoObj (structureSheaf (point k)) :
    StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)))
  (hz : IsPointClass z τ χ)
  {γ : (ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H) ⟶
    (LanglandsSpectral.colourPullback (forgetTuple X BG PUnit)).obj (pointCoefficients z ℓ
      ((ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H)))}
  (hγ : IsPointGysin z τ χ γ) {M : ColoursQCoh hm (localSystems X BG)}
  {b : M ⟶ M ⊗ pointCoefficients z ℓ
    ((ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H))}
  (hb : ContinuesDerivation hG.sheaves w γ b)
  (hb' : ∀ U {N : ColoursQCoh hm (localSystems X BG)} (_ : N ≅ (pullbackColourMap hm
    (pointSection _ z)).obj ((ColourProduct.pointValues X hG.sheaves).obj U) ⊗ M),
      ∃ n : ℤ, ∀ i, n < i → ∀ f : N ⟶ N⟦i⟧, f = 0) {K : CommAlgCat.{u} k}
  (hK : Function.Bijective (algebraMap k K)) {σ : (localSystems X BG).points _⦋0⦌}
  (hσ : (localSystems X BG).proj.app (op ⦋0⦌) σ = constantVertex K)
  (hM : HasVectorsFrom (Set.range fun i : ℤ => (MainEquivalence.toColours _).obj
    ((hoObj (structureSheaf (localSystems X BG)))⟦i⟧)) (fun _ g => IsOperatorOn
      (fun U => withCoefficients (ColourProduct.pointValues X hG.sheaves) (w.app U) γ) g)
    (pullbackColourMap hm (pointSlice.toBase _ σ)) M)

include hη hz hγ hb hb' hM hℓ hK hσ

/-- **Eigenvalues come from a section** of the coadjoint bundle, nilpotent at a point of the curve:
let a functional on the coefficients vanish where the operators do, and take the nilpotent matrices
of operators to nilpotent matrices. -/
theorem exists_nilpotentSection {L : ColoursQCoh hm (pointSlice (localSystems X BG) σ)}
    (hL : Nonempty (L ≅ (𝟙_ _)⟦(2 : ℤ)⟧)) {A : Module.Dual k ((pullbackColourMap hm
      (pointSlice.toBase _ σ)).obj (pointCoefficients z ℓ _) ⟶ L)}
    (hA : ∀ e, withCoefficients (pullbackColourMap hm (pointSlice.toBase _ σ)) b e = 0 → A e = 0)
    (hA' : ∀ {Z} {N : ℕ} {i : Fin N → (_ ⟶ Z)} {p : Fin N → (Z ⟶ _)} (_ : ∑ a, p a ≫ i a = 𝟙 Z)
      {φ : Z ⟶ Z ⊗ L} {n : ℕ} (_ : coefficientPow φ n = 0) {e : Fin N → Fin N → (_ ⟶ L)}
      (_ : ∀ a a', i a ≫ φ ≫ p a' ▷ L =
        withCoefficients (pullbackColourMap hm (pointSlice.toBase _ σ)) b (e a a')),
        IsNilpotent (Matrix.of fun a a' => A (e a a')))
    {g : schemeDeRham X ⟶ tuplesDeRham X PUnit.{u + 1}} (hg : g ≫ entryPoint X PUnit.unit = 𝟙 _)
    (hg' : entryPoint X PUnit.unit ≫ g = 𝟙 _) :
    ∃ s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.map (pointSlice.toBase _ σ) (𝟙 _))).obj
        ((pullbackColourMap hm (restrictToTuple X BG PUnit.{u + 1} ≫
          entryValue X BG PUnit.unit)).obj (hG.sheaves.obj (coadjointComodule k H))),
      (∀ e, s ≫ mapOnFamily (pointSlice.toBase _ σ) γ ≫
        (pullbackColourMap hm (prod.fst _ _)).map e = 0 → A e = 0) ∧
      ∃ x : point k ⟶ prod (pointSlice (localSystems X BG) σ) (schemeDeRham X),
        ∀ {V : FDComod.{u, u} k H} (t : coadjointComodule k H ⊗ V ⟶ V),
          IsNilpotent (End.of ((pullbackColourMap hm x).map (sectionMap (W := hG.sheaves ⋙
            pullbackColourMap hm (prod.map (pointSlice.toBase _ σ) (𝟙 _) ≫ universalMap X BG))
              (systemVector (pointSlice.toBase _ σ) hg s) t))) := by
  have hS := isPointwiseEquivalence_toPoint_slice hK hσ
  obtain ⟨p⟩ := nonempty_point_pointSlice hK hσ
  have hM' : @HasVectorsFrom _ _ _ _ _ _ (additiveColours _) _ (Set.range fun i : ℤ =>
      (MainEquivalence.toColours _).obj ((hoObj (structureSheaf (localSystems X BG)))⟦i⟧))
        (fun _ g => IsOperatorOn
          (fun U => withCoefficients (ColourProduct.pointValues X hG.sheaves) (w.app U) γ) g)
        (pullbackColourMap hm (pointSlice.toBase _ σ)) _ M := by
    rw [additiveColours_eq (hm := hm)]
    exact hM
  have hE : toSkeleton ((pullbackColourMap hm (prod.map (pointSlice.toBase _ σ) (𝟙 _))).obj
      ((ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H))) ∈ bundleClasses _ :=
    toSkeleton_colourPullback _ ((ColourProduct.pointValues X hG.sheaves).obj _) ▸
      pullbackClass_mem_bundleClasses _ (toSkeleton_colourPullback _ (hG.sheaves.obj _) ▸
        pullbackClass_mem_bundleClasses _ (mem_bundleClasses_of_isRepresentationClass hη
          (hG.isRepresentationClass_sheaves _)))
  have hγ' : IsPointGysin z τ χ (mapOnFamily (hm := hm) (pointSlice.toBase _ σ) γ ≫
      (pullbackColourMap hm (prod.fst _ _)).map (pointCoefficientsIso z ℓ (pointSlice.toBase _ σ)
        ((ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H))).hom) := by
    obtain ⟨e, he⟩ := pullbackSquare_hom_app hm (prod.map_fst (pointSlice.toBase _ σ)
      (𝟙 (tuplesDeRham X PUnit.{u + 1}))).symm (pointCoefficients z ℓ
        ((ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H)))
    refine Eq.mpr (congrArg (IsPointGysin z τ χ) ?_) (hγ.baseChange (pointSlice.toBase _ σ))
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) he))
  obtain ⟨s, hs, a, ha, has⟩ := IsPointGysin.exists_section hz hS hE (pointCoefficientsIso z ℓ
    (pointSlice.toBase _ σ) _) hγ' hℓ hL A fun e he => hA e (by
      have hv := hb.eq_zero (hm := hm) (σ := pointSlice.toBase _ σ) (κ := e) ?_ hM'
      · exact hv.trans (by rw [additiveColours_eq (hm := hm)])
      · exact he.trans (by rw [additiveColours_eq (hm := hm)]))
  exact ⟨s, hs, _, isNilpotent_systemVector hη hG p hS hℓ hb' hL hA' ha has hg hg'⟩

/-- **The singular support is nilpotent**: a point of the support of a coherent value lies on the
global nilpotent cone. -/
theorem functionalPoint_mem_nilpotentSupport_of_continuesDerivation
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (hw : w.IsUniversal)
    {x : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (hx : M = (CoarseFunctor.toColours hm (localSystems X BG)).obj (hoObj x)) (hKf : IsField K)
    (y : (smoothPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌)
    [Algebra.FiniteType k (zeroHomology
      (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1)]
    (hR : (differentials (algebraOf ((dgPoints.algebra (localSystems X BG)).app _
      y.1)).1).IsPerfectOfTorAmplitude 0 1)
    (hy : (dgPoints.algebra (localSystems X BG)).app _ y.1 =
      algebraVertex (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)))
    {h : hoObj y.1.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong h θ)
    {N : SemifreeModule (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1.obj}
    (hN : (Prestack.pointValue hy).app _ x =
      moduleObject (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)) N)
    (hNc : N.toDGModule.IsCoherent)
    (Λ : singularityFunctionals
      (θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1 →+* K)) :
    haveI : IsDomain K := IsField.isDomain hKf
    functionalPoint (θ : zeroHomology
      (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1 →+* K) Λ ∈ residueSupport N →
      functionalPoint (θ : zeroHomology
        (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1 →+* K) Λ ∈
          nilpotentSupport X H η y := by
  intro hΛ
  subst hx
  have hKd : IsDomain K := hKf.isDomain
  obtain ⟨F₀⟩ := FreeGenerators.nonempty_of_isSemifree
    (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).2
  have hS := isPointwiseEquivalence_toPoint_slice hK hσ
  let L : ColoursQCoh hm (pointSlice (localSystems X BG) σ) := (𝟙_ _)⟦(2 : ℤ)⟧
  have hL : Nonempty (L ≅ (𝟙_ _)⟦(2 : ℤ)⟧) := ⟨Iso.refl _⟩
  have := hH.isSemisimple_comod
  have := hG.additive_sheaves
  have hB (κ κ' : (pullbackColourMap hm (pointSlice.toBase _ σ)).obj (pointCoefficients z ℓ
      ((ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H))) ⟶ L) :=
    hb.coefficientsCommute (hm := hm) (σ := pointSlice.toBase _ σ) (κ := κ) (κ' := κ') (fun U =>
      hw.reachesLieAlgebra.coefficientsCommute_of_shift hη (hG.isRepresentationClass_sheaves _)
        (fun K hK => subsingleton_hom_shift hm X hS hK (by norm_num)) (Iso.refl L) (Iso.refl L)
          κ κ' U) (by
            rw [additiveColours_eq (hm := hm)]
            exact hM)
  have := isIso_entryPoint X
  have hg : inv (entryPoint X PUnit.unit) ≫ entryPoint X PUnit.unit = 𝟙 _ := IsIso.inv_hom_id _
  have hκ := exists_isClassAlong hH hη hG hK hw hℓ hz hγ hb hM hL hg
  obtain ⟨A, hA₀, hA₁, hA₂⟩ := exists_officialEigenvalues hK hσ hR hy F₀ hh hN hNc hKd Λ hΛ hL
    (withCoefficientsLinear k (pullbackColourMap hm (pointSlice.toBase _ σ)) b L) hB
      fun g d hd => (hκ d).imp fun _ h => h.1
  obtain ⟨s, hs, p, hp⟩ := exists_nilpotentSection hη hG hℓ hz hγ hb hb' hK hσ hM hL hA₀ hA₁ hg
    (IsIso.hom_inv_id _)
  refine functionalPoint_mem_nilpotentSupport_of_traces hm hH hη hG hKf hK hσ
    (systemVector (pointSlice.toBase _ σ) hg s) hp y F₀ hh (fun x => ?_) Λ fun g d hd he => ?_
  · obtain ⟨r, rfl⟩ := hK.2 x
    exact ⟨algebraMap k _ r, θ.commutes r⟩
  · obtain ⟨κ, hκ₁, hκ₂⟩ := hκ d
    exact hA₂ g d hd κ hκ₁ (hs κ (hκ₂ s he))

end SatakeTheory.MainEquivalence

end
