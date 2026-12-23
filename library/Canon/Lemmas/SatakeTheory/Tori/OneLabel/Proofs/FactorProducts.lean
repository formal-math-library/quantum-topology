import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.Proofs.LaumonTransform
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.SatakeColours
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.TransformAction

/-!
# Factors of colours multiply

For a torus, the colour of a character of the dual group under a Satake functor acts on untwisted
crystals by a factor from the curve.  Satake functors are monoidal, so the colour of a product of
characters acts like the colours of the two characters in turn, and its factor is the product of
their factors.

## Main definitions

* `SatakeTheory.Tori.IsColourFactor`: a sheaf on the curve is the factor by which a colour acts.

## Main results

* `SatakeTheory.Tori.tupleClass_of_isAction`: colours multiply crystals from the curve.
* `SatakeTheory.Tori.exists_isAction_mul`: colours of products of sheaves act in two steps.
* `SatakeTheory.Tori.exists_colourFactors`: the factors of the colours of characters form a
  homomorphism.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  LanglandsStatement.HeckeActionOperad LanglandsStatement.ModuleOperation
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj prodLift)
open DerivedGeometry.Prestack (sheafPullback pullbackClass sheafClass underlyingPullback
  SheafClasses QCoh)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.OneLabel

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

/-- Chains that shift the degrees do so for all degrees of their bundles. -/
theorem ShiftsDegrees.eq_add {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {r : ℕ}
    {f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)} {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {ρ : ModuleOperation.{u + 1}} {l : Fin r → ℤ}
    {a : (curveFibre X (hopfGroup k H) ρ).obj} (h : ShiftsDegrees H f X ρ l a)
    (hn : Nontrivial ((curveFibre X (hopfGroup k H) ρ).p.obj a)) {d d' : Fin r → ℤ}
    (hd : HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start ρ)).obj a))
    (hd' : HasDegrees (coordinate f) d' ((cutFunctor (finish ρ)).obj a)) : d' = d + l := by
  obtain ⟨d₀, h, h'⟩ := h
  obtain rfl := HasDegrees.eq hn h hd
  exact HasDegrees.eq hn hd' h'

/-- Crystals from the curve pull back to those at the tuples. -/
theorem pullbackClass_tuplePart {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {ι : Type u} {B V V' : ClassicalPrestack k}
    (F : V.toBasedCategory ⥤ᵇ V'.toBasedCategory) (a : V'.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (b : V'.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)
    (c : SheafClasses (tuplesDeRham X ι)) :
    pullbackClass (deRhamMap (F.comp (prodLift a b))) (pullbackClass (tuplePart B ι) c) =
      pullbackClass (deRhamMap (F.comp b) ≫ stackTuples X ι) c := by
  rw [Prestack.pullbackClass_pullbackClass, comp_prodLift, prodLift_tuplePart]

section Labels

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L) {n m : ℕ}

/-- Changes of labels of half-twisted crystals, after untwisting. -/
theorem tupleClass_labelPullback (φ : Fin n → Fin m)
    (M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1}) _⦋0⦌) :
    tupleClass (k := k) t ((labelPullback L φ).app _ M) = pullbackClass (deRhamMap
      (bundleRelabel _ fun i : ULift.{u} (Fin n) => ULift.up (φ i.down)))
        (tupleClass (k := k) t M) := by
  have h : sheafClass ((labelPullback L φ).app _ M).1 = pullbackClass (deRhamMap
      (ModuleFibre.relabel L fun i => ULift.up (φ i.down))) (sheafClass M.1) :=
    (Prestack.pullbackClass_sheafClass _ _).symm
  exact (congrArg _ h).trans ((pullbackClass_deRhamMap_comp (prodSection _ t) _ _).symm.trans
    ((congrArg (fun F => pullbackClass (deRhamMap F) (sheafClass M.1))
      (prodSection_comp_relabel _ _)).trans
        (pullbackClass_deRhamMap_comp _ (prodSection _ t) _)))

/-- A half-twisted crystal that is trivial after untwisting. -/
theorem exists_tupleClass_eq_one (n : ℕ) :
    ∃ M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1}) _⦋0⦌,
      tupleClass (k := k) t M = 1 := by
  obtain ⟨ν, -, hν⟩ := exists_halfTwistedProd t (pointsStack X (ULift.{u} (Fin n)))
  obtain ⟨M, -, hM⟩ := hν 1
  exact ⟨M, hM⟩

end Labels

section Factor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
  {r : ℕ} (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))

/-- `τ` is the factor by which a colour acts on crystals, along the chains that shift the degrees
by `l`. -/
def IsColourFactor (l : Fin r → ℤ) (τ : SheafClasses (tuplesDeRham X (ULift.{u} (Fin 1)))) : Prop :=
  ∀ {s : ℕ} (e : Fin 1 → Fin s) {V : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ
    (curveFibre X (hopfGroup k H) (mapOperation (colourAction.{u + 1} 0 e))).toBasedCategory),
    (∀ (v : V.obj) (d d' : Fin r → ℤ), Nontrivial (V.p.obj v) →
      HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj (F.obj v)) →
      HasDegrees (coordinate f) d' ((cutFunctor (finish _)).obj (F.obj v)) → d' = d + l) →
    pullbackClass (deRhamMap (F.comp ((trivialRoots t _).comp ((chainColour hG e).comp
      (discChain hL hG s))))) (sheafClass (discSheaf hL hv₀)) =
        pullbackClass (deRhamMap (F.comp (ModuleFibre.tupleFunctor X _ _)) ≫ stackTuples X _)
          (pullbackClass (tuplesDiagonal X fun i : ULift.{u} (Fin 1) => ULift.up (e i.down)) τ)

end Factor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
    (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG)
        ((SubOperation.toOperation σ).map (pushHom c)))))
  {c₀ : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject 0).points) :
    SSet.{u + 1}) _⦋0⦌} (hc₀ : c₀.1.1 = ⟨_, v₀, hv₀⟩)
  (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
  {r : ℕ} (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {l : Fin r → ℤ}
  (hV : ∀ (c : (actionFibre L e).obj) (d d' : Fin r → ℤ),
    Nontrivial ((actionFibre L e).p.obj c) →
    HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj
      ((forgetCurveRoots L _).obj c)) →
    HasDegrees (coordinate f) d' ((cutFunctor (finish _)).obj ((forgetCurveRoots L _).obj c)) →
    d' ≠ d + l → VanishesAt (hoObj (chainSheaf hG hv₀ (e := e))) c)

include hH hA hL hU hc₀ hV in
/-- Colours multiply crystals from the curve by their factor. -/
theorem tupleClass_of_isAction
    {M N : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌}
    (h : IsAction χ hχ e (SSet.const c₀ : Δ[0] ⟶ _) (SSet.const M ≫ crystalsToFibre hG s)
      (SSet.const N ≫ crystalsToFibre hG s))
    {σ τ : SheafClasses (tuplesDeRham X (ULift.{u} (Fin s)))}
    (hM : tupleClass (k := k) t M =
      pullbackClass (tuplePart (bunStack X (hopfGroup k H)) (ULift.{u} (Fin s))) σ)
    (hτ : pullbackClass (deRhamMap ((shiftInclusion H f X
        (mapOperation (colourAction.{u + 1} 0 e)) l).comp ((trivialRoots t _).comp
          ((chainColour hG e).comp (discChain hL hG s))))) (sheafClass (discSheaf hL hv₀)) =
      pullbackClass (deRhamMap ((shiftInclusion H f X
        (mapOperation (colourAction.{u + 1} 0 e)) l).comp (ModuleFibre.tupleFunctor _ _ _)) ≫
          stackTuples X _) τ) :
    tupleClass (k := k) t N =
      pullbackClass (tuplePart (bunStack X (hopfGroup k H)) (ULift.{u} (Fin s))) (σ * τ) := by
  have : Unique (ULift.{u} (Fin (0 + 1))) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  have key := pullbackClass_untwist_of_shift hH hG hv₀ hL hA hU hc₀ h f hV t
    (shiftInclusion H f X (mapOperation (colourAction.{u + 1} 0 e)) l)
    fun v _ _ hn hd hd' => v.property.eq_add hn hd hd'
  refine RankOne.injective_pullbackClass _
    (isEquivalence_dmodPullback_lastPair f (isStep_colourAction e) l) ?_
  have h₁ := pullbackClass_tuplePart
    (shiftInclusion H f X (mapOperation (colourAction.{u + 1} 0 e)) l)
      (cutFunctor (GlobalCut.start _)) (ModuleFibre.tupleFunctor X _ _) σ
  have h₂ := pullbackClass_tuplePart
    (shiftInclusion H f X (mapOperation (colourAction.{u + 1} 0 e)) l)
      (cutFunctor (finish _)) (ModuleFibre.tupleFunctor X _ _) (σ * τ)
  exact key.trans ((congrArg₂ (· * ·) ((congrArg _ hM).trans h₁) hτ).trans
    ((map_mul _ σ τ).symm.trans h₂.symm))

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
include hL hA in
/-- **The colour of a product of sheaves acts as those of the factors in turn** on crystals that
come from bundles without points. -/
theorem exists_isAction_mul {BG : Prestack k}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    {O O' O'' : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass O'' = sheafClass O * sheafClass O')
    (M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin 0))) : SSet.{u + 1}) _⦋0⦌) :
    ∃ N N' : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin 1))) : SSet.{u + 1}) _⦋0⦌,
      IsAction χ hχ id (SSet.const ((fibreMap S hS.choose _).app _
          ((fromSpreadSheaves X BG 0).app _ O)) : Δ[0] ⟶ _)
        (SSet.const ((labelPullback L Fin.elim0).app _ M) ≫ crystalsToFibre hG 1)
          (SSet.const N ≫ crystalsToFibre hG 1) ∧
      IsAction χ hχ id (SSet.const ((fibreMap S hS.choose _).app _
          ((fromSpreadSheaves X BG 0).app _ O')) : Δ[0] ⟶ _)
        (SSet.const N ≫ crystalsToFibre hG 1) (SSet.const N' ≫ crystalsToFibre hG 1) ∧
      IsAction χ hχ id (SSet.const ((fibreMap S hS.choose _).app _
          ((fromSpreadSheaves X BG 0).app _ O'')) : Δ[0] ⟶ _)
        (SSet.const ((labelPullback L Fin.elim0).app _ M) ≫ crystalsToFibre hG 1)
          (SSet.const N' ≫ crystalsToFibre hG 1) := by
  obtain ⟨w, hv, hv', hv''⟩ := exists_steps_of_sheafClass h
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have := hA.1
  have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject.{u + 1} 1)) : SSet.{u + 1}) := quasicategory_fibre _ _
  have := hR.1
  have : Quasicategory (fibre (automorphicFamily.proj k H X)
      (nerveEquiv.symm (heckeObject.{u + 1} 0).points) : SSet.{u + 1}) := quasicategory_fibre _ _
  have hSe (e) (he : IsCoCartesianEdge (representationFamily.proj X BG) e) :
      IsCoCartesianEdge (automorphicFamily.proj k H X) (S.app _ e) :=
    (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR _).2
      (hS.choose_spec.1 e ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge
        (isCoCartesianFibration_representationFamily X BG) _).1 he))
  have key {P : FactorisationOperad.{u + 1}} {f : steps 2 ⟶ P}
      {v : (fibre (representationFamily.proj X BG) (nerveEquiv.symm P) : SSet.{u + 1}) _⦋0⦌}
      (hv : Carries (K := Δ[0]) (representationFamily.proj X BG) f (SSet.const w) (SSet.const v)) :
      Carries (K := Δ[0]) (automorphicFamily.proj k H X) f
        (SSet.const ((fibreMap S hS.choose _).app _ w))
          (SSet.const ((fibreMap S hS.choose _).app _ v)) := by
    simpa only [SSet.const_comp] using hv.map hS.choose hSe
  have act (c : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject 0).points) :
      SSet.{u + 1}) _⦋0⦌)
      (A : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin 1))) : SSet.{u + 1}) _⦋0⦌) :
      ∃ N : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin 1))) : SSet.{u + 1}) _⦋0⦌,
        IsAction χ hχ id (SSet.const c : Δ[0] ⟶ _) (SSet.const A ≫ crystalsToFibre hG 1)
          (SSet.const N ≫ crystalsToFibre hG 1) := by
    obtain ⟨a, ha⟩ := exists_isAction hG hL hA id (SSet.const c : Δ[0] ⟶ _)
      (SSet.const A ≫ crystalsToFibre hG 1)
    obtain ⟨N, hN⟩ := exists_crystal hG a
    exact ⟨N, ha.of_areNaturallyEquivalent hA hR.1 (areNaturallyEquivalent_refl _)
      (areNaturallyEquivalent_refl _) hN⟩
  obtain ⟨N, h₁⟩ := act _ _
  obtain ⟨N', h₂⟩ := act _ N
  obtain ⟨N'', h₃⟩ := act _ _
  exact ⟨N, N', h₁, h₂, h₃.of_areNaturallyEquivalent hA hR.1 (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _)
      (h₁.convolve hG hL hA (key hv) (key hv') (key hv'')
        (carries_labelPullback hG hA Fin.elim0 M) h₂ h₃)⟩

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [IsSmoothProjectiveCurve X.hom] in
/-- Crystals from the curve are determined by their pullback to the bundles. -/
theorem injective_pullbackClass_tuplePart (ι : Type u) :
    Function.Injective (pullbackClass (tuplePart (X := X) (bunStack X (hopfGroup k H)) ι)) := by
  intro c d h
  have key (c : SheafClasses (tuplesDeRham X ι)) :
      pullbackClass (deRhamMap (prodLift ((pointsStack X ι).toFinal.comp
        (trivialBundle X (hopfGroup k H))) (BasedFunctor.id (pointsStack X ι).toBasedCategory)))
          (pullbackClass (tuplePart (bunStack X (hopfGroup k H)) ι) c) =
        pullbackClass (stackTuples X ι) c := by
    rw [Prestack.pullbackClass_pullbackClass, prodLift_tuplePart]
    rfl
  have := isIso_stackTuples X ι
  have h' := congrArg (pullbackClass (inv (stackTuples X ι)))
    ((key c).symm.trans ((congrArg _ h).trans (key d)))
  simpa only [Prestack.pullbackClass_pullbackClass, IsIso.inv_hom_id,
    RankOne.DerivedPoint.pullbackClass_id_apply] using h'

section Satake

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  (hT : Function.Injective P.torus)
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P Pd η S)
  (hu : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  {b : Fin r → Λ}
  (hb : ∀ i, P.torus (coordinate f i (.single 1 1)) = AddMonoidAlgebra.single (b i) 1)
  {ψ : Multiplicative (Module.Dual ℤ Λ) →* (SheafClasses BG)ˣ}
  (hψ : ∀ μ, ∃ (g : Hd) (hg : IsGroupLikeElem k g),
    Pd.torus g = AddMonoidAlgebra.single μ 1 ∧
      IsRepresentationClass η (degreeZero (characterComodule g hg)) (ψ (.ofAdd μ)).val)

include hH hA hU hT hS hu hb hψ in
/-- **The factors of the colours of characters are multiplicative.** -/
theorem IsColourFactor.eq_mul {μ μ' μ'' : Module.Dual ℤ Λ} (hμ : μ + μ' = μ'')
    {O O' O'' : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (entryValue X BG ⟨0⟩) (ψ (.ofAdd μ)).val)
    (hO' : sheafClass O' = pullbackClass (entryValue X BG ⟨0⟩) (ψ (.ofAdd μ')).val)
    (hO'' : sheafClass O'' = pullbackClass (entryValue X BG ⟨0⟩) (ψ (.ofAdd μ'')).val)
    {v v' v'' : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k} {hv hv' hv''}
    (h₀ : (S.app _ ((fromSpreadSheaves X BG 0).app _ O).1).1 = ⟨_, v, hv⟩)
    (h₀' : (S.app _ ((fromSpreadSheaves X BG 0).app _ O').1).1 = ⟨_, v', hv'⟩)
    (h₀'' : (S.app _ ((fromSpreadSheaves X BG 0).app _ O'').1).1 = ⟨_, v'', hv''⟩)
    {τ τ' τ'' : SheafClasses (tuplesDeRham X (ULift.{u} (Fin 1)))}
    (h : IsColourFactor hG hv hL t f (fun i => -μ (b i)) τ)
    (h' : IsColourFactor hG hv' hL t f (fun i => -μ' (b i)) τ')
    (h'' : IsColourFactor hG hv'' hL t f (fun i => -μ'' (b i)) τ'') : τ'' = τ * τ' := by
  obtain ⟨M, hM⟩ := exists_tupleClass_eq_one t 0
  have hM₁ : tupleClass (k := k) t ((labelPullback L (Fin.elim0 : Fin 0 → Fin 1)).app _ M) =
      pullbackClass (tuplePart (bunStack X (hopfGroup k H)) (ULift.{u} (Fin 1))) 1 := by
    rw [tupleClass_labelPullback, hM, map_one, map_one]
  have key {μ : Module.Dual ℤ Λ}
      {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
      (hO : sheafClass O = pullbackClass (entryValue X BG ⟨0⟩) (ψ (.ofAdd μ)).val)
      {v : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k} {hv}
      (h₀ : (S.app _ ((fromSpreadSheaves X BG 0).app _ O).1).1 = ⟨_, v, hv⟩)
      {τ : SheafClasses (tuplesDeRham X (ULift.{u} (Fin 1)))}
      (h : IsColourFactor hG hv hL t f (fun i => -μ (b i)) τ)
      {M N : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin 1))) : SSet.{u + 1}) _⦋0⦌}
      (a : IsAction χ hχ id (SSet.const ((fibreMap S hS.1.choose _).app _
          ((fromSpreadSheaves X BG 0).app _ O)) : Δ[0] ⟶ _)
        (SSet.const M ≫ crystalsToFibre hG 1) (SSet.const N ≫ crystalsToFibre hG 1))
      {σ : SheafClasses (tuplesDeRham X (ULift.{u} (Fin 1)))}
      (hM : tupleClass (k := k) t M =
        pullbackClass (tuplePart (bunStack X (hopfGroup k H)) (ULift.{u} (Fin 1))) σ) :
      tupleClass (k := k) t N =
        pullbackClass (tuplePart (bunStack X (hopfGroup k H)) (ULift.{u} (Fin 1))) (σ * τ) := by
    have hid : pullbackClass (tuplesDiagonal X
        fun i : ULift.{u} (Fin 1) => ULift.up (id i.down)) τ = τ :=
      (congrArg (fun g => pullbackClass g τ) (tuplesDiagonal_id X)).trans
        (RankOne.DerivedPoint.pullbackClass_id_apply τ)
    exact tupleClass_of_isAction hH hG hv hL hA hU h₀ t f (fun c d d' _ hd hd' hne =>
      vanishesAt_satakeColour hH t hG hL hA hU hT hS hu f hb hψ hO h₀ (fun _ => rfl) hd hd' hne)
        a hM
        ((h id (shiftInclusion H f X (mapOperation (colourAction.{u + 1} 0 id)) fun i => -μ (b i))
          fun v _ _ hn hd hd' => v.property.eq_add hn hd hd').trans (congrArg _ hid))
  obtain ⟨N, N', a, a', a''⟩ := exists_isAction_mul hG hL hA hS.1 (O := O) (O' := O') (O'' := O'')
    (by rw [hO, hO', hO'', ← hμ, ofAdd_add, map_mul, Units.val_mul, map_mul]) M
  have e := injective_pullbackClass_tuplePart _
    ((key hO'' h₀'' h'' a'' hM₁).symm.trans (key hO' h₀' h' a' (key hO h₀ h a hM₁)))
  rwa [one_mul, one_mul] at e

include hH hA hU hT hS hu hb hψ in
/-- **The factors of the colours of characters form a homomorphism.** -/
theorem exists_colourFactors (hfac : ∀ {μ : Module.Dual ℤ Λ}
      {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
      (_ : sheafClass O = pullbackClass (entryValue X BG ⟨0⟩) (ψ (.ofAdd μ)).val)
      {v : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k} {hv}
      (_ : (S.app _ ((fromSpreadSheaves X BG 0).app _ O).1).1 = ⟨_, v, hv⟩),
      ∃ τ, IsUnit τ ∧ IsColourFactor hG hv hL t f (fun i => -μ (b i)) τ) :
    ∃ T : Multiplicative (Module.Dual ℤ Λ) →* (SheafClasses (tuplesDeRham X (ULift.{u} (Fin 1))))ˣ,
      ∀ {μ : Module.Dual ℤ Λ}
        {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
        (_ : sheafClass O = pullbackClass (entryValue X BG ⟨0⟩) (ψ (.ofAdd μ)).val)
        {v : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k} {hv}
        (_ : (S.app _ ((fromSpreadSheaves X BG 0).app _ O).1).1 = ⟨_, v, hv⟩),
        IsColourFactor hG hv hL t f (fun i => -μ (b i)) (T (.ofAdd μ)).val := by
  choose O hO using fun μ : Module.Dual ℤ Λ => Prestack.exists_sheafClass_eq
    (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (ψ (.ofAdd μ)).val)
  choose v hv h₀ using fun μ => exists_colourSection ((fibreMap S hS.1.choose _).app _
    ((fromSpreadSheaves X BG 0).app _ (O μ)))
  choose τ hτ h using fun μ => hfac (hO μ) (h₀ μ)
  have key (μ μ' : Module.Dual ℤ Λ) {μ'' : Module.Dual ℤ Λ} (hμ : μ + μ' = μ'')
      {O'' : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
      (hO'' : sheafClass O'' = pullbackClass (entryValue X BG ⟨0⟩) (ψ (.ofAdd μ'')).val)
      {v'' : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k} {hv''}
      (h₀'' : (S.app _ ((fromSpreadSheaves X BG 0).app _ O'').1).1 = ⟨_, v'', hv''⟩) {τ''}
      (h'' : IsColourFactor hG hv'' hL t f (fun i => -μ'' (b i)) τ'') : τ'' = τ μ * τ μ' :=
    IsColourFactor.eq_mul hH hG hL hA hU t f hT hS hu hb hψ hμ (hO μ) (hO μ') hO'' (h₀ μ) (h₀ μ')
      h₀'' (h μ) (h μ') h''
  refine ⟨MonoidHom.mk' (fun μ => (hτ μ.toAdd).unit) fun μ μ' => Units.ext
    (key _ _ rfl (hO _) (h₀ _) (h _)), fun {μ O'} hO' v' hv' h₀' => ?_⟩
  obtain ⟨τ', -, h'⟩ := hfac hO' h₀'
  obtain rfl : τ' = τ μ := (key μ 0 (add_zero μ) hO' h₀' h').trans
    (key μ 0 (add_zero μ) (hO μ) (h₀ μ) (h μ)).symm
  exact h'

end Satake

end SatakeTheory.Tori

end
