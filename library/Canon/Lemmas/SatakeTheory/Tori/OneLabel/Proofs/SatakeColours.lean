import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.GivenColours
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourDetection
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DegreeLines
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ShiftedAction
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.UndoneColours

/-!
# The colours of characters under a Satake functor of a torus

For a torus, a Satake functor sends the sheaf of a character of the dual group to a Hecke colour
that vanishes at the modifications that do not shift the degrees by the character, and is invertible
on those that do.

## Main results

* `SatakeTheory.Tori.vanishesAt_satakeColour`, `SatakeTheory.Tori.isUnit_satakeColour`
* `SatakeTheory.Tori.isUnit_discFactor`: the factor by which the colour acts on untwisted crystals.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  LanglandsStatement.HeckeActionOperad LanglandsStatement.ModuleOperation
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj)
open DerivedGeometry.Prestack (sheafPullback pullbackClass sheafClass underlyingPullback
  SheafClasses QCoh)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.OneLabel

noncomputable section

namespace SatakeTheory.Tori

section Colour

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The section of a Hecke colour with one label. -/
theorem exists_colourSection (c : (fibre (automorphicFamily.proj k H X)
    (nerveEquiv.symm (heckeObject 0).points) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k)
      (hv₀ : IsCorrespondenceSection
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (colourChain.{u} 0) v₀), c.1.1 = ⟨_, v₀, hv₀⟩ := by
  have h := app_fibre_vertex c
  obtain ⟨⟨⟨σ, v, hv⟩, hm⟩, h₀⟩ := c
  have h' : σ = colourChain 0 := h
  subst h'
  exact ⟨v, hv, rfl⟩

end Colour

section Weight

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The colour of a character** is the simple crystal of its weight at every rational point. -/
theorem isSimpleOfWeightAt_of_character (hS : IsSatakeMap P Pd η S) {g : Hd}
    (hg : IsGroupLikeElem k g) {μ : Module.Dual ℤ Λ} (hμ : Pd.torus g = AddMonoidAlgebra.single μ 1)
    {c : SheafClasses BG}
    (hc : IsRepresentationClass η (degreeZero (characterComodule g hg)) c)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (entryValue X BG ⟨0⟩) c)
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
    {hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} 0) v₀}
    (h : (S.app _ ((fromSpreadSheaves X BG 0).app _ O).1).1 = ⟨_, v₀, hv₀⟩)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    IsSimpleOfWeightAt P ⟨_, v₀, hv₀⟩ rfl x μ.toAddMonoidHom := by
  have key := hS.2.2.2.1 (characterComodule g hg) μ _ (simple_characterComodule hg)
    (isHighestWeight_characterComodule hg hμ) (isGivenByRepresentation_ofComodule hc hO)
  have h' : ∀ M, (S.app _ ((fromSpreadSheaves X BG 0).app _ O).1).1 = M →
      ∀ hM, IsSimpleOfWeightAt P M hM x μ.toAddMonoidHom := by
    rintro _ rfl hM
    exact key hM x
  exact h' _ h rfl

end Weight

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
    (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG)
        ((SubOperation.toOperation σ).map (pushHom c)))))
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  (hT : Function.Injective P.torus)
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P Pd η S)
  (hu : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  {r : ℕ} (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {b : Fin r → Λ}
  (hb : ∀ i, P.torus (coordinate f i (.single 1 1)) = AddMonoidAlgebra.single (b i) 1)
  {ψ : Multiplicative (Module.Dual ℤ Λ) →* (SheafClasses BG)ˣ}
  (hψ : ∀ μ, ∃ (g : Hd) (hg : IsGroupLikeElem k g),
    Pd.torus g = AddMonoidAlgebra.single μ 1 ∧
      IsRepresentationClass η (degreeZero (characterComodule g hg)) (ψ (.ofAdd μ)).val)
  {μ : Module.Dual ℤ Λ}
  {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
  (hO : sheafClass O = pullbackClass (entryValue X BG ⟨0⟩) (ψ (.ofAdd μ)).val)
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  {hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀}
  (h₀ : (S.app _ ((fromSpreadSheaves X BG 0).app _ O).1).1 = ⟨_, v₀, hv₀⟩) {s : ℕ}
  {e : Fin 1 → Fin s}

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
include hb in
/-- The pairing of a cocharacter with the coordinates. -/
theorem cocharacterHom_coordinate (i : Fin r) :
    P.cocharacterHom μ.toAddMonoidHom (coordinate f i (.single 1 1)) =
      AddMonoidAlgebra.single (μ (b i)) 1 :=
  (congrArg (AddMonoidAlgebra.mapDomainBialgHom k μ.toAddMonoidHom) (hb i)).trans
    (AddMonoidAlgebra.mapDomain_single ..)

include hH hT hS hb hψ hO h₀ in
/-- The colour of a character is not zero at the rational chains that shift the degrees by it. -/
theorem not_vanishesAt_satakeColour {d d' : Fin r → ℤ} (hd' : d' = d + fun i => μ (b i))
    {c : (actionFibre L e).obj} (hc : Nonempty ((actionFibre L e).p.obj c ≅ CommAlgCat.of k k))
    (hd : endDegrees L _ (coordinate f) d' d c) :
    ¬VanishesAt (hoObj (chainSheaf hG hv₀ (e := e))) c := by
  subst hd'
  obtain ⟨g, hg, hμ, hc'⟩ := hψ μ
  exact not_vanishesAt_chainSheaf hG hv₀ hH hT
    (isSimpleOfWeightAt_of_character hS hg hμ hc' hO h₀) hc f (cocharacterHom_coordinate f hb)
    hd.1 hd.2

omit [ConnectedSpace (PrimeSpectrum H)] in
include hL hA hS hu in
/-- **The colours of opposite characters undo each other** on crystals that come from bundles
without points. -/
theorem exists_isAction_opposite
    {O' : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO' : sheafClass O * sheafClass O' = 1) (e : Fin 1 → Fin s)
    (M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin 0))) : SSet.{u + 1}) _⦋0⦌) :
    ∃ N : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌,
      IsAction χ hχ e (SSet.const ((fibreMap S hS.1.choose _).app _
          ((fromSpreadSheaves X BG 0).app _ O)) : Δ[0] ⟶ _)
        (SSet.const ((labelPullback L e).app _ ((labelPullback L Fin.elim0).app _ M)) ≫
          crystalsToFibre hG s) (SSet.const N ≫ crystalsToFibre hG s) ∧
      IsAction χ hχ e (SSet.const ((fibreMap S hS.1.choose _).app _
          ((fromSpreadSheaves X BG 0).app _ O')) : Δ[0] ⟶ _) (SSet.const N ≫ crystalsToFibre hG s)
        (SSet.const ((labelPullback L e).app _ ((labelPullback L Fin.elim0).app _ M)) ≫
          crystalsToFibre hG s) := by
  obtain ⟨O₁, hO₁⟩ := Prestack.exists_sheafClass_eq
    (1 : SheafClasses (spreadPrestack X BG (Labels.{u} 0)))
  obtain ⟨w, hv, hv', hv''⟩ := exists_steps_of_sheafClass (hO₁.trans hO'.symm)
  exact exists_isAction_undo hG hL hA hS.1 hu hv hv' hv''
    (isTrivialColour_fromSpreadSheaves hO₁) rfl rfl e M

variable {l : Fin r → ℤ} (hl : ∀ i, l i = -μ (b i))

include hH t hL hA hU hT hS hu hb hψ hO h₀ hl in
/-- **The colour of a character vanishes** at the chains that do not shift the degrees by it. -/
theorem vanishesAt_satakeColour {c : (actionFibre L e).obj} {d d' : Fin r → ℤ}
    (hc : HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj
      ((forgetCurveRoots L _).obj c)))
    (hc' : HasDegrees (coordinate f) d' ((cutFunctor (finish _)).obj
      ((forgetCurveRoots L _).obj c))) (hd : d' ≠ d + l) :
    VanishesAt (hoObj (chainSheaf hG hv₀ (e := e))) c := by
  obtain ⟨O', hO'⟩ := Prestack.exists_sheafClass_eq
    (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (ψ (.ofAdd (-μ))).val)
  have h₁ : sheafClass O * sheafClass O' = 1 := by
    rw [hO, hO', ← map_mul, ← Units.val_mul, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero,
      map_one, Units.val_one, map_one]
  obtain ⟨v₁, hv₁, hc₁⟩ := exists_colourSection
    ((fibreMap S hS.1.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O'))
  obtain ⟨ha, hone⟩ := acting_colourAction.{u} e
  refine vanishesAt_of_undone hH ha hone f t ⟨0⟩ (isStep_colourAction e) (fun d => ?_)
    (fun d c hc hd => not_vanishesAt_satakeColour hH hG hT hS f hb hψ hO h₀ ?_ hc hd)
    (fun d c hc hd => not_vanishesAt_satakeColour hH hG hT hS f hb hψ hO' hc₁ ?_ hc hd) hc hc' hd
  · obtain ⟨M, hM⟩ := exists_isDegreeLine (s := 0) t (coordinate f) d
    obtain ⟨N, h, h'⟩ := exists_isAction_opposite hG hL hA hS hu h₁ e M
    exact ⟨_, tupleCrystal (k := k) N, (hM.labelPullback _).labelPullback _,
      hasProductArrow_of_isAction hG hv₀ hL hA hU h₀ h,
      hasProductArrow_of_isAction hG hv₁ hL hA hU hc₁ h'⟩
  · exact funext fun i => by simp [hl]
  · exact congrArg _ (funext hl)

include hH t hL hA hU hT hS hu hb hψ hO h₀ hl in
/-- **The colour of a character is invertible** on the chains that shift the degrees by it. -/
theorem isUnit_satakeColour {V : ClassicalPrestack k}
    (F : V.toBasedCategory ⥤ᵇ (actionFibre L e).toBasedCategory)
    (hF : ∀ (v : V.obj) (d d' : Fin r → ℤ), Nontrivial (V.p.obj v) →
      HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj
        ((forgetCurveRoots L _).obj (F.obj v))) →
      HasDegrees (coordinate f) d' ((cutFunctor (finish _)).obj
        ((forgetCurveRoots L _).obj (F.obj v))) → d' = d + l) :
    IsUnit (pullbackClass (deRhamMap F) (sheafClass (chainSheaf hG hv₀ (e := e)))) := by
  obtain ⟨O', hO'⟩ := Prestack.exists_sheafClass_eq
    (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (ψ (.ofAdd (-μ))).val)
  have h₁ : sheafClass O' * sheafClass O = 1 := by
    rw [hO, hO', ← map_mul, ← Units.val_mul, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero,
      map_one, Units.val_one, map_one]
  obtain ⟨M, hM⟩ := exists_isUnit_tupleCrystal t 0
  obtain ⟨N, -, h⟩ := exists_isAction_opposite hG hL hA hS hu h₁ e M
  obtain ⟨ha, hone⟩ := acting_colourAction.{u} e
  have key := (hasProductArrow_of_isAction hG hv₀ hL hA hU h₀ h).pullbackClass_of_shift hH ha hone f
    (fun c d d' _ hc hc' hd => vanishesAt_satakeColour hH t hG hL hA hU hT hS hu f hb hψ hO h₀ hl
      hc hc' hd) F hF
  exact isUnit_of_mul_isUnit_left
    (key ▸ (isUnit_labelPullback e (isUnit_labelPullback Fin.elim0 hM)).map _)

include hH hA hU hT hS hu hb hψ hO h₀ hl in
/-- **The factor of the colour of a character is invertible** on the modifications that shift the
degrees by it. -/
theorem isUnit_discFactor {V : ClassicalPrestack k}
    (F : V.toBasedCategory ⥤ᵇ (curveFibre X (hopfGroup k H)
      (mapOperation (colourAction.{u + 1} 0 e))).toBasedCategory)
    (hF : ∀ (v : V.obj) (d d' : Fin r → ℤ), Nontrivial (V.p.obj v) →
      HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj (F.obj v)) →
      HasDegrees (coordinate f) d' ((cutFunctor (finish _)).obj (F.obj v)) → d' = d + l) :
    IsUnit (pullbackClass (deRhamMap (F.comp ((trivialRoots t _).comp
      ((chainColour hG e).comp (discChain hL hG s))))) (sheafClass (discSheaf hL hv₀))) := by
  have h := isUnit_satakeColour hH t hG hL hA hU hT hS hu f hb hψ hO h₀ hl
    (F.comp (trivialRoots t (mapOperation (colourAction.{u + 1} 0 e)))) hF
  rw [sheafClass_chainSheaf, colourSheaf_eq_pullback hL hG, ← Prestack.pullbackClass_sheafClass,
    ← pullbackClass_deRhamMap_comp, ← pullbackClass_deRhamMap_comp] at h
  exact h

end SatakeTheory.Tori

end
