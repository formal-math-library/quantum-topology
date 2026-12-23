import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SpectrumPoints
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.ConstantSections
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.TrivialLines
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.TransportClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.RootedCrystals
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CutTransport
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.CrystalsIn

/-!
# Half-twisted crystals do not differ by a crystal on the curve

Let two crystals on pairs of loops have the same invertible value at a pair of loops over the ground
field.  If their half-twisted crystals over one step differ by an invertible crystal on the curve,
then this crystal is trivial.

## Main results

* `SatakeTheory.MainEquivalence.inverseClass_valueAt_eq_one`: classes on a scheme at one point.
* `SatakeTheory.MainEquivalence.eq_one_of_rootedCrystals`: half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra Opposite
  LanglandsStatement LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor ofFunctorMap toFinal)
open DerivedGeometry.Prestack (SheafClasses pullbackClass schemeDeRham sheafClass)
open SatakeTheory.LocalHecke (labelPoint labelPoint_map localFibre stepPoint)

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [Field k] {Z : ClassicalPrestack k} (z : Z.obj)

/-- Composites of the points under a point with a map to a functor are those of its value. -/
theorem pointsTo_comp_eq_ofFunctorMap {F : CommAlgCat.{u} k ⥤ Type u}
    (S : Z.toBasedCategory ⥤ᵇ (ofFunctor F).toBasedCategory) :
    (pointsTo z).comp S = ofFunctorMap (coyonedaEquiv.symm (ClassicalPrestack.valueAt S z)) := by
  refine ClassicalPrestack.ext_of_valueAt fun a => ?_
  have h : F.map (a.2 ≫ eqToHom (obj_pointLift z a).symm) (ClassicalPrestack.valueAt S z) =
      ClassicalPrestack.valueAt S ((pointsTo z).obj a) :=
    (congrArg (fun f => F.map f _) (map_pointLiftHom z a).symm).trans
      (ClassicalPrestack.valueAt_naturality S (pointLiftHom z a))
  refine (ClassicalPrestack.valueAt_comp _ _ _).trans ((congrArg _ h.symm).trans
    ((Functor.map_comp_apply F _ _ _).symm.trans ((congrArg (fun f => F.map f _) ?_).trans
      (Functor.map_comp_apply F a.2 (𝟙 _) _))))
  exact (Category.assoc _ _ _).trans (congrArg (a.2 ≫ ·)
    ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))

variable {Y : Over (Spec (CommRingCat.of k))}
  (S : Z.toBasedCategory ⥤ᵇ (ofFunctor ((Scheme.schemePoints (.of k)).obj Y)).toBasedCategory)

/-- **The points under a point**, as a map to a scheme. -/
theorem deRhamMap_pointsTo_comp : deRhamMap ((pointsTo z).comp S) =
    deRhamMap (toSpec (Z.p.obj z)) ≫
      (schemeDeRham k).map (ClassicalPrestack.valueAt S z : testScheme (Z.p.obj z) ⟶ Y) := by
  rw [pointsTo_comp_eq_ofFunctorMap]
  exact (congrArg (functorDeRham k).map (coyonedaEquiv_symm_eq _)).trans
    ((functorDeRham k).map_comp _ _)

variable [CharZero k]

/-- Classes that are trivial at the points under a point are trivial at its value. -/
theorem inverseClass_valueAt_eq_one {l : SheafClasses (LanglandsStatement.schemeDeRham Y)}
    (h : pullbackClass (deRhamMap ((pointsTo z).comp S)) l = 1) :
    inverseClass (ClassicalPrestack.valueAt S z : testScheme (Z.p.obj z) ⟶ Y) l = 1 := by
  have := isIso_deRhamMap_toSpec (Z.p.obj z)
  have h' := congrArg (fun q => pullbackClass q l) (deRhamMap_pointsTo_comp z S)
  exact (bijective_pullbackClass (Prestack.isPointwiseEquivalence_of_isIso
    (deRhamMap (toSpec (Z.p.obj z))))).1 ((Prestack.pullbackClass_pullbackClass _ _ _).trans
      (h'.symm.trans (h.trans (map_one _).symm)))

variable {z} in
/-- **Pullback to the points under a point** whose image comes from the ground field. -/
theorem pullbackClass_pointsTo_comp {T : ClassicalPrestack k}
    {S : Z.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ T.toBasedCategory}
    {α : G.obj (Z.p.obj z) ⟶ S.obj z} (hα : T.p.IsHomLift (𝟙 (Z.p.obj z)) α) :
    pullbackClass (deRhamMap ((pointsTo z).comp S)) =
      pullbackClass (deRhamMap ((toFinal _).comp G)) := by
  have := T.isStronglyCocartesian_of_isHomLift (𝟙 (Z.p.obj z)) α
  have h := Functor.IsStronglyCocartesian.isIso_of_base_isIso T.p (𝟙 (Z.p.obj z)) α
  obtain ⟨τ⟩ := nonempty_pointsTo_comp_natTrans S ((toFinal _).comp G) (m := @inv T.obj _ _ _ α h)
    (IsHomLift.lift_id_inv_isIso T.p _ α)
  exact Tori.pullbackClass_eq_of_natTrans τ

end Points

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {hH : IsReductive k H}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {F : AdjointForm k H}
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}

/-- The class of a half-twisted crystal at the chains with spinors. -/
theorem pullbackClass_spinorRoots {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
    {I : Type} [Nonempty I] (c : I → ChainNode ρ) (N : Crystals (loopPrestack k H I)) :
    pullbackClass (deRhamMap (spinorRoots hH 𝒜 F hρ hL))
        (sheafClass ((rootedCrystals hH 𝒜 F hρ hL c).obj N).as.as) =
      pullbackClass (deRhamMap (spinorLoops hH 𝒜 F hρ c)) (sheafClass N.as.as) :=
  nonempty_crystalPullback_iso_iff.1 ⟨(rootedCrystalsIso hH 𝒜 F hρ hL c).app N⟩

/-- **Half-twisted crystals do not differ by an invertible crystal on the curve** if the crystals on
loops have the same invertible value at one pair. -/
theorem eq_one_of_rootedCrystals (g : LoopGroup k H k)
    {l : SheafClasses (LanglandsStatement.schemeDeRham X)} (hl : IsUnit l)
    {N N' : Crystals (loopPrestack k H (Fin 2))}
    (hN : IsUnit (pullbackClass (deRhamMap (groundPairAt g 0)) (sheafClass N.as.as)))
    (hN' : pullbackClass (deRhamMap (groundPairAt g 0)) (sheafClass N'.as.as) =
      pullbackClass (deRhamMap (groundPairAt g 0)) (sheafClass N.as.as))
    (h : sheafClass ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj N').as.as =
      pullbackClass (deRhamMap (stepPoint hL)) l *
        sheafClass ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj N).as.as) :
    l = 1 := by
  obtain ⟨z, hz, hi, α, hα⟩ := exists_constantSection 𝒜 hH F g
  let J := spinorRoots hH 𝒜 F hasOneLabel_identity hL
  have h₁ (M : Crystals (loopPrestack k H (Fin 2))) :
      pullbackClass (deRhamMap ((pointsTo z).comp J)) (sheafClass
        ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj M).as.as) =
      pullbackClass (deRhamMap (toFinal _))
        (pullbackClass (deRhamMap (groundPairAt g 0)) (sheafClass M.as.as)) := by
    rw [pullbackClass_deRhamMap_comp, pullbackClass_spinorRoots, ← pullbackClass_deRhamMap_comp,
      pullbackClass_pointsTo_comp hα, pullbackClass_deRhamMap_comp]
  have h₂ := congrArg (pullbackClass (deRhamMap ((pointsTo z).comp J))) h
  rw [map_mul, h₁, h₁, hN'] at h₂
  have h₃ := inverseClass_valueAt_eq_one z (J.comp (stepPoint hL))
    ((pullbackClass_deRhamMap_comp ((pointsTo z).comp J) (stepPoint hL) l).trans
      ((hN.map (pullbackClass (deRhamMap (toFinal _)))).mul_right_cancel
        ((one_mul _).trans h₂).symm))
  have hx : ClassicalPrestack.valueAt (J.comp (stepPoint hL)) z =
      labelPoint hL (0 : Fin 1) (J.obj z) :=
    (ClassicalPrestack.valueAt_comp _ _ _).trans ((Functor.map_id_apply _ _ _).trans
      (ClassicalPrestack.valueAt_toFunctor _ (labelPoint_map hL _) _))
  have : IsOpenImmersion (labelPoint hL (0 : Fin 1) (J.obj z)).left := hi _
  have : Nontrivial ((localFibre hL _).p.obj (J.obj z)) := hz
  exact eq_one_of_inverseClass hl (hx ▸ h₃)

end SatakeTheory.MainEquivalence

end
