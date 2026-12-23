import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SimpleSummands

/-!
# Actions of representations as retracts

In characteristic zero a representation is a retract of its tensor product with a representation
that is not zero and the dual of the latter.  So its action at a point is a retract of an action
that ends with that of the given representation.

## Main results

* `FDComod.exists_retract_unit`: the unit representation is a retract.
* `SatakeTheory.MainEquivalence.exists_retract_representationActions`: so is each action.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry SatakeTheory.Tori
  SatakeTheory.CoarseFunctor MonoidalCategory CartesianMonoidalCategory HopfAlgebra
  DerivedGeometry.Prestack DerivedGeometry.ComoduleTuple
open LanglandsTheory.RanTuples (Labels)

noncomputable section

/-- **The unit is a retract** of the tensor product of the dual of a representation that is not zero
and this representation. -/
theorem FDComod.exists_retract_unit {k A : Type u} [Field k] [CharZero k] [CommRing A]
    [HopfAlgebra k A] {W : FDComod.{u, u} k A} (hW : ¬ IsZero W) :
    ∃ W' : FDComod.{u, u} k A, Nonempty (Retract (𝟙_ (FDComod k A)) (W' ⊗ W)) := by
  let b := Module.finBasis k W
  have hc := FDComod.isComatrix_coeff W b
  let i := FDComod.coevOfMatrix _ _ hc.transpose_antipode hc fun a b => by
    simpa only [mul_comm, eq_comm] using hc.sum_mul_antipode b a
  let r := FDComod.evOfMatrix _ _ hc hc.transpose_antipode hc.sum_antipode_mul
  have hir : i ≫ r = (Module.finrank k W : k) • 𝟙 _ := by
    refine FDComod.hom_ext (LinearMap.ext_ring ?_)
    change FDComod.evLin k _ (LinearMap.toSpanSingleton k _ (FDComod.coevVec k _) 1) = _
    rw [LinearMap.toSpanSingleton_apply, one_smul, FDComod.coevVec, map_sum]
    simp only [FDComod.evLin_single_tmul_single, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_one]
    exact (mul_one _).symm
  have hd : (Module.finrank k W : k) ≠ 0 := Nat.cast_ne_zero.2 fun h => hW <| by
    have : Subsingleton W := Module.finrank_zero_iff.1 h
    exact (IsZero.iff_id_eq_zero _).2
      (FDComod.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _))
  exact ⟨_, ⟨Retract.trans ⟨(Module.finrank k W : k)⁻¹ • i, r, by
    rw [Linear.smul_comp, hir, smul_smul, inv_mul_cancel₀ hd, one_smul]⟩
      (.ofIso (whiskerLeftIso _ (FDComod.isoOfMatrix W b).symm))⟩⟩

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  {η : classifyingPoints k Hd ⟶ BG.obj}

/-- **Each action is a retract** of one that ends with the action of a given representation. -/
theorem exists_retract_representationActions (hH : IsReductive k H)
    (hη : IsClassifyingStack k Hd η) (hb : IsColourValue hS hG b)
    (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)) {O₀ : RepresentationSheaf X η}
    (h₀ : IsSimpleSheaf O₀) (O : RepresentationSheaf X η) : ∃ O' : RepresentationSheaf X η,
      ∀ T, Nonempty (Retract ((representationActions η b x O).obj T)
        ((representationActions η b x O₀).obj ((representationActions η b x O').obj T))) := by
  obtain ⟨O, V, c, hc, hO⟩ := O
  obtain ⟨W, c₀, _, hc₀, hO₀⟩ := h₀
  obtain ⟨φ, hφ, hm⟩ := exists_representationClass hη
  obtain ⟨Ψ, -, hΨ⟩ := exists_actionFunctor hH hη hb
  obtain ⟨W', ⟨r⟩⟩ := FDComod.exists_retract_unit (Simple.not_isZero W)
  let g := entryValue X BG (⟨0⟩ : Labels.{u} 0)
  obtain ⟨O', hO'⟩ := exists_sheafClass_eq (pullbackClass g (φ (V ⊗ W')))
  obtain ⟨O'', hO''⟩ := exists_sheafClass_eq (pullbackClass g (φ ((V ⊗ W') ⊗ W)))
  refine ⟨⟨O', V ⊗ W', φ _, hφ _, hO'⟩, fun T => ?_⟩
  obtain ⟨i⟩ := hΨ hc hO
  obtain ⟨i''⟩ := hΨ (hφ _) hO''
  obtain ⟨j⟩ := nonempty_actionAtPoint_comp_iso hH x hb (O := O') (O' := O₀.1) (O'' := O'')
    (by rw [hO', hO'', hO₀, hm, map_mul, IsRepresentationClass.unique hη hc₀ (hφ W)])
  let ρ : Retract V ((V ⊗ W') ⊗ W) := (Retract.ofIso (ρ_ V).symm).trans
    ((r.map (tensorLeft V)).trans (Retract.ofIso (α_ V W' W).symm))
  have e (O) : StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
      (actionAtPoint b x O) = StableHomotopy.map _ _ (lift (SSet.const O) (𝟙 _) ≫ b) ⋙
        hoAtConstant L x := StableHomotopy.map_comp _ _
  have i₁ := eqToIso (e O) ≪≫ Functor.isoWhiskerRight i.symm (hoAtConstant L x)
  have i₂ := Functor.isoWhiskerRight i'' (hoAtConstant L x) ≪≫ eqToIso (e O'').symm ≪≫ j
  have R := (Retract.ofIso i₁).trans (((ρ.map Ψ).map
    ((Functor.whiskeringRight _ _ _).obj (hoAtConstant L x))).trans (.ofIso i₂))
  exact ⟨R.map ((CategoryTheory.evaluation _ _).obj T)⟩

end SatakeTheory.MainEquivalence

end
