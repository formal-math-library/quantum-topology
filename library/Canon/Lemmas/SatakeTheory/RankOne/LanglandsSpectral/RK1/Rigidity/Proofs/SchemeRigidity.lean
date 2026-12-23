import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.ClausesOfLine
import Canon.Lemmas.SatakeTheory.RankOne.IndProper.Proofs.ProjectiveLine
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Rigidity.Proofs.KeptSquare
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Rigidity.Proofs.PointSplitting
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Rigidity.Proofs.SchemeClasses

/-!
# Rigidity of additive classes of degree two on a smooth proper scheme

Let `X` be smooth and proper over a field of characteristic zero with only constant functions and
`μ : X × X ⟶ X` a map.  A class of degree two on the de Rham prestack of `X` over the point whose
pullback along `μ` is the sum of its pullbacks along the projections is zero.  For an abelian
variety and its addition this is the rigidity of additive classes of degree two.

## Main results

* `LanglandsSpectral.eq_zero_of_additive_class_deRham`: over the de Rham prestack of the point.
* `LanglandsSpectral.eq_zero_of_additive_class_point`: over the point.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack InfinityFoundations
  MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DerivedGeometry.sectionsAlgebra

/-- The de Rham prestack of the functor of points of a scheme. -/
abbrev pointsDeRham (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) : Prestack k :=
  (functorDeRham k).obj ((Scheme.schemePoints (CommRingCat.of k)).obj X)

/-- The map of de Rham prestacks of a map of schemes. -/
abbrev pointsDeRhamMap {X Y : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (f : X ⟶ Y) :
    pointsDeRham X ⟶ pointsDeRham Y :=
  (functorDeRham k).map ((Scheme.schemePoints (CommRingCat.of k)).map f)

omit [CharZero k] in
/-- There is one map to a prestack with the points of the point. -/
theorem hom_ext_of_isIso_proj {Z S : Prestack k} [IsIso S.proj] (a b : Z ⟶ S) : a = b := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact (cancel_mono S.proj).1 ((Hom.points_proj a).trans (Hom.points_proj b).symm)

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [IsProper X.hom]

/-- Pullback along the map of the de Rham prestack of `X` to that of the point is universally
left adjointable. -/
theorem isUniversallyLeftAdjointable_pointsDeRham (t : pointsDeRham X ⟶ deRham (Prestack.point k)) :
    IsUniversallyLeftAdjointable t := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  let q : X ⟶ Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) :=
    Over.homMk X.hom (Category.comp_id _)
  let P := functorPrestack ((Scheme.schemePoints (CommRingCat.of k)).obj X)
  obtain ⟨ψ, hψ⟩ := exists_isPointwiseEquivalence_deRham_functorDeRham
    (isUnderlyingScheme_functorPrestack (X₀ := X))
  have hP : IsUniversallyLeftAdjointable (ψ ≫ t) :=
    hom_ext_deRham_point (deRhamMap (toPoint P)) (ψ ≫ t) ▸
      isUniversallyLeftAdjointable_deRhamMap_toPoint
        ProjectiveLine.isUniversallyLeftAdjointable_projectiveLine
        (isUnderlyingScheme_functorPrestack (X₀ := X))
  exact isUniversallyLeftAdjointable_iff_forall.2 fun A s =>
    (hasKeptUniversalArrows_comp_iff hψ t s).1
      (isUniversallyLeftAdjointable_iff_forall.1 hP A s)

omit [CharZero k] in
omit [IsProper X.hom] in
/-- The de Rham prestack of a product maps to the fibre product over the point by a map that is
an isomorphism on sheaves. -/
theorem isEquivalence_sheafPullback_lift [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
    [SSet.Quasicategory (moduleFamily k)] (t : pointsDeRham X ⟶ deRham (Prestack.point k))
    (h : pointsDeRhamMap (fst X X) ≫ t = pointsDeRhamMap (snd X X) ≫ t) :
    (sheafPullback (fibreProduct.lift (pointsDeRhamMap (fst X X)) (pointsDeRhamMap (snd X X))
      h)).IsEquivalence := by
  have := isIso_proj_deRham_point k
  let B := Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k)))
  have : IsIso (pointsDeRham B).proj := isIso_proj_schemeDeRham_final (k := k)
  let q : X ⟶ B := Over.mkIdTerminal.from X
  have hsq : IsPullback (fst X X) (snd X X) q q :=
    IsPullback.of_is_product' (tensorProductIsBinaryProduct X X) Over.mkIdTerminal
  have hF := isPullback_functorDeRham (Scheme.isPullback_schemePoints hsq)
  have hS : IsPullback (Hom.points (pointsDeRhamMap (fst X X)))
      (Hom.points (pointsDeRhamMap (snd X X))) (Hom.points t) (Hom.points t) :=
    hF.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (asIso (pointsDeRham B).proj ≪≫ (asIso (deRham (Prestack.point k)).proj).symm)
      (by simp) (by simp)
      ((cancel_mono (deRham (Prestack.point k)).proj).1 (by
        simp only [Iso.refl_hom, Category.id_comp, Category.assoc, Iso.trans_hom, Iso.symm_hom,
          asIso_hom, asIso_inv, IsIso.inv_hom_id, Category.comp_id]
        exact (Hom.points_proj _).trans (Hom.points_proj t).symm))
      ((cancel_mono (deRham (Prestack.point k)).proj).1 (by
        simp only [Iso.refl_hom, Category.id_comp, Category.assoc, Iso.trans_hom, Iso.symm_hom,
          asIso_hom, asIso_inv, IsIso.inv_hom_id, Category.comp_id]
        exact (Hom.points_proj _).trans (Hom.points_proj t).symm))
  have hd := fibreProduct.isPullback_of_discrete (V := deRham (Prestack.point k))
    (isDiscreteLeftFibration_point.of_isPullback
      (@IsPullback.of_vert_isIso _ _ _ _ _ _ (deRham (Prestack.point k)).proj
        (deRham (Prestack.point k)).proj
        (Prestack.point k).proj (𝟙 _) inferInstance
        (inferInstanceAs (IsIso (𝟙 (Prestack.point k).points)))
        ⟨rfl⟩)) t t
  let κ := fibreProduct.lift (pointsDeRhamMap (fst X X)) (pointsDeRhamMap (snd X X)) h
  have hκ : Hom.points κ = (hS.isoIsPullback _ _ hd).hom :=
    hd.hom_ext (by
      rw [IsPullback.isoIsPullback_hom_fst]
      exact congrArg Hom.points (fibreProduct.lift_fst _ _ h)) (by
      rw [IsPullback.isoIsPullback_hom_snd]
      exact congrArg Hom.points (fibreProduct.lift_snd _ _ h))
  have : IsIso (Hom.points κ) := hκ ▸ inferInstance
  exact (isPointwiseEquivalence_of_rlp
    (MorphismProperty.of_isIso _ (Hom.points κ))).isEquivalence_qcohHo_map

variable [Smooth X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom]

include d in
/-- **Additive classes of degree two on the de Rham prestack of a proper scheme vanish**, over
the de Rham prestack of the point. -/
theorem eq_zero_of_additive_class_deRham (hX : Function.Bijective X.hom.appTop) (μ : X ⊗ X ⟶ X)
    (tY : pointsDeRham X ⟶ deRham (Prestack.point k)) (tW : pointsDeRham (X ⊗ X) ⟶
      deRham (Prestack.point k)) :
    letI := hoPreadditive (isStableCategory_qcoh (k := k) (pointsDeRham (X ⊗ X)))
    letI := hoPreadditive (isStableCategory_qcoh (k := k) (pointsDeRham X))
    letI := suspensionHasShift (isStableCategory_qcoh (deRham (Prestack.point k)))
    ∀ {L : hoFunctor.obj (QCoh (deRham (Prestack.point k)) : SSet.{u + 1})}
      (_ : L ≅ (unitSheaf (deRham (Prestack.point k)))⟦(2 : ℤ)⟧)
      (e : unitSheaf (pointsDeRham X) ⟶ (hoPullback tY).obj L),
      pullClass (hom_ext_deRham_point (pointsDeRhamMap μ ≫ tY) tW) e =
        pullClass (hom_ext_deRham_point (pointsDeRhamMap (fst X X) ≫ tY) tW) e +
          pullClass (hom_ext_deRham_point (pointsDeRhamMap (snd X X) ≫ tY) tW) e →
      e = 0 := by
  intro L i e hadd
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hsnd : IsPullback (fst X X).left (snd X X).left X.hom X.hom :=
    IsPullback.of_hasPullback X.hom X.hom
  have hfst : IsProper (fst X X).left :=
    MorphismProperty.of_isPullback hsnd.flip (inferInstanceAs (IsProper X.hom))
  have hfst' : Smooth (fst X X).left :=
    MorphismProperty.of_isPullback hsnd.flip (inferInstanceAs (Smooth X.hom))
  have : IsProper (X ⊗ X).hom := (Over.w (fst X X)) ▸ inferInstance
  have : Smooth (X ⊗ X).hom := (Over.w (fst X X)) ▸ inferInstance
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have hXX : Function.Bijective (X ⊗ X).hom.appTop := by
    have h2 := AlgebraicGeometry.bijective_appTop_snd hsnd hX
    rw [show (X ⊗ X).hom.appTop = X.hom.appTop ≫ (snd X X).left.appTop from
      (congrArg Scheme.Hom.appTop (Over.w (snd X X))).symm.trans (Scheme.Hom.comp_appTop _ _)]
    exact h2.comp hX
  have hk : Function.Bijective fun a : k => a • 𝟙 (structureModule (X ⊗ X)) := by
    have hs : Function.Bijective (algebraMap k Γ((X ⊗ X).left, ⊤)) := by
      have hι : Function.Bijective
          (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom :=
        ConcreteCategory.bijective_of_isIso _
      convert hXX.comp hι using 1
      funext a
      change ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (X ⊗ X).hom.appLE ⊤ ⊤ le_top).hom a = _
      rw [show (X ⊗ X).hom.appLE ⊤ ⊤ le_top = (X ⊗ X).hom.appTop from Scheme.Hom.appLE_eq_app _]
      rfl
    have : Nontrivial Γ((X ⊗ X).left, ⊤) := hs.1.nontrivial
    exact ClassicalLanglands.bijective_smul_id_structureModule hs.2
  have hfS := hom_ext_deRham_point (pointsDeRhamMap (fst X X) ≫ tY) tW
  have hsS := hom_ext_deRham_point (pointsDeRhamMap (snd X X) ≫ tY) tW
  have := isEquivalence_sheafPullback_lift X tY (hfS.trans hsS.symm)
  let := hoPreadditive (isStableCategory_qcoh (deRham (Prestack.point k)))
  let := suspensionHasShift (isStableCategory_qcoh (deRham (Prestack.point k)))
  refine eq_zero_of_pullClass_add (hom_ext_deRham_point (pointsDeRhamMap μ ≫ tY) tW) hfS hsS i e
    hadd (fun N hN => ?_) (exists_iso_of_unit_iso (X ⊗ X) tW hk)
    ⟨d + 1, fun x => ?_⟩
    (fun n v y hy => isSplitEpi_shiftedField (isShiftedField_shift isShiftedField_structureSheaf n)
      y hy) (exists_kept_universal (isUniversallyLeftAdjointable_pointsDeRham X tY) hfS hsS)
  · obtain ⟨σ, -⟩ := exists_ringEquiv_end (k := k) isShiftedField_structureSheaf
    have h := (IsUnit.mk0 (N : k) (by exact_mod_cast hN)).map σ
    rw [map_natCast] at h
    have h' := (isUnit_iff_isIso _).1 h
    rw [← nsmul_one] at h'
    exact h'
  · revert x
    rw [show (2 * ((d + 1 : ℕ) : ℤ)) = ((2 * (d + 1) : ℕ) : ℤ) by push_cast; ring]
    exact class_eq_zero_of_lt X tY d (n := 2 * (d + 1)) (by omega)

include d in
/-- **Additive classes of degree two on the de Rham prestack of a proper scheme vanish**, over
the point. -/
theorem eq_zero_of_additive_class_point (hX : Function.Bijective X.hom.appTop) (μ : X ⊗ X ⟶ X)
    (tY : pointsDeRham X ⟶ Prestack.point k) (tW : pointsDeRham (X ⊗ X) ⟶ Prestack.point k)
    (hm : pointsDeRhamMap μ ≫ tY = tW) (hp : pointsDeRhamMap (fst X X) ≫ tY = tW)
    (hq : pointsDeRhamMap (snd X X) ≫ tY = tW) :
    letI := hoPreadditive (isStableCategory_qcoh (k := k) (pointsDeRham (X ⊗ X)))
    letI := hoPreadditive (isStableCategory_qcoh (k := k) (pointsDeRham X))
    letI := suspensionHasShift (isStableCategory_qcoh (Prestack.point k))
    ∀ {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
      (_ : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
      (e : unitSheaf (pointsDeRham X) ⟶ (hoPullback tY).obj L),
      pullClass hm e = pullClass hp e + pullClass hq e → e = 0 := by
  intro L i e hadd
  have := quasicategory_dgAlgebra k
  have hP := isStableCategory_qcoh (Prestack.point k)
  have hQ := isStableCategory_qcoh (deRham (Prestack.point k))
  have := hP.quasicategory
  have := hQ.quasicategory
  let := suspensionHasShift hP
  let := suspensionHasShift hQ
  let := hoPreadditive hP
  let := hoPreadditive hQ
  let := hoPreadditive (isStableCategory_qcoh (k := k) (pointsDeRham (X ⊗ X)))
  let := hoPreadditive (isStableCategory_qcoh (k := k) (pointsDeRham X))
  have := hasZeroObject_hoFunctor hP.exists_zero
  have := hasZeroObject_hoFunctor hQ.exists_zero
  have := additive_shiftFunctor_hoFunctor hP
  have := additive_shiftFunctor_hoFunctor hQ
  let := cofiberPretriangulated hP (suspensionShiftIso hP)
  let := cofiberPretriangulated hQ (suspensionShiftIso hQ)
  have := isIso_proj_deRham_point k
  have : IsIso (deRham (Prestack.point k)).obj.hom := this
  have : IsIso (Prestack.point k).proj := inferInstanceAs (IsIso (𝟙 (Prestack.point k).points))
  let b := toPoint (deRham (Prestack.point k))
  obtain ⟨_, -⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (C := (QCoh (Prestack.point k) : SSet.{u + 1})) (D :=
      (QCoh (deRham (Prestack.point k)) : SSet.{u + 1}))
    (F := underlyingPullback b) (preservesSmallColimits_underlyingPullback_field b)
    hQ.exists_zero (suspensionShiftIso hP) (suspensionShiftIso hQ) hP.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh _) fun _ => inferInstance)
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  let b' : Prestack.point k ⟶ deRham (Prestack.point k) :=
    ObjectProperty.homMk (Over.homMk ((Prestack.point k).proj ≫
      inv (deRham (Prestack.point k)).proj)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
        (Category.comp_id _))))
  let tY' := tY ≫ b'
  let tW' := tW ≫ b'
  have hY : tY' ≫ b = tY := hom_ext_of_isIso_proj _ _
  have hW : tW' ≫ b = tW := hom_ext_of_isIso_proj _ _
  let i' : (hoPullback b).obj L ≅ (unitSheaf (deRham (Prestack.point k)))⟦(2 : ℤ)⟧ :=
    (hoPullback b).mapIso i ≪≫ ((hoPullback b).commShiftIso (2 : ℤ)).app _ ≪≫
      (shiftFunctor _ (2 : ℤ)).mapIso (eqToIso (hoPullback_obj_unitSheaf b))
  let e' := e ≫ eqToHom (hoPullback_obj_base hY L).symm
  have key : ∀ {f : pointsDeRham (X ⊗ X) ⟶ pointsDeRham X} (h : f ≫ tY = tW)
      (h' : f ≫ tY' = tW'), pullClass h' e' = pullClass h e ≫
        eqToHom (hoPullback_obj_base hW L).symm := fun h h' => by
    simp [pullClass, e', eqToHom_map, Category.assoc]
  have h0 := eq_zero_of_additive_class_deRham X d hX μ tY' tW' i' e' (by
    rw [key hm, key hp, key hq, hadd, Preadditive.add_comp])
  exact (cancel_mono (eqToHom (hoPullback_obj_base hY L).symm)).1 (h0.trans zero_comp.symm)

end SatakeTheory.RankOne.LanglandsSpectral
