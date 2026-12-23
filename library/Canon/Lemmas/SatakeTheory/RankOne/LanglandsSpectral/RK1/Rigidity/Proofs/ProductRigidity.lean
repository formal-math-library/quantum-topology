import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Rigidity.Proofs.SchemeRigidity

/-!
# Rigidity of additive classes on a product with constant functions

Let `U` be a prestack such that pullback from the point is fully faithful, as for the universal
extension of an abelian variety, and `W` the strict product of `U` with the de Rham prestack of a
smooth proper scheme `X`.  Classes on `W` are those on the de Rham prestack of `X`, so a class
on `W` of degree two which is additive for a map `μ : X × X ⟶ X` is zero.

## Main results

* `LanglandsSpectral.bijective_pullClass_of_product`: classes on the product.
* `LanglandsSpectral.eq_zero_of_additive_class_product`: rigidity on the product.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack InfinityFoundations
  MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback of classes along a composite. -/
theorem pullClass_comp {S Z W Y : Prestack k} {σ : Z ⟶ W} {f : W ⟶ Y} {g : Z ⟶ Y} {tY : Y ⟶ S}
    {tW : W ⟶ S} {tZ : Z ⟶ S} (hσ : σ ≫ tW = tZ) (hf : f ≫ tY = tW) (hg : g ≫ tY = tZ)
    (h : σ ≫ f = g) {L : hoFunctor.obj (QCoh S : SSet.{u + 1})}
    (e : unitSheaf Y ⟶ (hoPullback tY).obj L) :
    pullClass hσ (pullClass hf e) = pullClass hg e := by
  subst h
  simp only [pullClass, Functor.map_comp, eqToHom_map]
  rw [Functor.congr_hom (hoPullback_comp σ f) e]
  simp

/-- Pullback of classes respects sums. -/
theorem pullClass_add {S W Y : Prestack k} {f : W ⟶ Y} {tY : Y ⟶ S} {tW : W ⟶ S}
    (hf : f ≫ tY = tW) :
    letI := hoPreadditive (isStableCategory_qcoh (k := k) Y)
    letI := hoPreadditive (isStableCategory_qcoh (k := k) W)
    ∀ {L : hoFunctor.obj (QCoh S : SSet.{u + 1})} (e e' : unitSheaf Y ⟶ (hoPullback tY).obj L),
      pullClass hf (e + e') = pullClass hf e + pullClass hf e' := by
  intro L e e'
  have := quasicategory_dgAlgebra k
  have hY := isStableCategory_qcoh (k := k) Y
  have hW := isStableCategory_qcoh (k := k) W
  have := hY.quasicategory
  have := hW.quasicategory
  let := hoPreadditive hY
  let := hoPreadditive hW
  let := suspensionHasShift hY
  let := suspensionHasShift hW
  have := hasZeroObject_hoFunctor hY.exists_zero
  have := hasZeroObject_hoFunctor hW.exists_zero
  have := additive_shiftFunctor_hoFunctor hY
  have := additive_shiftFunctor_hoFunctor hW
  let := cofiberPretriangulated hY (suspensionShiftIso hY)
  let := cofiberPretriangulated hW (suspensionShiftIso hW)
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (C := (QCoh Y : SSet.{u + 1})) (D := (QCoh W : SSet.{u + 1})) (F := underlyingPullback f)
    (preservesSmallColimits_underlyingPullback_field f) hW.exists_zero (suspensionShiftIso hY)
    (suspensionShiftIso hW) hY.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh _) fun _ => inferInstance)
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  simp [pullClass]

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [IsProper X.hom]
  {U W : Prestack k} {pU : W ⟶ U} {pX : W ⟶ pointsDeRham X}

/-- The map of the de Rham prestack of `X` to the point is universally left adjointable. -/
theorem isUniversallyLeftAdjointable_pointsDeRham_point (t : pointsDeRham X ⟶ Prestack.point k) :
    IsUniversallyLeftAdjointable t := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have := isIso_proj_deRham_point k
  have : IsIso (Prestack.point k).proj := inferInstanceAs (IsIso (𝟙 (Prestack.point k).points))
  let b : Prestack.point k ⟶ deRham (Prestack.point k) :=
    ObjectProperty.homMk (Over.homMk ((Prestack.point k).proj ≫
      inv (deRham (Prestack.point k)).proj)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
        (Category.comp_id _))))
  have hb : IsPointwiseEquivalence b :=
    isPointwiseEquivalence_of_rlp
      (have : IsIso (Hom.points b) := inferInstanceAs (IsIso (_ ≫ inv _))
      MorphismProperty.rlp_of_isIso _ _)
  exact (isUniversallyLeftAdjointable_pointsDeRham X (t ≫ b)).of_square
    (isPointwiseEquivalence_id _) hb (Category.id_comp _)

/-- Bijectivity of pushed classes, for squares of functors that commute strictly. -/
theorem bijective_map_of_kept_universal {P A A' B : Type*} [Category* P] [Category* A]
    [Category* A'] [Category* B] {t : P ⥤ A} {t' : P ⥤ A'} {p : A ⥤ B} {q : A' ⥤ B}
    [t'.Full] [t'.Faithful] (e : t ⋙ p = t' ⋙ q) {a : A} {v : P} {η : a ⟶ t.obj v}
    (hη : t.IsUniversalArrowTo η) (u : P)
    (hk : q.IsUniversalArrowTo (p.map η ≫ eqToHom (Functor.congr_obj e v))) {b : B} {c : B}
    (hb : p.obj a = b) (hc : p.obj (t.obj u) = c) :
    Function.Bijective fun x : a ⟶ t.obj u => eqToHom hb.symm ≫ p.map x ≫ eqToHom hc := by
  subst hb hc
  have h := bijective_map_comp_of_kept_universal (eqToIso e) hη
    (by rwa [eqToIso.hom, eqToHom_app]) u ⟨t'.map_injective, t'.map_surjective⟩
  refine Eq.mp (congrArg Function.Bijective ?_)
    (((Iso.refl (p.obj a)).homCongr (eqToIso (Functor.congr_obj e u).symm)).bijective.comp h)
  funext x
  simp [eqToHom_app]

omit [IsProper X.hom] in
/-- A strict product over the point has the sheaves of the fibre product. -/
theorem isEquivalence_sheafPullback_lift_point [InnerFibration (moduleFamilyProj k)]
    [SSet.Quasicategory (moduleFamily k)] {tX : pointsDeRham X ⟶ Prestack.point k}
    (hW : IsPullback (Hom.points pX) (Hom.points pU) (Hom.points tX) (Hom.points (toPoint U)))
    (h : pX ≫ tX = pU ≫ toPoint U) :
    (sheafPullback (fibreProduct.lift pX pU h)).IsEquivalence := by
  have hd := fibreProduct.isPullback_of_discrete (V := Prestack.point k)
    isDiscreteLeftFibration_point tX
    (toPoint U)
  have hκ : Hom.points (fibreProduct.lift pX pU h) = (hW.isoIsPullback _ _ hd).hom :=
    hd.hom_ext (by
      rw [IsPullback.isoIsPullback_hom_fst]
      exact congrArg Hom.points (fibreProduct.lift_fst _ _ _)) (by
      rw [IsPullback.isoIsPullback_hom_snd]
      exact congrArg Hom.points (fibreProduct.lift_snd _ _ _))
  have : IsIso (Hom.points (fibreProduct.lift pX pU h)) := hκ ▸ inferInstance
  exact (isPointwiseEquivalence_of_rlp
    (MorphismProperty.of_isIso _ (Hom.points (fibreProduct.lift pX pU h)))).isEquivalence_qcohHo_map

/-- **Classes on a product with a prestack with constant functions.** -/
theorem bijective_pullClass_of_product [(hoPullback (toPoint U)).Full]
    [(hoPullback (toPoint U)).Faithful] (tX : pointsDeRham X ⟶ Prestack.point k) (tW : W ⟶
      Prestack.point k)
    (hX : pX ≫ tX = tW) (hW : IsPullback (Hom.points pX) (Hom.points pU) (Hom.points tX)
      (Hom.points (toPoint U))) (L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})) :
    Function.Bijective
      fun e : unitSheaf (pointsDeRham X) ⟶ (hoPullback tX).obj L => pullClass hX e := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have : IsIso (Prestack.point k).proj := inferInstanceAs (IsIso (𝟙 (Prestack.point k).points))
  have hU : pU ≫ toPoint U = tW := hom_ext_of_isIso_proj _ _
  have := isEquivalence_sheafPullback_lift_point X hW (hX.trans hU.symm)
  obtain ⟨v, η, hη, hk⟩ := exists_kept_universal
    (isUniversallyLeftAdjointable_pointsDeRham_point X tX) hX hU
  exact bijective_map_of_kept_universal (t' := hoPullback (toPoint U))
    (((sheafPullback_comp pX tX).symm.trans (congrArg sheafPullback (hX.trans hU.symm))).trans
      (sheafPullback_comp pU (toPoint U))) hη L hk (hoPullback_obj_unitSheaf pX)
    (hoPullback_obj_base hX L)

variable [Smooth X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom] {W' : Prestack k}

include d in
/-- **Rigidity of additive classes of degree two on a product.**  Here `σ` is the slice of the
triple product at a point of `U`. -/
theorem eq_zero_of_additive_class_product [(hoPullback (toPoint U)).Full]
    [(hoPullback (toPoint U)).Faithful] (hX : Function.Bijective X.hom.appTop) (μ : X ⊗ X ⟶ X)
    (hW : IsPullback (Hom.points pX) (Hom.points pU) (Hom.points (toPoint (pointsDeRham X)))
      (Hom.points (toPoint U)))
    (m p q : W' ⟶ W) (σ : pointsDeRham (X ⊗ X) ⟶ W') (hσm : σ ≫ m ≫ pX = pointsDeRhamMap μ)
    (hσp : σ ≫ p ≫ pX = pointsDeRhamMap (fst X X)) (hσq : σ ≫ q ≫ pX = pointsDeRhamMap (snd X X))
    (hm : m ≫ toPoint W = toPoint W') (hp : p ≫ toPoint W = toPoint W')
    (hq : q ≫ toPoint W = toPoint W') :
    letI := hoPreadditive (isStableCategory_qcoh (k := k) W)
    letI := hoPreadditive (isStableCategory_qcoh (k := k) W')
    letI := suspensionHasShift (isStableCategory_qcoh (Prestack.point k))
    ∀ {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
      (_ : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
      (ξ : unitSheaf W ⟶ (hoPullback (toPoint W)).obj L),
      pullClass hm ξ = pullClass hp ξ + pullClass hq ξ → ξ = 0 := by
  intro L i ξ hadd
  let := hoPreadditive (isStableCategory_qcoh (k := k) W)
  let := hoPreadditive (isStableCategory_qcoh (k := k) W')
  let := hoPreadditive (isStableCategory_qcoh (k := k) (pointsDeRham X))
  let := hoPreadditive (isStableCategory_qcoh (k := k) (pointsDeRham (X ⊗ X)))
  have : IsIso (Prestack.point k).proj := inferInstanceAs (IsIso (𝟙 (Prestack.point k).points))
  have hpX : pX ≫ toPoint (pointsDeRham X) = toPoint W := hom_ext_of_isIso_proj _ _
  have hσ : σ ≫ toPoint W' = toPoint (pointsDeRham (X ⊗ X)) := hom_ext_of_isIso_proj _ _
  obtain ⟨e, rfl⟩ := (bijective_pullClass_of_product X _ _ hpX hW L).2 ξ
  have key : ∀ {f : W' ⟶ W} (hf : f ≫ toPoint W = toPoint W')
      {g : pointsDeRham (X ⊗ X) ⟶ pointsDeRham X} (hg : σ ≫ f ≫ pX = g),
      pullClass hσ (pullClass hf (pullClass hpX e)) =
        pullClass (hom_ext_of_isIso_proj (g ≫ toPoint (pointsDeRham X))
          (toPoint (pointsDeRham (X ⊗ X)))) e := fun {f} hf {g} hg => by
    rw [pullClass_comp hf hpX (hom_ext_of_isIso_proj _ _) rfl,
      pullClass_comp hσ (hom_ext_of_isIso_proj _ _) (hom_ext_of_isIso_proj _ _) hg]
  have h0 := eq_zero_of_additive_class_point X d hX μ _ _ (hom_ext_of_isIso_proj _ _)
    (hom_ext_of_isIso_proj _ _) (hom_ext_of_isIso_proj _ _) i e (by
      rw [← key hm hσm, ← key hp hσp, ← key hq hσq, ← pullClass_add hσ, ← hadd])
  have h2 := pullClass_add hpX e e
  rw [h0, add_zero] at h2
  simpa [h0] using h2

end SatakeTheory.RankOne.LanglandsSpectral
