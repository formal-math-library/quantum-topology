import Canon.Lemmas.CategoryTheory.ShiftScalarTransfer
import Canon.Lemmas.ClassicalLanglands.DModule.StructureEndomorphisms
import Canon.Lemmas.DerivedGeometry.IndProper.SchemeStackDeRham
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.Stable.EndomorphismShift
import Canon.Lemmas.InfinityCat.UnitVertexUnique
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.CrystalExt
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.PointStructureSheaf
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Maps from the unit into the images of the shifts of the field

Let the de Rham prestack of `Y` be pointwise equivalent to that of `W`, and that of `W₀` to that
of the point, let `p : W ⟶ W₀`, and let `L` and `L₀` be localisations of the complexes of
D-modules on smooth schemes `X` and `X₀` with values in the D-modules on `W` and `W₀` that send
`O` to units, pullback along `p` carrying the scalars on `O_{X₀}` to those on `O_X`, the global
functions on `X₀` being constants. Then the maps from the unit of `Y` into the image of the field
shifted by `n` are `Ext^n(O_X, O_X)`, semilinearly, and vanish for negative `n`.

## Main results

* `DerivedGeometry.Prestack.exists_unitExt_equiv`: the maps in degrees `n ≥ 0`.
* `DerivedGeometry.Prestack.exists_subsingleton_hom_unit`: negative degrees.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat InfinityFoundations
open CategoryTheory.Abelian
open AlgebraicGeometry (Smooth IsSeparated QuasiCompact Scheme)
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- Compatible isomorphisms along three functors compose. -/
private theorem exists_iso_of_eq_comp {A B C D : Type*} [Category A] [Category B] [Category C]
    [Category D]
    {T : A ⥤ B} {Q : B ⥤ C} {R : C ⥤ D} {G : A ⥤ D} (h : G = T ⋙ Q ⋙ R) {v : A} {w₀ : B} {w : C}
    (ρ : T.obj v ≅ w₀) (θ : Q.obj w₀ ≅ w) {ι : Type*} {s : ι → (v ⟶ v)} (a₀ : ι → (w₀ ⟶ w₀))
    (a₁ : ι → (w ⟶ w)) (hρ : ∀ i, T.map (s i) ≫ ρ.hom = ρ.hom ≫ a₀ i)
    (hθ : ∀ i, Q.map (a₀ i) ≫ θ.hom = θ.hom ≫ a₁ i) :
    ∃ θ' : G.obj v ≅ R.obj w, ∀ i, G.map (s i) ≫ θ'.hom = θ'.hom ≫ R.map (a₁ i) := by
  subst h
  refine ⟨R.mapIso (Q.mapIso ρ ≪≫ θ), fun i => ?_⟩
  change R.map (Q.map (T.map (s i))) ≫ R.map (Q.map ρ.hom ≫ θ.hom) =
    R.map (Q.map ρ.hom ≫ θ.hom) ≫ R.map (a₁ i)
  rw [← R.map_comp, ← R.map_comp, ← Q.map_comp_assoc, hρ, Q.map_comp_assoc, hθ, Category.assoc]

/-- Units are the structure sheaves. -/
theorem nonempty_iso_structureSheaf_of_isUnitVertex {Z : Prestack k}
    {x : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hx : IsUnitVertex (qcohProj Z) x.1) :
    Nonempty (hoObj x ≅ hoObj (structureSheaf Z)) :=
  have := quasicategory_dgAlgebra k
  IsUnitVertex.nonempty_iso
    (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z)
    hx (isUnitVertex_structureSheaf Z)

/-- Pullback takes the structure sheaf to the structure sheaf. -/
theorem underlyingPullback_app_structureSheaf {Z Z' : Prestack k} (φ : Z ⟶ Z') :
    (underlyingPullback φ).app _ (structureSheaf Z') = structureSheaf Z :=
  Subtype.ext (pullback_structureSheaf φ)

section Point

variable {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [Smooth X₀.hom]
  [IsSeparated X₀.hom] [QuasiCompact X₀.hom] {W₀ : Prestack k}
  {L₀ : nerve (CochainComplex (DModule X₀) ℤ) ⟶ (QCoh (deRham W₀) : SSet.{u + 1})}
  (hL₀ : InfinityCat.IsLocalization L₀
    {f | QuasiIso (((isQuasicoherentDModule X₀).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (show ComposableArrows (CochainComplex (DModule X₀) ℤ) 1 from f).hom)})
  {K₀ : CochainComplex (DModule X₀) ℤ}
  (e₀ : ((isQuasicoherentDModule X₀).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀ ≅
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (DModule.structureSheaf X₀).obj)
  (hu₀ : IsUnitVertex (qcohProj (deRham W₀)) (L₀.app (op ⦋0⦌) (ComposableArrows.mk₀ K₀)).1)
  {H₀ : CochainComplex (DModule X₀) ℤ ⥤ hoFunctor.obj (QCoh (deRham W₀) : SSet.{u + 1})}
  (hH₀ : nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L₀) = H₀)
  (hk : Function.Bijective fun a : k => a • 𝟙 (structureModule X₀))
  (ht : IsPointwiseEquivalence (deRhamMap (toPoint W₀)))

attribute [local instance] ClassicalLanglands.hasExt_differentialOperatorSheaf

include hL₀ e₀ hu₀ hH₀ hk ht in
/-- **The endomorphisms of the unit of the point are the scalars on `O_{X₀}`.** -/
theorem exists_ringEquiv_end_structureSheaf :
    letI := hoPreadditive (isStableCategory_qcoh (deRham (Prestack.point k)))
    ∃ (s : k ≃+* End (hoObj (structureSheaf (deRham (Prestack.point k))) :
        hoFunctor.obj (QCoh (deRham (Prestack.point k)) : SSet.{u + 1})))
      (ρ : (hoFunctor.map (underlyingPullback (deRhamMap (toPoint W₀)))).toFunctor.obj
          (hoObj (structureSheaf (deRham (Prestack.point k)))) ≅ H₀.obj K₀),
      ∀ a, (hoFunctor.map (underlyingPullback (deRhamMap (toPoint W₀)))).toFunctor.map (s a) ≫
        ρ.hom = ρ.hom ≫ H₀.map (a • 𝟙 K₀) := by
  have hP := isStableCategory_qcoh (deRham (Prestack.point k))
  have hQ := isStableCategory_qcoh (deRham W₀)
  have := hP.quasicategory
  have := hQ.quasicategory
  let := hoPreadditive hP
  let := hoPreadditive hQ
  let := suspensionHasShift hQ
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily (k := k)
  obtain ⟨u₀, hu⟩ : ∃ u, u = (hoObj (structureSheaf (deRham (Prestack.point k))) :
      hoFunctor.obj (QCoh (deRham (Prestack.point k)) : SSet.{u + 1})) := ⟨_, rfl⟩
  rw [← hu]
  have hend : Nontrivial (End u₀) :=
    (exists_ringEquiv_end (hu.symm ▸ isShiftedField_structureSheaf)).choose.toEquiv.symm.nontrivial
  let T := (hoFunctor.map (underlyingPullback (deRhamMap (toPoint W₀)))).toFunctor
  have : T.IsEquivalence := ht.isEquivalence_qcohHo_map
  obtain ⟨ρ⟩ : Nonempty (T.obj u₀ ≅ H₀.obj K₀) := by
    obtain ⟨j⟩ := nonempty_iso_structureSheaf_of_isUnitVertex hu₀
    subst hH₀
    exact ⟨eqToIso (by rw [hu]; exact congrArg hoObj (underlyingPullback_app_structureSheaf _)) ≪≫
      j.symm⟩
  obtain ⟨β, hβ⟩ := exists_structureExt_equiv hQ (suspensionShiftIso hQ) hL₀ hH₀ e₀ 0
  let z : H₀.obj K₀ ≅ (H₀.obj K₀)⟦((0 : ℕ) : ℤ)⟧ :=
    ((shiftFunctorZero' _ ((0 : ℕ) : ℤ) Nat.cast_zero).app _).symm
  let h : k → End (H₀.obj K₀) := fun a => H₀.map (a • 𝟙 K₀)
  obtain ⟨c, hc⟩ := hk.2 (Ext.linearEquiv₀ (R := k) (β z.hom))
  have hval (a : k) : Ext.linearEquiv₀ (R := k) (β (h a ≫ z.hom)) =
      (a * c) • 𝟙 (structureModule X₀) := by
    rw [hβ, map_smul, mul_smul]
    exact congrArg (a • ·) hc.symm
  have hcz : c ≠ 0 := fun h0 => by
    have hz : z.hom = 0 := by
      refine β.map_eq_zero_iff.1 ((Ext.linearEquiv₀ (R := k)).map_eq_zero_iff.1 ?_)
      exact hc.symm.trans (by rw [h0]; exact zero_smul k _)
    have hK : IsZero (H₀.obj K₀) :=
      (IsZero.iff_id_eq_zero _).2 (z.hom_inv_id.symm.trans (by rw [hz, zero_comp]))
    obtain ⟨a, b, hab⟩ := hend
    exact hab (T.map_injective ((cancel_mono ρ.hom).1 (hK.eq_of_tgt _ _)))
  have hh : Function.Bijective h := by
    refine ⟨fun a b hab => mul_right_cancel₀ hcz (hk.1 ?_), fun g => ?_⟩
    · exact (hval a).symm.trans ((congrArg (fun g => Ext.linearEquiv₀ (R := k) (β (g ≫ z.hom)))
        hab).trans (hval b))
    · obtain ⟨b, hb⟩ := hk.2 (Ext.linearEquiv₀ (R := k) (β (g ≫ z.hom)))
      refine ⟨b * c⁻¹, (cancel_mono z.hom).1
        (β.injective ((Ext.linearEquiv₀ (R := k)).injective ?_))⟩
      rw [hval, inv_mul_cancel_right₀ hcz]
      exact hb
  have hadd (a b : k) : h (a + b) = h a + h b := by
    refine (cancel_mono z.hom).1 (β.injective ((Ext.linearEquiv₀ (R := k)).injective ?_))
    rw [Preadditive.add_comp, map_add, map_add, hval, hval, hval, add_mul, add_smul]
  have hzero : h 0 = 0 := by simpa using hadd 0 0
  let hom : k →+* End (H₀.obj K₀) :=
    { toFun := h
      map_one' := by
        change H₀.map _ = _
        rw [one_smul]
        exact H₀.map_id K₀
      map_mul' := fun a b => by
        change H₀.map _ = H₀.map _ ≫ H₀.map _
        rw [← H₀.map_comp]
        refine congrArg H₀.map ?_
        refine Eq.trans ?_ ((Linear.smul_comp (R := k) K₀ K₀ K₀ b (𝟙 K₀) (a • 𝟙 K₀)).trans
          (congrArg (b • ·) (Category.id_comp (a • 𝟙 K₀)))).symm
        rw [mul_comm, mul_smul]
      map_zero' := hzero
      map_add' := hadd }
  let H : k ≃+* End (H₀.obj K₀) := RingEquiv.ofBijective hom hh
  have : T.Additive :=
    have := hasFiniteBiproducts_hoFunctor hP
    have := hasFiniteBiproducts_hoFunctor hQ
    have := hasBinaryBiproducts_of_finite_biproducts
      (hoFunctor.obj (QCoh (deRham (Prestack.point k)) : SSet.{u + 1}))
    have := hasBinaryBiproducts_of_finite_biproducts
      (hoFunctor.obj (QCoh (deRham W₀) : SSet.{u + 1}))
    have := preservesBinaryBiproducts_of_preservesBinaryProducts T
    Functor.additive_of_preservesBinaryBiproducts _
  let F := Functor.FullyFaithful.ofFullyFaithful T
  let E : End u₀ ≃+* End (H₀.obj K₀) :=
    { toEquiv := F.homEquiv.trans (ρ.homCongr ρ)
      map_mul' := fun f g => by
        change ρ.inv ≫ T.map (g ≫ f) ≫ ρ.hom = (ρ.inv ≫ T.map g ≫ ρ.hom) ≫ ρ.inv ≫ T.map f ≫ ρ.hom
        rw [T.map_comp, Category.assoc, Category.assoc, Category.assoc, ρ.hom_inv_id_assoc]
      map_add' := fun f g => by
        change ρ.inv ≫ T.map (f + g) ≫ ρ.hom = ρ.inv ≫ T.map f ≫ ρ.hom + ρ.inv ≫ T.map g ≫ ρ.hom
        rw [T.map_add, Preadditive.add_comp, Preadditive.comp_add] }
  refine ⟨H.trans E.symm, ρ, fun a => ?_⟩
  refine Eq.trans ?_ (congrArg (ρ.hom ≫ ·) (E.apply_symm_apply (H a)))
  change _ = ρ.hom ≫ ρ.inv ≫ T.map (E.symm (H a)) ≫ ρ.hom
  rw [ρ.hom_inv_id_assoc]
  rfl

end Point

section Unit

variable {X X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsSeparated X.hom] [QuasiCompact X.hom] [Smooth X₀.hom]
  [IsSeparated X₀.hom] [QuasiCompact X₀.hom] {Y W W₀ : Prestack k}
  {c : deRham Y ⟶ deRham W} (hc : IsPointwiseEquivalence c) {p : W ⟶ W₀}
  (ht : IsPointwiseEquivalence (deRhamMap (toPoint W₀)))
  {L : nerve (CochainComplex (DModule X) ℤ) ⟶ (QCoh (deRham W) : SSet.{u + 1})}
  (hL : InfinityCat.IsLocalization L
    {f | QuasiIso (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (show ComposableArrows (CochainComplex (DModule X) ℤ) 1 from f).hom)})
  {L₀ : nerve (CochainComplex (DModule X₀) ℤ) ⟶ (QCoh (deRham W₀) : SSet.{u + 1})}
  (hL₀ : InfinityCat.IsLocalization L₀
    {f | QuasiIso (((isQuasicoherentDModule X₀).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (show ComposableArrows (CochainComplex (DModule X₀) ℤ) 1 from f).hom)})
  {K : CochainComplex (DModule X) ℤ}
  (e : ((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (DModule.structureSheaf X).obj)
  (hu : IsUnitVertex (qcohProj (deRham W)) (L.app (op ⦋0⦌) (ComposableArrows.mk₀ K)).1)
  {K₀ : CochainComplex (DModule X₀) ℤ}
  (e₀ : ((isQuasicoherentDModule X₀).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀ ≅
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (DModule.structureSheaf X₀).obj)
  (hu₀ : IsUnitVertex (qcohProj (deRham W₀)) (L₀.app (op ⦋0⦌) (ComposableArrows.mk₀ K₀)).1)
  (hk : Function.Bijective fun a : k => a • 𝟙 (structureModule X₀))
  {H : CochainComplex (DModule X) ℤ ⥤ hoFunctor.obj (QCoh (deRham W) : SSet.{u + 1})}
  (hH : nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L) = H)
  {H₀ : CochainComplex (DModule X₀) ℤ ⥤ hoFunctor.obj (QCoh (deRham W₀) : SSet.{u + 1})}
  (hH₀ : nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L₀) = H₀)
  (hθ : ∃ θ : (hoFunctor.map (underlyingPullback (deRhamMap p))).toFunctor.obj (H₀.obj K₀) ≅
      H.obj K, ∀ a : k,
    (hoFunctor.map (underlyingPullback (deRhamMap p))).toFunctor.map (H₀.map (a • 𝟙 K₀)) ≫ θ.hom =
      θ.hom ≫ H.map (a • 𝟙 K))
  {one : (QCoh (deRham Y) : SSet.{u + 1}) _⦋0⦌}
  (hone : IsUnitVertex (qcohProj (deRham Y)) one.1)

attribute [local instance] ClassicalLanglands.hasExt_differentialOperatorSheaf

omit [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom] in
include hc hL in
/-- The localisation followed by pullback along `c` is a localisation. -/
theorem isLocalization_comp_underlyingPullback :
    InfinityCat.IsLocalization (L ≫ underlyingPullback c)
      {f | QuasiIso (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (show ComposableArrows (CochainComplex (DModule X) ℤ) 1 from f).hom)} := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily (k := k)
  have := (isStableCategory_qcoh (deRham W)).quasicategory
  have := (isStableCategory_qcoh (deRham Y)).quasicategory
  exact CatTransfer.isLocalization_comp_isEquivalence hL
    (isEquivalence_underlying_pullback_of_fibrewise c hc)

omit [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom] in
include hH in
/-- The functor on complexes of the composite localisation. -/
theorem nerveToHo_comp_underlyingPullback :
    nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (L ≫ underlyingPullback c)) =
      H ⋙ (hoFunctor.map (underlyingPullback c)).toFunctor := by
  subst hH
  rw [InfinityCat.mapHomotopyCategory_comp]
  rfl

omit [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom] in
include hu hH hone in
/-- The unit is the value of the composite localisation at `K`. -/
theorem nonempty_iso_unit :
    Nonempty ((hoObj one : hoFunctor.obj (QCoh (deRham Y) : SSet.{u + 1})) ≅
      (hoFunctor.map (underlyingPullback c)).toFunctor.obj (H.obj K)) := by
  obtain ⟨a⟩ := nonempty_iso_structureSheaf_of_isUnitVertex hone
  obtain ⟨b⟩ := nonempty_iso_structureSheaf_of_isUnitVertex hu
  have h₁ : H.obj K = hoObj (L.app (op ⦋0⦌) (ComposableArrows.mk₀ K)) := by subst hH; rfl
  rw [h₁]
  exact ⟨a ≪≫ eqToIso (congrArg (hoObj (X := (QCoh (deRham Y) : SSet.{u + 1})))
      (underlyingPullback_app_structureSheaf c).symm) ≪≫
    ((hoFunctor.map (underlyingPullback c)).toFunctor.mapIso b.symm :)⟩

include hc ht hL hL₀ e hu e₀ hu₀ hk hH hH₀ hθ hone in
/-- **The maps from the unit into the images of the shifts of the field are extensions**,
semilinearly. -/
theorem exists_unitExt_equiv (n : ℕ) :
    letI := hoPreadditive (isStableCategory_qcoh (deRham Y))
    ∃ u, IsShiftedField (k := k) n u ∧
      ∃ β : ((hoObj one : hoFunctor.obj (QCoh (deRham Y) : SSet.{u + 1})) ⟶
          (hoFunctor.map (underlyingPullback (deRhamMap (toPoint Y)))).toFunctor.obj u) →+
          Ext (structureModule X) (structureModule X) n,
        Function.Bijective β ∧ ∃ τ : k ≃+* k, ∀ (a : k) (σ : u ⟶ u),
          (hoEvaluation k).map σ = hoScalar a _ →
            ∀ f, β (f ≫
                (hoFunctor.map (underlyingPullback (deRhamMap (toPoint Y)))).toFunctor.map σ)
              = τ a • β f := by
  let φ := deRhamMap (toPoint Y)
  have hφ : c ≫ deRhamMap p ≫ deRhamMap (toPoint W₀) = φ := hom_ext_deRham_point _ _
  have hP := isStableCategory_qcoh (deRham (Prestack.point k))
  have hY := isStableCategory_qcoh (deRham Y)
  have := hP.quasicategory
  have := hY.quasicategory
  let := hoPreadditive hP
  let := hoPreadditive hY
  have := hasZeroObject_hoFunctor hP.exists_zero
  have := hasZeroObject_hoFunctor hY.exists_zero
  let := suspensionHasShift hP
  let := suspensionHasShift hY
  have := additive_shiftFunctor_hoFunctor hP
  have := additive_shiftFunctor_hoFunctor hY
  let := cofiberPretriangulated hP (suspensionShiftIso hP)
  let := cofiberPretriangulated hY (suspensionShiftIso hY)
  obtain ⟨hG, -⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (C := (QCoh (deRham (Prestack.point k)) : SSet.{u + 1})) (D := (QCoh (deRham Y) : SSet.{u + 1}))
    (F := underlyingPullback φ) (preservesSmallColimits_underlyingPullback_field φ)
    hY.exists_zero (suspensionShiftIso hP) (suspensionShiftIso hY) hP.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh _) fun _ => inferInstance)
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  obtain ⟨s, ρ, hρ⟩ := exists_ringEquiv_end_structureSheaf hL₀ e₀ hu₀ hH₀ hk ht
  obtain ⟨θ₁, hθ₁⟩ := hθ
  have hu' := isShiftedField_shift (isShiftedField_structureSheaf (k := k)) n
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_end hu'
  let G := (hoFunctor.map (underlyingPullback φ)).toFunctor
  let Gq := (hoFunctor.map (underlyingPullback (deRhamMap p))).toFunctor
  let Gc := (hoFunctor.map (underlyingPullback c)).toFunctor
  let T := (hoFunctor.map (underlyingPullback (deRhamMap (toPoint W₀)))).toFunctor
  have hGeq : G = T ⋙ Gq ⋙ Gc := by
    change (hoFunctor.map (underlyingPullback φ)).toFunctor = _
    rw [← hφ, underlyingPullback_comp, underlyingPullback_comp, Functor.map_comp, Functor.map_comp]
    rfl
  obtain ⟨θ, hact⟩ := exists_iso_of_eq_comp (s := fun a => s a) hGeq ρ θ₁
    (fun a => H₀.map (a • 𝟙 K₀))
    (fun a => H.map (a • 𝟙 K)) hρ hθ₁
  have hL' := isLocalization_comp_underlyingPullback hc hL
  have hH' := nerveToHo_comp_underlyingPullback (c := c) hH
  obtain ⟨β, hβ⟩ := exists_structureExt_equiv hY (suspensionShiftIso hY) hL' hH' e n
  obtain ⟨i⟩ := nonempty_iso_unit (c := c) hu hH hone
  have hswap (a : k) (f : (H ⋙ Gc).obj K ⟶ ((H ⋙ Gc).obj K)⟦(n : ℤ)⟧) :
      f ≫ ((H ⋙ Gc).map (a • 𝟙 K))⟦(n : ℤ)⟧' = (H ⋙ Gc).map (a • 𝟙 K) ≫ f := by
    obtain ⟨Z, hZ, hZs⟩ := exists_hoEndo_commShift_of_isLocalizationAt hY
      (isLocalizationAt_mem_of_isLocalization hL')
      { app := fun M => a • 𝟙 M
        naturality := fun M N g => (Linear.comp_smul (R := k) M N N g a (𝟙 N)).trans
          ((congrArg (a • ·) ((Category.comp_id g).trans (Category.id_comp g).symm)).trans
            (Linear.smul_comp (R := k) M M N a (𝟙 M) g).symm) }
    have hZK : Z.app ((H ⋙ Gc).obj K) = (H ⋙ Gc).map (a • 𝟙 K) := by
      rw [← hH']
      exact hZ K
    rw [← hZK, hZs (suspensionShiftIso hY)]
    exact Z.naturality f
  obtain ⟨β', hβ', τ, hτ⟩ := exists_semilinear_of_commShift G θ i (n : ℤ) s σ
    (fun a => (H ⋙ Gc).map (a • 𝟙 K)) hact hswap β hβ
  refine ⟨_, hu', β', hβ', τ, fun a σ' hσ' f => ?_⟩
  have : (hoEvaluation k).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingEvaluation_groundDeRhamPoint k)
  have hσa : σ' = σ a := (hoEvaluation k).map_injective (hσ'.trans (hσ a).symm)
  exact (congrArg (fun x => β' (f ≫ G.map x)) hσa).trans (hτ a f)

include hc hL e hu hH hone in
/-- **There are no maps from the unit into the images of negative shifts of the field.** -/
theorem exists_subsingleton_hom_unit {n : ℤ} (hn : n < 0) :
    ∃ u, IsShiftedField (k := k) n u ∧
      Subsingleton ((hoObj one : hoFunctor.obj (QCoh (deRham Y) : SSet.{u + 1})) ⟶
        (hoFunctor.map (underlyingPullback (deRhamMap (toPoint Y)))).toFunctor.obj u) := by
  have hP := isStableCategory_qcoh (deRham (Prestack.point k))
  have hY := isStableCategory_qcoh (deRham Y)
  have := hP.quasicategory
  have := hY.quasicategory
  let := hoPreadditive hY
  let := suspensionHasShift hP
  let := suspensionHasShift hY
  obtain ⟨i⟩ := nonempty_iso_unit (c := c) hu hH hone
  have := subsingleton_hom_shift_structure hY (suspensionShiftIso hY)
    (isLocalization_comp_underlyingPullback hc hL) (nerveToHo_comp_underlyingPullback hH) e hn
  let v : (QCoh (deRham (Prestack.point k)) : SSet.{u + 1}) _⦋0⦌ :=
    structureSheaf (deRham (Prestack.point k))
  let φ := deRhamMap (toPoint Y)
  refine ⟨(hoObj v)⟦n⟧, isShiftedField_shift isShiftedField_structureSheaf n, ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, hoObj w = (hoObj v)⟦n⟧ := ⟨((hoObj v)⟦n⟧).as.as, rfl⟩
  have hs := IsShift.map (F := underlyingPullback φ) (fun _ _ h =>
      isSuspension_map (fun d x hd => (preservesSmallColimits_iff _).1
          (preservesSmallColimits_underlyingPullback_field φ)
          (Λ[2, 0] : SSet.{u + 1}) (small_horn_two 0) d x hd)
        (fun z hz => isZeroVertex_app_of_preservesSmallColimits
          (preservesSmallColimits_underlyingPullback_field φ) hY.exists_zero hz) h)
    ((isShift_iff (suspensionShiftIso hP) hP n v w).2 ⟨eqToIso hw.symm⟩)
  obtain ⟨a⟩ := (isShift_iff (suspensionShiftIso hY) hY n _ _).1 hs
  obtain ⟨b⟩ := nonempty_iso_structureSheaf_of_isUnitVertex hone
  rw [← hw]
  exact @Equiv.subsingleton _ _ (i.homCongr (a.symm ≪≫ (shiftFunctor _ n).mapIso
    (eqToIso (congrArg hoObj (underlyingPullback_app_structureSheaf φ)) ≪≫ b.symm ≪≫ i))) this

end Unit

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
