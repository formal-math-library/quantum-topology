import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.ShiftedUnit
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FamilyLoops

/-!
# Cohomology along an affine space as a direct image

The cohomology of a crystal along an affine space that is locally closed in a proper scheme is the
direct image of its tensor product with a crystal on that scheme.

## Main results

* `SatakeTheory.Transforms.nonempty_tensorLeft_extend_iso`
* `SatakeTheory.HeckeSlices.exists_isPushed_spaceCohomology`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry LanglandsStatement
open DerivedGeometry LanglandsStatement.PuncturedDiscData SatakeTheory.CoarseFunctor
open SatakeTheory.Transforms
open CartesianMonoidalCategory (fst snd)

/-- The product of a map with an object as a base change. -/
theorem CategoryTheory.isPullback_prod_lift {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    [HasBinaryProducts C] (S : C) {U Γ : C} (v : U ⟶ Γ) :
    IsPullback (prod.lift (snd U S) (fst U S ≫ v)) (fst U S) prod.snd v :=
  ⟨⟨prod.lift_snd _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => CartesianMonoidalCategory.lift s.snd (s.fst ≫ prod.fst))
    (fun s => by ext1 <;> simp [prod.lift_fst, prod.lift_snd, s.condition]) (fun s => by simp)
    fun s z h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _ (by simp [h₂])
      (by simp [← h₁, prod.lift_fst])⟩⟩

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

namespace Transforms

/-- **Tensor products with extensions by zero** are extensions by zero of tensor products. -/
theorem nonempty_tensorLeft_extend_iso {A U Y Γ : Over (Spec (.of k))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType Γ.hom] [QuasiCompact Γ.hom] [IsSeparated Γ.hom] {a : A ⟶ Y} {q : A ⟶ U}
    {p : Y ⟶ Γ} {v : U ⟶ Γ} [IsImmersion a.left] [IsImmersion v.left] (sq : IsPullback a q p v)
    (L : Transforms.Crystals (schemePoints U)) :
    Nonempty (tensorLeft ((Crystals.pull (schemeMap p)).obj ((extend v).obj L)) ≅
      Crystals.pull (schemeMap a) ⋙ tensorLeft ((Crystals.pull (schemeMap q)).obj L) ⋙
        extend a) := by
  let K := (Crystals.pull (schemeMap p)).obj ((extend v).obj L)
  have e : (Crystals.pull (schemeMap a)).obj K ≅ (Crystals.pull (schemeMap q)).obj L :=
    (pullComp a p).app _ ≪≫ eqToIso (by rw [sq.w]) ≪≫ ((pullComp q v).app _).symm ≪≫
      (Crystals.pull (schemeMap q)).mapIso ((extendPullIso v).app L)
  refine nonempty_iso_of_isSupportedOn a (fun P F _ _ y hy => ?_)
    (fun _ => isSupportedOn_extend a _) ?_
  · have hK : IsZero ((Crystals.pull (schemeMap y)).obj K) := by
      refine (isZero_pull_pull_iff y p).2 (isSupportedOn_extend v L F (y ≫ p) ?_)
      refine (disjoint_or_exists_comp_eq v (y ≫ p)).resolve_right ?_
      rintro ⟨y', hy'⟩
      exact Set.disjoint_left.1 hy ⟨Classical.arbitrary (PrimeSpectrum F), rfl⟩
        ⟨(sq.lift y y' hy'.symm).left _, congrArg (fun f : _ ⟶ Y => f.left _) (sq.lift_fst _ _ _)⟩
    exact ((tensorRight _).map_isZero hK).of_iso
      (Functor.Monoidal.μIso (Crystals.pull (schemeMap y)) K P).symm
  · exact (Functor.Monoidal.commTensorLeft (Crystals.pull (schemeMap a)) K).symm ≪≫
      Functor.isoWhiskerLeft _ ((tensoringLeft _).mapIso e ≪≫ (Functor.rightUnitor _).symm ≪≫
        Functor.isoWhiskerLeft _ (extendPullIso a).symm)

/-- Shifts to both sides of a functor that commutes with them cancel. -/
theorem nonempty_shift_comp_shift_iso {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ]
    [HasShift D ℤ] (R : C ⥤ D) [R.CommShift ℤ] {T : C ⥤ C} {n : ℤ} (l : T ≅ shiftFunctor C (-n)) :
    Nonempty (T ⋙ R ⋙ shiftFunctor D n ≅ R) :=
  ⟨Functor.isoWhiskerRight l _ ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (R.commShiftIso (-n)) (shiftFunctor D n) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft R (shiftFunctorCompIsoId D (-n) n (by simp)) ≪≫ R.rightUnitor⟩

/-- **Direct images of tensor products** in terms of functors, with actions. -/
theorem isPushed_of_iso_comp {X Y : ClassicalPrestack k}
    {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {L : Crystals X ⥤ Crystals Y}
    (b : L ⊣ Crystals.pull f) {K : Crystals X} {G : Crystals X ⥤ Crystals Y} [G.Additive]
    [G.Linear k] (e : tensorLeft K ⋙ L ≅ G) {B : Type u} [CommRing B] [Algebra k B]
    {P : Crystals X} (π : B →ₐ[k] End P) : IsPushed f (tensorAction K π) (mapAction G π) := by
  refine ⟨b.unit.app (K ⊗ P) ≫ (Crystals.pull f).map (e.app P).hom,
    (Functor.IsUniversalArrowTo.postcomp_iff (e.app P).hom _).2 (b.isUniversalArrowTo_unit _),
      fun x => ?_⟩
  have h := (b.unit.naturality_assoc (K ◁ (π x : P ⟶ P)) ((Crystals.pull f).map (e.app P).hom))
  refine h.trans ?_
  rw [Category.assoc]
  refine congrArg (_ ≫ ·) (((Crystals.pull f).map_comp _ _).symm.trans ?_)
  exact (congrArg (Crystals.pull f).map (e.hom.naturality (π x : P ⟶ P))).trans
    ((Crystals.pull f).map_comp _ _)

/-- **Cohomology along a locally closed affine space** in a proper scheme, as a direct image along
this scheme. -/
theorem exists_tensorLeft_comp_iso {m : ℕ} {S Γ : Over (Spec (.of k))} [Smooth S.hom]
    [QuasiCompact S.hom] [IsSeparated S.hom] [IsProper Γ.hom] (v : affineSpace k m ⟶ Γ)
    [IsImmersion v.left]
    {L : Transforms.Crystals (schemePoints (S ⨯ Γ)) ⥤ Transforms.Crystals (schemePoints S)}
    (b : L ⊣ Crystals.pull (schemeMap prod.fst))
    {R : Transforms.Crystals (schemePoints (affineSpace k m ⊗ S)) ⥤
      Transforms.Crystals (schemePoints S)}
    (adj : Crystals.pull (schemeMap (snd (affineSpace k m) S)) ⊣ R) :
    ∃ E : Transforms.Crystals (schemePoints Γ),
      Nonempty (tensorLeft ((Crystals.pull (schemeMap prod.snd)).obj E) ⋙ L ≅
        Crystals.pull (schemeMap (prod.lift (snd (affineSpace k m) S) (fst _ _ ≫ v))) ⋙ R) := by
  have sq := isPullback_prod_lift S v
  have : IsImmersion (prod.lift (snd (affineSpace k m) S) (fst _ _ ≫ v)).left :=
    MorphismProperty.of_isPullback (P := @IsImmersion) (sq.map (Over.forget _)).flip
      ‹IsImmersion v.left›
  have : IsProper (prod.fst : S ⨯ Γ ⟶ S).left := isProper_prod_fst_left
  have : LocallyOfFiniteType (S ⨯ Γ).hom := Over.w (prod.fst : S ⨯ Γ ⟶ S) ▸ inferInstance
  have : QuasiCompact (S ⨯ Γ).hom := Over.w (prod.fst : S ⨯ Γ ⟶ S) ▸ inferInstance
  have : IsSeparated (S ⨯ Γ).hom := Over.w (prod.fst : S ⨯ Γ ⟶ S) ▸ inferInstance
  let := adj.rightAdjointCommShift ℤ
  obtain ⟨i⟩ := nonempty_extend_comp_iso_cohomology b adj (prod.lift_fst _ (fst _ _ ≫ v))
  obtain ⟨j⟩ := nonempty_tensorLeft_extend_iso sq ((𝟙_ _)⟦(-(2 * m) : ℤ)⟧)
  obtain ⟨l⟩ := Crystals.nonempty_tensorRight_pull_iso (schemeMap (fst (affineSpace k m) S))
    (-(2 * m) : ℤ)
  obtain ⟨r⟩ := nonempty_shift_comp_shift_iso R (BraidedCategory.tensorLeftIsoTensorRight _ ≪≫ l)
  exact ⟨_, ⟨Functor.isoWhiskerRight j L ≪≫ Functor.isoWhiskerLeft _
    (Functor.isoWhiskerLeft _ i ≪≫ r)⟩⟩

end Transforms

namespace HeckeSlices

variable {W : CommAlgCat.{u} k} {m : ℕ}

variable (W m) in
omit [CharZero k] in
/-- The product with an affine space. -/
theorem exists_prodAlgebra_iso : ∃ t : testScheme (prodAlgebra W (coordinates k m)) ≅
    Transforms.affineSpace k m ⊗ testScheme W,
      t.hom ≫ fst _ _ = testHom (prodSnd W (coordinates k m)) ∧
        t.hom ≫ snd _ _ = testHom (prodFst W (coordinates k m)) := by
  have h := (isPullback_prodAlgebra W (coordinates k m)).flip
  refine ⟨Over.isoMk h.isoPullback ?_, Over.OverMorphism.ext h.isoPullback_hom_fst,
    Over.OverMorphism.ext h.isoPullback_hom_snd⟩
  exact (h.isoPullback_hom_fst_assoc _).trans (Over.w (testHom (prodSnd W (coordinates k m))))

/-- **Cohomology along a locally closed affine space** is the direct image of a tensor product. -/
theorem exists_isPushed_spaceCohomology (hW : Algebra.Smooth k W)
    {Γ : Over (Spec (CommRingCat.of k))} [IsProper Γ.hom]
    (v : testScheme (coordinates k m) ⟶ Γ) [IsImmersion v.left] :
    ∃ E : Transforms.Crystals (schemePoints Γ), ∀ {B : Type u} [CommRing B] [Algebra k B]
      {P : Transforms.Crystals (schemePoints (testScheme W ⨯ Γ))} (π : B →ₐ[k] End P),
      IsPushed (schemeMap (prod.fst : testScheme W ⨯ Γ ⟶ testScheme W))
        (tensorAction ((Crystals.pull (schemeMap prod.snd)).obj E) π)
        (mapAction (Crystals.pull (schemeMap (prod.lift (testHom (prodFst W (coordinates k m)))
          (testHom (prodSnd W (coordinates k m)) ≫ v))) ⋙ spaceCohomology W m) π) := by
  obtain ⟨t, h₁, h₂⟩ := exists_prodAlgebra_iso W m
  have : Smooth (testScheme W).hom := (smooth_iff_algSpec W).1 hW
  have : QuasiCompact (testScheme W).hom := inferInstanceAs (QuasiCompact (Spec.map _))
  have : IsSeparated (testScheme W).hom := inferInstanceAs (IsSeparated (Spec.map _))
  have : IsProper (prod.fst : testScheme W ⨯ Γ ⟶ _).left := isProper_prod_fst_left
  have := (hasDirectImages_schemeMap (prod.fst : testScheme W ⨯ Γ ⟶ _)).isRightAdjoint_pull
  let b := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap
    (prod.fst : testScheme W ⨯ Γ ⟶ _)))
  obtain ⟨c⟩ := nonempty_pull_hom_comp_inv_iso t
  obtain ⟨c'⟩ := nonempty_pull_hom_comp_inv_iso t.symm
  let d : Crystals.pull (schemeMap t.inv) ⊣ Crystals.pull (schemeMap t.hom) :=
    (CategoryTheory.Equivalence.mk _ _ c'.symm c).toAdjunction
  obtain ⟨E, ⟨e⟩⟩ := exists_tensorLeft_comp_iso v b
    (((spaceCohomologyAdjunction W m).comp d).ofNatIsoLeft (eqToIso (by
      rw [pull_schemeMap_comp, (Iso.inv_comp_eq t).2 h₂.symm])))
  refine ⟨E, fun π => isPushed_of_iso_comp b (e ≪≫ eqToIso ?_) π⟩
  rw [← Functor.assoc, pull_schemeMap_comp]
  congr 3
  ext1 <;> simp [prod.lift_fst, prod.lift_snd, ← h₁, ← h₂]

end HeckeSlices

end SatakeTheory

end
