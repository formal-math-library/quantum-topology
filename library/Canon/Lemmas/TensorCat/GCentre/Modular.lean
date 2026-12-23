import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.GCentre.Fusion
import Canon.Lemmas.TensorCat.GCentre.Neutral
import Canon.Lemmas.TensorCat.GCentre.Structure
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.ReverseMuger
import Canon.TensorCat.GRibbon

/-!
# The S-matrix of the neutral component of the `G`-centre is invertible

In degree `1` the `G`-centre is the Drinfeld centre of the neutral component, and its braiding is
the reverse of the braiding of that centre, so the S-matrix is the one of a modular category.

* `Grading.Crossing.trivialBraiding_hom_f`: the braiding in degree `1` is an inverse half-braiding.
* `Grading.IsGFusion.centre_isUnit_det`: the S-matrix is invertible.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w w' v u

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Grading

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C}

/-- The braiding of an object of degree `1` of the `G`-centre with an object is the inverse of the
half-braiding of the second object. -/
theorem Crossing.trivialBraiding_hom_f [IsIdempotentComplete C] (a : ∀ g, Anchor k γ g)
    (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) (X Y : γ.GCentre)
    (hX : γ.component 1 X.1) :
    ((Crossing.structure' a cr).trivialBraiding X hX Y).hom.f = (Y.2.β X.1 hX).inv :=
  ((Crossing.isOver_unitIso a cr Y) X.1 hX).trans (Crossing.whiskerLeft_id_f_comp X.1 Y _)

variable [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsAlgClosed k]

/-- **The S-matrix of the neutral component of the `G`-centre is invertible.** -/
theorem IsGFusion.centre_isUnit_det [IsIdempotentComplete C] (hγ : γ.IsGFusion k)
    (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, (PivotalCategoryB.dim (I i) ≫ PivotalCategoryB.dim (I i)) ≠ 0)
    (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) (n : ℕ) (I : Fin n → γ.GCentre)
    (h : (GCentre.grading γ).IsRepresentativeSimples k 1 I) :
    letI := GCentre.rightRigid γ
    letI := GCentre.pivotal γ
    IsUnit (Matrix.of fun i j => PivotalCategoryB.scalarTrace k
      (((Crossing.structure' hγ.anchor cr).trivialBraiding (I i) (h.mem i) (I j)).hom ≫
        ((Crossing.structure' hγ.anchor cr).trivialBraiding (I j) (h.mem j) (I i)).hom)).det := by
  classical
  let _ := GCentre.rightRigid γ
  let _ := GCentre.pivotal γ
  let P := γ.component 1
  let _ : RigidCategory P.FullSubcategory := γ.componentRigid
  let _ : PivotalCategoryB P.FullSubcategory :=
    P.pivotalFullSubcategory fun _ hX => γ.rightDual_mem hX
  have : IsSpherical P.FullSubcategory :=
    P.isSpherical_fullSubcategory fun _ hX => γ.rightDual_mem hX
  have hN : IsFusion k P.FullSubcategory := hγ.isFusion_component_one
  have hcd := hγ.categoryDim_component_one_ne_zero hdim
  have hZ : IsFusion k (DrinfeldCenter P.FullSubcategory) :=
    DrinfeldCenter.isFusion_of_isFusion k hN hcd
  have hdimZ := DrinfeldCenter.categoryDim_ne_zero k hN hcd
  have hM := hasTrivialMugerCenter_reverseBraiding
    (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k hN)
  have := (DrinfeldCenter.forget_additive : (DrinfeldCenter.forget P.FullSubcategory).Additive)
  let J : Fin n → DrinfeldCenter P.FullSubcategory := fun i => GCentre.toCenter (I i) (h.mem i)
  have hs : ∀ i, Function.Bijective (algebraMap k (End (J i))) := fun i => by
    refine ⟨fun a b hab => (h.end_scalar i).1 ?_, fun f => ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hab
      exact GCentre.hom_ext
        (congrArg (fun g : J i ⟶ J i => ((DrinfeldCenter.forget _).map g).hom) hab)
    · obtain ⟨a, ha⟩ := (h.end_scalar i).2 (GCentre.ofCenterHom f)
      rw [Algebra.algebraMap_eq_smul_one] at ha
      refine ⟨a, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact DrinfeldCenter.hom_ext (ObjectProperty.hom_ext _ (congrArg (fun g => g.f) ha))
  obtain ⟨e, he⟩ := Splitting.exists_equiv_simpleClass_self hs
    (fun i j hij f => DrinfeldCenter.hom_ext (ObjectProperty.hom_ext _
      (congrArg (fun g => g.f) (h.eq_zero i j hij (GCentre.ofCenterHom f))))) fun X => by
      obtain ⟨D⟩ := h.nonempty_decomposition
        (X := GCentre.ofCenter X) ((DrinfeldCenter.forget _).obj X).property
      refine ⟨D.n, fun a => ⟨D.idx a, GCentre.toCenterHom _ (h.mem _) (D.π a),
        GCentre.toCenterHom (h.mem _) _ (D.ι a)⟩,
        DrinfeldCenter.hom_ext (ObjectProperty.hom_ext _ ?_)⟩
      rw [Functor.map_sum]
      change P.ι.map (∑ a, _) = _
      rw [Functor.map_sum]
      exact (GCentre.sum_f _ _).symm.trans (congrArg (fun g => g.f) D.total)
  let _ : BraidedCategory (DrinfeldCenter P.FullSubcategory) := reverseBraiding _
  let _ : Fintype (SimpleClass (DrinfeldCenter P.FullSubcategory)) := Fintype.ofEquiv _ e
  have hdet := ((isModular_pivotalTwist_iff_categoryDim k).2 ⟨hdimZ, hM⟩).isUnit_det_sMatrix k
  rw [← Matrix.det_submatrix_equiv_self e] at hdet
  convert hdet using 2
  ext i j
  rw [Matrix.of_apply, Matrix.submatrix_apply, sMatrix, PivotalCategoryB.scalarTrace,
    ← sPairing_congr _ (he i).some (he j).some, sPairing, ribbonTrace,
    pivotalTwist_hom_app_comp_drinfeldMorphism]
  let M : J i ⊗ J j ⟶ J i ⊗ J j := (β_ (J i) (J j)).hom ≫ (β_ (J j) (J i)).hom
  let T : I i ⊗ I j ⟶ I i ⊗ I j :=
    ((Crossing.structure' hγ.anchor cr).trivialBraiding (I i) (h.mem i) (I j)).hom ≫
      ((Crossing.structure' hγ.anchor cr).trivialBraiding (I j) (h.mem j) (I i)).hom
  change endScalar k (PivotalCategoryB.leftTrace T) = endScalar k (PivotalCategoryB.rightTrace M)
  have hTM : T.f = ((DrinfeldCenter.forget _).map M).hom := by
    let _ := DrinfeldCenter.instBraidedCategory (C := P.FullSubcategory)
    have key : ∀ (X Y : DrinfeldCenter P.FullSubcategory),
        (DrinfeldCenter.forget _).map (β_ X Y).inv =
          (DrinfeldCenter.halfBraiding X ((DrinfeldCenter.forget _).obj Y)).inv := fun X Y =>
      congrArg Iso.inv (Iso.ext (DrinfeldCenter.forget_map_braiding_hom X Y) :
        (DrinfeldCenter.forget _).mapIso (β_ X Y) = DrinfeldCenter.halfBraiding X _)
    change T.f = ((DrinfeldCenter.forget _).map ((β_ (J j) (J i)).inv ≫ (β_ (J i) (J j)).inv)).hom
    rw [Functor.map_comp, key, key]
    exact congrArg₂ (· ≫ ·) (Crossing.trivialBraiding_hom_f hγ.anchor cr (I i) (I j) (h.mem i))
      (Crossing.trivialBraiding_hom_f hγ.anchor cr (I j) (I i) (h.mem j))
  have hL : endScalar k (PivotalCategoryB.leftTrace T) • 𝟙 (𝟙_ C) =
      PivotalCategoryB.leftTrace T.f := by
    obtain ⟨c, hc⟩ := (hγ.centre_isGFusion hdim).unit_end.2 (PivotalCategoryB.leftTrace T)
    exact congrArg (fun g => g.f)
      (endScalar_smul_self k ⟨c, (Algebra.algebraMap_eq_smul_one c).symm.trans hc⟩)
  have hR : endScalar k (PivotalCategoryB.rightTrace M) • 𝟙 (𝟙_ C) =
      PivotalCategoryB.rightTrace ((DrinfeldCenter.forget _).map M).hom := by
    obtain ⟨c, hc⟩ := (IsTensor.unit_end (k := k) (C := DrinfeldCenter P.FullSubcategory)).2
      (PivotalCategoryB.rightTrace M)
    refine (congrArg (fun g : 𝟙_ (DrinfeldCenter P.FullSubcategory) ⟶ 𝟙_ _ =>
      ((DrinfeldCenter.forget _).map g).hom)
      (endScalar_smul_self k ⟨c, (Algebra.algebraMap_eq_smul_one c).symm.trans hc⟩)).trans ?_
    exact congrArg (fun g => g.hom) (DrinfeldCenter.forget_map_rightTrace M)
  have hTM' : PivotalCategoryB.leftTrace T.f =
      PivotalCategoryB.rightTrace ((DrinfeldCenter.forget _).map M).hom :=
    (IsSpherical.leftTrace_eq_rightTrace (C := C) T.f).trans
      (congrArg (fun g => PivotalCategoryB.rightTrace g) hTM)
  refine hγ.unit_end.1 ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact hL.trans (hTM'.trans hR.symm)

end Grading

end TensorCat
