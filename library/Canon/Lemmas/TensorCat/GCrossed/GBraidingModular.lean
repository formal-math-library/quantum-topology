import Canon.Lemmas.FurtherTheory.CrossedRibbon.SMatrix
import Canon.Lemmas.FurtherNotions.KirbyColour
import Canon.Lemmas.TensorCat.GCrossed.GBraidingTwist

/-!
# Modular crossed categories in the form of Turaev and Virelizier

The `S`-matrix of Turaev and Virelizier is made from their braiding, which is inverse to the crossed
braiding of a braided `G`-crossed category.  The two matrices differ by a permutation of the rows,
which exchanges the simple objects with their duals, so that one is invertible exactly when the
other is.

* `TensorCat.GBraiding.IsModular`: a `G`-modular category in their sense.
* `TensorCat.BraidedGCrossed.isGModular_iff`: the two notions of `G`-modular categories agree.
-/

open CategoryTheory MonoidalCategory MulOpposite BraidedCategory

universe w w' v u

noncomputable section

namespace TensorCat

section Braided

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [PivotalCategoryB D] [IsSpherical D]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- The trace of the inverse double braiding with `X` is that of the double braiding with its
dual. -/
theorem leftTrace_braiding_inv (X V : D) :
    PivotalCategoryB.leftTrace ((β_ V X).inv ≫ (β_ X V).inv) =
      PivotalCategoryB.leftTrace ((β_ V (Xᘁ : D)).hom ≫ (β_ (Xᘁ : D) V).hom) := by
  rw [PivotalCategoryB.leftTrace_tensor, ← FurtherNotions.KirbyColour.encircle_dual X (Xᘁ : D) V,
    IsSpherical.leftTrace_eq_rightTrace, IsSpherical.leftTrace_eq_rightTrace,
    PivotalCategoryB.rightTrace_tensor]
  exact congrArg PivotalCategoryB.rightTrace (Pivotal.rightPartialTrace_eq_of_matesAgree _ _ _
    (PivotalCategoryB.matesAgree_id_rightDual X) _)

end Braided

theorem GroupAction.comap_unitIso_hom_app {G : Type w} [Group G] {H : Type w'} [Group H]
    {C : Type u} [Category.{v} C] [MonoidalCategory C] (T : GroupAction G C) (f : H →* G) (X : C) :
    (T.comap f).unitIso.hom.app X =
      eqToHom (congrArg (fun m => (T.F m).obj X) (map_one f)) ≫ T.unitIso.hom.app X := by
  have := T.isEquivalence (f 1)
  apply (T.F (f 1)).map_injective
  have key : ∀ (c d : G) (hc : c = 1) (hd : c * c = d) (h : d = c),
      (T.mulIso hd).hom.app X ≫ eqToHom (congrArg (fun m => (T.F m).obj X) h) =
        (T.F c).map (eqToHom (congrArg (fun m => (T.F m).obj X) hc) ≫ T.unitIso.hom.app X) := by
    rintro _ d rfl hd rfl
    simp [mulIso, map_unitIso_hom_app, congrIso_hom_app]
  have h₁ := (T.comap f).map_unitIso_hom_app X
  rw [NatTrans.comp_app, congrIso_hom_app] at h₁
  exact h₁.trans (key _ _ (map_one f) (map_mul f 1 1).symm (by simp))

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

namespace GBraiding

variable {γ : Grading G C} {φ : GroupAction Gᵐᵒᵖ C}

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The braiding `(id_Y ⊗ (φ_0)_X⁻¹) τ_{X,Y} : X ⊗ Y ⟶ Y ⊗ X` of the neutral component. -/
def neutralBraiding (B : GBraiding k γ φ) (X Y : C) (hY : γ.component 1 Y) : X ⊗ Y ⟶ Y ⊗ X :=
  (B.τ 1 X Y hY).hom ≫ Y ◁ φ.unitIso.hom.app X

/-- A `G`-modular category in the form of Turaev and Virelizier: a `G`-ribbon additive `G`-fusion
category whose `S`-matrix, the traces of the double braidings of the simple objects of degree `1`,
is invertible. -/
def IsModular (B : GBraiding k γ φ) : Prop :=
  γ.IsGFusion k ∧ B.IsRibbon ∧
    ∀ (n : ℕ) (I : Fin n → C) (h : γ.IsRepresentativeSimples k 1 I),
      IsUnit (Matrix.of fun i j => PivotalCategoryB.scalarTrace k
        (B.neutralBraiding (I i) (I j) (h.mem j) ≫ B.neutralBraiding (I j) (I i) (h.mem i))).det

end GBraiding

namespace BraidedGCrossed

variable (S : BraidedGCrossed k G C)

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The braiding of the neutral component in the form of Turaev and Virelizier is the inverse of the
one in degree `1`. -/
theorem neutralBraiding_gBraiding (X Y : C) (hY : S.grading.component 1 Y) :
    S.gBraiding.neutralBraiding X Y hY = (S.trivialBraiding Y hY X).inv := by
  have hu : S.action.unitIso.hom.app ((S.action.F 1⁻¹).obj X) ≫
      S.action.crossing.unitIso.hom.app X =
        (S.action.cancelIso (mul_inv_cancel 1)).hom.app X := by
    rw [GroupAction.unitIso_hom_app_F]
    refine (congrArg _ (S.action.comap_unitIso_hom_app _ X)).trans ((Category.assoc _ _ _).trans
      ((congrArg _ (eqToHom_trans_assoc _ _ _)).trans ?_))
    simp [GroupAction.cancelIso, GroupAction.mulIso, GroupAction.congrIso_hom_app]
  have hn := S.trivialBraiding_naturality_right Y hY (S.action.crossing.unitIso.hom.app X)
  have h : Y ◁ S.action.crossing.unitIso.hom.app X ≫ (S.trivialBraiding Y hY X).hom =
      (S.unexchange 1 X Y hY).hom := by
    refine hn.trans ?_
    rw [trivialBraiding_hom, Category.assoc]
    refine (congrArg _ (comp_whiskerRight _ _ _).symm).trans ?_
    exact congrArg (fun t => (S.braiding 1 Y hY ((S.action.F 1⁻¹).obj X)).hom ≫ t ▷ Y) hu
  refine (Iso.comp_hom_eq_id _).1 ?_
  rw [GBraiding.neutralBraiding, Category.assoc]
  exact (congrArg (_ ≫ ·) h).trans (S.unexchange 1 X Y hY).inv_hom_id

/-- The trace of the inverse double braiding with `X` is that of the double braiding with its
dual. -/
theorem scalarTrace_trivialBraiding_inv [IsSpherical C] {X V : C} (hX : S.grading.component 1 X)
    (hX' : S.grading.component 1 (Xᘁ : C)) (hV : S.grading.component 1 V) :
    PivotalCategoryB.scalarTrace k
        ((S.trivialBraiding V hV X).inv ≫ (S.trivialBraiding X hX V).inv) =
      PivotalCategoryB.scalarTrace k
        ((S.trivialBraiding V hV (Xᘁ : C)).hom ≫ (S.trivialBraiding (Xᘁ : C) hX' V).hom) := by
  have := S.grading.monoidalPreadditive
  let P := S.grading.component 1
  let _ := DefectTQFT.GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := P.pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have : IsSpherical P.FullSubcategory :=
    P.isSpherical_fullSubcategory fun _ hX => S.grading.rightDual_mem hX
  have h := leftTrace_braiding_inv (⟨X, hX⟩ : P.FullSubcategory) ⟨V, hV⟩
  exact congrArg (fun t => endScalar k t.hom) h

/-- The `S`-matrix of Turaev and Virelizier is invertible exactly when that of the crossed braiding
is. -/
theorem isUnit_det_neutralBraiding_iff [IsSpherical C] (hF : S.grading.IsGFusion k) {n : ℕ}
    {I : Fin n → C} (h : S.grading.IsRepresentativeSimples k 1 I) :
    IsUnit (Matrix.of fun i j => PivotalCategoryB.scalarTrace k
        (S.gBraiding.neutralBraiding (I i) (I j) (h.mem j) ≫
          S.gBraiding.neutralBraiding (I j) (I i) (h.mem i))).det ↔
      IsUnit (Matrix.of fun i j => PivotalCategoryB.scalarTrace k
        ((S.trivialBraiding (I i) (h.mem i) (I j)).hom ≫
          (S.trivialBraiding (I j) (h.mem j) (I i)).hom)).det := by
  have := S.grading.monoidalPreadditive
  have := hF.linear
  have h' : S.grading.IsRepresentativeSimples k 1⁻¹ I := by rwa [inv_one]
  obtain ⟨e, he⟩ := DefectTQFT.KirbyColour.exists_equiv_dual hF h h'
  have hM : (Matrix.of fun i j => PivotalCategoryB.scalarTrace k
      (S.gBraiding.neutralBraiding (I i) (I j) (h.mem j) ≫
        S.gBraiding.neutralBraiding (I j) (I i) (h.mem i))) =
      ((Matrix.of fun i j => PivotalCategoryB.scalarTrace k
        ((S.trivialBraiding (I i) (h.mem i) (I j)).hom ≫
          (S.trivialBraiding (I j) (h.mem j) (I i)).hom)).submatrix id e).transpose := by
    ext i j
    rw [Matrix.of_apply, neutralBraiding_gBraiding, neutralBraiding_gBraiding,
      S.scalarTrace_trivialBraiding_inv (h.mem i) (S.grading.rightDual_mem (h.mem i)) (h.mem j)]
    exact FurtherTheory.scalarTrace_trivialBraiding_congr _ _ _ _ (Iso.refl _) (he i).1.some
  rw [hM, Matrix.det_transpose, Matrix.det_permute', isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]

/-- **The two notions of `G`-modular categories agree**: a braided `G`-crossed pivotal category is
`G`-modular exactly when the crossing `φ_α = T_{α⁻¹}` and the braiding `τ` of Turaev and Virelizier
that it gives are `G`-modular in their sense. -/
theorem isGModular_iff : S.IsGModular ↔ S.gBraiding.IsModular := by
  refine and_congr_right fun hF => ?_
  rw [← isGRibbon_iff]
  refine ⟨fun h => ⟨h.2.1, fun n I hI => ?_⟩, fun h => ⟨h.1.isSpherical, h.1, fun n I hI => ?_⟩⟩
  · have := h.1
    exact (S.isUnit_det_neutralBraiding_iff hF hI).2 (h.2.2 n I hI)
  · have := h.1.isSpherical
    exact (S.isUnit_det_neutralBraiding_iff hF hI).1 (h.2 n I hI)

end BraidedGCrossed

end TensorCat
