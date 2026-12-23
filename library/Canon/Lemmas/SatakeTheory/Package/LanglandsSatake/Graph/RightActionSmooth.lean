import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.ProductFlat
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.RightAction

/-!
# The action of the jets on graphs is smooth

Composition with the graphs of jets has an inverse over the jets, composition with the graphs of
the inverse matrices. Hence it is smooth of the dimension of the jets, as the projection is.

## Main results

* `LanglandsSatake.isIso_lift_rightJetAction`
* `LanglandsSatake.smoothOfRelativeDimension_rightJetAction`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Relation

variable {A : Type u} [CommRing A] {ι κ : Type u} [Fintype ι] [DecidableEq ι]

/-- The graph of the identity is a unit on the right. -/
theorem relationComp_one_ker (N : Submodule A (ι ⊕ κ → A)) :
    relationComp N (LinearMap.ker
      (Matrix.fromCols (1 : Matrix ι ι A) (1 : Matrix ι ι A)).mulVecLin) = N := by
  ext x
  rw [← Sum.elim_comp_inl_inr x]
  simp only [mem_relationComp, mem_ker_fromCols_one, Matrix.one_mulVec]
  constructor
  · rintro ⟨β, h, e⟩
    rwa [eq_neg_of_add_eq_zero_left h]
  · exact fun h => ⟨-(x ∘ Sum.inl), add_neg_cancel _, by rwa [neg_neg]⟩

end Relation

section Factor

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K] {ι κ : Type u}
  [Fintype ι] [Fintype κ] [DecidableEq ι] {X : Over (Spec (CommRingCat.of k))}
  (p : X ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))

/-- Composing on the right with the graph of the identity changes no graph. -/
theorem lift_compHom_one_right (g : X ⟶ graphFactor k ι κ)
    (hone : ∃ D : Matrix ι ι K, 1 * D = 1) :
    prod.lift g (p ≫ matrixGraphHom (k := k) _ (fromRows_rightInverse hone)) ≫
      compHom k ι ι κ = g := by
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A) (_ : Algebra K A)
    (_ : IsScalarTower k K A) (N : Submodule A (ι ⊕ κ → A)),
      IsPointOf (x ≫ (g ≫ graphFactorι k ι κ).left) N ∧
        x ≫ p.left = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (fun y => exists_nhd_over_isPointOf p _ y) ?_
  rintro A x ⟨i, i', i'', N, hN, hx⟩
  have h := isPointOf_comp_matrixGraphHom p hx (1 : Matrix ι ι K) hone
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at h
  have hl := isPointOf_lift_compHom hN h
  rw [relationComp_one_ker] at hl
  have : IsOpenImmersion (graphFactorι k ι κ).left := isOpenImmersion_graphFactorι k ι κ
  refine (cancel_mono (graphFactorι k ι κ).left).1 ?_
  rw [point_comp, point_comp]
  exact hl.unique hN

end Factor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a b : ℕ)

section Cancel

variable {a b} {K : Type u} [CommRing K] [Algebra k K] {Z : Over (Spec (CommRingCat.of k))}
  (p : Z ⟶ baseOver k K) {C C' : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) K}
  (hC : ∀ j, ∃ D, C j * D = 1) (hC' : ∀ j, ∃ D, C' j * D = 1) (h : ∀ j, C' j * C j = 1)

include h in
/-- The graphs of inverse families cancel in composites on the right. -/
theorem lift_graphComp_cancel_right (g : Z ⟶ graphAmbient ρ a b) :
    prod.lift (prod.lift g (p ≫ translationGraph ρ C hC) ≫ graphComp ρ a a b)
      (p ≫ translationGraph ρ C' hC') ≫ graphComp ρ a a b = g := by
  have hone : ∀ j, ∃ D : Matrix (ρ.Slots j a) (ρ.Slots j a) K, 1 * D = 1 :=
    fun _ => ⟨1, one_mul 1⟩
  have e := congrArg (prod.lift (prod.lift g (p ≫ translationGraph ρ C hC))
    (p ≫ translationGraph ρ C' hC') ≫ ·) (graphComp_assoc ρ a a a b)
  simp only [prod.lift_map_assoc, Category.comp_id] at e
  rw [← Category.assoc _ (Limits.prod.associator _ _ _).hom, lift_associator_hom,
    prod.lift_map_assoc, Category.comp_id] at e
  rw [e, ← prod.comp_lift, Category.assoc, lift_translationGraph_comp ρ hC' hC
    fun j => ⟨1, by rw [h j, one_mul]⟩]
  simp only [h]
  refine graphAmbient_hom_ext ρ fun j => ?_
  rw [Category.assoc, graphComp_proj, prod.lift_map_assoc, Category.assoc, translationGraph_proj]
  exact lift_compHom_one_right p _ (hone j)

end Cancel

/-- **The shear of the action is an isomorphism.** -/
theorem isIso_lift_rightJetAction :
    IsIso (prod.lift (rightJetAction ρ a b) (prod.snd : _ ⟶ affineJetScheme k H (2 * a))) := by
  let D := fun j => (ρ.jetMatrix_rightInverse j a).choose
  have hD : ∀ j, ρ.jetMatrix j a * D j = 1 := fun j =>
    (ρ.jetMatrix_rightInverse j a).choose_spec
  have hD' : ∀ j, ∃ E, D j * E = 1 := fun j => ⟨_, mul_eq_one_comm.1 (hD j)⟩
  let T : affineJetScheme k H (2 * a) ⟶ graphAmbient ρ a a := translationGraph ρ D hD'
  let r' : graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a) ⟶ graphAmbient ρ a b :=
    prod.map (𝟙 _) T ≫ graphComp ρ a a b
  have cancel : ∀ {S S' : affineJetScheme k H (2 * a) ⟶ graphAmbient ρ a a},
      (∀ g, prod.lift (prod.lift g (prod.snd ≫ S) ≫ graphComp ρ a a b)
        ((prod.snd : graphAmbient ρ a b ⨯ _ ⟶ _) ≫ S') ≫ graphComp ρ a a b = g) →
      prod.lift (prod.map (𝟙 (graphAmbient ρ a b)) S ≫ graphComp ρ a a b) prod.snd ≫
        prod.lift (prod.map (𝟙 _) S' ≫ graphComp ρ a a b) prod.snd = 𝟙 _ := by
    intro S S' h
    have e : prod.map (𝟙 (graphAmbient ρ a b)) S = prod.lift prod.fst (prod.snd ≫ S) := by
      ext1 <;> simp [prod.lift_fst, prod.lift_snd, prod.map_fst, prod.map_snd]
    rw [prod.comp_lift, prod.lift_map_assoc, prod.lift_snd, Category.comp_id, e, h,
      prod.lift_fst_snd]
  exact ⟨prod.lift r' prod.snd,
    cancel (S := jetGraph ρ a) (S' := T) fun g => lift_graphComp_cancel_right ρ
      (prod.snd : _ ⟶ affineJetScheme k H (2 * a))
      (fun j => ρ.jetMatrix_rightInverse j a) hD' (fun j => mul_eq_one_comm.1 (hD j)) g,
    cancel (S := T) (S' := jetGraph ρ a) fun g => lift_graphComp_cancel_right ρ
      (prod.snd : _ ⟶ affineJetScheme k H (2 * a))
      hD' (fun j => ρ.jetMatrix_rightInverse j a) hD g⟩

variable (d : ℕ) [SmoothOfRelativeDimension d (affineJetScheme k H (2 * a)).hom]

/-- The projection from graphs and jets is smooth of the dimension of the jets. -/
theorem smoothOfRelativeDimension_prod_fst (Z : Over (Spec (CommRingCat.of k))) :
    SmoothOfRelativeDimension d
      (prod.fst : Z ⨯ affineJetScheme k H (2 * a) ⟶ Z).left := by
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := d)
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d)
    (isPullback_prod_left Z _).flip inferInstance

/-- **The action of the jets is smooth of their dimension.** -/
theorem smoothOfRelativeDimension_rightJetAction :
    SmoothOfRelativeDimension d (rightJetAction ρ a b).left := by
  have := smoothOfRelativeDimension_prod_fst a d (graphAmbient ρ a b) (H := H)
  have := isIso_lift_rightJetAction ρ a b
  have : IsIso (prod.lift (rightJetAction ρ a b)
      (prod.snd : _ ⟶ affineJetScheme k H (2 * a))).left :=
    inferInstanceAs (IsIso ((Over.forget _).map _))
  have h : rightJetAction ρ a b = prod.lift (rightJetAction ρ a b)
      (prod.snd : _ ⟶ affineJetScheme k H (2 * a)) ≫ prod.fst := (prod.lift_fst _ _).symm
  rw [h, Over.comp_left, ← Nat.zero_add d]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + d)
    ((prod.lift (rightJetAction ρ a b) (prod.snd : _ ⟶ affineJetScheme k H (2 * a))).left ≫
      (prod.fst : graphAmbient ρ a b ⨯ affineJetScheme k H (2 * a) ⟶ _).left))

end SatakePackage.LanglandsSatake

end
