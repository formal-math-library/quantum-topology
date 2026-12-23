import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.InvariantChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.LocalProductMaps
import Canon.Lemmas.SatakeTheory.PinningPart2.FibreInstance.GraftChange

/-!
# The chart of pairs as an embedded product

Let slice data over `R` be given over an open copy `u` of `Spec R` in the lattices of level `b`.
The matrix with the rows of the data in the columns of their minor and unit rows elsewhere is
invertible, and the graft of the data is the graft by unit rows moved by its automorphism. Hence
the map `Spec R × Amb a → Amb b × Amb b` of the chart is a closed immersion of constant matrices
on the second factor, followed by an open immersion of `Spec R × Amb b`.

## Main definitions

* `SatakeTheory.constantGraft`: the graft by unit rows.
* `SatakeTheory.chartEmbedding`: the open immersion of `Spec R × Amb b` in pairs.

## Main results

* `SatakeTheory.graftHom_eq_constantGraftFamily`: the graft of the data is moved from the constant one.
* `SatakeTheory.isOpenImmersion_chartEmbedding`, `SatakeTheory.chartEmbedding_fst`,
  `SatakeTheory.range_chartEmbedding`.
* `SatakeTheory.lift_graftHom_eq`: the map to pairs through the embedded product.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake Matrix

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {a b : ℕ} {R : Type u} [CommRing R] (D : SliceData ρ a b R)

section Matrices

/-- The rows of the data at the columns of their minor, unit rows elsewhere. -/
def straightMatrix (j : Fin ρ.count) : Matrix (ρ.Slots j b) (ρ.Slots j b) R :=
  Matrix.of (Function.extend (D.columns j) (Matrix.fromRows (D.image j) (D.upper j))
    (1 : Matrix (ρ.Slots j b) (ρ.Slots j b) R))

/-- The rows at the columns of the minor. -/
theorem straightMatrix_submatrix (j : Fin ρ.count) :
    (straightMatrix D j).submatrix (D.columns j) id =
      Matrix.fromRows (D.image j) (D.upper j) := by
  ext x y
  exact congrFun ((D.columns_injective j).extend_apply _ _ x) y

/-- The straightened matrix is invertible. -/
theorem exists_straightMatrix_mul_eq_one (j : Fin ρ.count) :
    ∃ E, straightMatrix D j * E = 1 := by
  classical
  refine ⟨(straightMatrix D j)⁻¹, Matrix.mul_nonsing_inv _ ?_⟩
  rw [Matrix.twoBlockTriangular_det _ (· ∈ Set.range (D.columns j))]
  · refine IsUnit.mul ?_ ?_
    · have e : Matrix.toSquareBlockProp (straightMatrix D j) (· ∈ Set.range (D.columns j)) =
          ((Matrix.fromRows (D.image j) (D.upper j)).submatrix id (D.columns j)).submatrix
            (Equiv.ofInjective _ (D.columns_injective j)).symm
            (Equiv.ofInjective _ (D.columns_injective j)).symm := by
        rw [← straightMatrix_submatrix D j]
        ext x y
        simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
          Equiv.apply_ofInjective_symm (D.columns_injective j)]
      rw [e]
      convert D.isUnit_columns j using 1
      convert Matrix.det_submatrix_equiv_self _ _
    · have e : Matrix.toSquareBlockProp (straightMatrix D j)
          (fun y => ¬y ∈ Set.range (D.columns j)) = 1 := by
        ext x y
        exact (congrFun (Function.extend_apply' (Matrix.fromRows (D.image j) (D.upper j))
          (1 : Matrix (ρ.Slots j b) (ρ.Slots j b) R) x.1 x.2) y.1).trans
          (by simp [Matrix.one_apply, Subtype.ext_iff])
      rw [e, Matrix.det_one]
      exact isUnit_one
  · intro i hi l hl
    have hne : i ≠ l := fun h => hi (h ▸ hl)
    exact (congrFun (Function.extend_apply' (Matrix.fromRows (D.image j) (D.upper j))
      (1 : Matrix (ρ.Slots j b) (ρ.Slots j b) R) i hi) l).trans (Matrix.one_apply_ne hne)

/-- The unit rows at the columns of the minor. -/
def selectMatrix (K : Type u) [CommRing K] (j : Fin ρ.count) :
    Matrix (ρ.Slots j a ⊕ Fin (D.rank j)) (ρ.Slots j b) K :=
  (1 : Matrix (ρ.Slots j b) (ρ.Slots j b) K).submatrix (D.columns j) id

/-- Unit rows have a right inverse. -/
theorem exists_selectMatrix_mul_eq_one (K : Type u) [CommRing K] (j : Fin ρ.count) :
    ∃ T : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ Fin (D.rank j)) K, selectMatrix D K j * T = 1 :=
  ⟨(1 : Matrix (ρ.Slots j b) (ρ.Slots j b) K).submatrix id (D.columns j), by
    rw [selectMatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul,
      Matrix.submatrix_one _ (D.columns_injective j)]⟩

/-- The unit rows select the rows of the data. -/
theorem selectMatrix_mul_straightMatrix (j : Fin ρ.count) :
    selectMatrix D R j * straightMatrix D j = Matrix.fromRows (D.image j) (D.upper j) := by
  rw [selectMatrix, ← straightMatrix_submatrix D j]
  conv_lhs => rw [← Matrix.submatrix_id_id (straightMatrix D j)]
  rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul]

/-- Unit rows are kept by maps of rings. -/
theorem selectMatrix_map {K K' : Type u} [CommRing K] [CommRing K'] (φ : K →+* K')
    (j : Fin ρ.count) : (selectMatrix D K j).map φ = selectMatrix D K' j := by
  rw [selectMatrix, selectMatrix, ← Matrix.submatrix_map,
    Matrix.map_one _ (map_zero φ) (map_one φ)]

end Matrices

variable [Algebra k R]

/-- The graft by unit rows. -/
def constantGraft : ρ.latticeAmbient a k ⟶ ρ.latticeAmbient b k :=
  graftAmbient ρ D.rank_le (selectMatrix D k) (exists_selectMatrix_mul_eq_one D k)

omit [Algebra k R] in
/-- The graft by unit rows is a closed immersion. -/
theorem isClosedImmersion_constantGraft : IsClosedImmersion (constantGraft D).left :=
  isClosedImmersion_graftAmbient ρ D.rank_le _ _

/-- The graft by unit rows over the algebra. -/
def constantGraftFamily : familySource (k := k) ρ R a ⟶ familySource ρ R b :=
  (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k R)))).map
    (graftAmbient ρ D.rank_le (selectMatrix D R) (exists_selectMatrix_mul_eq_one D R))

/-- The constant graft lies over the spectrum. -/
theorem constantGraftFamily_parameter :
    constantGraftFamily (k := k) D ≫ familyParameter ρ R b = familyParameter ρ R a :=
  Over.OverMorphism.ext (Over.w (graftAmbient ρ D.rank_le (selectMatrix D R) _))

/-- The constant graft is that of the field. -/
theorem constantGraftFamily_projection :
    constantGraftFamily (k := k) D ≫ ρ.ambientProjection b R =
      ρ.ambientProjection a R ≫ constantGraft D :=
  Over.OverMorphism.ext (graftAmbient_ambientMap (algebraMap k R) ρ D.rank_le (selectMatrix D k)
    (exists_selectMatrix_mul_eq_one D k) (selectMatrix D R) (exists_selectMatrix_mul_eq_one D R)
    (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩) fun j => by
      rw [Matrix.mul_one, selectMatrix_map])

/-- The automorphism of the straightened matrices. -/
def straighten : familySource (k := k) ρ R b ⟶ familySource ρ R b :=
  familyMap ρ b (AlgHom.id k R) (straightMatrix D) (exists_straightMatrix_mul_eq_one D)

/-- The straightened matrices give an automorphism. -/
theorem isIso_straighten : IsIso (straighten (k := k) D) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (AlgHom.id k R).toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of R))))
  have : IsIso (straighten (k := k) D).left :=
    (isPullback_familyMap ρ b (AlgHom.id k R) _ _).isIso_fst_of_isIso
  have : IsIso ((Over.forget _).map (straighten (k := k) D)) := this
  exact isIso_of_reflects_iso _ (Over.forget _)

/-- The automorphism lies over the spectrum. -/
theorem straighten_parameter :
    straighten (k := k) D ≫ familyParameter ρ R b = familyParameter ρ R b :=
  Over.OverMorphism.ext ((familyMap_parameter ρ b (AlgHom.id k R) _ _).trans
    ((congrArg ((ρ.latticeAmbient b R).hom ≫ ·) (Spec.map_id (CommRingCat.of R))).trans
      (Category.comp_id _)))

/-- **The graft of slice data is a constant graft moved by an automorphism.** -/
theorem graftHom_eq_constantGraftFamily :
    D.graftHom = constantGraftFamily (k := k) D ≫ straighten D := by
  refine Over.OverMorphism.ext (Eq.symm ?_)
  have key := graftAmbient_ambientMap (RingHom.id R) ρ D.rank_le
    (fun j => Matrix.fromRows (D.image j) (D.upper j)) D.exists_fromRows_mul_eq_one
    (selectMatrix D R) (exists_selectMatrix_mul_eq_one D R) (straightMatrix D)
    (exists_straightMatrix_mul_eq_one D) fun j => by
      rw [selectMatrix_mul_straightMatrix, RingHom.coe_id, Matrix.map_id]
  rw [ρ.ambientMap_one a, Category.id_comp] at key
  exact key

/-- The product of the spectrum and the ambient is the ambient over the algebra. -/
def productFamilyIso (N : ℕ) :
    familySource (k := k) ρ R N ≅ parameterSpace (k := k) R ⨯ ρ.latticeAmbient N k :=
  haveI := isIso_familySource_lift ρ R N
  asIso (prod.lift (ρ.ambientProjection N R) (familyParameter ρ R N)) ≪≫ prod.braiding _ _

/-- The identification by the parameter and the projection. -/
theorem productFamilyIso_hom (N : ℕ) :
    (productFamilyIso (k := k) (ρ := ρ) (R := R) N).hom =
      prod.lift (familyParameter ρ R N) (ρ.ambientProjection N R) := by
  change prod.lift _ _ ≫ (prod.braiding _ _).hom = _
  rw [prod.braiding_hom, prod.comp_lift]
  exact congrArg₂ prod.lift (prod.lift_snd _ _) (prod.lift_fst _ _)

variable (u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient b k)

/-- The product over the open in pairs of lattices, the second factor moved. -/
def chartEmbedding :
    parameterSpace (k := k) R ⨯ ρ.latticeAmbient b k ⟶
      ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k :=
  (productFamilyIso b).inv ≫ straighten D ≫ pairInclusion ρ u

/-- The embedded product is open in pairs. -/
theorem isOpenImmersion_chartEmbedding [IsOpenImmersion u.left] :
    IsOpenImmersion (chartEmbedding D u).left := by
  have := isIso_straighten (k := k) D
  have := isOpenImmersion_pairInclusion ρ (a := b) u
  have : IsIso (productFamilyIso (k := k) (ρ := ρ) (R := R) b).inv.left :=
    inferInstanceAs (IsIso ((Over.forget (Spec (CommRingCat.of k))).map
      (productFamilyIso (k := k) (ρ := ρ) (R := R) b).inv))
  have : IsIso (straighten (k := k) D).left :=
    inferInstanceAs (IsIso ((Over.forget (Spec (CommRingCat.of k))).map (straighten (k := k) D)))
  rw [chartEmbedding, Over.comp_left, Over.comp_left]
  infer_instance

/-- The first lattice of the embedded product is that of the open. -/
theorem chartEmbedding_fst : chartEmbedding D u ≫ prod.fst = prod.fst ≫ u := by
  rw [chartEmbedding, ← cancel_epi (productFamilyIso (k := k) (ρ := ρ) (R := R) b).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, pairInclusion, prod.lift_fst]
  rw [← Category.assoc, straighten_parameter, productFamilyIso_hom, ← Category.assoc,
    prod.lift_fst]

/-- **The map of the chart to pairs through the embedded product.** -/
theorem lift_graftHom_eq :
    prod.lift (familyParameter ρ R a ≫ u) (D.graftHom ≫ ρ.ambientProjection b R) =
      (productFamilyIso a).hom ≫ prod.map (𝟙 _) (constantGraft D) ≫ chartEmbedding D u := by
  have h : prod.lift (familyParameter ρ R a ≫ u) (D.graftHom ≫ ρ.ambientProjection b R) =
      D.graftHom ≫ pairInclusion ρ u := by
    rw [pairInclusion, prod.comp_lift, ← Category.assoc, D.graftHom_parameter]
  have h' : constantGraftFamily (k := k) D ≫ (productFamilyIso b).hom =
      (productFamilyIso a).hom ≫ prod.map (𝟙 _) (constantGraft D) := by
    rw [productFamilyIso_hom, productFamilyIso_hom, prod.comp_lift, prod.lift_map,
      constantGraftFamily_parameter, constantGraftFamily_projection, Category.comp_id]
  rw [h, graftHom_eq_constantGraftFamily, chartEmbedding, ← reassoc_of% h',
    Iso.hom_inv_id_assoc, Category.assoc]

/-- The pairs in the embedded product are those with first lattice in the open. -/
theorem range_chartEmbedding :
    Set.range (chartEmbedding D u).left =
      (prod.fst : ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k ⟶ _).left ⁻¹'
        Set.range u.left := by
  have := isIso_straighten (k := k) D
  let g := (productFamilyIso (k := k) (ρ := ρ) (R := R) b).inv ≫ straighten D ≫
    (productFamilyIso b).hom
  have : IsIso g.left := inferInstanceAs (IsIso ((Over.forget (Spec (CommRingCat.of k))).map g))
  have e : chartEmbedding D u = g ≫ prod.map u (𝟙 _) := by
    rw [chartEmbedding, Category.assoc, Category.assoc, productFamilyIso_hom, prod.lift_map,
      Category.comp_id]
  have h := (isPullback_prod_map_id_right u (ρ.latticeAmbient b k)).map
    (Over.forget (Spec (CommRingCat.of k)))
  rw [e, Over.comp_left]
  refine (g.left.surjective.range_comp (prod.map u (𝟙 (ρ.latticeAmbient b k))).left).trans ?_
  change Set.range ((Over.forget (Spec (CommRingCat.of k))).map
    (prod.map u (𝟙 (ρ.latticeAmbient b k)))) = _
  rw [← h.isoPullback_hom_fst]
  exact (h.isoPullback.hom.surjective.range_comp _).trans (Scheme.Pullback.range_fst _ _)

end SatakePackage.SatakeTheory

end
