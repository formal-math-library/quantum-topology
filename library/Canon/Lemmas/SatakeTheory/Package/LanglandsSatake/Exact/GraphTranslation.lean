import Canon.Lemmas.LanglandsSatake.Fibre.FamilyAct
import Canon.Lemmas.LanglandsSatake.Graph.LocalProductValues
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation

/-!
# Translation of graphs by families of matrices

A family of invertible matrices over an algebra `K` gives a map from the spectrum of `K` to the
graphs from a window to itself, with the graphs of the matrices as values. These graphs compose as
the matrices do, the graph of `1` is a unit, and their action on lattices is that of the family.

## Main definitions

* `LanglandsSatake.translationGraph`: the graphs of a family of invertible matrices.

## Main results

* `LanglandsSatake.lift_translationGraph_comp`, `LanglandsSatake.lift_translationGraph_one`.
* `LanglandsSatake.lift_translationGraph_act`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Category

variable {C : Type*} [Category C] [HasBinaryProducts C]

/-- Pairs in a product with three factors. -/
theorem lift_associator_hom {Z A B D : C} (f : Z ⟶ A) (g : Z ⟶ B) (h : Z ⟶ D) :
    prod.lift (prod.lift f g) h ≫ (Limits.prod.associator A B D).hom =
      prod.lift f (prod.lift g h) := by
  ext1
  · simp [Limits.prod.associator_hom, prod.lift_fst, prod.lift_fst_assoc]
  · ext1 <;> simp [Limits.prod.associator_hom, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc]

end Category

section Relation

variable {A : Type u} [CommRing A] {ι κ ν : Type u} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ]

omit [Fintype ν] [DecidableEq κ] in
/-- Membership in the graph of a matrix. -/
theorem mem_ker_fromCols_one {C : Matrix ι κ A} {α : ι → A} {β : κ → A} :
    Sum.elim α β ∈ LinearMap.ker (Matrix.fromCols (1 : Matrix ι ι A) C).mulVecLin ↔
      α + C.mulVec β = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec]

omit [Fintype ν] [DecidableEq κ] in
/-- The image of a subspace under the graph of a matrix. -/
theorem relationImage_ker_fromCols_one (C : Matrix ι κ A) (V : Submodule A (ι → A)) :
    relationImage (LinearMap.ker (Matrix.fromCols (1 : Matrix ι ι A) C).mulVecLin) V =
      V.comap C.mulVecLin := by
  ext η
  simp only [mem_relationImage, mem_ker_fromCols_one, Submodule.mem_comap, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨ζ, hζ, h⟩
    rw [show C.mulVec η = -ζ from eq_neg_of_add_eq_zero_right h]
    exact V.neg_mem hζ
  · exact fun h => ⟨-C.mulVec η, V.neg_mem h, neg_add_cancel _⟩

/-- The graphs of two matrices compose to the graph of their product. -/
theorem relationComp_ker_fromCols_one (C : Matrix ι κ A) (C' : Matrix κ ν A) :
    relationComp (LinearMap.ker (Matrix.fromCols (1 : Matrix κ κ A) C').mulVecLin)
        (LinearMap.ker (Matrix.fromCols (1 : Matrix ι ι A) C).mulVecLin) =
      LinearMap.ker (Matrix.fromCols (1 : Matrix ι ι A) (C * C')).mulVecLin := by
  ext x
  rw [← Sum.elim_comp_inl_inr x]
  simp only [mem_relationComp, mem_ker_fromCols_one, neg_add_eq_zero]
  constructor
  · rintro ⟨β, h, rfl⟩
    rwa [← Matrix.mulVec_mulVec]
  · intro h
    exact ⟨_, by rwa [Matrix.mulVec_mulVec], rfl⟩

omit [Fintype ν] [DecidableEq κ] in
/-- The graph of a matrix with no further rows. -/
theorem ker_matrixGraph_fromRows (C : Matrix ι κ A) (D : Matrix κ (ι ⊕ Fin 0) A)
    (h : Matrix.fromRows C (0 : Matrix (Fin 0) κ A) * D = 1) :
    LinearMap.ker (matrixGraph (Matrix.fromRows C (0 : Matrix (Fin 0) κ A)) D h).matrix.mulVecLin =
      LinearMap.ker (Matrix.fromCols (1 : Matrix ι ι A) C).mulVecLin := by
  ext x
  rw [← Sum.elim_comp_inl_inr x, mem_ker_fromCols_one, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  show Matrix.fromCols (Matrix.fromRows 1 0) (Matrix.fromRows C 0) *ᵥ _ = 0 ↔ _
  rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromRows_mulVec, Matrix.fromRows_mulVec]
  simp [funext_iff, Sum.forall]

omit [Fintype ι] [Fintype ν] [DecidableEq ι] in
/-- The graph of the identity is a unit. -/
theorem relationComp_ker_one (N : Submodule A (ι ⊕ κ → A)) :
    relationComp (LinearMap.ker
      (Matrix.fromCols (1 : Matrix κ κ A) (1 : Matrix κ κ A)).mulVecLin) N = N := by
  ext x
  rw [← Sum.elim_comp_inl_inr x]
  simp only [mem_relationComp, mem_ker_fromCols_one, Matrix.one_mulVec, neg_add_eq_zero]
  exact ⟨fun ⟨β, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

end Relation

section Factor

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K] {ι κ : Type u}
  [Fintype ι] [Fintype κ] [DecidableEq ι]

variable {X : Over (Spec (CommRingCat.of k))}
  {A : Type u} [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]
  {x : Spec (CommRingCat.of A) ⟶ X.left}
  (p : X ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))

/-- A matrix with a right inverse stays so with no further rows. -/
theorem fromRows_rightInverse {C : Matrix ι ι K} (hC : ∃ D, C * D = 1) :
    ∃ D : Matrix ι (ι ⊕ Fin 0) K, Matrix.fromRows C (0 : Matrix (Fin 0) ι K) * D = 1 := by
  obtain ⟨D, hD⟩ := hC
  refine ⟨Matrix.fromCols D 0, ?_⟩
  rw [Matrix.fromRows_mul_fromCols, hD, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
  ext (i | i) (j | j) <;> first | exact i.elim0 | exact j.elim0 | simp [Matrix.one_apply]

/-- The values of a map with the graph of an invertible matrix as value. -/
theorem isPointOf_comp_matrixGraphHom
    (hx : x ≫ p.left = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (C : Matrix ι ι K) (hC : ∃ D, C * D = 1) :
    IsPointOf (x ≫ ((p ≫ matrixGraphHom (k := k) _ (fromRows_rightInverse hC)) ≫
        graphFactorι k ι ι).left)
      (LinearMap.ker
        (Matrix.fromCols (1 : Matrix ι ι A) (C.map (algebraMap K A))).mulVecLin) := by
  have h := isPointOf_matrixGraphHom_map (k := k) (A := A) _ (fromRows_rightInverse hC)
  rw [Category.assoc p, Over.comp_left, ← Category.assoc, hx]
  convert h using 1
  simp only [Matrix.fromRows_map, Matrix.map_zero _ (map_zero (algebraMap K A))]
  exact (ker_matrixGraph_fromRows _ _ _).symm

omit [DecidableEq ι] in
/-- Over the spectrum of an algebra every point has an affine neighbourhood over the algebra on
which a map to a Grassmannian is the point of a submodule. -/
theorem exists_nhd_over_isPointOf (f : X ⟶ latticeFactor k ι) (y : X.left) :
    ∃ (A : CommRingCat.{u}) (x : Spec A ⟶ X.left), IsOpenImmersion x ∧ y ∈ Set.range x ∧
      ∃ (_ : Algebra k A) (_ : Algebra K A) (_ : IsScalarTower k K A)
        (N : Submodule A (ι → A)), IsPointOf (x ≫ f.left) N ∧
          x ≫ p.left = Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
  obtain ⟨A, x, hx, hy, i, N, -, hN, -⟩ := exists_nhd_isPointOf f f y
  let φ : CommRingCat.of K ⟶ A := Spec.preimage (x ≫ p.left)
  let _ : Algebra K A := φ.hom.toAlgebra
  have hφ : x ≫ p.left = Spec.map (CommRingCat.ofHom (algebraMap K A)) :=
    (Spec.map_preimage _).symm
  have hf : x ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
    (comp_left_comp_hom f x).symm.trans hN.comp_hom
  have : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' <|
    congrArg CommRingCat.Hom.hom (Spec.map_injective (a₁ := CommRingCat.ofHom (algebraMap k A))
      (a₂ := CommRingCat.ofHom (algebraMap k K) ≫ CommRingCat.ofHom (algebraMap K A)) (by
        rw [Spec.map_comp, ← hφ, ← hf, Category.assoc]
        exact congrArg (x ≫ ·) (Over.w p).symm))
  exact ⟨A, x, hx, hy, i, inferInstance, inferInstance, N, hN, hφ⟩

omit [Fintype κ] in
/-- The value of the graph of an invertible matrix. -/
theorem isPointOf_matrixGraphHom_fromRows {C : Matrix ι ι K} (hC : ∃ D, C * D = 1) :
    IsPointOf (𝟙 _ ≫
        (matrixGraphHom (k := k) _ (fromRows_rightInverse hC) ≫ graphFactorι k ι ι).left)
      (LinearMap.ker (Matrix.fromCols (1 : Matrix ι ι K) C).mulVecLin) := by
  have h := isPointOf_matrixGraphHom (k := k) _ (fromRows_rightInverse hC)
  rw [ker_matrixGraph_fromRows] at h
  rwa [Category.id_comp]

omit [Fintype κ] in
/-- The graphs of two matrices compose to the graph of the product. -/
theorem lift_matrixGraphHom_comp {C C' : Matrix ι ι K} (hC : ∃ D, C * D = 1)
    (hC' : ∃ D, C' * D = 1) (h : ∃ D, C * C' * D = 1) :
    prod.lift (matrixGraphHom (k := k) _ (fromRows_rightInverse hC'))
      (matrixGraphHom (k := k) _ (fromRows_rightInverse hC)) ≫ compHom k ι ι ι =
        matrixGraphHom (k := k) _ (fromRows_rightInverse h) := by
  refine Over.OverMorphism.ext ?_
  have : IsOpenImmersion (graphFactorι k ι ι).left := isOpenImmersion_graphFactorι k _ _
  refine (cancel_mono (graphFactorι k ι ι).left).1 ?_
  have key := isPointOf_lift_compHom (isPointOf_matrixGraphHom_fromRows (k := k) hC')
    (isPointOf_matrixGraphHom_fromRows (k := k) hC)
  rw [relationComp_ker_fromCols_one] at key
  exact (cancel_epi (𝟙 _)).1 (key.unique (isPointOf_matrixGraphHom_fromRows h))

omit [DecidableEq ι] in
/-- Composing with the graph of the identity changes no graph. -/
theorem lift_compHom_one [DecidableEq κ] (g : X ⟶ graphFactor k ι κ)
    (hone : ∃ D : Matrix κ κ K, 1 * D = 1) :
    prod.lift (p ≫ matrixGraphHom (k := k) _ (fromRows_rightInverse hone)) g ≫
      compHom k ι κ κ = g := by
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A) (_ : Algebra K A)
    (_ : IsScalarTower k K A) (N : Submodule A (ι ⊕ κ → A)),
      IsPointOf (x ≫ (g ≫ graphFactorι k ι κ).left) N ∧
        x ≫ p.left = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (fun y => exists_nhd_over_isPointOf p _ y) ?_
  rintro A x ⟨i, i', i'', N, hN, hx⟩
  have h := isPointOf_comp_matrixGraphHom p hx (1 : Matrix κ κ K) hone
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at h
  have hl := isPointOf_lift_compHom h hN
  rw [relationComp_ker_one] at hl
  have : IsOpenImmersion (graphFactorι k ι κ).left := isOpenImmersion_graphFactorι k ι κ
  refine (cancel_mono (graphFactorι k ι κ).left).1 ?_
  rw [point_comp, point_comp]
  exact hl.unique hN

omit [Fintype κ] in
/-- Near a prime ideal some minor of the product with an invertible matrix is a unit. -/
theorem exists_away_isUnit_minor {A : Type u} [CommRing A] [Algebra K A] {d : ℕ}
    {M : Matrix (Fin d) ι A} {J : Fin d → ι} (h : IsUnit (M.submatrix id J).det)
    {C D : Matrix ι ι K} (hD : C * D = 1) (r : PrimeSpectrum A) :
    ∃ e ∉ r.asIdeal, ∃ J' : Fin d → ι, ∀ (B : Type u) [CommRing B] [Algebra K B] [Algebra A B]
      [IsScalarTower K A B], IsLocalization.Away e B →
        IsUnit ((M.map (algebraMap A B) * C.map (algebraMap K B)).submatrix id J').det := by
  obtain ⟨S, hS⟩ := exists_rightInverse h
  have hMC : M * C.map (algebraMap K A) * (D.map (algebraMap K A) * S) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C.map _), ← Matrix.map_mul, hD,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, hS]
  obtain ⟨J', hJ'⟩ := exists_minor_notMem hMC r.asIdeal r.isPrime.ne_top
  refine ⟨_, hJ', J', fun B _ _ _ _ hB => ?_⟩
  have hmap : M.map (algebraMap A B) * C.map (algebraMap K B) =
      (M * C.map (algebraMap K A)).map (algebraMap A B) := by
    rw [Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
  rw [hmap, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit _

omit [Fintype κ] in
/-- Near every point of a chart the point is that of a matrix whose product with an invertible
matrix has a unit minor as well. -/
theorem exists_nhd_of_eq_chartPoint {A : Type u} [CommRing A] [Algebra K A] {C D : Matrix ι ι K}
    (hD : C * D = 1) {t : Spec (CommRingCat.of A) ⟶ (latticeFactor K ι).left}
    (hi : IsOpenImmersion t) {d : Fin (Fintype.card ι + 1)} {M : Matrix (Fin d) ι A}
    {J : Fin d → ι} {h : IsUnit (M.submatrix id J).det}
    (ht : t = chartPoint M J h ≫ latticeFactorι K ι d) (r : PrimeSpectrum A) :
    ∃ (B : CommRingCat.{u}) (x : Spec B ⟶ (latticeFactor K ι).left), IsOpenImmersion x ∧
      t r ∈ Set.range x ∧ ∃ (_ : Algebra K B) (d : Fin (Fintype.card ι + 1))
        (M : Matrix (Fin d) ι B) (J J' : Fin d → ι) (h : IsUnit (M.submatrix id J).det),
        IsUnit ((M * C.map (algebraMap K B)).submatrix id J').det ∧
          x = chartPoint M J h ≫ latticeFactorι K ι d := by
  obtain ⟨e, he, J', hJ'⟩ := exists_away_isUnit_minor h hD r
  obtain ⟨s, hs⟩ := exists_comap_eq r he
  obtain ⟨B, _, _, _, _, hB, s, hs⟩ : ∃ (B : Type u) (_ : CommRing B) (_ : Algebra K B)
      (_ : Algebra A B) (_ : IsScalarTower K A B), IsLocalization.Away e B ∧
        ∃ s, PrimeSpectrum.comap (algebraMap A B) s = r :=
    ⟨Localization.Away e, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, s, hs⟩
  have hj : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    IsOpenImmersion.of_isLocalization e
  have hu : IsUnit ((M.map (algebraMap A B)).submatrix id J).det := by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact h.map _
  refine ⟨.of B, Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ t, inferInstance,
    ⟨s, congrArg t hs⟩, inferInstance, d, M.map (algebraMap A B), J, J', hu, hJ' B hB, ?_⟩
  rw [ht, ← Category.assoc]
  exact congrArg (· ≫ latticeFactorι K ι d)
    (point_map (IsScalarTower.toAlgHom K A B) M _ one_pos _)

omit [Fintype κ] in
/-- Near every point of the Grassmannians over an algebra the point is that of a matrix whose
product with an invertible matrix has a unit minor as well. -/
theorem exists_nhd_chartPoint (C : Matrix ι ι K) (hC : ∃ D, C * D = 1)
    (y : (latticeFactor K ι).left) :
    ∃ (A : CommRingCat.{u}) (x : Spec A ⟶ (latticeFactor K ι).left), IsOpenImmersion x ∧
      y ∈ Set.range x ∧ ∃ (_ : Algebra K A) (d : Fin (Fintype.card ι + 1))
        (M : Matrix (Fin d) ι A) (J J' : Fin d → ι) (h : IsUnit (M.submatrix id J).det),
        IsUnit ((M * C.map (algebraMap K A)).submatrix id J').det ∧
          x = chartPoint M J h ≫ latticeFactorι K ι d := by
  obtain ⟨D, hD⟩ := hC
  obtain ⟨A, _, t, ht, q, rfl⟩ : ∃ (A : Type u) (_ : CommRing A)
      (t : Spec (CommRingCat.of A) ⟶ (latticeFactor K ι).left),
      IsOpenImmersion t ∧ y ∈ Set.range t :=
    ⟨_, inferInstance,
      (latticeFactor K ι).left.affineCover.f ((latticeFactor K ι).left.affineCover.idx y),
      (latticeFactor K ι).left.affineCover.map_prop _,
      (latticeFactor K ι).left.affineCover.covers y⟩
  let _ : Algebra K A := (Spec.preimage (t ≫ (latticeFactor K ι).hom)).hom.toAlgebra
  obtain ⟨g, hg, d, M, J, h, heq, -⟩ :=
    exists_away_isPointOf (k := K) t (Spec.map_preimage _).symm q
  obtain ⟨r, rfl⟩ := exists_comap_eq q hg
  have hi : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))) :=
    IsOpenImmersion.of_isLocalization g
  exact exists_nhd_of_eq_chartPoint hD inferInstance heq r

/-- The action of the graph of an invertible matrix is the translation by the matrix. -/
theorem lift_imageHom_eq_latticeFactorMap (C : Matrix ι ι K) (hC : ∃ D, C * D = 1)
    (hone : ∃ D : Matrix ι ι K, 1 * D = 1) :
    prod.lift ((Over.homMk (latticeFactor K ι).hom rfl :
        (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (latticeFactor K ι) ⟶
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ≫
            matrixGraphHom _ (fromRows_rightInverse hC))
      (latticeFactorMap (algebraMap k K) 1 hone) ≫ imageHom k ι ι =
        latticeFactorMap (algebraMap k K) C hC := by
  refine over_hom_ext_of_points
    (X := (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (latticeFactor K ι))
    (fun A x => ∃ (_ : Algebra K A) (d : Fin (Fintype.card ι + 1))
      (M : Matrix (Fin d) ι A) (J J' : Fin d → ι) (h : IsUnit (M.submatrix id J).det),
        IsUnit ((M * C.map (algebraMap K A)).submatrix id J').det ∧
          x = chartPoint M J h ≫ latticeFactorι K ι d)
    (fun y => exists_nhd_chartPoint C hC y) ?_
  rintro A x ⟨i, d, M, J, J', h, h', rfl⟩
  let _ : Algebra k A := ((algebraMap K A).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set x := chartPoint M J h ≫ latticeFactorι K ι d with hxdef
  have hx : x ≫ (latticeFactor K ι).hom = Spec.map (CommRingCat.ofHom (algebraMap K A)) :=
    (Category.assoc _ _ _).trans ((congrArg (chartPoint M J h ≫ ·)
      (latticeFactorι_hom K ι d)).trans (point_toBase _ _ _ _))
  have h₁ := isPointOf_comp_matrixGraphHom (k := k)
    (X := (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (latticeFactor K ι))
    (x := x) (Over.homMk (latticeFactor K ι).hom rfl :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (latticeFactor K ι) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))) hx C hC
  have hMone : M * (1 : Matrix ι ι K).map (algebraMap K A) = M := by
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  have h₂ : IsPointOf (x ≫ (latticeFactorMap (algebraMap k K) 1 hone).left)
      (LinearMap.ker M.mulVecLin) := by
    rw [hxdef, chartPoint_latticeFactorMap rfl 1 hone d M J J h (by rwa [hMone])]
    simp only [hMone]
    exact isPointOf_chartPoint d M J h
  have h₃ : IsPointOf (x ≫ (latticeFactorMap (algebraMap k K) C hC).left)
      (LinearMap.ker (M * C.map (algebraMap K A)).mulVecLin) := by
    rw [hxdef, chartPoint_latticeFactorMap rfl C hC d M J J' h h']
    exact isPointOf_chartPoint d _ J' h'
  have hl := isPointOf_lift_imageHom h₁ h₂
  rw [relationImage_ker_fromCols_one, ← LinearMap.ker_comp, ← Matrix.mulVecLin_mul] at hl
  exact hl.unique h₃

end Factor

section Ambient

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {a b : ℕ} {K : Type u} [CommRing K] [Algebra k K]

/-- The graphs of a family of invertible matrices on a window, over the spectrum of its
algebra. -/
def translationGraph (C : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K)
    (hC : ∀ j, ∃ D, C j * D = 1) : baseOver k K ⟶ graphAmbient ρ b b :=
  familyGraph ρ (fun j => Matrix.fromRows (C j) (0 : Matrix (Fin 0) _ K))
    fun j => fromRows_rightInverse (hC j)

/-- The graph of one representation. -/
theorem translationGraph_proj (C : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K)
    (hC : ∀ j, ∃ D, C j * D = 1) (j : Fin ρ.count) :
    translationGraph ρ C hC ≫ graphProj ρ b b j =
      matrixGraphHom _ (fromRows_rightInverse (hC j)) :=
  familyGraph_proj ρ (fun j => Matrix.fromRows (C j) (0 : Matrix (Fin 0) _ K)) _ j

/-- The graphs of two families compose to those of the product. -/
theorem lift_translationGraph_comp {C C' : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K}
    (hC : ∀ j, ∃ D, C j * D = 1) (hC' : ∀ j, ∃ D, C' j * D = 1)
    (h : ∀ j, ∃ D, C j * C' j * D = 1) :
    prod.lift (translationGraph ρ C' hC') (translationGraph ρ C hC) ≫ graphComp ρ b b b =
      translationGraph ρ (fun j => C j * C' j) h := by
  refine graphAmbient_hom_ext ρ fun j => ?_
  rw [Category.assoc, graphComp_proj, prod.lift_map_assoc, translationGraph_proj,
    translationGraph_proj, translationGraph_proj]
  exact lift_matrixGraphHom_comp (hC j) (hC' j) (h j)

/-- The graphs of the identity change no graph. -/
theorem lift_translationGraph_one
    (hone : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j b) K, 1 * D = 1)
    {X : Over (Spec (CommRingCat.of k))} (p : X ⟶ baseOver k K) (g : X ⟶ graphAmbient ρ a b) :
    prod.lift (p ≫ translationGraph ρ (fun _ => 1) hone) g ≫ graphComp ρ a b b = g := by
  refine graphAmbient_hom_ext ρ fun j => ?_
  rw [Category.assoc, graphComp_proj, prod.lift_map_assoc, Category.assoc, translationGraph_proj]
  exact lift_compHom_one p _ (hone j)

/-- The graphs of a family act as the family. -/
theorem lift_translationGraph_act (C : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K)
    (hC : ∀ j, ∃ D, C j * D = 1) :
    prod.lift ((Over.homMk (ρ.latticeAmbient b K).hom rfl :
        (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (ρ.latticeAmbient b K) ⟶
          baseOver k K) ≫ translationGraph ρ C hC)
      (ρ.ambientProjection b K) ≫ graphAct ρ b b = ρ.familyAction b C hC := by
  refine latticeAmbient_hom_ext ρ fun j => ?_
  rw [Category.assoc, graphAct_proj, prod.lift_map_assoc, Category.assoc, translationGraph_proj,
    show ρ.ambientProjection b K ≫ latticeProj ρ b j =
      (Over.map _).map (Pi.π _ j) ≫ latticeFactorMap _ 1 ⟨1, one_mul 1⟩ from Pi.lift_π _ j,
    show ρ.familyAction b C hC ≫ latticeProj ρ b j =
      (Over.map _).map (Pi.π _ j) ≫ latticeFactorMap _ (C j) (hC j) from Pi.lift_π _ j,
    ← lift_imageHom_eq_latticeFactorMap (C j) (hC j) ⟨1, one_mul 1⟩, ← Category.assoc
      ((Over.map _).map _), prod.comp_lift, ← Category.assoc ((Over.map _).map _)]
  congr 3
  exact Over.OverMorphism.ext (Over.w (Pi.π (fun j => latticeFactor K (ρ.Slots j b)) j)).symm

end Ambient

end SatakePackage.LanglandsSatake

end
