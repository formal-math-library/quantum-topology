import Canon.Lemmas.LanglandsSatake.GraphComposition.GraphPoints
import Canon.Lemmas.LanglandsStatement.Satake.AmbientInclusion

/-!
# The inclusion of lattice ambient varieties commutes with maps of matrices

Let a matrix `C` of level `N + 1` keep the span of the new top slots and induce a matrix `C₀` on
the slots of level `N`.  Then on points `M ↦ M * C₀` followed by adding the new top slots spans
the same as adding them followed by `M ↦ M * C`.

## Main results

* `LanglandsSatake.ambientInclusion_ambientMap`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

/-- The matrix of the inclusion of slots is defined over the integers. -/
theorem slotMatrix_map (j : Fin ρ.count) {K K' : Type u} [CommRing K] [CommRing K']
    (f : K →+* K') : (ρ.slotMatrix j N K).map f = ρ.slotMatrix j N K' := by
  ext x y
  simp [MatrixRealisation.slotMatrix, apply_ite f]

section Chart

variable (j : Fin ρ.count) {K K' : Type u} [CommRing K] [CommRing K'] {φ : K →+* K'}
  {C₀ : Matrix (ρ.Slots j N) (ρ.Slots j N) K'} (hC₀ : ∃ E, C₀ * E = 1)
  {C : Matrix (ρ.Slots j (N + 1)) (ρ.Slots j (N + 1)) K'} (hC : ∃ E, C * E = 1)
  {F : Matrix (ρ.Slots j N) (Fin (ρ.size j)) K'}
  {D : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) K'} (hD : IsUnit D.det)
  (h : ρ.slotMatrix j N K' * C = Matrix.fromBlocks C₀ F 0 D * ρ.slotMatrix j N K')

/-- The inclusion of one factor on the point of a matrix. -/
theorem chartPoint_factorInclusion {R : Type u} [CommRing R] [Algebra K R]
    (d : Fin (Fintype.card (ρ.Slots j N) + 1)) (M : Matrix (Fin d) (ρ.Slots j N) R)
    (J : Fin d → ρ.Slots j N) (hM : IsUnit (M.submatrix id J).det)
    (J' : Fin (d.1 + ρ.size j) → ρ.Slots j (N + 1))
    (hM' : IsUnit ((Grassmannian.blockMatrix M (ρ.size j) *
      ρ.slotMatrix j N R).submatrix id J').det) :
    (Grassmannian.chartPoint M J hM ≫ latticeFactorι K (ρ.Slots j N) d) ≫
        (ρ.factorInclusion j N K).left =
      Grassmannian.chartPoint (Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N R) J'
          hM' ≫ latticeFactorι K (ρ.Slots j (N + 1)) ⟨d.1 + ρ.size j, ρ.add_size_lt N j d⟩ := by
  have hblock : IsUnit ((Grassmannian.blockMatrix M (ρ.size j)).submatrix id
      (Sum.map J id ∘ finSumFinEquiv.symm)).det := by
    rwa [Grassmannian.det_blockMatrix_submatrix]
  have hslot := slotMatrix_map ρ N j (algebraMap K R)
  refine (Category.assoc _ _ _).trans ((congrArg (Grassmannian.chartPoint M J hM ≫ ·)
    (ρ.latticeFactorι_factorInclusion N K j d)).trans ?_)
  rw [← Category.assoc, ← Category.assoc, Grassmannian.chartPoint_extend M J hM _ hblock,
    Grassmannian.chartPoint_substitution (RingHom.comp_id _) _ _ _ _ hblock J'
      (by rwa [hslot])]
  simp only [hslot]

include hD h in
/-- Near every prime, both composites send the point of a matrix to one point. -/
theorem chartPoint_inclusion_map {R : Type u} [CommRing R] [Algebra K R] [Algebra K' R]
    (hφ : (algebraMap K' R).comp φ = algebraMap K R)
    (d : Fin (Fintype.card (ρ.Slots j N) + 1)) (M : Matrix (Fin d) (ρ.Slots j N) R)
    (J J₀ : Fin d → ρ.Slots j N) (hM : IsUnit (M.submatrix id J).det)
    (hM₀ : IsUnit ((M * C₀.map (algebraMap K' R)).submatrix id J₀).det) :
    ((Grassmannian.chartPoint M J hM ≫ latticeFactorι K' (ρ.Slots j N) d) ≫
        (ρ.factorInclusion j N K').left) ≫ (latticeFactorMap φ C hC).left =
      ((Grassmannian.chartPoint M J hM ≫ latticeFactorι K' (ρ.Slots j N) d) ≫
        (latticeFactorMap φ C₀ hC₀).left) ≫ (ρ.factorInclusion j N K).left := by
  let J₁ := ρ.slotInclusion j N ∘ Sum.map J id ∘ finSumFinEquiv.symm
  let J₂ := ρ.slotInclusion j N ∘ Sum.map J₀ id ∘ finSumFinEquiv.symm
  have hunit : ∀ (M' : Matrix (Fin d) (ρ.Slots j N) R) (J' : Fin d → ρ.Slots j N),
      IsUnit (M'.submatrix id J').det →
      IsUnit ((Grassmannian.blockMatrix M' (ρ.size j) * ρ.slotMatrix j N R).submatrix id
        (ρ.slotInclusion j N ∘ Sum.map J' id ∘ finSumFinEquiv.symm)).det := fun M' J' h' => by
    rw [show (Grassmannian.blockMatrix M' (ρ.size j) * ρ.slotMatrix j N R).submatrix id
        (ρ.slotInclusion j N ∘ Sum.map J' id ∘ finSumFinEquiv.symm) =
        (Grassmannian.blockMatrix M' (ρ.size j)).submatrix id
          (Sum.map J' id ∘ finSumFinEquiv.symm) from
      Matrix.ext fun i l => ρ.mul_slotMatrix_slotInclusion N R j _ i _,
      Grassmannian.det_blockMatrix_submatrix]
    exact h'
  let g : Matrix (Fin (d.1 + ρ.size j)) (Fin (d.1 + ρ.size j)) R :=
    (Matrix.fromBlocks 1 (M * F.map (algebraMap K' R)) 0 (D.map (algebraMap K' R))).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  have hg : IsUnit g.det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hD.map (algebraMap K' R)
  have hblocks : Grassmannian.blockMatrix M (ρ.size j) *
        (Matrix.fromBlocks C₀ F 0 D).map (algebraMap K' R) =
      g * Grassmannian.blockMatrix (M * C₀.map (algebraMap K' R)) (ρ.size j) := by
    simp only [g, Grassmannian.blockMatrix]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply,
      ← Matrix.submatrix_id_id (Matrix.fromBlocks (C₀.map (algebraMap K' R))
        (F.map (algebraMap K' R)) ((0 : Matrix _ _ K').map (algebraMap K' R))
        (D.map (algebraMap K' R))),
      ← Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.fromBlocks_multiply]
    simp
  have hmul : Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N R * C.map (algebraMap K' R) =
      g * (Grassmannian.blockMatrix (M * C₀.map (algebraMap K' R)) (ρ.size j) *
        ρ.slotMatrix j N R) := by
    rw [Matrix.mul_assoc, ← slotMatrix_map ρ N j (algebraMap K' R), ← Matrix.map_mul, h,
      Matrix.map_mul, ← Matrix.mul_assoc, hblocks, Matrix.mul_assoc]
  have h₂ : IsUnit ((g * (Grassmannian.blockMatrix (M * C₀.map (algebraMap K' R)) (ρ.size j) *
      ρ.slotMatrix j N R)).submatrix id J₂).det := by
    rw [Matrix.submatrix_mul _ _ id id J₂ Function.bijective_id, Matrix.submatrix_id_id,
      Matrix.det_mul]
    exact hg.mul (hunit _ _ hM₀)
  have hC' : IsUnit ((Grassmannian.blockMatrix M (ρ.size j) * ρ.slotMatrix j N R *
      C.map (algebraMap K' R)).submatrix id J₂).det := by
    rwa [hmul]
  rw [chartPoint_factorInclusion ρ N j d M J hM J₁ (hunit M J hM),
    chartPoint_latticeFactorMap hφ C hC
      ⟨d.1 + ρ.size j, ρ.add_size_lt N j d⟩ _ J₁ J₂ _ hC',
    chartPoint_latticeFactorMap hφ C₀ hC₀ d M J J₀ hM hM₀,
    chartPoint_factorInclusion ρ N j d _ J₀ hM₀ J₂ (hunit _ _ hM₀)]
  simp only [hmul]
  rw [Grassmannian.chartPoint_mul _ hg J₂ (hunit _ _ hM₀) h₂]

include hD h in
/-- Both composites send the point of a matrix to one point after any map that inverts a minor. -/
private theorem chartPoint_inclusion_map_away {B R : Type u} [CommRing B] [CommRing R]
    [Algebra K B] [Algebra K' B] [Algebra B R] [Algebra K R] [Algebra K' R]
    [IsScalarTower K B R] [IsScalarTower K' B R]
    (hφ : (algebraMap K' B).comp φ = algebraMap K B)
    (d : Fin (Fintype.card (ρ.Slots j N) + 1)) (M : Matrix (Fin d) (ρ.Slots j N) B)
    (J J₀ : Fin d → ρ.Slots j N) (hM : IsUnit (M.submatrix id J).det)
    (hJ₀ : IsUnit (algebraMap B R ((M * C₀.map (algebraMap K' B)).submatrix id J₀).det)) :
    Spec.map (CommRingCat.ofHom (algebraMap B R)) ≫
        ((Grassmannian.chartPoint M J hM ≫ latticeFactorι K' (ρ.Slots j N) d) ≫
          (ρ.factorInclusion j N K').left) ≫ (latticeFactorMap φ C hC).left =
      Spec.map (CommRingCat.ofHom (algebraMap B R)) ≫
        ((Grassmannian.chartPoint M J hM ≫ latticeFactorι K' (ρ.Slots j N) d) ≫
          (latticeFactorMap φ C₀ hC₀).left) ≫ (ρ.factorInclusion j N K).left := by
  let e := IsScalarTower.toAlgHom K' B R
  have hM' : IsUnit ((M.map e).submatrix id J).det := by
    rw [Matrix.submatrix_map]
    change IsUnit (e.toRingHom.mapMatrix (M.submatrix id J)).det
    rw [← RingHom.map_det]
    exact hM.map e
  have hpt : Spec.map (CommRingCat.ofHom (algebraMap B R)) ≫
      Grassmannian.chartPoint (k := K') M J hM = Grassmannian.chartPoint (M.map e) J hM' :=
    Grassmannian.point_map e M _ one_pos _
  have hM₀ : IsUnit ((M.map e * C₀.map (algebraMap K' R)).submatrix id J₀).det := by
    rw [show M.map e * C₀.map (algebraMap K' R) =
        (M * C₀.map (algebraMap K' B)).map (algebraMap B R) by
      rw [Matrix.map_mul, Matrix.map_map]
      exact congrArg (M.map e * C₀.map ·)
        (congrArg DFunLike.coe (IsScalarTower.algebraMap_eq K' B R)),
      Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hJ₀
  simp only [← Category.assoc, hpt]
  exact chartPoint_inclusion_map ρ N j hC₀ hC hD h (by
    rw [IsScalarTower.algebraMap_eq K' B R, IsScalarTower.algebraMap_eq K B R, RingHom.comp_assoc,
      hφ]) d _ J J₀ hM' hM₀

include hD h in
/-- Both composites agree on the point of a matrix. -/
private theorem chartPoint_inclusion_map_eq {B : Type u} [CommRing B] [Algebra K B] [Algebra K' B]
    (hφ : (algebraMap K' B).comp φ = algebraMap K B)
    (d : Fin (Fintype.card (ρ.Slots j N) + 1)) (M : Matrix (Fin d) (ρ.Slots j N) B)
    (J : Fin d → ρ.Slots j N) (hM : IsUnit (M.submatrix id J).det) :
    ((Grassmannian.chartPoint M J hM ≫ latticeFactorι K' (ρ.Slots j N) d) ≫
        (ρ.factorInclusion j N K').left) ≫ (latticeFactorMap φ C hC).left =
      ((Grassmannian.chartPoint M J hM ≫ latticeFactorι K' (ρ.Slots j N) d) ≫
        (latticeFactorMap φ C₀ hC₀).left) ≫ (ρ.factorInclusion j N K).left := by
  obtain ⟨E, hE⟩ := id hC₀
  obtain ⟨S, hS⟩ := Grassmannian.exists_rightInverse hM
  have hS₀ : (M * C₀.map (algebraMap K' B)) * (E.map (algebraMap K' B) * S) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C₀.map _), ← Matrix.map_mul, hE,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, hS]
  refine specHom_ext_away fun q => ?_
  obtain ⟨J₀, hJ₀⟩ := Grassmannian.exists_minor_notMem hS₀ q.asIdeal q.isPrime.ne_top
  exact ⟨_, hJ₀, chartPoint_inclusion_map_away ρ N j hC₀ hC hD h hφ d M J J₀ hM
    (IsLocalization.Away.algebraMap_isUnit _)⟩

include hD h in
/-- Both composites agree on affine points. -/
theorem specHom_inclusion_map {A : Type u} [CommRing A] [Algebra K A] [Algebra K' A]
    (hφ : (algebraMap K' A).comp φ = algebraMap K A)
    (x : Spec (CommRingCat.of A) ⟶ (latticeFactor K' (ρ.Slots j N)).left)
    (hx0 : x ≫ (latticeFactor K' (ρ.Slots j N)).hom =
      Spec.map (CommRingCat.ofHom (algebraMap K' A))) :
    x ≫ (ρ.factorInclusion j N K').left ≫ (latticeFactorMap φ C hC).left =
      x ≫ (latticeFactorMap φ C₀ hC₀).left ≫ (ρ.factorInclusion j N K).left := by
  refine specHom_ext_away fun p => ?_
  obtain ⟨g, hg, d, M, J, hM, hx, -⟩ := exists_away_isPointOf x hx0 p
  refine ⟨g, hg, ?_⟩
  simp only [← Category.assoc]
  rw [hx]
  exact chartPoint_inclusion_map_eq ρ N j hC₀ hC hD h (by
    rw [IsScalarTower.algebraMap_eq K' A, IsScalarTower.algebraMap_eq K A, RingHom.comp_assoc, hφ])
    d M J hM

include hD h in
/-- One factor of the inclusion commutes with maps of matrices. -/
theorem factorInclusion_latticeFactorMap :
    (ρ.factorInclusion j N K').left ≫ (latticeFactorMap φ C hC).left =
      (latticeFactorMap φ C₀ hC₀).left ≫ (ρ.factorInclusion j N K).left := by
  let X := (latticeFactor K' (ρ.Slots j N))
  refine Scheme.Cover.hom_ext X.left.affineOpenCover.openCover _ _ fun i => ?_
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (X.left.affineOpenCover.f i ≫ X.hom)
  exact @specHom_inclusion_map _ _ _ _ _ ρ N j _ _ _ _ φ _ hC₀ _ hC _ _ hD h
    (X.left.affineOpenCover.X i) _ (ψ.hom.comp φ).toAlgebra ψ.hom.toAlgebra rfl
    (X.left.affineOpenCover.f i) hψ.symm

end Chart

/-- **The inclusion commutes with maps of families of matrices** that keep the new top slots. -/
theorem ambientInclusion_ambientMap {K K' : Type u} [CommRing K] [CommRing K'] (φ : K →+* K')
    (C₀ : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K') (hC₀ : ∀ j, ∃ E, C₀ j * E = 1)
    (C : ∀ j, Matrix (ρ.Slots j (N + 1)) (ρ.Slots j (N + 1)) K') (hC : ∀ j, ∃ E, C j * E = 1)
    (h : ∀ j, ∃ (F : Matrix (ρ.Slots j N) (Fin (ρ.size j)) K')
      (D : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) K'), IsUnit D.det ∧
        ρ.slotMatrix j N K' * C j = Matrix.fromBlocks (C₀ j) F 0 D * ρ.slotMatrix j N K') :
    (ρ.ambientInclusion N K').left ≫ ρ.ambientMap (N + 1) φ C hC =
      ρ.ambientMap N φ C₀ hC₀ ≫ (ρ.ambientInclusion N K).left := by
  refine ρ.ambient_hom_ext (N + 1) ?_ fun j => ?_
  · rw [Category.assoc, MatrixRealisation.ambientMap_hom, ← Category.assoc, Over.w, Category.assoc,
      Over.w, MatrixRealisation.ambientMap_hom]
  · obtain ⟨F, D, hD, hj⟩ := h j
    rw [Category.assoc, MatrixRealisation.ambientMap_factor, ← Category.assoc,
      MatrixRealisation.ambientInclusion_factor, Category.assoc, Category.assoc,
      MatrixRealisation.ambientInclusion_factor, ← Category.assoc (ρ.ambientMap N φ C₀ hC₀),
      MatrixRealisation.ambientMap_factor, Category.assoc]
    exact congrArg (ρ.ambientFactor N K' j ≫ ·)
      (factorInclusion_latticeFactorMap ρ N j (hC₀ j) (hC j) hD hj)

end SatakePackage.LanglandsSatake

end
