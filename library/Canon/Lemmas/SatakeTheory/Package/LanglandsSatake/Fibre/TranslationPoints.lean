import Canon.Lemmas.LanglandsSatake.Fibre.FactorChange
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TranslationProduct

/-!
# The factors of the translation

In each factor the translation of the family is the change of coordinates by the substitution
`t ↦ t + s` in the family of graphs `[1 C]` over the parameters, followed by the involution of
the parameters.

## Main definitions

* `LanglandsSatake.slotTranslationGraph`: the substitution as rows of a family of graphs.

## Main results

* `LanglandsSatake.familyAction_proj_eq`: a family of changes of coordinates in one factor.
* `LanglandsSatake.productTranslation_factor`: the factors of the translation.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {R : Type u} [CommRing R]

/-- A matrix as rows of a family of graphs without extra rows. -/
def squareRows {ι ν : Type u} (C : Matrix ι ν R) : Matrix (ι ⊕ Fin 0) ν R :=
  Matrix.fromRows C 0

/-- A matrix with a right inverse gives rows with a right inverse. -/
theorem exists_rightInverse_squareRows {ι ν : Type u} [Fintype ν] [DecidableEq ι] {C : Matrix ι ν R}
    (hC : ∃ D : Matrix ν ι R, C * D = 1) : ∃ D : Matrix ν (ι ⊕ Fin 0) R, squareRows C * D = 1 := by
  obtain ⟨D, hD⟩ := hC
  refine ⟨Matrix.fromCols D 0, ?_⟩
  rw [squareRows, Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one]
  ext (i | i) (l | l) <;> first | exact i.elim0 | exact l.elim0 | simp [hD]

/-- The image under such rows is the preimage. -/
theorem matrixImage_squareRows {A ι ν : Type u} [CommRing A] [Fintype ν] (C : Matrix ι ν A)
    (V : Submodule A (ι → A)) : matrixImage (squareRows C) V = V.comap C.mulVecLin := by
  ext v
  simp only [mem_matrixImage, squareRows, Matrix.toRows₁_fromRows, Matrix.toRows₂_fromRows,
    Submodule.mem_comap, Matrix.mulVecLin_apply]
  exact and_iff_left (funext fun i => i.elim0)

/-- The value of the action of a square matrix. -/
theorem squareRows_map {ι ν A : Type u} [CommRing A] [Algebra R A] (C : Matrix ι ν R) :
    (squareRows C).map (algebraMap R A) = squareRows (C.map (algebraMap R A)) := by
  ext (i | i) j
  · rfl
  · exact i.elim0

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) [Algebra k R]

/-- **A family of changes of coordinates**, in one factor of the product with the parameters. -/
theorem familyAction_proj_eq (C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) R)
    (hC : ∀ j, ∃ D, C j * D = 1) (j : Fin ρ.count) :
    ρ.familyAction N C hC ≫ latticeProj ρ N j =
      prod.lift (ρ.ambientProjection N R) (familyParameter ρ R N) ≫
        prod.map (latticeProj ρ N j) (𝟙 _) ≫
          matrixImageHom (squareRows (C j)) (exists_rightInverse_squareRows (hC j)) ≫ prod.fst := by
  refine over_hom_ext_of_points (X := familySource ρ R N) (Z := latticeFactor k (ρ.Slots j N))
      (fun A x => ∃ (_ : Algebra R A) (V : Submodule A (ρ.Slots j N → A)),
    IsPointOf (k := R) (x ≫ ρ.ambientFactor N R j) V) (fun y => ?_) ?_
  · obtain ⟨A, x, hx, hy, i, V, -, hV, -⟩ := exists_nhd_isPointOf (K := R)
      (Pi.π (fun j => latticeFactor R (ρ.Slots j N)) j)
      (Pi.π (fun j => latticeFactor R (ρ.Slots j N)) j) y
    exact ⟨A, x, hx, hy, i, V, hV⟩
  rintro A x ⟨i, V, hV⟩
  let _ : Algebra k A := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hpar : x ≫ (ρ.latticeAmbient N R).hom = Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [← ρ.ambientFactor_hom N R j, ← Category.assoc]
    exact hV.comp_hom
  have hval : ∀ (D : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) R) (hD : ∀ j, ∃ E, D j * E = 1),
      IsPointOf (k := k) (x ≫ (ρ.familyAction N D hD ≫ latticeProj ρ N j).left)
        (V.comap ((D j).map (algebraMap R A)).mulVecLin) := fun D hD => by
    have h := isPointOf_latticeFactorMap (φ := algebraMap k R) (A := A) rfl (D j) (hD j) hV
    rw [Category.assoc] at h
    have e : x ≫ (ρ.familyAction N D hD ≫ latticeProj ρ N j).left =
        x ≫ ρ.ambientFactor N R j ≫ (latticeFactorMap (algebraMap k R) (D j) (hD j)).left :=
      congrArg (x ≫ ·) (ρ.ambientMap_factor N (algebraMap k R) D hD j)
    rw [e]
    exact h
  refine (hval C hC).unique ?_
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ prod.fst, ← point_comp,
    ← matrixImage_squareRows, ← squareRows_map]
  refine isPointOf_matrixImageHom (k := k) _ _ ?_ ?_
  · rw [point_comp, Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd]
    exact hpar
  · rw [point_comp, Category.assoc, prod.map_fst, prod.lift_fst_assoc]
    have h1 := hval (fun _ => 1) fun _ => ⟨1, one_mul 1⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mulVecLin_one, Submodule.comap_id] at h1
    exact h1

/-- The substitution `t ↦ t + s` in one factor, as rows of a family of graphs. -/
abbrev slotTranslationGraph (s : R) (j : Fin ρ.count) :
    Matrix (ρ.Slots j N ⊕ Fin 0) (ρ.Slots j N) R :=
  squareRows (slotTranslation ρ N s j)

variable {σ : R →ₐ[k] R} {s : R} (hσ : σ.comp σ = AlgHom.id k R) (hs : σ s = -s)

/-- The translation over the projection is the family of substitutions. -/
theorem familyTranslation_projection :
    (familyTranslation ρ N hσ hs).hom ≫ ρ.ambientProjection N R =
      ρ.familyAction N (slotTranslation ρ N s) (slotTranslation_rightInverse ρ N s) := by
  have e : ∀ j, slotTranslation ρ N s j *
      (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) R).map σ.toRingHom = slotTranslation ρ N s j :=
    fun j => by rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, MatrixRealisation.ambientProjection_left_eq_ambientMap]
  change ρ.ambientMap N σ.toRingHom _ _ ≫ _ = ρ.ambientMap N (algebraMap k R) _ _
  rw [ρ.ambientMap_comp N _ _ _ _ _ _ fun j =>
    ⟨_, (congrArg (· * _) (e j)).trans (slotTranslation_mul_neg ρ N s j)⟩]
  exact ρ.ambientMap_congr N σ.comp_algebraMap (funext e) _ _

/-- **The factors of the translation.** -/
theorem productTranslation_factor (j : Fin ρ.count) :
    (productTranslation ρ N hσ hs).hom ≫ prod.map (latticeProj ρ N j) (𝟙 _) =
      prod.map (latticeProj ρ N j) (𝟙 _) ≫
        prod.lift (matrixImageHom (slotTranslationGraph ρ N s j)
            (exists_rightInverse_squareRows (slotTranslation_rightInverse ρ N s j)) ≫ prod.fst)
          (prod.snd ≫ baseMap k σ) := by
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.map_fst, Category.assoc, prod.lift_fst]
    have := isIso_familySource_lift ρ R N
    simp only [productTranslation, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
      Category.assoc, prod.lift_fst_assoc, IsIso.inv_comp_eq]
    rw [← Category.assoc (familyTranslation ρ N hσ hs).hom, familyTranslation_projection,
      familyAction_proj_eq]
  · rw [Category.assoc, prod.map_snd, Category.comp_id, productTranslation_snd, Category.assoc,
      prod.lift_snd, prod.map_snd_assoc, Category.id_comp]

end SatakePackage.LanglandsSatake

end
