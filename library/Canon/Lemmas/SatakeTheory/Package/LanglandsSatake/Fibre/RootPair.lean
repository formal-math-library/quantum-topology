import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilySetting
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilySlices
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ParameterChange
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TranslationPoints

/-!
# The map to pairs with the second lattice in the coordinate of its root

The family has the root `s`, and the second lattice of a twisted product lives in the window of
`(t - s)ᵃ` read in the coordinate `t - s`, so that it is a constant lattice.  The map to pairs
first returns it to the coordinate `t`.

## Main definitions

* `LanglandsSatake.rootShift`: `(V, s) ↦ (V T(-s), s)`.
* `LanglandsSatake.familyRootPair`: `(Γ, V, s) ↦ (Γ ∘ Λ₀, Γ ∘ V T(-s), s)`.

## Main results

* `LanglandsSatake.familyRootPairMap_first`.
* `LanglandsSatake.rationalSlice_familyRootPair`: at `s = 0` it is the map of graphs to pairs.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian Polynomial
  ClassicalLanglands DerivedGeometry ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {R : Type u} [CommRing R] [Algebra k R] (a : ℕ) (s : R)

/-- **A lattice in the coordinate of the root `s` read in the coordinate `t`.** -/
def rootShift : ρ.latticeAmbient a k ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ baseOver k R :=
  familyActHom ρ (slotTranslationGraph ρ a (-s))
    fun j => exists_rightInverse_squareRows (slotTranslation_rightInverse ρ a (-s) j)

/-- The values of the shift. -/
theorem isPointOf_rootShift (j : Fin ρ.count) {A : Type u} [CommRing A] [Algebra k A]
    [Algebra R A] [IsScalarTower k R A] {X : Over (Spec (CommRingCat.of k))}
    {g : X ⟶ ρ.latticeAmbient a k ⨯ baseOver k R} {x : Spec (CommRingCat.of A) ⟶ X.left}
    (hs : x ≫ (g ≫ prod.snd).left = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    {V : Submodule A (ρ.Slots j a → A)}
    (hV : IsPointOf (x ≫ (g ≫ prod.fst ≫ latticeProj ρ a j).left) V) :
    IsPointOf (x ≫ (g ≫ rootShift ρ a s ≫ prod.fst ≫ latticeProj ρ a j).left)
      (V.comap (slotTranslation ρ a (algebraMap R A (-s)) j).mulVecLin) := by
  have e : rootShift ρ a s ≫ prod.fst ≫ latticeProj ρ a j =
      prod.map (latticeProj ρ a j) (𝟙 _) ≫ matrixImageHom (slotTranslationGraph ρ a (-s) j)
        (exists_rightInverse_squareRows (slotTranslation_rightInverse ρ a (-s) j)) ≫
          prod.fst := by
    rw [rootShift, ← prod.map_fst (latticeProj ρ a j) (𝟙 (baseOver k R)), ← Category.assoc,
      familyActHom_factor, Category.assoc]
  rw [e, ← Category.assoc, ← point_comp, ← matrixImage_squareRows, ← slotTranslation_map,
    ← squareRows_map]
  refine isPointOf_matrixImageHom (k := k) _ _ ?_ ?_
  · rw [point_comp, Category.assoc, prod.map_snd, Category.comp_id]
    exact hs
  · rw [point_comp, Category.assoc, prod.map_fst]
    exact hV

/-- Where the root is at the origin the shift changes nothing. -/
theorem rationalSlice_rootShift (φ : R →ₐ[k] k) (h0 : φ s = 0) :
    rationalSlice φ _ ≫ rootShift ρ a s = rationalSlice φ _ := by
  refine Limits.prod.hom_ext (latticeAmbient_hom_ext ρ fun j => ?_) ?_
  · simp only [Category.assoc]
    refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A)
      (V : Submodule A (ρ.Slots j a → A)), IsPointOf (x ≫ (latticeProj ρ a j).left) V)
      (fun y => ?_) ?_
    · obtain ⟨A, x, hx, hy, i, V, -, hV, -⟩ :=
        exists_nhd_isPointOf (latticeProj ρ a j) (latticeProj ρ a j) y
      exact ⟨A, x, hx, hy, i, V, hV⟩
    rintro A x ⟨i, V, hV⟩
    let _ : Algebra R A := ((algebraMap k A).comp φ.toRingHom).toAlgebra
    have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun r =>
      congrArg (algebraMap k A) (φ.commutes r).symm
    have hs : x ≫ (rationalSlice φ (ρ.latticeAmbient a k) ≫ prod.snd).left =
        Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
      have hb : x ≫ (ρ.latticeAmbient a k).hom = Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
        (comp_left_comp_hom _ x).symm.trans hV.comp_hom
      rw [rationalSlice, prod.lift_snd, Over.comp_left]
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hb)).trans ?_
      exact (Spec.map_comp _ _).symm
    have hfst : rationalSlice φ (ρ.latticeAmbient a k) ≫ prod.fst ≫ latticeProj ρ a j =
        latticeProj ρ a j := by
      rw [rationalSlice, prod.lift_fst_assoc, Category.id_comp]
    have h := isPointOf_rootShift ρ a s j hs (V := V) (by rw [hfst]; exact hV)
    rw [show algebraMap R A (-s) = 0 by
      change algebraMap k A (φ (-s)) = 0
      rw [map_neg, h0, neg_zero, map_zero],
      slotTranslation_zero, Matrix.mulVecLin_one, Submodule.comap_id] at h
    rw [hfst]
    exact h.unique hV
  · rw [Category.assoc, rootShift, familyActHom_snd]

variable {a} (B : ℕ)

/-- The second lattice of a graph and a lattice shifted to the coordinate `t`. -/
def pairShift : (graphAmbient ρ a B ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R ⟶
    (graphAmbient ρ a B ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R :=
  prod.lift (prod.lift (prod.fst ≫ prod.fst)
    (prod.map prod.snd (𝟙 _) ≫ rootShift ρ a s ≫ prod.fst)) prod.snd

/-- The two factors of a shifted pair. -/
theorem pairShift_fst : pairShift (a := a) ρ s B ≫ prod.fst = prod.lift (prod.fst ≫ prod.fst)
    (prod.map prod.snd (𝟙 _) ≫ rootShift ρ a s ≫ prod.fst) := by
  rw [pairShift, prod.lift_fst]

/-- The parameter is kept. -/
theorem pairShift_snd : pairShift (a := a) ρ s B ≫ prod.snd = prod.snd := by
  rw [pairShift, prod.lift_snd]

/-- **The map to pairs of a family with root `s`**: `(Γ, V, s) ↦ (Γ ∘ Λ₀, Γ ∘ V T(-s), s)`. -/
def familyRootPair (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    (graphAmbient ρ a B ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R ⟶
      (ρ.latticeAmbient B k ⨯ ρ.latticeAmbient B k) ⨯ baseOver k R :=
  pairShift ρ s B ≫ familyPair ρ B f hf hfa

/-- The map to pairs is that of the shifted pair. -/
theorem familyRootPair_eq (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    familyRootPair ρ s B f hf hfa = pairShift ρ s B ≫ familyPair ρ B f hf hfa :=
  eq_of_heq ((heq_of_eq (familyRootPair.eq_1 ρ s B f hf hfa)).trans (comp_heq_comp (by exact rfl)
    (by exact rfl) (by exact rfl) (by exact HEq.rfl) (by exact HEq.rfl)))

/-- The first lattice does not see the shift. -/
theorem pairShift_first :
    pairShift ρ s B ≫ prod.map prod.fst (𝟙 _) =
      (prod.map prod.fst (𝟙 _) :
        (graphAmbient ρ a B ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R ⟶ _) :=
  (lift_lift_map_fst _ _ _).trans (Limits.prod.hom_ext
    ((prod.lift_fst _ _).trans (prod.map_fst _ _).symm)
    ((prod.lift_snd _ _).trans ((prod.map_snd _ _).trans (Category.comp_id _)).symm))

/-- Where the root is at the origin it is the map of graphs to pairs. -/
theorem rationalSlice_familyRootPair (φ : R →ₐ[k] k) (h0 : φ s = 0) {f : R[X]} (hf : f.Monic)
    (hfa : f.natDegree = a) (ef : f.map φ.toRingHom = X ^ a) :
    rationalSlice φ _ ≫ familyRootPair ρ s B f hf hfa = graphPair ρ a B ≫ rationalSlice φ _ := by
  rw [familyRootPair_eq, ← Category.assoc, ← rationalSlice_familyPair ρ φ hf hfa ef]
  congr 1
  have h₁ (Z : Over (Spec (CommRingCat.of k))) : rationalSlice φ Z ≫ prod.fst = 𝟙 Z := by
    rw [rationalSlice, prod.lift_fst]
  have h₂ (Z : Over (Spec (CommRingCat.of k))) :
      rationalSlice φ Z ≫ prod.snd = toBaseOver Z ≫ baseMap k φ := by
    rw [rationalSlice, prod.lift_snd]
  refine Limits.prod.hom_ext (Limits.prod.hom_ext ?_ ?_) ?_
  · simp only [Category.assoc]
    rw [reassoc_of% pairShift_fst ρ s B, prod.lift_fst]
  · simp only [Category.assoc]
    have e : rationalSlice φ (graphAmbient ρ a B ⨯ ρ.latticeAmbient a k) ≫
        prod.map prod.snd (𝟙 _) = prod.snd ≫ rationalSlice φ _ := by
      refine Limits.prod.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, prod.map_fst, reassoc_of% h₁, h₁, Category.comp_id]
      · rw [Category.assoc, Category.assoc, prod.map_snd, Category.comp_id, h₂, h₂,
          ← Category.assoc, comp_toBaseOver]
    rw [reassoc_of% pairShift_fst ρ s B, prod.lift_snd, reassoc_of% e,
      reassoc_of% rationalSlice_rootShift ρ a s φ h0, h₁, reassoc_of% h₁, Category.comp_id]
  · simp only [Category.assoc]
    rw [pairShift_snd]

section Variety

variable [Algebra.Smooth k R] (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a)

/-- The map to pairs of a family with root `s`, as a map of smooth varieties. -/
def familyRootPairMap : familyGraphs (R := R) ρ a B ⟶ familySources (R := R) ρ B B :=
  ObjectProperty.homMk (familyRootPair ρ s B f hf hfa)

/-- **The first lattice of a pair** of the family is the lattice of its graph. -/
theorem familyRootPairMap_first :
    familyRootPairMap ρ s B f hf hfa ≫ familyFirstMap ρ B B =
      familyQMap ρ a B f hf hfa ≫ familyFirstMap ρ B a := by
  have h : familyPair ρ B f hf hfa ≫ prod.map prod.fst (𝟙 _) =
      familyQ ρ B f hf hfa ≫ prod.map prod.fst (𝟙 _) :=
    (lift_lift_map_fst _ _ _).trans (lift_lift_map_fst _ _ _).symm
  have hl : familyLattice ρ B f hf hfa ≫ prod.snd = prod.snd := prod.lift_snd _ _
  have e : familyRootPair ρ s B f hf hfa ≫ prod.map prod.fst (𝟙 _) =
      familyQ ρ B f hf hfa ≫ prod.map prod.fst (𝟙 _) := by
    rw [familyRootPair_eq, Category.assoc, h, familyQ, insertFactor_map_fst (R := R)
      (ρ.latticeAmbient a k) (familyLattice ρ B f hf hfa) hl, ← Category.assoc, pairShift_first]
  exact ObjectProperty.hom_ext _ (square_of_heq e (by exact rfl) (by exact rfl) (by exact rfl)
    (by exact rfl) (by exact HEq.rfl) (by exact HEq.rfl) (by exact HEq.rfl) (by exact HEq.rfl))

end Variety

end SatakePackage.LanglandsSatake

end
