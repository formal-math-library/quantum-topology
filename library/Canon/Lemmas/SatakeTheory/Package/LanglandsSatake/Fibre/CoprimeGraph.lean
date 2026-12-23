import Canon.Lemmas.LanglandsSatake.Fibre.SumAmbient
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GraphTranslations
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.JetGraphImmersion
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RootWindows

/-!
# The graphs of a family where its two roots are coprime

Where `s` is invertible the window of `tᴺ (t - s)ᵃ` is the sum of those at `0` and at `s`, so a
lattice of level `N` and a jet at `s` make a graph from the window at `s`: the lattice at the
origin added to the graph of the jet.  These graphs are a closed subscheme of all the graphs over
the parameter, their lattices are the included lattice, and they carry a lattice at `s` to the
sum of the given lattice and its translate by the jet.

## Main definitions

* `LanglandsSatake.rootGraph`: `((M, η), s) ↦` the graph, with the parameter.

## Main results

* `LanglandsSatake.isClosedImmersion_rootGraph`.
* `LanglandsSatake.isPointOf_rootGraph_act`: the action.
* `LanglandsSatake.rootGraph_familyLattice`: the lattice of the graph is the included lattice.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian Polynomial

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- A parameter of a point over the base makes its ring an algebra over the parameters. -/
theorem exists_algebra_of_point {k : Type u} [CommRing k] {K A : Type u} [CommRing K] [CommRing A]
    [Algebra k K] [Algebra k A] {X : Over (Spec (CommRingCat.of k))} (p : X ⟶ baseOver k K)
    {x : Spec (CommRingCat.of A) ⟶ X.left}
    (hx : x ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    ∃ (_ : Algebra K A) (_ : IsScalarTower k K A),
      x ≫ p.left = Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
  let φ : CommRingCat.of K ⟶ CommRingCat.of A := Spec.preimage (x ≫ p.left)
  let _ : Algebra K A := φ.hom.toAlgebra
  have hφ : x ≫ p.left = Spec.map (CommRingCat.ofHom (algebraMap K A)) :=
    (Spec.map_preimage _).symm
  exact ⟨inferInstance, IsScalarTower.of_algebraMap_eq' <| congrArg CommRingCat.Hom.hom
    (Spec.map_injective (a₁ := CommRingCat.ofHom (algebraMap k A))
      (a₂ := CommRingCat.ofHom (algebraMap k K) ≫ CommRingCat.ofHom (algebraMap K A)) (by
        rw [Spec.map_comp, ← hφ, Category.assoc, ← hx]
        exact congrArg (x ≫ ·) (Over.w p).symm)), hφ⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {R : Type u} [CommRing R] [Algebra k R] {N a B : ℕ} (hB : N + a = B) {s : R} (hs : IsUnit s)
  {r q : R[X]} (hq : IsRootMultiplier N a s r q)

/-- The polynomial of a root has the degree of its multiplicity. -/
theorem natDegree_rootPow [Nontrivial R] (s : R) (a : ℕ) :
    ((X - Polynomial.C s) ^ a : R[X]).natDegree = a := by
  rw [(monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C, mul_one]

/-- A jet keeps the trivial lattice. -/
theorem comap_jetMatrix_originRows {A : Type u} [CommRing A] [Algebra k A]
    (φ : JetAlgebra k H (2 * a) →ₐ[k] A) (j : Fin ρ.count) :
    (LinearMap.ker (originRows ρ a j A).mulVecLin).comap
        ((ρ.jetMatrix j a).map φ).mulVecLin =
      LinearMap.ker (originRows ρ a j A).mulVecLin := by
  let x : Spec (CommRingCat.of A) ⟶ (affineJetScheme k H (2 * a)).left :=
    Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hx : x ≫ (affineJetScheme k H (2 * a)).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    refine (Spec.map_comp _ _).symm.trans ?_
    congr 1
    ext c
    exact φ.commutes c
  have hV : IsPointOf (x ≫ (originMap ρ (affineJetScheme k H (2 * a)) a ≫ latticeProj ρ a j).left)
      (LinearMap.ker (originRows ρ a j A).mulVecLin) := by
    rw [← point_comp]
    exact isPointOf_originMap ρ x hx a j
  have hg := isPointOf_jetGraph (ρ := ρ) φ j
  have hl := isPointOf_lift_imageHom (x := x) (g := jetGraph ρ a ≫ graphProj ρ a a j)
    (h := originMap ρ _ a ≫ latticeProj ρ a j) (by rw [Category.assoc]; exact hg) hV
  rw [relationImage_ker_fromCols_one] at hl
  have e : prod.lift (jetGraph ρ a ≫ graphProj ρ a a j)
      (originMap ρ (affineJetScheme k H (2 * a)) a ≫ latticeProj ρ a j) ≫
        imageHom k (ρ.Slots j a) (ρ.Slots j a) =
      originMap ρ _ a ≫ latticeProj ρ a j := by
    conv_rhs => rw [← jetGraph_graphLattice]
    rw [graphLattice]
    simp only [Category.assoc, graphAct_proj, prod.lift_map_assoc, prod.comp_lift_assoc,
      comp_originMap, Category.comp_id]
  rw [e] at hl
  exact hl.submodule_unique hV

variable (N a B) in
/-- The slots of two levels in those of their sum, in some order. -/
def sumSlots (j : Fin ρ.count) (h : N + a = B) : ρ.Slots j a ⊕ ρ.Slots j N ≃ ρ.Slots j B :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin]
    rw [← Nat.mul_add, ← h]
    congr 1
    omega)

/-- The reindexing matrix of the slots of a sum. -/
def sumReindex (j : Fin ρ.count) : Matrix (ρ.Slots j a ⊕ ρ.Slots j N) (ρ.Slots j B) k :=
  (1 : Matrix (ρ.Slots j B) (ρ.Slots j B) k).submatrix (sumSlots ρ N a B j hB) id

/-- The reindexing is invertible. -/
theorem exists_inverse_sumReindex (j : Fin ρ.count) :
    ∃ D : Matrix (ρ.Slots j B) (ρ.Slots j a ⊕ ρ.Slots j N) k,
      sumReindex ρ hB j * D = 1 ∧ D * sumReindex ρ hB j = 1 :=
  ⟨(1 : Matrix (ρ.Slots j B) (ρ.Slots j B) k).submatrix id (sumSlots ρ N a B j hB), by
    rw [sumReindex, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul,
      Matrix.submatrix_one_equiv], by
    rw [sumReindex, ← Matrix.submatrix_mul _ _ id _ id (Equiv.bijective _), Matrix.one_mul,
      Matrix.submatrix_id_id]⟩

/-- The sum of a graph from the window at the root and a lattice at the origin, in those slots. -/
def rootSum : graphAmbient ρ a a ⨯ ρ.latticeAmbient N k ⟶ graphAmbient ρ a B :=
  graphSumAmbient ρ (fun _ => 1) (fun _ => ⟨1, one_mul 1, one_mul 1⟩) (sumReindex ρ hB)
    (exists_inverse_sumReindex ρ hB)

/-- The change to the coordinates of the two roots. -/
def rootCoordinates (s : R) (r q : R[X]) (j : Fin ρ.count) :
    Matrix (ρ.Slots j B) (ρ.Slots j B) R :=
  (slotRootSplit ρ N a B s r q j).submatrix (Sum.swap ∘ (sumSlots ρ N a B j hB).symm) id

include hs hq in
omit [Algebra k R] in
/-- The change of coordinates is invertible. -/
theorem exists_rightInverse_rootCoordinates (j : Fin ρ.count) :
    ∃ D, rootCoordinates ρ hB s r q j * D = 1 := by
  obtain ⟨D, hD, -⟩ := exists_inverse_slotRootSplit ρ hs hq hB j
  refine ⟨D.submatrix id (Sum.swap ∘ (sumSlots ρ N a B j hB).symm), ?_⟩
  rw [rootCoordinates, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hD]
  exact Matrix.submatrix_one _
    ((Sum.swap_leftInverse.injective).comp (sumSlots ρ N a B j hB).symm.injective)

/-- **The graphs at coprime roots**: the graph of a jet at `s` plus a lattice at the origin. -/
def rootGraph :
    (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ baseOver k R ⟶
      graphAmbient ρ a B ⨯ baseOver k R :=
  prod.map (prod.lift (prod.snd ≫ jetGraph ρ a) prod.fst ≫ rootSum ρ hB) (𝟙 _) ≫
    graphRightTranslation ρ a B (slotTranslation ρ a s) (slotTranslation_rightInverse ρ a s) ≫
      graphLeftTranslation ρ a B (rootCoordinates ρ hB s r q)
        (exists_rightInverse_rootCoordinates ρ hB hs hq)

/-- The parameter is kept. -/
theorem rootGraph_snd : rootGraph ρ hB hs hq ≫ prod.snd = prod.snd := by
  rw [rootGraph, Category.assoc, Category.assoc, graphLeftTranslation_snd,
    graphRightTranslation_snd, prod.map_snd, Category.comp_id]

/-- **The graphs at coprime roots are a closed subscheme.** -/
theorem isClosedImmersion_rootGraph : IsClosedImmersion (rootGraph ρ hB hs hq).left := by
  let W := closedImmersionOver (Spec (CommRingCat.of k))
  have hj : W (jetGraph ρ a) := isClosedImmersion_jetGraph ρ a
  have hsum : W (rootSum ρ hB) := isClosedImmersion_graphSumAmbient ρ _ _ _ _
  have e : (prod.lift (prod.snd ≫ jetGraph ρ a) prod.fst :
      ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ _) =
        (prod.braiding _ _).hom ≫ prod.map (jetGraph ρ a) (𝟙 _) := by
    ext <;> simp
  have h₁ : W (prod.lift (prod.snd ≫ jetGraph ρ a) prod.fst ≫ rootSum ρ hB :
      ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ _) := by
    rw [e]
    exact W.comp_mem _ _ (W.comp_mem _ _ (W.of_isIso _)
      (prop_prod_map W hj (W.of_isIso (𝟙 _)))) hsum
  have := isIso_graphRightTranslation ρ (b := B) (slotTranslation ρ a s)
    (slotTranslation_rightInverse ρ a s)
  have := isIso_graphLeftTranslation ρ (a := a) (rootCoordinates ρ hB s r q)
    (exists_rightInverse_rootCoordinates ρ hB hs hq)
  exact W.comp_mem _ _ (prop_prod_map W h₁ (W.of_isIso (𝟙 _)))
    (W.comp_mem _ _ (W.of_isIso _) (W.of_isIso _))

/-- The values of the sum of a jet and a lattice. -/
theorem isPointOf_rootSum (j : Fin ρ.count) {A : Type u} [CommRing A] [Algebra k A]
    (φ : JetAlgebra k H (2 * a) →ₐ[k] A) {X : Over (Spec (CommRingCat.of k))}
    {g : X ⟶ ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)}
    {x : Spec (CommRingCat.of A) ⟶ X.left}
    (hxj : x ≫ (g ≫ prod.snd).left = Spec.map (CommRingCat.ofHom φ.toRingHom))
    {M : Submodule A (ρ.Slots j N → A)}
    (hM : IsPointOf (x ≫ (g ≫ prod.fst ≫ latticeProj ρ N j).left) M) :
    IsPointOf (x ≫ ((g ≫ (prod.lift (prod.snd ≫ jetGraph ρ a) prod.fst ≫ rootSum ρ hB) ≫
        graphProj ρ a B j) ≫ graphFactorι k _ _).left)
      (splitEquations (graphSumMatrix (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A)
        ((sumReindex ρ hB j).map (algebraMap k A)))
        (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A)
          ((ρ.jetMatrix j a).map φ)).mulVecLin) M) := by
  let u : X ⟶ graphFactor k (ρ.Slots j a) (ρ.Slots j a) ⨯ latticeFactor k (ρ.Slots j N) :=
    prod.lift ((g ≫ prod.snd) ≫ jetGraph ρ a ≫ graphProj ρ a a j)
      (g ≫ prod.fst ≫ latticeProj ρ N j)
  have e : g ≫ (prod.lift (prod.snd ≫ jetGraph ρ a) prod.fst ≫ rootSum ρ hB) ≫
      graphProj ρ a B j = u ≫ graphSum (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k)
        (sumReindex ρ hB j) ⟨1, one_mul 1, one_mul 1⟩ (exists_inverse_sumReindex ρ hB j) := by
    simp only [u, rootSum, Category.assoc, graphSumAmbient_proj, prod.lift_map_assoc,
      prod.comp_lift_assoc]
  have h₁ : IsPointOf ((x ≫ u.left) ≫ (prod.fst ≫ graphFactorι k _ _).left)
      (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A)
        ((ρ.jetMatrix j a).map φ)).mulVecLin) := by
    rw [point_comp, prod.lift_fst_assoc, Category.assoc (g ≫ prod.snd), ← point_comp, hxj,
      Category.assoc]
    exact isPointOf_jetGraph φ j
  have h₂ : IsPointOf ((x ≫ u.left) ≫ (prod.snd : _ ⟶ latticeFactor k (ρ.Slots j N)).left) M := by
    rw [point_comp, prod.lift_snd]
    exact hM
  have h := isPointOf_graphSum (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) k) (sumReindex ρ hB j)
    ⟨1, one_mul 1, one_mul 1⟩ (exists_inverse_sumReindex ρ hB j) h₁ h₂
  rw [Matrix.map_one _ (map_zero _) (map_one _), point_comp] at h
  rwa [e, Category.assoc]

variable {A : Type u} [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  (φ : JetAlgebra k H (2 * a) →ₐ[k] A) {X : Over (Spec (CommRingCat.of k))}
  {g : X ⟶ (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ baseOver k R}
  {x : Spec (CommRingCat.of A) ⟶ X.left}
  (hxs : x ≫ (g ≫ prod.snd).left = Spec.map (CommRingCat.ofHom (algebraMap R A)))
  (hxj : x ≫ (g ≫ prod.fst ≫ prod.snd).left = Spec.map (CommRingCat.ofHom φ.toRingHom))
  (j : Fin ρ.count) {M : Submodule A (ρ.Slots j N → A)}
  (hM : IsPointOf (x ≫ (g ≫ prod.fst ≫ prod.fst ≫ latticeProj ρ N j).left) M)

include hxs hxj hM in
/-- The values of the graphs at coprime roots. -/
theorem isPointOf_rootGraph :
    IsPointOf (x ≫ ((g ≫ rootGraph ρ hB hs hq ≫ prod.fst ≫ graphProj ρ a B j) ≫
        graphFactorι k _ _).left)
      (relationComp (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j B) (ρ.Slots j B) A)
          ((rootCoordinates ρ hB s r q j).map (algebraMap R A))).mulVecLin)
        (relationComp (splitEquations (graphSumMatrix (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A)
            ((sumReindex ρ hB j).map (algebraMap k A)))
          (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A)
            ((ρ.jetMatrix j a).map φ)).mulVecLin) M)
          (LinearMap.ker (Matrix.fromCols (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A)
            ((slotTranslation ρ a s j).map (algebraMap R A))).mulVecLin))) := by
  let g₀ := g ≫ prod.map (prod.lift (prod.snd ≫ jetGraph ρ a) prod.fst ≫ rootSum ρ hB) (𝟙 _)
  have hxs₀ : x ≫ (g₀ ≫ prod.snd).left = Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [Category.assoc, prod.map_snd, Category.comp_id]
    exact hxs
  have h₀ := isPointOf_rootSum ρ hB j φ (g := g ≫ prod.fst) (x := x)
    (by rw [Category.assoc]; exact hxj) (by rw [Category.assoc]; exact hM)
  have e₀ : g₀ ≫ prod.fst ≫ graphProj ρ a B j = (g ≫ prod.fst) ≫
      (prod.lift (prod.snd ≫ jetGraph ρ a) prod.fst ≫ rootSum ρ hB) ≫ graphProj ρ a B j := by
    simp only [g₀, Category.assoc, prod.map_fst_assoc]
  rw [← e₀] at h₀
  have h₁ := isPointOf_graphRightTranslation ρ (slotTranslation ρ a s)
    (slotTranslation_rightInverse ρ a s) j hxs₀ h₀
  let g₁ := g₀ ≫ graphRightTranslation ρ a B (slotTranslation ρ a s)
    (slotTranslation_rightInverse ρ a s)
  have hxs₁ : x ≫ (g₁ ≫ prod.snd).left = Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [Category.assoc, graphRightTranslation_snd]
    exact hxs₀
  have e₁ : g₁ ≫ prod.fst ≫ graphProj ρ a B j = g₀ ≫ graphRightTranslation ρ a B
      (slotTranslation ρ a s) (slotTranslation_rightInverse ρ a s) ≫ prod.fst ≫
        graphProj ρ a B j := Category.assoc _ _ _
  rw [← e₁] at h₁
  have h₂ := isPointOf_graphLeftTranslation ρ (rootCoordinates ρ hB s r q)
    (exists_rightInverse_rootCoordinates ρ hB hs hq) j hxs₁ h₁
  have e₂ : g ≫ rootGraph ρ hB hs hq ≫ prod.fst ≫ graphProj ρ a B j =
      g₁ ≫ graphLeftTranslation ρ a B (rootCoordinates ρ hB s r q)
        (exists_rightInverse_rootCoordinates ρ hB hs hq) ≫ prod.fst ≫ graphProj ρ a B j := by
    simp only [g₁, g₀, rootGraph, Category.assoc]
  rwa [e₂]

include hxs hxj hM in
/-- **The action**: a lattice in the coordinate `t` goes to the sum of the given lattice and the
translate by the jet of that lattice in the coordinate `t - s`. -/
theorem isPointOf_rootGraph_act {v : X ⟶ ρ.latticeAmbient a k}
    {V : Submodule A (ρ.Slots j a → A)}
    (hV : IsPointOf (x ≫ (v ≫ latticeProj ρ a j).left) V) :
    IsPointOf (x ≫ (prod.lift (g ≫ rootGraph ρ hB hs hq ≫ prod.fst) v ≫ graphAct ρ a B ≫
        latticeProj ρ B j).left)
      (splitEquations ((slotRootSplit ρ N a B s r q j).map (algebraMap R A)) M
        ((V.comap (slotTranslation ρ a (algebraMap R A s) j).mulVecLin).comap
          ((ρ.jetMatrix j a).map φ).mulVecLin)) := by
  have hl := isPointOf_lift_imageHom (isPointOf_rootGraph ρ hB hs hq φ hxs hxj j hM) hV
  have e : prod.lift (g ≫ rootGraph ρ hB hs hq ≫ prod.fst) v ≫ graphAct ρ a B ≫
      latticeProj ρ B j = prod.lift (g ≫ rootGraph ρ hB hs hq ≫ prod.fst ≫ graphProj ρ a B j)
        (v ≫ latticeProj ρ a j) ≫ imageHom k _ _ := by
    rw [graphAct_proj, prod.lift_map_assoc]
    simp only [Category.assoc]
  rw [e]
  rw [relationImage_comp, relationImage_comp, relationImage_ker_fromCols_one,
    relationImage_ker_fromCols_one, slotTranslation_map] at hl
  have key := relationImage_graphSum (Q := (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A))
    (P := (sumReindex ρ hB j).map (algebraMap k A))
    (E := 1) (one_mul 1) (LinearMap.ker (Matrix.fromCols
      (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A) ((ρ.jetMatrix j a).map φ)).mulVecLin) M
    (V.comap (slotTranslation ρ a (algebraMap R A s) j).mulVecLin)
  rw [Matrix.mulVecLin_one, Submodule.comap_id] at key
  rw [key, relationImage_ker_fromCols_one, comap_splitEquations] at hl
  have hP : (sumReindex ρ hB j).map (algebraMap k A) *
      (rootCoordinates ρ hB s r q j).map (algebraMap R A) =
        ((slotRootSplit ρ N a B s r q j).map (algebraMap R A)).submatrix Sum.swap id := by
    rw [sumReindex, ← Matrix.submatrix_map, Matrix.map_one _ (map_zero _) (map_one _),
      rootCoordinates, ← Matrix.submatrix_map]
    ext i l
    simp [Matrix.mul_apply, Matrix.one_apply]
  rwa [hP, splitEquations_submatrix_swap] at hl

/-- **The lattice of a graph at coprime roots is the included lattice.** -/
theorem rootGraph_familyLattice [Nontrivial R] :
    rootGraph ρ hB hs hq ≫
        familyLattice ρ B ((Polynomial.X - Polynomial.C s) ^ a : R[X])
          ((monic_X_sub_C s).pow a) (natDegree_rootPow s a) =
      prod.map prod.fst (𝟙 _) ≫ familyInclusion ρ hB (Polynomial.X ^ N : R[X])
        ((Polynomial.X - Polynomial.C s) ^ a) (monic_X_pow N) (natDegree_X_pow N)
        ((monic_X_sub_C s).pow a) (natDegree_rootPow s a) := by
  let f : R[X] := (Polynomial.X - Polynomial.C s) ^ a
  have hf : f.Monic := (monic_X_sub_C s).pow a
  have hfa : f.natDegree = a := natDegree_rootPow s a
  refine Limits.prod.hom_ext (latticeAmbient_hom_ext ρ fun j => ?_) ?_
  swap
  · rw [Category.assoc, Category.assoc, familyLattice, prod.lift_snd, rootGraph_snd,
      familyInclusion, familyActHom_snd, prod.map_snd, Category.comp_id]
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A) (_ : Algebra R A)
    (_ : IsScalarTower k R A) (M : Submodule A (ρ.Slots j N → A)),
      IsPointOf (x ≫ ((prod.fst : (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯
          baseOver k R ⟶ _) ≫ prod.fst ≫ latticeProj ρ N j).left) M ∧
        x ≫ (prod.snd : _ ⟶ baseOver k R).left =
          Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (fun y => exists_nhd_over_isPointOf prod.snd _ y) ?_
  rintro A x ⟨i, i', i'', M, hM, hx⟩
  obtain ⟨i₂, i₃, hxj⟩ := exists_algebra_of_point (k := k) (K := JetAlgebra k H (2 * a))
    (prod.fst ≫ prod.snd) ((comp_left_comp_hom _ x).symm.trans hM.comp_hom)
  let φ : JetAlgebra k H (2 * a) →ₐ[k] A := IsScalarTower.toAlgHom k _ A
  have hV : IsPointOf (x ≫ ((prod.snd ≫ familyOrigin ρ f hf hfa) ≫ latticeProj ρ a j).left)
      (LinearMap.ker (slotOrigin ρ a ((Polynomial.X - Polynomial.C (algebraMap R A s)) ^ a :
        A[X]) j).mulVecLin) := by
    rw [Category.assoc, familyOrigin_proj, Over.comp_left, ← Category.assoc, hx]
    have h := (isPointOf_matrixPointHom (k := k) _
      (exists_rightInverse_slotOrigin ρ hf hfa j)).map A
    rw [extendSubmodule_ker_of_mul_eq_one A
      (exists_rightInverse_slotOrigin ρ hf hfa j).choose_spec] at h
    have e : (slotOrigin ρ a f j).map (algebraMap R A) =
        slotOrigin ρ a ((Polynomial.X - Polynomial.C (algebraMap R A s)) ^ a : A[X]) j := by
      rw [slotOrigin, slotOrigin, ← Matrix.submatrix_map, originMatrix_map _ hf,
        Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rwa [e] at h
  have act := isPointOf_rootGraph_act ρ hB hs hq φ (g := 𝟙 _) (x := x)
    (by rw [Category.id_comp]; exact hx) (by rw [Category.id_comp]; exact hxj) j
    (by rw [Category.id_comp]; exact hM) hV
  rw [comap_ker_slotOrigin, comap_jetMatrix_originRows,
    show (slotRootSplit ρ N a B s r q j).map (algebraMap R A) = slotRootSplit ρ N a B
      (algebraMap R A s) (r.map (algebraMap R A)) (q.map (algebraMap R A)) j by
      rw [slotRootSplit, slotRootSplit, ← Matrix.submatrix_map, rootSplit_map],
    splitEquations_slotRootSplit_origin ρ j hB (hq.map (algebraMap R A))] at act
  have eL : ((rootGraph ρ hB hs hq ≫ familyLattice ρ B f hf hfa) ≫ prod.fst) ≫
      latticeProj ρ B j = prod.lift (𝟙 _ ≫ rootGraph ρ hB hs hq ≫ prod.fst)
        (prod.snd ≫ familyOrigin ρ f hf hfa) ≫ graphAct ρ a B ≫ latticeProj ρ B j := by
    rw [Category.id_comp, familyLattice, Category.assoc, Category.assoc, prod.lift_fst_assoc,
      Category.assoc, prod.comp_lift_assoc, reassoc_of% rootGraph_snd ρ hB hs hq]
  rw [← eL] at act
  have eR : (prod.map prod.fst (𝟙 _) ≫ familyInclusion ρ hB (Polynomial.X ^ N : R[X])
      ((Polynomial.X - Polynomial.C s) ^ a) (monic_X_pow N) (natDegree_X_pow N) hf hfa) ≫
        prod.fst ≫ latticeProj ρ B j =
        (prod.map (prod.fst ≫ latticeProj ρ N j) (𝟙 _) :
          (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ baseOver k R ⟶ _) ≫
          matrixImageHom (slotWindowInclusion ρ hB (Polynomial.X ^ N) f j)
            (exists_rightInverse_slotWindowInclusion ρ hB (monic_X_pow N) (natDegree_X_pow N) hf
              hfa j) ≫ prod.fst := by
    rw [← prod.map_fst (latticeProj ρ B j) (𝟙 (baseOver k R)), Category.assoc, familyInclusion,
      reassoc_of% familyActHom_factor, prod.map_map_assoc, Category.comp_id]
  refine act.unique ?_
  rw [Category.assoc _ prod.fst, eR, ← point_comp]
  have h := isPointOf_matrixImageHom (k := k) (slotWindowInclusion ρ hB (Polynomial.X ^ N) f j)
    (exists_rightInverse_slotWindowInclusion ρ hB (monic_X_pow N) (natDegree_X_pow N) hf hfa j)
    (x := x ≫ ((prod.map (prod.fst ≫ latticeProj ρ N j) (𝟙 _) :
      (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ baseOver k R ⟶ _)).left)
    (A := A) (V := M)
    (by rw [point_comp, prod.map_snd, Category.comp_id]; exact hx)
    (by rw [point_comp, prod.map_fst]; exact hM)
  rwa [show (slotWindowInclusion ρ hB (Polynomial.X ^ N : R[X]) f j).map (algebraMap R A) =
      slotWindowInclusion ρ hB (Polynomial.X ^ N : A[X])
        ((Polynomial.X - Polynomial.C (algebraMap R A s)) ^ a) j by
    rw [slotWindowInclusion, slotWindowInclusion, ← Matrix.submatrix_map,
      windowInclusion_map _ (monic_X_pow N) hf, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]] at h

end SatakePackage.LanglandsSatake

end
