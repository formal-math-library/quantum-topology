import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.InclusionGraph

/-!
# The family of twisted products where its polynomials are powers of `t`

At a rational point of the parameter where `f = tᵃ` and `h = tᴺ` the projection of graphs is that
to lattices, the inclusion of windows is the composite of the inclusions of ambients, and the maps
`q`, `e` and `(q, act, s)` are those of the convolution.

## Main results

* `LanglandsSatake.rationalSlice_familyInclusion_X_pow`.
* `LanglandsSatake.rationalSlice_familyQ`, `LanglandsSatake.rationalSlice_familyInclusionProd`,
  `LanglandsSatake.rationalSlice_familyPair`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian Polynomial

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {R : Type u} [CommRing R] [Algebra k R] {N a B : ℕ} (φ : R →ₐ[k] k)

/-- The slice of the projection that keeps the parameter. -/
theorem rationalSlice_lift_fst (X Z : Over (Spec (CommRingCat.of k))) :
    rationalSlice φ (X ⨯ Z) ≫ prod.lift (prod.fst ≫ prod.fst) prod.snd =
      prod.fst ≫ rationalSlice φ X := by
  refine Limits.prod.hom_ext ?_ ?_
  · simp only [rationalSlice, Category.assoc, prod.lift_fst, prod.lift_fst_assoc,
      Category.comp_id, Category.id_comp]
  · simp only [rationalSlice, Category.assoc, prod.lift_snd]
    rw [← Category.assoc (prod.fst : X ⨯ Z ⟶ X), comp_toBaseOver]

/-- A slice of a map with a further factor inserted. -/
theorem rationalSlice_insertFactor {X Y Z : Over (Spec (CommRingCat.of k))}
    {e : X ⨯ baseOver k R ⟶ Y ⨯ baseOver k R} {e₀ : X ⟶ Y}
    (he : rationalSlice φ X ≫ e = e₀ ≫ rationalSlice φ Y) :
    rationalSlice φ _ ≫ insertFactor Z e = prod.map e₀ (𝟙 Z) ≫ rationalSlice φ _ := by
  refine Limits.prod.hom_ext (Limits.prod.hom_ext ?_ ?_) ?_
  · simp only [Category.assoc, insertFactor, prod.lift_fst]
    rw [reassoc_of% rationalSlice_lift_fst φ, reassoc_of% he]
    simp only [rationalSlice, prod.lift_fst, prod.lift_fst_assoc, Category.comp_id,
      Category.id_comp, prod.map_fst]
  · simp only [Category.assoc, insertFactor, prod.lift_fst_assoc, prod.lift_snd, rationalSlice,
      Category.id_comp, Category.comp_id, prod.map_snd]
  · simp only [Category.assoc, insertFactor, prod.lift_snd, rationalSlice]
    rw [← Category.assoc (prod.map e₀ (𝟙 Z)), comp_toBaseOver]

/-- Where `h = tᴺ` and `f = tᵃ` the inclusion is the composite of those of ambients. -/
theorem rationalSlice_familyInclusion_X_pow {h f : R[X]} (hh : h.Monic) (hhN : h.natDegree = N)
    (hf : f.Monic) (hfa : f.natDegree = a) (eh : h.map φ.toRingHom = X ^ N)
    (ef : f.map φ.toRingHom = X ^ a) :
    rationalSlice φ _ ≫ familyInclusion ρ rfl h f hh hhN hf hfa =
      windowLevelHom ρ N a ≫ rationalSlice φ _ := by
  rw [rationalSlice_familyInclusion ρ φ rfl hh hhN hf hfa (monic_X_pow N) (natDegree_X_pow N)
    (monic_X_pow a) (natDegree_X_pow a) eh ef]
  refine congrArg (· ≫ rationalSlice φ _) (latticeAmbient_hom_ext ρ fun j => ?_)
  rw [windowLevelHom_proj, constantAct, Category.assoc, graphAct_proj, prod.lift_map_assoc,
    prod.comp_lift_assoc, Category.comp_id, Category.id_comp, Category.assoc, familyGraph_proj,
    ← Category.assoc (latticeProj ρ N j), comp_toBaseOver]

/-- Where `f = tᵃ` the map `q` is the projection of graphs beside the identity. -/
theorem rationalSlice_familyQ {f : R[X]} (hf : f.Monic) (hfa : f.natDegree = a)
    (ef : f.map φ.toRingHom = X ^ a) :
    rationalSlice φ _ ≫ familyQ ρ B f hf hfa =
      prod.map (graphLattice ρ a B) (𝟙 _) ≫ rationalSlice φ _ :=
  square_of_maps_heq (rationalSlice_insertFactor φ (Z := ρ.latticeAmbient a k)
    (rationalSlice_familyLattice_X_pow (B := B) ρ φ hf hfa ef)) rfl rfl rfl rfl HEq.rfl HEq.rfl
    HEq.rfl HEq.rfl

/-- Where `h = tᴺ` and `f = tᵃ` the map `e` is the inclusion of ambients beside the identity. -/
theorem rationalSlice_familyInclusionProd {h f : R[X]} (hh : h.Monic) (hhN : h.natDegree = N)
    (hf : f.Monic) (hfa : f.natDegree = a) (eh : h.map φ.toRingHom = X ^ N)
    (ef : f.map φ.toRingHom = X ^ a) :
    rationalSlice φ _ ≫ familyInclusionProd ρ rfl h f hh hhN hf hfa =
      prod.map (windowLevelHom ρ N a) (𝟙 _) ≫ rationalSlice φ _ :=
  square_of_maps_heq (rationalSlice_insertFactor φ (Z := ρ.latticeAmbient a k)
    (rationalSlice_familyInclusion_X_pow ρ φ hh hhN hf hfa eh ef)) rfl rfl rfl rfl HEq.rfl HEq.rfl
    HEq.rfl HEq.rfl

/-- Where `f = tᵃ` the map to pairs is that of graphs. -/
theorem rationalSlice_familyPair {f : R[X]} (hf : f.Monic) (hfa : f.natDegree = a)
    (ef : f.map φ.toRingHom = X ^ a) :
    rationalSlice φ _ ≫ familyPair ρ B f hf hfa = graphPair ρ a B ≫ rationalSlice φ _ := by
  have h₁ : familyPair ρ B f hf hfa ≫ prod.fst ≫ prod.fst =
      prod.lift (prod.fst ≫ prod.fst) prod.snd ≫ familyLattice ρ B f hf hfa ≫ prod.fst :=
    (prod.lift_fst_assoc _ _ _).trans (prod.lift_fst _ _)
  have h₂ : familyPair ρ B f hf hfa ≫ prod.fst ≫ prod.snd = prod.fst ≫ graphAct ρ a B :=
    (prod.lift_fst_assoc _ _ _).trans (prod.lift_snd _ _)
  refine rationalSlice_comp_eq_of_fst (prod.lift_snd _ _) (Limits.prod.hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, h₁, reassoc_of% rationalSlice_lift_fst φ,
      reassoc_of% rationalSlice_familyLattice_X_pow ρ φ hf hfa ef, rationalSlice_comp_fst,
      Category.comp_id]
    exact (prod.lift_fst _ _).symm
  · rw [Category.assoc, Category.assoc, h₂, rationalSlice_comp_fst_assoc]
    exact (prod.lift_snd _ _).symm

end SatakePackage.LanglandsSatake

end
