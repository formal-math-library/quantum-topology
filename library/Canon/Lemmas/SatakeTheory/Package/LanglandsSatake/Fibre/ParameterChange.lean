import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyMaps

/-!
# Changing the parameter of the family

A map of algebras `φ : R → R'` changes the parameter of a product with `Spec R`.  The maps of the
family of twisted products of monic `f` and `h` over `R` become those of their images over `R'`.

## Main definitions

* `LanglandsSatake.parameterChange`: `(x, s') ↦ (x, φ(s'))`.

## Main results

* `LanglandsSatake.parameterChange_familyLattice`,
  `LanglandsSatake.parameterChange_familyInclusion`.
* `LanglandsSatake.parameterChange_familyQ`, `LanglandsSatake.parameterChange_familyInclusionProd`,
  `LanglandsSatake.parameterChange_familyPair`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian Polynomial

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

/-- Composites of equal maps are equal. -/
theorem comp_heq_comp {C : Type*} [Category C] {U U' V V' W W' : C} (hU : U = U') (hV : V = V')
    (hW : W = W') {f : U ⟶ V} {f' : U' ⟶ V'} (hf : HEq f f') {g : V ⟶ W} {g' : V' ⟶ W'}
    (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst hU hV hW
  cases hf
  cases hg
  rfl

/-- A commutative square of maps equal to those of another one commutes. -/
theorem square_of_heq {C : Type*} [Category C] {U U' V V' T T' W W' : C} {f : U ⟶ V} {g : V ⟶ W}
    {p : U ⟶ T} {q : T ⟶ W} (h : f ≫ g = p ≫ q) {f' : U' ⟶ V'} {g' : V' ⟶ W'} {p' : U' ⟶ T'}
    {q' : T' ⟶ W'} (hU : U = U') (hV : V = V') (hT : T = T') (hW : W = W') (hf : HEq f f')
    (hg : HEq g g') (hp : HEq p p') (hq : HEq q q') : f' ≫ g' = p' ≫ q' := by
  subst hU hV hT hW
  cases hf
  cases hg
  cases hp
  cases hq
  exact h

/-- A commutative triangle of maps equal to those of another one commutes. -/
theorem triangle_of_heq {C : Type*} [Category C] {U U' V V' W W' : C} {f : U ⟶ V} {g : V ⟶ W}
    {p : U ⟶ W} (h : f ≫ g = p) {f' : U' ⟶ V'} {g' : V' ⟶ W'} {p' : U' ⟶ W'} (hU : U = U')
    (hV : V = V') (hW : W = W') (hf : HEq f f') (hg : HEq g g') (hp : HEq p p') : f' ≫ g' = p' := by
  subst hU hV hW
  cases hf
  cases hg
  cases hp
  exact h

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R')
  {N a B : ℕ}

/-- The change of the parameter of a product. -/
def parameterChange (X : Over (Spec (CommRingCat.of k))) :
    X ⨯ baseOver k R' ⟶ X ⨯ baseOver k R :=
  prod.map (𝟙 X) (baseMap k φ)

/-- The change of the parameter keeps the other factor. -/
@[reassoc]
theorem parameterChange_fst (X : Over (Spec (CommRingCat.of k))) :
    parameterChange φ X ≫ prod.fst = prod.fst := by
  rw [parameterChange, prod.map_fst, Category.comp_id]

/-- The change of the parameter on the parameter. -/
@[reassoc]
theorem parameterChange_snd (X : Over (Spec (CommRingCat.of k))) :
    parameterChange φ X ≫ prod.snd = prod.snd ≫ baseMap k φ := by
  rw [parameterChange, prod.map_snd]

/-- The slice at a rational point is one of the changed parameters. -/
theorem rationalSlice_comp_parameterChange (ψ : R' →ₐ[k] k) (X : Over (Spec (CommRingCat.of k))) :
    rationalSlice ψ X ≫ parameterChange φ X = rationalSlice (ψ.comp φ) X := by
  have h : baseMap k ψ ≫ baseMap k φ = baseMap k (ψ.comp φ) :=
    Over.OverMorphism.ext (Spec.map_comp _ _).symm
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, parameterChange_fst, rationalSlice, rationalSlice, prod.lift_fst,
      prod.lift_fst]
  · rw [Category.assoc, parameterChange_snd, rationalSlice, rationalSlice, prod.lift_snd,
      prod.lift_snd_assoc, Category.assoc, h]

/-- The change of the parameter is natural in the other factor. -/
theorem prod_map_parameterChange {X Y : Over (Spec (CommRingCat.of k))} (g : X ⟶ Y) :
    prod.map g (𝟙 _) ≫ parameterChange φ Y = parameterChange φ X ≫ prod.map g (𝟙 _) := by
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, parameterChange_fst, prod.map_fst, prod.map_fst,
      parameterChange_fst_assoc]
  · rw [Category.assoc, Category.assoc, parameterChange_snd, prod.map_snd, prod.map_snd_assoc,
      Category.comp_id, Category.id_comp, parameterChange_snd]

/-- The lattice moved by a family of graphs. -/
@[reassoc]
theorem familyActHom_fst {A : ℕ} {r : Fin ρ.count → Type} [∀ j, Fintype (r j)]
    [∀ j, DecidableEq (r j)] (G : ∀ j, Matrix (ρ.Slots j A ⊕ r j) (ρ.Slots j B) R)
    (hG : ∀ j, ∃ D : Matrix (ρ.Slots j B) (ρ.Slots j A ⊕ r j) R, G j * D = 1) :
    familyActHom ρ G hG ≫ prod.fst =
      prod.lift (prod.snd ≫ familyGraph ρ G hG) prod.fst ≫ graphAct ρ A B := by
  rw [familyActHom, prod.lift_fst]

/-- Families of graphs commute with a change of the parameter. -/
theorem parameterChange_familyActHom {A : ℕ} {r : Fin ρ.count → Type} [∀ j, Fintype (r j)]
    [∀ j, DecidableEq (r j)] (G : ∀ j, Matrix (ρ.Slots j A ⊕ r j) (ρ.Slots j B) R)
    (hG : ∀ j, ∃ D : Matrix (ρ.Slots j B) (ρ.Slots j A ⊕ r j) R, G j * D = 1)
    (G' : ∀ j, Matrix (ρ.Slots j A ⊕ r j) (ρ.Slots j B) R')
    (hG' : ∀ j, ∃ D : Matrix (ρ.Slots j B) (ρ.Slots j A ⊕ r j) R', G' j * D = 1)
    (h : ∀ j, (G j).map φ = G' j) :
    parameterChange φ _ ≫ familyActHom ρ G hG =
      familyActHom ρ G' hG' ≫ parameterChange φ _ := by
  have hg : baseMap k φ ≫ familyGraph ρ G hG = familyGraph ρ G' hG' :=
    graphAmbient_hom_ext ρ fun j => by
      rw [Category.assoc, familyGraph_proj, familyGraph_proj]
      exact baseMap_matrixGraphHom φ _ _ _ _ (h j)
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, familyActHom_fst, parameterChange_fst, familyActHom_fst,
      prod.comp_lift_assoc, parameterChange_snd_assoc, parameterChange_fst, hg]
  · rw [Category.assoc, Category.assoc, familyActHom_snd, parameterChange_snd, parameterChange_snd,
      ← Category.assoc, familyActHom_snd]

/-- The lattice of a graph and the origin of the family. -/
theorem familyLattice_fst (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    familyLattice ρ B f hf hfa ≫ prod.fst =
      prod.lift prod.fst (prod.snd ≫ familyOrigin ρ f hf hfa) ≫ graphAct ρ a B := by
  rw [familyLattice, prod.lift_fst]

/-- The parameter is kept. -/
theorem familyLattice_snd (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    familyLattice ρ B f hf hfa ≫ prod.snd = prod.snd := by
  rw [familyLattice, prod.lift_snd]

/-- The projections of graphs to lattices commute with a change of the parameter. -/
theorem parameterChange_familyLattice {f : R[X]} (hf : f.Monic) (hfa : f.natDegree = a)
    {f' : R'[X]} (hf' : f'.Monic) (hfa' : f'.natDegree = a) (h : f.map φ.toRingHom = f') :
    parameterChange φ _ ≫ familyLattice ρ B f hf hfa =
      familyLattice ρ B f' hf' hfa' ≫ parameterChange φ _ := by
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, familyLattice_fst, parameterChange_fst, familyLattice_fst,
      prod.comp_lift_assoc, parameterChange_snd_assoc, parameterChange_fst,
      baseMap_familyOrigin ρ φ hf hfa hf' hfa' h]
  · rw [Category.assoc, Category.assoc, familyLattice_snd, parameterChange_snd, parameterChange_snd,
      ← Category.assoc, familyLattice_snd]

omit [Algebra k R] [Algebra k R'] in
/-- The rows of the inclusion of windows commute with a change of rings. -/
theorem slotWindowInclusion_map (ψ : R →+* R') (hB : N + a = B) {h f : R[X]} (hh : h.Monic)
    (hf : f.Monic) (j : Fin ρ.count) :
    (slotWindowInclusion ρ hB h f j).map ψ =
      slotWindowInclusion ρ hB (h.map ψ) (f.map ψ) j := by
  rw [slotWindowInclusion, slotWindowInclusion, ← windowInclusion_map ψ hh hf,
    Matrix.submatrix_map]

/-- The inclusions of windows commute with a change of the parameter. -/
theorem parameterChange_familyInclusion (hB : N + a = B) {h f : R[X]} (hh : h.Monic)
    (hhN : h.natDegree = N) (hf : f.Monic) (hfa : f.natDegree = a) {h' f' : R'[X]}
    (hh' : h'.Monic) (hhN' : h'.natDegree = N) (hf' : f'.Monic) (hfa' : f'.natDegree = a)
    (eh : h.map φ.toRingHom = h') (ef : f.map φ.toRingHom = f') :
    parameterChange φ _ ≫ familyInclusion ρ hB h f hh hhN hf hfa =
      familyInclusion ρ hB h' f' hh' hhN' hf' hfa' ≫ parameterChange φ _ := by
  rw [familyInclusion, familyInclusion]
  exact parameterChange_familyActHom ρ φ _ _ _ _ fun j => by
    subst eh ef
    exact slotWindowInclusion_map ρ φ.toRingHom hB hh hf j

/-- The projection that keeps the parameter commutes with a change of it. -/
theorem parameterChange_lift_fst (X Z : Over (Spec (CommRingCat.of k))) :
    parameterChange φ (X ⨯ Z) ≫ prod.lift (prod.fst ≫ prod.fst) prod.snd =
      prod.lift (prod.fst ≫ prod.fst) prod.snd ≫ parameterChange φ X := by
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, prod.lift_fst, parameterChange_fst, prod.lift_fst,
      parameterChange_fst_assoc]
  · rw [Category.assoc, Category.assoc, prod.lift_snd, parameterChange_snd, parameterChange_snd,
      prod.lift_snd_assoc]

/-- The factors of a map with a further factor inserted. -/
theorem insertFactor_fst {X Y Z : Over (Spec (CommRingCat.of k))}
    (e : X ⨯ baseOver k R ⟶ Y ⨯ baseOver k R) :
    insertFactor Z e ≫ prod.fst =
      prod.lift (prod.lift (prod.fst ≫ prod.fst) prod.snd ≫ e ≫ prod.fst)
        (prod.fst ≫ prod.snd) := by
  rw [insertFactor, prod.lift_fst]

/-- The parameter is kept. -/
theorem insertFactor_snd {X Y Z : Over (Spec (CommRingCat.of k))}
    (e : X ⨯ baseOver k R ⟶ Y ⨯ baseOver k R) : insertFactor Z e ≫ prod.snd = prod.snd := by
  rw [insertFactor, prod.lift_snd]

/-- A map with a further factor inserted commutes with a change of the parameter. -/
theorem parameterChange_insertFactor {X Y Z : Over (Spec (CommRingCat.of k))}
    {e : X ⨯ baseOver k R ⟶ Y ⨯ baseOver k R} {e' : X ⨯ baseOver k R' ⟶ Y ⨯ baseOver k R'}
    (he : parameterChange φ X ≫ e = e' ≫ parameterChange φ Y) :
    parameterChange φ (X ⨯ Z) ≫ insertFactor Z e =
      insertFactor Z e' ≫ parameterChange φ (Y ⨯ Z) := by
  have h : parameterChange φ (X ⨯ Z) ≫ prod.lift (prod.fst ≫ prod.fst) prod.snd ≫ e ≫ prod.fst =
      prod.lift (prod.fst ≫ prod.fst) prod.snd ≫ e' ≫ prod.fst := by
    rw [reassoc_of% parameterChange_lift_fst φ, reassoc_of% he, parameterChange_fst]
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, insertFactor_fst, parameterChange_fst, insertFactor_fst,
      prod.comp_lift, h, parameterChange_fst_assoc]
  · rw [Category.assoc, Category.assoc, insertFactor_snd, parameterChange_snd, parameterChange_snd,
      ← Category.assoc, insertFactor_snd]

/-- The map `q` commutes with a change of the parameter. -/
theorem parameterChange_familyQ {f : R[X]} (hf : f.Monic) (hfa : f.natDegree = a) {f' : R'[X]}
    (hf' : f'.Monic) (hfa' : f'.natDegree = a) (h : f.map φ.toRingHom = f') :
    parameterChange φ _ ≫ familyQ ρ B f hf hfa =
      familyQ ρ B f' hf' hfa' ≫ parameterChange φ _ := by
  rw [familyQ, familyQ]
  exact parameterChange_insertFactor φ (parameterChange_familyLattice ρ φ hf hfa hf' hfa' h)

/-- The map `e` commutes with a change of the parameter. -/
theorem parameterChange_familyInclusionProd (hB : N + a = B) {h f : R[X]} (hh : h.Monic)
    (hhN : h.natDegree = N) (hf : f.Monic) (hfa : f.natDegree = a) {h' f' : R'[X]}
    (hh' : h'.Monic) (hhN' : h'.natDegree = N) (hf' : f'.Monic) (hfa' : f'.natDegree = a)
    (eh : h.map φ.toRingHom = h') (ef : f.map φ.toRingHom = f') :
    parameterChange φ _ ≫ familyInclusionProd ρ hB h f hh hhN hf hfa =
      familyInclusionProd ρ hB h' f' hh' hhN' hf' hfa' ≫ parameterChange φ _ := by
  rw [familyInclusionProd, familyInclusionProd]
  exact parameterChange_insertFactor φ
    (parameterChange_familyInclusion ρ φ hB hh hhN hf hfa hh' hhN' hf' hfa' eh ef)

/-- The two lattices of the map to pairs. -/
theorem familyPair_fst (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    familyPair ρ B f hf hfa ≫ prod.fst =
      prod.lift (prod.lift (prod.fst ≫ prod.fst) prod.snd ≫ familyLattice ρ B f hf hfa ≫ prod.fst)
        (prod.fst ≫ graphAct ρ a B) := by
  rw [familyPair, prod.lift_fst]

/-- The parameter is kept. -/
theorem familyPair_snd (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    familyPair ρ B f hf hfa ≫ prod.snd = prod.snd := by
  rw [familyPair, prod.lift_snd]

/-- The map to pairs commutes with a change of the parameter. -/
theorem parameterChange_familyPair {f : R[X]} (hf : f.Monic) (hfa : f.natDegree = a) {f' : R'[X]}
    (hf' : f'.Monic) (hfa' : f'.natDegree = a) (h : f.map φ.toRingHom = f') :
    parameterChange φ _ ≫ familyPair ρ B f hf hfa =
      familyPair ρ B f' hf' hfa' ≫ parameterChange φ _ := by
  have e : parameterChange φ (graphAmbient ρ a B ⨯ ρ.latticeAmbient a k) ≫
      prod.lift (prod.fst ≫ prod.fst) prod.snd ≫
      familyLattice ρ B f hf hfa ≫ prod.fst = prod.lift (prod.fst ≫ prod.fst) prod.snd ≫
        familyLattice ρ B f' hf' hfa' ≫ (prod.fst : ρ.latticeAmbient B k ⨯ _ ⟶ _) := by
    rw [reassoc_of% parameterChange_lift_fst φ,
      reassoc_of% parameterChange_familyLattice ρ φ hf hfa hf' hfa' h, parameterChange_fst]
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, familyPair_fst, parameterChange_fst, familyPair_fst,
      prod.comp_lift, e, parameterChange_fst_assoc]
  · rw [Category.assoc, Category.assoc, familyPair_snd, parameterChange_snd, parameterChange_snd,
      ← Category.assoc, familyPair_snd]

end SatakePackage.LanglandsSatake

end
