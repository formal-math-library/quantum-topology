import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.CubeModules

/-!
# Cubes and the order of their directions

The complex of a cube needs an order of the directions, for the signs of the edges. Another order
gives an isomorphic complex: the isomorphism multiplies a vertex by the sign of the inversions.

## Main definitions and results

* `StatementNotions.WebsterWilliamson.Edge.reindex`: the map of the vertices along a bijection of the
  directions.
* `StatementNotions.WebsterWilliamson.Edge.reindexIso`: the isomorphism of the complexes.
* `StatementNotions.WebsterWilliamson.Edge.nonempty_cubeHomology_reindex_equiv`: the isomorphism of
  the cohomology for cubes of modules.
-/

universe v u

open CategoryTheory Limits

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A] {m m' : ℕ}
  (s : Fin m ≃ Fin m')

/-- The map of the vertices of cubes along a bijection of the directions. -/
def reindex : Finset (Fin m) ⥤ Finset (Fin m') where
  obj T := T.map s.toEmbedding
  map h := homOfLE (Finset.map_subset_map.2 (leOfHom h))

/-- The sign of the inversions of a bijection in a set. -/
def inversionSign (T : Finset (Fin m)) : ℤˣ :=
  ∏ a ∈ T, ∏ b ∈ T, if a < b ∧ s b < s a then -1 else 1

theorem inversionSign_insert {T : Finset (Fin m)} {a : Fin m} (ha : a ∉ T) :
    edgeSign a T * inversionSign s (insert a T) =
      inversionSign s T * edgeSign (s a) ((reindex s).obj T) := by
  have h (b : Fin m) (hb : b ∈ T) : (if b < a then -1 else 1 : ℤ) *
      (((if a < b ∧ s b < s a then -1 else 1 : ℤˣ) * if b < a ∧ s a < s b then -1 else 1 : ℤˣ) :
        ℤ) = if s b < s a then -1 else 1 := by
    have hab : b ≠ a := fun h ↦ ha (h ▸ hb)
    have hs : s b ≠ s a := s.injective.ne hab
    obtain h | h := hab.lt_or_gt <;> obtain h' | h' := hs.lt_or_gt <;>
      simp [h, h', h.not_gt, h'.not_gt]
  have h₁ : edgeSign a T = ∏ b ∈ T, if b < a then -1 else 1 := by
    simp [edgeSign, Finset.prod_ite]
  have h₂ : edgeSign (s a) ((reindex s).obj T) = ∏ b ∈ T, if s b < s a then -1 else 1 := by
    simp [edgeSign, Finset.prod_ite, reindex, Finset.filter_map]
  rw [h₂, ← Finset.prod_congr rfl h, Finset.prod_mul_distrib, ← h₁, inversionSign,
    Finset.prod_insert ha, Finset.prod_insert ha]
  simp_rw [Finset.prod_insert ha]
  rw [Finset.prod_mul_distrib, ← inversionSign]
  push_cast [Finset.prod_mul_distrib]
  rw [if_neg fun h : a < a ∧ _ ↦ h.1.false, Units.val_one]
  ring

variable (G : Finset (Fin m') ⥤ A)

theorem card_reindex {c : ℤ} {T : Finset (Fin m)} (h : (T.card : ℤ) = c) :
    (((reindex s).obj T).card : ℤ) = c := by
  rw [reindex, Finset.card_map, h]

/-- The map of the vertices with `c` elements along a bijection of the directions. -/
def layerEquiv (c : ℤ) : Layer m c ≃ Layer m' c :=
  s.finsetCongr.subtypeEquiv fun T ↦ by simp

/-- The isomorphism of the terms of the complexes. -/
def reindexLayerIso (c : ℤ) :
    (⨁ fun T : Layer m c ↦ (reindex s ⋙ G).obj T.1) ≅ ⨁ fun T : Layer m' c ↦ G.obj T.1 :=
  biproduct.whiskerEquiv (layerEquiv s c) fun T ↦ inversionSign s T.1 • Iso.refl _

theorem toLayer_reindexLayerIso {T S : Finset (Fin m)} (h : T ≤ S) {c : ℤ}
    (hS : (S.card : ℤ) = c) :
    toLayer (reindex s ⋙ G) h hS ≫ (reindexLayerIso s G c).hom =
      (inversionSign s S : ℤ) • toLayer G (leOfHom ((reindex s).map (homOfLE h)))
        (card_reindex s hS) := by
  rw [toLayer, Category.assoc, reindexLayerIso, biproduct.whiskerEquiv_hom, biproduct.ι_desc]
  change G.map _ ≫ ((inversionSign s S)⁻¹ • 𝟙 _) ≫
    biproduct.ι (fun T : Layer m' c ↦ G.obj T.1) ⟨(reindex s).obj S, card_reindex s hS⟩ = _
  rw [Int.units_inv_eq_self, Units.smul_def, Preadditive.zsmul_comp, Category.id_comp,
    Preadditive.comp_zsmul]
  rfl

theorem reindexLayerIso_cubeD {c c' : ℤ} (h : c + 1 = c') :
    (reindexLayerIso s G c).hom ≫ cubeD G c c' =
      cubeD (reindex s ⋙ G) c c' ≫ (reindexLayerIso s G c').hom := by
  refine biproduct.hom_ext' _ _ fun T ↦ ?_
  rw [← toLayer_le_refl, ← Category.assoc, toLayer_reindexLayerIso, Preadditive.zsmul_comp,
    toLayer_cubeD _ _ _ h, ← Category.assoc, toLayer_cubeD _ _ _ h, Preadditive.sum_comp,
    ← s.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ T.1
  · have hs : s a ∈ (reindex s).obj T.1 := Finset.mem_map_of_mem _ ha
    rw [dif_neg (not_not.2 ha), dif_neg (not_not.2 hs), smul_zero, zero_comp]
  · have hs : s a ∉ (reindex s).obj T.1 := fun h ↦ ha ((Finset.mem_map' _).1 h)
    rw [dif_pos ha, dif_pos hs, Preadditive.zsmul_comp, toLayer_reindexLayerIso, smul_smul,
      smul_smul, inversionSign_insert s ha]
    exact congrArg _ (toLayer_congr G (Finset.map_insert _ _ _).symm _ _ _ _)

variable {G} in
theorem map_reindexLayerIso {H : Finset (Fin m') ⥤ A} (α : G ⟶ H) (c : ℤ) :
    biproduct.map (fun T : Layer m c ↦ (Functor.whiskerLeft (reindex s) α).app T.1) ≫
        (reindexLayerIso s H c).hom =
      (reindexLayerIso s G c).hom ≫ biproduct.map fun T : Layer m' c ↦ α.app T.1 := by
  refine biproduct.hom_ext' _ _ fun T ↦ ?_
  rw [← toLayer_le_refl, ← Category.assoc, toLayer_map, Category.assoc, toLayer_reindexLayerIso,
    ← Category.assoc, toLayer_reindexLayerIso, Preadditive.zsmul_comp, toLayer_map,
    Preadditive.comp_zsmul]
  rfl

/-- The complexes of a cube for two orders of its directions are isomorphic. -/
def reindexIso : (Functor.whiskeringLeft _ _ A).obj (reindex s) ⋙ cubeComplex ≅ cubeComplex :=
  NatIso.ofComponents (fun G ↦ HomologicalComplex.Hom.isoOfComponents (reindexLayerIso s G)
    fun _ _ h ↦ reindexLayerIso_cubeD s G h) fun α ↦
      HomologicalComplex.hom_ext _ _ (map_reindexLayerIso s α)

/-- The cohomology of a cube of modules for two orders of its directions. -/
theorem nonempty_cubeHomology_reindex_equiv {K : Type u} [CommRing K]
    (G : Finset (Fin m') ⥤ ModuleCat.{v} K) (c : ℤ) :
    Nonempty (CubeHomology (G := fun T ↦ (reindex s ⋙ G).obj T) (edgeMap (reindex s ⋙ G)) c ≃ₗ[K]
      CubeHomology (G := fun T ↦ G.obj T) (edgeMap G) c) := by
  obtain ⟨e⟩ := nonempty_homology_equiv_cubeHomology (reindex s ⋙ G) c
  obtain ⟨e'⟩ := nonempty_homology_equiv_cubeHomology G c
  exact ⟨e.symm.trans (((HomologicalComplex.homologyFunctor _ _ c).mapIso
    ((reindexIso s).app G)).toLinearEquiv.trans e')⟩

end StatementNotions.WebsterWilliamson.Edge
