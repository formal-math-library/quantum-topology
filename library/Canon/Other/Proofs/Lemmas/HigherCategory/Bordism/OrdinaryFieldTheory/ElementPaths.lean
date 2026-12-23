import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CommonGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ElementFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AlongDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.PathConjugation

/-!
# Paths of elements of the bordisms in one direction

A family of product-ended embeddings over a path, with a moving grid whose first interval lies in
the incoming and whose last in the outgoing product, is a path of edges between the elements of
its ends; its vertices run through the thickenings of the two families of boundary embeddings.
Intervals within the products are joined linearly.

## Main definitions

* `Canon.Bordism.elementEdge`: the path of edges.

## Main results

* `Canon.Bordism.vertexMap_elementFamily_zero`, `Canon.Bordism.vertexMap_elementFamily_one`.
* `Canon.Bordism.IsElementData.combine`: grids inside the products are joined linearly.
-/

open CategoryTheory Simplicial Opposite Set

noncomputable section

namespace Canon.Bordism

/-- The numbers of steps of the simplices at the level `a` of the bordisms in one direction. -/
abbrev stepIndex (a : SimplexCategory) : Fin 1 → ℕ := fun i ↦
  ((MultiSimplicialSpace.directionFunctor (0 : Fin 1) fun _ ↦ ⦋0⦌).obj a i).len

/-- The maps of interval indices given by a map of levels. -/
abbrev stepMap {a b : SimplexCategory} (θ : a ⟶ b) (i : Fin 1) :
    Fin (stepIndex a i + 1) →o Fin (stepIndex b i + 1) :=
  ((MultiSimplicialSpace.directionFunctor (0 : Fin 1) fun _ ↦ ⦋0⦌).map θ i).toOrderHom

variable {d : ℕ} {M N : ClosedManifold d} {W : UnorientedBordism M N} {η : ℝ}

section

variable {b : SimplexCategory} {k k' : Fin 1 → ℕ} {I : IntervalGrid k b.len}
  {e₀ : TopologicalSimplex b.len → M.carrier → ℕ → ℝ}
  {e₁ : TopologicalSimplex b.len → N.carrier → ℕ → ℝ} {c₀ c₁ : TopologicalSimplex b.len → ℝ}
  {ι : TopologicalSimplex b.len → W.carrier → (ℕ → ℝ) × ℝ}

/-- Reindexed to intervals inside the incoming product, an element is a thickening of the incoming
end. -/
theorem elementFamily_reindex_eq_thickening_in (h : IsElementData W I e₀ e₁ c₀ c₁ η ι)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (hI : ∀ s, (I 0).hi (g 0 (Fin.last (k' 0))) s ≤ c₀ s + η) :
    (elementFamily h).reindex some g (𝟙 b) =
      thickeningFamily (I.reindex g (𝟙 b)) h.isEmbeddingFamily_in := by
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  have key : timeParam p ∈ (I.reindex g (𝟙 b)).box →
      ((p.1.1, p.1.2 0) ∈ extendedImage W (e₀ p.2) (e₁ p.2) (c₀ p.2) (c₁ p.2) (ι p.2) ↔
        p.1.1 ∈ range (e₀ p.2)) := fun hp ↦
    (h.isProductEnded p.2).mem_extendedImage_in (((hp 0).2.trans_le (by
      simpa [IntervalGrid.reindex, IntervalFamily.reindex, timeParam] using hI p.2)))
  constructor
  · rintro ⟨hb, γ, -, -, hγ⟩
    simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply] at hγ
    exact ⟨hb, (key hb).1 hγ⟩
  · rintro ⟨hb, hp⟩
    refine ⟨hb, β, rfl, I.mapsTo_box_reindex g (𝟙 b) (x := timeParam p) hb, ?_⟩
    simpa only [TopologicalSimplex.map_id, ContinuousMap.id_apply] using (key hb).2 hp

/-- Reindexed to intervals inside the outgoing product, an element is a thickening of the outgoing
end. -/
theorem elementFamily_reindex_eq_thickening_out (h : IsElementData W I e₀ e₁ c₀ c₁ η ι)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (hI : ∀ s, c₁ s - η ≤ (I 0).lo (g 0 0) s) :
    (elementFamily h).reindex some g (𝟙 b) =
      thickeningFamily (I.reindex g (𝟙 b)) h.isEmbeddingFamily_out := by
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  have key : timeParam p ∈ (I.reindex g (𝟙 b)).box →
      ((p.1.1, p.1.2 0) ∈ extendedImage W (e₀ p.2) (e₁ p.2) (c₀ p.2) (c₁ p.2) (ι p.2) ↔
        p.1.1 ∈ range (e₁ p.2)) := fun hp ↦
    (h.isProductEnded p.2).mem_extendedImage_out (((hI p.2).trans_lt (by
      simpa [IntervalGrid.reindex, IntervalFamily.reindex, timeParam] using (hp 0).1)))
  constructor
  · rintro ⟨hb, γ, -, -, hγ⟩
    simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply] at hγ
    exact ⟨hb, (key hb).1 hγ⟩
  · rintro ⟨hb, hp⟩
    refine ⟨hb, β, rfl, I.mapsTo_box_reindex g (𝟙 b) (x := timeParam p) hb, ?_⟩
    simpa only [TopologicalSimplex.map_id, ContinuousMap.id_apply] using (key hb).2 hp

/-- Data which agree give the same element. -/
theorem elementFamily_congr (h : IsElementData W I e₀ e₁ c₀ c₁ η ι) {I' : IntervalGrid k b.len}
    {e₀' : TopologicalSimplex b.len → M.carrier → ℕ → ℝ}
    {e₁' : TopologicalSimplex b.len → N.carrier → ℕ → ℝ} {c₀' c₁' : TopologicalSimplex b.len → ℝ}
    {η' : ℝ} {ι' : TopologicalSimplex b.len → W.carrier → (ℕ → ℝ) × ℝ}
    (h' : IsElementData W I' e₀' e₁' c₀' c₁' η' ι') (hI : I = I') (he₀ : e₀ = e₀')
    (he₁ : e₁ = e₁') (hc₀ : c₀ = c₀') (hc₁ : c₁ = c₁') (hι : ι = ι') :
    elementFamily h = elementFamily h' := by
  subst hI he₀ he₁ hc₀ hc₁ hι
  exact BordismFamilyOfDim.ext rfl rfl

/-- Two grids inside the products are joined linearly. -/
theorem IsElementData.combine (h : IsElementData W I e₀ e₁ c₀ c₁ η ι)
    (J : IntervalGrid k b.len) (u : C(TopologicalSimplex b.len, unitInterval))
    (hI : ∀ s j, (I 0).hi j s < c₀ s + η ∨ c₁ s - η < (I 0).lo j s)
    (hJ : ∀ s j, ((I 0).hi j s < c₀ s + η → (J 0).hi j s < c₀ s + η) ∧
      (c₁ s - η < (I 0).lo j s → c₁ s - η < (J 0).lo j s)) :
    IsElementData W (I.combine J u) e₀ e₁ c₀ c₁ η ι :=
  IsElementData.of_intervals h.isSimplexFamily h.continuous_start h.continuous_stop h.isProductEnded
    fun s j ↦ by
      have h₀ : (0 : ℝ) ≤ 1 - u s := sub_nonneg.2 (u s).2.2
      rcases hI s j with h' | h'
      · exact Or.inl (convex_Iio (c₀ s + η) h' ((hJ s j).1 h') h₀ (u s).2.1 (sub_add_cancel 1 _))
      · exact Or.inr (convex_Ioi (c₁ s - η) h' ((hJ s j).2 h') h₀ (u s).2.1 (sub_add_cancel 1 _))

end

section

variable {L : SimplexCategory} {I : IntervalGrid (stepIndex ⦋1⦌) L.len}
  {e₀ : TopologicalSimplex L.len → M.carrier → ℕ → ℝ}
  {e₁ : TopologicalSimplex L.len → N.carrier → ℕ → ℝ} {c₀ c₁ : TopologicalSimplex L.len → ℝ}
  {ι : TopologicalSimplex L.len → W.carrier → (ℕ → ℝ) × ℝ}

/-- The source of an element whose first interval lies in the incoming product is the thickening of
the incoming end. -/
theorem vertexMap_elementFamily_zero (h : IsElementData W I e₀ e₁ c₀ c₁ η ι)
    (hI : ∀ s, (I 0).hi 0 s ≤ c₀ s + η) :
    (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ 0).app (op L)
        (elementFamily h) =
      thickeningFamily (I.reindex (stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) (𝟙 L))
        h.isEmbeddingFamily_in :=
  elementFamily_reindex_eq_thickening_in h (stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) hI

/-- The target of an element whose last interval lies in the outgoing product is the thickening of
the outgoing end. -/
theorem vertexMap_elementFamily_one (h : IsElementData W I e₀ e₁ c₀ c₁ η ι)
    (hI : ∀ s, c₁ s - η ≤ (I 0).lo 1 s) :
    (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ 1).app (op L)
        (elementFamily h) =
      thickeningFamily (I.reindex (stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) (𝟙 L))
        h.isEmbeddingFamily_out :=
  elementFamily_reindex_eq_thickening_out h (stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) hI

end

section

variable {I : IntervalGrid (stepIndex ⦋1⦌) 0}
  {e₀ : TopologicalSimplex 0 → M.carrier → ℕ → ℝ} {e₁ : TopologicalSimplex 0 → N.carrier → ℕ → ℝ}
  {c₀ c₁ : TopologicalSimplex 0 → ℝ} {ι : TopologicalSimplex 0 → W.carrier → (ℕ → ℝ) × ℝ}

/-- The source of an element is a thickening of its incoming manifold. -/
theorem isThickening_vertexMap_zero (h : IsElementData W I e₀ e₁ c₀ c₁ η ι)
    (hI : ∀ s, (I 0).hi 0 s ≤ c₀ s + η) :
    IsThickening (d := d) ((((PBordOfDim (d + 1) 1).segalSpaces.obj
        (SegalGamma.mk 1)).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) (elementFamily h)) M
      (e₀ (stdSimplex.vertex 0)) :=
  (vertexMap_elementFamily_zero (L := ⦋0⦌) h hI).symm ▸ isThickening_thickeningFamily _
    h.isEmbeddingFamily_in _ (h.isEmbeddingFamily_in.exists_isSmoothEmbedding _)

/-- The target of an element is a thickening of its outgoing manifold. -/
theorem isThickening_vertexMap_one (h : IsElementData W I e₀ e₁ c₀ c₁ η ι)
    (hI : ∀ s, c₁ s - η ≤ (I 0).lo 1 s) :
    IsThickening (d := d) ((((PBordOfDim (d + 1) 1).segalSpaces.obj
        (SegalGamma.mk 1)).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) (elementFamily h)) N
      (e₁ (stdSimplex.vertex 0)) :=
  (vertexMap_elementFamily_one (L := ⦋0⦌) h hI).symm ▸ isThickening_thickeningFamily _
    h.isEmbeddingFamily_out _ (h.isEmbeddingFamily_out.exists_isSmoothEmbedding _)

end

variable {I : IntervalGrid (stepIndex ⦋1⦌) (SimplexCategory.mk 1).len}
  {e₀ : TopologicalSimplex (SimplexCategory.mk 1).len → M.carrier → ℕ → ℝ}
  {e₁ : TopologicalSimplex (SimplexCategory.mk 1).len → N.carrier → ℕ → ℝ}
  {c₀ c₁ : TopologicalSimplex (SimplexCategory.mk 1).len → ℝ}
  {ι : TopologicalSimplex (SimplexCategory.mk 1).len → W.carrier → (ℕ → ℝ) × ℝ}

/-- A family of elements over a path as a path of edges. -/
def elementEdge (h : IsElementData W I e₀ e₁ c₀ c₁ η ι) :
    SSet.Edge (X := ((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋1⦌)
      (elementFamily (h.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ (1 : Fin 2))))
      (elementFamily (h.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ (0 : Fin 2)))) :=
  SSet.Edge.mk (elementFamily h) (elementFamily_reindex h _ _) (elementFamily_reindex h _ _)

end Canon.Bordism
