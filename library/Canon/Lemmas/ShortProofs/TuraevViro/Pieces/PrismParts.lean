/-
The prism over a part of a triangulation inside the prism over the whole.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.PrismCylinder
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumComplex

/-!
# Prisms over parts

When a triangulation is embedded in another on the vertices by an injective map, the prism over it
is embedded in the prism over the other, the point of the cylinder with given height and given
point below to the one with the same height and the image below.

## Main definitions

* `ShortProofs.TuraevViro.prismVertex`: the map of the vertices of the prisms.

## Main results

* `ShortProofs.TuraevViro.prismCylinder_map`: the points.
-/

open scoped Manifold ContDiff
open Set Function TriangulationB DefectTQFT

noncomputable section

namespace ShortProofs.TuraevViro

variable {n N : ℕ}

/-- A map of vertices on both layers. -/
def prismVertex (f : Fin n → Fin N) : Fin (n + n) → Fin (N + N) :=
  Fin.addCases (fun v => Fin.castAdd N (f v)) fun v => Fin.natAdd N (f v)

/-- The lower layer. -/
theorem prismVertex_castAdd (f : Fin n → Fin N) (v : Fin n) :
    prismVertex f (Fin.castAdd n v) = Fin.castAdd N (f v) :=
  Fin.addCases_left v

/-- The upper layer. -/
theorem prismVertex_natAdd (f : Fin n → Fin N) (v : Fin n) :
    prismVertex f (Fin.natAdd n v) = Fin.natAdd N (f v) :=
  Fin.addCases_right v

/-- An injective map is injective on both layers. -/
theorem prismVertex_injective {f : Fin n → Fin N} (hf : Injective f) :
    Injective (prismVertex f) := by
  intro a b h
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    simp only [prismVertex_castAdd, prismVertex_natAdd] at h
  · exact congrArg _ (hf (Fin.castAdd_injective _ _ h))
  · exact absurd (congrArg Fin.val h) (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
  · exact absurd (congrArg Fin.val h) (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
  · exact congrArg _ (hf (Fin.natAdd_injective _ _ h))

/-- The layers added of a mapped point are those of the point, mapped. -/
theorem prismBase_map {f : Fin n → Fin N} (hf : Injective f) (q : stdSimplex ℝ (Fin (n + n)))
    (x : stdSimplex ℝ (Fin n)) (hx : (x : Fin n → ℝ) = prismBase q) :
    prismBase (stdSimplex.map (prismVertex f) q : Fin (N + N) → ℝ) =
      (stdSimplex.map f x : Fin N → ℝ) := by
  funext w
  by_cases hw : w ∈ range f
  · obtain ⟨v, rfl⟩ := hw
    have h₀ := map_coordinate (prismVertex_injective hf) q (Fin.castAdd n v)
    have h₁ := map_coordinate (prismVertex_injective hf) q (Fin.natAdd n v)
    rw [prismVertex_castAdd] at h₀
    rw [prismVertex_natAdd] at h₁
    rw [map_coordinate hf x v, hx]
    exact congrArg₂ (· + ·) h₀ h₁
  · rw [map_coordinate_eq_zero x hw]
    have hne : ∀ z, prismProj N z = w → z ∉ range (prismVertex f) := fun z hz ⟨v, hv⟩ => by
      subst hv
      induction v using Fin.addCases with
      | left v => exact hw ⟨v, by rw [prismVertex_castAdd, prismProj_castAdd] at hz; exact hz⟩
      | right v => exact hw ⟨v, by rw [prismVertex_natAdd, prismProj_natAdd] at hz; exact hz⟩
    show _ + _ = (0 : ℝ)
    rw [map_coordinate_eq_zero q (hne _ (prismProj_castAdd N w)),
      map_coordinate_eq_zero q (hne _ (prismProj_natAdd N w)), add_zero]

/-- The height of a mapped point is that of the point. -/
theorem prismHeight_map {f : Fin n → Fin N} (hf : Injective f) (q : stdSimplex ℝ (Fin (n + n))) :
    prismHeight (stdSimplex.map (prismVertex f) q : Fin (N + N) → ℝ) = prismHeight (n := n) q := by
  classical
  show ∑ i, (stdSimplex.map (prismVertex f) q : Fin (N + N) → ℝ) (Fin.natAdd N i) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun i _ hi => ?_,
    Finset.sum_image fun a _ b _ h => hf h]
  · exact Finset.sum_congr rfl fun v _ => by
      rw [← prismVertex_natAdd f v, map_coordinate (prismVertex_injective hf)]
  · refine map_coordinate_eq_zero q ?_
    rintro ⟨v, hv⟩
    induction v using Fin.addCases with
    | left v =>
      rw [prismVertex_castAdd] at hv
      exact absurd (congrArg Fin.val hv) (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
    | right v =>
      rw [prismVertex_natAdd] at hv
      exact hi (Finset.mem_image.2 ⟨v, Finset.mem_univ _, Fin.natAdd_injective _ _ hv⟩)

variable {m : ℕ} {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y']

/-- **The points of the prism over a part**: the same height over the image below. -/
theorem prismCylinder_map {T : TriangulationB Y} {S : TriangulationB Y'}
    {f : Fin T.numVertices → Fin S.numVertices} (hf : Injective f) {Φ : Y → Y'}
    (hpoint : ∀ (x : stdSimplex ℝ (Fin T.numVertices))
      (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization)
      (hy : (stdSimplex.map f x : Fin S.numVertices → ℝ) ∈ S.complex.stdRealization),
      S.toHomeomorph ⟨_, hy⟩ = Φ (T.toHomeomorph ⟨_, hx⟩))
    (q : stdSimplex ℝ (Fin (T.numVertices + T.numVertices)))
    (hq : (q : Fin (T.numVertices + T.numVertices) → ℝ) ∈ T.prismComplex.stdRealization)
    (hq' : (stdSimplex.map (prismVertex f) q : Fin (S.numVertices + S.numVertices) → ℝ) ∈
      S.prismComplex.stdRealization) :
    (prismCylinder (m := m) S).toHomeomorph ⟨_, hq'⟩ =
      toPrismSpace m Y' (((toPrismSpace m Y).symm
          ((prismCylinder (m := m) T).toHomeomorph ⟨_, hq⟩)).1,
        Φ ((toPrismSpace m Y).symm ((prismCylinder (m := m) T).toHomeomorph ⟨_, hq⟩)).2) := by
  show toPrismSpace m Y' ((S.prismMap ⟨_, hq'⟩).2, S.toHomeomorph (S.prismMap ⟨_, hq'⟩).1) =
    toPrismSpace m Y' (((toPrismSpace m Y).symm (toPrismSpace m Y
        ((T.prismMap ⟨_, hq⟩).2, T.toHomeomorph (T.prismMap ⟨_, hq⟩).1))).1,
      Φ ((toPrismSpace m Y).symm (toPrismSpace m Y
        ((T.prismMap ⟨_, hq⟩).2, T.toHomeomorph (T.prismMap ⟨_, hq⟩).1))).2)
  rw [Homeomorph.symm_apply_apply]
  refine congrArg (toPrismSpace m Y') (Prod.ext (Subtype.ext ?_) ?_)
  · exact prismHeight_map hf q
  · let x : stdSimplex ℝ (Fin T.numVertices) := ⟨_,
      T.complex.realization_subset_stdSimplex (T.prismMap ⟨_, hq⟩).1.2⟩
    have hb := prismBase_map hf q x rfl
    have hy : (stdSimplex.map f x : Fin S.numVertices → ℝ) ∈ S.complex.stdRealization :=
      hb ▸ (S.prismMap ⟨_, hq'⟩).1.2
    exact (congrArg S.toHomeomorph (Subtype.ext hb : (S.prismMap ⟨_, hq'⟩).1 = ⟨_, hy⟩)).trans
      (hpoint x (T.prismMap ⟨_, hq⟩).1.2 hy)

end ShortProofs.TuraevViro
