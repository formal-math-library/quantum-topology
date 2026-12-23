/-
The simplices of a triangulation as affine maps.
-/
import Canon.Lemmas.Triangulation.PiecewiseLinear
import Canon.Lemmas.Triangulation.ProductTriangulation
import Canon.Triangulation.Simplex

/-!
# The simplices of a triangulation as affine maps

A simplex of a triangulation, as a map of the standard simplex, is the map that is affine in the
coordinates of the triangulation and has the vertices of the simplex in increasing order.

## Main definitions and results

* `TriangulationB.affineMap`: the affine map with given vertices in one simplex.
* `TriangulationB.mem_range_toSingular_iff`: the simplices of a triangulation.
* `TriangulationB.affineMap_prod`, `TriangulationB.affineMap_reindex`: affine maps for the product
  of two triangulations, and for a triangulation with its vertices renumbered.
* `TriangulationB.ofStdSimplex`: a simplex as a triangulated space.
-/

open AbstractSimplicialComplex Function Set

noncomputable section

namespace TriangulationB

section Weights

variable {n m d : ℕ} (v : Fin (d + 1) → Fin (n * m)) (q : stdSimplex ℝ (Fin (d + 1)))

theorem fstWeights_map :
    fstWeights (stdSimplex.map v q) = stdSimplex.map (Fin.divNat ∘ v) q := by
  rw [← stdSimplex.map_comp_apply]
  funext i
  rw [stdSimplex.map_coe _ (stdSimplex.map v q), FunOnFinite.linearMap_apply_apply,
    Finset.sum_filter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [divNat_finProdFinEquiv, fstWeights]

theorem sndWeights_map :
    sndWeights (stdSimplex.map v q) = stdSimplex.map (Fin.modNat ∘ v) q := by
  rw [← stdSimplex.map_comp_apply]
  funext i
  rw [stdSimplex.map_coe _ (stdSimplex.map v q), FunOnFinite.linearMap_apply_apply,
    Finset.sum_filter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
  simp [modNat_finProdFinEquiv, sndWeights]

end Weights

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A space homeomorphic to a simplex, triangulated by this simplex. -/
def ofStdSimplex {n : ℕ} (e : stdSimplex ℝ (Fin n) ≃ₜ X) : TriangulationB X :=
  ofHomeomorph ⊤ ((Homeomorph.setCongr realization_top).trans e)

variable (S : TriangulationB X) (T : TriangulationB Y) {d : ℕ}

/-- The map of the standard simplex that is affine in the coordinates of the triangulation and has
the vertices `v`, which lie in one simplex and may coincide. -/
def affineMap (v : Fin (d + 1) → Fin T.numVertices) (hv : Finset.univ.image v ∈ T.faces)
    (q : stdSimplex ℝ (Fin (d + 1))) : Y :=
  T.toHomeomorph ⟨stdSimplex.map v q, T.complex.map_mem_realization v hv
    (fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)) q⟩

/-- **The simplices of a triangulation** are the affine maps with increasing vertices. -/
theorem mem_range_toSingular_iff {f : stdSimplex ℝ (Fin (d + 1)) → Y} :
    f ∈ range (fun s : T.Simplex d => ⇑s.toSingular) ↔
      ∃ v hv, StrictMono v ∧ f = T.affineMap v hv := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s.vertex, (Finset.image_orderEmbOfFin_univ s.1 s.2.2).symm ▸ s.2.1, s.vertex.strictMono,
      rfl⟩
  · rintro ⟨v, hv, hm, rfl⟩
    have hc : (Finset.univ.image v).card = d + 1 := by
      rw [Finset.card_image_of_injective _ hm.injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨⟨_, hv, hc⟩, funext fun q => congrArg T.toHomeomorph (Subtype.ext ?_)⟩
    exact congrArg (fun v => (stdSimplex.map v q : Fin T.numVertices → ℝ))
      (Finset.orderEmbOfFin_unique hc
        (fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)) hm).symm

theorem affineMap_prod (v : Fin (d + 1) → Fin (S.numVertices * T.numVertices))
    (hv : Finset.univ.image v ∈ S.prodFaces T) (q) :
    (S.prod T).affineMap v hv q =
      (S.affineMap (Fin.divNat ∘ v) (Finset.image_image (f := v) (g := Fin.divNat) ▸ hv.1) q,
        T.affineMap (Fin.modNat ∘ v) (Finset.image_image (f := v) (g := Fin.modNat) ▸ hv.2.1) q) :=
  Prod.ext (congrArg S.toHomeomorph (Subtype.ext (fstWeights_map v q)))
    (congrArg T.toHomeomorph (Subtype.ext (sndWeights_map v q)))

theorem image_comp_mem_faces_reindex (σ : Equiv.Perm (Fin T.numVertices))
    (v : Fin (d + 1) → Fin T.numVertices) :
    Finset.univ.image (σ ∘ v) ∈ (T.reindex σ).faces ↔ Finset.univ.image v ∈ T.faces := by
  show (Finset.univ.image (σ ∘ v)).map σ.symm.toEmbedding ∈ T.faces ↔ _
  rw [Finset.map_eq_image, Finset.image_image]
  simp [← comp_assoc]

theorem affineMap_reindex (σ : Equiv.Perm (Fin T.numVertices)) (v : Fin (d + 1) → Fin T.numVertices)
    (hv : Finset.univ.image v ∈ T.faces) (q) :
    (T.reindex σ).affineMap (σ ∘ v) ((T.image_comp_mem_faces_reindex σ v).2 hv) q =
      T.affineMap v hv q := by
  refine congrArg T.toHomeomorph (Subtype.ext (funext fun i => ?_))
  show (stdSimplex.map (σ ∘ v) q : Fin T.numVertices → ℝ) (σ i) =
    (stdSimplex.map v q : Fin T.numVertices → ℝ) i
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]

/-- **The simplices of a product with renumbered vertices.** -/
theorem mem_range_toSingular_prod_reindex_iff (σ : Equiv.Perm (Fin (S.prod T).numVertices))
    {f : stdSimplex ℝ (Fin (d + 1)) → X × Y} :
    f ∈ range (fun s : ((S.prod T).reindex σ).Simplex d => ⇑s.toSingular) ↔
      ∃ (v : Fin (d + 1) → Fin (S.numVertices * T.numVertices)) (h₁ : _) (h₂ : _),
        (Finset.univ.image v ∈ S.prodFaces T ∧ StrictMono (σ ∘ v)) ∧
          f = fun q => (S.affineMap (Fin.divNat ∘ v) h₁ q, T.affineMap (Fin.modNat ∘ v) h₂ q) := by
  rw [mem_range_toSingular_iff]
  constructor
  · rintro ⟨v, hv, hm, rfl⟩
    obtain ⟨w, rfl⟩ : ∃ w, σ ∘ w = v := ⟨σ.symm ∘ v, funext fun i => σ.apply_symm_apply _⟩
    have hw := (image_comp_mem_faces_reindex _ σ w).1 hv
    exact ⟨w, _, _, ⟨hw, hm⟩, funext fun q =>
      (affineMap_reindex _ σ w hw q).trans (affineMap_prod S T w hw q)⟩
  · rintro ⟨w, h₁, h₂, ⟨hw, hm⟩, rfl⟩
    exact ⟨σ ∘ w, (image_comp_mem_faces_reindex _ σ w).2 hw, hm, funext fun q =>
      ((affineMap_reindex _ σ w hw q).trans (affineMap_prod S T w hw q)).symm⟩

end TriangulationB
