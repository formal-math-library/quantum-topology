import Canon.Other.Proofs.HigherCategory.SimplicialSpace.TopologicalSimplex
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.PointSimplices

/-!
# Tuples of points of topological simplices

Affine maps of topological simplices are given by the images of the vertices; the faces of a
simplex are the points whose coordinates vanish outside the face.
-/

open CategoryTheory Simplicial Opposite Set

universe u

namespace Canon.TopologicalSimplex

variable {a b m n : ℕ}

/-- The affine map of simplices with the given images of the vertices. -/
noncomputable def affinePoint (x : Fin (m + 1) → TopologicalSimplex n) (z : TopologicalSimplex m) :
    TopologicalSimplex n :=
  ⟨∑ k, z.1 k • (x k).1,
    (convex_stdSimplex ℝ _).sum_mem (fun k _ ↦ z.2.1 k) z.2.2 fun k _ ↦ (x k).2⟩

theorem affinePoint_apply (x : Fin (m + 1) → TopologicalSimplex n) (z : TopologicalSimplex m)
    (j : Fin (n + 1)) : (affinePoint x z).1 j = ∑ k, z.1 k * (x k).1 j := by
  simp [affinePoint]

@[simp] theorem affinePoint_vertex (x : Fin (m + 1) → TopologicalSimplex n) (k : Fin (m + 1)) :
    affinePoint x (stdSimplex.vertex k) = x k :=
  Subtype.ext (funext fun j ↦ by simp [affinePoint_apply, Pi.single_apply])

@[simp] theorem affinePoint_vertices (z : TopologicalSimplex n) :
    affinePoint stdSimplex.vertex z = z :=
  Subtype.ext (funext fun j ↦ by simp [affinePoint_apply, Pi.single_apply])

theorem affinePoint_affinePoint (x : Fin (m + 1) → TopologicalSimplex n)
    (y : Fin (a + 1) → TopologicalSimplex m) (z : TopologicalSimplex a) :
    affinePoint (fun k ↦ affinePoint x (y k)) z = affinePoint x (affinePoint y z) := by
  refine Subtype.ext (funext fun j ↦ ?_)
  simp only [affinePoint_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

theorem continuous_affinePoint (x : Fin (m + 1) → TopologicalSimplex n) :
    Continuous (affinePoint x) :=
  Continuous.subtype_mk (continuous_finsetSum _ fun k _ ↦
    ((continuous_apply k).comp continuous_subtype_val).smul continuous_const) _

/-- The affine map induced by a monotone map of vertices. -/
noncomputable def face (α : ⦋m⦌ ⟶ ⦋n⦌) : TopologicalSimplex m → TopologicalSimplex n :=
  affinePoint fun k ↦ stdSimplex.vertex (α.toOrderHom k)

theorem face_apply (α : ⦋m⦌ ⟶ ⦋n⦌) (hα : Function.Injective α.toOrderHom) (z : TopologicalSimplex m)
    (k : Fin (m + 1)) : (face α z).1 (α.toOrderHom k) = z.1 k := by
  simp only [face, affinePoint_apply, Pi.single_apply]
  rw [Finset.sum_eq_single k (fun i _ hi ↦ ?_) (by simp)]
  · simp
  · rw [if_neg fun h ↦ hi (hα h.symm), mul_zero]

theorem face_apply_eq_zero (α : ⦋m⦌ ⟶ ⦋n⦌) (z : TopologicalSimplex m) {j : Fin (n + 1)}
    (hj : j ∉ range α.toOrderHom) : (face α z).1 j = 0 := by
  simp only [face, affinePoint_apply, Pi.single_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [if_neg fun h ↦ hj ⟨k, h.symm⟩, mul_zero]

theorem face_injective (α : ⦋m⦌ ⟶ ⦋n⦌) (hα : Function.Injective α.toOrderHom) :
    Function.Injective (face α) := fun z z' h ↦
  Subtype.ext (funext fun k ↦ by rw [← face_apply α hα z k, ← face_apply α hα z' k, h])

theorem face_comp (γ : ⦋a⦌ ⟶ ⦋b⦌) (α : ⦋b⦌ ⟶ ⦋n⦌) (z : TopologicalSimplex a) :
    face α (face γ z) = face (γ ≫ α) z := by
  rw [face, face, ← affinePoint_affinePoint]
  simp
  rfl

theorem face_eq_map (α : ⦋m⦌ ⟶ ⦋n⦌) (z : TopologicalSimplex m) : face α z = map α z := by
  refine Subtype.ext (funext fun j ↦ ?_)
  simp only [face, affinePoint_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  change _ = (FunOnFinite.linearMap ℝ ℝ α.toOrderHom z.1) j
  rw [FunOnFinite.linearMap_apply_apply]
  simp [eq_comm]

/-- The affine map of a constant map of vertices is constant at a vertex. -/
theorem map_const_apply {a : SimplexCategory} {n : ℕ} (j : Fin (n + 1))
    (p : TopologicalSimplex a.len) :
    TopologicalSimplex.map (SimplexCategory.const a ⦋n⦌ j) p = stdSimplex.vertex j := by
  refine Subtype.ext (funext fun i ↦ ?_)
  show FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (a.len + 1) ↦ j) p.1 i =
    Pi.single (M := fun _ ↦ ℝ) j 1 i
  rw [FunOnFinite.linearMap_apply_apply]
  rcases eq_or_ne j i with rfl | hne
  · simpa using p.2.2
  · simp [hne, hne.symm]

/-- A point whose coordinates vanish outside a face lies in the face. -/
theorem exists_face_eq (α : ⦋m⦌ ⟶ ⦋n⦌) (hα : Function.Injective α.toOrderHom)
    (w : TopologicalSimplex n) (h : ∀ j, j ∉ range α.toOrderHom → w.1 j = 0) :
    ∃ z, face α z = w := by
  have hs : ∑ k, w.1 (α.toOrderHom k) = 1 := by
    rw [← w.2.2]
    refine Fintype.sum_of_injective _ hα _ _ h fun _ ↦ rfl
  refine ⟨⟨fun k ↦ w.1 (α.toOrderHom k), fun k ↦ w.2.1 _, hs⟩, Subtype.ext (funext fun j ↦ ?_)⟩
  by_cases hj : j ∈ range α.toOrderHom
  · obtain ⟨k, rfl⟩ := hj
    exact face_apply α hα _ k
  · rw [face_apply_eq_zero α _ hj, h j hj]

theorem exists_pos (w : TopologicalSimplex n) : ∃ j, w.1 j ≠ 0 := by
  by_contra! h
  have := w.2.2
  simp [h] at this

/-- A monotone injection through which a given one factors when its image is smaller. -/
theorem exists_factor (α : ⦋m⦌ ⟶ ⦋n⦌) (hα : Function.Injective α.toOrderHom) (β : ⦋a⦌ ⟶ ⦋n⦌)
    (h : range β.toOrderHom ⊆ range α.toOrderHom) : ∃ γ : ⦋a⦌ ⟶ ⦋m⦌, γ ≫ α = β := by
  choose g hg using fun k ↦ h ⟨k, rfl⟩
  refine ⟨SimplexCategory.Hom.mk ⟨g, fun i j hij ↦ ?_⟩, ?_⟩
  · exact ((α.toOrderHom.monotone.strictMono_of_injective hα).le_iff_le).1
      (by rw [hg, hg]; exact β.toOrderHom.monotone hij)
  · ext k : 3
    exact hg k

/-- A non-empty set of vertices spans a face. -/
theorem exists_face_range (T : Finset (Fin (n + 1))) (hT : T.Nonempty) :
    ∃ (m : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌), Function.Injective α.toOrderHom ∧ range α.toOrderHom = T := by
  obtain ⟨m, hm⟩ : ∃ m, T.card = m + 1 := ⟨T.card - 1, by have := hT.card_pos; omega⟩
  exact ⟨m, SimplexCategory.Hom.mk (T.orderEmbOfFin hm).toOrderHom,
    (T.orderEmbOfFin hm).injective, T.range_orderEmbOfFin hm⟩

end TopologicalSimplex

namespace pointSimplices

variable {X Y : Type}

/-- The map of tuples induced by a map of points. -/
def map (f : X → Y) : pointSimplices.{u} X ⟶ pointSimplices.{u} Y where
  app _ := ↾fun y ↦ ⟨f ∘ y.down⟩
  naturality _ _ _ := rfl

/-- All tuples of points of a non-empty type form a weakly contractible simplicial set. -/
theorem isContractible [Nonempty X] : IsContractibleSSet (pointSimplices.{u} X) := by
  have hK := isContractible_slabs_nil.{u} (mem_univ (Classical.arbitrary X))
  have : IsIso (slabs.{u} [] (univ : Set X)).ι := by
    rw [show slabs.{u} [] (univ : Set X) = ⊤ from by
      ext L y
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨fun _ ↦ trivial, fun f hf ↦ (List.not_mem_nil hf).elim⟩⟩]
    exact inferInstanceAs (IsIso (SSet.Subcomplex.topIso _).hom)
  exact .of_isWeakEquivalence _ (.of_isIso (slabs.{u} [] (univ : Set X)).ι) hK

/-- A subcomplex of tuples from the image of an injection is as contractible as its preimage. -/
theorem isContractible_of_preimage (f : X → Y) (hf : Function.Injective f)
    (W : (pointSimplices.{u} Y).Subcomplex) (hW : ∀ L, ∀ y ∈ W.obj L, ∀ k, y.down k ∈ range f)
    (h : IsContractibleSSet (W.preimage (map f) : SSet.{u})) :
    IsContractibleSSet (W : SSet.{u}) := by
  have : ∀ L, IsIso ((W.fromPreimage (map f)).app L) := fun L ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun y y' e ↦ ?_, fun y ↦ ?_⟩
    · exact Subtype.ext (congrArg ULift.up (funext fun k ↦ hf (congrFun
        (congrArg (fun z ↦ z.1.down) e) k)))
    · choose c hc using hW L y.1 y.2
      exact ⟨⟨⟨c⟩, show (⟨f ∘ c⟩ : ULift _) ∈ W.obj L from
          (show (⟨f ∘ c⟩ : ULift _) = y.1 from congrArg ULift.up (funext hc)) ▸ y.2⟩,
        Subtype.ext (congrArg ULift.up (funext hc))⟩
  have := NatIso.isIso_of_isIso_app (W.fromPreimage (map f))
  exact .of_isWeakEquivalence _ (.of_isIso (W.fromPreimage (map f))) h

end pointSimplices

end Canon
