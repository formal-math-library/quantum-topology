/-
Tetrahedra of a quasi-regular triangulation meet in common faces.
-/
import Canon.Lemmas.SpineCalculus.Moves.Weights.PointWeights

/-!
# Common faces of tetrahedra

In a triangulation by glued tetrahedra without ideal vertices and with embedded tetrahedra, two
tetrahedra meet in a union of common vertices, edges and faces, as the definition of a
quasi-regular triangulation asks.

## Main results

* `SpineCalculus.isQuasiRegular_iff_commonFaces`.
-/

open Set TuraevViro

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- **Quasi-regular triangulations.** A triangulation by glued tetrahedra is quasi-regular exactly
when it has no ideal vertices, its tetrahedra are embedded, and any two of them meet in a union of
faces (vertices, edges, triangles) `s.1` of the first that are faces `s.2` of the second. -/
theorem isQuasiRegular_iff_commonFaces (T : GluedTetrahedra M) :
    T.IsQuasiRegular ↔ (∀ t a, ¬T.ideal t a) ∧ (∀ t, Function.Injective (T.tetrahedronMap t)) ∧
      ∀ t u, ∃ S : Set (Finset (Fin 4) × Finset (Fin 4)),
        range (T.tetrahedronMap t) ∩ range (T.tetrahedronMap u) =
          ⋃ s ∈ S, T.tetrahedronMap t '' {x | ∀ a ∉ s.1, (x : Fin 4 → ℝ) a = 0} ∧
        ∀ s ∈ S, T.tetrahedronMap t '' {x | ∀ a ∉ s.1, (x : Fin 4 → ℝ) a = 0} =
          T.tetrahedronMap u '' {x | ∀ a ∉ s.2, (x : Fin 4 → ℝ) a = 0} := by
  refine ⟨fun hT => ⟨hT.1, hT.2, fun t u => ?_⟩, fun h => ⟨h.1, h.2.1⟩⟩
  let S : Set (Finset (Fin 4) × Finset (Fin 4)) := {s | ∃ σ : Equiv.Perm (Fin 4),
    s.2 = s.1.image σ ∧ ∀ z : stdSimplex ℝ (Fin 4), (∀ a ∉ s.1, (z : Fin 4 → ℝ) a = 0) →
      tetMap hT t z = tetMap hT u (renamePoint σ z)}
  have hS : ∀ s ∈ S, T.tetrahedronMap t '' {x | ∀ a ∉ s.1, (x : Fin 4 → ℝ) a = 0} =
      T.tetrahedronMap u '' {x | ∀ a ∉ s.2, (x : Fin 4 → ℝ) a = 0} := by
    rintro ⟨s, s'⟩ ⟨σ, hs', hσ⟩
    dsimp only at hs' hσ ⊢
    subst hs'
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨simplexPoint hT u (renamePoint σ ⟨x, x.2.1⟩), fun a ha => hx _ fun h => ha ?_,
        (hσ ⟨x, x.2.1⟩ hx).symm⟩
      exact Finset.mem_image.2 ⟨_, h, σ.apply_symm_apply a⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hz : ∀ a ∉ s, (renamePoint σ⁻¹ ⟨y, y.2.1⟩ : Fin 4 → ℝ) a = 0 := fun a ha =>
        hy _ fun h => by
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 h
          exact ha (σ.injective hba ▸ hb)
      refine ⟨simplexPoint hT t (renamePoint σ⁻¹ ⟨y, y.2.1⟩), hz, (hσ _ hz).trans ?_⟩
      rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]
      rfl
  refine ⟨S, Subset.antisymm ?_ (iUnion₂_subset fun s hs => subset_inter (image_subset_range _ _)
    ((hS s hs).trans_subset (image_subset_range _ _))), hS⟩
  rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
  obtain ⟨σ, -, hσ⟩ := exists_face_of_tetMap_eq hT (t := t) (u := u) (x := ⟨x, x.2.1⟩)
    (y := ⟨y, y.2.1⟩) hy.symm
  exact mem_iUnion₂.2 ⟨(Finset.univ.filter fun a => (x : Fin 4 → ℝ) a ≠ 0,
    (Finset.univ.filter fun a => (x : Fin 4 → ℝ) a ≠ 0).image σ), ⟨σ, rfl,
    fun z hz => hσ z fun a ha => hz a fun h => (Finset.mem_filter.1 h).2 ha⟩, x,
    fun a ha => by simpa using ha, rfl⟩

end SpineCalculus
