/-
The cells of the link of a vertex of a triangulated manifold.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LinkSweep
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarSplit

/-!
# The scope of a route in the link of a vertex

A route along the boundary of a disc link and all triangles of the link together have as vertices
the ends of the edges at `p` and as edges the sides opposite `p` of the triangles at `p`.

## Main results

* `isAcross_starLink`: every rotation of the corners expands.
* `mem_scopeVerts_iff`, `mem_scopeEdges_iff`: the vertices and edges of the scope.
-/

universe w v u uT

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open Geometry.SimplicialComplex (onFinsupp)
open ShortProofs.TuraevViroRelative (StateIndex)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  [Fintype (SimpleClass C)] {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)} {p : Fin m} (χ₀ : Fin m → Fin m → SimpleClass C)
  (σ₀ : Fin m → Fin m → Fin m → StateIndex k C) {T : Type uT} {corners : T → Fin 3 → Fin m}
  {R : Finset T}
  (hR : ∀ t ∈ R, Function.Injective ![p, corners t 0, corners t 1, corners t 2])

open scoped Classical

/-- Every rotation of the corners of a triangle expands. -/
theorem isAcross_starLink : ∀ t ∈ R, ∀ i, (starLink k p χ₀ σ₀ corners R hR).IsAcross t
    (corners t i) (corners t (i + 1)) (corners t (i + 2)) := by
  intro t ht i
  refine ⟨ht, ?_⟩
  fin_cases i
  · exact Or.inl (funext fun j => by fin_cases j <;> rfl)
  · exact Or.inr (Or.inr (funext fun j => by fin_cases j <;> rfl))
  · exact Or.inr (Or.inl (funext fun j => by fin_cases j <;> rfl))

variable (hQ : L.IsOrientation Q)
  (hL : (onFinsupp (𝕜 := ℝ) L).IsCombinatorialManifoldWithBoundary 3)
  (hpos : ∀ t ∈ R, ![p, corners t 0, corners t 1, corners t 2] ∈ Q)
  (hall : ∀ x y z, ![p, x, y, z] ∈ Q → ∃ t ∈ R, Finset.univ.image (corners t) = {x, y, z})
  {q a : Fin m} {γ γ' : Route (Fin m) q a} (h : IsDiscLink corners R γ γ')

include hQ hL hpos hall h in
/-- **The edges of the scope** are the sides opposite `p` of the triangles at `p`. -/
theorem mem_scopeEdges_iff (u v : Fin m) :
    s(u, v) ∈ (starLink k p χ₀ σ₀ corners R hR).scopeEdges γ R ↔
      p ≠ u ∧ p ≠ v ∧ u ≠ v ∧ {p, u, v} ∈ L.faces := by
  rw [sideEdges_eq _ (isAcross_starLink k χ₀ σ₀ hR) γ, Finset.mem_union, List.mem_toFinset]
  constructor
  · intro huv
    have hs : s(u, v) ∈ sideEdges corners R := huv.elim (fun he => by
      obtain ⟨d, hd, hde⟩ := γ.exists_dart_of_mem_edges he
      exact Finset.mem_image.2 ⟨d, ((h.boundary d).1 (Or.inl hd)).1, hde.symm⟩) id
    obtain ⟨⟨x, y⟩, hd, hde⟩ := Finset.mem_image.1 hs
    obtain ⟨w, hw⟩ := (mem_sideDarts_link_iff hQ hpos hall).1 hd
    obtain ⟨hx, hy, -, hxy, -, -⟩ := ne_of_mem_orientation hQ hw
    have hf : ({p, x, y} : Finset (Fin m)) ∈ L.faces :=
      mem_faces_of_subset_orientation hQ hw (by simp) (by intro z; simp; tauto)
    rcases Sym2.eq_iff.1 hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hy, hx, hxy.symm, by rwa [Finset.pair_comm]⟩
    · exact ⟨hx, hy, hxy, hf⟩
  · rintro ⟨hu, hv, huv, hf⟩
    refine Or.inr (Finset.mem_image.2 ?_)
    rcases exists_mem_orientation_of_edge hL hQ hf hu hv huv with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact ⟨(u, v), (mem_sideDarts_link_iff hQ hpos hall).2 ⟨w, hw⟩, Sym2.eq_swap⟩
    · exact ⟨(v, u), (mem_sideDarts_link_iff hQ hpos hall).2 ⟨w, hw⟩, rfl⟩

include hQ hL hpos hall h in
/-- **The vertices of the scope** are the other ends of the edges at `p`. -/
theorem mem_scopeVerts_iff (u : Fin m) :
    u ∈ (starLink k p χ₀ σ₀ corners R hR).scopeVerts γ R ↔ p ≠ u ∧ {p, u} ∈ L.faces := by
  rw [cornerVerts_eq _ (isAcross_starLink k χ₀ σ₀ hR) γ, Finset.mem_union, List.mem_toFinset]
  have hcorner : u ∈ cornerVerts corners R → p ≠ u ∧ {p, u} ∈ L.faces := by
    intro hu
    obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    have hi := mem_orientation_corners hQ hpos ht i
    exact ⟨(ne_of_mem_orientation hQ hi).1, mem_faces_of_subset_orientation hQ hi (by simp)
      (by intro z; simp; tauto)⟩
  constructor
  · intro hu
    refine hu.elim (fun hu => ?_) hcorner
    obtain ⟨d, hd, hdu⟩ : ∃ d ∈ γ.darts, d.1 = u ∨ d.2 = u := by
      rw [Route.verts_eq] at hu
      rcases List.mem_cons.1 hu with rfl | hu
      · cases γ with
        | nil => exact absurd rfl h.ne_nil
        | cons v γ => exact ⟨_, List.mem_cons_self, Or.inl rfl⟩
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hu
        exact ⟨d, hd, Or.inr rfl⟩
    obtain ⟨t, ht, i, hi⟩ := mem_sideDarts.1 ((h.boundary d).1 (Or.inl hd)).1
    refine hcorner (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ?_⟩)
    rcases hdu with rfl | rfl <;> rw [← hi]
    exacts [⟨i, Finset.mem_univ _, rfl⟩, ⟨i + 1, Finset.mem_univ _, rfl⟩]
  · rintro ⟨hu, hf⟩
    obtain ⟨v, w, hw⟩ := exists_mem_orientation_of_vertex hL hQ hf hu
    obtain ⟨t, ht, he⟩ := hall u v w hw
    exact Or.inr (Finset.mem_biUnion.2 ⟨t, ht, he.symm ▸ by simp⟩)

end ShortProofs.TuraevViroExtended
