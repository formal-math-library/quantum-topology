/-
Every cocycle mod 2 on the boundary of an orientable manifold is a root cocycle.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.IntegerRoot
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.CircleClass
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# Root cocycles of all classes of the boundary

The boundary triangles of an orientable manifold are coherently oriented, so a cocycle mod 2 on
them is the reduction of an integral one, and so the root cocycle of a zero-free function.

## Main results

* `NormalSurfaces.Haken.exists_root_of_boundaryCocycle`.

This file contains auxiliary lemmas only.
-/

open Set Canon Canon.TriangleSurface

namespace NormalSurfaces.Haken

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M}

/-- The boundary triangles of an orientable manifold form a closed surface, coherently oriented. -/
private theorem exists_isCoherent_boundaryTriangles (hor : IsOrientableManifold 3 M)
    (hM : IsTopologicalManifoldWithBoundary 3 M) [Nonempty M] :
    let S := boundaryTriangles (topFaces T.finite_faces_geometricComplex 3)
    (∀ t ∈ S, t.card = 3) ∧ (∀ e ∈ edges S, degree S e = 2) ∧ ∃ P, IsCoherent S P := by
  classical
  have hK := T.finite_faces_geometricComplex
  have hX := T.isPLManifoldSet_geometricComplex hM
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let ρ : (Fin T.numVertices → ℝ) → M := fun x =>
    if hx : x ∈ T.geometricComplex.space then T.spaceHomeo ⟨x, hx⟩ else p
  have hρ : ∀ x (hx : x ∈ T.geometricComplex.space), ρ x = T.spaceHomeo ⟨x, hx⟩ :=
    fun x hx => dif_pos hx
  have hρc : ContinuousOn ρ T.geometricComplex.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact T.spaceHomeo.continuous.congr fun x => (hρ x x.2).symm
  have hρi : InjOn ρ T.geometricComplex.space := fun x hx y hy h => by
    rw [hρ x hx, hρ y hy] at h
    exact congrArg Subtype.val (T.spaceHomeo.injective h)
  obtain ⟨P, hP⟩ := SphereTheorem.exists_tetrahedralOrientation hor hK hρc hρi
  have hQ := isThreeManifoldComplex_topFaces hK hX
  obtain ⟨hS, hS0⟩ := isSurface_boundaryTriangles hQ (hasVertexLinks_topFaces hK hX)
  intro S
  obtain ⟨P₃, hP₃⟩ := hP.exists_isCoherent hQ.card_eq hQ.degree_le hS
    ⟨subset_rfl, fun t ht _ _ _ => ht⟩
  refine ⟨hS.card_eq, fun e he => ?_, P₃, hP₃⟩
  have h1 : degree S e ≠ 1 := fun h =>
    Finset.eq_empty_iff_forall_notMem.1 hS0 e (mem_boundary.2 ⟨he, h⟩)
  obtain ⟨-, t, ht, het⟩ := mem_edges.1 he
  have h0 : 0 < degree S e := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, het⟩⟩
  have : degree S e ≤ 2 := hS.degree_le e he
  omega

/-- A symmetric function on the sides of the boundary triangles is one of sets of two points. -/
private theorem exists_edgeFunction {w : Fin T.numVertices → Fin T.numVertices → ZMod 2}
    (hsymm : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F, w b a = w a b) :
    ∃ f : Finset (Fin T.numVertices → ℝ) → ZMod 2,
      ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F,
        f {unitVertex a, unitVertex b} = w a b := by
  classical
  let f : Finset (Fin T.numVertices → ℝ) → ZMod 2 := fun e =>
    if h : ∃ a b : Fin T.numVertices, e = {unitVertex a, unitVertex b} then
      w h.choose h.choose_spec.choose else 0
  refine ⟨f, fun F hF a ha b hb => ?_⟩
  have h : ∃ a' b' : Fin T.numVertices,
      ({unitVertex a, unitVertex b} : Finset _) = {unitVertex a', unitVertex b'} := ⟨a, b, rfl⟩
  simp only [f, dif_pos h]
  generalize hb' : h.choose_spec.choose = b'
  have hspec := h.choose_spec.choose_spec
  rw [hb'] at hspec
  generalize h.choose = a' at hspec ⊢
  have hset : ({a, b} : Finset (Fin T.numVertices)) = {a', b'} :=
    Finset.map_injective unitVertex (by simpa [Finset.map_insert] using hspec)
  have ha' : a' = a ∨ a' = b := by simpa using hset.symm.subset (Finset.mem_insert_self a' {b'})
  have hb'' : b' = a ∨ b' = b := by
    simpa using hset.symm.subset (Finset.mem_insert_of_mem (Finset.mem_singleton_self b'))
  have ha'' : a = a' ∨ a = b' := by simpa using hset.subset (Finset.mem_insert_self a {b})
  have hb''' : b = a' ∨ b = b' := by
    simpa using hset.subset (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  rcases ha' with ea | ea <;> rcases hb'' with eb | eb <;> rw [ea, eb]
  · rw [show b = a by rcases hb''' with h | h <;> simp [h, ea, eb]]
  · exact hsymm F hF a ha b hb
  · rw [show a = b by rcases ha'' with h | h <;> simp [h, ea, eb]]

/-- **Every boundary cocycle is a root cocycle** in a triangulated orientable manifold. -/
theorem exists_root_of_boundaryCocycle (hor : IsOrientableManifold 3 M)
    (hM : IsTopologicalManifoldWithBoundary 3 M) [Nonempty M]
    {w : Fin T.numVertices → Fin T.numVertices → ZMod 2}
    (hw : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F, ∀ d ∈ F,
      w a b + w b d = w a d) :
    ∃ θ : (Fin T.numVertices → ℝ) → ℂ,
      ContinuousOn θ (plBoundary 3 T.geometricComplex.space) ∧
        (∀ x ∈ plBoundary 3 T.geometricComplex.space, θ x ≠ 0) ∧ T.IsRootCocycle θ w := by
  classical
  have hK := T.finite_faces_geometricComplex
  have hX := T.isPLManifoldSet_geometricComplex hM
  obtain ⟨hcard, h2, P₃, hP₃⟩ := exists_isCoherent_boundaryTriangles (T := T) hor hM
  set S := boundaryTriangles (topFaces hK 3) with hSdef
  -- a triangle of the boundary is that of a boundary triangle of the complex
  have hpre : ∀ t ∈ S, ∃ F, T.tetraComplex.IsBoundaryTriangle F ∧ t = F.map unitVertex := by
    intro t ht
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < ((topFaces hK 3).filter (t ⊆ ·)).card by
      rw [← degree, (mem_boundaryTriangles.1 ht).2]
      exact one_pos)
    obtain ⟨hq, htq⟩ := Finset.mem_filter.1 hq
    obtain ⟨⟨u, -, rfl⟩, -⟩ := (mem_topFaces _).1 hq
    obtain ⟨F, -, rfl⟩ := Finset.subset_map_iff.1 htq
    exact ⟨F, T.isBoundaryTriangle_iff.2 ht, rfl⟩
  have hself : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ a ∈ F, w a a = 0 := fun F hF a ha => by
    simpa using hw F hF a ha a ha a ha
  have hsymm : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F, w b a = w a b :=
    fun F hF a ha b hb => by
      have h := hw F hF a ha b hb a ha
      rw [hself F hF a ha] at h
      exact (by decide : ∀ p q : ZMod 2, p + q = 0 → q = p) _ _ h
  obtain ⟨f, hf⟩ := exists_edgeFunction hsymm
  have hfS : ∀ t ∈ S, ∑ e ∈ t.powersetCard 2, f e = 0 := by
    intro t ht
    obtain ⟨F, hF, rfl⟩ := hpre t ht
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ :=
      Finset.card_eq_three.1 (Canon.TetraComplex.card_of_mem_triangles hF.1)
    simp only [Finset.map_insert, Finset.map_singleton]
    rw [sum_powersetCard_triangle (unitVertex.injective.ne hab) (unitVertex.injective.ne hbd)
      (unitVertex.injective.ne had)]
    have hm : a ∈ ({a, b, d} : Finset _) ∧ b ∈ ({a, b, d} : Finset _) ∧
        d ∈ ({a, b, d} : Finset _) := by simp
    rw [hf _ hF a hm.1 b hm.2.1, hf _ hF b hm.2.1 d hm.2.2, hf _ hF a hm.1 d hm.2.2,
      hw _ hF a hm.1 b hm.2.1 d hm.2.2]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨C, hC, hCf⟩ := exists_integer_lift hP₃ hcard h2 hfS
  have hmemS : ∀ F, T.tetraComplex.IsBoundaryTriangle F → F.map unitVertex ∈ S :=
    fun F hF => T.isBoundaryTriangle_iff.1 hF
  have hcast : ∀ F, T.tetraComplex.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F,
      (C (unitVertex a) (unitVertex b) : ZMod 2) = w a b := by
    intro F hF a ha b hb
    by_cases hab : a = b
    · subst hab
      have h := hC _ (hmemS F hF) _ (Finset.mem_map_of_mem _ ha) _ (Finset.mem_map_of_mem _ ha) _
        (Finset.mem_map_of_mem _ ha)
      rw [show C (unitVertex a) (unitVertex a) = 0 by omega, hself F hF a ha, Int.cast_zero]
    · rw [hCf _ _ (unitVertex.injective.ne hab), hf F hF a ha b hb]
      refine mem_edges.2 ⟨Finset.card_pair (unitVertex.injective.ne hab), _, hmemS F hF, ?_⟩
      simp [Finset.insert_subset_iff, ha, hb]
  obtain ⟨θ, hθ, h0, r, hr⟩ := exists_isRootCocycle_of_intCocycle hX
    (fun a b => C (unitVertex a) (unitVertex b)) fun F hF a ha b hb d hd =>
      hC _ (hmemS F hF) _ (Finset.mem_map_of_mem _ ha) _ (Finset.mem_map_of_mem _ hb) _
        (Finset.mem_map_of_mem _ hd)
  refine ⟨θ, hθ, h0, r, fun F hF => ?_⟩
  obtain ⟨g, φ, hg, hg2, hgr, hgw⟩ := hr F hF
  exact ⟨g, φ, hg, hg2, hgr, fun a ha b hb =>
    (hcast F hF a ha b hb).symm.trans (hgw a ha b hb)⟩

end NormalSurfaces.Haken
