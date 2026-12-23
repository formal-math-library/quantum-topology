/-
The ear step of the induction on the number of arcs for the relabelling relation of a quantum
trace.
-/
import Canon.Lemmas.QuantumTrace.Reindex.ArcInduction
import Canon.Lemmas.QuantumTrace.Reindex.CapStep

/-!
# The ear step

Let `lam` be a flat and `lam'` a smooth ideal triangulation of an oriented surface, which are
face-homotopic, and let all the ends of a tangle with arcs lie over one boundary edge `e` of
`lam`.  A triangle is glued to `e`; the two triangulations extend to the surface with one more
triangle, and remain face-homotopic.  A fan of arcs in the new triangle continues the tangle:
one end goes on to the side `1` of the new triangle and the others to its side `2`.  The new
tangle has as many arcs, and two of its ends lie over two different boundary edges.  If the
relabelling relation holds for such tangles, the State Sum Property for the two triangulations
of the enlarged surface and the values of a quantum trace on fans give the relabelling relation
for the given tangle, with all its states: this is
`Skein.IsQuantumTrace.relabelDefect_eq_zero_of_gluing_triangle`, which is applied here to the
surface with one more triangle.

## Main statement

* `Skein.IsQuantumTrace.relabelsArcs_succ_of_ends_over_one_edge`: the ear step of
  `Skein.IsQuantumTrace.relabelsArcs_of_steps`.
-/

open scoped Manifold ContDiff
open Set MulOpposite Function

noncomputable section

universe u v t uR

namespace Skein

namespace IsQuantumTrace

open Surface Surface.IdealTriangulation

variable {R : Type uR} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}

/-- **The ear step.**  If a quantum trace relabels the tangles with `m + 1` arcs that have two
ends over two different boundary edges of the first triangulation, then it relabels the tangles
with `m + 1` arcs all of whose ends lie over one boundary edge. -/
theorem relabelsArcs_succ_of_ends_over_one_edge (hTr : IsQuantumTrace w Tr) (m : ℕ)
    (h2 : RelabelsArcs Tr (m + 1) fun lam a =>
      ∃ (q₁ q₂ : Fin (m + 1) × Bool) (e₁ e₂ : _), e₁ ≠ e₂ ∧ lam.IsBoundaryEdge e₁ ∧
        lam.IsBoundaryEdge e₂ ∧ (a q₁.1 (endParam q₁.2, 0)).1 ∈ lam.edgeSet e₁ ∧
        (a q₂.1 (endParam q₂.2, 0)).1 ∈ lam.edgeSet e₂) :
    RelabelsArcs Tr (m + 1) fun lam a =>
      ∃ e : _, lam.IsBoundaryEdge e ∧
        ∀ q : Fin (m + 1) × Bool, (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet e := by
  intro S _ _ _ o F F' E E' _ _ lam lam' h h' σ τ r hside hflat hhom n c a hp ⟨e, he, hall⟩ st
  obtain ⟨f₀, k₀, rfl⟩ := lam.side_surjective e
  have : Fact (SideLeTwo (lam.addTriangleSide (lam.side f₀ k₀))) :=
    ⟨sideLeTwo_addTriangleSide _ he⟩
  obtain ⟨hb', β, hβ, hβs, hβside, -, hsm, hhom'⟩ := hhom.exists_enlarge σ hside h hflat h' he
  have hside₂ : ∀ (f : PUnit.{v + 1}) (k : Fin 3),
      (ModelTriangle.reparamTriangulation.{u, v, t} β).side (Equiv.refl _ f)
          (k + (fun _ : PUnit.{v + 1} => (0 : Fin 3)) f) =
        Equiv.refl _ (ModelTriangle.triangulationULift.{u, v, t}.side f k) := fun f k => by
    rw [Equiv.refl_apply, Equiv.refl_apply, add_zero]
    rfl
  have hsidep := enlarge_side_optionCongr he hb' hβ σ τ r (hside f₀ k₀).symm hside
  refine relabelDefect_eq_zero_of_gluing_triangle hTr h h' σ τ r hside
    ModelTriangle.isSmooth_triangulationULift (ModelTriangle.isSmooth_reparamTriangulation hβs)
    (Equiv.refl _) (Equiv.refl _) (fun _ => 0) hside₂ PUnit.unit
    (fun k l hkl => ULift.up_injective hkl)
    (relabelDefect_reparamTriangulation hTr hβs hβside hside₂)
    (isSmooth_addTriangle _ he) hsm (Equiv.sumCongr σ (Equiv.refl Bool)) (Equiv.optionCongr τ)
    (fun f => f.elim 0 r) hsidep (addTriangleGluing (lam.side f₀ k₀) he)
    (enlargeTriangleGluing lam lam' β he hb' hβ) rfl rfl (hflat.contMDiff_addTriangleMap _)
    (hflat.preserves_addTriangleMap _) (contMDiff_newTriangleMap _) (preserves_newTriangleMap _)
    (fun a => ?_) (fun a => ?_) rfl hp st
    ⟨(0, false), (0, true), by simp, hall _, hall _⟩ fun {n' c' a'} hpar' st' hq => ?_
  · rfl
  · obtain ⟨k⟩ := a
    change Equiv.sumCongr σ (Equiv.refl Bool) (newTriangleSide (lam.side f₀ k₀) k) =
      newTriangleSide (lam'.side (τ f₀) (k₀ + r f₀)) k
    rw [hside]
    fin_cases k <;> simp [newTriangleSide]
  · obtain ⟨q₁, q₂, hq₁, hq₂⟩ := hq
    exact h2 _ IdealRealization.orientation (Option F) (Option F') (E ⊕ Bool) (E' ⊕ Bool)
      (addTriangle (lam.side f₀ k₀) he) (enlarge lam lam' β he hb' hβ)
      (isSmooth_addTriangle _ he) hsm (Equiv.sumCongr σ (Equiv.refl Bool)) (Equiv.optionCongr τ)
      (fun f => f.elim 0 r) hsidep (isFlat_addTriangle _ he) hhom' n' c' a' hpar'
      ⟨q₁, q₂, Sum.inr true, Sum.inr false, by simp, isBoundaryEdge_addTriangle_inr he true,
        isBoundaryEdge_addTriangle_inr he false, hq₁, hq₂⟩ st'

end IsQuantumTrace

end Skein
