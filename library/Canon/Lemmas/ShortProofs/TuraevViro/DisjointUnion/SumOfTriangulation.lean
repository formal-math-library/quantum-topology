/-
A triangulated surface whose triangulation is a disjoint union is a disjoint union.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.ClosureUnique
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumSurface

/-!
# Disjoint unions seen on the triangulations

A triangulated surface with marked points has one closure by discs, so when its triangulation is
the disjoint union of those of two surfaces and the marked points correspond, the closure is
their disjoint union too.

## Main results

* `ShortProofs.TuraevViro.isSumSurface_of_isSumTriangulation`: the union of two surfaces.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

open Set Function BordismB
open _root_.TuraevViro

/-- Two vertices of a triangulation at one point are one vertex. -/
theorem vertex_eq_of_simplex_singleton {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    {v w : Fin T.numVertices} {a : X} (hv : T.simplex {v} = {a}) (hw : T.simplex {w} = {a}) :
    v = w := by
  obtain ⟨⟨y, hy⟩, hys, hya⟩ := hv.ge (mem_singleton a)
  obtain ⟨⟨z, hz⟩, hzs, hza⟩ := hw.ge (mem_singleton a)
  obtain rfl : y = z := congrArg Subtype.val (T.toHomeomorph.injective (hya.trans hza.symm))
  by_contra hne
  have hsum : ∑ i, y i = 1 := hys.1.2
  rw [Finset.sum_eq_zero fun i _ => ?_] at hsum
  · exact zero_ne_one hsum
  · by_cases hi : i = v
    · exact hzs.2 i (by simp [hi, hne])
    · exact hys.2 i (by simpa using hi)

variable {N N₁ N₂ : ClosedOrientedManifold 1} {reversed : Bool}
  {S : BordismB (ClosedOrientedManifold.empty 1) N}
  {S₁ : BordismB (ClosedOrientedManifold.empty 1) N₁}
  {S₂ : BordismB (ClosedOrientedManifold.empty 1) N₂} {ι ι₁ ι₂ : Type}
  {p : ι → N.carrier} {p₁ : ι₁ → N₁.carrier} {p₂ : ι₂ → N₂.carrier}
  {T : SurfaceTriangulation reversed S p} {T₁ : SurfaceTriangulation reversed S₁ p₁}
  {T₂ : SurfaceTriangulation reversed S₂ p₂}
  {q : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier}
  {i₁ : Fin T₁.triangulation.numVertices → Fin T.triangulation.numVertices}
  {i₂ : Fin T₂.triangulation.numVertices → Fin T.triangulation.numVertices}
  {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}

/-- **A surface triangulated as a disjoint union is one**: its closure by discs is the disjoint
union of the two closures. -/
theorem isSumSurface_of_isSumTriangulation
    (h : IsSumTriangulation T.triangulation T₁.triangulation T₂.triangulation q.toHomeomorph
      i₁ i₂)
    (hq : (S₁.orientation.sum S₂.orientation).Preserves S.orientation q)
    (hj : Bijective (Sum.elim j₁ j₂))
    (hp₁ : ∀ a, q (Sum.inl (S₁.outCollar (⟨0, le_rfl⟩, p₁ a))) =
      S.outCollar (⟨0, le_rfl⟩, p (j₁ a)))
    (hp₂ : ∀ b, q (Sum.inr (S₂.outCollar (⟨0, le_rfl⟩, p₂ b))) =
      S.outCollar (⟨0, le_rfl⟩, p (j₂ b))) :
    IsSumSurface T T₁ T₂ q i₁ i₂ j₁ j₂ := by
  have hq' := preserves_orientBy_sum reversed hq
  have hv₁ : ∀ a, T.marked (j₁ a) = i₁ (T₁.marked a) := fun a =>
    vertex_eq_of_simplex_singleton (T.simplex_marked (j₁ a))
      ((h.simplex_left_singleton _ (T₁.simplex_marked a)).trans
        (congrArg (fun z => ({z} : Set S.carrier)) (hp₁ a)))
  have hv₂ : ∀ b, T.marked (j₂ b) = i₂ (T₂.marked b) := fun b =>
    vertex_eq_of_simplex_singleton (T.simplex_marked (j₂ b))
      ((h.simplex_right_singleton _ (T₂.simplex_marked b)).trans
        (congrArg (fun z => ({z} : Set S.carrier)) (hp₂ b)))
  obtain ⟨C, hC⟩ := exists_unionClosure
    (K := T.triangulation.complex.toPreAbstractSimplicialComplex)
    (P := {s | T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s})
    (v := T.marked) T₁.closure T₂.closure h.strictMono_left h.strictMono_right h.ne h.cover
    h.faces_iff
    (fun t => by
      rw [show (![i₁ t.1.1, i₁ t.1.2.1, i₁ t.1.2.2] : Fin 3 → Fin T.triangulation.numVertices) =
        i₁ ∘ ![t.1.1, t.1.2.1, t.1.2.2] from funext fun i => by fin_cases i <;> rfl]
      exact h.isPositiveOrderingOver_left (π := id) (π₁ := id) (π₂ := id) hq' (fun _ => rfl)
        (fun _ => rfl) _)
    (fun t => by
      rw [show (![i₂ t.1.1, i₂ t.1.2.1, i₂ t.1.2.2] : Fin 3 → Fin T.triangulation.numVertices) =
        i₂ ∘ ![t.1.1, t.1.2.1, t.1.2.2] from funext fun i => by fin_cases i <;> rfl]
      exact h.isPositiveOrderingOver_right (π := id) (π₁ := id) (π₂ := id) hq' (fun _ => rfl)
        (fun _ => rfl) _)
    hj hv₁ hv₂
  exact ⟨h, (subsingleton_discClosure.elim C T.closure : C = T.closure) ▸ hC⟩

end ShortProofs.TuraevViro
