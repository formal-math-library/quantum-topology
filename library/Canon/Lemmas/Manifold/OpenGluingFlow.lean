/-
Homotopies of a glued space from homotopies of the pieces.
-/
import Canon.Lemmas.Manifold.OpenGluingDesc
import Mathlib.Topology.UnitInterval

/-!
# Homotopies of a glued space

Two families of maps of `M` and of `N`, the first keeping the overlap and agreeing there with
the second under the gluing map, give one family of maps of the space glued from `M` and `N`.

## Main results

* `Manifold.OpenGluing.isOpenQuotientMap_proj`: the projection of the disjoint union.
* `Manifold.OpenGluing.exists_family`: the glued family.
-/

open Set Function Topology

noncomputable section

namespace Manifold.OpenGluing

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (D : OpenGluing M N)

/-- The projection of the disjoint union onto the glued space is an open quotient map. -/
theorem isOpenQuotientMap_proj : IsOpenQuotientMap D.proj :=
  ⟨D.surjective_proj, D.continuous_proj,
    isOpenMap_sumElim.2 ⟨D.isOpenEmbedding_inl.isOpenMap, D.isOpenEmbedding_inr.isOpenMap⟩⟩

/-- **A family of maps of the glued space from families of the pieces.** -/
theorem exists_family {T : Type*} [TopologicalSpace T] (f : C(T × M, M)) (g : C(T × N, N))
    (h : ∀ t, ∀ x ∈ D.U, f (t, x) ∈ D.U ∧ D.σ (f (t, x)) = g (t, D.σ x)) :
    ∃ F : C(T × D.Space, D.Space), (∀ t x, F (t, D.inl x) = D.inl (f (t, x))) ∧
      ∀ t y, F (t, D.inr y) = D.inr (g (t, y)) := by
  have hr : ∀ t y, D.desc (fun x => D.inl (f (t, x))) (fun y => D.inr (g (t, y))) (D.inr y) =
      D.inr (g (t, y)) := fun t => D.desc_inr fun x hx => by
    rw [D.inl_eq_inr_iff]
    exact h t x hx
  refine ⟨⟨fun p => D.desc (fun x => D.inl (f (p.1, x))) (fun y => D.inr (g (p.1, y))) p.2, ?_⟩,
    fun t x => rfl, hr⟩
  refine ((IsOpenQuotientMap.id (X := T)).prodMap D.isOpenQuotientMap_proj).continuous_comp_iff.1
    (Homeomorph.prodSumDistrib.symm.isQuotientMap.continuous_iff.2 ?_)
  refine continuous_sum_dom.2 ⟨D.continuous_inl.comp f.continuous, ?_⟩
  exact (D.continuous_inr.comp g.continuous).congr fun p => (hr p.1 p.2).symm

end Manifold.OpenGluing

end
