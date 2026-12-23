/-
Least filling systems of flagged surfaces that are glued.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Gluings
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Least
import Canon.Lemmas.StatementNotions.OpenModuli.FlaggedFamilies

/-!
# Flags with the least filling system

## Main definitions

* `StatementNotions.OpenModuli.FlaggedFamily.IsLeastAt`: one filling system of the flag of a simply
  connected surface is the least one.

## Main results

* `StatementNotions.OpenModuli.FlaggedFamily.IsLeastAt.strip_comp`,
  `StatementNotions.OpenModuli.FlaggedFamily.IsLeastAt.feed`: gluing of such surfaces.
-/

open ChainFactorization Set Function
open scoped Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli.FlaggedFamily

variable {L : Type u} {T : OrientationTheory L} {α α' β γ δ : OpenClosedBoundary L} {n : ℕ}
  {P : Type} [Preorder P] {k : P}

/-- The surfaces are simply connected, and the filling system with index `k` is the least one. -/
structure IsLeastAt (x : FlaggedFamily T α β n P) (k : P) : Prop where
  simplyConnectedSpace : SimplyConnectedSpace x.surface.carrier
  flag_eq : x.flag k = x.surface.leastArcs

/-- Strips glued to the incoming boundaries keep the least filling system. -/
theorem IsLeastAt.strip_comp {s : FlaggedFamily T α α' n P} {x : FlaggedFamily T α' β n P}
    {z : FlaggedFamily T α β n P} {i j e} (hx : x.IsLeastAt k) (hs : IsStrip e s)
    (h : IsComposite s x z i j) : z.IsLeastAt k := by
  obtain ⟨h, -, hf⟩ := h
  have hj := h.isPairIso_right hs.1
  have := hx.simplyConnectedSpace
  refine ⟨?_, ?_⟩
  · let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
    exact ((hj.isEmbeddingFamily.isOpenEmbedding b).isEmbedding.toHomeomorphOfSurjective
      (hj.surjective b)).symm.toHomotopyEquiv.simplyConnectedSpace
  · rw [hf, hs.1.image_arcs_union_left h (x.isFilling_flag k), hx.flag_eq]
    refine SurfaceFamily.image_leastArcs _ hj.surjective (f := Sum.map e.intervals id)
      (Sum.map_surjective.2 ⟨e.intervals.surjective, surjective_id⟩) fun k b z => ?_
    rcases k with k | k
    · exact (h.incoming k b z).trans ((congrArg (i b) (hs.1.1 k b z)).symm.trans (h.glue _ b z))
    · exact h.outgoing k b z

/-- A surface with one outgoing boundary that is fed into another one: the least filling system is
glued from the least ones, if one of the two surfaces has few boundaries. -/
theorem IsLeastAt.feed {s : FlaggedFamily T γ γ n P} {x : FlaggedFamily T α β n P}
    {u : FlaggedFamily T (γ.union α) (γ.union β) n P} {y : FlaggedFamily T (γ.union β) δ n P}
    {z : FlaggedFamily T (γ.union α) δ n P} {i₁ j₁ i j} (hx : x.IsLeastAt k) (hy : y.IsLeastAt k)
    (hs : IsStrip (.refl γ) s) (h : IsUnion s x u i₁ j₁) (h' : IsComposite u y z i j)
    (o : Fin β.numOpen) (ho : ∀ k, k = o)
    (hside : x.surface.side (.inr o) false = x.surface.side (.inr o) true ∨
      ∃ q ≠ .inl (Fin.natAdd γ.numOpen o), ∀ t,
        y.surface.side q t = y.surface.side (.inl (Fin.natAdd γ.numOpen o)) !t) :
    z.IsLeastAt k := by
  obtain ⟨h, -, hf⟩ := h
  obtain ⟨h', -, hf'⟩ := h'
  have H := h.isGluedAt hs.1 h' o ho
  have := hx.simplyConnectedSpace
  have := hy.simplyConnectedSpace
  have hz := H.simplyConnectedSpace
  refine ⟨hz, ?_⟩
  have hi₁ := h'.left.isEmbeddingFamily.comp h.left.isEmbeddingFamily
  have h₁ : hi₁.arcs '' s.flag k ⊆ z.surface.leastArcs := by
    refine image_subset_iff.2 fun c _ => hs.1.arcs_mem hi₁ (fun b l =>
      ⟨.inl (Fin.castAdd α.numOpen l), fun t => ?_⟩) SurfaceFamily.isFilling_leastArcs c
    exact ((h'.incoming _ b t).trans (congrArg (i b) (h.incoming_left l b t))).symm
  have h₂ := H.leastArcs_eq ?_
  · rw [hf', hf, image_union, h.left.isEmbeddingFamily.image_arcs_comp
      h'.left.isEmbeddingFamily hi₁ fun _ _ => rfl, h.right.isEmbeddingFamily.image_arcs_comp
      h'.left.isEmbeddingFamily H.left fun _ _ => rfl, hx.flag_eq, hy.flag_eq, union_assoc, ← h₂]
    exact union_eq_right.2 h₁
  · refine hside.imp (fun h => ?_) fun ⟨q, hq, h⟩ => ?_
    · exact congrArg H.left.mapParts h
    · obtain ⟨e, he⟩ := H.exists_eq (.inr q) (by simp) fun h => hq (Sum.inr_injective h)
      refine ⟨e, .inr fun t => ?_⟩
      rw [← H.side_apply, he, H.side_seam]
      exact congrArg H.right.mapParts (h t)

end StatementNotions.OpenModuli.FlaggedFamily

end
