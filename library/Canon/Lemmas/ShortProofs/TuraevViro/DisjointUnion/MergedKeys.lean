/-
The keys and the numbering of a merged disjoint union.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumCircles

/-!
# Keys of merged disjoint unions

When two surfaces are merged by the keys of labels of their circles, the key of a vertex of the
union is its key in its part, and two merges of the same parts have the same numbering.

## Main results

* `ShortProofs.TuraevViro.IsSumSurface.circleKey_left`, `circleKey_right`: the keys.
* `ShortProofs.TuraevViro.exists_equiv_of_merge`: one numbering.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

open Function Set BordismB
open _root_.TuraevViro SurfaceTriangulation

variable {N N₁ N₂ : ClosedOrientedManifold 1} {reversed : Bool}
  {S : BordismB (ClosedOrientedManifold.empty 1) N}
  {S₁ : BordismB (ClosedOrientedManifold.empty 1) N₁}
  {S₂ : BordismB (ClosedOrientedManifold.empty 1) N₂} {ι ι₁ ι₂ : Type} {p : ι → N.carrier}
  {p₁ : ι₁ → N₁.carrier} {p₂ : ι₂ → N₂.carrier}
  {T : SurfaceTriangulation reversed S p} {T₁ : SurfaceTriangulation reversed S₁ p₁}
  {T₂ : SurfaceTriangulation reversed S₂ p₂}
  {q : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier}
  {i₁ : Fin T₁.triangulation.numVertices → Fin T.triangulation.numVertices}
  {i₂ : Fin T₂.triangulation.numVertices → Fin T.triangulation.numVertices}
  {j₁ : ι₁ → ι} {j₂ : ι₂ → ι} {ν₁ : N₁.carrier → N.carrier} {ν₂ : N₂.carrier → N.carrier}
  (h : IsSumSurface T T₁ T₂ q i₁ i₂ j₁ j₂)
  (hν₁ : ∀ y, q (Sum.inl (S₁.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₁ y))
  (hν₂ : ∀ y, q (Sum.inr (S₂.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₂ y))
  (hν : Surjective (Sum.elim ν₁ ν₂)) {π : N.carrier → ℕ}
  (hord : ∀ x y, i₁ x < i₂ y ↔ circleKey T₁ (π ∘ ν₁) x ≤ circleKey T₂ (π ∘ ν₂) y)

include h hν₁ hν₂ hν in
/-- The label of a vertex of the first part. -/
theorem IsSumSurface.circleLabel_left (a : Fin T₁.triangulation.numVertices) :
    circleLabel T π (i₁ a) = circleLabel T₁ (π ∘ ν₁) a := by
  by_cases hc : ∃ y, T.IsCirclePoint (stdSimplex.vertex (i₁ a)) y
  · obtain ⟨y, hy⟩ := hc
    rcases h.exists_of_vertex hν₁ hν₂ hν hy with ⟨a', ya, ha, he, rfl⟩ | ⟨b, _, _, he, _⟩
    · obtain rfl := h.triangulation.strictMono_left.injective he
      rw [circleLabel_of_isCirclePoint π hy, circleLabel_of_isCirclePoint _ ha]
      rfl
    · exact absurd he.symm (h.triangulation.ne a b)
  · rw [circleLabel, dif_neg hc, circleLabel, dif_neg]
    rintro ⟨y, hy⟩
    have hy' := h.isCirclePoint_left hν₁ hy
    rw [stdSimplex.map_vertex] at hy'
    exact hc ⟨_, hy'⟩

include h hν₁ hν₂ hν in
/-- The label of a vertex of the second part. -/
theorem IsSumSurface.circleLabel_right (b : Fin T₂.triangulation.numVertices) :
    circleLabel T π (i₂ b) = circleLabel T₂ (π ∘ ν₂) b := by
  by_cases hc : ∃ y, T.IsCirclePoint (stdSimplex.vertex (i₂ b)) y
  · obtain ⟨y, hy⟩ := hc
    rcases h.exists_of_vertex hν₁ hν₂ hν hy with ⟨a, _, _, he, _⟩ | ⟨b', yb, hb, he, rfl⟩
    · exact absurd he (h.triangulation.ne a b)
    · obtain rfl := h.triangulation.strictMono_right.injective he
      rw [circleLabel_of_isCirclePoint π hy, circleLabel_of_isCirclePoint _ hb]
      rfl
  · rw [circleLabel, dif_neg hc, circleLabel, dif_neg]
    rintro ⟨y, hy⟩
    have hy' := h.isCirclePoint_right hν₂ hy
    rw [stdSimplex.map_vertex] at hy'
    exact hc ⟨_, hy'⟩

include h hν₁ hν₂ hν hord in
/-- **The key in a merged union of a vertex of the first part.** -/
theorem IsSumSurface.circleKey_left (x : Fin T₁.triangulation.numVertices) :
    circleKey T π (i₁ x) = circleKey T₁ (π ∘ ν₁) x := by
  refine le_antisymm (Finset.sup_le fun c hc => ?_) (Finset.sup_le fun a ha => ?_)
  · rcases h.triangulation.cover c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [h.circleLabel_left hν₁ hν₂ hν]
      exact Finset.le_sup (f := circleLabel T₁ (π ∘ ν₁)) (Finset.mem_Iic.2
        (h.triangulation.strictMono_left.le_iff_le.1 (Finset.mem_Iic.1 hc)))
    · rw [h.circleLabel_right hν₁ hν₂ hν]
      exact (Finset.le_sup (f := circleLabel T₂ (π ∘ ν₂)) (Finset.mem_Iic.2 le_rfl)).trans
        (not_le.1 ((hord x b).not.1 (Finset.mem_Iic.1 hc).not_gt)).le
  · rw [← h.circleLabel_left hν₁ hν₂ hν]
    exact Finset.le_sup (f := circleLabel T π)
      (Finset.mem_Iic.2 (h.triangulation.strictMono_left.monotone (Finset.mem_Iic.1 ha)))

include h hν₁ hν₂ hν hord in
/-- **The key in a merged union of a vertex of the second part.** -/
theorem IsSumSurface.circleKey_right (y : Fin T₂.triangulation.numVertices) :
    circleKey T π (i₂ y) = circleKey T₂ (π ∘ ν₂) y := by
  refine le_antisymm (Finset.sup_le fun c hc => ?_) (Finset.sup_le fun b hb => ?_)
  · rcases h.triangulation.cover c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [h.circleLabel_left hν₁ hν₂ hν]
      exact (Finset.le_sup (f := circleLabel T₁ (π ∘ ν₁)) (Finset.mem_Iic.2 le_rfl)).trans
        ((hord a y).1 ((Finset.mem_Iic.1 hc).lt_of_ne (h.triangulation.ne a y)))
    · rw [h.circleLabel_right hν₁ hν₂ hν]
      exact Finset.le_sup (f := circleLabel T₂ (π ∘ ν₂)) (Finset.mem_Iic.2
        (h.triangulation.strictMono_right.le_iff_le.1 (Finset.mem_Iic.1 hc)))
  · rw [← h.circleLabel_right hν₁ hν₂ hν]
    exact Finset.le_sup (f := circleLabel T π)
      (Finset.mem_Iic.2 (h.triangulation.strictMono_right.monotone (Finset.mem_Iic.1 hb)))

/-- **One numbering**: two merges of the same two orders by one rule differ by an increasing
bijection. -/
theorem exists_equiv_of_merge {a b n n' : ℕ} {i : Fin a → Fin n} {j : Fin b → Fin n}
    {i' : Fin a → Fin n'} {j' : Fin b → Fin n'} (hi : StrictMono i) (hj : StrictMono j)
    (hi' : StrictMono i') (hj' : StrictMono j') (hb : Bijective (Sum.elim i j))
    (hb' : Bijective (Sum.elim i' j')) (hord : ∀ x y, i x < j y ↔ i' x < j' y) :
    ∃ σ : Fin n ≃ Fin n', StrictMono σ ∧ (∀ x, σ (i x) = i' x) ∧ ∀ y, σ (j y) = j' y := by
  let σ := (Equiv.ofBijective _ hb).symm.trans (Equiv.ofBijective _ hb')
  have hl : ∀ x, σ (i x) = i' x := fun x =>
    congrArg (Sum.elim i' j') ((Equiv.ofBijective _ hb).symm_apply_apply (Sum.inl x))
  have hr : ∀ y, σ (j y) = j' y := fun y =>
    congrArg (Sum.elim i' j') ((Equiv.ofBijective _ hb).symm_apply_apply (Sum.inr y))
  refine ⟨σ, fun u w huw => ?_, hl, hr⟩
  obtain ⟨x | x, rfl⟩ := hb.2 u <;> obtain ⟨y | y, rfl⟩ := hb.2 w <;>
    simp only [Sum.elim_inl, Sum.elim_inr, hl, hr] at huw ⊢
  · exact hi' (hi.lt_iff_lt.1 huw)
  · exact (hord x y).1 huw
  · refine lt_of_le_of_ne (not_lt.1 fun hl => huw.asymm ((hord y x).2 hl)) fun e => ?_
    exact Sum.inr_ne_inl (hb'.1 (a₁ := .inr x) (a₂ := .inl y) e)
  · exact hj' (hj.lt_iff_lt.1 huw)

end ShortProofs.TuraevViro
