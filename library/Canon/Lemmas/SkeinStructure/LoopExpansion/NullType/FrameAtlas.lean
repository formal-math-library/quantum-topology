/-
The frame of a Y-clasper as an atlas.
-/
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.ClasperFrame
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.EdgeExchange

/-!
# The frame of a Y-clasper as an atlas

The charts of the node and of the three leaves form an atlas of one node and three leaves, the
edge at the slot `k` running to the leaf `k`, so what holds in atlases holds in frames.

## Main definitions

* `SkeinStructure.NullType.frameEnds`, `SkeinStructure.NullType.frameChart`: the incidences and
  the charts.

## Main results

* `SkeinStructure.NullType.IsYFrame.isAtlas`: the atlas.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- The edge `k` runs from the slot `k` of the node (`false`) to the leaf `k` (`true`). -/
def frameEnds : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3 ≃ Fin 3 × Bool where
  toFun := Sum.elim (fun k => (k, true)) (Sum.elim Fin.elim0 fun x => (x.2, false))
  invFun z := bif z.2 then Sum.inl z.1 else Sum.inr (Sum.inr (0, z.1))
  left_inv := by
    rintro (l | d | ⟨v, k⟩)
    · rfl
    · exact d.elim0
    · simp [Subsingleton.elim v 0]
  right_inv := by
    rintro ⟨k, _ | _⟩ <;> rfl

/-- The charts of a frame, by constituents. -/
def frameChart {M : Type*} (node : ℝ × ℂ → M) (leaf : Fin 3 → ℝ × ℂ → M) :
    Fin 3 ⊕ Fin 0 ⊕ Fin 1 → ℝ × ℂ → M :=
  Sum.elim leaf (Sum.elim Fin.elim0 fun _ => node)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {node : ℝ × ℂ → M} {leaf : Fin 3 → ℝ × ℂ → M} {twist : Fin 3 → Bool}

/-- **The frame is an atlas.** -/
theorem IsYFrame.isAtlas (h : IsYFrame o γ node leaf twist) :
    IsAtlas o γ (fun l : Fin 3 => leaf l '' stdAnnulus) (fun d : Fin 0 => d.elim0)
      (fun _ : Fin 1 => node '' stdDisc) (fun k : Fin 3 => node '' (slotRot k '' stdBand))
      frameEnds twist (frameChart node leaf) := by
  have hleaf : ∀ p ∈ stdOverlap, p ∈ leafDomain := fun p hp =>
    ⟨Or.inr (stdOverlap_subset_stdStrip hp),
      lt_of_lt_of_le (by linarith [hp.2.1]) (Complex.re_le_norm p.2)⟩
  have hnode : ∀ k, ∀ p ∈ stdOverlap, slotRot k p ∈ nodeDomain := fun k p hp =>
    Or.inr (mem_iUnion.2 ⟨k, p, stdOverlap_subset_stdStrip hp, rfl⟩)
  refine ⟨?_, ?_, fun l => rfl, fun d => d.elim0, fun v => rfl, ?_, ?_, h.notMem_leaf,
    fun _ => h.notMem_node, fun d => d.elim0⟩
  · rintro (l | d | v)
    exacts [h.smooth_leaf l, d.elim0, h.smooth_node]
  · rintro (l | d | v) p hp
    exacts [h.preserves_leaf l p hp, d.elim0, h.preserves_node p hp]
  · rintro (l | d | ⟨v, k⟩)
    · show node '' (slotRot l '' stdBand) = leaf l '' (slotRot 0 '' stdBand)
      rw [show slotRot 0 = id from funext slotRot_zero, image_id]
      ext y
      constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        have hr' := mem_stdOverlap_of_mem_stdBand hr
        exact ⟨stdFlip (twist l) r, stdFlip_mem_stdBand _ hr,
          ((h.meet l _ (hnode l r hr') _ (hleaf _ (stdOverlap_stdFlip_mem _ hr'))).2
            ⟨r, hr', rfl, rfl⟩).symm⟩
      · rintro ⟨q, hq, rfl⟩
        have hq' := mem_stdOverlap_of_mem_stdBand (stdFlip_mem_stdBand (twist l) hq)
        exact ⟨_, ⟨stdFlip (twist l) q, stdFlip_mem_stdBand _ hq, rfl⟩,
          (h.meet l _ (hnode l _ hq') q (hleaf q (mem_stdOverlap_of_mem_stdBand hq))).2
            ⟨_, hq', rfl, (stdFlip_stdFlip _ q).symm⟩⟩
    · exact d.elim0
    · rfl
  rintro (l | d | v) (l' | d' | v') p p' hp hp'
  any_goals (rename Fin 0 => e; exact e.elim0)
  · refine ⟨fun e => Or.inl ?_, ?_⟩
    · obtain ⟨rfl, rfl⟩ := h.eq_of_leaf l l' p hp p' hp' e
      exact ⟨rfl, rfl⟩
    · rintro (⟨e, rfl⟩ | ⟨x, y, hxy, he, hx, hy, -⟩)
      · rw [e]
      · rw [endConstituent_eq_inl_iff] at hx hy
        subst hx hy
        exact absurd (congrArg Sum.inl (show l = l' from he)) hxy
  · refine ⟨fun e => Or.inr ⟨Sum.inl l, Sum.inr (Sum.inr (v', l)), by simp, rfl, rfl, rfl, ?_⟩,
      ?_⟩
    · obtain ⟨r, hr, rfl, rfl⟩ := (h.meet l p' hp' p hp).1 e.symm
      refine ⟨stdFlip (twist l) r, stdOverlap_stdFlip_mem _ hr, (slotRot_zero _).symm, ?_⟩
      show slotRot l r = slotRot l (stdFlip (twist l) (stdFlip (twist l) r))
      rw [stdFlip_stdFlip]
    · rintro (⟨e, -⟩ | ⟨x, y, -, he, hx, hy, q, hq, e, e'⟩)
      · exact absurd e (by simp)
      · obtain rfl := endConstituent_eq_inl_iff.1 hx
        rcases y with l'' | d'' | ⟨v'', k⟩
        · simp [endConstituent] at hy
        · exact d''.elim0
        · obtain rfl : l = k := he
          obtain rfl : p = q := e.trans (slotRot_zero q)
          exact ((h.meet l _ hp' _ hp).2 ⟨stdFlip (twist l) p, stdOverlap_stdFlip_mem _ hq, e',
            (stdFlip_stdFlip _ p).symm⟩).symm
  · refine ⟨fun e => Or.inr ⟨Sum.inr (Sum.inr (v, l')), Sum.inl l', by simp, rfl, rfl, rfl, ?_⟩,
      ?_⟩
    · obtain ⟨r, hr, rfl, rfl⟩ := (h.meet l' p hp p' hp').1 e
      exact ⟨r, hr, rfl, (slotRot_zero _).symm⟩
    · rintro (⟨e, -⟩ | ⟨x, y, -, he, hx, hy, q, hq, e, e'⟩)
      · exact absurd e (by simp)
      · obtain rfl := endConstituent_eq_inl_iff.1 hy
        rcases x with l'' | d'' | ⟨v'', k⟩
        · simp [endConstituent] at hx
        · exact d''.elim0
        · obtain rfl : k = l' := he
          exact (h.meet k _ hp _ hp').2 ⟨q, hq, e, e'.trans (slotRot_zero _)⟩
  · obtain rfl := Subsingleton.elim v v'
    refine ⟨fun e => Or.inl ⟨rfl, h.injOn_node hp hp' e⟩, ?_⟩
    rintro (⟨-, rfl⟩ | ⟨x, y, hxy, he, hx, hy, -⟩)
    · rfl
    · exfalso
      rcases x with l | d | ⟨a, k⟩
      · simp [endConstituent] at hx
      · exact d.elim0
      · rcases y with l | d | ⟨a', k'⟩
        · simp [endConstituent] at hy
        · exact d.elim0
        · exact hxy (by rw [show k = k' from he, Subsingleton.elim a a'])

end SkeinStructure.NullType

end
