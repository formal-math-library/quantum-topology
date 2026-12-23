/-
Vertices modelled on vertical codes fill their ends at mirrors.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Members
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.MirrorEnds
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Shape
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.UngluedEnds

/-!
# Ends of modelled vertices

An isomorphism of two vertices modelled on vertical codes that keeps the parity carries a mirror
circle of one model to a mirror circle of the other, so the torus end there to a conjugate of a
torus end.  So when all other ends are glued, the first vertex fills its ends in the second.

## Main results

* `LowDimensionalTopology.Fibred.IsVerticalModel.fillsEnds`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Fibred

variable {G G' : Type} [Group G] [Group G'] {c c' : VerticalCode} {X : MarkedVertex G}
  {X' : MarkedVertex G'} {e : c.Group ≃* G} {e' : c'.Group ≃* G'}

/-- **Modelled vertices whose ends off the mirrors are glued fill their ends.** -/
theorem IsVerticalModel.fillsEnds (h : IsVerticalModel c X e) (h' : IsVerticalModel c' X' e')
    {glued : List ℕ} (hglue : ∀ k ∈ X.ends, k ∉ glued → ∃ j, c.full j = true ∧ c.endNum j 0 = k) :
    FillsEnds X X' glued := by
  intro ψ hψ k hk hne
  obtain ⟨j, hj, rfl⟩ := hglue k hk hne
  let Φ : c.Group ≃* c'.Group := e.trans (ψ.trans e'.symm)
  have hΦ : ∀ a, ψ (e a) = e' (Φ a) := fun a => by simp [Φ]
  have hp : ∀ a, MirrorGroup.parity _ (Φ a) = MirrorGroup.parity _ a := fun a => by
    rw [← h'.parity, ← hΦ, hψ, h.parity]
  have hind : ∀ p q : ℤ, (periph j : BorderedGroup c.1.1 c.1.2 c.numCircles c.orders c.invariants)
      ^ p * fibre ^ q = 1 → p = 0 ∧ q = 0 :=
    fun p q hpq => h.valid.shape.periph_fibre_indep (not_chained_of_full hj) hpq
  obtain ⟨j', i', d, hfull, -, hend⟩ := exists_mirrorCircle h.valid.shape.torsionFree
    h'.valid.shape.torsionFree Φ hp hj hind ⟨0, by rw [h.valid.shape.full_len j hj]; exact one_pos⟩
  obtain ⟨M, hM, y, hy⟩ := MarkedEnd.exists_actsBy (ψ := Φ.toMonoidHom)
    (m := (Sum.inl (verticalTorusEnd j) : MarkedEnd c.Group))
    (m' := (Sum.inl (verticalTorusEnd j') : MarkedEnd c'.Group))
    Φ.injective (injective_verticalTorusEnd hind)
    (injective_verticalTorusEnd fun p q hpq =>
      h'.valid.shape.periph_fibre_indep (not_chained_of_full hfull) hpq) d hend
  obtain ⟨m, hm, x, hx⟩ := h.torus j (not_chained_of_full hj)
  obtain ⟨m', hm', x', hx'⟩ := h'.torus j' (not_chained_of_full hfull)
  refine ⟨c'.endNum j' 0, (h'.mem_ends _).2
    (VerticalCode.endNum_zero_mem h'.valid (not_chained_of_full hfull)), M, ?_⟩
  rw [hm, hm']
  refine ⟨hM, ψ x * e' y * x'⁻¹, fun z => ?_⟩
  have hy' : Φ (verticalTorusEnd j z) = y * verticalTorusEnd j' (torusMap M z) * y⁻¹ := hy z
  rw [MulEquiv.coe_toMonoidHom, hx, map_mul, map_mul, map_inv, hΦ, hy', map_mul, map_mul, map_inv,
    hx']
  group

end LowDimensionalTopology.Fibred
