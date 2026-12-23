/-
The fibres of the projection of a compact surface.
-/
import Canon.Lemmas.SurfaceKnot.Genericity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Fibres of the projection

At a time at which the projection is generic, at most three points of the surface lie over a
point of three-space; for a compact surface the fibres over nearby points lie near the fibre.

## Main results

* `SurfaceKnot.Family.IsRegularAt.fibre_finite`, `SurfaceKnot.Family.IsRegularAt.above_finite`:
  finiteness;
* `SurfaceKnot.Family.IsRegularAt.ncard_fibre_le`: at most three points;
* `SurfaceKnot.Family.eventually_fibre_subset`: nearby fibres lie near the fibre.
-/

noncomputable section

open Set Filter Topology

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ}

/-- Four points never share their projection at a regular time. -/
theorem IsRegularAt.exists_embedding_false (h : e.IsRegularAt t) {x : E3} (f : Fin 4 ↪ M)
    (hf : ∀ i, e.shadow t (f i) = x) : False :=
  h.no_quadruple f ⟨f.injective, fun i j => (hf i).trans (hf j).symm⟩

/-- The fibre over a point of three-space is finite at a regular time. -/
theorem IsRegularAt.fibre_finite (h : e.IsRegularAt t) (x : E3) :
    {d | e.shadow t d = x}.Finite := by
  by_contra hinf
  let g := Set.Infinite.natEmbedding _ hinf
  exact h.exists_embedding_false
    (f := (Fin.valEmbedding.trans g).trans (Function.Embedding.subtype _)) fun i => (g i).2

/-- At most three points lie over a point of three-space at a regular time. -/
theorem IsRegularAt.ncard_fibre_le (h : e.IsRegularAt t) (x : E3) :
    {d | e.shadow t d = x}.ncard ≤ 3 := by
  by_contra hlt
  have := (h.fibre_finite x).fintype
  have h4 : 4 ≤ Fintype.card {d | e.shadow t d = x} := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 4)
    (β := {d | e.shadow t d = x}) (by rwa [Fintype.card_fin])
  exact h.exists_embedding_false (f := g.trans (Function.Embedding.subtype _)) fun i => (g i).2

/-- The points above a point are finitely many at a regular time. -/
theorem IsRegularAt.above_finite (h : e.IsRegularAt t) (a : M) : (e.above t a).Finite :=
  (h.fibre_finite _).subset fun _ hd => hd.1

/-- The fibres over points near `x` lie in any neighbourhood of the fibre over `x`. -/
theorem eventually_fibre_subset [CompactSpace M] {x : E3} {N : Set M}
    (hN : ∀ d, e.shadow t d = x → N ∈ 𝓝 d) :
    ∀ᶠ y in 𝓝 x, ∀ d, e.shadow t d = y → d ∈ N := by
  have hcont : Continuous (e.shadow t) := proj.continuous.comp (e.continuous_toFun t)
  have hK : IsClosed (e.shadow t '' (interior N)ᶜ) :=
    ((isOpen_interior.isClosed_compl.isCompact).image hcont).isClosed
  have hx : x ∉ e.shadow t '' (interior N)ᶜ := by
    rintro ⟨d, hd, rfl⟩
    exact hd (mem_interior_iff_mem_nhds.2 (hN d rfl))
  filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy d hd
  by_contra hdN
  exact hy ⟨d, fun h => hdN (interior_subset h), hd⟩

/-- The surface at a time is compact. -/
theorem isCompact_surface [CompactSpace M] : IsCompact (e.surface t) :=
  isCompact_range (e.continuous_toFun t)

/-- The surface at a time is closed. -/
theorem isClosed_surface [CompactSpace M] : IsClosed (e.surface t) :=
  isCompact_surface.isClosed

end Family

end SurfaceKnot
