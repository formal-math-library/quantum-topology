/-
Classes which vanish on a surface vanish near it.
-/
import Mathlib.Topology.Homotopy.Product
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Canon.TopologicalTheories.Excision.SignClass

/-!
# Classes on the collar of a surface

A mod 2 class which vanishes on the loops in a surface vanishes on the loops in a collar of it,
since these can be moved along the collar to the surface.

## Main result

* `FarTopology.Excision.VanishesOn.range_collar`
-/

open Set Topology

namespace FarTopology.Excision

/-- Paths in a product are homotopic if their components are. -/
private theorem homotopic_of_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : X × Y} {p q : Path a b}
    (h : (p.map continuous_fst).Homotopic (q.map continuous_fst))
    (h' : (p.map continuous_snd).Homotopic (q.map continuous_snd)) : p.Homotopic q :=
  h.elim fun H => h'.elim fun H' => ⟨Path.Homotopic.prodHomotopy H H'⟩

variable {Y : Type*} [TopologicalSpace Y] {s : signClasses Y}

/-- **Classes vanish on a collar** if they vanish on the surface in its middle. -/
theorem VanishesOn.range_collar {S : Set Y} (hs : VanishesOn s S) {c : S × ℝ → Y}
    (hc : IsOpenEmbedding c) (hc0 : ∀ x, c (x, 0) = x) : VanishesOn s (range c) := by
  intro y γ hγ
  obtain ⟨⟨x, t⟩, rfl⟩ : y ∈ range c := hγ ⟨0, γ.source⟩
  obtain ⟨δ, rfl⟩ : ∃ δ : Path (x, t) (x, t), δ.map hc.continuous = γ := by
    choose f hf using fun u => hγ ⟨u, rfl⟩
    have h1 : c ∘ f = γ := funext hf
    exact ⟨⟨⟨f, hc.isInducing.continuous_iff.2 (h1 ▸ γ.continuous)⟩,
      hc.injective ((hf 0).trans γ.source), hc.injective ((hf 1).trans γ.target)⟩, Path.ext h1⟩
  -- move the loop along the collar to the surface
  let q : Path (x, t) (x, (0 : ℝ)) := (Path.refl x).prod (PathConnectedSpace.somePath t 0)
  let η : Path (x, (0 : ℝ)) (x, 0) := (δ.map continuous_fst).prod (.refl 0)
  have h1 : δ.Homotopic ((q.trans η).trans q.symm) := by
    refine homotopic_of_map ?_ (SimplyConnectedSpace.paths_homotopic _ _)
    rw [Path.map_trans, Path.map_trans]
    exact (Path.Homotopic.trans ⟨.transRefl _⟩ ⟨.reflTrans _⟩).symm
  have h2 : ((q.trans η).trans q.symm).map hc.continuous =
      ((q.map hc.continuous).trans (η.map hc.continuous)).trans (q.map hc.continuous).symm := by
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
  refine (s.2.1 (c (x, t)) _ _ (h1.map ⟨c, hc.continuous⟩)).trans
    ((congrArg _ h2).trans ((s.2.2.2 _ _ _ _).trans (hs _ _ ?_)))
  rintro _ ⟨u, rfl⟩
  show c ((δ u).1, 0) ∈ S
  rw [hc0]
  exact Subtype.coe_prop _

end FarTopology.Excision
