/-
A monogon that the rest of the diagram crosses.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Excision
import Canon.Lemmas.MarkedSurface.DiskTangle.Monogon.Diagram
import Canon.Lemmas.MarkedSurface.DiskTangle.Monogon.Petal

/-!
# A monogon crossed by the rest of the diagram

A state sum vanishes on a diagram `K₀ ∪ C` whose loop `C` passes through a marked point `p` and
bounds a disc `B` with no other marked point, also when the rest `K₀` of the diagram passes
through the disc, crossing `C`, or starts from `p` into the disc.

The loop is made small.  A petal at `p` is a disc `E` in `B` bounded by an arc `γ` of `C` from
`p` and a crosscut `β` of `B` with the same end points, which meets `K₀` at most in `p`.  The
crosscut cuts `B` into the petal and a lens, and a sweep of the other arc of `C` across the lens
replaces the loop `C` by the loop `γ ∪ β`.  That loop bounds the petal, which is a monogon of
the new diagram.

## Main results

* `MarkedSurface.IsStateSum.monogon_of_crosses_of`: the statement for a state sum that is
  invariant under sweeps.
-/

open Topology Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S} {N : Set S → StateModule M}

/-- A state sum that is invariant under sweeps vanishes on a diagram `K₀ ∪ C` whose loop `C`
passes through the marked point `p` and bounds a disc with no other marked point, when the rest
`K₀` of the diagram crosses `C` at each common point other than `p`. -/
theorem IsStateSum.monogon_of_crosses_of (hN : IsStateSum M N)
    (hsweep : ∀ (B K₀ α β : Set S) (a b : S), IsSweep M B K₀ α β a b →
      (a ∉ M → ∃ U ∈ 𝓝 a, K₀ ∩ B ∩ U ⊆ {a}) → (b ∉ M → ∃ U ∈ 𝓝 b, K₀ ∩ B ∩ U ⊆ {b}) →
      N (K₀ ∪ α) = N (K₀ ∪ β))
    {B C K₀ : Set S} {p : S} (hB : IsDisk B C) (hBo : IsOpen (B \ C)) (hBM : B ∩ M = {p})
    (hp : p ∈ C) (hK₀ : IsClosed K₀) (hcross : ∀ x ∈ K₀ ∩ C, x ≠ p → CrossesAt K₀ C x)
    (hd : IsCurveDiagram M (K₀ ∪ C)) : N (K₀ ∪ C) = 0 := by
  have hpM : p ∈ M := (hBM.ge (mem_singleton p)).2
  have hfin : (K₀ ∩ C).Finite :=
    (isDiskTangle_of_crosses hB hBo hK₀ (finite_singleton p)
      (fun x hx hxF => hcross x hx hxF) hd).finite_inter
  -- a petal at `p` that the rest of the diagram does not enter
  obtain ⟨γ, β, E, b, hγ, hγC, hβ, hβB, hβC, hE, hEB, hEK⟩ := hB.exists_petal hp hK₀ hfin
  obtain ⟨α, -, hα, hαγ, hαγi, -⟩ :=
    hB.exists_isDisk_of_crosscut_of_subset hBo hγ hγC hβ hβB hβC
  have hγE : γ ⊆ E := fun x hx => hE.circle_subset_disc (Or.inl hx)
  have hβE : β ⊆ E := fun x hx => hE.circle_subset_disc (Or.inr hx)
  have hKγ : K₀ ∩ γ ⊆ {p} := fun x hx => hEK ⟨hγE hx.2, hx.1⟩
  have hKβ : K₀ ∩ β ⊆ {p} := fun x hx => hEK ⟨hβE hx.2, hx.1⟩
  have hd' : IsCurveDiagram M (K₀ ∪ (γ ∪ β)) :=
    IsCurveDiagram.union_petal hB hBo hBM hK₀ hcross hd hα hγ hαγ hαγi hβ hβB hβC hKγ hKβ
  -- the loop is swept onto the boundary of the petal, which is a monogon
  rw [IsStateSum.union_circle_eq_of_crosscut hsweep hB hBo hBM.le hK₀ hcross hd hγ hγC hβ hβB hβC
    hKγ hKβ (fun h => absurd hpM h) hd']
  refine hN.monogon _ hd' ⟨E, γ ∪ β, K₀, p, hE, hK₀, rfl, hEK, ?_, Or.inl hγ.left_mem⟩
  refine Subset.antisymm (fun x hx => hBM ▸ ⟨hEB hx.1, hx.2⟩) ?_
  rintro x rfl
  exact ⟨hγE hγ.left_mem, hpM⟩

end MarkedSurface
