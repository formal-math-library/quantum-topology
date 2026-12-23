/-
Subsets of a product that are locally graphs over the first factor.
-/
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Unions of graphs are étale over the base

A subset `S` of a product `X × Z` that is, near each of its points, the graph over an open subset
of `X` of a continuous map `X → Z` projects to `X` by a local homeomorphism
(`isLocalHomeomorph_fst_of_graph`).  This is how a surface immersed in the plane is given by
finitely many sheets, kept apart by a height function.
-/

open Set Topology

/-- Let `S` be a subset of `X × Z` such that every point of `S` lies in an open subset `W` of
`X × Z` for which `S ∩ W` is the graph of a continuous map `h : X → Z` over an open subset `U`
of `X`.  Then the first projection `S → X` is a local homeomorphism. -/
theorem isLocalHomeomorph_fst_of_graph {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {S : Set (X × Z)}
    (hS : ∀ p ∈ S, ∃ W : Set (X × Z), IsOpen W ∧ p ∈ W ∧ ∃ U : Set X, IsOpen U ∧
      ∃ h : X → Z, Continuous h ∧ ∀ q z, ((q, z) ∈ S ∧ (q, z) ∈ W) ↔ (q ∈ U ∧ z = h q)) :
    IsLocalHomeomorph fun m : S => m.1.1 := by
  refine IsLocalHomeomorph.mk _ fun m₀ => ?_
  obtain ⟨W, hWo, hpW, U, hUo, h, hh, hSW⟩ := hS m₀.1 m₀.2
  have hmem : ∀ q, q ∈ U → (q, h q) ∈ S := fun q hq => ((hSW q (h q)).2 ⟨hq, rfl⟩).1
  classical
  refine ⟨{ toFun := fun m => m.1.1
            invFun := fun q => if hq : q ∈ U then ⟨(q, h q), hmem q hq⟩ else m₀
            source := {m | m.1 ∈ W}
            target := U
            map_source' := fun m hm => ((hSW m.1.1 m.1.2).1 ⟨m.2, hm⟩).1
            map_target' := fun q hq => by
              simp only [dif_pos hq, mem_ofPred_eq]
              exact ((hSW q (h q)).2 ⟨hq, rfl⟩).2
            left_inv' := fun m hm => by
              have hm' := (hSW m.1.1 m.1.2).1 ⟨m.2, hm⟩
              simp only [dif_pos hm'.1]
              exact Subtype.ext (Prod.ext rfl hm'.2.symm)
            right_inv' := fun q hq => by simp only [dif_pos hq]
            open_source := hWo.preimage continuous_subtype_val
            open_target := hUo
            continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
            continuousOn_invFun := ?_ }, hpW, fun _ _ => rfl⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_induced_rng.2 ?_
  have hc : Continuous fun q : U => ((q : X), h q) :=
    continuous_subtype_val.prodMk (hh.comp continuous_subtype_val)
  refine hc.congr fun q => ?_
  simp only [Function.comp_apply, domRestrict_apply, dif_pos q.2]
