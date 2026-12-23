/-
The gluing step.
-/
import Canon.Lemmas.Kleinian.Gluing.Existence
import Canon.Lemmas.Manifold3.Pattern.Step.Assembly
import Canon.Lemmas.Manifold3.Pattern.Step.PairingInstance
import Canon.Lemmas.Manifold3.Pattern.Step.PairingMaps
import Canon.Lemmas.Manifold3.Pattern.Step.VertexGroup

/-!
# The gluing step

Realisations of the children are chosen, representatives of vertices and edges taken, the discs of
each pair of edges paired by an equivariant map and the gluing problem so posed solved.  The
realisation of the parent is then the assembly's.

## Main results

* `Manifold3.Pattern.gluingStep`: the children of an atoroidal tree of pieces being realised, so is
  its parent.
-/

open CoxeterExtension Set Hyperbolic Kleinian.Gluing

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

namespace Manifold3.Pattern

/-- **The gluing step.** -/
theorem gluingStep : GluingStep := by
  intro G _ F _ D σ hD V K N _ _ _ 𝒯 hat hR
  have R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x) :=
    fun x => (hR x).some
  by_cases hadj : ∀ x y, ¬ 𝒯.T.Adj x y
  · exact 𝒯.nonempty_realisation_of_forall_not_adj hadj R
  push Not at hadj
  obtain ⟨x, y, hxy⟩ := hadj
  obtain ⟨I, J, _, _, ⟨r⟩⟩ := 𝒯.exists_representatives
  obtain ⟨j₀, -, -⟩ := r.exists_edge x y hxy
  obtain ⟨f, hmapsTo, hinv, hcont, hqc, hf⟩ :=
    r.exists_maps hD R fun j => r.exists_pairing_map hD R j
  refine r.nonempty_realisation hD R f hat j₀ hmapsTo hinv hcont hqc
    (r.carries_of_equivariant hD R f hf) (fun i => 𝒯.fg_comap_keptGroup R _) fun hv ha hfg => ?_
  obtain ⟨sol, h⟩ := hv.exists_solution ha hfg
  refine ⟨sol, fun i => ?_⟩
  obtain ⟨Ψ, h₀, h₁, h₂, h₃⟩ := h i
  exact ⟨Ψ, h₀, h₁, fun u => by rw [h₂], fun t g hg => h₃ t g g.2 hg⟩

end Manifold3.Pattern

end
