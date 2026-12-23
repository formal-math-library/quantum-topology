import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLoopCharts
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.LoopTranslation
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphRange

/-!
# Translated families of loops

A family of loops is immersed in the lattices of a level as soon as one of its translates by a loop
over the ground field is immersed in the lattices of a larger level: this loop acts on lattices.

## Main results

* `SatakeTheory.MainEquivalence.isImmersion_windowPoint_of_mul`
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsSatake SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {N a b : ℕ} {A : CommAlgCat.{u} k} {v : LoopGroup k H k}
  {U : LoopGroup k H A}

/-- **A family of loops is immersed** as soon as a translate of it is. -/
theorem isImmersion_windowPoint_of_mul (hv : HasLevel (R := CommAlgCat.of k k) ρ a v)
    (hU : HasLevel ρ N U) (h : HasLevel ρ b (constantLoop k H A v * U)) (hb : N + a ≤ b)
    [hi : IsImmersion (windowPoint h)] : IsImmersion (windowPoint hU) := by
  let c : CommAlgCat.of k k ⟶ A := CommAlgCat.ofHom (Algebra.ofId k A)
  have hc : HasLevel ρ a (constantLoop k H A v) := hv.map (Algebra.ofId k A)
  let z : baseOver k k ⟶ graphAmbient ρ N b := graphPointOver hv hb
  have e : toBaseOver _ ≫ z = graphPointOver hc hb :=
    (congrArg (· ≫ z) (hom_baseOver_ext _ _)).trans (graphPointOver_pointsMap hv hb c)
  have key : loopPointOver hU ≫ graphTranslation ρ N z = loopPointOver h := by
    rw [comp_graphTranslation, e]
    exact graphPointOver_graphAct hc hU h hb
  have : IsImmersion ((loopPointOver hU).left ≫ (graphTranslation ρ N z).left) :=
    (congrArg (fun f => IsImmersion f.left) key).mpr hi
  exact IsImmersion.of_comp (loopPointOver hU).left (graphTranslation ρ N z).left

end SatakeTheory.MainEquivalence

end
