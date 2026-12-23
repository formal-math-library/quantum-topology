/-
All oriented data at a point have one element.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GermElement
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.Boxes

/-!
# The generator does not depend on the datum

A datum differs from one read in Morse coordinates by an orthogonal matrix `P`: root and vanishing
class both change by `det P = ±1`, so the elements of the stalk are equal.

## Main results

* `FarTopology.SkeinFloer.MorseCoordinates.element_eq`: the elements are equal.
-/

open CategoryTheory TopologicalSpace AlgebraicTopology Matrix Set Filter Topology

noncomputable section

namespace FarTopology.SkeinFloer

variable (K : Type) [Field K] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {L : PairData V} {k m l : ℕ} {c : ChartFamily L} {e : Fin L.halfDim ≃ Fin m ⊕ Fin k}
  {ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ} {z : c.crit}

namespace OrientedDatum

variable (D : OrientedDatum c e ν z)

/-- The generating function near the point. -/
theorem eventually_gen_eq : ∀ᶠ w in 𝓝 z.1.1, c.gen w = ∑ i, D.coord w i ^ 2 := by
  filter_upwards [c.isOpen_zeroSection.isOpenMap_subtype_val.image_mem_nhds
    (D.nhd.isOpen.mem_nhds D.mem)] with w hw
  obtain ⟨u, hu, rfl⟩ := hw
  exact D.gen_eq u hu

/-- It vanishes at the nearby critical points. -/
theorem eventually_coord_eq_zero :
    ∀ᶠ w in 𝓝 z.1.1, coordGradient c.gen w = 0 → D.coord w = 0 := by
  filter_upwards [c.isOpen_zeroSection.isOpenMap_subtype_val.image_mem_nhds
    (D.nhd.isOpen.mem_nhds D.mem)] with w hw
  obtain ⟨u, hu, rfl⟩ := hw
  exact fun h => D.coord_eq_zero ⟨u, h⟩ hu

end OrientedDatum

namespace MorseCoordinates

variable (M : MorseCoordinates c l m)

/-- **Every datum has the element of one in Morse coordinates.** -/
theorem element_eq (hz : z.1.1 ∈ M.chart.target)
    (hbox : ∀ N : Opens c.base, z.1 ∈ N → ∃ W : Opens c.base,
      z.1 ∈ W ∧ W ≤ N ∧ ∀ n, pointClasses K W n = ⊤)
    (D₀ D : OrientedDatum c e ν z) (h₀ : D₀.coord = M.coord) :
    D.element K = D₀.element K := by
  classical
  obtain ⟨P, -, hdet, hPY, N, hN, hsign⟩ := M.exists_isCoordSign z hz
    (D.analyticAt_coord _ D.mem) D.eventually_gen_eq D.eventually_coord_eq_zero
  have hsq : P.det ^ 2 = 1 := sq_eq_one_iff.2 hdet
  set ε : K := if P.det = 1 then 1 else -1
  have hε : P.det = 1 ∧ ε = 1 ∨ P.det = -1 ∧ ε = -1 := hdet.imp
    (fun h => ⟨h, if_pos h⟩) fun h => ⟨h, if_neg (by rw [h]; norm_num)⟩
  obtain ⟨W₀, hW₀⟩ := exists_completion (e := e) (Y := M.derivMatrix z.1.1) (fun v => by
    obtain ⟨a, ha⟩ := M.surjective _ hz v
    exact ⟨a, (M.derivMatrix_mulVec _ a).trans ha⟩)
  obtain ⟨h1, h2, h3⟩ := hasSplitting_inverse e hW₀
  have hroot : D.root ⟨z.1, D.mem⟩ = P.det * D₀.root ⟨z.1, D₀.mem⟩ := by
    rw [D.root_eq, D₀.root_eq, hPY, h₀, coordDerivMatrix_coord,
      ChartFamily.orientingRoot_mul h1 h2 h3]
    exact isUnit_iff_ne_zero.2 fun h => by simp [h] at hsq
  obtain ⟨W₁, hz₁, hW₁, hW₁', hroots⟩ := D₀.root_eq_mul D hsq hroot
  obtain ⟨N', hN', hN'o, hzN'⟩ := _root_.mem_nhds_iff.1 hN
  obtain ⟨W, hzW, hWN, hpc⟩ := hbox (W₁ ⊓ ⟨N', hN'o⟩) ⟨hz₁, hzN'⟩
  have h₁ : W ≤ D₀.nhd := (hWN.trans inf_le_left).trans hW₁
  have h₂ : W ≤ D.nhd := (hWN.trans inf_le_left).trans hW₁'
  exact D₀.element_eq_of_sign K W h₁ h₂ hzW hpc hε (fun w hw => hroots w (hWN hw).1)
    (hsign W (fun w hw => hN' (hWN hw).2) K ε hε (D₀.coordWithin h₁) (D.coordWithin h₂)
      (D₀.sum_sq_coordWithin h₁) (D.sum_sq_coordWithin h₂)
      (fun u => congrFun h₀ u.1.1) fun _ => rfl)

end MorseCoordinates

end FarTopology.SkeinFloer

end
