/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.StraightenCrossing
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Diagram.ColumnCrossing
import Canon.Lemmas.Skein.Kauffman.PlateauIsotopic
import Canon.Lemmas.Skein.Kauffman.PlateauStandard
import Canon.Lemmas.Skein.Kauffman.StandardQuadruple
import Canon.Lemmas.Skein.Kauffman.SmoothingBands
import Canon.Lemmas.Skein.Kauffman.CrossingChangeBands
import Canon.Lemmas.Skein.Kauffman.ColumnSmoothing

/-!
# Every crossing of a diagram of a framed link is the crossing of a Kauffman quadruple

Let `D` be a plane diagram of the cores of a framed link `L` of `ℝ³`, with a code `P` placed on
it, and let `c` be a crossing of `P`.  Then `L` is isotopic to the first link of a Kauffman
quadruple whose second link has the plane diagram `D` with the crossing `c` changed, and whose
two smoothings have codes with fewer crossings than `P`.

The crossing is first straightened by an isotopy of the plane; a framed link over the
straightened diagram, isotopic to `L`, has plateau heights and a horizontal normal field near the
crossing; its thin bands are moved to the standard crossing by a vertical map; and the three
other links are obtained by replacing the strips of the crossing.

## Main results

* `Skein.KauffmanSphere.exists_isKauffmanQuadruple_of_isMarking`: the Kauffman quadruple of a
  crossing of a diagram of the cores.
-/

open scoped Manifold ContDiff Topology

open Diagram LinkPoly LinkPoly.KauffmanDescent

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- **Every crossing of a plane diagram of the cores of a framed link is the crossing of a
Kauffman quadruple.**  Let the framed link `L` be swept out by the bands `b`, let `D` be a plane
diagram of their cores with the code `P` placed on it, let `c` be a crossing of `P`, and let `D'`
be the plane diagram with the curves of `D` and the crossing under `c` changed.  Then there is a
Kauffman quadruple `(Lp, Lm, L0, Li)` with `L` isotopic to `Lp`, such that `D'` is a plane
diagram of the cores of bands sweeping out `Lm`, and `L0` and `Li` have codes with fewer
crossings than `P`. -/
theorem exists_isKauffmanQuadruple_of_isMarking {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) {L : FramedLink 𝓘(ℝ, E3) E3} (hL : (L : Set E3) = bandSet b)
    {P : PD} {o : P.Orientation} {D D' : PlaneDiagram n} {comp : P.Dart → Fin n}
    {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par) (hD : D.IsDiagramOf (coreLink b hb))
    (c : P.Crossing) (hc' : ∀ i t, D' i t = D i t)
    (hov' : ∀ i t, D'.IsOver i t ↔ (D.IsOver i t ↔ D i t ≠ D (comp (c, 0)) (par (c, 0)))) :
    ∃ Lp Lm L0 Li : FramedLink 𝓘(ℝ, E3) E3,
      IsKauffmanQuadruple (Manifold.Orientation.euclidean 3) Lp Lm L0 Li ∧ L.IsotopicB Lp ∧
      (∃ (bm : Fin n → ℝ × ℝ → E3) (hbm : IsBandFamily 𝓘(ℝ, E3) bm),
        (Lm : Set E3) = bandSet bm ∧ D'.IsDiagramOf (coreLink bm hbm)) ∧
      (∃ P0 : PD, IsCode L0 P0 ∧ P0.numCrossings < P.numCrossings) ∧
      ∃ Pi : PD, IsCode Li Pi ∧ Pi.numCrossings < P.numCrossings := by
  -- the two branches through the crossing, the upper one first
  obtain ⟨hx01, hne01⟩ := hm.2.1 c
  obtain ⟨i₁, i₂, θ₁, θ₂, hx, hne, hov, hxc⟩ : ∃ (i₁ i₂ : Fin n) (θ₁ θ₂ : ℝ),
      D i₁ θ₁ = D i₂ θ₂ ∧ ¬ SameParam i₁ i₂ θ₁ θ₂ ∧ D.IsOver i₁ θ₁ ∧
      D i₁ θ₁ = D (comp (c, 0)) (par (c, 0)) := by
    by_cases h : D.IsOver (comp (c, 0)) (par (c, 0))
    · exact ⟨_, _, _, _, hx01, hne01, h, rfl⟩
    · refine ⟨_, _, _, _, hx01.symm, fun h' => hne01 ?_, ?_, hx01.symm⟩
      · obtain ⟨h1, k, hk⟩ := h'
        exact ⟨h1.symm, -k, by push_cast; linarith⟩
      · exact by_contra fun h' => h ((D.isOver_xor' _ _ _ _ hx01 hne01).2 h')
  -- the crossing is straightened by an isotopy of the plane
  obtain ⟨ψ, D₁, x₀, ρ, v₁, v₂, σ, r₀, hψs, hψ0, hD₁, hov₁, hx₀, hρ, hv₁, hv₂, hσ, hr₀, hr₁, hr₂,
    hw₁, hw₂, hsep⟩ := D.exists_straighten_crossing hx hne
  have hDD : D.NumberedIsotopic D₁ := ⟨fun _ => id, fun _ => isCircleReparam_id,
    ⟨inferInstance, inferInstance, ψ, hψs, hψ0, funext fun p => (hD₁ p.1 p.2).symm⟩,
    fun i t => hov₁ i t⟩
  -- a framed link over the straightened diagram with plateaus at the crossing
  obtain ⟨F, z₀, η₀, hη₀, hF, hFL, hp₁, hp₂⟩ := exists_plateau_framedLink hb hL hD hDD hne
    ((hov₁ _ _).2 hov) hρ hv₁ hv₂ hσ hw₁ hw₂
  -- nothing else over the smaller square
  have hsep' : ∀ i θ, |D₁ i θ 0 - x₀ 0| ≤ r₀ / 2 → |D₁ i θ 1 - x₀ 1| ≤ r₀ / 2 →
      ∃ (ϑ : ℝ) (k : ℤ), |ϑ| ≤ ρ / 2 ∧ ((i = i₁ ∧ θ = θ₁ + ϑ + k * (2 * Real.pi)) ∨
        (i = i₂ ∧ θ = θ₂ + ϑ + k * (2 * Real.pi))) := by
    intro i θ h0 h1
    obtain ⟨ϑ, k, hϑ, hcase⟩ := hsep i θ (h0.trans (by linarith)) (h1.trans (by linarith))
    refine ⟨ϑ, k, ?_, hcase⟩
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hper : D₁ i (θ₁ + ϑ + k * (2 * Real.pi)) = D₁ i (θ₁ + ϑ) :=
        (D₁.periodic' i).int_mul k (θ₁ + ϑ)
      rw [hper, hw₁ ϑ hϑ] at h0
      have h0' : |v₁ * ϑ| ≤ r₀ / 2 := by simpa using h0
      rw [abs_mul, abs_of_pos hv₁] at h0'
      by_contra hcon
      push Not at hcon
      nlinarith
    · have hper : D₁ i (θ₂ + ϑ + k * (2 * Real.pi)) = D₁ i (θ₂ + ϑ) :=
        (D₁.periodic' i).int_mul k (θ₂ + ϑ)
      rw [hper, hw₂ ϑ hϑ] at h1
      have h1' : |σ * v₂ * ϑ| ≤ r₀ / 2 := by simpa using h1
      rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hv₂] at h1'
      by_contra hcon
      push Not at hcon
      nlinarith
  -- the thin bands of this framed link, moved to the standard crossing
  obtain ⟨w, b₁, hb₁, L₁, hw, hL₁, hL₁F, hs, hside, hball⟩ :=
    exists_isStandardCrossing_of_plateau F hF (x₀ := x₀) (z₀ := z₀) (ρ := ρ / 2) (r₀ := r₀ / 2)
      hη₀ hv₁ hv₂ hσ (by positivity) (by nlinarith) (by nlinarith) hp₁ hp₂ hsep'
  have hLL₁ : L.IsotopicB L₁ := Relation.EqvGen.symm _ _ (Quotient.exact (hL₁F.trans hFL))
  -- the bands of the three other links
  obtain ⟨bm, hbm, hsetm, hmo, hmu, hprojm, houtm, hinm, -⟩ := exists_bands_of_crossingChange hs
  obtain ⟨n0, b0, hb0, hset0, hcar0, -⟩ := exists_bands_of_smoothing hs hside
    (T := zeroSmoothing) (C := zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨n1, b1, hb1, hset1, hcar1, -⟩ := exists_bands_of_smoothing hs hside
    (T := inftySmoothing) (C := inftyArcs) (Or.inr ⟨rfl, rfl⟩)
  refine ⟨L₁, ⟨bandSet bm, n, bm, hbm, rfl⟩, ⟨bandSet b0, n0, b0, hb0, rfl⟩,
    ⟨bandSet b1, n1, b1, hb1, rfl⟩,
    isKauffmanQuadruple_of_isStandardCrossing hs hball hbm hmo hmu hL₁ rfl hsetm hset0 hset1,
    hLL₁, ⟨bm, hbm, rfl, ?_⟩, ?_⟩
  · -- the diagram with the crossing changed
    obtain ⟨P₁, o₁, comp₁, par₁, c₁, hm₁, hc₁⟩ := hs.exists_isMarking
    obtain ⟨D₁', hfun, hovD, -⟩ := hm₁.exists_crossingChange c₁
    have hproj' : D₁'.IsProjectionOf (coreLink bm hbm) := by
      refine ⟨fun i t => ?_, fun i j s t hst hne' => ?_⟩
      · rw [hfun, hs.proj.1]
        exact (hprojm i _).symm
      · rw [hfun, hfun] at hst
        rw [hovD, hc₁, hs.lt_crossingChange_iff hbm houtm hinm hst hne',
          hs.proj.2 i j s t hst hne']
    have hvq : vertProj (!₂[x₀ 0, x₀ 1, z₀] : E3) = x₀ := by
      ext k
      fin_cases k <;> simp [vertProj]
    have hiso : D'.NumberedIsotopic D₁' := by
      refine ⟨fun _ => id, fun _ => isCircleReparam_id,
        ⟨inferInstance, inferInstance, ψ, hψs, hψ0, funext fun p => ?_⟩, fun i t => ?_⟩
      · show ψ 1 (D' p.1 (id p.2)) = D₁' p.1 p.2
        rw [hfun, hD₁, hc', id]
      · show D₁'.IsOver i t ↔ D'.IsOver i t
        rw [hovD, hov', hov₁, hc₁, hvq, ← hx₀, hD₁, hxc]
        exact iff_congr Iff.rfl ((ψ 1).injective.ne_iff)
    exact hiso.symm.isDiagramOf hproj'.isDiagramOf
  · -- the two smoothings
    obtain ⟨P₁, o₁, comp₁, par₁, c₁, hm₁, hc₁⟩ := hs.exists_isMarking
    obtain ⟨β, D0, D1, o0, o1, hD0, hP0, hD1, hP1⟩ := exists_presents_resolve_of_column hs.proj
      hm₁ c₁ hs.pos_fst hs.pos_snd hc₁ hs.carrier_inter_column hcar0 hcar1
    have hnum : P₁.numCrossings = P.numCrossings := by
      rw [hm₁.numCrossings_eq, hm.numCrossings_eq, hDD.crossingNumber_eq]
    have hlt : ∀ β' : Bool, (P₁.resolve c₁ β').numCrossings < P.numCrossings := fun β' => by
      have := P₁.numCrossings_resolve_add_one c₁ β'
      omega
    exact ⟨⟨_, ⟨n0, b0, hb0, o0, rfl, D0, hP0, hD0.isDiagramOf⟩, hlt β⟩,
      ⟨_, ⟨n1, b1, hb1, o1, rfl, D1, hP1, hD1.isDiagramOf⟩, hlt !β⟩⟩

end KauffmanSphere

end Skein
