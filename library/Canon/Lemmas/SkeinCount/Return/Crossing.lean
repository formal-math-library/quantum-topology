/-
The linking number is constant near a return crossing.
-/
import Canon.Geometry.SkeinCount.Crossing
import Canon.Lemmas.SkeinCount.ChainNumber
import Canon.Lemmas.SkeinCount.Return.Passing

/-!
# Return crossings

At a return crossing the boundary of a curve meets the returning chain in one point.  The curves
near it have one linking number.

## Main results

* `SkeinsOnBranes.IsReturnCrossing.exists_eventually_chainNumber_add_degree`.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes.IsReturnCrossing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {P Ω : Type*} [TopologicalSpace Ω]
  {time : P → ℝ} {curve : Ω → NodalMap E X} {γ : ℝ → P} {t : ℝ} {c : Ω}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- At a return crossing the boundary meets the returning chain in one point. -/
theorem exists_passesAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
    {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    {B : BraneFamily σ IM M} (h : IsReturnCrossing B time curve γ t c)
    (hhol : (curve c).IsHolomorphicOn J ((𝓡∂ 2).boundary _)) (hJt : (σ (time (γ t))).IsTamed J)
    (hJc : B.IsCompatible (time (γ t)) J) : ∃ p w, (curve c).PassesAt B (time (γ t)) J p w := by
  obtain ⟨-, p, hp, w, hw, hpw, hwu, htr, -, hm, hsurj⟩ := h
  have hint : ∀ q ∈ (𝓡∂ 2).interior (curve c).carrier, q ∉ ({p} : Set (curve c).carrier) := by
    rintro q hq rfl
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) q).1 hq hp
  have hret : ∀ q ∈ (𝓡∂ 2).boundary (curve c).carrier, ∀ w' ∉ range B.boundaryParam,
      (curve c).toFun q = B.chainMap (time (γ t)) w' → (q, w') = (p, w) := fun q hq w' hw' h => by
    by_cases hqp : q = p
    · subst hqp
      rw [hwu w' hw' h]
    · exact absurd ((htr.2.1 q ⟨hq, hqp⟩).1.2.2 w' h.symm) hw'
  refine ⟨p, w, htr.1, fun q hq m hqm => ?_, fun q hq => (htr.2.2 q ⟨hq, hint q hq⟩).1,
    fun q w' h hw' => ?_, hp, hw, hpw, fun m hqm => (hm m hqm).2, hret, hhol, hJt, hJc⟩
  · by_cases hqp : q = p
    · subst hqp
      exact (hm m hqm).1
    · exact (htr.2.1 q ⟨hq, hqp⟩).2 m hqm
  · rcases ModelWithCorners.isInteriorPoint_or_isBoundaryPoint (I := 𝓡∂ 2) q with hq | hq
    · exact (htr.2.2 q ⟨hq, hint q hq⟩).2 w' h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hret q hq w' hw' h)
      exact hsurj

/-- **The linking number is constant near a return crossing.** -/
theorem exists_eventually_chainNumber_add_degree [T2Space X]
    {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} (h : IsReturnCrossing B time curve γ t c)
    (hΩ : HasCurveTopology curve) (hdim : finrank ℝ E = 6) (κ : B.LinkingForm)
    (hhol : (curve c).IsHolomorphicOn J ((𝓡∂ 2).boundary _)) (hJt : (σ (time (γ t))).IsTamed J)
    (hJc : B.IsCompatible (time (γ t)) J) :
    ∃ K : ℤ, ∀ᶠ x : ℝ × Ω in 𝓝 (time (γ t), c), ∀ N, κ.IsBoundaryValue x.1 (curve x.2) N →
      (curve x.2).chainNumber B x.1 + N.degree = K := by
  obtain ⟨p, w, H⟩ := h.exists_passesAt hhol hJt hJc
  exact hΩ.exists_eventually_hitSum_add_degree hdim h.1.1 κ H

end SkeinsOnBranes.IsReturnCrossing

end
