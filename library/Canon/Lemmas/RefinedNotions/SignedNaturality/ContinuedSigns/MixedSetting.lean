/-
The equation of a triangle for the families between two that are tamed together.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.MixedFamily
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.NearbySigns
import Canon.Lemmas.FurtherProofs.LightFloer.FloerApplications.Signs.Transport.TamedStraightening

/-!
# The equation of a triangle for mixed families

The families between two that are tamed together take all their values on one compact set of the
triangle, also when the paths in the ends differ.  So in every chart family along a triangle they
have coefficients that are smooth in the weight, and each of them is a setting for the signs of
triangles.

## Main results

* `RefinedNotions.AreTamedTogether.exists_compact_values`: the compact set.
* `RefinedNotions.AreTamedTogether.isPuncturedCoeff`: the coefficients.
* `RefinedNotions.AreTamedTogether.exists_isTriangleSetting`: the setting.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Scaling FloerAnalysis.Orientation
open FarFloer.Signs (IsTriangleSetting)

noncomputable section

namespace RefinedNotions.AreTamedTogether

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (h : AreTamedTogether Tα Tβ Tγ K K')
include h

/-- The families between take all their values on one compact set of the triangle. -/
theorem exists_compact_values : ∃ C ⊆ puncturedTriangle, IsCompact C ∧
    ∀ z ∈ puncturedTriangle, ∃ z' ∈ C, ∀ t,
      mixedFamily K K' t z = mixedFamily K K' t z' := by
  obtain ⟨R, L, L', hL, hL'⟩ := h.ends
  obtain ⟨C, hC, hCc, hv⟩ := FurtherNotions.UnbrokenTriangles.exists_compact_values_moving
    (U := univ) (H := fun b => cond b K' K) (L := fun b => cond b L' L) (R := R) fun b _ => by
      cases b
      exacts [hL, hL']
  refine ⟨C, hC, hCc, fun z hz => ?_⟩
  obtain ⟨z', hz', e⟩ := hv z hz
  have e₀ : K z = K z' := e false (mem_univ _)
  have e₁ : K' z = K' z' := e true (mem_univ _)
  exact ⟨z', hz', fun t => funext fun q => by
    rw [h.mixedFamily_apply hz, h.mixedFamily_apply (hC hz'), e₀, e₁]⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  (hstr : ∀ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)), ∀ q ∈ T,
    ∃ J₀ G, TorusChart.IsStraightening J₀ q T (TorusChart.coordIm d) G)
include hstr

/-- **The coefficients** of the equation for the families between are smooth in the weight. -/
theorem isPuncturedCoeff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {τ : P → ℝ} (hτ : ContDiff ℝ ∞ τ) {x y v : X}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R T M : ℝ} {γ : ℝ → ℝ × ℝ}
    {Z : Set (ℝ × ℝ)} (hE : IsEndReduction Φ ρ R T M γ Z)
    (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) :
    Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ (M + 1)
      (triangleLead Φ fun c => mixedFamily K K' (τ c))
      (triangleZero Φ fun c => mixedFamily K K' (τ c)) := by
  obtain ⟨C, hC, hCc, hv⟩ := h.exists_compact_values
  refine hE.isPuncturedCoeff_of_compact hc isOpen_univ (fun x₀ => ?_)
    (fun c _ z hz => h.sq (τ c) hz) hCc hC
    (fun p hp _ => (hv _ (trianglePoint_mem hp)).imp fun z' hz' => ⟨hz'.1, fun c _ => hz'.2 _⟩)
    fun T hT c _ z hz q hq => ?_
  · exact (h.contDiffOn_coefficients x₀).comp
      (f := fun q : P × (ℂ × (Fin d → ℂ)) => (τ q.1, q.2))
      ((hτ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun q hq => ⟨mem_univ _, hq.2⟩
  · obtain ⟨J₀, G, hG⟩ := hstr T hT q hq
    obtain ⟨β, hβ, hiso⟩ := h.exists_form q
    have hsm : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ => mixedFamily K K' (τ c) z :=
      ⟨fun _ _ => h.sq (τ c) hz, (h.isSmoothTriangleFamily (τ c)).comp
        (contMDiff_const.prodMk contMDiff_snd).contMDiffOn fun _ _ => ⟨hz, mem_univ _⟩⟩
    exact FarFloer.Signs.exists_straightening_of_tamed' hG hsm
      (fun _ _ => (hβ (τ c) z hz).pos) (hiso T hT hq)

/-- **Each of the families between is a setting** for the signs of triangles. -/
theorem exists_isTriangleSetting {x y v : X} (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tβ ∩ Tγ)
    (hv : v ∈ Tα ∩ Tγ) (t : ℝ) :
    ∃ Jab Jbc Jac, IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac (mixedFamily K K' t) := by
  obtain ⟨Jab, Jbc, Jac, R, -, hab, hbc, hac, hend⟩ :=
    (h.isTamedTriangleFamily t).exists_endPaths
  refine ⟨Jab, Jbc, Jac, hx, hy, hv, hab.1, hbc.1, hac.1, h.isSmoothTriangleFamily t,
    fun z hz => h.sq t hz, ⟨R, fun q hq hR => (hend q.1 hq.1 q.2 hR).1, fun q hq hR => ?_,
      fun q hq hR => (hend q.1 hq.1 q.2 hR).2.2⟩, fun Φ Ψ V W ρ R' hc => ?_⟩
  · simpa using (hend q.1 hq.1 (-q.2) (neg_le_neg hR)).2.1
  · obtain ⟨M, γ, Z, hE⟩ := hc.exists_isEndReduction 0
    exact ⟨M + 1, h.isPuncturedCoeff hstr contDiff_const hE hc⟩

end RefinedNotions.AreTamedTogether
