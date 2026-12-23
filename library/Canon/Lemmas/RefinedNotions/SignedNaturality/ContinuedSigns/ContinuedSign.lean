/-
The triangles of families that converge have in the end the sign of the triangle in the limit.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.GoodSection
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.ChartLimit
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.MixedConvergence
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.MixedSetting
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.PathSign

/-!
# Continued triangles keep their signs

Let families over the triangle converge, with one derivative and up to the vertices, to a family
with which each of them is tamed.  Triangles of them that tend to one without kernel then have
eventually its sign: for the families between, the linearised equation is invertible along the
straight path between the sections.

## Main results

* `RefinedNotions.isChartLimit_mixedFamily`: the coefficients of the equations.
* `RefinedNotions.eventually_bijective_between`: the linearised equations.
* `RefinedNotions.eventually_triangleSign_eq`: the signs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis FarFloer.Signs
open FarFloer.ContactIndependence (triangleSections TriangleOrientation)
open FurtherTheory.FloerNaturality (ComeTogether)
open Supplements.TriangleRatio (Settles)

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (hstr : ∀ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)), ∀ q ∈ T,
    ∃ J₀ G, TorusChart.IsStraightening J₀ q T (TorusChart.coordIm d) G)
  {ι : Type*} {f : Filter ι} {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {K : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (h : ∀ n, AreTamedTogether Tα Tβ Tγ K₀ (K n))
  (hF : ComeTogether (f ×ˢ 𝓟 puncturedTriangle) (fun k => K k.1 k.2) fun k => K₀ k.2)

include hc hstr h hF in
/-- In a chart family the coefficients of the equations of the families between converge uniformly,
with one derivative. -/
theorem isChartLimit_mixedFamily [Nonempty ι] : IsChartLimit Φ ρ
    (fun k : ι × ℝ => mixedFamily K₀ (K k.1) k.2) (f ×ˢ (⊤ : Filter ℝ)) K₀ := by
  obtain ⟨n₀⟩ := ‹Nonempty ι›
  obtain ⟨M, γ, Z, hE⟩ := hc.exists_isEndReduction 0
  have hab := fun k : ι × ℝ => (h k.1).isPuncturedCoeff (P := EuclideanSpace ℝ (Fin 0)) hstr
    (contDiff_const (c := k.2)) hE hc
  have hab₀ := hab (n₀, 0)
  simp only [mixedFamily_of_nonpos le_rfl] at hab₀
  have hval : ∃ C ⊆ puncturedTriangle, IsCompact C ∧
      ∀ z ∈ puncturedTriangle, ∃ z' ∈ C, K₀ z = K₀ z' := by
    obtain ⟨C, hC, hCc, hv⟩ := (h n₀).exists_compact_values
    exact ⟨C, hC, hCc, fun z hz => (hv z hz).imp fun z' hz' => ⟨hz'.1, by
      simpa only [mixedFamily_of_nonpos le_rfl] using hz'.2 0⟩⟩
  exact ⟨⟨M + 1, hab₀, hab⟩, fun r hr ε hε => ComeTogether.eventually_coefficients_close
    (F := fun k : ι × ℝ => mixedFamily K₀ (K k.1) k.2) (comeTogether_mixedFamily h hval hF) hE hc
    (fun k x₀ => contDiffOn_coefficients_family ((h k.1).isSmoothTriangleFamily k.2) x₀)
    (fun x₀ => contDiffOn_coefficients_family (h n₀).left x₀) (fun k z hz => (h k.1).sq k.2 hz)
    (fun z hz => by simpa only [mixedFamily_of_nonpos le_rfl] using (h n₀).sq 0 hz)
    (0 : EuclideanSpace ℝ (Fin 0)) hr hε⟩

variable {u₀ : C(closedBall (0 : ℂ) 1, X)} {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p}
  (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u₀)
  (hb : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K₀) ξ₀))
include hp hp' hc hstr h hF hξ₀ hb

/-- **The linearised equations between are invertible**, along straight paths to sections that
converge. -/
theorem eventually_bijective_between
    {ξ : ι → Punctured.PuncturedSections d isSpaced_zero p} (hξ : Tendsto ξ f (𝓝 ξ₀)) :
    ∀ᶠ n in f, ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective
      (fderiv ℝ (triangleEquation (p := p) Φ (mixedFamily K₀ (K n) t))
        ((1 - t) • ξ₀ + t • ξ n)) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact Eventually.of_forall fun n => isEmptyElim n
  obtain ⟨r, hr, hle⟩ := exists_norm_rep_le_of_isTriangleSection hc hξ₀
  exact eventually_prod_principal_iff.1 (((isChartLimit_mixedFamily hc hstr h hF).comp (m := id)
    (tendsto_id'.2 (prod_mono le_rfl le_top))).eventually_bijective hp hp' hb hr hle
      (tendsto_segment hξ))

/-- **Continued triangles keep their signs.** -/
theorem eventually_triangleSign_eq
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
    {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {G : Set ↥(Tα ∩ Tβ)} (o : TriangleOrientation oab obc oac Jab Jbc Jac
      {K | IsTamedTriangleFamily Tα Tβ Tγ K} G) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tβ ∩ Tγ)
    (hv : v ∈ Tα ∩ Tγ) {ψ : TriangleClass Tα Tβ Tγ x y v}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {e : X → E}
    {T₀ T₁ : Set X} (he : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e)
    (hu₀ : u₀ ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K₀ ψ) (hs₀ : Settles (E := Fin d → ℂ) x y v u₀)
    (h0 : triangleEquation (p := p) Φ K₀ ξ₀ = 0) {u : ι → C(closedBall (0 : ℂ) 1, X)}
    (hu : Tendsto u f (𝓝 u₀))
    (hmem : ∀ᶠ n in f, u n ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (K n) ψ ∧
      Settles (E := Fin d → ℂ) x y v (u n)) :
    ∀ᶠ n in f, o.triangleSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) (K n) ψ (u n) =
      o.triangleSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩) K₀ ψ u₀ := by
  have hgood : ∀ {w : C(closedBall (0 : ℂ) 1, X)}, Settles (E := Fin d → ℂ) x y v w →
      ∀ {ζ : Punctured.PuncturedSections d isSpaced_zero p},
        IsTriangleSection Φ ρ (Punctured.rep ζ) w → Punctured.rep ζ ∈ triangleSections d :=
    fun hw _ hζ => rep_mem_triangleSections_of_triangle hc hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hζ
  rcases isEmpty_or_nonempty ι with _ | _
  · exact Eventually.of_forall fun n => isEmptyElim n
  -- the sections of the near triangles converge
  have hone : Tendsto (fun n : ι => (n, (1 : ℝ))) f (f ×ˢ ⊤) := tendsto_id.prodMk tendsto_top
  obtain ⟨ζ, hlim, hζ⟩ := ((isChartLimit_mixedFamily hc hstr h hF).comp hone).exists_tendsto_section
    hp hp' hb hc he hξ₀ h0 (fun n z hz => (h n).sq 1 (mem_puncturedTriangle_of_mem_ball hz)) hu
    (hmem.mono fun n hn => by
      simpa only [mixedFamily_of_one_le le_rfl] using ⟨⟨hn.1.1, hn.2.1, hn.1.2.2.2⟩, hn.2⟩)
  simp only [mixedFamily_of_one_le le_rfl] at hζ
  -- the path of families
  filter_upwards [hmem, hζ, eventually_bijective_between hp hp' hc hstr h hF hξ₀ hb hlim]
    with n ⟨hn, hs⟩ ⟨hζn, h0n⟩ hbn
  obtain ⟨M, γ, Z, hE⟩ := hc.exists_isEndReduction 0
  have key := triangleSign_eq_of_path o hp hp' (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (v := ⟨v, hv⟩)
    (ψ := ψ) hc (H := mixedFamily K₀ (K n)) ((h n).isPuncturedCoeff hstr contDiff_id hE hc)
    (continuousOn_univ.1 (continuousOn_familyTopology isOpen_univ (h n).contDiffOn_coefficients))
    (fun t => ⟨(h n).isTamedTriangleFamily t, (h n).exists_isTriangleSetting hstr hx hy hv t⟩)
    (u₀ := u₀) (u₁ := u n) (ξ₀ := ξ₀) (ξ₁ := ζ n)
  simp only [mixedFamily_of_nonpos le_rfl, mixedFamily_of_one_le le_rfl] at key
  exact key hu₀ hn hξ₀ hζn ⟨hgood hs₀ hξ₀, h0⟩ ⟨hgood hs hζn, h0n⟩ hbn

end RefinedNotions
