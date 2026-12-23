/-
The signs of rotated triangles near a rigid one.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedTriangle
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.ChartCoefficients
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.SettledLimit

/-!
# Rotated triangles near a rigid one

Let families over the triangle, whose rotations are tamed, converge up to the vertices, and let
triangles of them converge to one without kernel of the limit.  In the end the rotated triangles
have the sign of the limit in rotated frames, times the factor by which two rotations change the
orientations of the normal forms at its ends.

## Main results

* `RefinedNotions.eventually_triangleSign_rotateTriangle_eq`: the signs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter SingularInstanton HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FloerAnalysis.Punctured (PuncturedSections rep)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (TriangleOrientation triangleSections)
open FurtherTheory.FloerNaturality (ComeTogether)
open FloerTheory.RectangleSigns
open Supplements.TriangleRatio (Settles)

noncomputable section

namespace RefinedNotions

variable {d : ℕ} [Fact ((1 : ℝ≥0∞) ≤ 4)] {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tγ ∩ Tα)}
  {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
  {Pab Pbc Pac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation Pab Tγ Tα} {obc : CoherentOrientation Pbc Tα Tβ}
  {oac : CoherentOrientation Pac Tγ Tβ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tγ ∩ Tα)}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The signs of rotated triangles** that converge to a rigid one. -/
theorem eventually_triangleSign_rotateTriangle_eq {ι : Type*} {l : Filter ι}
    {K : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hp : 2 < p) (hp' : p ≠ ⊤) (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R)
    (hF : F.ExtendsLocally) (hs : IsSignSystem s) (hins : IsNormalised s)
    (ht : IsTriangleSignSystem s sgn) (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (ho : ∀ L q g, o.sign (x := v) (y := x) (v := ⟨y, y.2.2, y.2.1⟩) (rotateClass ψ) L q g =
      triangleOrientationSign sgn (rotatedTriple F) v x y L q g) {κ : ℤ}
    (hκ : IsRotatedTriangleSign sgn ((rotatedTriple F).ab.angle v) ((rotatedTriple F).bc.angle x)
      ((rotatedTriple F).ac.angle y) κ)
    (hK₀ : IsSettledTriangleFamily Tα Tβ Tγ K₀) (hK : ∀ n, IsSettledTriangleFamily Tα Tβ Tγ (K n))
    (hK₀c : HasChartCoefficients Tα Tβ Tγ K₀) (hKc : ∀ n, HasChartCoefficients Tα Tβ Tγ (K n))
    (hlim : ComeTogether (l ×ˢ 𝓟 puncturedTriangle) (fun k => K k.1 k.2) fun k => K₀ k.2)
    (hk : ∀ n, rotateFamily (K n) ∈ 𝒦)
    (hK' : ∀ n, IsTamedTriangleFamily Tγ Tα Tβ (rotateFamily (K n)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {e : X → E}
    {T₀ T₁ : Set X} (he : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e)
    {u₀ : C(closedBall (0 : ℂ) 1, X)} (hu₀ : u₀ ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K₀ ψ)
    (hs₀ : Settles (E := Fin d → ℂ) (x : X) y v u₀) {ξ₀ : PuncturedSections d isSpaced_zero p}
    (hξ₀ : IsTriangleSection Φ ρ (rep ξ₀) u₀) (h0 : triangleEquation (p := p) Φ K₀ ξ₀ = 0)
    (hb : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K₀) ξ₀))
    {u : ι → C(closedBall (0 : ℂ) 1, X)} (hu : Tendsto u l (𝓝 u₀))
    (hmem : ∀ᶠ n in l, u n ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (K n) ψ ∧
      Settles (E := Fin d → ℂ) (x : X) y v (u n)) :
    ∀ᶠ n in l, o.triangleSign (x := v) (y := x) (v := ⟨y, y.2.2, y.2.1⟩) (rotateFamily (K n))
        (rotateClass ψ) (rotateTriangle (u n)) =
      κ * triangleOrientationSign sgn F x y v K₀ (triangleRep Φ K₀ (rep ξ₀)) (noBorder d) := by
  have hgood : ∀ {w : C(closedBall (0 : ℂ) 1, X)}, Settles (E := Fin d → ℂ) (x : X) y v w →
      ∀ {ζ : PuncturedSections d isSpaced_zero p}, IsTriangleSection Φ ρ (rep ζ) w →
        rep ζ ∈ triangleSections d :=
    fun hw _ hζ => rep_mem_triangleSections_of_triangle hc hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hζ
  have hv : (v : X) ∈ Tα ∩ Tγ := ⟨v.2.2, v.2.1⟩
  have h := hK₀c.isChartLimit hc hKc hlim
  have hsq : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : X) (t : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      K n z q (K n z q t) = -t := fun n z hz =>
    (hKc n).sq z (mem_puncturedTriangle_of_mem_ball hz)
  obtain ⟨ζ, hζ, hsec⟩ := h.exists_tendsto_section hp hp' hb hc he hξ₀ h0 hsq hu
    (hmem.mono fun n hn => ⟨⟨hn.1.1, hn.2.1, hn.1.2.2.2⟩, hn.2⟩)
  obtain ⟨r, hr, hle⟩ := exists_norm_rep_le_of_isTriangleSection hc hξ₀
  obtain ⟨R', -, hab⟩ := h.exists_isPuncturedCoeff
  filter_upwards [hmem, hsec, h.eventually_sign_noBorder_eq hp hp' hc hF hs hins ht x.2 y.2 hv
    hu₀.1 hξ₀ hK₀ hK (fun n => isRotatedFamily_rotateFamily (K n)) hK' (hgood hs₀ hξ₀) hr hle hb hζ]
    with n ⟨hn, hset⟩ ⟨hζn, hzero⟩ hsign
  have hf := hgood hset hζn
  obtain ⟨hfr, hsign⟩ := hsign hf
  obtain ⟨r', hr', hle'⟩ := exists_norm_rep_le_of_isTriangleSection hc hζn
  have hover := (hK n).isOverTriangle_of_section hp hp' hc (hab n) x.2 y.2 hv hn.1 hζn hf hr'
    fun q _ => hle' q
  rw [hn.2.1] at hover
  rw [← hsign]
  exact triangleSign_eq_rotated o (hk n) (ho _) hs hins ht hF (hK' n)
    (isRotatedFamily_rotateFamily (K n)) ((hK n).isTriangleFredholmFamily_scaling hF hover) hκ hn
    (rotateTriangle_mem_triangleModuli (hsq n) hn) rfl hover ((hK n).hasStructureEnds hover)
    (fun q hq => by
      have h := hζn.2 q hq
      rw [stripPoint_eq_stripMap]
      exact h.symm) (hKc n).sq
    (isTriangleLinearization_settledRep hp hp' hc (hab n) (hKc n).smooth (hKc n).sq hf
      ⟨r', hr', hle'⟩ hzero) hfr

end RefinedNotions

end
