/-
The framing of a vertical band in Euclidean 3-space, by the double points of its projection.
-/
import Canon.Lemmas.Analysis.GaussLinking.VerticalTranslate
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.LinkingFunctional
import Canon.Lemmas.Skein.TrivialUnionLinking

/-!
# The framing of a vertical band in `ℝ³`

A band of Euclidean 3-space is *vertical* when its upper edge is its lower edge lifted by a
positive height.  The framing integral of such a band, the Gauss linking integral of its two
edges, is computed from the plane projection of an edge: it is `4π` times the signed number of
the double points of the projection, each counted with the sign of the determinant of the two
projected velocities, upper branch first.  For a band over a curve of constant height it is `0`.

Together with the linking functional of `ℝ³` at twelfth roots of unity this evaluates the
classes of vertically framed knots.

## Main results

* `Skein.framingIntegral_eq_gaussLinking`: the framing integral of a single band.
* `Skein.framingIntegral_of_vertical`: the framing integral of a vertical band by the double
  points of its projection.
* `Skein.framingIntegral_of_vertical_of_le`: it vanishes when no point of the lower edge is as
  high above another one as the band is tall.
* `Skein.gaussLinking_eq_zero_of_lt_of_le`: two closed curves separated by a horizontal plane
  are not linked.
* `Skein.totalLinkingIntegral_append_of_lt_of_le`: the total linking integral of two bands
  separated by a horizontal plane is the sum of their framing integrals.
* `Skein.linkingValue_of_totalLinkingIntegral`: the value of the linking functional on a framed
  link whose bands have total linking integral `4πz`.
-/

open scoped Manifold ContDiff
open GaussLinking

noncomputable section

namespace Skein

open Knot (coords3)

/-- The framing integral of a single band is the Gauss linking integral of its two edges. -/
theorem framingIntegral_eq_gaussLinking (b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    framingIntegral (fun _ : Fin 1 => b) =
      gaussLinking 1 (fun s => coords3 (b (s, 1))) fun s => coords3 (b (s, -1)) := by
  simp only [framingIntegral, Finset.univ_unique, Finset.sum_singleton]
  rfl

/-- **The framing of a vertical band by the double points of its projection.**  Let `b` be a
band of `ℝ³` whose lower edge is the closed curve `c`, of period `1` and class `C²`, and whose
upper edge is `c` lifted by `u > 0`.  Let `P` be a finite set of parameter pairs `(s, t)` such
that the point of parameter `s` lies on the vertical line through the point of parameter `t`,
containing one representative modulo the period of every such pair with the first point above
the second, with different lower points for different pairs, and suppose that at each pair the
plane projections of the two velocities are linearly independent and the difference of heights
is larger than `u`.  Then the framing integral of the band is `4π` times the sum over `P` of the
signs of the determinants of the projected velocities, upper branch first. -/
theorem framingIntegral_of_vertical {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → ℝ × ℝ × ℝ} {u : ℝ} (hlow : ∀ s, coords3 (b (s, -1)) = c s)
    (hup : ∀ s, coords3 (b (s, 1)) = c s + (0, 0, u)) (hc : ContDiff ℝ 2 c)
    (hp : Function.Periodic c 1) (P : Finset (ℝ × ℝ)) (hP : ∀ p ∈ P, planeDistSq c c p = 0)
    (hall : ∀ s t, planeDistSq c c (s, t) = 0 → 0 < heightDiff c c (s, t) →
      ∃ p ∈ P, (∃ m : ℤ, s = p.1 + m * 1) ∧ ∃ n : ℤ, t = p.2 + n * 1)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, (∃ n : ℤ, p.2 = q.2 + n * 1) → p = q)
    (htrans : ∀ p ∈ P, crossDet c c p ≠ 0) (hu0 : 0 < u)
    (hu : ∀ p ∈ P, u < heightDiff c c p) :
    framingIntegral (fun _ : Fin 1 => b) =
      4 * Real.pi * ∑ p ∈ P, Real.sign (crossDet c c p) := by
  have hne : ∀ s t, c s + ((0 : ℝ), (0 : ℝ), u) ≠ c t := by
    intro s t h
    have h1 : (c t).1 = (c s).1 := by rw [← h]; simp
    have h2 : (c t).2.1 = (c s).2.1 := by rw [← h]; simp
    have h3 : (c t).2.2 = (c s).2.2 + u := by rw [← h]; simp
    obtain ⟨p, hpP, ⟨m, hm⟩, n, hn⟩ := hall t s (by simp [planeDistSq, h1, h2])
      (by simp only [heightDiff]; linarith)
    have e1 : c t = c p.1 := by rw [hm]; exact (hp.int_mul m) p.1
    have e2 : c s = c p.2 := by rw [hn]; exact (hp.int_mul n) p.2
    have h4 := hu p hpP
    simp only [heightDiff] at h4
    rw [← e1, ← e2] at h4
    linarith
  rw [framingIntegral_eq_gaussLinking, funext hup, funext hlow,
    gaussLinking_symm zero_le_one ((hc.add contDiff_const).of_le (by norm_num))
      (hc.of_le (by norm_num)) hne]
  exact gaussLinking_add_vertical_eq_sum one_pos hc hp P hP hall hinj htrans hu0 hu

/-- **A vertical band over a level curve is untwisted.**  Let `b` be a band of `ℝ³` whose lower
edge is the closed curve `c`, of period `1` and class `C²`, and whose upper edge is `c` lifted
by `u`.  If no point of `c` lies as much as `u` above another point of `c`, as happens for a
curve of constant height and `u > 0`, the framing integral of the band is `0`. -/
theorem framingIntegral_of_vertical_of_le {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → ℝ × ℝ × ℝ} {u M : ℝ} (hlow : ∀ s, coords3 (b (s, -1)) = c s)
    (hup : ∀ s, coords3 (b (s, 1)) = c s + (0, 0, u)) (hc : ContDiff ℝ 2 c)
    (hp : Function.Periodic c 1) (hM : ∀ s t, (c s).2.2 - (c t).2.2 ≤ M) (hMu : M < u) :
    framingIntegral (fun _ : Fin 1 => b) = 0 := by
  have hne : ∀ s t, c s + ((0 : ℝ), (0 : ℝ), u) ≠ c t := by
    intro s t h
    have h3 : (c t).2.2 = (c s).2.2 + u := by rw [← h]; simp
    linarith [hM t s]
  rw [framingIntegral_eq_gaussLinking, funext hup, funext hlow,
    gaussLinking_symm zero_le_one ((hc.add contDiff_const).of_le (by norm_num))
      (hc.of_le (by norm_num)) hne]
  exact gaussLinking_add_vertical_eq_zero one_pos hc hc hp hp hM hMu

/-- **Curves separated by a horizontal plane are not linked.**  If every point of the closed
curve `c₁` lies below the level `h` and every point of the closed curve `c₂` at or above it, the
Gauss linking integrals of the two curves, in both orders, are `0`. -/
theorem gaussLinking_eq_zero_of_lt_of_le {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} (h₁ : ContDiff ℝ 2 c₁)
    (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ 1) (hp₂ : Function.Periodic c₂ 1) {h : ℝ}
    (hlt : ∀ s, (c₁ s).2.2 < h) (hle : ∀ t, h ≤ (c₂ t).2.2) :
    gaussLinking 1 c₁ c₂ = 0 ∧ gaussLinking 1 c₂ c₁ = 0 := by
  -- the first curve has a highest point
  have hcomp : IsCompact (Set.range fun s => (c₁ s).2.2) :=
    Function.Periodic.compact_of_continuous (fun s => by simp only [hp₁ s]) one_ne_zero
      (continuous_snd.comp (continuous_snd.comp h₁.continuous))
  obtain ⟨a, ⟨s₀, rfl⟩, ha⟩ := hcomp.exists_isGreatest (Set.range_nonempty _)
  have ha' : ∀ s, (c₁ s).2.2 ≤ (c₁ s₀).2.2 := fun s => ha ⟨s, rfl⟩
  have key : gaussLinking 1 c₁ c₂ = 0 := by
    have e : c₂ = fun t => c₂ t + ((0 : ℝ), (0 : ℝ), (-1 : ℝ)) + ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      funext t
      simp [add_assoc]
    rw [e]
    refine gaussLinking_add_vertical_eq_zero (M := (c₁ s₀).2.2 - h + 1) one_pos h₁
      (h₂.add contDiff_const) hp₁ (fun t => by simp only [hp₂ t]) (fun s t => ?_)
      (by linarith [hlt s₀])
    simp only [Prod.snd_add]
    linarith [ha' s, hle t]
  refine ⟨key, ?_⟩
  rw [← gaussLinking_symm zero_le_one (h₁.of_le (by norm_num)) (h₂.of_le (by norm_num))
    fun s t he => ?_]
  · exact key
  · have h3 : (c₁ s).2.2 = (c₂ t).2.2 := by rw [he]
    linarith [hlt s, hle t]

/-- The total linking integral of a single band is its framing integral. -/
theorem totalLinkingIntegral_fin_one (b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    totalLinkingIntegral (fun _ : Fin 1 => b) = framingIntegral fun _ : Fin 1 => b := by
  simp [totalLinkingIntegral, framingIntegral]

/-- **Two bands separated by a horizontal plane.**  If the band `b₁` of `ℝ³` lies at or above
the level `h` and the band `b₂` below it, the total linking integral of the two bands is the sum
of their framing integrals: the two knots are not linked. -/
theorem totalLinkingIntegral_append_of_lt_of_le {b₁ b₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb₁ : IsBandFamily (𝓡 3) fun _ : Fin 1 => b₁) (hb₂ : IsBandFamily (𝓡 3) fun _ : Fin 1 => b₂)
    {h : ℝ} (hle : ∀ p, h ≤ (coords3 (b₁ p)).2.2) (hlt : ∀ p, (coords3 (b₂ p)).2.2 < h) :
    totalLinkingIntegral (Fin.append (fun _ : Fin 1 => b₁) fun _ : Fin 1 => b₂) =
      framingIntegral (fun _ : Fin 1 => b₁) + framingIntegral fun _ : Fin 1 => b₂ := by
  have key : ∀ t t' : ℝ,
      gaussLinking 1 (edgeCurve (fun _ : Fin 1 => b₂) 0 t) (edgeCurve (fun _ : Fin 1 => b₁) 0 t')
          = 0 ∧
        gaussLinking 1 (edgeCurve (fun _ : Fin 1 => b₁) 0 t')
          (edgeCurve (fun _ : Fin 1 => b₂) 0 t) = 0 := fun t t' =>
    gaussLinking_eq_zero_of_lt_of_le (hb₂.contDiff_edgeCurve_apply 0 t ENat.LEInfty.out)
      (hb₁.contDiff_edgeCurve_apply 0 t' ENat.LEInfty.out)
      (fun s => hb₂.edgeCurve_add_one 0 t s) (fun s => hb₁.edgeCurve_add_one 0 t' s)
      (fun s => hlt (s, t)) fun s => hle (s, t')
  unfold totalLinkingIntegral framingIntegral
  simp only [Fin.sum_univ_castSucc, Finset.univ_unique, Finset.sum_singleton,
    edgeCurve_append_castSucc, edgeCurve_append_last, Fin.default_eq_zero]
  rw [(key (-1) 1).2, (key 1 (-1)).1, add_zero, zero_add]

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The value of the linking functional on a framed link of `ℝ³`: if the link is swept out by
`n` bands of total linking integral `4πz`, so that the link has total self-linking number `z`
modulo `4`, the value is `(-A² - A⁻²) ^ n * κ ^ (z mod 4)` with `κ = -A³`. -/
theorem linkingValue_of_totalLinkingIntegral {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamily (𝓡 3) b)
    {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b) {z : ℤ}
    (hz : totalLinkingIntegral b = 4 * Real.pi * z) :
    linkingValue R A 1 L =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ n *
        ((linkingUnit R A 1 : Rˣ) : R) ^ (z : ZMod 4).val := by
  unfold linkingValue
  rw [FramedLink.numComponents_eq hb hL, L.selfLinking_eq hb hL hz]

end Skein
