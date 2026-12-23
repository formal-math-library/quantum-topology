/-
The link of cores of a family of bands: level curves, band isotopies and the dependence on the
family.
-/
import Canon.Lemmas.Skein.FramedCurve
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.CurveFamily

/-!
# The cores of a framed link

A family of bands has a link of cores, `(Knot.FramedLink.ofBands b hb).toLink`.  A framed link
of the Skein theory is only the set swept out by its bands, so its cores are determined up to
isotopy, renumbering and reversal; and an isotopy of bands carries the cores along.

* `Skein.IsBandFamily.levelLink`: the link of the level curves `θ ↦ b i (θ / 2π, t i)` of a family
  of bands; `Skein.IsBandFamily.isotopic_levelLink`: any two systems of levels give isotopic links.
* `Skein.isotopic_ofBands_of_family`: the links of cores of the two ends of an isotopy of bands are
  isotopic.
* `Skein.IsBandFamily.unorientedEquivalent_ofBands_of_bandSet_eq`: two families of bands of
  Euclidean 3-space sweeping out the same set have links of cores that are equivalent as unoriented
  links with unnumbered components.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Knot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {b : Fin n → ℝ × ℝ → F}

/-- The velocity of the level curve `θ ↦ b (θ / 2π, t)` of a smooth map `b` of the plane. -/
theorem hasDerivAt_level {b : ℝ × ℝ → F} (hb : ContDiff ℝ ∞ b) (t θ : ℝ) :
    HasDerivAt (fun θ : ℝ => b (θ / (2 * Real.pi), t))
      ((2 * Real.pi)⁻¹ • fderiv ℝ b (θ / (2 * Real.pi), t) (1, 0)) θ := by
  have hline : HasDerivAt (fun r : ℝ => ((r / (2 * Real.pi), t) : ℝ × ℝ))
      (((2 * Real.pi)⁻¹, (0 : ℝ)) : ℝ × ℝ) θ := by
    have h1 : HasDerivAt (fun r : ℝ => r / (2 * Real.pi)) ((2 * Real.pi)⁻¹) θ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id θ).mul_const ((2 * Real.pi)⁻¹)
    exact h1.prodMk (hasDerivAt_const θ t)
  have h2 := ((hb.differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := ((θ / (2 * Real.pi), t) : ℝ × ℝ))).comp_hasDerivAt θ hline
  have e : (((2 * Real.pi)⁻¹, (0 : ℝ)) : ℝ × ℝ) = (2 * Real.pi)⁻¹ • ((1 : ℝ), (0 : ℝ)) := by
    simp
  rw [e, map_smul] at h2
  exact h2

namespace IsBandFamily

/-- The level curves of a family of bands: on the `i`-th band the closed curve
`θ ↦ b i (θ / 2π, t i)`, for levels `t i` in `[-1, 1]`.  For `t = 0` these are the cores of the
bands, for `t i = ± 1` edges. -/
def levelLink (hb : IsBandFamily 𝓘(ℝ, F) b) (t : Fin n → ℝ) (ht : ∀ i, |t i| ≤ 1) :
    Link 𝓘(ℝ, F) F n :=
  Link.ofContDiff (fun i θ => b i (θ / (2 * Real.pi), t i))
    (fun i => ((isBandFamily_iff_fderiv.1 hb).1 i).comp
      ((contDiff_id.div_const _).prodMk contDiff_const))
    (fun i θ => by
      have h := (isBandFamily_iff_fderiv.1 hb).2.1 i (θ / (2 * Real.pi)) (t i)
      have e : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
        field_simp
      simp only [e, h])
    (fun i θ => by
      have hb0 := isBandFamily_iff_fderiv.1 hb
      rw [(hasDerivAt_level (hb0.1 i) (t i) θ).deriv]
      intro h0
      have hpi : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
      have h1 : fderiv ℝ (b i) (θ / (2 * Real.pi), t i) ((1 : ℝ), (0 : ℝ)) = 0 :=
        (smul_eq_zero.1 h0).resolve_left hpi
      have h2 := hb0.2.2.1 i (θ / (2 * Real.pi)) (t i) (ht i) (a₂ := 0) (by rw [h1, map_zero])
      rw [Prod.mk_eq_zero] at h2
      exact one_ne_zero h2.1)
    (fun i j s s' h => by
      have hb0 := isBandFamily_iff_fderiv.1 hb
      obtain ⟨hij, -, k, hk⟩ := hb0.2.2.2 i j _ (t i) _ (t j) (ht i) (ht j) h
      refine ⟨hij, -k, ?_⟩
      have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
      have e : s' = s + k * (2 * Real.pi) := by
        field_simp at hk
        linarith
      rw [e]
      push_cast
      ring)

/-- The points of the level curves of a family of bands. -/
theorem levelLink_apply (hb : IsBandFamily 𝓘(ℝ, F) b) (t : Fin n → ℝ) (ht : ∀ i, |t i| ≤ 1)
    (i : Fin n) (θ : ℝ) : hb.levelLink t ht i θ = b i (θ / (2 * Real.pi), t i) :=
  rfl

/-- The level curves at level `0` are the cores of the bands: the link of the framed link of the
family. -/
theorem levelLink_zero (hb : IsBandFamily 𝓘(ℝ, F) b) :
    hb.levelLink (fun _ => 0) (fun _ => by simp) = (FramedLink.ofBands b hb).toLink :=
  Link.ext fun _ _ => rfl

/-- The image of a level curve of a band is the image of the line of that level. -/
theorem range_levelLink (hb : IsBandFamily 𝓘(ℝ, F) b) (t : Fin n → ℝ) (ht : ∀ i, |t i| ≤ 1)
    (i : Fin n) : range (hb.levelLink t ht i) = range fun s : ℝ => b i (s, t i) := by
  ext x
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨θ / (2 * Real.pi), rfl⟩
  · rintro ⟨s, rfl⟩
    refine ⟨2 * Real.pi * s, ?_⟩
    rw [levelLink_apply]
    congr 2
    field_simp

/-- The level curves of a family of bands at two systems of levels are isotopic links: the
levels are moved along segments. -/
theorem isotopic_levelLink (hb : IsBandFamily 𝓘(ℝ, F) b) (t t' : Fin n → ℝ)
    (ht : ∀ i, |t i| ≤ 1) (ht' : ∀ i, |t' i| ≤ 1) :
    (hb.levelLink t ht).IsotopicB (hb.levelLink t' ht') := by
  have hb0 := isBandFamily_iff_fderiv.1 hb
  have hlev : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, |(1 - u) * t i + u * t' i| ≤ 1 := by
    intro u hu i
    have h1 := abs_le.1 (ht i)
    have h2 := abs_le.1 (ht' i)
    rw [abs_le]
    constructor <;> nlinarith [hu.1, hu.2]
  refine Link.isotopic_of_curveFamily _ _
    (fun u i θ => b i (θ / (2 * Real.pi), (1 - u) * t i + u * t' i)) (fun i => ?_)
    (fun u hu i => (hb.levelLink _ (hlev u hu)).periodic i)
    (fun u hu i θ => (hb.levelLink _ (hlev u hu)).deriv_ne_zero i θ)
    (fun u hu i j s s' h => (hb.levelLink _ (hlev u hu)).injective h)
    (fun i θ => by simp [levelLink_apply]) (fun i θ => by simp [levelLink_apply])
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ((p.2 / (2 * Real.pi), (1 - p.1) * t i + p.1 * t' i) : ℝ × ℝ) :=
    (contDiff_snd.div_const _).prodMk
      (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const))
  exact (hb0.1 i).comp h1

end IsBandFamily

/-- **An isotopy of bands carries the cores along.**  For a jointly smooth family of families of
bands, the links of cores of the families at `u = 0` and at `u = 1` are isotopic. -/
theorem isotopic_ofBands_of_family (Φ : ℝ → Fin n → ℝ × ℝ → F)
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, F) ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily 𝓘(ℝ, F) (Φ u)) :
    (Knot.FramedLink.ofBands (Φ 0) (hband 0 (by simp))).toLink.IsotopicB
      (Knot.FramedLink.ofBands (Φ 1) (hband 1 (by simp))).toLink := by
  refine Link.isotopic_of_curveFamily _ _ (fun u i θ => Φ u i (θ / (2 * Real.pi), 0))
    (fun i => ?_)
    (fun u hu i => ((hband u hu).levelLink (fun _ => 0) (fun _ => by simp)).periodic i)
    (fun u hu i θ => ((hband u hu).levelLink (fun _ => 0) (fun _ => by simp)).deriv_ne_zero i θ)
    (fun u hu i j s s' h => ((hband u hu).levelLink (fun _ => 0) (fun _ => by simp)).injective h)
    (fun i θ => rfl) (fun i θ => rfl)
  have h := contMDiff_iff_contDiff.1 (hΦ i)
  exact h.comp (contDiff_fst.prodMk ((contDiff_snd.div_const _).prodMk contDiff_const))

/-! ### The core link of a framed link in Euclidean 3-space -/

section Euclidean

open GaussLinking

variable {n : ℕ} {b b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **The cores of a framed link.**  Two families of bands in Euclidean 3-space sweeping out the
same set have the same cores up to isotopy, renumbering and reversal: their links of cores are
equivalent as unoriented links with unnumbered components.  The cores are moved to edges of the
bands, and the edges of the two families are the same curves. -/
theorem IsBandFamily.unorientedEquivalent_ofBands_of_bandSet_eq
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b') (h : bandSet b' = bandSet b) :
    (Knot.FramedLink.ofBands b hb).toLink.UnorientedEquivalent
      (Knot.FramedLink.ofBands b' hb').toLink := by
  obtain ⟨ε, τ, d, Θp, Θm, hτ, -, -, -, -, -, hP, -⟩ :=
    hb'.isEdgePresentation.exists_reparam hb (hb'.iUnion_range_annulus.trans h)
  have hτabs : ∀ i, |τ (ε.symm i)| ≤ 1 := fun i => by
    rcases hτ (ε.symm i) with hx | hx <;> rw [hx] <;> norm_num
  have h1 : (Knot.FramedLink.ofBands b hb).toLink.IsotopicB
      (hb.levelLink (fun i => τ (ε.symm i)) hτabs) := by
    rw [← hb.levelLink_zero]
    exact hb.isotopic_levelLink _ _ _ _
  have h3 : (hb'.levelLink (fun _ => 1) (fun _ => by simp)).IsotopicB
      (Knot.FramedLink.ofBands b' hb').toLink := by
    rw [← hb'.levelLink_zero]
    exact hb'.isotopic_levelLink _ _ _ _
  have h2 : (hb.levelLink (fun i => τ (ε.symm i)) hτabs).UnorientedEquivalent
      (hb'.levelLink (fun _ => 1) (fun _ => by simp)) := by
    refine Knot.Link.unorientedEquivalent_of_range_subset _ _ ε fun k => ?_
    rw [hb'.range_levelLink, hb.range_levelLink]
    rintro x ⟨s, rfl⟩
    refine ⟨Θp k s, ?_⟩
    have hk := hP k s
    simp only [edgeCurve] at hk
    have hk' := Knot.coords3_injective hk
    simp only [Equiv.symm_apply_apply]
    exact hk'.symm
  exact (h1.equivalent.unorientedEquivalent.trans h2).trans h3.equivalent.unorientedEquivalent

end Euclidean

end Skein
