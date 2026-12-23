/-
Plane charts of a bordism with a planar model.
-/
import Canon.Lemmas.Bordism.MorseModels
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.FiniteGeneration.CutSystem
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Plane charts of a bordism with a planar model

The standard disc and the standard pair of pants are bordisms with a planar embedding
`ι : W → ℂ`.  A cut system of such a bordism is drawn in the plane; this file carries the charts
of the drawing over to the bordism.

## Main results

* `BordismB.IsPlanarEmbedding.isPlaneChart`: a map `ε : ℝ × ℝ → W` whose composite with the
  planar embedding is an injective local diffeomorphism of the plane is a plane chart of `W`.
* `BordismB.IsPlanarEmbedding.exists_isPlaneChart`: an injective local diffeomorphism of the
  plane into the image of the planar embedding lifts to a plane chart of `W`.
* `BordismB.isLocalDiffeomorph_discChart`, `BordismB.range_discChart`: the plane onto an open
  round disc.
* `BordismB.isLocalDiffeomorph_graphChart`, `BordismB.injective_graphChart`,
  `BordismB.range_graphChart`: the plane onto the region between the graphs of two smooth
  functions over an open interval.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {ι : W.carrier → ℂ}

/-- A map of the plane into a bordism with a planar embedding `ι` is a plane chart as soon as
its composite with `ι` is an injective local diffeomorphism of the plane. -/
theorem IsPlanarEmbedding.isPlaneChart (h : W.IsPlanarEmbedding ι) {ε : ℝ × ℝ → W.carrier}
    (hε : Injective (ι ∘ ε)) (hd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (ι ∘ ε)) :
    Skein.IsPlaneChart (𝓡∂ 2) ε := by
  refine ⟨hε.of_comp, fun p => ?_⟩
  have hV : IsOpen (range (ι ∘ ε)) := hd.isOpen_range
  have hVr : range (ι ∘ ε) ⊆ range ι := range_comp_subset_range ε ι
  exact Manifold.isLocalDiffeomorphAt_of_comp_left h.1
    (h.isLocalDiffeomorphAt hV hVr (mem_range_self p)) (hd p)

/-- An injective local diffeomorphism `φ` of the plane into the image of a planar embedding `ι`
of a bordism lifts to a plane chart `ε` of the bordism: `ι ∘ ε = φ`, and the image of `ε` is the
preimage of the image of `φ`. -/
theorem IsPlanarEmbedding.exists_isPlaneChart (h : W.IsPlanarEmbedding ι) {φ : ℝ × ℝ → ℂ}
    (hφ : Injective φ) (hd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ φ)
    (hr : range φ ⊆ range ι) :
    ∃ ε : ℝ × ℝ → W.carrier, Skein.IsPlaneChart (𝓡∂ 2) ε ∧ (∀ p, ι (ε p) = φ p) ∧
      range ε = ι ⁻¹' range φ := by
  choose ε hε using fun p => hr (mem_range_self p)
  have hcomp : ι ∘ ε = φ := funext hε
  refine ⟨ε, h.isPlaneChart (by rw [hcomp]; exact hφ) (by rw [hcomp]; exact hd), hε, ?_⟩
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, (hε p).symm⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, h.1 ((hε p).trans hp)⟩

/-! ### The open round disc -/

/-- The plane onto the open disc of radius `r` about the origin of the complex plane: the point
`(x, y)` goes to `r (x + i y) / √(1 + x² + y²)`. -/
def discChart (r : ℝ) (p : ℝ × ℝ) : ℂ :=
  OpenPartialHomeomorph.univBall (0 : ℂ) r (Complex.equivRealProdCLM.symm p)

/-- The chart of the open disc is injective. -/
theorem injective_discChart (r : ℝ) : Injective (discChart r) := by
  intro p q hpq
  have h : Complex.equivRealProdCLM.symm p = Complex.equivRealProdCLM.symm q :=
    (OpenPartialHomeomorph.univBall (0 : ℂ) r).injOn (by simp) (by simp) hpq
  exact Complex.equivRealProdCLM.symm.injective h

/-- The image of the chart of the open disc of radius `r > 0` is that disc. -/
theorem range_discChart {r : ℝ} (hr : 0 < r) : range (discChart r) = Metric.ball 0 r := by
  rw [← OpenPartialHomeomorph.univBall_target (E := ℂ) (0 : ℂ) hr]
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact (OpenPartialHomeomorph.univBall (0 : ℂ) r).map_source (by simp)
  · intro hz
    refine ⟨Complex.equivRealProdCLM ((OpenPartialHomeomorph.univBall (0 : ℂ) r).symm z), ?_⟩
    simp only [discChart, ContinuousLinearEquiv.symm_apply_apply]
    exact (OpenPartialHomeomorph.univBall (0 : ℂ) r).right_inv hz

/-- The chart of the open disc of radius `r > 0` is a local diffeomorphism of the plane. -/
theorem isLocalDiffeomorph_discChart {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (discChart r) := by
  intro p
  have hsmooth : ContDiff ℝ ∞ (discChart r) :=
    (OpenPartialHomeomorph.contDiff_univBall (c := (0 : ℂ)) (r := r)).comp
      Complex.equivRealProdCLM.symm.contDiff
  have hinv : ContDiffOn ℝ ∞
      (fun z => Complex.equivRealProdCLM ((OpenPartialHomeomorph.univBall (0 : ℂ) r).symm z))
      (Metric.ball 0 r) :=
    Complex.equivRealProdCLM.contDiff.comp_contDiffOn
      (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := (0 : ℂ)) (r := r))
  refine ⟨{ toFun := discChart r
            invFun := fun z =>
              Complex.equivRealProdCLM ((OpenPartialHomeomorph.univBall (0 : ℂ) r).symm z)
            source := univ
            target := Metric.ball 0 r
            map_source' := fun q _ => by
              rw [← range_discChart hr]
              exact mem_range_self q
            map_target' := fun _ _ => mem_univ _
            left_inv' := fun q _ => by
              simp only [discChart]
              rw [(OpenPartialHomeomorph.univBall (0 : ℂ) r).left_inv (by simp)]
              simp
            right_inv' := fun z hz => by
              simp only [discChart, ContinuousLinearEquiv.symm_apply_apply]
              refine (OpenPartialHomeomorph.univBall (0 : ℂ) r).right_inv ?_
              rwa [OpenPartialHomeomorph.univBall_target (0 : ℂ) hr]
            open_source := isOpen_univ
            open_target := Metric.isOpen_ball
            contMDiffOn_toFun := hsmooth.contMDiff.contMDiffOn
            contMDiffOn_invFun := hinv.contMDiffOn }, mem_univ p, fun _ _ => rfl⟩

/-! ### The region between two graphs -/

/-- The line onto the open interval `(a, b)`: a smooth increasing map with smooth inverse, for
`a < b`. -/
def lineToIoo (a b : ℝ) : OpenPartialHomeomorph ℝ ℝ :=
  OpenPartialHomeomorph.univBall ((a + b) / 2) ((b - a) / 2)

/-- The map of the line onto an interval is defined on the whole line. -/
@[simp]
theorem lineToIoo_source (a b : ℝ) : (lineToIoo a b).source = univ :=
  OpenPartialHomeomorph.univBall_source _ _

/-- The image of the map of the line onto the interval `(a, b)`. -/
theorem lineToIoo_target {a b : ℝ} (hab : a < b) : (lineToIoo a b).target = Ioo a b := by
  rw [lineToIoo, OpenPartialHomeomorph.univBall_target _ (by linarith), Real.ball_eq_Ioo]
  congr 1 <;> ring

/-- The map of the line onto the interval `(a, b)` takes its values in the interval. -/
theorem lineToIoo_mem {a b : ℝ} (hab : a < b) (u : ℝ) : lineToIoo a b u ∈ Ioo a b := by
  rw [← lineToIoo_target hab]
  exact (lineToIoo a b).map_source (by simp)

/-- The map of the line onto an interval is smooth. -/
theorem contDiff_lineToIoo (a b : ℝ) : ContDiff ℝ ∞ (lineToIoo a b) :=
  OpenPartialHomeomorph.contDiff_univBall

/-- The inverse of the map of the line onto the interval `(a, b)` is smooth on the interval. -/
theorem contDiffOn_lineToIoo_symm {a b : ℝ} (hab : a < b) :
    ContDiffOn ℝ ∞ (lineToIoo a b).symm (Ioo a b) := by
  have h : ContDiffOn ℝ ∞ (OpenPartialHomeomorph.univBall ((a + b) / 2) ((b - a) / 2)).symm
      (Metric.ball ((a + b) / 2) ((b - a) / 2)) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm
  rw [← OpenPartialHomeomorph.univBall_target _ (by linarith : 0 < (b - a) / 2)] at h
  rw [← lineToIoo_target hab]
  exact h

/-- The plane onto the region of the complex plane between the graphs of `g₁` and `g₂` over the
interval `(a, b)`: the point `(u, v)` goes to the point with real part `x`, the image of `u`
under the map of the line onto `(a, b)`, and with imaginary part `g₁ x + (g₂ x - g₁ x) t`, where
`t` is the image of `v` under the map of the line onto `(0, 1)`. -/
def graphChart (a b : ℝ) (g₁ g₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (lineToIoo a b p.1,
    g₁ (lineToIoo a b p.1) + (g₂ (lineToIoo a b p.1) - g₁ (lineToIoo a b p.1)) * lineToIoo 0 1 p.2)

/-- The inverse of the chart of the region between two graphs. -/
def graphChartInv (a b : ℝ) (g₁ g₂ : ℝ → ℝ) (z : ℂ) : ℝ × ℝ :=
  ((lineToIoo a b).symm z.re, (lineToIoo 0 1).symm ((z.im - g₁ z.re) / (g₂ z.re - g₁ z.re)))

/-- The real part of a point of the chart of the region between two graphs. -/
@[simp]
theorem graphChart_re (a b : ℝ) (g₁ g₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    (graphChart a b g₁ g₂ p).re = lineToIoo a b p.1 := by
  simp [graphChart]

/-- The imaginary part of a point of the chart of the region between two graphs. -/
@[simp]
theorem graphChart_im (a b : ℝ) (g₁ g₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    (graphChart a b g₁ g₂ p).im = g₁ (lineToIoo a b p.1) +
      (g₂ (lineToIoo a b p.1) - g₁ (lineToIoo a b p.1)) * lineToIoo 0 1 p.2 := by
  simp [graphChart]

section Graph

variable {a b : ℝ} {g₁ g₂ : ℝ → ℝ}

/-- The chart of the region between two graphs takes its values in the region. -/
theorem graphChart_mem (hab : a < b) (hg : ∀ x ∈ Ioo a b, g₁ x < g₂ x) (p : ℝ × ℝ) :
    graphChart a b g₁ g₂ p ∈
      {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (g₁ z.re) (g₂ z.re)} := by
  have hx := lineToIoo_mem hab p.1
  have ht := lineToIoo_mem (zero_lt_one) p.2
  have hpos := hg _ hx
  refine ⟨by simpa using hx, ?_⟩
  rw [graphChart_re, graphChart_im]
  constructor
  · nlinarith [ht.1]
  · nlinarith [ht.2]

/-- The inverse of the chart of the region between two graphs is a left inverse. -/
theorem graphChartInv_graphChart (hab : a < b) (hg : ∀ x ∈ Ioo a b, g₁ x < g₂ x) (p : ℝ × ℝ) :
    graphChartInv a b g₁ g₂ (graphChart a b g₁ g₂ p) = p := by
  have hpos := hg _ (lineToIoo_mem hab p.1)
  have hne : g₂ (lineToIoo a b p.1) - g₁ (lineToIoo a b p.1) ≠ 0 := by linarith
  simp only [graphChartInv, graphChart_re, graphChart_im, add_sub_cancel_left]
  rw [mul_div_cancel_left₀ _ hne, (lineToIoo a b).left_inv (by simp),
    (lineToIoo 0 1).left_inv (by simp)]

/-- The inverse of the chart of the region between two graphs is a right inverse on the
region. -/
theorem graphChart_graphChartInv (hab : a < b) {z : ℂ}
    (hz : z ∈ {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (g₁ z.re) (g₂ z.re)}) :
    graphChart a b g₁ g₂ (graphChartInv a b g₁ g₂ z) = z := by
  obtain ⟨hre, him⟩ := hz
  have hpos : 0 < g₂ z.re - g₁ z.re := by linarith [him.1, him.2]
  have ht : (z.im - g₁ z.re) / (g₂ z.re - g₁ z.re) ∈ (lineToIoo 0 1).target := by
    rw [lineToIoo_target zero_lt_one]
    constructor
    · exact div_pos (by linarith [him.1]) hpos
    · rw [div_lt_one hpos]
      linarith [him.2]
  have hx : lineToIoo a b ((lineToIoo a b).symm z.re) = z.re :=
    (lineToIoo a b).right_inv (by rw [lineToIoo_target hab]; exact hre)
  apply Complex.ext
  · rw [graphChart_re]
    exact hx
  · rw [graphChart_im]
    simp only [graphChartInv]
    rw [hx, (lineToIoo 0 1).right_inv ht, mul_div_cancel₀ _ hpos.ne']
    ring

/-- The chart of the region between two graphs is injective. -/
theorem injective_graphChart (hab : a < b) (hg : ∀ x ∈ Ioo a b, g₁ x < g₂ x) :
    Injective (graphChart a b g₁ g₂) :=
  LeftInverse.injective (graphChartInv_graphChart hab hg)

/-- The image of the chart of the region between two graphs is that region. -/
theorem range_graphChart (hab : a < b) (hg : ∀ x ∈ Ioo a b, g₁ x < g₂ x) :
    range (graphChart a b g₁ g₂) =
      {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (g₁ z.re) (g₂ z.re)} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact graphChart_mem hab hg p
  · intro hz
    exact ⟨_, graphChart_graphChartInv hab hz⟩

/-- The region between the graphs of two functions which are continuous on an open interval is
open. -/
theorem isOpen_graphRegion (h₁ : ContinuousOn g₁ (Ioo a b)) (h₂ : ContinuousOn g₂ (Ioo a b)) :
    IsOpen {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (g₁ z.re) (g₂ z.re)} := by
  have hs : IsOpen (Complex.re ⁻¹' Ioo a b) := isOpen_Ioo.preimage Complex.continuous_re
  have hre : ContinuousOn Complex.re (Complex.re ⁻¹' Ioo a b) := Complex.continuous_re.continuousOn
  have him : ContinuousOn Complex.im (Complex.re ⁻¹' Ioo a b) := Complex.continuous_im.continuousOn
  have hc₁ : ContinuousOn (fun z : ℂ => z.im - g₁ z.re) (Complex.re ⁻¹' Ioo a b) :=
    him.sub (h₁.comp hre fun z hz => hz)
  have hc₂ : ContinuousOn (fun z : ℂ => g₂ z.re - z.im) (Complex.re ⁻¹' Ioo a b) :=
    (h₂.comp hre fun z hz => hz).sub him
  have h := (hc₁.isOpen_inter_preimage hs isOpen_Ioi (t := Ioi 0)).inter
    (hc₂.isOpen_inter_preimage hs isOpen_Ioi (t := Ioi 0))
  convert h using 1
  ext z
  simp only [mem_ofPred_eq, mem_Ioo, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos]
  tauto

/-- The chart of the region between the graphs of two functions which are smooth on the open
interval `(a, b)`, the first below the second, is a local diffeomorphism of the plane. -/
theorem isLocalDiffeomorph_graphChart (hab : a < b) (h₁ : ContDiffOn ℝ ∞ g₁ (Ioo a b))
    (h₂ : ContDiffOn ℝ ∞ g₂ (Ioo a b)) (hg : ∀ x ∈ Ioo a b, g₁ x < g₂ x) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (graphChart a b g₁ g₂) := by
  intro p
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ => lineToIoo a b q.1 :=
    (contDiff_lineToIoo a b).comp contDiff_fst
  have ht : ContDiff ℝ ∞ fun q : ℝ × ℝ => lineToIoo 0 1 q.2 :=
    (contDiff_lineToIoo 0 1).comp contDiff_snd
  have hG₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => g₁ (lineToIoo a b q.1) :=
    h₁.comp_contDiff hx fun q => lineToIoo_mem hab q.1
  have hG₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => g₂ (lineToIoo a b q.1) :=
    h₂.comp_contDiff hx fun q => lineToIoo_mem hab q.1
  have hsmooth : ContDiff ℝ ∞ (graphChart a b g₁ g₂) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hx.prodMk (hG₁.add ((hG₂.sub hG₁).mul ht)))
  have hopen := isOpen_graphRegion h₁.continuousOn h₂.continuousOn
  have hre : ContDiffOn ℝ ∞ Complex.re
      {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (g₁ z.re) (g₂ z.re)} :=
    Complex.reCLM.contDiff.contDiffOn
  have him : ContDiffOn ℝ ∞ Complex.im
      {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (g₁ z.re) (g₂ z.re)} :=
    Complex.imCLM.contDiff.contDiffOn
  have hγ₁ : ContDiffOn ℝ ∞ (fun z : ℂ => g₁ z.re)
      {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (g₁ z.re) (g₂ z.re)} :=
    h₁.comp hre fun z hz => hz.1
  have hγ₂ : ContDiffOn ℝ ∞ (fun z : ℂ => g₂ z.re)
      {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (g₁ z.re) (g₂ z.re)} :=
    h₂.comp hre fun z hz => hz.1
  have hquot : ContDiffOn ℝ ∞ (fun z : ℂ => (z.im - g₁ z.re) / (g₂ z.re - g₁ z.re))
      {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (g₁ z.re) (g₂ z.re)} :=
    (him.sub hγ₁).div (hγ₂.sub hγ₁) fun z hz => by
      have := hz.2.1
      have := hz.2.2
      exact (by linarith : (0 : ℝ) < g₂ z.re - g₁ z.re).ne'
  have hinv : ContDiffOn ℝ ∞ (graphChartInv a b g₁ g₂)
      {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (g₁ z.re) (g₂ z.re)} := by
    refine ContDiffOn.prodMk ((contDiffOn_lineToIoo_symm hab).comp hre fun z hz => hz.1)
      ((contDiffOn_lineToIoo_symm zero_lt_one).comp hquot fun z hz => ?_)
    have hpos : 0 < g₂ z.re - g₁ z.re := by linarith [hz.2.1, hz.2.2]
    constructor
    · exact div_pos (by linarith [hz.2.1]) hpos
    · rw [div_lt_one hpos]
      linarith [hz.2.2]
  exact ⟨{ toFun := graphChart a b g₁ g₂
           invFun := graphChartInv a b g₁ g₂
           source := univ
           target := {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (g₁ z.re) (g₂ z.re)}
           map_source' := fun q _ => graphChart_mem hab hg q
           map_target' := fun _ _ => mem_univ _
           left_inv' := fun q _ => graphChartInv_graphChart hab hg q
           right_inv' := fun _ hz => graphChart_graphChartInv hab hz
           open_source := isOpen_univ
           open_target := hopen
           contMDiffOn_toFun := hsmooth.contMDiff.contMDiffOn
           contMDiffOn_invFun := hinv.contMDiffOn }, mem_univ p, fun _ _ => rfl⟩

end Graph

end BordismB
