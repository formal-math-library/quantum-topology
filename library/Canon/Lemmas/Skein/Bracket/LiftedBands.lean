/-
The Kauffman bracket of framed links of Euclidean 3-space made of graphs over plane annuli.
-/
import Canon.Lemmas.Skein.Bracket.Value
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic
import Canon.Lemmas.Diagram.ClaspCode
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.OfLink

/-!
# Framed links lying over plane annuli

A family of pairwise disjoint embedded annuli `β i` of the plane and heights `h i` over them give
the bands `p ↦ (β i p, h i p)` of `ℝ³` (`Skein.heightBand`): graphs over plane annuli.  They are
untwisted and the link of their cores projects to an embedded plane curve, so the framed link
that they sweep out is a trivial link with the framing of the plane: its Kauffman bracket is
`(-A ^ 2 - A ^ (-2)) ^ n` (`Skein.FramedLink.bracket_eq_of_heightBand`).

## Main definitions and results

* `Skein.FramedLink.bracket_eq_bracketAt_of_isotopic`: the Kauffman bracket of a framed link with
  vanishing framing integral is the Kauffman state sum of any code without self-crossings of a
  link isotopic to the link of its cores.
* `Skein.heightBand`, `Skein.isBandFamily_heightBand`: the band over a plane annulus with given
  heights.
* `Skein.gaussLinking_edgeCurve_of_heightBand`, `Skein.gaussLinking_edgeCurve_of_apply_one_eq`: a
  band that is a graph over a plane annulus, or lies in a plane `y = y₀`, is untwisted.
* `Skein.FramedLink.bracket_eq_of_heightBand`: the Kauffman bracket of a framed link of graphs over
  plane annuli.
-/

open scoped Manifold ContDiff

open Set Diagram LinkPoly LinkPoly.KauffmanDescent Skein.KauffmanSphere GaussLinking

noncomputable section

namespace Skein

variable {R : Type*} [CommRing R]

/-- The Euclidean plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- **The bracket from a diagram of an isotopic link.**  If a framed link `K` of `ℝ³` is swept
out by bands with vanishing framing integral, and the link of the cores of the bands is isotopic
to a link whose vertical projection presents the code `P`, which has no crossing of a component
with itself, the Kauffman bracket of `K` is the Kauffman state sum of `P`. -/
theorem FramedLink.bracket_eq_bracketAt_of_isotopic (A : Rˣ) {K : FramedLink 𝓘(ℝ, E3) E3} {n : ℕ}
    {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b) (hK : (K : Set E3) = bandSet b)
    (hfr : framingIntegral b = 0) {L' : Knot.Link 𝓘(ℝ, E3) E3 n}
    (hiso : (coreLink b hb).IsotopicB L') {D : PlaneDiagram n} (hD : D.IsProjectionOf L') {P : PD}
    {o : P.Orientation} (hP : P.Presents o D) (hw : selfWrithe P = 0) :
    K.bracket A = bracketAt A P := by
  have hcode : IsCode K P := ⟨n, b, hb, o, hK, D, hP, L', hiso, hD⟩
  have hfr' : K.framing = 0 := K.framing_eq_of_framingIntegral_eq hb hK (z := 0) (by simp [hfr])
  rw [FramedLink.bracket_eq_of_isCode A hcode, hfr', hw, sub_zero, zpow_zero, Units.val_one,
    one_mul]

/-- The Gauss linking integral of two curves lying in one plane `y = k` vanishes. -/
theorem gaussLinking_eq_zero_of_snd_fst_eq_const {T k : ℝ} {c₁ c₂ : ℝ → ℝ × ℝ × ℝ}
    (hc₁ : ∀ s, (c₁ s).2.1 = k) (hc₂ : ∀ t, (c₂ t).2.1 = k) : gaussLinking T c₁ c₂ = 0 := by
  have hder : ∀ {c : ℝ → ℝ × ℝ × ℝ}, (∀ s, (c s).2.1 = k) → ∀ s, (deriv c s).2.1 = 0 := by
    intro c hc s
    by_cases h : DifferentiableAt ℝ c s
    · have h₁ : HasDerivAt (fun τ => (c τ).2.1) (deriv c s).2.1 s := h.hasDerivAt.snd.fst
      have h₂ : (fun τ => (c τ).2.1) = fun _ => k := funext hc
      rw [h₂] at h₁
      exact h₁.unique (hasDerivAt_const s k)
    · rw [deriv_zero_of_not_differentiableAt h]
      rfl
  have h : ∀ s t, gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t) = 0 := by
    intro s t
    simp [gaussIntegrand, det3, hder hc₁ s, hder hc₂ t, hc₁ s, hc₂ t]
  simp [gaussLinking, h]

/-- The band of `ℝ³` over the plane annulus `β` with the heights `h`: the point with the
parameter `p` is `(β p, h p)`. -/
def heightBand (β : ℝ × ℝ → E2) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : E3 :=
  !₂[β p 0, β p 1, h p]

/-- The first coordinate of a point of the band over a plane annulus is that of the point of the
annulus. -/
@[simp] theorem heightBand_apply_zero (β : ℝ × ℝ → E2) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    heightBand β h p 0 = β p 0 := rfl

/-- The second coordinate of a point of the band over a plane annulus is that of the point of the
annulus. -/
@[simp] theorem heightBand_apply_one (β : ℝ × ℝ → E2) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    heightBand β h p 1 = β p 1 := rfl

/-- The third coordinate of a point of the band over a plane annulus is the height. -/
@[simp] theorem heightBand_apply_two (β : ℝ × ℝ → E2) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    heightBand β h p 2 = h p := rfl

/-- The vertical projection of the band over a plane annulus is the annulus. -/
theorem vertProj_heightBand (β : ℝ × ℝ → E2) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    vertProj (heightBand β h p) = β p := by
  ext i
  fin_cases i <;> simp [vertProj]

/-- The band over a smooth plane annulus with smooth heights is smooth. -/
theorem contDiff_heightBand {β : ℝ × ℝ → E2} {h : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (heightBand β h) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_euclidean.1 hβ 0
  · exact contDiff_euclidean.1 hβ 1
  · exact hh

variable {n : ℕ} {β : Fin n → ℝ × ℝ → E2} {h : Fin n → ℝ × ℝ → ℝ}

/-- The bands over a family of pairwise disjoint embedded plane annuli, with any smooth heights
of period `1`, form a family of bands of `ℝ³`. -/
theorem isBandFamily_heightBand (hβ : IsBandFamily 𝓘(ℝ, E2) β) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hper : ∀ i s t, h i (s + 1, t) = h i (s, t)) :
    IsBandFamily 𝓘(ℝ, E3) fun i => heightBand (β i) (h i) := by
  obtain ⟨h1, h2, h3, h4⟩ := isBandFamily_iff_fderiv.1 hβ
  rw [isBandFamily_iff_fderiv]
  refine ⟨fun i => contDiff_heightBand (h1 i) (hh i), fun i s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' he => ?_⟩
  · simp only [heightBand, h2 i s t, hper i s t]
  · have hd : DifferentiableAt ℝ (heightBand (β i) (h i)) (s, t) :=
      (contDiff_heightBand (h1 i) (hh i)).differentiable (by simp) _
    have hcomp : fderiv ℝ (β i) (s, t) =
        vertProjL.comp (fderiv ℝ (heightBand (β i) (h i)) (s, t)) := by
      have e : β i = vertProjL ∘ heightBand (β i) (h i) := by
        funext p
        exact (vertProj_heightBand _ _ p).symm
      conv_lhs => rw [e]
      exact (vertProjL.hasFDerivAt.comp (s, t) hd.hasFDerivAt).fderiv
    intro v w hvw
    refine h3 i s t ht ?_
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvw]
  · refine h4 i j s t s' t' ht ht' ?_
    rw [← vertProj_heightBand (β i) (h i), ← vertProj_heightBand (β j) (h j), he]

/-- **A graph over a plane annulus is untwisted.**  If a band of a family of bands of `ℝ³` is the
graph over an embedded plane annulus of smooth heights, the Gauss linking integral of its two
edges vanishes. -/
theorem gaussLinking_edgeCurve_of_heightBand {N : ℕ} {b : Fin N → ℝ × ℝ → E3} (i : Fin N)
    {β₀ : ℝ × ℝ → E2} {h₀ : ℝ × ℝ → ℝ} (hβ₀ : IsBandFamily 𝓘(ℝ, E2) fun _ : Fin 1 => β₀)
    (hh₀ : ContDiff ℝ ∞ h₀) (hper : ∀ s t, h₀ (s + 1, t) = h₀ (s, t))
    (hb : ∀ p, b i p = heightBand β₀ h₀ p) :
    gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1)) = 0 := by
  set F : ℝ → Fin 1 → ℝ × ℝ → E3 := fun u _ => heightBand β₀ fun p => (1 - u) * h₀ p with hF
  have hβc : ContDiff ℝ ∞ β₀ := (isBandFamily_iff_fderiv.1 hβ₀).1 0
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E3) ∞ fun p : ℝ × ℝ × ℝ => F p.1 j p.2 := by
    intro j
    refine contMDiff_iff_contDiff.2 ?_
    rw [contDiff_euclidean]
    intro l
    fin_cases l
    · exact (contDiff_euclidean.1 hβc 0).comp contDiff_snd
    · exact (contDiff_euclidean.1 hβc 1).comp contDiff_snd
    · exact (contDiff_const.sub contDiff_fst).mul (hh₀.comp contDiff_snd)
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily 𝓘(ℝ, E3) (F u) := fun u _ =>
    isBandFamily_heightBand hβ₀ (fun _ => contDiff_const.mul hh₀)
      (fun _ s t => by simp only [hper s t])
  have key := gaussLinking_edgeCurve_eq_of_family hsm hfam 0 0
  have e0 : ∀ t, edgeCurve (F 0) 0 t = edgeCurve b i t := by
    intro t
    funext s
    simp only [edgeCurve, hF, hb, sub_zero, one_mul]
  rw [e0, e0] at key
  rw [key]
  refine gaussLinking_eq_zero_of_coplanar (k := 0) (fun s => ?_) (fun s => ?_) <;>
    simp [edgeCurve, hF, Knot.coords3_apply]

/-- **A band in a vertical plane is untwisted.**  If a band of `ℝ³` lies in a plane `y = y₀`, the
Gauss linking integral of its two edges vanishes. -/
theorem gaussLinking_edgeCurve_of_apply_one_eq {N : ℕ} {b : Fin N → ℝ × ℝ → E3} (i : Fin N)
    {y₀ : ℝ} (hb : ∀ p, b i p 1 = y₀) :
    gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1)) = 0 :=
  gaussLinking_eq_zero_of_snd_fst_eq_const (k := y₀)
    (fun s => by simp [edgeCurve, Knot.coords3_apply, hb])
    (fun s => by simp [edgeCurve, Knot.coords3_apply, hb])

/-- A component of a link of `ℝ³` that lies in the plane `z = 0` has an immersed vertical
projection. -/
theorem vertProj_deriv_ne_zero_of_flat {N : ℕ} (L : Knot.Link 𝓘(ℝ, E3) E3 N) (i : Fin N)
    (hflat : ∀ θ, L i θ 2 = 0) (t : ℝ) : vertProj (deriv (L i) t) ≠ 0 := by
  intro hv
  have h0 := congrArg (fun w : E2 => w 0) hv
  have h1 := congrArg (fun w : E2 => w 1) hv
  simp only [vertProj] at h0 h1
  apply L.deriv_ne_zero i t
  have hd := Knot.hasDerivAt_euclidean_iff.1
    ((L.contDiff i).differentiable (by simp) t).hasDerivAt 2
  have h2 : deriv (L i) t 2 = 0 := by
    refine hd.unique ?_
    rw [funext hflat]
    exact hasDerivAt_const t (0 : ℝ)
  ext j
  fin_cases j
  · simpa using h0
  · simpa using h1
  · exact h2

/-- **The bracket of graphs over plane annuli.**  A framed link of `ℝ³` swept out by the graphs
over `n` pairwise disjoint embedded plane annuli of smooth heights is a trivial link with the
framing of the plane: its Kauffman bracket is `(-A ^ 2 - A ^ (-2)) ^ n`. -/
theorem FramedLink.bracket_eq_of_heightBand (A : Rˣ) {K : FramedLink 𝓘(ℝ, E3) E3}
    (hβ : IsBandFamily 𝓘(ℝ, E2) β) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hper : ∀ i s t, h i (s + 1, t) = h i (s, t))
    (hK : (K : Set E3) = bandSet fun i => heightBand (β i) (h i)) :
    K.bracket A = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ n := by
  have hb := isBandFamily_heightBand hβ hh hper
  obtain ⟨h1, h2, h3, h4⟩ := isBandFamily_iff_fderiv.1 hβ
  -- the framing
  have hfr : framingIntegral (fun i => heightBand (β i) (h i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    refine gaussLinking_edgeCurve_of_heightBand i (β₀ := β i) (h₀ := h i) ?_ (hh i) (hper i)
      (fun p => rfl)
    exact isBandFamily_iff_fderiv.2 ⟨fun _ => h1 i, fun _ => h2 i, fun _ => h3 i,
      fun _ _ s t s' t' ht ht' he => ⟨Subsingleton.elim _ _, (h4 i i s t s' t' ht ht' he).2⟩⟩
  -- the isotopy that flattens the bands
  set F : ℝ → Fin n → ℝ × ℝ → E3 := fun u i => heightBand (β i) fun p => (1 - u) * h i p with hF
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E3) ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2 := by
    intro i
    refine contMDiff_iff_contDiff.2 ?_
    rw [contDiff_euclidean]
    intro l
    fin_cases l
    · exact (contDiff_euclidean.1 (h1 i) 0).comp contDiff_snd
    · exact (contDiff_euclidean.1 (h1 i) 1).comp contDiff_snd
    · exact (contDiff_const.sub contDiff_fst).mul ((hh i).comp contDiff_snd)
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily 𝓘(ℝ, E3) (F u) := fun u _ =>
    isBandFamily_heightBand hβ (fun i => contDiff_const.mul (hh i))
      (fun i s t => by simp only [hper i s t])
  have hF0 : F 0 = fun i => heightBand (β i) (h i) := by
    funext i p
    simp only [hF, sub_zero, one_mul]
  have hiso : (coreLink (fun i => heightBand (β i) (h i)) hb).IsotopicB
      (coreLink (F 1) (hfam 1 (by simp))) := by
    have := coreLink_isotopic_of_family hsm hfam
    simpa only [hF0] using this
  -- the flat link has an embedded projection
  set L' := coreLink (F 1) (hfam 1 (by simp)) with hL'
  have hflat : ∀ i θ, L' i θ 2 = 0 := by
    intro i θ
    simp [hL', coreLink_apply, hF]
  have himm : ∀ i t, vertProj (deriv (L' i) t) ≠ 0 := fun i t =>
    vertProj_deriv_ne_zero_of_flat L' i (hflat i) t
  have hinj : ∀ i j s t, vertProj (L' i s) = vertProj (L' j t) → SameParam i j s t := by
    intro i j s t he
    exact L'.injective (eq_of_vertProj_eq_of_apply_two_eq he ((hflat i s).trans (hflat j t).symm))
  have hD := PlaneDiagram.crossings_ofLinkInjective L' himm hinj
  have hP : (PD.clasp 0 n).Presents (PD.claspOrientation 0 n (fun c => c.elim0)
      (fun c => c.elim0)) (PlaneDiagram.ofLinkInjective L' himm hinj) :=
    PD.presents_of_numCrossings_eq_zero _ _ _ rfl rfl hD
  rw [FramedLink.bracket_eq_bracketAt_of_isotopic A hb hK hfr hiso
    (PlaneDiagram.isProjectionOf_ofLink L' himm _ _) hP (PD.selfWrithe_clasp 0 n),
    PD.bracketAt_clasp_zero]

end Skein
