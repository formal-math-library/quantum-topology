import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.ChartGerm
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Site

/-!
# A site of a slide from two bands and a chart between their cores

A chart onto the plane in which two beta circles are `y = 0` and `y = 1` and straight bands along
the circles, whose germs at the feet of `x = 0` are fibred by lines of the chart, glue to the site
of a slide: over a short interval the bridge runs along the lines of the chart, the two parameters
along the circles being interpolated.

## Main definitions

* `Canon.Floer.Heegaard.siteHeight`: the change of height;
* `Canon.Floer.Heegaard.CurveSystem.IsSiteBand`: a band ready to be glued to the chart.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.exists_site_of_bands`.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard

open Canon.Skein.Torus (planeOrientation planeManifoldOrientation)

/-- Heights in a site turned into heights in the chart: `y < 1` lands within `η` of zero and
`2 < y` within `η` of one. -/
def siteHeight (η y : ℝ) : ℝ :=
  squeezeLine η y +
    Real.smoothTransition (y - 1) * (1 + squeezeLine η (y - 3) - squeezeLine η y)

variable {η : ℝ}

/-- Below one the height is squeezed about zero. -/
theorem siteHeight_of_le {y : ℝ} (hy : y ≤ 1) : siteHeight η y = squeezeLine η y := by
  simp [siteHeight, Real.smoothTransition.zero_of_nonpos (show y - 1 ≤ 0 by linarith)]

/-- Above two the height is squeezed about one. -/
theorem siteHeight_of_ge {y : ℝ} (hy : 2 ≤ y) : siteHeight η y = 1 + squeezeLine η (y - 3) := by
  simp only [siteHeight, Real.smoothTransition.one_of_one_le (show 1 ≤ y - 1 by linarith)]
  ring

/-- Height zero goes to zero. -/
theorem siteHeight_zero : siteHeight η 0 = 0 := by simp [siteHeight_of_le, squeezeLine_zero]

/-- Height three goes to one. -/
theorem siteHeight_three : siteHeight η 3 = 1 := by
  norm_num [siteHeight_of_ge, squeezeLine_zero]

/-- All heights land between minus one and two. -/
theorem siteHeight_mem_Icc (h0 : 0 < η) (h1 : η < 1 / 3) (y : ℝ) :
    siteHeight η y ∈ Icc (-1 : ℝ) 2 := by
  obtain ⟨a1, a2⟩ := abs_lt.1 (abs_squeezeLine_lt h0 y)
  obtain ⟨b1, b2⟩ := abs_lt.1 (abs_squeezeLine_lt h0 (y - 3))
  have s0 := Real.smoothTransition.nonneg (y - 1)
  have s1 := Real.smoothTransition.le_one (y - 1)
  constructor <;> simp only [siteHeight] <;> nlinarith

/-- The change of height is smooth. -/
theorem contDiff_siteHeight (η : ℝ) : ContDiff ℝ ∞ (siteHeight η) :=
  (contDiff_squeezeLine η).add ((Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)).mul ((contDiff_const.add ((contDiff_squeezeLine η).comp
      (contDiff_id.sub contDiff_const))).sub (contDiff_squeezeLine η)))

/-- The change of height has positive slope. -/
theorem deriv_siteHeight_pos (h0 : 0 < η) (h1 : η < 1 / 3) (y : ℝ) :
    0 < deriv (siteHeight η) y := by
  have hq : ∀ t, ∃ d, 0 < d ∧ HasDerivAt (squeezeLine η) d t := fun t =>
    ⟨η * (2 / Real.pi) * (1 / (1 + t ^ 2)), by have := Real.pi_pos; positivity,
      (Real.hasDerivAt_arctan t).const_mul _⟩
  obtain ⟨a, ha, hA⟩ := hq y
  obtain ⟨b, hb, hB⟩ := hq (y - 3)
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (y - 1)) (y - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hs0 : 0 ≤ deriv Real.smoothTransition (y - 1) := Real.smoothTransition.monotone.deriv_nonneg
  have hS := hd.comp y ((hasDerivAt_id' y).sub_const 1)
  have hB' := hB.comp y ((hasDerivAt_id' y).sub_const 3)
  have h : HasDerivAt (siteHeight η) _ y := hA.add (hS.mul ((hB'.const_add 1).sub hA))
  rw [h.deriv]
  obtain ⟨a1, a2⟩ := abs_lt.1 (abs_squeezeLine_lt h0 y)
  obtain ⟨b1, b2⟩ := abs_lt.1 (abs_squeezeLine_lt h0 (y - 3))
  have s0 := Real.smoothTransition.nonneg (y - 1)
  have s1 := Real.smoothTransition.le_one (y - 1)
  set S := Real.smoothTransition (y - 1) with hSd
  have key : 0 < (1 - S) * a + S * b := by
    rcases s1.lt_or_eq with h | h
    · nlinarith
    · rw [h]; linarith
  simp only [comp_apply, mul_one, ← hSd]
  nlinarith [mul_nonneg hs0
    (show (0 : ℝ) ≤ 1 + squeezeLine η (y - 3) - squeezeLine η y by linarith)]

/-- The change of height is increasing. -/
theorem strictMono_siteHeight (h0 : 0 < η) (h1 : η < 1 / 3) : StrictMono (siteHeight η) :=
  strictMono_of_deriv_pos (deriv_siteHeight_pos h0 h1)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {o : ManifoldOrientation (𝓡 2) S}

namespace CurveSystem

/-- A positive band along the beta circle `l` in which alpha curves are fibres and the beta curves
the core, without base points, with fibres on the lines of the chart `c` near the time zero, where
the circle is at height `h` of the chart. -/
structure IsSiteBand (H : CurveSystem S m k) (o : ManifoldOrientation (𝓡 2) S)
    (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) (l : Fin m) (h : ℝ) (τ : ℝ → ℝ)
    (e : ℝ × ℝ → S) (w : ℝ) :
    Prop where
  isBandOn : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w
  pos : ∀ q ∈ strip w, PreservesOrientationAt planeManifoldOrientation o e q
  range_core : (range fun x => e (x, (0 : ℝ))) = H.beta l
  curves : ∀ q ∈ strip w, (e q ∈ H.alphaUnion ↔ e (q.1, 0) ∈ H.alphaUnion) ∧
    (e q ∈ H.betaUnion ↔ q.2 = 0) ∧ e q ∉ range H.base
  germ : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), e q = c.symm !₂[τ q.1, h + q.2]
  smooth : ∀ᶠ u in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ τ u ∧ 0 < deriv τ u

variable {H : CurveSystem S m k} [T2Space S]

/-- Two bands and a chart between their circles glue to a site. -/
theorem exists_site_of_bands {i j : Fin m} (hd : Disjoint (H.beta i) (H.beta j))
    {c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} (hc : IsPositiveChart o c)
    (hct : c.target = univ)
    (hcz : ∀ z ∈ c.source, z ∉ H.alphaUnion ∧ z ∉ range H.base ∧
      (z ∈ H.beta i ↔ c z 1 = 0) ∧ (z ∈ H.beta j ↔ c z 1 = 1) ∧
      (z ∈ H.betaUnion ↔ c z 1 = 0 ∨ c z 1 = 1))
    {τ₀ τ₁ : ℝ → ℝ} {e₀ e₁ : ℝ × ℝ → S} {w₀ w₁ : ℝ} (h₀ : IsSiteBand H o c i 0 τ₀ e₀ w₀)
    (h₁ : IsSiteBand H o c j 1 τ₁ e₁ w₁) :
    ∃ site : H.SlideSite o, site.src = i ∧ site.over = j ∧
      (∀ x, site.map (x, 0) = e₀ (x, 0)) ∧ ∀ x, site.map (x, 3) = e₁ (x, 0) := by
  set lam : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 1)
  set mix : ℝ → ℝ → ℝ := fun s u => (1 - lam s) * τ₀ u + lam s * τ₁ u
  set M : ℝ × ℝ → (EuclideanSpace ℝ (Fin 2)) := fun q => !₂[mix q.2 q.1, q.2]
  set B : ℝ × ℝ → S := fun q => c.symm (M q) with hBdef
  have hmem : ∀ v, c.symm v ∈ c.source := fun v => c.map_target (hct ▸ mem_univ v)
  have hcs : ∀ v, c (c.symm v) = v := fun v => c.right_inv (hct ▸ mem_univ v)
  have hlam0 : ∀ {s : ℝ}, s ≤ 1 / 3 → lam s = 0 := fun h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hlam1 : ∀ {s : ℝ}, 2 / 3 ≤ s → lam s = 1 := fun h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hlams : ContDiff ℝ ∞ lam :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  -- the width
  obtain ⟨δ, hδ, hτ⟩ := Metric.eventually_nhds_iff.1 (h₀.smooth.and h₁.smooth)
  obtain ⟨δ', hδ', hgerm⟩ := Metric.eventually_nhds_iff.1 (h₀.germ.and h₁.germ)
  set r := min (min δ δ' / 4) (1 / 16) with hrd
  have hr : 0 < r := lt_min (by have := lt_min hδ hδ'; linarith) (by norm_num)
  have hr16 : r ≤ 1 / 16 := min_le_right _ _
  have hr4 : 4 * r ≤ δ ∧ 4 * r ≤ δ' := by
    have h1 : r ≤ min δ δ' / 4 := min_le_left _ _
    constructor <;> linarith [min_le_left δ δ', min_le_right δ δ']
  have hτ' : ∀ {u : ℝ}, |u| < 3 * r → (ContDiffAt ℝ ∞ τ₀ u ∧ 0 < deriv τ₀ u) ∧
      ContDiffAt ℝ ∞ τ₁ u ∧ 0 < deriv τ₁ u := fun {u} hu =>
    hτ (by rw [Real.dist_eq, sub_zero]; linarith [hr4.1])
  have hgerm' : ∀ {q : ℝ × ℝ}, |q.1| < 3 * r → |q.2| < 3 * r →
      e₀ q = c.symm !₂[τ₀ q.1, q.2] ∧ e₁ q = c.symm !₂[τ₁ q.1, 1 + q.2] := fun {q} h1 h2 => by
    have := hgerm (show dist q 0 < δ' by
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt (by linarith [hr4.2]) (by linarith [hr4.2]))
    simpa using this
  have hB0 : ∀ {u s : ℝ}, s ≤ 1 / 3 → B (u, s) = c.symm !₂[τ₀ u, s] := fun hs => by
    simp [B, M, mix, hlam0 hs]
  have hB1 : ∀ {u s : ℝ}, 2 / 3 ≤ s → B (u, s) = c.symm !₂[τ₁ u, s] := fun hs => by
    simp [B, M, mix, hlam1 hs]
  have hmixd : ∀ {u : ℝ}, |u| < 3 * r → ∀ s, HasDerivAt (mix s)
      ((1 - lam s) * deriv τ₀ u + lam s * deriv τ₁ u) u := fun hu s =>
    (((hτ' hu).1.1.differentiableAt (by simp)).hasDerivAt.const_mul _).add
      (((hτ' hu).2.1.differentiableAt (by simp)).hasDerivAt.const_mul _)
  have hmixpos : ∀ {u : ℝ}, |u| < 3 * r → ∀ s,
      0 < (1 - lam s) * deriv τ₀ u + lam s * deriv τ₁ u := fun hu s => by
    obtain ⟨⟨-, a⟩, -, b⟩ := hτ' hu
    have s0 : 0 ≤ lam s := Real.smoothTransition.nonneg _
    have s1 : lam s ≤ 1 := Real.smoothTransition.le_one _
    rcases s1.lt_or_eq with h | h
    · nlinarith
    · rw [h]; linarith
  have hmix : ∀ s, StrictMonoOn (mix s) (Ioo (-(3 * r)) (3 * r)) := fun s => by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun u hu => (hmixd (abs_lt.2 hu) s).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Ioo] at hu
    rw [(hmixd (abs_lt.2 hu) s).deriv]
    exact hmixpos (abs_lt.2 hu) s
  have hBinj : ∀ {u u' s s' : ℝ}, |u| < 3 * r → |u'| < 3 * r → B (u, s) = B (u', s') →
      s = s' ∧ u = u' := fun {u u' s s'} hu hu' h => by
    have h' := congrArg c h
    simp only [B, hcs] at h'
    have h2 : s = s' := by simpa [M] using congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 1) h'
    subst h2
    exact ⟨rfl, (hmix s).injOn (abs_lt.1 hu) (abs_lt.1 hu')
      (by simpa [M] using congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 0) h')⟩
  have hMs : ∀ q : ℝ × ℝ, |q.1| < 3 * r → ContDiffAt ℝ ∞ M q := fun q hq => by
    have hL := (hlams.comp contDiff_snd).contDiffAt (x := q)
    refine (contDiffAt_piLp (p := 2)).2 fun l => ?_
    fin_cases l
    · simpa [M, mix] using (((contDiffAt_const (c := (1 : ℝ))).sub hL).mul
        ((hτ' hq).1.1.comp q contDiffAt_fst)).add (hL.mul ((hτ' hq).2.1.comp q contDiffAt_fst))
    · simpa [M] using contDiffAt_snd
  have hBs : ∀ q : ℝ × ℝ, |q.1| < 3 * r → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ B q := fun q hq =>
    ((contMDiffOn_symm_of_mem_maximalAtlas hc.1).contMDiffAt
      (c.open_target.mem_nhds (hct ▸ mem_univ _))).comp q (hMs q hq).contMDiffAt
  have hBpos : ∀ q : ℝ × ℝ, |q.1| < 3 * r →
      PreservesOrientationAt planeManifoldOrientation o B q := fun q hq => by
    refine PreservesOrientationAt.comp (g := c.symm) (f := M)
      (Nice.preservesOrientationAt_symm hc (hct ▸ mem_univ _)) ?_
      (((contMDiffOn_symm_of_mem_maximalAtlas hc.1).contMDiffAt
        (c.open_target.mem_nhds (hct ▸ mem_univ _))).mdifferentiableAt (by simp))
      ((hMs q hq).differentiableAt (by simp)).mdifferentiableAt
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) M q).toLinearMap _ _
    unfold differential
    rw [mfderiv_eq_fderiv]
    set D := fderiv ℝ M q
    have hD : HasFDerivAt M D q := ((hMs q hq).differentiableAt (by simp)).hasFDerivAt
    have e1 : ∀ l, D (1, 0) l = deriv (fun t => M (t, q.2) l) q.1 := fun l =>
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (M q) l).comp_hasDerivAt q.1
        (hD.comp_hasDerivAt q.1 (f := fun t : ℝ => ((t, q.2) : ℝ × ℝ))
          ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)))).deriv.symm
    have e2 : ∀ l, D (0, 1) l = deriv (fun t => M (q.1, t) l) q.2 := fun l =>
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (M q) l).comp_hasDerivAt q.2
        (hD.comp_hasDerivAt q.2 (f := fun t : ℝ => ((q.1, t) : ℝ × ℝ))
          ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)))).deriv.symm
    refine Nice.preservesOrientation_pairs_iff.2 ?_
    rw [e1 0, e1 1, e2 0, e2 1]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      deriv_const', deriv_id'', (hmixd hq q.2).deriv]
    simpa using hmixpos hq q.2
  -- the tube about the cores
  set K := B '' (Icc (-r) r ×ˢ Icc (-1 : ℝ) 2)
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun q hq =>
    (hBs q (abs_lt.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)).continuousAt.continuousWithinAt
  have hcoreK : ∀ (e : ℝ × ℝ → S) (w : ℝ) (l : Fin m) (h : ℝ),
      IsBandOn (EuclideanSpace ℝ (Fin 2)) e w →
      (range fun x => e (x, (0 : ℝ))) = H.beta l → (∀ z ∈ c.source, z ∈ H.beta l ↔ c z 1 = h) →
      (∀ u, |u| < 3 * r → B (u, h) = e (u, 0)) →
      ∀ x, e (x, 0) ∈ K → ∃ n : ℤ, |x - n| < 2 * r := by
    rintro e w l h he hrange hline hB x ⟨⟨u, s⟩, ⟨hu, -⟩, hq⟩
    obtain rfl : s = h := by
      have h' := (hline _ (hmem (M (u, s)))).1 (by
        show B (u, s) ∈ _
        rw [hq, ← hrange]; exact mem_range_self x)
      rw [hcs] at h'
      simpa [M] using h'
    rw [hB u (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)] at hq
    obtain ⟨-, n, hn⟩ := he.injective_mod _ (mk_zero_mem_strip he.pos u) _
      (mk_zero_mem_strip he.pos x) hq
    refine ⟨n, ?_⟩
    simp only at hn
    rw [hn, add_sub_cancel_right, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hK0 := hcoreK e₀ w₀ i 0 h₀.isBandOn h₀.range_core (fun z hz => (hcz z hz).2.2.1)
    fun u hu => by
      rw [hB0 (by norm_num), (hgerm' (q := (u, 0)) hu (by simpa using hr)).1]
  have hK1 := hcoreK e₁ w₁ j 1 h₁.isBandOn h₁.range_core (fun z hz => (hcz z hz).2.2.2.1)
    fun u hu => by
      rw [hB1 (by norm_num), (hgerm' (q := (u, 0)) hu (by simpa using hr)).2]
      simp
  set K₁ := e₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(w₁ / 2)) (w₁ / 2))
  have hK₁c : IsCompact K₁ := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun q hq =>
    (h₁.isBandOn.contMDiffAt q (show |q.2| < w₁ from abs_lt.2
      ⟨by linarith [hq.2.1, h₁.isBandOn.pos],
      by linarith [hq.2.2, h₁.isBandOn.pos]⟩)).continuousAt.continuousWithinAt
  have hnotK₁ : ∀ x, e₀ (x, 0) ∉ K₁ := by
    rintro x ⟨q, hq, he⟩
    have hqs : q ∈ strip w₁ := show |q.2| < w₁ from
      abs_lt.2 ⟨by linarith [hq.2.1, h₁.isBandOn.pos], by linarith [hq.2.2, h₁.isBandOn.pos]⟩
    have hβi : e₀ (x, 0) ∈ H.beta i := h₀.range_core ▸ mem_range_self x
    have hb := (h₁.curves q hqs).2.1.1 (by rw [he]; exact mem_iUnion.2 ⟨i, hβi⟩)
    refine Set.disjoint_left.1 hd hβi ?_
    rw [← he, ← h₁.range_core]
    exact ⟨q.1, by rw [← hb]⟩
  have hev : ∀ (e : ℝ × ℝ → S) (w : ℝ), IsBandOn (EuclideanSpace ℝ (Fin 2)) e w →
      (∀ x, e (x, 0) ∈ K → ∃ n : ℤ, |x - n| < 2 * r) →
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, e (x, s) ∈ K → ∃ n : ℤ, |x - n| < 2 * r := by
    intro e w he hcore
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
    have hswap : Tendsto (fun p : ℝ × ℝ => ((p.2, p.1) : ℝ × ℝ)) (𝓝 (0, x)) (𝓝 (x, 0)) :=
      (continuous_snd.prodMk continuous_fst).tendsto _
    by_cases hx : ∃ n : ℤ, |x - n| < 2 * r
    · obtain ⟨n, hn⟩ := hx
      filter_upwards [(continuous_snd.tendsto ((0, x) : ℝ × ℝ)).eventually
        ((isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).mem_nhds hn)]
        with p hp _
      exact ⟨n, hp⟩
    · filter_upwards [hswap.eventually ((he.contMDiffAt _ (mk_zero_mem_strip he.pos x)).continuousAt
        |>.eventually (hKc.isClosed.isOpen_compl.mem_nhds fun h => hx (hcore x h)))] with p hp hpK
      exact absurd hpK hp
  have hev₁ : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, e₀ (x, s) ∉ K₁ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
    exact ((continuous_snd.prodMk continuous_fst).tendsto ((0, x) : ℝ × ℝ)).eventually
      ((h₀.isBandOn.contMDiffAt _ (mk_zero_mem_strip h₀.isBandOn.pos x)).continuousAt.eventually
        (hK₁c.isClosed.isOpen_compl.mem_nhds (hnotK₁ x)))
  obtain ⟨ζ, hζ, htube⟩ := Metric.eventually_nhds_iff.1
    (((hev e₀ w₀ h₀.isBandOn hK0).and (hev e₁ w₁ h₁.isBandOn hK1)).and hev₁)
  set η := min (min ζ (min w₀ (w₁ / 2))) (min (3 * r) (1 / 4)) with hηd
  have hη : 0 < η := lt_min (lt_min hζ (lt_min h₀.isBandOn.pos (half_pos h₁.isBandOn.pos)))
    (lt_min (by linarith) (by norm_num))
  have hη3 : η < 1 / 3 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hηle : η ≤ ζ ∧ η ≤ w₀ ∧ η ≤ w₁ / 2 ∧ η ≤ 3 * r :=
    ⟨(min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_left _ _)⟩
  set ψ := siteHeight η
  -- the map
  classical
  set f : ℝ × ℝ → S := fun q => if q.2 < 1 then e₀ (q.1, ψ q.2)
    else if 2 < q.2 then e₁ (q.1, ψ q.2 - 1) else B (q.1 - round q.1, ψ q.2) with hf
  have hlow : ∀ {q : ℝ × ℝ}, q.2 < 1 → f q = e₀ (q.1, ψ q.2) ∧ |ψ q.2| < η := fun {q} h => by
    refine ⟨by simp [hf, h], ?_⟩
    rw [show ψ q.2 = _ from siteHeight_of_le h.le]
    exact abs_squeezeLine_lt hη _
  have hhigh : ∀ {q : ℝ × ℝ}, 2 < q.2 → f q = e₁ (q.1, ψ q.2 - 1) ∧ |ψ q.2 - 1| < η :=
    fun {q} h => by
      refine ⟨by simp [hf, h, show ¬q.2 < 1 by linarith], ?_⟩
      rw [show ψ q.2 = _ from siteHeight_of_ge h.le, add_sub_cancel_left]
      exact abs_squeezeLine_lt hη _
  have hround : ∀ {x : ℝ} {n : ℤ}, |x - n| < 2 * r → round x = n := fun {x n} h => by
    rw [abs_lt] at h
    refine round_eq_iff.2 ⟨?_, ?_⟩ <;> linarith
  have hbridge : ∀ {q : ℝ × ℝ} {n : ℤ}, |q.1 - n| < 2 * r → f q = B (q.1 - n, ψ q.2) := by
    intro q n hn
    have hn3 : |q.1 - n| < 3 * r := by linarith [abs_nonneg (q.1 - n)]
    by_cases h1 : q.2 < 1
    · obtain ⟨he, hs⟩ := hlow h1
      rw [he, show e₀ (q.1, ψ q.2) = e₀ (q.1 - n, ψ q.2) by
        rw [← h₀.isBandOn.apply_add_int (q.1 - n) _ n, sub_add_cancel],
        (hgerm' (q := (q.1 - n, ψ q.2)) hn3 (hs.trans_le hηle.2.2.2)).1,
        hB0 (by linarith [(abs_lt.1 hs).2])]
    by_cases h2 : 2 < q.2
    · obtain ⟨he, hs⟩ := hhigh h2
      rw [he, show e₁ (q.1, ψ q.2 - 1) = e₁ (q.1 - n, ψ q.2 - 1) by
        rw [← h₁.isBandOn.apply_add_int (q.1 - n) _ n, sub_add_cancel],
        (hgerm' (q := (q.1 - n, ψ q.2 - 1)) hn3 (hs.trans_le hηle.2.2.2)).2,
        hB1 (by linarith [(abs_lt.1 hs).1])]
      simp
    · simp [hf, h1, h2, hround hn]
  have hsL : ∀ {q : ℝ × ℝ}, q.2 < 1 → (q.1, ψ q.2) ∈ strip w₀ := fun h =>
    show |ψ _| < w₀ from (hlow h).2.trans_le hηle.2.1
  have hsU : ∀ {q : ℝ × ℝ}, 2 < q.2 → (q.1, ψ q.2 - 1) ∈ strip w₁ := fun h =>
    show |ψ _ - 1| < w₁ from ((hhigh h).2.trans_le hηle.2.2.1).trans (half_lt_self h₁.isBandOn.pos)
  -- smoothness and positivity
  have hchange : ∀ (a : ℝ) (q : ℝ × ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ => (p.1 - a, ψ p.2)) q ∧
      PreservesOrientationAt planeManifoldOrientation planeManifoldOrientation
        (fun p : ℝ × ℝ => (p.1 - a, ψ p.2)) q := fun a q => by
    refine ⟨((contDiff_fst.sub contDiff_const).prodMk
      ((contDiff_siteHeight η).comp contDiff_snd)).contMDiff.contMDiffAt, ?_⟩
    have h : HasFDerivAt (fun p : ℝ × ℝ => (p.1 - a, ψ p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (deriv ψ q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      (hasFDerivAt_fst.sub_const a).prodMk
        ((((contDiff_siteHeight η).differentiable (by simp)) q.2).hasDerivAt.comp_hasFDerivAt q
          hasFDerivAt_snd)
    unfold PreservesOrientationAt differential
    rw [mfderiv_eq_fderiv, h.fderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simpa [LinearMap.toMatrix_apply] using deriv_siteHeight_pos hη hη3 q.2
  have hshift : ∀ (q : ℝ × ℝ) (a : ℝ),
      PreservesOrientationAt planeManifoldOrientation planeManifoldOrientation
        (fun p : ℝ × ℝ => (p.1, p.2 - a)) q := fun q a => by
    unfold PreservesOrientationAt differential
    rw [mfderiv_eq_fderiv, (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub_const a)).fderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have hlocal : ∀ q ∈ bridgeDomain r, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f q ∧
      PreservesOrientationAt planeManifoldOrientation o f q := by
    intro q hq
    rcases hq with h | h | ⟨n, hn⟩
    · have he : f =ᶠ[𝓝 q] e₀ ∘ fun p : ℝ × ℝ => (p.1 - 0, ψ p.2) := by
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with p hp
        simp [(hlow hp).1]
      have hm : ((q.1 - 0, ψ q.2) : ℝ × ℝ) ∈ strip w₀ := by simpa using hsL h
      exact ⟨((h₀.isBandOn.contMDiffAt _ hm).comp q (hchange 0 q).1).congr_of_eventuallyEq he,
        (PreservesOrientationAt.comp (f := fun p : ℝ × ℝ => (p.1 - 0, ψ p.2)) (x := q)
          (h₀.pos _ hm) (hchange 0 q).2
          ((h₀.isBandOn.contMDiffAt _ hm).mdifferentiableAt (by simp))
          ((hchange 0 q).1.mdifferentiableAt (by simp))).congr he⟩
    · set A : ℝ × ℝ → ℝ × ℝ := (fun p : ℝ × ℝ => (p.1, p.2 - 1)) ∘
        fun p : ℝ × ℝ => (p.1 - 0, ψ p.2)
      have hAs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ A q :=
        (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff.contMDiffAt.comp q
          (hchange 0 q).1
      have hAp : PreservesOrientationAt planeManifoldOrientation planeManifoldOrientation A q :=
        PreservesOrientationAt.comp (hshift _ 1) (hchange 0 q).2
          ((contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff.mdifferentiableAt
            (n := ∞) (by simp))
          ((hchange 0 q).1.mdifferentiableAt (by simp))
      have he : f =ᶠ[𝓝 q] e₁ ∘ A := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with p hp
        simp [A, (hhigh hp).1]
      have hm : A q ∈ strip w₁ := by simpa [A] using hsU h
      exact ⟨((h₁.isBandOn.contMDiffAt _ hm).comp q hAs).congr_of_eventuallyEq he,
        (PreservesOrientationAt.comp (h₁.pos _ hm) hAp
          ((h₁.isBandOn.contMDiffAt _ hm).mdifferentiableAt (by simp))
          (hAs.mdifferentiableAt (by simp))).congr he⟩
    · have hn3 : |q.1 - n| < 3 * r := by linarith
      have he : f =ᶠ[𝓝 q] B ∘ fun p : ℝ × ℝ => (p.1 - n, ψ p.2) := by
        filter_upwards [(isOpen_lt ((continuous_fst.sub continuous_const).abs)
          continuous_const).mem_nhds (show |q.1 - n| < 2 * r by linarith)] with p hp
        exact hbridge hp
      exact ⟨((hBs _ hn3).comp q (hchange n q).1).congr_of_eventuallyEq he,
        (PreservesOrientationAt.comp (f := fun p : ℝ × ℝ => (p.1 - n, ψ p.2)) (x := q)
          (hBpos _ hn3) (hchange n q).2
          ((hBs _ hn3).mdifferentiableAt (by simp))
          ((hchange n q).1.mdifferentiableAt (by simp))).congr he⟩
  have hψinj := (strictMono_siteHeight hη hη3).injective
  have hfr : ∀ (e : ℝ × ℝ → S) (w x s : ℝ), IsBandOn (EuclideanSpace ℝ (Fin 2)) e w →
      e (Int.fract x, s) = e (x, s) :=
    fun e w x s he => by rw [← he.apply_add_int (Int.fract x) s ⌊x⌋, Int.fract_add_floor]
  have hrepr : ∀ {q : ℝ × ℝ} {n : ℤ}, |q.1 - n| < r → f q ∈ K := fun {q n} hn => by
    rw [hbridge (show |q.1 - n| < 2 * r by linarith)]
    exact ⟨_, ⟨⟨(abs_lt.1 hn).1.le, (abs_lt.1 hn).2.le⟩, siteHeight_mem_Icc hη hη3 q.2⟩, rfl⟩
  have hnear : ∀ {q : ℝ × ℝ}, q ∈ bridgeDomain r → f q ∈ K → ∃ n : ℤ, |q.1 - n| < 2 * r := by
    intro q hq hK
    have hlift : ∀ n : ℤ, |Int.fract q.1 - n| < 2 * r → ∃ n : ℤ, |q.1 - n| < 2 * r := fun n h =>
      ⟨n + ⌊q.1⌋, by
        rw [Int.fract] at h
        push_cast
        rwa [show q.1 - ((n : ℝ) + ⌊q.1⌋) = q.1 - ⌊q.1⌋ - n by ring]⟩
    rcases hq with h | h | ⟨n, hn⟩
    · obtain ⟨n, hn⟩ := (htube (show dist (ψ q.2) 0 < ζ by
          simpa [Real.dist_eq] using (hlow h).2.trans_le hηle.1)).1.1 (Int.fract q.1)
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        (by rw [hfr e₀ w₀ _ _ h₀.isBandOn, ← (hlow h).1]; exact hK)
      exact hlift n hn
    · obtain ⟨n, hn⟩ := (htube (show dist (ψ q.2 - 1) 0 < ζ by
          simpa [Real.dist_eq] using (hhigh h).2.trans_le hηle.1)).1.2 (Int.fract q.1)
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        (by rw [hfr e₁ w₁ _ _ h₁.isBandOn, ← (hhigh h).1]; exact hK)
      exact hlift n hn
    · exact ⟨n, by linarith⟩
  have hlu : ∀ {p q : ℝ × ℝ}, p.2 < 1 → 2 < q.2 → f p ≠ f q := fun {p q} hp hq he => by
    refine (htube (show dist (ψ p.2) 0 < ζ by
      simpa [Real.dist_eq] using (hlow hp).2.trans_le hηle.1)).2 (Int.fract p.1)
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ ?_
    rw [hfr e₀ w₀ _ _ h₀.isBandOn, ← (hlow hp).1, he, (hhigh hq).1, ← hfr e₁ w₁ _ _ h₁.isBandOn]
    obtain ⟨a, b⟩ := abs_lt.1 (((hhigh hq).2).trans_le hηle.2.2.1)
    exact ⟨_, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, a.le, b.le⟩, rfl⟩
  let site : H.SlideSite o :=
    { src := i
      over := j
      src_ne_over := by
        rintro rfl
        exact Set.disjoint_left.1 hd (h₀.range_core ▸ mem_range_self 0)
          (h₀.range_core ▸ mem_range_self 0)
      width := r
      width_pos := hr
      width_le := by linarith
      map := f
      contMDiffAt := fun q hq => (hlocal q hq).1
      periodic := fun x y => by
        simp only [hf, h₀.isBandOn.periodic, h₁.isBandOn.periodic, round_add_one]
        push_cast
        rw [show x + 1 - ((round x : ℝ) + 1) = x - round x by ring]
      injective_mod := fun p hp q hq he => by
        by_cases hb : (∃ n : ℤ, |p.1 - n| < r) ∨ ∃ n : ℤ, |q.1 - n| < r
        · have hK : f p ∈ K := by
            rcases hb with ⟨n, hn⟩ | ⟨n, hn⟩
            exacts [hrepr hn, he ▸ hrepr hn]
          obtain ⟨a, ha⟩ := hnear hp hK
          obtain ⟨b, hb⟩ := hnear hq (he ▸ hK)
          rw [hbridge ha, hbridge hb] at he
          obtain ⟨hs, hu⟩ := hBinj (by linarith) (by linarith) he
          exact ⟨hψinj hs, b - a, by push_cast; linarith⟩
        · rcases hp with hp | hp | hp
          rotate_left 2
          · exact absurd (Or.inl hp) hb
          all_goals rcases hq with hq | hq | hq
          any_goals exact absurd (Or.inr hq) hb
          · rw [(hlow hp).1, (hlow hq).1] at he
            obtain ⟨hs, hn⟩ := h₀.isBandOn.injective_mod _ (hsL hp) _ (hsL hq) he
            exact ⟨hψinj hs, hn⟩
          · exact absurd he (hlu hp hq)
          · exact absurd he.symm (hlu hq hp)
          · rw [(hhigh hp).1, (hhigh hq).1] at he
            obtain ⟨hs, hn⟩ := h₁.isBandOn.injective_mod _ (hsU hp) _ (hsU hq) he
            exact ⟨hψinj (sub_left_injective hs), hn⟩
      bijective_mfderiv := fun q hq => (hlocal q hq).2.bijective
      preservesOrientationAt := fun q hq => by
        rw [Nice.pairOrientation_eq]
        exact (hlocal q hq).2
      alpha_iff := fun q hq => by
        have h0 : f (q.1, 0) = e₀ (q.1, 0) := by simp [hf, ψ, siteHeight_zero]
        have h3 : f (q.1, 3) = e₁ (q.1, 0) := by norm_num [hf, ψ, siteHeight_three]
        rw [h0, h3]
        rcases hq with h | h | ⟨n, hn⟩
        · rw [(hlow h).1, (h₀.curves _ (hsL h)).1]
          simp [h, show ¬2 < q.2 by linarith]
        · rw [(hhigh h).1, (h₁.curves _ (hsU h)).1]
          simp [h, show ¬q.2 < 1 by linarith]
        · have hn2 : |q.1 - n| < 2 * r := by linarith
          have hsrc : ∀ y, f (q.1, y) ∉ H.alphaUnion := fun y => by
            rw [hbridge (q := (q.1, y)) hn2]
            exact (hcz _ (hmem _)).1
          refine iff_of_false (by simpa using hsrc q.2) ?_
          rintro (⟨-, h⟩ | ⟨-, h⟩)
          exacts [hsrc 0 (h0 ▸ h), hsrc 3 (h3 ▸ h)]
      alpha_notMem := fun x hx => by
        have hx2 : |x - (0 : ℤ)| < 2 * r := by push_cast; rw [sub_zero]; linarith
        rw [hbridge (q := (x, 0)) hx2, hbridge (q := (x, 3)) hx2]
        exact ⟨(hcz _ (hmem _)).1, (hcz _ (hmem _)).1⟩
      beta_iff := fun q hq => by
        have e0 : ψ q.2 = 0 ↔ q.2 = 0 := by
          exact ⟨fun h => hψinj (h.trans siteHeight_zero.symm),
            fun h => by rw [h]; exact siteHeight_zero⟩
        have e3 : ψ q.2 = 1 ↔ q.2 = 3 := by
          exact ⟨fun h => hψinj (h.trans siteHeight_three.symm),
            fun h => by rw [h]; exact siteHeight_three⟩
        rcases hq with h | h | ⟨n, hn⟩
        · rw [(hlow h).1, (h₀.curves _ (hsL h)).2.1, e0]
          exact ⟨Or.inl, fun h' => h'.elim id fun h' => by linarith⟩
        · rw [(hhigh h).1, (h₁.curves _ (hsU h)).2.1, sub_eq_zero, e3]
          exact ⟨Or.inr, fun h' => h'.elim (fun h' => by linarith) id⟩
        · rw [hbridge (show |q.1 - n| < 2 * r by linarith), (hcz _ (hmem _)).2.2.2.2, hcs]
          simp [M, e0, e3]
      range_src := by
        rw [← h₀.range_core]
        simp [hf, ψ, siteHeight_zero]
      range_over := by
        rw [← h₁.range_core]
        norm_num [hf, ψ, siteHeight_three]
      base_notMem := fun l => by
        rintro ⟨q, hq, he⟩
        rcases hq with h | h | ⟨n, hn⟩
        · exact (h₀.curves _ (hsL h)).2.2 ⟨l, ((hlow h).1.symm.trans he).symm⟩
        · exact (h₁.curves _ (hsU h)).2.2 ⟨l, ((hhigh h).1.symm.trans he).symm⟩
        · rw [hbridge (show |q.1 - n| < 2 * r by linarith)] at he
          exact (hcz _ (hmem _)).2.1 ⟨l, he.symm⟩ }
  refine ⟨site, rfl, rfl, fun x => ?_, fun x => ?_⟩
  · simp [site, hf, ψ, siteHeight_zero]
  · norm_num [site, hf, ψ, siteHeight_three]

end CurveSystem

end Canon.Floer.Heegaard

end
