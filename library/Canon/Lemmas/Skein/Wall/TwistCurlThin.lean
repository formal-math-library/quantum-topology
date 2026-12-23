/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ThinIsotopic
import Canon.Lemmas.Skein.Wall.TwistCurlIsotopy

/-!
# A full turn is a curl: isotopic thin bands

The four families of framed curves of `Canon.Lemmas.Skein.Wall.TwistCurlFamilies`, which lead
from a band making a full turn about a straight core to the vertical ribbon over a curl, are
implanted here through a fibre chart into a germ of a tangle without any reference to a wall:
the germ at the end of the four stages has thin bands isotopic to those of the given germ
(`Skein.KRel.ThinIsotopic`).  The families may be composed with a diffeomorphism of the chart,
for instance the reflection of the second coordinate, which gives the full turn in the other
sense and the mirror curl, or a shear of the heights.

## Main results

* `Skein.KRel.injective_fderiv_of_leftInverse`: a differentiable map with a differentiable left
  inverse is an immersion.
* `Skein.KRel.IsFramedFamily.exists_thinIsotopic`: one stage; the germ which is the beginning
  of a family of framed curves along a window has thin bands isotopic to those of a germ which
  is its end there.
* `Skein.KRel.IsCurl.exists_thinIsotopic_twist`: the four stages; a germ which is a full turn
  along a window has thin bands isotopic to those of a germ which is the curl there.
* `Skein.KRel.exists_thinIsotopic_curl`: the same for the explicit curl
  `(curlFst, ε curlSnd, curlHeight η)`, `ε = ±1` the sense of the turn, over a strand with any
  smooth height profile, when nothing else lies over the window.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- A differentiable map with a differentiable left inverse has injective derivatives. -/
theorem injective_fderiv_of_leftInverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ μ' : V → V} (hμ : Differentiable ℝ μ) (hμ' : Differentiable ℝ μ')
    (h : LeftInverse μ' μ) (q : V) : Injective (fderiv ℝ μ q) := by
  have hcomp : (fderiv ℝ μ' (μ q)).comp (fderiv ℝ μ q) = ContinuousLinearMap.id ℝ V := by
    rw [← fderiv_comp q (hμ' (μ q)) (hμ q)]
    have hid : μ' ∘ μ = id := funext h
    rw [hid]
    exact fderiv_id
  intro v w hvw
  have := congrArg (fderiv ℝ μ' (μ q)) hvw
  rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hcomp] at this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold I ∞ S] [T2Space S]
  {B : Set S} {L : Type*} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}
  {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {Q : Set (EuclideanSpace ℝ (Fin 3))}

/-- **A family of framed curves, implanted.**  Let the germ of a tangle `(c, a)` be the
beginning of a family of framed curves, seen through an injective immersion `μ` of `ℝ³`, along
a window of the component `k₀` over a fibre chart with true heights: `ψ (μ (K 0 x + t • F 0 x))`
at the parameter `s₀ + ℓ x`, `x₁ ≤ x ≤ x₂`, for `|t| ≤ τ`; and let a set `Q` which contains the
image under `μ` of the box `x₁ ≤ x ≤ x₂`, `|y| ≤ 2`, `|z - z₀| ≤ H` contain no other point of
the cores.  Then there is a germ of a tangle which is the end `ψ (μ (K 1 x + t • F 1 x))` of
the family along the window, for `|t| ≤ τ / 3`, and `(c, a)` off the inner window, whose thin
bands are isotopic to those of `(c, a)`; and `Q` contains no other point of its cores. -/
theorem IsFramedFamily.exists_thinIsotopic {y₁ y₂ z₀ H : ℝ}
    {K F K' : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hfam : IsFramedFamily y₁ y₂ z₀ H K F K')
    (hψ : IsWallChart o W e ψ) (hμ : ContDiff ℝ ∞ μ) (hμinj : Injective μ)
    (hμimm : ∀ q, Injective (fderiv ℝ μ q)) (hg : IsTangleGerm I B c a) {s₀ ℓ x₁ x₂ τ : ℝ}
    (hℓ : 0 < ℓ) (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ) (hH : 0 ≤ H)
    (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ (μ (K 0 x + t • F 0 x)))
    (hQ : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 ∈ Icc x₁ x₂ → |q 1| ≤ 2 → |q 2 - z₀| ≤ H →
      μ q ∈ Q)
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ ψ '' Q →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x)) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGerm I B c' a' ∧ EqOffArc c' c a' a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ∧
      (∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ / 3 →
        Sum.elim c' a' k₀ (s₀ + ℓ * x, t) = ψ (μ (K 1 x + t • F 1 x))) ∧
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c' a' k s ∈ ψ '' Q →
        ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x)) ∧
      ThinIsotopic I B L c c' a a' := by
  refine exists_thinIsotopic_of_implant_stage (L := L) hψ hg hℓ hlt hτ hy hwin
    (M := fun u p => μ (K u p.1 + p.2 • F u p.1)) (hμ.comp hfam.contDiff) hstd hfree
    (fun u x t hx => congrArg μ
      ((hfam.apply_of_notMem u hx t).trans (hfam.apply_of_notMem 0 hx t).symm))
    (fun u hu x _ => ?_) (fun u hu => (hμinj.comp (hfam.injective_core hu)).injOn)
    fun u hu x hx => ?_
  · have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => K u p.1 + p.2 • F u p.1) (x, 0) :=
      ((hfam.contDiff.comp (contDiff_prodMk_right u)).differentiable (by simp)).differentiableAt
    have hcomp : fderiv ℝ (fun p : ℝ × ℝ => μ (K u p.1 + p.2 • F u p.1)) (x, 0) =
        (fderiv ℝ μ (K u x + (0 : ℝ) • F u x)).comp
          (fderiv ℝ (fun p : ℝ × ℝ => K u p.1 + p.2 • F u p.1) (x, 0)) :=
      fderiv_comp (x, (0 : ℝ)) ((hμ.differentiable (by simp)).differentiableAt) hdiff
    rw [hcomp]
    exact (hμimm _).comp (hfam.injective_fderiv hu x)
  · obtain ⟨b0, b1, b2⟩ := hfam.core_mem_box hH hy.1.le hy.2.2.le hu hx
    exact hQ _ b0 b1 b2

variable {X Y Z : ℝ → ℝ} {sE sW ρ η : ℝ}

/-- **A full turn is a given curl: the four stages.**  Let `(X, Y, Z)` be a curl of heights at
most `η` whose second coordinate decreases at the first turning point and increases at the
second one, and whose height increases between the turning points.  Let the germ of a tangle
`(c, a)` be, along a window of chart length `6` about the point `x = d` of a straight
horizontal strand, seen through an injective immersion `μ` of `ℝ³` and a fibre chart with true
heights, the band with the transversal `(0, ν sin θ, cos θ)`, `θ` going from `0` to `2π`; and
let a set `Q` which contains the image under `μ` of the box over the window contain no other
point of the cores.  Then there is a germ of a tangle which is the curl placed at `d` along the
window, and `(c, a)` off the inner window, whose thin bands are isotopic to those of `(c, a)`;
and `Q` contains no other point of its cores. -/
theorem IsCurl.exists_thinIsotopic_twist (hcurl : IsCurl X Y Z sE sW ρ)
    (hZη : ∀ s, |Z s| ≤ η) (hYE : deriv Y sE < 0) (hYW : 0 < deriv Y sW)
    (hZpos : ∀ s ∈ Icc sE sW, 0 < deriv Z s) (hψ : IsWallChart o W e ψ)
    (hμ : ContDiff ℝ ∞ μ) (hμinj : Injective μ) (hμimm : ∀ q, Injective (fderiv ℝ μ q))
    (hg : IsTangleGerm I B c a) {s₀ ℓ d τ z₀ H ν : ℝ} (hℓ : 0 < ℓ) (hℓ6 : ℓ * 6 < 1)
    (hτ : 0 < τ) (hν : 0 < ν) (hηH : η < H)
    (hwin : Icc (s₀ + ℓ * (d - 3)) (s₀ + ℓ * (d + 3)) ⊆
      interior (coreDom (n := n) (m := m) k₀))
    (hQ : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 ∈ Icc (d - 3) (d + 3) → |q 1| ≤ 2 →
      |q 2 - z₀| ≤ H → μ q ∈ Q)
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ ψ '' Q →
      ∃ x ∈ Icc (d - 3) (d + 3), SameParam k k₀ s (s₀ + ℓ * x))
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ0 : ∀ x, x ≤ d - 2 → θ x = 0)
    (hθ1 : ∀ x, d + 2 ≤ x → θ x = 2 * Real.pi)
    (h₁ : ∀ x ∈ Icc (d - 3) (d + 3), ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ (μ (twistGerm ν θ z₀ (x, t)))) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGerm I B c' a' ∧
      EqOffArc c' c a' a k₀ (s₀ + ℓ * (d - 2)) (s₀ + ℓ * (d + 2)) ∧
      (∀ x ∈ Icc (d - 3) (d + 3), ∀ t, |t| ≤ τ / 81 →
        Sum.elim c' a' k₀ (s₀ + ℓ * x, t) = ψ (μ (curlGerm X Y Z z₀ d (x, t)))) ∧
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c' a' k s ∈ ψ '' Q →
        ∃ x ∈ Icc (d - 3) (d + 3), SameParam k k₀ s (s₀ + ℓ * x)) ∧
      ThinIsotopic I B L c c' a a' := by
  have hH : 0 ≤ H := ((abs_nonneg _).trans (hZη 0)).trans hηH.le
  have hlt : ℓ * (d + 3 - (d - 3)) < 1 := by
    have : d + 3 - (d - 3) = 6 := by ring
    rw [this]
    exact hℓ6
  have hy : d - 3 < d - 2 ∧ d - 2 < d + 2 ∧ d + 2 < d + 3 :=
    ⟨by linarith, by linarith, by linarith⟩
  -- the four families, each implanted into the end of the one before
  obtain ⟨c₃, a₃, hg₃, hoff₃, hf₃, hfree₃, he₃⟩ :=
    (hcurl.isFramedFamily_twist hZη hηH z₀ d hν hθ hθ0 hθ1).exists_thinIsotopic (L := L) hψ hμ
      hμinj hμimm hg hℓ hlt hτ hH hy hwin (fun x hx t ht => (h₁ x hx t ht).trans
        (congrArg (fun q => ψ (μ q)) (by
          ext i
          fin_cases i <;> simp [twistGerm, unfoldCore, angleField]
          ring))) hQ hfree
  obtain ⟨c₄, a₄, hg₄, hoff₄, hf₄, hfree₄, he₄⟩ :=
    (hcurl.isFramedFamily_mix hZη hηH hYE hYW z₀ d).exists_thinIsotopic (L := L) hψ hμ hμinj
      hμimm hg₃ hℓ hlt (div_pos hτ three_pos) hH hy hwin
      (fun x hx t ht => (hf₃ x hx t ht).trans (congrArg (fun q => ψ (μ q)) (by simp))) hQ hfree₃
  obtain ⟨c₅, a₅, hg₅, hoff₅, hf₅, hfree₅, he₅⟩ :=
    (hcurl.isFramedFamily_unfold hZη hηH hZpos z₀ d).exists_thinIsotopic (L := L) hψ hμ hμinj
      hμimm hg₄ hℓ hlt (div_pos (div_pos hτ three_pos) three_pos) hH hy hwin
      (fun x hx t ht => (hf₄ x hx t ht).trans (congrArg (fun q => ψ (μ q)) (by simp))) hQ hfree₄
  obtain ⟨c₆, a₆, hg₆, hoff₆, hf₆, hfree₆, he₆⟩ :=
    (hcurl.isFramedFamily_turn hZη hηH z₀ d).exists_thinIsotopic (L := L) hψ hμ hμinj hμimm hg₅
      hℓ hlt (div_pos (div_pos (div_pos hτ three_pos) three_pos) three_pos) hH hy hwin
      (fun x hx t ht => (hf₅ x hx t ht).trans (congrArg (fun q => ψ (μ q)) (by simp))) hQ hfree₅
  refine ⟨c₆, a₆, hg₆, ((hoff₆.trans hoff₅).trans hoff₄).trans hoff₃, fun x hx t ht => ?_,
    hfree₆, he₃.trans hg₃ (he₄.trans hg₄ (he₅.trans hg₅ he₆))⟩
  have ht' : |t| ≤ τ / 3 / 3 / 3 / 3 := by
    have e : τ / 3 / 3 / 3 / 3 = τ / 81 := by ring
    rw [e]
    exact ht
  rw [hf₆ x hx t ht']
  congr 2
  ext i
  fin_cases i <;> simp [curlGerm, unfoldCore, curlField]

/-- **A full turn is the explicit curl.**  Let the germ of a tangle `(c, a)` be, along a window
of chart length `6` about the point `x = d` of a straight strand with the heights `h x`, in a
fibre chart with true heights, the band with the transversal `(0, ν sin θ, cos θ)`, `θ` going
from `0` to `2π`, and let no other point of the cores lie over the rectangle `|x - d| ≤ 3`,
`|y| ≤ 2` of the chart.  Then, for every `η > 0` and for the sign `ε` of `ν`, there is a germ
of a tangle which is along the window the vertical ribbon over the plane curve
`(d + curlFst s, ε curlSnd s)`, `s = x - d`, with the heights `h (d + curlFst s) + curlHeight η s`
of its middle line, and `(c, a)` off the inner window, whose thin bands are isotopic to those
of `(c, a)`; and again no other point of its cores lies over the rectangle. -/
theorem exists_thinIsotopic_curl (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I B c a)
    {s₀ ℓ d τ ν ε η : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hℓ : 0 < ℓ) (hℓ6 : ℓ * 6 < 1)
    (hτ : 0 < τ) (hε : |ε| = 1) (hν : 0 < ε * ν) (hη : 0 < η)
    (hwin : Icc (s₀ + ℓ * (d - 3)) (s₀ + ℓ * (d + 3)) ⊆
      interior (coreDom (n := n) (m := m) k₀))
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c a k s ∈ ψ '' {q | q 0 ∈ Icc (d - 3) (d + 3) ∧ |q 1| ≤ 2} →
      ∃ x ∈ Icc (d - 3) (d + 3), SameParam k k₀ s (s₀ + ℓ * x))
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ0 : ∀ x, x ≤ d - 2 → θ x = 0)
    (hθ1 : ∀ x, d + 2 ≤ x → θ x = 2 * Real.pi)
    (h₁ : ∀ x ∈ Icc (d - 3) (d + 3), ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) =
        ψ !₂[x, ν * t * Real.sin (θ x), h x + t * Real.cos (θ x)]) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGerm I B c' a' ∧
      EqOffArc c' c a' a k₀ (s₀ + ℓ * (d - 2)) (s₀ + ℓ * (d + 2)) ∧
      (∀ x ∈ Icc (d - 3) (d + 3), ∀ t, |t| ≤ τ / 81 →
        Sum.elim c' a' k₀ (s₀ + ℓ * x, t) =
          ψ !₂[d + curlFst (x - d), ε * curlSnd (x - d),
            h (d + curlFst (x - d)) + curlHeight η (x - d) + t]) ∧
      (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        core c' a' k s ∈ ψ '' {q | q 0 ∈ Icc (d - 3) (d + 3) ∧ |q 1| ≤ 2} →
        ∃ x ∈ Icc (d - 3) (d + 3), SameParam k k₀ s (s₀ + ℓ * x)) ∧
      ThinIsotopic I B L c c' a a' := by
  have hεε : ε * ε = 1 := by
    rw [← abs_mul_abs_self, hε, mul_one]
  -- the reflection by `ε` followed by the shear of the heights, and its inverse
  set μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => !₂[q 0, ε * q 1, q 2 + h (q 0)] with hμdef
  set μ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => !₂[q 0, ε * q 1, q 2 - h (q 0)] with hμ'def
  have hμ : ContDiff ℝ ∞ μ := contDiff_vec3 (contDiff_coord 0)
    (contDiff_const.mul (contDiff_coord 1)) ((contDiff_coord 2).add (hh.comp (contDiff_coord 0)))
  have hμ' : ContDiff ℝ ∞ μ' := contDiff_vec3 (contDiff_coord 0)
    (contDiff_const.mul (contDiff_coord 1)) ((contDiff_coord 2).sub (hh.comp (contDiff_coord 0)))
  have hleft : LeftInverse μ' μ := fun q => by
    ext i
    fin_cases i
    · simp [hμdef, hμ'def]
    · simp only [hμdef, hμ'def]
      simp [← mul_assoc, hεε]
    · simp [hμdef, hμ'def]
  obtain ⟨c', a', hg', hoff, hform, hfree', hiso⟩ :=
    (isCurl_curlModel hη).exists_thinIsotopic_twist (L := L) (η := η) (H := η + 1) (z₀ := 0)
      (abs_curlHeight_le hη.le)
      (by rw [deriv_curlSnd_of_mem_neg (by norm_num) (by norm_num)]; norm_num)
      (by rw [deriv_curlSnd_of_mem_pos (by norm_num) (by norm_num)]; norm_num)
      (fun s hs => by
        rw [deriv_curlHeight_of_abs_lt η (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
        positivity)
      hψ hμ hleft.injective
      (injective_fderiv_of_leftInverse (hμ.differentiable (by simp))
        (hμ'.differentiable (by simp)) hleft)
      hg hℓ hℓ6 hτ hν (lt_add_one η) hwin
      (Q := {q | q 0 ∈ Icc (d - 3) (d + 3) ∧ |q 1| ≤ 2})
      (fun q h0 h1 _ => ⟨by simpa [hμdef] using h0, by
        simp only [hμdef]
        simpa [abs_mul, hε] using h1⟩)
      hfree hθ hθ0 hθ1 (fun x hx t ht => (h₁ x hx t ht).trans (congrArg ψ (by
        ext i
        fin_cases i
        · simp [hμdef, twistGerm]
        · simp only [hμdef, twistGerm]
          simp [← mul_assoc, hεε]
        · simp [hμdef, twistGerm]
          ring)))
  refine ⟨c', a', hg', hoff, fun x hx t ht => (hform x hx t ht).trans (congrArg ψ ?_), hfree',
    hiso⟩
  ext i
  fin_cases i
  · simp [hμdef, curlGerm]
  · simp [hμdef, curlGerm]
  · simp [hμdef, curlGerm]
    ring

end Skein.KRel
