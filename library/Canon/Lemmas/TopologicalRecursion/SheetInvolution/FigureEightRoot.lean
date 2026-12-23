/-
The root of the figure-eight knot with its base point at a ramification point.
-/
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.Elliptic
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.FigureEight
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.Root

/-!
# The figure-eight knot with a base point at a ramification point

The functions `x = m ^ 2` and `y` make the curve of the figure-eight knot the smooth model of the
equation `y ^ 2 = x ^ 4 - 2 x ^ 3 - x ^ 2 - 2 x + 1`.  With a base point at a ramification point the
constants of integration vanish, and the root is given by ordinary integrals.

## Main results

* `FurtherTheory.FigureEightCurve.isAffinePiece`: the equation of the curve.
* `FurtherTheory.FigureEightCurve.exists_hasFinitePart_form`: the constants vanish.
* `FurtherTheory.FigureEightCurve.exists_isRamifiedRoot_halfChain`: the root.
-/

noncomputable section

open Set Topology Filter TopologicalRecursion EynardOrantin Polynomial
open FurtherNotions.FigureEightInversion Published2.Hyperelliptic
open scoped Manifold ContDiff

namespace FurtherTheory.FigureEightCurve

/-- The polynomial of the curve, as a polynomial. -/
def curve : ℂ[X] := (X ^ 2 + X + 1) * (X ^ 2 - 3 * X + 1)

/-- Its values. -/
theorem eval_curve (s : ℂ) : curve.eval s = poly s := by simp [curve, poly]

/-- Its coefficients. -/
theorem curve_eq : curve = X ^ 4 - 2 * X ^ 3 - X ^ 2 - 2 * X + 1 := by
  rw [curve]
  ring

/-- It has degree four. -/
theorem natDegree_curve : curve.natDegree = 4 := by
  rw [curve_eq]
  compute_degree!

/-- It is monic. -/
theorem monic_curve : curve.Monic := by
  rw [curve_eq]
  monicity!

/-- It is palindromic. -/
theorem reverse_curve : curve.reverse = curve := by
  ext n
  rw [coeff_reverse, natDegree_curve]
  rcases le_or_gt n 4 with h | h
  · rw [revAt_le h, curve_eq]
    interval_cases n <;> simp [coeff_one, coeff_X]
  · rw [revAt_eq_self_of_lt h]

/-- It has no multiple roots. -/
theorem separable_curve : curve.Separable := separable_iff.2 fun a => by
  rw [eval_curve, ← curve.deriv, show (fun s => curve.eval s) = poly from funext eval_curve]
  exact or_iff_not_imp_left.2 fun h => deriv_poly_ne_zero (not_not.1 h)

/-- The coordinates of the first piece are a bijection to the affine curve. -/
theorem bijOn_coords : BijOn (coords false) (piece false) (affineCurve curve) :=
  ⟨fun _ hr => (coords_sq hr).trans (eval_curve _).symm, fun _ hr _ hr' => eq_of_coords_eq hr hr',
    fun c hc => ⟨point c (Eq.trans hc (eval_curve _)), OnePoint.coe_ne_infty _,
      affine_point c (Eq.trans hc (eval_curve _))⟩⟩

/-- The equation of the curve in `x = m ^ 2` and the second coordinate `y`. -/
theorem isAffinePiece :
    IsAffinePiece (curvePolynomial curve) (piece false) meridianSq fun r => (coords false r).2 := by
  have h1 (r : Surface) (hr : r ∈ piece false) := meridianSq_of_mem_false hr
  have h2 (f : Surface → ℂ) {r : Surface}
      (h : AnalyticAt ℂ (fun z => f ((chartAt ℂ r).symm z)) (chartAt ℂ r r)) :
      MDifferentiableWithinAt 𝓘(ℂ) 𝓘(ℂ) f (piece false) r :=
    (mdifferentiableAt_of_mem_atlas (chart_mem_atlas ℂ r) (mem_chart_source ℂ r)
      h.differentiableAt).mdifferentiableWithinAt
  exact isAffinePiece_curvePolynomial_iff.2 ⟨separable_curve, isOpen_piece false,
    MDifferentiableOn.congr (fun r hr => h2 (fun r => (coords false r).1) (analyticAt_coords hr).1)
      h1, fun r hr => h2 (fun r => (coords false r).2) (analyticAt_coords hr).2.1,
    bijOn_coords.congr fun r hr => Prod.ext (h1 r hr).symm rfl⟩

/-- The inversion maps `y` to `y / x ^ 2`. -/
theorem coords_inversion {r : Surface} (hr : r ∈ piece false) (h0 : meridianSq r ≠ 0) :
    (coords false (inversion r)).2 = (coords false r).2 / meridianSq r ^ 2 := by
  obtain ⟨c, hc, rfl⟩ := exists_point hr
  rw [meridianSq_point] at h0
  rw [inversion, coords_sheetSwap, flip_point h0 hc, meridianSq_point,
    show coords false (point (glue c) (sq_glue h0 hc)) = glue c from
      affine_point _ (sq_glue h0 hc),
    show coords false (point c hc) = c from affine_point _ hc, glue, neg_div, neg_neg]

/-- **The constants vanish.**  Let the path `γ` lead from a ramification point `o` to a point `p` of
the curve.  For each root `a` of the polynomial the finite parts of the integrals of the Weierstrass
form with its double pole over `a`, from `o` to `p` and from `inversion o` to `inversion p`, add up
to the value of `y (1 / a - a) / (2 (x - a) (x - 1 / a))` at `p`. -/
theorem exists_hasFinitePart_form {g : ℕ} {A B : Fin g → ℝ → Surface}
    (S : SpectralCurve meridianSq longitude A B) {a : ℂ} (ha : poly a = 0) {γ : ℝ → Surface}
    {y : Surface → ℂ} (hy : ∀ r, y r = (coords false r).2) {z : ℝ → ℂ}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ piece false ∧ meridianSq (γ s) ≠ 0)
    (h0 : γ 0 ∈ S.ramification) (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) :
    ∃ c₁ c₂, HasFinitePart z (formAlong (PalindromicCurve.form curve a meridianSq y) γ) c₁ ∧
      HasFinitePart z (formAlong (PalindromicCurve.form curve a meridianSq y) (inversion ∘ γ)) c₂ ∧
        c₁ + c₂ = PalindromicCurve.primitive a (meridianSq (γ 1)) (y (γ 1)) := by
  obtain rfl : y = fun r => (coords false r).2 := funext hy
  exact PalindromicCurve.exists_hasFinitePart_form S monic_curve natDegree_curve reverse_curve
    ((eval_curve a).trans ha) isAffinePiece isInversion (fun _ => coords_inversion) hγ hγU h0 h1 hz
    hz2

/-- `FurtherTheory.IsRamifiedRoot` on the curve of the figure-eight knot: at each point `q` near a
ramification point `a` there is a root with base point `a`, and its series is that of the ordinary
integrals over a path `δ` from the other point with the same value of `m ^ 2` to `q` and over the
image of `δ` under the inversion, both taken half. -/
theorem exists_isRamifiedRoot_halfChain : ∃ (A B : Fin 1 → ℝ → Surface)
    (S : SpectralCurve meridianSq longitude A B) (η : Fin 1 → Surface → ℂ)
    (τ : Matrix (Fin 1) (Fin 1) ℂ) (hη : IsPeriodData A B η τ) (vA vB : Fin 1 → ℝ → ℂ),
    ∀ a ∈ S.ramification, ∀ᶠ q in 𝓝[≠] a, ∃ (γ δ : ℝ → Surface) (v z : ℝ → ℂ), γ 0 = a ∧
      γ 1 = q ∧ δ 0 = sheetSwap q ∧ δ 1 = q ∧ ∀ (μ : Fin 1 → ℂ) (ħ : ℂ), ∃ ν r T ζ,
        IsRamifiedRoot S hη isInversion vA vB μ ν γ v z ħ r T ∧
        T ^ 2 = thetaMean τ μ ν ζ (fun p => chainSeries S (Sum.elim (fun _ => 1 / 2) p)
          (Sum.elim ![δ, inversion ∘ δ] B)) * (thetaMean τ μ ν ζ fun p => chainSeries S p B)⁻¹ := by
  have hF : {r : Surface | sheetSwap r = r}.Finite := by
    obtain ⟨A, B, hAB, -⟩ := exists_isMarking_isLogBranch countable_empty
    obtain ⟨S⟩ := nonempty_spectralCurve hAB
    exact S.ramification.finite_toSet.subset fun r hr => (mem_ramification_iff S).2 hr
  obtain ⟨A, B, hAB, hF, vA, vB, hv⟩ := exists_isMarking_isLogBranch hF.countable
  obtain ⟨S⟩ := nonempty_spectralCurve hAB
  obtain ⟨η, τ, hη⟩ := Marking.exists_isPeriodData hAB
  refine ⟨A, B, S, η, τ, hη, vA, vB, fun a ha => ?_⟩
  have hja : sheetSwap a = a := (mem_ramification_iff S).1 ha
  have hj : Tendsto sheetSwap (𝓝[≠] a) (𝓝[≠] a) := tendsto_nhdsWithin_iff.2
    ⟨(contMDiff_sheetSwap.continuous.tendsto' a a hja).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun q hq h => hq (by
        rw [mem_singleton_iff, ← sheetSwap_sheetSwap q, mem_singleton_iff.1 h, hja])⟩
  have hS : ∀ᶠ q in 𝓝[≠] a, q ∉ S.ramification := by
    have h := (S.ramification.finite_toSet.sdiff (t := {a})).isClosed.compl_mem_nhds (x := a)
      (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with q h1 h2 h3
    exact h1 ⟨h3, h2⟩
  filter_upwards [GenusOne.eventually_exists_isRamifiedRoot genus_eq_one hη isInversion hv ha
    (inversion_ne S ha), (hj.prodMk tendsto_id).eventually (eventually_exists_path a hS)]
    with q ⟨γ, v, z, h0, h1, h⟩ ⟨δ, hδ, hδ0, hδ1, hδS⟩
  refine ⟨γ, δ, v, z, h0, h1, hδ0, hδ1, fun μ ħ => ?_⟩
  obtain ⟨ν, r, T, hT⟩ := h μ ħ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h2⟩ := (isRamifiedRoot_iff_halfChain S hη isInversion
    (actsAsNeg_inversion hη) isSheetInvolution (actsAsNeg_sheetSwap hη)
    (fun _ => (mem_ramification_iff S).1) (fun i s h => (hF i s).2 ((mem_ramification_iff S).1 h))
    (by rwa [h0]) hδ (by rw [hδ0, h1]) (hδ1.trans h1.symm) (fun s _ => hδS s) rfl).1 hT
  exact ⟨ν, r, T, _, hT, h2⟩

end FurtherTheory.FigureEightCurve

end
