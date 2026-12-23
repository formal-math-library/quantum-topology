/-
Knots with genus one surfaces whose two bands carry any numbers of twists.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.TwistLinking
import Canon.Lemmas.Knot.CassonGordon.TwistSeifert
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.SeifertUnimodular

/-!
# Twisted genus one surfaces

The two plumbed bands of `Knot.TwistModel`, with `n` twists of one band and `b` of the other, are
a Seifert surface of their edge with Seifert matrix `!![b, -1; 0, n]`.

## Main results

* `FarTopology.Rank.Base.exists_seifert_twist`: the knot and its surface.

This file contains auxiliary lemmas only.
-/

open scoped Manifold ContDiff Topology
open Real Set Filter Knot Knot.TwistModel

noncomputable section

namespace FarTopology.Rank.Base

/-- The linking integrals of the core circles with their twisted push-offs. -/
theorem linkingIntegral_coreCircle (n b : ℤ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 10) (i j : Fin 2) :
    linkingIntegral (coreCircle i)
        (fun t => twist n b (coreCircle j t + δ • normal (coreCircle j t))) =
      4 * π * ((!![b, -1; 0, n] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp only [coreCircle, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      sideCircle_add_smul, bottomCircle_add_smul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
  · rw [linkingIntegral_side_side h0 h1]
  · rw [linkingIntegral_side_bottom h0 h1]; simp
  · rw [linkingIntegral_bottom_side h0 h1]; simp
  · rw [linkingIntegral_bottom_bottom h0 h1]

/-- **A knot with a twisted genus one surface**: for all integers `n`, `b` some knot of space
bounds an oriented surface of genus one with Seifert matrix `!![b, -1; 0, n]`. -/
theorem exists_seifert_twist (n b : ℤ) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertMatrix.IsOrientedSurface k F ν ∧ Surface.IsOfType F 1 1 0 ∧
        IsSeifertMatrix.OnSurface F ν (!![b, -1; 0, n] : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hU := isOpen_twistDomain
  have hhU : MapsTo (twist n b) twistDomain twistDomain := fun p hp => twist_mem n b hp
  have hgU : MapsTo (twist (-n) (-b)) twistDomain twistDomain := fun p hp => twist_mem (-n) (-b) hp
  have hgh : LeftInvOn (twist (-n) (-b)) (twist n b) twistDomain :=
    fun p _ => twist_neg_twist n b p
  have hhg : LeftInvOn (twist n b) (twist (-n) (-b)) twistDomain := fun p _ => by
    have := twist_neg_twist (-n) (-b) p
    rwa [neg_neg, neg_neg] at this
  have hh := contDiffOn_twist n b
  have hg := contDiffOn_twist (-n) (-b)
  have hFU := surface_subset_twistDomain
  have hsm : ContDiff ℝ ∞ fun t => twist n b (edgeCurve t) :=
    hh.comp_contDiff contDiff_edgeCurve fun t => hFU (edgeCurve_mem t)
  let k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    Link.ofContDiff (fun _ t => twist n b (edgeCurve t)) (fun _ => hsm)
      (fun _ t => congrArg (twist n b) (periodic_edgeCurve t))
      (fun _ t h => by
        have hd := ((((contDiffOn_twist (-n) (-b)).contDiffAt (hU.mem_nhds
          (hhU (hFU (edgeCurve_mem t))))).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
          ((hsm.differentiable (by simp) t).hasDerivAt)
        rw [h, map_zero, show twist (-n) (-b) ∘ (fun s => twist n b (edgeCurve s)) = edgeCurve from
          funext fun s => twist_neg_twist n b _] at hd
        exact edgeVelocity_ne_zero t ((hasDerivAt_edgeCurve t).unique hd))
      (fun i j _ _ h => ⟨Subsingleton.elim i j, edgeCurve_injective
        (Function.LeftInverse.injective (twist_neg_twist n b) h)⟩)
  obtain ⟨ν', hF', hpos⟩ := IsSeifertMatrix.IsOrientedSurface.exists_image hU hhU hgU hgh hhg hh
    hg (fun p hp => det_twist_pos n b hp) (L' := k)
    (fun _ _ => rfl) isOrientedSurface hFU
  obtain ⟨x₀, a, bas, ha0, ha1, hb⟩ := exists_basis_surface
  have ha : ∀ i t, (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = coreCircle i t := by
    intro i t
    fin_cases i
    · exact ha0 t
    · exact ha1 t
  have hαF : ∀ i t, coreCircle i t ∈ surface := fun i t => ha i t ▸ (a i (Circle.exp t)).2
  have himg : ∀ y : twist n b '' surface, twist (-n) (-b) y ∈ surface := fun y => by
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy, hgh (hFU hx)]
    exact hx
  let e : surface ≃ₜ twist n b '' surface :=
    { toFun := fun x => ⟨twist n b x, mem_image_of_mem _ x.2⟩
      invFun := fun y => ⟨twist (-n) (-b) y, himg y⟩
      left_inv := fun x => Subtype.ext (hgh (hFU x.2))
      right_inv := fun y => by
        obtain ⟨x, hx, hxy⟩ := y.2
        exact Subtype.ext (by show twist n b (twist (-n) (-b) y) = y; rw [← hxy, hgh (hFU hx)])
      continuous_toFun :=
        (hh.continuousOn.comp_continuous continuous_subtype_val fun x => hFU x.2).subtype_mk _
      continuous_invFun :=
        (hg.continuousOn.comp_continuous continuous_subtype_val fun y => by
          obtain ⟨x, hx, hxy⟩ := y.2
          rw [← hxy]
          exact hhU (hFU hx)).subtype_mk himg }
  obtain ⟨b', hb'⟩ := FundamentalGroup.exists_basis_of_homeomorph e bas a hb
  suffices hon : IsSeifertMatrix.OnSurface (twist n b '' surface) ν'
      (!![b, -1; 0, n] : Matrix (Fin 2) (Fin 2) ℤ) by
    obtain ⟨g, hg'⟩ := hF'.1
    obtain ⟨hint, hedge, hν, hunit, ho⟩ := hF'.2
    obtain ⟨y₀, c, bc, hcsm, hbc, hS⟩ := hon
    obtain ⟨hr, -⟩ := det_seifertMatrix_sub_transpose k.isClosed_carrier
      (isCompact_iff_compactSpace.2 hg'.compactSpace) hint hedge hν hunit
      (fun γ w h1 h2 => (ho γ w h1 h2).1) hg'
      (fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
        fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩) c hcsm bc hbc _ hS
    obtain rfl : g = 1 := by omega
    exact ⟨k, _, ν', hF', hg', y₀, c, bc, hcsm, hbc, hS⟩
  refine ⟨e x₀,
    fun i => (e : C(surface, twist n b '' surface)).comp (a i), b', fun i => ?_, hb', ?_⟩
  · show ContDiff ℝ ∞ fun t => twist n b (a i (Circle.exp t))
    simp only [ha, twist_coreCircle]
    exact contDiff_coreCircle i
  show IsSeifertMatrix.OfCurves ν' (fun i t => twist n b (a i (Circle.exp t))) _
  simp only [ha, twist_coreCircle]
  obtain ⟨Φ, hΦ, hΦe⟩ :=
    exists_contDiff_eventuallyEq hU isCompact_surface.isClosed hFU hh
  obtain ⟨W, hW, hFW, hΦW⟩ := mem_nhdsSet_iff_exists.1 hΦe
  obtain ⟨r, hr, hthick⟩ := isCompact_surface.exists_thickening_subset_open hW hFW
  have hΦα : ∀ i t, Φ (coreCircle i t) = coreCircle i t := fun i t =>
    (hΦW (hFW (hαF i t))).trans (twist_coreCircle n b i t)
  have hK : ∀ i j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      linkingIntegral (fun s => Φ (coreCircle i s))
          (fun t => Φ (coreCircle j t) + ε • ν' (Φ (coreCircle j t))) =
        linkingIntegral (fun s => Φ (coreCircle i s))
          (fun t => Φ (coreCircle j t + δ • normal (coreCircle j t))) := fun i j =>
    eventually_linkingIntegral_image_pushOff_eq hΦ isCompact_surface
      (image_congr fun x hx => (hΦW (hFW hx)).symm) hF'.2.1 hF'.2.2.1 contDiff_normal
      hF'.2.2.2.1 (fun p hp => norm_normal hp.1) hF'.2.2.2.2.1
      (fun γ w hγ hd => (hF'.2.2.2.2.2 γ w hγ hd).1)
      (fun p hp => by
        rw [hΦW (hFW hp), Filter.EventuallyEq.fderiv_eq (f₁ := Φ) (f := twist n b)
          (by filter_upwards [hW.mem_nhds (hFW hp)] with y hy using hΦW hy)]
        exact hpos p hp)
      (contDiff_coreCircle i) (contDiff_coreCircle j) (periodic_coreCircle i)
      (periodic_coreCircle j) (hαF i) (hαF j)
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hK i j]
    with ε hε i j
  obtain ⟨δ, hδ, hδr⟩ :=
    ((hε i j).and (Ioo_mem_nhdsGT (show (0 : ℝ) < min r (1 / 10) by positivity))).exists
  have hmove : ∀ t, Φ (coreCircle j t + δ • normal (coreCircle j t)) =
      twist n b (coreCircle j t + δ • normal (coreCircle j t)) := fun t => by
    refine hΦW (hthick (Metric.mem_thickening_iff.2 ⟨coreCircle j t, hαF j t, ?_⟩))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_normal (hαF j t).1, mul_one,
      Real.norm_eq_abs, abs_of_pos hδr.1]
    exact hδr.2.trans_le (min_le_left _ _)
  simp only [hΦα, hmove] at hδ
  refine (Link.curveLinkingNumber_eq_of_linkingIntegral_eq ?_).symm
  rw [show IsSeifertMatrix.pushOff ν' ε (coreCircle j) =
    fun t => coreCircle j t + ε • ν' (coreCircle j t) from rfl, hδ]
  exact linkingIntegral_coreCircle n b hδr.1 (hδr.2.trans_le (min_le_right _ _)) i j


end FarTopology.Rank.Base

end
