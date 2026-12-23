import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SphereLevels
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Fields tangent to the spheres about the origin

A field orthogonal to the position, chosen pointwise from convex sets that have smooth local
selections, gives an isotopy keeping the norm whose image of each radial line follows the field.

## Main results

* `Canon.exists_radialField`: glueing of local selections;
* `Canon.exists_radialFlow`: the isotopy of the field;
* `Canon.eq_radialLine_of_hasDerivAt`: a path following the field is the image of a radial line.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace Manifold

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Smooth local selections of convex sets, orthogonal to the position, glue to a smooth field
orthogonal to the position. -/
theorem exists_radialField {t : E → Set E} (ht : ∀ y, Convex ℝ (t y))
    (hloc : ∀ y, ∃ U ∈ 𝓝 y, ∃ s : E → E, ContDiffOn ℝ ∞ s U ∧
      ∀ z ∈ U, ⟪z, s z⟫ = 0 ∧ s z ∈ t z) :
    ∃ w : E → E, ContDiff ℝ ∞ w ∧ (∀ y, ⟪y, w y⟫ = 0) ∧ ∀ y, w y ∈ t y := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞))
    (t := fun y => {v | ⟪y, v⟫ = 0} ∩ t y)
    (fun y => (convex_hyperplane (innerₛₗ ℝ y).isLinear 0).inter (ht y))
    fun y => by
      obtain ⟨U, hU, s, hs, hst⟩ := hloc y
      exact ⟨U, hU, s, hs.contMDiffOn, fun z hz => hst z hz⟩
  exact ⟨g, contMDiff_iff_contDiff.1 g.contMDiff, fun y => (hg y).1, fun y => (hg y).2⟩

/-- A field orthogonal to the position and radii `l ≤ a ≤ u` give an isotopy keeping the norm,
the identity on the radius `a`, that carries each radial line to a path with velocity the unit
position plus the field over `[l, u]`. -/
theorem exists_radialFlow {w : E → E} (hw : ContDiff ℝ ∞ w) (hperp : ∀ y, ⟪y, w y⟫ = 0)
    {l a u : ℝ} (hl : 0 < l) (hla : l ≤ a) (hau : a ≤ u) :
    ∃ ψ : AmbientIsotopy, (∀ t x, ‖ψ.toFun t x‖ = ‖x‖) ∧
      (∀ t x, ‖x‖ = a → ψ.toFun t x = x) ∧
      ∀ v : E, ‖v‖ = 1 → ∀ r ∈ Icc l u, HasDerivAt (fun r => ψ.toFun 1 (r • v))
        (r⁻¹ • ψ.toFun 1 (r • v) + w (ψ.toFun 1 (r • v))) r := by
  let κ : ContDiffBump ((l + u) / 2) :=
    ⟨(u - l) / 2 + l / 4, (u - l) / 2 + l / 2, by linarith, by linarith⟩
  let σ : ContDiffBump (0 : E) := ⟨2, 3, two_pos, by norm_num⟩
  let w' : E × ℝ → E := fun p => (κ p.2 / p.2) • σ p.1 • w (p.2 • p.1)
  have hκ0 : ∀ p : E × ℝ, p.2 < l / 2 → κ p.2 = 0 := fun p hp => κ.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    simp only [κ]; linarith)
  have hw' : ContDiff ℝ ∞ w' := contDiff_iff_contDiffAt.2 fun p => by
    rcases eq_or_ne p.2 0 with h0 | h0
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually_mem
        (Iio_mem_nhds (show p.2 < l / 2 by linarith))] with q hq
      simp [w', hκ0 q hq]
    · exact ((κ.contDiff.comp contDiff_snd).contDiffAt.div contDiffAt_snd h0).smul
        ((σ.contDiff.comp contDiff_fst).smul
          (hw.comp (contDiff_snd.smul contDiff_fst))).contDiffAt
  have hs : HasCompactSupport w' := HasCompactSupport.intro
    (σ.hasCompactSupport.isCompact.prod κ.hasCompactSupport.isCompact) fun p hp => by
    simp only [mem_prod, not_and_or] at hp
    rcases hp with h | h <;> simp [w', image_eq_zero_of_notMem_tsupport h]
  have hp' : ∀ p : E × ℝ, ⟪p.1, w' p⟫ = 0 := fun p => by
    rcases eq_or_ne p.2 0 with h0 | h0
    · simp [w', h0]
    · have := hperp (p.2 • p.1)
      rw [real_inner_smul_left, mul_eq_zero, or_iff_right h0] at this
      simp [w', inner_smul_right, this]
  -- the time: the radius between `3 l / 4` and `u + l / 4`, and `a` near the origin
  let θ : ℝ → ℝ := fun z => a + Real.smoothTransition ((z - l / 2) / (l / 4)) *
    Real.smoothTransition ((u + l / 2 - z) / (l / 4)) * (z - a)
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.add (((Real.smoothTransition.contDiff.comp
    (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))).mul (by fun_prop))
  have hθid : ∀ z ∈ Icc (3 * l / 4) (u + l / 4), θ z = z := fun z hz => by
    simp only [θ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [hz.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [hz.2]))]
    ring
  obtain ⟨ψ, hψn, hψa, hψ⟩ := exists_sphereFlow hw' hs hp' hθ (a := a)
    (show (0 : ℝ) < l / 2 by linarith)
    fun r hr => by
      simp only [θ]
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
      simp
  refine ⟨ψ, hψn, fun t x hx => hψa t x ?_, fun v hv r hr => ?_⟩
  · rw [hx]
    exact hθid a ⟨by linarith, by linarith⟩
  have ha : 0 < a := hl.trans_le hla
  have hn : ‖a • v‖ = a := by simp [norm_smul, hv, abs_of_pos ha]
  obtain ⟨γ, hγ, hγ1, hγa, -⟩ := hψ (a • v) (by
    rw [← norm_ne_zero_iff, hn]; exact ha.ne')
  have hline : ∀ᶠ s in 𝓝 r, ψ.toFun 1 (s • v) = s • γ s := by
    filter_upwards [Ioo_mem_nhds (show 3 * l / 4 < r by linarith [hr.1])
      (show r < u + l / 4 by linarith [hr.2])] with s hs'
    have hs0 : 0 < s := by linarith [hs'.1]
    have hns : ‖s • v‖ = s := by simp [norm_smul, hv, abs_of_pos hs0]
    obtain ⟨γ', hγ', -, hγa', hγz⟩ := hψ (s • v) (by
      rw [← norm_ne_zero_iff, hns]; exact hs0.ne')
    obtain ⟨K, hK⟩ := (hw'.of_le (by simp) : ContDiff ℝ 1 w').lipschitzWith_of_hasCompactSupport
      hs one_ne_zero
    have he : γ' = γ := ODE_solution_unique_univ (v := fun x p => w' (p, x)) (s := fun _ => univ)
      (K := K) (fun x => (LipschitzWith.of_dist_le_mul fun p q => by
        simpa [Prod.dist_eq] using hK.dist_le_mul (p, x) (q, x)).lipschitzOnWith)
      (t₀ := a) (fun x => ⟨hγ' x, mem_univ _⟩) (fun x => ⟨hγ x, mem_univ _⟩) (by
        rw [hγa', hγa, hns, hn, smul_smul, smul_smul, inv_mul_cancel₀ hs0.ne',
          inv_mul_cancel₀ ha.ne'])
    rw [hγz, hns, hθid s ⟨hs'.1.le, hs'.2.le⟩, he]
  have hr0 : 0 < r := hl.trans_le hr.1
  refine (((hasDerivAt_id r).smul (hγ r)).congr_deriv ?_).congr_of_eventuallyEq hline
  rw [hline.self_of_nhds]
  have hκ : κ r = 1 := κ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> simp only [κ] <;> linarith [hr.1, hr.2])
  have hσ : σ (γ r) = 1 := σ.one_of_mem_closedBall (by simp [σ, hγ1])
  simp only [w', hκ, hσ, one_smul, id, smul_smul]
  simp [hr0.ne', add_comm]

/-- A path whose velocity is the unit position plus the field follows the image of a radial
line. -/
theorem eq_radialLine_of_hasDerivAt {ψ : AmbientIsotopy} {w : E → E} {l u : ℝ} (hl : 0 < l)
    (hn : ∀ x, ‖ψ.toFun 1 x‖ = ‖x‖)
    (hψ : ∀ v : E, ‖v‖ = 1 → ∀ r ∈ Icc l u, HasDerivAt (fun r => ψ.toFun 1 (r • v))
      (r⁻¹ • ψ.toFun 1 (r • v) + w (ψ.toFun 1 (r • v))) r)
    {g : ℝ → E} {r₁ r₂ : ℝ} (h₁ : l ≤ r₁) (h₂ : r₂ ≤ u) (hle : r₁ ≤ r₂)
    (hg : ∀ r ∈ Icc r₁ r₂, ‖g r‖ = r ∧
      HasDerivWithinAt g (r⁻¹ • g r + w (g r)) (Icc r₁ r₂) r) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ r ∈ Icc r₁ r₂, g r = ψ.toFun 1 (r • v) := by
  set h : ℝ → E := fun r => r⁻¹ • ψ.invFun 1 (g r)
  have hinv : ∀ x, ‖ψ.invFun 1 x‖ = ‖x‖ := fun x => by
    conv_rhs => rw [← ψ.right_inv 1 x]
    exact (hn _).symm
  have h1 : ∀ r ∈ Icc r₁ r₂, ‖h r‖ = 1 := fun r hr => by
    have hr0 : 0 < r := hl.trans_le (h₁.trans hr.1)
    simp [h, norm_smul, hinv, (hg r hr).1, abs_of_pos hr0, hr0.ne']
  have hback : ∀ r ∈ Icc r₁ r₂, ψ.toFun 1 (r • h r) = g r := fun r hr => by
    simp [h, smul_smul, (hl.trans_le (h₁.trans hr.1)).ne', ψ.right_inv]
  have hd : ∀ r ∈ Icc r₁ r₂, HasDerivWithinAt h 0 (Icc r₁ r₂) r := by
    intro r hr
    have hr0 : 0 < r := hl.trans_le (h₁.trans hr.1)
    have hI : HasDerivWithinAt (fun s => ψ.invFun 1 (g s))
        (fderiv ℝ (ψ.invFun 1) (g r) (r⁻¹ • g r + w (g r))) (Icc r₁ r₂) r :=
      ((ψ.smooth_inv_at 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt r
        (hg r hr).2
    have hL := (((ψ.smooth_inv_at 1).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r
      (hψ (h r) (h1 r hr) r ⟨h₁.trans hr.1, hr.2.trans h₂⟩)
    rw [hback r hr] at hL
    have hL' : fderiv ℝ (ψ.invFun 1) (g r) (r⁻¹ • g r + w (g r)) = h r := by
      refine hL.unique ?_
      have : (ψ.invFun 1 ∘ fun s : ℝ => ψ.toFun 1 (s • h r)) = fun s : ℝ => s • h r :=
        funext fun s => ψ.left_inv 1 _
      rw [this]
      simpa using (hasDerivAt_id r).smul_const (h r)
    rw [hL'] at hI
    refine (((hasDerivAt_inv hr0.ne').hasDerivWithinAt).smul hI).congr_deriv ?_
    simp only [h, smul_smul, ← add_smul]
    convert zero_smul ℝ (ψ.invFun 1 (g r)) using 2
    field_simp
    ring
  refine ⟨h r₁, h1 r₁ (left_mem_Icc.2 hle), fun r hr => ?_⟩
  have hc : h r = h r₁ := constant_of_derivWithin_zero
    (fun s hs => (hd s hs).differentiableWithinAt)
    (fun s hs => ((hd s (Ico_subset_Icc_self hs)).derivWithin
      (uniqueDiffOn_Icc (lt_of_le_of_lt hs.1 hs.2) s (Ico_subset_Icc_self hs)))) r hr
  rw [← hc, hback r hr]

end Canon
