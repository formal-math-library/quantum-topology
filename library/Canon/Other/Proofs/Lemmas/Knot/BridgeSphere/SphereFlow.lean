import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Knot.Move
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopies inside the spheres about the origin

A field on the unit sphere that depends on a radius, followed for a time prescribed by the norm,
moves each sphere about the origin in itself, by an ambient isotopy of space.

## Main definitions

* `Canon.slabTime`: a time that follows the radius on a shell.

## Main results

* `Canon.exists_sphereFlow`: the isotopy of a field and a time function;
* `Canon.eq_of_hasDerivAt_sphereField`: its curves follow every path with the same derivatives.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff NNReal RealInnerProductSpace

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A field of compact support on `E × ℝ`, orthogonal to the point, followed from the radius `a`
for the time given by `θ`, which is `a` near `0`, is an ambient isotopy keeping the norm: at its
end the point `x` becomes the value at time `θ ‖x‖` of the curve through the direction of `x`,
scaled back to the norm of `x`. -/
theorem exists_sphereFlow {w : E × ℝ → E} (hw : ContDiff ℝ ∞ w) (hs : HasCompactSupport w)
    (hperp : ∀ p, ⟪p.1, w p⟫ = 0) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {a ε : ℝ} (hε : 0 < ε)
    (hθ0 : ∀ r ≤ ε, θ r = a) :
    ∃ ψ : AmbientIsotopy, (∀ t x, ‖ψ.toFun t x‖ = ‖x‖) ∧
      (∀ t x, θ ‖x‖ = a → ψ.toFun t x = x) ∧
      ∀ x : E, x ≠ 0 → ∃ γ : ℝ → E, (∀ u, HasDerivAt γ (w (γ u, u)) u) ∧ (∀ u, ‖γ u‖ = 1) ∧
        γ a = ‖x‖⁻¹ • x ∧ ψ.toFun 1 x = ‖x‖ • γ (θ ‖x‖) := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hw.continuous
  obtain ⟨K, hK⟩ := (hw.of_le (by simp) : ContDiff ℝ 1 w).lipschitzWith_of_hasCompactSupport hs
    one_ne_zero
  have hV : LipschitzWith K fun p => (w p, (1 : ℝ)) := LipschitzWith.of_dist_le_mul fun p q => by
    simpa [Prod.dist_eq] using hK.dist_le_mul p q
  obtain ⟨Φ, hΦs, hΦ0, hΦa, hΦ⟩ := exists_smoothFlow hV
    (L := ⟨max B 1, le_max_of_le_right zero_le_one⟩)
    (fun p => (by simpa [Prod.norm_def] using max_le_max (hB p) (le_refl (1 : ℝ)) :
      ‖(w p, (1 : ℝ))‖ ≤ max B 1))
    (hw.prodMk contDiff_const)
  have h2 : ∀ s q, (Φ s q).2 = q.2 + s := fun s q => by
    have hd : ∀ u, HasDerivAt (fun u => (Φ u q).2 - u) 0 u := fun u =>
      (((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt u (hΦ q u)).sub
        (hasDerivAt_id u)).congr_deriv (by simp)
    have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv)
      s 0
    simp only [hΦ0, sub_zero] at this
    linarith
  have h1 : ∀ s q, ‖(Φ s q).1‖ = ‖q.1‖ := fun s q => by
    have hd : ∀ u, HasDerivAt (fun u => ‖(Φ u q).1‖ ^ 2) 0 u := fun u =>
      (((ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt u (hΦ q u)).norm_sq
        ).congr_deriv (by simp [hperp])
    have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv)
      s 0
    simpa [hΦ0, sq_eq_sq₀] using this
  let T : ℝ → E → ℝ := fun t x => t * (θ ‖x‖ - a)
  let F : ℝ → E → E := fun t x => ‖x‖ • (Φ (T t x) (‖x‖⁻¹ • x, a)).1
  let G : ℝ → E → E := fun t x => ‖x‖ • (Φ (-T t x) (‖x‖⁻¹ • x, a + T t x)).1
  have hunit : ∀ {x : E}, x ≠ 0 → ‖‖x‖⁻¹ • x‖ = 1 := fun h => norm_smul_inv_norm (𝕜 := ℝ) h
  have hnF : ∀ t x, ‖F t x‖ = ‖x‖ := fun t x => by
    rcases eq_or_ne x 0 with rfl | h
    · simp [F]
    · simp [F, norm_smul, h1, hunit h]
  have hnG : ∀ t x, ‖G t x‖ = ‖x‖ := fun t x => by
    rcases eq_or_ne x 0 with rfl | h
    · simp [G]
    · simp [G, norm_smul, h1, hunit h]
  have hstill : ∀ t x, θ ‖x‖ = a → F t x = x ∧ G t x = x := fun t x h => by
    rcases eq_or_ne x 0 with rfl | hx <;> simp [F, G, T, smul_smul, *]
  have hsmooth : ∀ (H : ℝ → E → E), (∀ q : ℝ × E, q.2 ≠ 0 → ContDiffAt ℝ ∞ (uncurry H) q) →
      (∀ t x, θ ‖x‖ = a → H t x = x) → ContDiff ℝ ∞ (uncurry H) := fun H hne heq =>
    contDiff_iff_contDiffAt.2 fun q => by
      rcases eq_or_ne q.2 0 with hq | hq
      · refine contDiffAt_snd.congr_of_eventuallyEq ?_
        have : ∀ᶠ p in 𝓝 q, ‖p.2‖ < ε :=
          (continuous_snd.norm.tendsto q).eventually (gt_mem_nhds (by simpa [hq] using hε))
        filter_upwards [this] with p hp
        exact heq p.1 p.2 (hθ0 _ hp.le)
      · exact hne q hq
  have hn : ∀ q : ℝ × E, q.2 ≠ 0 → ContDiffAt ℝ ∞ (fun p : ℝ × E => ‖p.2‖) q := fun q hq =>
    (contDiffAt_norm ℝ hq).comp q contDiffAt_snd
  have hT : ∀ q : ℝ × E, q.2 ≠ 0 → ContDiffAt ℝ ∞ (fun p : ℝ × E => T p.1 p.2) q := fun q hq =>
    contDiffAt_fst.mul ((hθ.contDiffAt.comp q (hn q hq)).sub contDiffAt_const)
  have hdir : ∀ q : ℝ × E, q.2 ≠ 0 → ContDiffAt ℝ ∞ (fun p : ℝ × E => ‖p.2‖⁻¹ • p.2) q :=
    fun q hq => ((hn q hq).inv (norm_ne_zero_iff.2 hq)).smul contDiffAt_snd
  refine ⟨⟨F, G, hsmooth F (fun q hq => ?_) (fun t x h => (hstill t x h).1),
    hsmooth G (fun q hq => ?_) (fun t x h => (hstill t x h).2), fun t x => ?_, fun t x => ?_,
    fun x => ?_⟩, hnF, fun t x h => (hstill t x h).1,
    fun x hx => ⟨fun u => (Φ (u - a) (‖x‖⁻¹ • x, a)).1, fun u => ?_, fun u => ?_,
      by simp [hΦ0], by simp [F, T]⟩⟩
  · exact (hn q hq).smul (contDiffAt_fst.comp q (hΦs.contDiffAt.comp q
      ((hT q hq).prodMk ((hdir q hq).prodMk contDiffAt_const))))
  · exact (hn q hq).smul (contDiffAt_fst.comp q (hΦs.contDiffAt.comp q
      ((hT q hq).neg.prodMk ((hdir q hq).prodMk (contDiffAt_const.add (hT q hq))))))
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [F, G]
    have hTT : T t (F t x) = T t x := by simp [T, hnF]
    have he : (‖x‖⁻¹ • F t x, a + T t x) = Φ (T t x) (‖x‖⁻¹ • x, a) := by
      refine Prod.ext ?_ (by rw [h2])
      simp [F, smul_smul, hx]
    show G t (F t x) = x
    simp only [G, hTT, hnF, he, ← hΦa, neg_add_cancel, hΦ0]
    simp [smul_smul, hx]
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [F, G]
    have hTT : T t (G t x) = T t x := by simp [T, hnG]
    have he : (‖x‖⁻¹ • G t x, a) = Φ (-T t x) (‖x‖⁻¹ • x, a + T t x) := by
      refine Prod.ext ?_ ?_
      · simp [G, smul_smul, hx]
      · rw [h2]; simp
    show F t (G t x) = x
    simp only [F, hTT, hnG, he, ← hΦa, add_neg_cancel, hΦ0]
    simp [smul_smul, hx]
  · rcases eq_or_ne x 0 with rfl | hx <;> simp [F, T, smul_smul, *]
  · have h := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt u
      ((hΦ (‖x‖⁻¹ • x, a) (u - a)).comp_sub_const u a)
    have he : ((Φ (u - a) (‖x‖⁻¹ • x, a)).1, u) = Φ (u - a) (‖x‖⁻¹ • x, a) :=
      Prod.ext rfl (by rw [h2]; ring)
    rw [he]
    exact h
  · simp [h1, hunit hx]

/-- A curve of the field that meets a path with the same derivatives follows it. -/
theorem eq_of_hasDerivAt_sphereField {w : E × ℝ → E} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) {γ g : ℝ → E} (hγ : ∀ u, HasDerivAt γ (w (γ u, u)) u)
    (hg : ContDiff ℝ ∞ g) {a b z : ℝ} (hwg : ∀ u ∈ Ico a b, w (g u, u) = deriv g u)
    (h0 : γ a = g a) (hz : z ∈ Icc a b) : γ z = g z := by
  obtain ⟨K, hK⟩ := (hw.of_le (by simp) : ContDiff ℝ 1 w).lipschitzWith_of_hasCompactSupport hs
    one_ne_zero
  exact ODE_solution_unique (v := fun u p => w (p, u)) (K := K)
    (fun u => LipschitzWith.of_dist_le_mul fun p q => by
      simpa [Prod.dist_eq] using hK.dist_le_mul (p, u) (q, u))
    (fun u _ => (hγ u).continuousAt.continuousWithinAt)
    (fun u _ => (hγ u).hasDerivWithinAt) hg.continuous.continuousOn
    (fun u hu => by
      rw [hwg u hu]
      exact ((hg.differentiable (by simp)) u).hasDerivAt.hasDerivWithinAt) h0 hz

/-- The time function that is the radius on `[a, b]` and stays at `a` outside the
`δ`-neighbourhood. -/
def slabTime (a b δ z : ℝ) : ℝ :=
  a + Real.smoothTransition ((z - a + δ) / δ) * Real.smoothTransition ((b + δ - z) / δ) * (z - a)

/-- The time function is smooth. -/
lemma contDiff_slabTime (a b δ : ℝ) : ContDiff ℝ ∞ (slabTime a b δ) :=
  contDiff_const.add (((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))).mul (by fun_prop))

variable {a b δ z : ℝ}

/-- The time function is the radius on `[a, b]`. -/
lemma slabTime_of_mem (hδ : 0 < δ) (hz : z ∈ Icc a b) : slabTime a b δ z = z := by
  rw [slabTime, Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith [hz.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith [hz.2]))]
  ring

/-- The time function is `a` outside the neighbourhood. -/
lemma slabTime_of_le (hδ : 0 < δ) (hz : z ≤ a - δ ∨ b + δ ≤ z) : slabTime a b δ z = a := by
  rw [slabTime]
  rcases hz with h | h
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
    ring
  · rw [Real.smoothTransition.zero_of_nonpos (x := (b + δ - z) / δ)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
    ring

end Canon
