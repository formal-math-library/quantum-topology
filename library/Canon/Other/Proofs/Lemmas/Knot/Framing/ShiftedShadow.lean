import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.Framing.Parallels
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# Shadows shifted to the side

The shadow of a component shifted sideways by a small multiple of its turned velocity. Two shifted
shadows meet once near each transversal meeting point of the shadows, at parameters that are
differentiable in the size of the shifts, and one shifted shadow does not meet its neighbours.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon.Link

variable (L : Link)

/-- The velocity of a shadow turned a quarter anticlockwise. -/
def shadowNormal (i : Fin L.numComponents) (t : ℝ) : ℝ × ℝ :=
  (-(deriv (L.shadow i) t).2, (deriv (L.shadow i) t).1)

/-- The shadow of a component shifted to the left by the multiple `c` of its velocity. -/
def shiftedShadow (i : Fin L.numComponents) (c t : ℝ) : ℝ × ℝ :=
  L.shadow i t + c • L.shadowNormal i t

/-- The turned velocity of a shadow is smooth. -/
lemma contDiff_shadowNormal (i : Fin L.numComponents) : ContDiff ℝ ∞ (L.shadowNormal i) := by
  have hd := (contDiff_infty_iff_deriv.mp (L.contDiff_shadow_infty i)).2
  exact hd.snd.neg.prodMk hd.fst

/-- Shifted shadows have period one. -/
lemma shiftedShadow_add_int (i : Fin L.numComponents) (c t : ℝ) (k : ℤ) :
    L.shiftedShadow i c (t + k) = L.shiftedShadow i c t := by
  simp [shiftedShadow, shadowNormal, shadow_add_int, deriv_shadow_add_int]

/-- The velocity of a shifted shadow. -/
lemma deriv_shiftedShadow (i : Fin L.numComponents) (c t : ℝ) :
    deriv (L.shiftedShadow i c) t =
      deriv (L.shadow i) t + c • deriv (L.shadowNormal i) t :=
  HasDerivAt.deriv (((L.contDiff_shadow_infty i).differentiable (by simp) t).hasDerivAt.add
    (((L.contDiff_shadowNormal i).differentiable (by simp) t).hasDerivAt.const_smul c))

/-- The velocity of a shifted shadow has period one. -/
lemma deriv_shiftedShadow_add_int (i : Fin L.numComponents) (c t : ℝ) (k : ℤ) :
    deriv (L.shiftedShadow i c) (t + k) = deriv (L.shiftedShadow i c) t := by
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f t) (funext fun u => L.shiftedShadow_add_int i c u k)

/-- Near a transversal meeting of two shadows their shifts, in fixed proportions, meet once; the
parameters of the meeting move at the speeds given by Cramer's rule. -/
theorem exists_shifted_meeting {i l : Fin L.numComponents} {s₀ t₀ : ℝ}
    (h0 : L.shadow i s₀ = L.shadow l t₀)
    (hne : planeCross (deriv (L.shadow i) s₀) (deriv (L.shadow l) t₀) ≠ 0) (a b : ℝ) :
    let u := deriv (L.shadow i) s₀
    let v := deriv (L.shadow l) t₀
    ∃ w : ℝ → ℝ × ℝ, w 0 = (s₀, t₀) ∧
      (∀ᶠ ε in 𝓝 0, L.shiftedShadow i (ε * a) (w ε).1 = L.shiftedShadow l (ε * b) (w ε).2) ∧
      (∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, s₀, t₀),
        L.shiftedShadow i (z.1 * a) z.2.1 = L.shiftedShadow l (z.1 * b) z.2.2 → z.2 = w z.1) ∧
      HasDerivAt w
        ((a * (u.1 * v.1 + u.2 * v.2) - b * (v.1 ^ 2 + v.2 ^ 2)) / planeCross u v,
          (a * (u.1 ^ 2 + u.2 ^ 2) - b * (u.1 * v.1 + u.2 * v.2)) / planeCross u v) 0 := by
  intro u v
  let f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun p =>
    (L.shiftedShadow i (p.2 * a) p.1.1 - L.shiftedShadow l (p.2 * b) p.1.2, p.2)
  have hf : ContDiff ℝ ∞ f := by
    refine ContDiff.prodMk ?_ contDiff_snd
    exact (((L.contDiff_shadow_infty i).comp contDiff_fst.fst).add
      ((contDiff_snd.mul contDiff_const).smul
        ((L.contDiff_shadowNormal i).comp contDiff_fst.fst))).sub
      (((L.contDiff_shadow_infty l).comp contDiff_fst.snd).add
        ((contDiff_snd.mul contDiff_const).smul
          ((L.contDiff_shadowNormal l).comp contDiff_fst.snd)))
  have hst := (hf.contDiffAt (x := ((s₀, t₀), (0 : ℝ)))).hasStrictFDerivAt (by simp)
  have hline : ∀ (x : (ℝ × ℝ) × ℝ) (d : (ℝ × ℝ) × ℝ),
      HasDerivAt (fun r : ℝ => f (((s₀, t₀), (0 : ℝ)) + r • x)) d 0 →
      fderiv ℝ f ((s₀, t₀), (0 : ℝ)) x = d := fun x d hr => by
    have hl : HasDerivAt (fun r : ℝ => ((s₀, t₀), (0 : ℝ)) + r • x) x 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add ((s₀, t₀), (0 : ℝ))
    exact (hst.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique hr
  have hsh : ∀ k, ∀ s : ℝ, ∀ x : ℝ, HasDerivAt (fun r => L.shadow k (s + r * x))
      (x • deriv (L.shadow k) s) 0 := fun k s x => by
    have hi : HasDerivAt (fun r : ℝ => s + r * x) x 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const x).const_add s
    exact ((L.contDiff_shadow_infty k).differentiable (by simp) s).hasDerivAt.scomp_of_eq
      (0 : ℝ) hi (by simp)
  have hnl : ∀ k, ∀ s : ℝ, ∀ x y : ℝ, HasDerivAt
      (fun r => (r * y) • L.shadowNormal k (s + r * x)) (y • L.shadowNormal k s) 0 :=
    fun k s x y => by
      have hi : HasDerivAt (fun r : ℝ => s + r * x) x 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const x).const_add s
      have hn := ((L.contDiff_shadowNormal k).differentiable (by simp) s).hasDerivAt.scomp_of_eq
        (0 : ℝ) hi (by simp)
      have hr : HasDerivAt (fun r : ℝ => r * y) y 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).mul_const y
      have : HasDerivAt (fun r : ℝ => (r * y) • L.shadowNormal k (s + r * x))
          ((0 * y) • (x • deriv (L.shadowNormal k) s) + y • L.shadowNormal k (s + 0 * x)) 0 :=
        hr.smul hn
      simpa using this
  have hΛ : ∀ x : (ℝ × ℝ) × ℝ, fderiv ℝ f ((s₀, t₀), (0 : ℝ)) x =
      (x.1.1 • u + (x.2 * a) • L.shadowNormal i s₀ -
        (x.1.2 • v + (x.2 * b) • L.shadowNormal l t₀), x.2) := fun x => by
    refine hline x _ ?_
    have h1 := (hsh i s₀ x.1.1).add (hnl i s₀ x.1.1 (x.2 * a))
    have h2 := (hsh l t₀ x.1.2).add (hnl l t₀ x.1.2 (x.2 * b))
    have hr : HasDerivAt (fun r : ℝ => r * x.2) x.2 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const x.2
    have h3 := HasDerivAt.prodMk (h1.sub h2) hr
    simpa [f, shiftedShadow, mul_assoc] using h3
  simp only [planeCross] at hne
  have hinj : ∀ x, fderiv ℝ f ((s₀, t₀), (0 : ℝ)) x = 0 → x = 0 := fun x hx => by
    rw [hΛ, Prod.mk_eq_zero] at hx
    obtain ⟨hx1, hx2⟩ := hx
    simp [hx2, Prod.ext_iff] at hx1
    obtain ⟨e1, e2⟩ := hx1
    have k1 : x.1.1 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hne
      linear_combination v.2 * e1 - v.1 * e2
    have k2 : x.1.2 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hne
      linear_combination u.2 * e1 - u.1 * e2
    simp [Prod.ext_iff, k1, k2, hx2]
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f ((s₀, t₀), (0 : ℝ))).toLinearMap
    ((injective_iff_map_eq_zero _).2 hinj)).toContinuousLinearEquiv
  have he : HasStrictFDerivAt f (e : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ) ((s₀, t₀), (0 : ℝ)) := hst
  have hfx : f ((s₀, t₀), (0 : ℝ)) = ((0 : ℝ × ℝ), (0 : ℝ)) := by simp [f, shiftedShadow, h0]
  refine ⟨fun ε => (he.localInverse f e _ (0, ε)).1, ?_, ?_, ?_, ?_⟩
  · have h := he.localInverse_apply_image
    rw [hfx] at h
    exact congrArg Prod.fst h
  · have h := he.eventually_right_inverse
    rw [hfx] at h
    have h3 : Tendsto (fun ε : ℝ => ((0 : ℝ × ℝ), ε)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
    filter_upwards [h3.eventually h] with ε hε
    set y := he.localInverse f e _ ((0 : ℝ × ℝ), ε)
    have h2 : y.2 = ε := congrArg Prod.snd hε
    have h1 : (f y).1 = 0 := congrArg Prod.fst hε
    simp only [f, h2, sub_eq_zero] at h1
    exact h1
  · have hmap : Tendsto (fun z : ℝ × ℝ × ℝ => (z.2, z.1)) (𝓝 (0, s₀, t₀))
        (𝓝 ((s₀, t₀), (0 : ℝ))) := Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [hmap.eventually he.eventually_left_inverse] with z hz h
    rw [show f (z.2, z.1) = (0, z.1) from Prod.ext (sub_eq_zero.2 h) rfl] at hz
    exact (congrArg Prod.fst hz).symm
  · have h := he.to_localInverse.hasFDerivAt
    rw [hfx] at h
    have hl : HasDerivAt (fun ε : ℝ => ((0 : ℝ × ℝ), ε)) ((0 : ℝ × ℝ), (1 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ × ℝ)) (hasDerivAt_id' (0 : ℝ))
    have hd := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h.comp_hasDerivAt_of_eq (0 : ℝ) hl rfl)
    set p : ℝ × ℝ := ((a * (u.1 * v.1 + u.2 * v.2) - b * (v.1 ^ 2 + v.2 ^ 2)) / planeCross u v,
      (a * (u.1 ^ 2 + u.2 ^ 2) - b * (u.1 * v.1 + u.2 * v.2)) / planeCross u v) with hp
    have hep : e (p, 1) = ((0 : ℝ × ℝ), (1 : ℝ)) := by
      show fderiv ℝ f ((s₀, t₀), (0 : ℝ)) (p, 1) = _
      rw [hΛ]
      refine Prod.ext ?_ rfl
      simp only [hp, planeCross, shadowNormal, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, one_mul,
        Prod.fst_zero, Prod.snd_zero]
      have hne' : u.1 * v.2 - u.2 * v.1 ≠ 0 := hne
      rw [show deriv (L.shadow i) s₀ = u from rfl, show deriv (L.shadow l) t₀ = v from rfl]
      set D₀ := u.1 * v.2 - u.2 * v.1 with hD₀
      constructor <;> field_simp <;> rw [hD₀] <;> ring
    have hes : e.symm ((0 : ℝ × ℝ), (1 : ℝ)) = (p, 1) := e.symm_apply_eq.2 hep.symm
    simpa [Function.comp_def, hes] using hd

/-- Near a point of a component in general position its shifted shadows determine the parameter
and the shift. -/
theorem exists_injOn_shiftedShadow {i : Fin L.numComponents} {t₀ : ℝ}
    (h : deriv (L.shadow i) t₀ ≠ 0) :
    ∃ U ∈ 𝓝 (t₀, (0 : ℝ)), InjOn (fun p : ℝ × ℝ => L.shiftedShadow i p.2 p.1) U := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p => L.shiftedShadow i p.2 p.1
  have hf : ContDiff ℝ ∞ f := ((L.contDiff_shadow_infty i).comp contDiff_fst).add
    (contDiff_snd.smul ((L.contDiff_shadowNormal i).comp contDiff_fst))
  have hst := (hf.contDiffAt (x := (t₀, (0 : ℝ)))).hasStrictFDerivAt (by simp)
  refine exists_injOn_of_hasStrictFDerivAt hst fun x hx => ?_
  have hl : HasDerivAt (fun r : ℝ => (t₀ + r * x.1, r * x.2)) x 0 := by
    have h1 : HasDerivAt (fun r : ℝ => t₀ + r * x.1) x.1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const x.1).const_add t₀
    have h2 : HasDerivAt (fun r : ℝ => r * x.2) x.2 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const x.2
    exact HasDerivAt.prodMk h1 h2
  have h1 : HasDerivAt (fun r : ℝ => t₀ + r * x.1) x.1 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const x.1).const_add t₀
  have h2 : HasDerivAt (fun r : ℝ => r * x.2) x.2 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const x.2
  have h3 := (((L.contDiff_shadow_infty i).differentiable (by simp) t₀).hasDerivAt.scomp_of_eq
    (0 : ℝ) h1 (by simp)).add (h2.smul
      (((L.contDiff_shadowNormal i).differentiable (by simp) t₀).hasDerivAt.scomp_of_eq
        (0 : ℝ) h1 (by simp)))
  have := (hst.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique h3
  rw [hx] at this
  simp [shadowNormal, Prod.ext_iff] at this
  obtain ⟨e1, e2⟩ := this
  have hsq : (deriv (L.shadow i) t₀).1 ^ 2 + (deriv (L.shadow i) t₀).2 ^ 2 ≠ 0 := fun hq => h
    (Prod.ext (by simpa using ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hq).1)
      (by simpa using ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hq).2))
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hsq) ((mul_eq_zero.1 ?_).resolve_right hsq)
  · linear_combination -(deriv (L.shadow i) t₀).1 * e1 - (deriv (L.shadow i) t₀).2 * e2
  · linear_combination (deriv (L.shadow i) t₀).2 * e1 - (deriv (L.shadow i) t₀).1 * e2

end Canon.Link

end
