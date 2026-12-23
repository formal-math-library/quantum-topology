/-
Diffeomorphisms of the three-sphere from maps of the tubes of ellipsoids.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SphereLines

/-!
# Maps between ellipsoids

A diffeomorphism between the tubes about the long orbits of two ellipsoids extends to the
three-sphere by the identity.

## Main result

* `SeibergWitten.HeegaardPlug.IsTorusMap.exists_diffeomorph`
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.IsTorusMap

variable {T T' : ℝ}

private theorem map_translate_int {g : ℂ × ℝ → ℂ × ℝ} (hg : IsTorusMap T T' g) (k : ℤ)
    (p : ℂ × ℝ) : g (exp (-(2 * π * k * T * I)) * p.1, p.2 + k * T) =
      (exp (-(2 * π * k * T' * I)) * (g p).1, (g p).2 + k * T') := by
  have h1 (k : ℤ) (S : ℝ) (p : ℂ × ℝ) :
      (exp (-(2 * π * S * I)) * (exp (-(2 * π * k * S * I)) * p.1), p.2 + k * S + S) =
        (exp (-(2 * π * (k + 1 : ℤ) * S * I)) * p.1, p.2 + (k + 1 : ℤ) * S) := by
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  induction k with
  | zero => simp
  | succ k hk =>
    have h2 := hg.map_translate (exp (-(2 * π * (k : ℤ) * T * I)) * p.1, p.2 + (k : ℤ) * T)
    rwa [hk, h1, h1] at h2
  | pred k hk =>
    have h2 := hg.map_translate
      (exp (-(2 * π * (-k - 1 : ℤ) * T * I)) * p.1, p.2 + (-k - 1 : ℤ) * T)
    have h3 := h1 (-k - 1) T' (g p)
    rw [sub_add_cancel] at h3
    rw [h1, sub_add_cancel, hk, ← h3, Prod.mk.injEq] at h2
    exact Prod.ext (mul_left_cancel₀ (exp_ne_zero _) h2.1).symm (add_right_cancel h2.2).symm

/-- The map of the sphere. -/
private theorem exists_map (hT : 0 < T) (hT' : 0 < T')
    {g : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ)} (hg : IsTorusMap T T' g) :
    ∃ G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ p : ℂ × ℝ, ‖p.1‖ < 1 → G (sphereLine T p) = sphereLine T' (g p)) ∧
        ∀ x ∉ sphereLine T '' (ball 0 1 ×ˢ univ), G x = x := by
  let f (p : {p : ℂ × ℝ // ‖p.1‖ < 1}) := sphereLine T p
  let f' (p : {p : ℂ × ℝ // ‖p.1‖ < 1}) := sphereLine T' (g p)
  have hf : f'.FactorsThrough f := fun p q h => by
    have hp := p.2
    have hq := q.2
    obtain ⟨k, hk⟩ := (sphereLine_eq_iff hT (by linarith) (by linarith)).1 h
    refine (sphereLine_eq_iff hT' ?_ ?_).2 ⟨k, ?_⟩
    · linarith [hg.norm_lt_one hT.ne' hT'.ne' hp]
    · linarith [hg.norm_lt_one hT.ne' hT'.ne' hq]
    · rw [hk, hg.map_translate_int]
  refine ⟨Function.extend f f' id, fun p hp => hf.extend_apply id ⟨p, hp⟩, fun x hx =>
    Function.extend_apply' _ _ _ ?_⟩
  rintro ⟨p, rfl⟩
  exact hx ⟨p, ⟨mem_ball_zero_iff.2 p.2, trivial⟩, rfl⟩

/-- **Maps of the tubes** of two ellipsoids extend to the sphere. -/
theorem exists_diffeomorph {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T')
    {g : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ)} (hg : IsTorusMap T T' g) :
    ∃ G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ p : ℂ × ℝ, ‖p.1‖ < 1 → G (sphereLine T p) = sphereLine T' (g p)) ∧
      ∀ x ∉ sphereLine T '' (ball 0 1 ×ˢ univ), G =ᶠ[𝓝 x] id := by
  obtain ⟨G, hG, hG'⟩ := hg.exists_map hT hT'
  obtain ⟨F, hF, hF'⟩ := (hg.symm hT.ne' hT'.ne').exists_map hT' hT
  have hlt {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) := hg.norm_lt_one hT.ne' hT'.ne' hp
  have hU : sphereLine T '' (ball 0 1 ×ˢ univ) = sphereLine T' '' (ball 0 1 ×ˢ univ) := by
    ext x
    obtain ⟨z, w, hx, -⟩ := exists_eq_pairPoint x
    rw [mem_image_sphereLine_iff hT hx, mem_image_sphereLine_iff hT' hx]
  have hd (p : ℂ × ℝ) (hp : ‖p.1‖ < 1) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G (sphereLine T p) := by
    have h1 := hlt hp
    refine isLocalDiffeomorphAt_of_eventually_comp_eq
      (isLocalDiffeomorphAt_sphereLine hT (by linarith)) ((g.isLocalDiffeomorph p).comp _ _
        (isLocalDiffeomorphAt_sphereLine hT' (by linarith))) ?_
    filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds hp] with q hq
      using hG q hq
  have hid (x) (hx : x ∉ sphereLine T '' (ball 0 1 ×ˢ univ)) : G =ᶠ[𝓝 x] id := by
    let r (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ := ‖(y.1 0 + y.1 1 * I : ℂ)‖
    have hr : Continuous r := by fun_prop
    have hr' {y} {z w : ℂ} (hy : y.1 = pairPoint (z, w)) : r y = ‖z‖ := by
      simp only [r, hy, pairPoint_apply, Matrix.cons_val, re_add_im]
    obtain ⟨z, w, h1, -⟩ := exists_eq_pairPoint x
    have h2 : 9 / 20 < r x := by
      rw [mem_image_sphereLine_iff hT h1, not_lt] at hx
      linarith [hr' h1]
    filter_upwards [(isOpen_lt continuous_const hr).mem_nhds h2] with y hy
    by_cases hyU : y ∈ sphereLine T '' (ball 0 1 ×ˢ univ)
    · obtain ⟨p, hp, rfl⟩ := hyU
      have hp1 := mem_ball_zero_iff.1 hp.1
      have h3 := hr' (coe_sphereLine (T := T) (p := p) (by linarith))
      rw [norm_mul, norm_exp_two_pi_mul, one_mul, norm_div, Complex.norm_ofNat] at h3
      have h5 := hg.apply_of_le p (by linarith [show 9 / 20 < r (sphereLine T p) from hy])
      have h6 : ‖(g p).1‖ = ‖p.1‖ := by
        have h := norm_exp_two_pi_mul (-((T' / T - 1) * p.2))
        push_cast at h
        rw [h5, norm_mul, show (-(2 * π * (T' / T - 1) * p.2 * I) : ℂ) =
          2 * π * -((T' / T - 1) * p.2) * I by ring, h, one_mul]
      refine (hG p hp1).trans (Subtype.ext ?_)
      rw [id, coe_sphereLine (by linarith), coe_sphereLine (by linarith), linePair, linePair, h6,
        h5]
      have h7 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
      have h8 : (T' : ℂ) ≠ 0 := ofReal_ne_zero.2 hT'.ne'
      congr 2
      · rw [mul_div_assoc, ← mul_assoc, ← Complex.exp_add]
        push_cast
        ring_nf
      · push_cast
        field_simp
    · exact hG' y hyU
  have hGF : Function.LeftInverse F G := fun x => by
    by_cases hx : x ∈ sphereLine T '' (ball 0 1 ×ˢ univ)
    · obtain ⟨p, hp, rfl⟩ := hx
      have hp1 := mem_ball_zero_iff.1 hp.1
      rw [hG p hp1, hF _ (hlt hp1), g.symm_apply_apply]
    · rw [hG' x hx, hF' x (hU ▸ hx)]
  have hFG : Function.RightInverse F G := fun x => by
    by_cases hx : x ∈ sphereLine T' '' (ball 0 1 ×ˢ univ)
    · obtain ⟨p, hp, rfl⟩ := hx
      have hp1 := mem_ball_zero_iff.1 hp.1
      rw [hF p hp1, hG _ ((hg.symm hT.ne' hT'.ne').norm_lt_one hT'.ne' hT.ne' hp1),
        g.apply_symm_apply]
    · rw [hF' x hx, hG' x (hU ▸ hx)]
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ G := fun x => by
    by_cases hx : x ∈ sphereLine T '' (ball 0 1 ×ˢ univ)
    · obtain ⟨p, hp, rfl⟩ := hx
      exact hd p (mem_ball_zero_iff.1 hp.1)
    · exact isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph x) (hid x hx).symm
  exact ⟨hloc.diffeomorphOfBijective ⟨hGF.injective, hFG.surjective⟩, hG, hid⟩

end SeibergWitten.HeegaardPlug.IsTorusMap
