import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# Boundaries of discs that cross a graph once

A smooth disc in space that meets a closed graph only in its centre, there crossing a strand
positively, is bounded by a loop homologous to a meridian of the strand in the complement of the
graph in the sphere.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_meridian_of_disc`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real unitInterval

namespace Canon.EmbeddedRibbonGraph

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) E3)

/-- The boundary of a disc of space that meets a closed graph only in its centre, a point of a
strand off the coupons that it crosses positively, is homologous to a meridian of the strand. -/
theorem exists_meridian_of_disc (hT : T.numEnds = 0) {e : T.Strand} {t₀ : ℝ}
    (ht₀ : t₀ ∈ T.domain e) (hpQ : T.curve e t₀ ∉ T.couponImage) {H : ℝ × ℝ → E3}
    (hH : ContDiff ℝ ∞ H) (hH0 : H 0 = T.curve e t₀)
    (hdet : 0 < LinearMap.det
      ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).smulRight (deriv (T.curve e) t₀) +
        ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).smulRight (fderiv ℝ H 0 (1, 0)) +
          (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).smulRight (fderiv ℝ H 0 (0, 1)))).toLinearMap)
    (honly : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 ≤ 1 → H u ∈ T.image → u = 0)
    {γ : C(Circle, ↥(toSphereThree '' T.image)ᶜ)}
    (hγ : ∀ w : Circle, (γ w : SphereThree) = toSphereThree (H ((w : ℂ).re, (w : ℂ).im))) :
    ∃ μ : C(Circle, ↥(toSphereThree '' T.image)ᶜ),
      IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' T.image)
        (fun t => toSphereThree (T.curve e t)) (T.domain e) μ ∧
      loopHomologyClass γ = loopHomologyClass μ := by
  obtain ⟨φ, hloc, hinj, hor, hK, ⟨k, hk, hplane⟩, hs⟩ :=
    T.exists_strandChart_of_plane hT ht₀ hpQ hH hH0 hdet
  -- points of the plane near the centre
  have hbox : ∀ a b : ℝ, |a| < k * (π / 2) → |b| < k * (π / 2) → H (a, b) ∈ T.image →
      a = 0 ∧ b = 0 := fun a b ha hb hm => by
    have hr : ∀ {a : ℝ}, |a| < k * (π / 2) → k * Real.arctan (Real.tan (a / k)) = a :=
      fun {a} h => by
      have h' := abs_lt.1 h
      rw [Real.arctan_tan (by rw [lt_div_iff₀ hk]; linarith [h'.1])
        (by rw [div_lt_iff₀ hk]; linarith [h'.2]), mul_div_cancel₀ _ hk.ne']
    rw [show (a, b) = (k * Real.arctan (Real.tan (a / k)), k * Real.arctan (Real.tan (b / k)))
      by rw [hr ha, hr hb], ← hplane, hK] at hm
    have h0 : Real.tan (a / k) = 0 ∧ Real.tan (b / k) = 0 := by simpa using hm
    refine ⟨?_, ?_⟩
    · rw [← hr ha, h0.1, Real.arctan_zero, mul_zero]
    · rw [← hr hb, h0.2, Real.arctan_zero, mul_zero]
  set ρ : ℝ := min k (1 / 2) with hρdef
  have hρ : 0 < ρ := lt_min hk (by norm_num)
  let A : Circle → ℝ × ℝ := fun w => (Real.arctan (w : ℂ).re, Real.arctan (w : ℂ).im)
  have hA : Continuous A := by simp only [A]; fun_prop
  have hA0 : ∀ w : Circle, A w ≠ 0 := fun w h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Circle.coe_ne_zero w (Complex.ext (Real.arctan_eq_zero_iff.1 h1)
      (Real.arctan_eq_zero_iff.1 h2))
  have hle : ∀ x : ℝ, |Real.arctan x| ≤ |x| := fun x => by
    have key : ∀ y : ℝ, 0 ≤ y → Real.arctan y ≤ y := fun y hy => by
      simpa using Real.le_tan (Real.arctan_nonneg.2 hy) (Real.arctan_lt_pi_div_two y)
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (Real.arctan_nonneg.2 hx)]
      exact key x hx
    · rw [abs_of_nonpos hx, abs_of_nonpos (Real.arctan_le_zero.2 hx), ← Real.arctan_neg]
      exact key _ (neg_nonneg.2 hx)
  -- the first homotopy scales, the second straightens
  have hne₁ : ∀ (s : I) (w : Circle),
      toSphereThree (H (((1 - (s : ℝ)) * k + s * ρ) • A w)) ∈ (toSphereThree '' T.image)ᶜ :=
    fun s w h => by
      rw [toSphereThree_injective.mem_set_image] at h
      set c := (1 - (s : ℝ)) * k + s * ρ
      have hc : 0 < c ∧ c ≤ k := by
        have := min_le_left k (1 / 2)
        constructor <;> nlinarith [s.2.1, s.2.2]
      have hb : ∀ x : ℝ, |c * Real.arctan x| < k * (π / 2) := fun x => by
        rw [abs_mul, abs_of_pos hc.1]
        exact mul_lt_mul' hc.2 (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _,
          Real.arctan_lt_pi_div_two _⟩) (abs_nonneg _) hk
      obtain ⟨h1, h2⟩ := hbox _ _ (hb _) (hb _) (by simpa [A] using h)
      exact hA0 w (Prod.ext ((mul_eq_zero.1 h1).resolve_left hc.1.ne')
        ((mul_eq_zero.1 h2).resolve_left hc.1.ne'))
  have hne₂ : ∀ (s : I) (w : Circle),
      toSphereThree (H ((1 - (s : ℝ)) • ρ • A w + (s : ℝ) • ((w : ℂ).re, (w : ℂ).im))) ∈
        (toSphereThree '' T.image)ᶜ :=
    fun s w h => by
      rw [toSphereThree_injective.mem_set_image] at h
      obtain ⟨hs0, hs1⟩ := s.2
      set x := (w : ℂ).re
      set y := (w : ℂ).im
      have hnorm : x ^ 2 + y ^ 2 = 1 := by
        have := Circle.normSq_coe w
        rw [Complex.normSq_apply] at this
        nlinarith [this]
      -- a coordinate is shortened and keeps its sign
      have hcoord : ∀ x : ℝ, ((1 - (s : ℝ)) * (ρ * Real.arctan x) + s * x) ^ 2 ≤ x ^ 2 ∧
          ((1 - (s : ℝ)) * (ρ * Real.arctan x) + s * x = 0 → x = 0) := fun x => by
        have hρ2 : ρ ≤ 1 / 2 := min_le_right _ _
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · have h1 : Real.arctan x < 0 := Real.arctan_lt_zero.2 hx
          have h2 : x ≤ Real.arctan x := by
            have := hle x; rw [abs_of_neg h1, abs_of_neg hx] at this; linarith
          have h3 : x ≤ ρ * Real.arctan x := by nlinarith
          have h4 : ρ * Real.arctan x < 0 := mul_neg_of_pos_of_neg hρ h1
          have h5 : (1 - (s : ℝ)) * (ρ * Real.arctan x) + s * x < 0 := by
            rcases hs0.eq_or_lt with e | e
            · simpa [← e] using h4
            · linarith [mul_neg_of_pos_of_neg e hx,
                mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs1) h4.le]
          have h6 : x ≤ (1 - (s : ℝ)) * (ρ * Real.arctan x) + s * x := by
            linarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hs1)]
          exact ⟨by nlinarith [mul_nonneg_of_nonpos_of_nonpos h5.le (sub_nonpos.2 h6)],
            fun e => absurd e h5.ne⟩
        · simp
        · have h1 : 0 < Real.arctan x := Real.arctan_pos.2 hx
          have h2 : Real.arctan x ≤ x := by
            have := hle x; rwa [abs_of_pos h1, abs_of_pos hx] at this
          have h3 : ρ * Real.arctan x ≤ x := by nlinarith
          have h4 : 0 < ρ * Real.arctan x := mul_pos hρ h1
          have h5 : 0 < (1 - (s : ℝ)) * (ρ * Real.arctan x) + s * x := by
            rcases hs0.eq_or_lt with e | e
            · simpa [← e] using h4
            · linarith [mul_pos e hx, mul_nonneg (sub_nonneg.2 hs1) h4.le]
          have h6 : (1 - (s : ℝ)) * (ρ * Real.arctan x) + s * x ≤ x := by
            linarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hs1)]
          exact ⟨by nlinarith [mul_nonneg h5.le (sub_nonneg.2 h6)],
            fun e => absurd e h5.ne'⟩
      have h0 := honly _ (by
        simp only [A, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        linarith [(hcoord x).1, (hcoord y).1]) h
      simp only [A, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk_eq_zero] at h0
      rw [(hcoord x).2 h0.1, (hcoord y).2 h0.2] at hnorm
      norm_num at hnorm
  have hcH : Continuous fun u : ℝ × ℝ => toSphereThree (H u) :=
    continuous_toSphereThree.comp hH.continuous
  let μ : C(Circle, ↥(toSphereThree '' T.image)ᶜ) :=
    ⟨fun w => ⟨toSphereThree (φ !₂[(w : ℂ).re, (w : ℂ).im, 0]), fun h => by
      rw [toSphereThree_injective.mem_set_image, hK] at h
      exact Circle.coe_ne_zero w (Complex.ext (by simpa using h.1) (by simpa using h.2))⟩,
    (by simp only [hplane]; exact hcH.comp (by fun_prop) :
      Continuous fun w : Circle => toSphereThree (φ !₂[(w : ℂ).re, (w : ℂ).im, 0])).subtype_mk
        fun w h => by
          rw [toSphereThree_injective.mem_set_image, hK] at h
          exact Circle.coe_ne_zero w (Complex.ext (by simpa using h.1) (by simpa using h.2))⟩
  let ν : C(Circle, ↥(toSphereThree '' T.image)ᶜ) :=
    ⟨fun w => ⟨toSphereThree (H (ρ • A w)), by simpa using hne₁ 1 w⟩,
      (hcH.comp (hA.const_smul ρ) :
        Continuous fun w : Circle => toSphereThree (H (ρ • A w))).subtype_mk
          fun w => by simpa using hne₁ 1 w⟩
  have H₁ : μ.Homotopic ν := ⟨
    { toFun := fun p => ⟨_, hne₁ p.1 p.2⟩
      continuous_toFun := (hcH.comp (by
        simp only [A]; fun_prop)).subtype_mk _
      map_zero_left := fun w => Subtype.ext (by
        show toSphereThree (H _) = toSphereThree (φ _)
        rw [hplane]
        simp [A])
      map_one_left := fun w => Subtype.ext (by
        show toSphereThree (H _) = toSphereThree (H (ρ • A w))
        simp) }⟩
  have H₂ : ν.Homotopic γ := ⟨
    { toFun := fun p => ⟨_, hne₂ p.1 p.2⟩
      continuous_toFun := (hcH.comp (by
        simp only [A]; fun_prop)).subtype_mk _
      map_zero_left := fun w => Subtype.ext (by
        show toSphereThree (H _) = toSphereThree (H (ρ • A w))
        simp)
      map_one_left := fun w => Subtype.ext (by
        show toSphereThree (H _) = (γ w : SphereThree)
        rw [hγ]
        simp) }⟩
  let μ' : C(Circle, ↥T.imageᶜ) :=
    ⟨fun w => ⟨φ !₂[(w : ℂ).re, (w : ℂ).im, 0], fun h => by
      rw [hK] at h
      exact Circle.coe_ne_zero w (Complex.ext (by simpa using h.1) (by simpa using h.2))⟩,
    (by simp only [hplane]; exact hH.continuous.comp (by fun_prop) :
      Continuous fun w : Circle => φ !₂[(w : ℂ).re, (w : ℂ).im, 0]).subtype_mk _⟩
  have hμ' : IsMeridianLoop (standardOrientation 3) T.image (T.curve e) (T.domain e) μ' :=
    ⟨φ, hloc, hinj, hor, hK, hs, fun w => rfl⟩
  exact ⟨μ, hμ'.map_isLocalDiffeomorph (o' := ManifoldOrientation.sphere 3)
    CircleSurgery.isLocalDiffeomorphAt_toSphereThree toSphereThree_injective
    preservesOrientationAt_toSphereThree (fun x => toSphereThree_injective.mem_set_image)
    strictMono_id continuous_id (mapsTo_id _) (fun t _ => rfl) fun w => rfl,
    loopHomologyClass_eq_of_homotopic (H₁.trans H₂).symm⟩

end Canon.EmbeddedRibbonGraph

end
