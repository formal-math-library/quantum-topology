/-
Attaching circles of the two solid tori of real projective three-space.
-/
import Canon.Lemmas.Manifold3.AttachingCircles
import Canon.Lemmas.Manifold3.CliffordChart
import Canon.Lemmas.Manifold3.ProjectiveCover
import Canon.Lemmas.Topology.CliffordTorus

/-!
# Attaching circles in a quotient of the 3-sphere by the antipodal map

The circle `u ↦ (c u, a) / √2` on the Clifford torus of the unit sphere of `ℂ × ℂ` bounds the
disc `z ↦ (c z / √2, a √(1 - ‖z‖² / 2))` in the solid torus `‖p.1‖ ≤ ‖p.2‖`. Neither the circle
nor the disc contains two opposite points, so both embed in a quotient of the sphere by the
antipodal map, and the image of the circle is an attaching circle of the image of the solid
torus: its complement in the image of the Clifford torus is the image of one open annulus.

## Main results

* `Manifold3.isAttachingCircles_clifford_quotient`: the statement for a continuous map from the
  unit sphere of `ℂ × ℂ` to a Hausdorff space whose fibres are the pairs of opposite points.
* `Manifold3.isAttachingCircles_projectiveCover_lower`,
  `Manifold3.isAttachingCircles_projectiveCover_upper`: the images in real projective
  three-space of a lower and of an upper circle of the Clifford torus of the unit sphere of
  `EuclideanSpace ℝ (Fin 4)` are attaching circles of the images of the two solid tori.
-/

open Metric Set Topology
open scoped Real

noncomputable section

namespace Manifold3

section Circle

theorem coe_circle_exp_pi : ((Circle.exp π : Circle) : ℂ) = -1 := by
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]

theorem circle_exp_im_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : 0 < ((Circle.exp θ : Circle) : ℂ).im := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2

/-- A complex number of norm one with positive imaginary part is `exp (i θ)` for an angle `θ`
strictly between `0` and `π`. -/
theorem exists_exp_eq_of_im_pos {w : ℂ} (hw : ‖w‖ = 1) (him : 0 < w.im) :
    ∃ θ ∈ Ioo 0 π, w = Complex.exp (θ * Complex.I) := by
  have h1 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at h
    linarith
  have hre1 : w.re < 1 := by nlinarith
  have hre2 : -1 < w.re := by nlinarith
  refine ⟨Real.arccos w.re, ⟨Real.arccos_pos.2 hre1, Real.arccos_lt_pi.2 hre2⟩, ?_⟩
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos hre2.le hre1.le]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arccos]
    have h2 : 1 - w.re ^ 2 = w.im ^ 2 := by linarith
    rw [h2, Real.sqrt_sq him.le]

/-- A point `t` of the circle other than `a` and `-a` lies on the open half circle from `a` to
`-a`, or its opposite does. -/
theorem circle_exists_exp (t a : Circle) (h1 : t ≠ a) (h2 : t ≠ a * Circle.exp π) :
    ∃ θ ∈ Ioo 0 π, t = a * Circle.exp θ ∨ t * Circle.exp π = a * Circle.exp θ := by
  have hw : ‖((a⁻¹ * t : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
  have hsq : ((a⁻¹ * t : Circle) : ℂ).re ^ 2 + ((a⁻¹ * t : Circle) : ℂ).im ^ 2 = 1 := by
    have h := Complex.sq_norm ((a⁻¹ * t : Circle) : ℂ)
    rw [hw, Complex.normSq_apply] at h
    linarith
  have him : ((a⁻¹ * t : Circle) : ℂ).im ≠ 0 := by
    intro h0
    rw [h0] at hsq
    have h3 : ((a⁻¹ * t : Circle) : ℂ).re = 1 ∨ ((a⁻¹ * t : Circle) : ℂ).re = -1 := by
      have h4 : (((a⁻¹ * t : Circle) : ℂ).re - 1) * (((a⁻¹ * t : Circle) : ℂ).re + 1) = 0 := by
        linarith
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases h3 with h3 | h3
    · apply h1
      have h6 : a⁻¹ * t = 1 := Circle.ext (Complex.ext (by simpa using h3) (by simpa using h0))
      rw [← mul_one a, ← h6, mul_inv_cancel_left]
    · apply h2
      have h6 : a⁻¹ * t = Circle.exp π := Circle.ext (by
        rw [coe_circle_exp_pi]
        exact Complex.ext (by simpa using h3) (by simpa using h0))
      rw [← h6, mul_inv_cancel_left]
  rcases lt_or_gt_of_ne him with hneg | hpos
  · have hw' : ‖-((a⁻¹ * t : Circle) : ℂ)‖ = 1 := by rw [norm_neg, hw]
    obtain ⟨θ, hθ, he⟩ := exists_exp_eq_of_im_pos hw' (by simpa using hneg)
    refine ⟨θ, hθ, Or.inr ?_⟩
    have h6 : a⁻¹ * t * Circle.exp π = Circle.exp θ := Circle.ext (by
      rw [Circle.coe_mul, coe_circle_exp_pi, Circle.coe_exp, ← he]
      ring)
    rw [← h6, ← mul_assoc, mul_inv_cancel_left]
  · obtain ⟨θ, hθ, he⟩ := exists_exp_eq_of_im_pos hw hpos
    refine ⟨θ, hθ, Or.inl ?_⟩
    have h6 : a⁻¹ * t = Circle.exp θ := Circle.ext (by rw [Circle.coe_exp, ← he])
    rw [← h6, mul_inv_cancel_left]

end Circle

section Quotient

variable {N : Type*} [TopologicalSpace N] [T2Space N]

/-- Let `q` be a continuous map from the unit sphere of `ℂ × ℂ` to a Hausdorff space whose
fibres are the pairs of opposite points. The image of the circle `u ↦ (c u, a) / √2` of the
Clifford torus is an attaching circle of the image of the solid torus `‖p.1‖ ≤ ‖p.2‖`. -/
theorem isAttachingCircles_clifford_quotient
    {q : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} → N} (hq : Continuous q)
    (hfib : ∀ p p' : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      q p = q p' ↔ p' = p ∨ (p' : ℂ × ℂ) = -(p : ℂ × ℂ))
    (a c : Circle) {γ : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hγ : ∀ i u, (γ i u : ℂ × ℂ) = ((c : ℂ) * (u : ℂ) / √2, (a : ℂ) / √2)) :
    IsAttachingCircles
      (q '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖})
      (q '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      (fun i => q ∘ γ i) := by
  have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hc2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcn : ∀ w : ℂ, ‖w / (√2 : ℝ)‖ = ‖w‖ / √2 := fun w => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hcirc : ∀ u : Circle, ‖(u : ℂ) / (√2 : ℝ)‖ = 1 / √2 := fun u => by
    rw [hcn, Circle.norm_coe]
  have hcu : ∀ u : Circle, ‖(c : ℂ) * (u : ℂ) / (√2 : ℝ)‖ = 1 / √2 := fun u => by
    rw [hcn, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul]
  have hfst : ∀ i u, (γ i u : ℂ × ℂ).1 = (c : ℂ) * (u : ℂ) / √2 := fun i u => by rw [hγ]
  have hsnd : ∀ i u, (γ i u : ℂ × ℂ).2 = (a : ℂ) / √2 := fun i u => by rw [hγ]
  -- the two solid tori are invariant under the antipodal map
  have hmem₁ : ∀ p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      q p ∈ q '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
        ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ↔ ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖ := by
    intro p
    constructor
    · rintro ⟨p', hp', h⟩
      have hp'' : ‖(p' : ℂ × ℂ).1‖ ≤ ‖(p' : ℂ × ℂ).2‖ := hp'
      rcases (hfib p' p).1 h with rfl | h2
      · exact hp''
      · rw [h2, Prod.fst_neg, Prod.snd_neg, norm_neg, norm_neg]
        exact hp''
    · exact fun h => mem_image_of_mem q h
  have hmem₂ : ∀ p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      q p ∈ q '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
        ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} ↔ ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖ := by
    intro p
    constructor
    · rintro ⟨p', hp', h⟩
      have hp'' : ‖(p' : ℂ × ℂ).2‖ ≤ ‖(p' : ℂ × ℂ).1‖ := hp'
      rcases (hfib p' p).1 h with rfl | h2
      · exact hp''
      · rw [h2, Prod.fst_neg, Prod.snd_neg, norm_neg, norm_neg]
        exact hp''
    · exact fun h => mem_image_of_mem q h
  have hane : ∀ {x : ℂ}, (a : ℂ) * x = -((a : ℂ) * x) → x = 0 := fun {x} h => by
    have h1 : (a : ℂ) * x = 0 := by linear_combination (1 / 2 : ℂ) * h
    exact (mul_eq_zero.1 h1).resolve_left (Circle.coe_ne_zero a)
  refine ⟨fun i => ?_, fun i => ?_, fun i i' hii' => absurd (Subsingleton.elim i i') hii',
    fun i => ?_, ?_⟩
  · -- each circle is embedded
    have hcont : Continuous (γ i) := by
      refine continuous_induced_rng.2 ?_
      have : (Subtype.val ∘ γ i) =
          fun u : Circle => ((c : ℂ) * (u : ℂ) / (√2 : ℝ), (a : ℂ) / (√2 : ℝ)) :=
        funext fun u => hγ i u
      rw [this]
      fun_prop
    have hinj : Function.Injective (q ∘ γ i) := by
      intro u v huv
      rcases (hfib _ _).1 huv with h | h
      · have h1 : (γ i v : ℂ × ℂ).1 = (γ i u : ℂ × ℂ).1 := by rw [h]
        rw [hfst, hfst] at h1
        exact (Circle.ext (mul_left_cancel₀ (Circle.coe_ne_zero c)
          ((div_left_inj' hcne).1 h1))).symm
      · exfalso
        have h1 : (γ i v : ℂ × ℂ).2 = -(γ i u : ℂ × ℂ).2 := by rw [h, Prod.snd_neg]
        rw [hsnd, hsnd, div_eq_mul_inv] at h1
        exact inv_ne_zero hcne (hane h1)
    exact ((hq.comp hcont).isClosedEmbedding hinj).isEmbedding
  · -- it lies on the image of the torus
    rintro _ ⟨u, rfl⟩
    constructor
    · refine mem_image_of_mem q ?_
      change ‖(γ i u : ℂ × ℂ).1‖ ≤ ‖(γ i u : ℂ × ℂ).2‖
      rw [hfst, hsnd, hcu, hcirc]
    · refine mem_image_of_mem q ?_
      change ‖(γ i u : ℂ × ℂ).2‖ ≤ ‖(γ i u : ℂ × ℂ).1‖
      rw [hfst, hsnd, hcu, hcirc]
  · -- the meridian disc
    have hz1 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
    have hr : ∀ z : closedBall (0 : ℂ) 1, (1 : ℝ) / 2 ≤ 1 - ‖(z : ℂ)‖ ^ 2 / 2 := fun z => by
      nlinarith [norm_nonneg (z : ℂ), hz1 z]
    have hρ : ∀ z : closedBall (0 : ℂ) 1, 0 < √(1 - ‖(z : ℂ)‖ ^ 2 / 2) := fun z =>
      Real.sqrt_pos.2 (by linarith [hr z])
    have hn1 : ∀ z : closedBall (0 : ℂ) 1,
        ‖(c : ℂ) * (z : ℂ) / (√2 : ℝ)‖ = ‖(z : ℂ)‖ / √2 := fun z => by
      rw [hcn, norm_mul, Circle.norm_coe, one_mul]
    have hn2 : ∀ z : closedBall (0 : ℂ) 1,
        ‖(a : ℂ) * (√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ)‖ = √(1 - ‖(z : ℂ)‖ ^ 2 / 2) := fun z => by
      rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hmem : ∀ z : closedBall (0 : ℂ) 1,
        (((c : ℂ) * (z : ℂ) / (√2 : ℝ), (a : ℂ) * (√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ)) : ℂ × ℂ) ∈
          {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := fun z => by
      change ‖(c : ℂ) * (z : ℂ) / (√2 : ℝ)‖ ^ 2 +
        ‖(a : ℂ) * (√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ)‖ ^ 2 = 1
      rw [hn1, hn2, Real.sq_sqrt (by linarith [hr z]), div_pow, hc2]
      ring
    have hle : ∀ z : closedBall (0 : ℂ) 1,
        ‖(z : ℂ)‖ / √2 ≤ √(1 - ‖(z : ℂ)‖ ^ 2 / 2) := fun z => by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, hc2]
      nlinarith [norm_nonneg (z : ℂ), hz1 z]
    have hcont : Continuous fun z : closedBall (0 : ℂ) 1 =>
        (⟨_, hmem z⟩ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    refine ⟨fun z => q ⟨_, hmem z⟩, ?_, ?_, fun z => ?_, fun z u hzu => ?_⟩
    · refine ((hq.comp hcont).isClosedEmbedding ?_).isEmbedding
      intro z w hzw
      rcases (hfib _ _).1 hzw with h | h
      · have h1 : (c : ℂ) * (w : ℂ) / (√2 : ℝ) = (c : ℂ) * (z : ℂ) / (√2 : ℝ) :=
          congrArg (fun p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} => (p : ℂ × ℂ).1) h
        exact (Subtype.ext (mul_left_cancel₀ (Circle.coe_ne_zero c)
          ((div_left_inj' hcne).1 h1))).symm
      · exfalso
        have h1 : (a : ℂ) * (√(1 - ‖(w : ℂ)‖ ^ 2 / 2) : ℝ) =
            -((a : ℂ) * (√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ)) := congrArg Prod.snd h
        have h2 : (a : ℂ) * ((√(1 - ‖(w : ℂ)‖ ^ 2 / 2) + √(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ) : ℂ) =
            0 := by
          push_cast
          linear_combination h1
        have h3 := (mul_eq_zero.1 h2).resolve_left (Circle.coe_ne_zero a)
        have h4 := Complex.ofReal_eq_zero.1 h3
        linarith [hρ z, hρ w]
    · rintro _ ⟨z, rfl⟩
      refine mem_image_of_mem q ?_
      change ‖(c : ℂ) * (z : ℂ) / (√2 : ℝ)‖ ≤ ‖(a : ℂ) * (√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ)‖
      rw [hn1, hn2]
      exact hle z
    · rw [hmem₂]
      change ‖(a : ℂ) * (√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ)‖ ≤ ‖(c : ℂ) * (z : ℂ) / (√2 : ℝ)‖ ↔
        ‖(z : ℂ)‖ = 1
      rw [hn1, hn2]
      constructor
      · intro h
        have h2 : 1 - ‖(z : ℂ)‖ ^ 2 / 2 ≤ (‖(z : ℂ)‖ / √2) ^ 2 :=
          Real.sqrt_le_left (by positivity) |>.1 h
        rw [div_pow, hc2] at h2
        nlinarith [norm_nonneg (z : ℂ), hz1 z]
      · intro h
        rw [h]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, hc2]
        norm_num
    · change q _ = q (γ i u)
      congr 1
      refine Subtype.ext ?_
      rw [hγ]
      change ((c : ℂ) * (z : ℂ) / (√2 : ℝ), (a : ℂ) * (√(1 - ‖(z : ℂ)‖ ^ 2 / 2) : ℝ)) = _
      have h1 : ‖(z : ℂ)‖ = 1 := by rw [hzu, Circle.norm_coe]
      have h2 : √(1 - ‖(z : ℂ)‖ ^ 2 / 2) = 1 / √2 := by
        rw [h1, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
        field_simp
        rw [hc2]
        norm_num
      rw [h2, hzu]
      push_cast
      rw [mul_one_div]
  · -- the complement of the circle in the image of the torus is the image of an open annulus
    have hT : ∀ r : Circle × Circle, (((r.1 : ℂ) / (√2 : ℝ), (r.2 : ℂ) / (√2 : ℝ)) : ℂ × ℂ) ∈
        {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := fun r => by
      change ‖(r.1 : ℂ) / (√2 : ℝ)‖ ^ 2 + ‖(r.2 : ℂ) / (√2 : ℝ)‖ ^ 2 = 1
      rw [hcirc, hcirc, div_pow, hc2]
      norm_num
    have hTc : Continuous fun r : Circle × Circle =>
        (⟨_, hT r⟩ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    -- opposite points of the torus
    have hTneg : ∀ s t : Circle,
        q ⟨_, hT (s * Circle.exp π, t * Circle.exp π)⟩ = q ⟨_, hT (s, t)⟩ := fun s t => by
      refine ((hfib _ _).2 (Or.inr ?_)).symm
      change ((((s * Circle.exp π : Circle) : ℂ) / (√2 : ℝ),
        ((t * Circle.exp π : Circle) : ℂ) / (√2 : ℝ)) : ℂ × ℂ) =
          -(((s : ℂ) / (√2 : ℝ), (t : ℂ) / (√2 : ℝ)) : ℂ × ℂ)
      rw [Circle.coe_mul, Circle.coe_mul, coe_circle_exp_pi]
      ext <;> simp [neg_div]
    have hset : (q '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
          ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        q '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
          ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \ ⋃ i, range (q ∘ γ i) =
        (fun r : Circle × Circle =>
          q (⟨_, hT r⟩ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})) ''
            ((univ : Set Circle) ×ˢ ((fun θ : ℝ => a * Circle.exp θ) '' Ioo 0 π)) := by
      ext P
      constructor
      · rintro ⟨⟨⟨p, hp, rfl⟩, hP2⟩, hP3⟩
        have h1 : ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖ := hp
        have h2 : ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖ := (hmem₂ p).1 hP2
        have heq : ‖(p : ℂ × ℂ).1‖ = ‖(p : ℂ × ℂ).2‖ := le_antisymm h1 h2
        have hsum : ‖(p : ℂ × ℂ).1‖ ^ 2 + ‖(p : ℂ × ℂ).2‖ ^ 2 = 1 := p.2
        have hn1 : ‖(p : ℂ × ℂ).1‖ = 1 / √2 := by
          have h3 : ‖(p : ℂ × ℂ).1‖ ^ 2 = (1 / √2) ^ 2 := by
            rw [div_pow, hc2]
            rw [← heq] at hsum
            linarith
          exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h3
        have hn2 : ‖(p : ℂ × ℂ).2‖ = 1 / √2 := heq ▸ hn1
        obtain ⟨s, hs⟩ : ∃ s : Circle, (s : ℂ) = ((√2 : ℝ) : ℂ) * (p : ℂ × ℂ).1 := by
          refine ⟨⟨((√2 : ℝ) : ℂ) * (p : ℂ × ℂ).1, mem_sphere_zero_iff_norm.2 ?_⟩, rfl⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hn1,
            mul_one_div_cancel hc.ne']
        obtain ⟨t, ht⟩ : ∃ t : Circle, (t : ℂ) = ((√2 : ℝ) : ℂ) * (p : ℂ × ℂ).2 := by
          refine ⟨⟨((√2 : ℝ) : ℂ) * (p : ℂ × ℂ).2, mem_sphere_zero_iff_norm.2 ?_⟩, rfl⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hn2,
            mul_one_div_cancel hc.ne']
        have hp1 : (p : ℂ × ℂ) = ((s : ℂ) / (√2 : ℝ), (t : ℂ) / (√2 : ℝ)) := by
          rw [hs, ht, mul_div_cancel_left₀ _ hcne, mul_div_cancel_left₀ _ hcne]
        have hpT : p = ⟨_, hT (s, t)⟩ := Subtype.ext hp1
        have ht1 : t ≠ a := by
          rintro rfl
          refine hP3 (mem_iUnion.2 ⟨0, c⁻¹ * s, ?_⟩)
          change q (γ 0 (c⁻¹ * s)) = q p
          congr 1
          refine Subtype.ext ?_
          rw [hγ, hp1, Circle.coe_mul, Circle.coe_inv, mul_inv_cancel_left₀ (Circle.coe_ne_zero c)]
        have ht2 : t ≠ a * Circle.exp π := by
          rintro rfl
          refine hP3 (mem_iUnion.2 ⟨0, c⁻¹ * (s * Circle.exp π), ?_⟩)
          change q (γ 0 (c⁻¹ * (s * Circle.exp π))) = q p
          refine (hfib _ _).2 (Or.inr ?_)
          rw [hγ, hp1, Circle.coe_mul, Circle.coe_mul, Circle.coe_mul, Circle.coe_inv,
            mul_inv_cancel_left₀ (Circle.coe_ne_zero c), coe_circle_exp_pi]
          ext <;> simp [neg_div]
        obtain ⟨θ, hθ, h | h⟩ := circle_exists_exp t a ht1 ht2
        · exact ⟨(s, t), ⟨mem_univ _, θ, hθ, h.symm⟩, congrArg q hpT.symm⟩
        · refine ⟨(s * Circle.exp π, t * Circle.exp π), ⟨mem_univ _, θ, hθ, h.symm⟩, ?_⟩
          change q ⟨_, hT (s * Circle.exp π, t * Circle.exp π)⟩ = q p
          rw [hTneg, hpT]
      · rintro ⟨⟨s, t⟩, ⟨-, θ, hθ, rfl⟩, rfl⟩
        refine ⟨⟨mem_image_of_mem q ?_, mem_image_of_mem q ?_⟩, fun hmem => ?_⟩
        · change ‖(s : ℂ) / (√2 : ℝ)‖ ≤ ‖((a * Circle.exp θ : Circle) : ℂ) / (√2 : ℝ)‖
          rw [hcirc, hcirc]
        · change ‖((a * Circle.exp θ : Circle) : ℂ) / (√2 : ℝ)‖ ≤ ‖(s : ℂ) / (√2 : ℝ)‖
          rw [hcirc, hcirc]
        · obtain ⟨i, u, hu⟩ := mem_iUnion.1 hmem
          have him := circle_exp_im_pos hθ
          rcases (hfib _ _).1 hu with h | h
          · have h3 : ((a * Circle.exp θ : Circle) : ℂ) / (√2 : ℝ) = (γ i u : ℂ × ℂ).2 :=
              congrArg (fun p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} => (p : ℂ × ℂ).2) h
            rw [hsnd, div_left_inj' hcne, Circle.coe_mul] at h3
            have h4 : ((Circle.exp θ : Circle) : ℂ) = 1 :=
              mul_left_cancel₀ (Circle.coe_ne_zero a) (by rw [h3, mul_one])
            rw [h4] at him
            simp at him
          · have h3 : ((a * Circle.exp θ : Circle) : ℂ) / (√2 : ℝ) = -(γ i u : ℂ × ℂ).2 :=
              congrArg Prod.snd h
            rw [hsnd, ← neg_div, div_left_inj' hcne, Circle.coe_mul] at h3
            have h4 : ((Circle.exp θ : Circle) : ℂ) = -1 :=
              mul_left_cancel₀ (Circle.coe_ne_zero a) (by rw [h3, mul_neg_one])
            rw [h4] at him
            simp at him
    rw [hset]
    have hexp : Continuous fun θ : ℝ => a * Circle.exp θ :=
      continuous_const.mul Circle.exp.continuous
    exact (isConnected_univ.prod ((isConnected_Ioo Real.pi_pos).image _ hexp.continuousOn)).image _
      (hq.comp hTc).continuousOn

end Quotient

section Projective

/-- The images in real projective three-space of the two solid tori of the unit sphere of
`ℂ × ℂ`, carried to the unit sphere of `EuclideanSpace ℝ (Fin 4)` by a homeomorphism `E`
compatible with the antipodal maps, with the image of the circle `u ↦ (c u, a) / √2`. -/
theorem isAttachingCircles_projectiveCover_of_homeomorph
    (E : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hE : ∀ p p' : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      E p' = -E p ↔ (p' : ℂ × ℂ) = -(p : ℂ × ℂ))
    (a c : Circle) {γ : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hγ : ∀ i u, (γ i u : ℂ × ℂ) = ((c : ℂ) * (u : ℂ) / √2, (a : ℂ) / √2)) :
    IsAttachingCircles
      (projectiveCover '' (E '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
        ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}))
      (projectiveCover '' (E '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
        ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}))
      (fun i u => projectiveCover (E (γ i u))) := by
  have h := isAttachingCircles_clifford_quotient (q := projectiveCover ∘ E)
    (continuous_projectiveCover.comp E.continuous) (fun p p' => by
      rw [Function.comp_apply, Function.comp_apply, projectiveCover_eq_iff,
        E.injective.eq_iff, hE]) a c hγ
  rw [image_comp, image_comp] at h
  exact h

/-- The complex coordinates of the unit sphere of `EuclideanSpace ℝ (Fin 4)`, with what they do
to opposite points and to the two solid tori of the Clifford torus. -/
theorem exists_homeomorph_sphere_complexSphere_neg :
    ∃ e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (e x : ℂ × ℂ) = ((⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ),
          (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ))) ∧
      (∀ p p' : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
        e.symm p' = -e.symm p ↔ (p' : ℂ × ℂ) = -(p : ℂ × ℂ)) ∧
      e.symm '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
          ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∧
      e.symm '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
          ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
  obtain ⟨e, he⟩ := exists_homeomorph_sphere_complexSphere
  have hn : ∀ a b : ℝ, ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  have hneg : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (e (-x) : ℂ × ℂ) = -(e x : ℂ × ℂ) := fun x => by
    rw [he, he, coe_neg_sphere]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
  refine ⟨e, he, fun p p' => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
  · have h2 := hneg (e.symm p)
    rw [← h, e.apply_symm_apply, e.apply_symm_apply] at h2
    exact h2
  · apply e.injective
    apply Subtype.ext
    rw [hneg, e.apply_symm_apply, e.apply_symm_apply, h]
  · rw [Homeomorph.image_symm]
    ext x
    simp only [mem_preimage, mem_ofPred_eq, he x]
    rw [← hn, ← hn, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
  · rw [Homeomorph.image_symm]
    ext x
    simp only [mem_preimage, mem_ofPred_eq, he x]
    rw [← hn, ← hn, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]

/-- The image in real projective three-space of the lower circle `u ↦ (c u, a) / √2` of the
Clifford torus of the 3-sphere is an attaching circle of the image of the solid torus
`x 0 ^ 2 + x 1 ^ 2 ≤ x 2 ^ 2 + x 3 ^ 2`. -/
theorem isAttachingCircles_projectiveCover_lower (a c : Circle) :
    IsAttachingCircles
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2})
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (fun (_ : Fin 1) (u : Circle) => projectiveCover (cliffordLower a (c * u))) := by
  obtain ⟨e, he, hE, h1, h2⟩ := exists_homeomorph_sphere_complexSphere_neg
  have h := isAttachingCircles_projectiveCover_of_homeomorph e.symm hE a c
    (γ := fun _ u => e (cliffordLower a (c * u))) (fun i u => by
      rw [he, coe_cliffordLower]
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [Circle.coe_mul])
  rw [h1, h2] at h
  simpa only [Homeomorph.symm_apply_apply] using h

/-- The image in real projective three-space of the upper circle `u ↦ (b, d u) / √2` of the
Clifford torus of the 3-sphere is an attaching circle of the image of the solid torus
`x 2 ^ 2 + x 3 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2`. -/
theorem isAttachingCircles_projectiveCover_upper (b d : Circle) :
    IsAttachingCircles
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2})
      (fun (_ : Fin 1) (u : Circle) => projectiveCover (cliffordUpper b (d * u))) := by
  obtain ⟨e, he, hE, h1, h2⟩ := exists_homeomorph_sphere_complexSphere_neg
  -- the exchange of the two complex coordinates
  let σ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} ≃ₜ {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} :=
    (Homeomorph.prodComm ℂ ℂ).subtype fun p => by
      change ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 ↔ ‖p.2‖ ^ 2 + ‖p.1‖ ^ 2 = 1
      rw [add_comm]
  have hσ : ∀ p, (σ p : ℂ × ℂ) = ((p : ℂ × ℂ).2, (p : ℂ × ℂ).1) := fun p => rfl
  have hσσ : ∀ p, σ (σ p) = p := fun p => Subtype.ext rfl
  have hs1 : σ '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
      ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} =
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} := by
    ext p
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hp
      exact ⟨σ p, hp, hσσ p⟩
  have hs2 : σ '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
      ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} =
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} := by
    ext p
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hp
      exact ⟨σ p, hp, hσσ p⟩
  have hE' : ∀ p p' : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      (σ.trans e.symm) p' = -(σ.trans e.symm) p ↔ (p' : ℂ × ℂ) = -(p : ℂ × ℂ) := fun p p' => by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hE, hσ, hσ]
    constructor
    · intro h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro h
      rw [h]
      rfl
  have h := isAttachingCircles_projectiveCover_of_homeomorph (σ.trans e.symm) hE' b d
    (γ := fun _ u => σ (e (cliffordUpper b (d * u)))) (fun i u => by
      rw [hσ, he, coe_cliffordUpper]
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [Circle.coe_mul])
  have hcoe : ⇑(σ.trans e.symm) = e.symm ∘ σ := rfl
  rw [hcoe, image_comp, image_comp, hs1, hs2, h1, h2] at h
  simpa only [Function.comp_apply, hσσ, Homeomorph.symm_apply_apply] using h

end Projective

end Manifold3

end
