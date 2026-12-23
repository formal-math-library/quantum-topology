/-
A tube of the image of the axis in a cyclic quotient of the three-sphere.
-/
import Canon.Lemmas.Manifold3.LensClassification.CircleComplement
import Canon.Lemmas.Manifold3.LensClassification.Curve
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# A tube of the image of the circle `z = 0`

In a cyclic quotient of the sphere of order `p` and exponent `m`, with `m k ≡ 1` modulo `p`, the
points `(v η ^ k, √(1 - ‖v‖²) η)`, `‖v‖ < ε`, form an open tube of the image of the circle
`z = 0`, with coordinates `(η ^ p, v)`.

## Main results

* `Manifold3.LensClassification.exists_tube_axis`: the tube.
* `Manifold3.LensClassification.sphereFold_axisTube`: its boundary torus in the folded sphere.
-/

open Metric Set Topology

namespace Manifold3.LensClassification

open ComplexSphere

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X} {ζ : Circle} {p : ℕ} {m : ℤ}
  (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p)
  (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
    (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
      (y : EuclideanSpace ℂ (Fin 2)) 1 =
        (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)

include hf hζ hp hfib in
/-- **The tube.** For `δ > 0` an open embedding of `S¹ × ℂ` has as core the image of the circle
`z = 0` and as values images of points with `‖z‖ < δ`; at `(η ^ p, v)`, `v` on the circle, it is
the image of `(ε v η ^ k, √(1 - ε²) η)`. -/
theorem exists_tube_axis {k : ℤ} (hk : m * k ≡ 1 [ZMOD p]) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (G : Circle × ℂ → X), 0 < ε ∧ ε < δ ∧ ε < 1 ∧ IsOpenEmbedding G ∧
      (∀ P, ∃ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ < δ ∧ f x = G P) ∧
      range (fun u => G (u, 0)) = f '' {x | (x : EuclideanSpace ℂ (Fin 2)) 0 = 0} ∧
      ∀ η v : Circle, ∃ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        (x : EuclideanSpace ℂ (Fin 2)) 0 = (ε : ℂ) * ((v * η ^ k : Circle) : ℂ) ∧
        (x : EuclideanSpace ℂ (Fin 2)) 1 = ((√(1 - ε ^ 2) : ℝ) : ℂ) * (η : ℂ) ∧
          f x = G (η ^ (p : ℤ), (v : ℂ)) := by
  have hfib₂ := cyclicFibres_comp_swap hfib hζ.pow_eq_one hk
  obtain ⟨e₂, he₂⟩ :=
    exists_homeomorph_compl_image_circle (hf.comp swap.isQuotientMap) hζ hp hfib₂
  obtain ⟨r, hr, hrδ, hr1⟩ : ∃ r : ℝ, 0 < r ∧ r < δ ∧ r < 1 :=
    ⟨min δ 1 / 2, by positivity, (half_lt_self (lt_min hδ one_pos)).trans_le (min_le_left _ _),
      (half_lt_self (lt_min hδ one_pos)).trans_le (min_le_right _ _)⟩
  set ε : ℝ := r * (√(1 + 1))⁻¹ with hεdef
  have hεr : ε < r := mul_lt_of_lt_one_right hr
    (inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num)))
  obtain ⟨scale, hscale, hscale_lt, hscale0, hscale1⟩ : ∃ scale : ℂ → ball (0 : ℂ) 1,
      IsOpenEmbedding scale ∧ (∀ v, ‖(scale v : ℂ)‖ < δ) ∧ (scale 0 : ℂ) = 0 ∧
        ∀ v : Circle, (scale (v : ℂ) : ℂ) = (ε : ℂ) * (v : ℂ) := by
    refine ⟨fun v => ⟨(r : ℂ) * (Homeomorph.unitBall v : ℂ), by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      nlinarith [mem_ball_zero_iff.1 (Homeomorph.unitBall v).2,
        norm_nonneg (Homeomorph.unitBall v : ℂ)]⟩,
      IsOpenEmbedding.of_comp _ isOpen_ball.isOpenEmbedding_subtypeVal
        ((Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')).isOpenEmbedding.comp
          (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)),
      fun v => ?_, by simp, fun v => ?_⟩
    · show ‖(r : ℂ) * _‖ < δ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      nlinarith [mem_ball_zero_iff.1 (Homeomorph.unitBall v).2]
    · simp only [hεdef, Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply,
        Circle.norm_coe, one_pow]
      rw [Complex.real_smul]
      push_cast
      ring
  obtain ⟨pt, hpt0, hpt1⟩ : ∃ pt : ball (0 : ℂ) 1 → Circle →
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      (∀ v η, (pt v η : EuclideanSpace ℂ (Fin 2)) 0 = (v : ℂ) * ((η ^ k : Circle) : ℂ)) ∧
      ∀ v η, (pt v η : EuclideanSpace ℂ (Fin 2)) 1 =
        ((√(1 - ‖(v : ℂ)‖ ^ 2) : ℝ) : ℂ) * (η : ℂ) :=
    ⟨fun v η => ComplexSphere.mk ((v : ℂ) * ((η ^ k : Circle) : ℂ))
      ((√(1 - ‖(v : ℂ)‖ ^ 2) : ℝ) * (η : ℂ)) (by
      rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (one_sub_norm_sq_pos v).le, add_sub_cancel]), fun _ _ => rfl, fun _ _ => rfl⟩
  let G : Circle × ℂ → X := fun P => (e₂.symm (scale P.2, P.1)).1
  have hG : ∀ v (η : Circle), f (pt (scale v) η) = G (η ^ (p : ℤ), v) := by
    intro v η
    set x := pt (scale v) η
    have hs : 0 < √(1 - ‖(scale v : ℂ)‖ ^ 2) := Real.sqrt_pos.2 (one_sub_norm_sq_pos _)
    have hx1 : (swap x : EuclideanSpace ℂ (Fin 2)) 0 ≠ 0 := by
      rw [swap_zero, hpt1]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') (Circle.coe_ne_zero η)
    have hdir : RevolutionTorus.direction _ hx1 = η := by
      ext
      rw [RevolutionTorus.coe_direction, swap_zero, hpt1]
      generalize √(1 - ‖(scale v : ℂ)‖ ^ 2) = S at hs ⊢
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hs.ne')]
    have hmem : (f ∘ swap) (swap x) ∈ ((f ∘ swap) ''
        {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0})ᶜ :=
      fun h' => hx1 ((apply_mem_image_circle_iff hfib₂ _).1 h')
    obtain ⟨h1, h2⟩ := he₂ (swap x) hx1 hmem
    rw [hdir] at h1 h2
    have hv : e₂ ⟨_, hmem⟩ = (scale v, η ^ (p : ℤ)) := by
      refine Prod.ext (Subtype.ext ?_) h2
      rw [h1]
      rw [swap_one, hpt0, mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one,
        mul_one]
    show _ = (e₂.symm (scale v, η ^ (p : ℤ))).1
    rw [← hv, e₂.symm_apply_apply]
    exact (congrArg f (swap_swap x)).symm
  have hroot : ∀ u : Circle, ∃ η : Circle, η ^ (p : ℤ) = u := fun u => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    refine ⟨Circle.exp (s / p), ?_⟩
    rw [zpow_natCast, ← Circle.exp_nsmul, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.ne')]
  refine ⟨ε, G, by positivity, hεr.trans hrδ, hεr.trans hr1, ?_, ?_, ?_, fun η v => ?_⟩
  · have hc : IsClosed ((f ∘ swap) '' {y | (y : EuclideanSpace ℂ (Fin 2)) 0 = 0}) :=
      ((isClosed_eq (continuous_coord 0) continuous_const).isCompact.image
        (hf.continuous.comp swap.continuous)).isClosed
    exact hc.isOpen_compl.isOpenEmbedding_subtypeVal.comp (e₂.symm.isOpenEmbedding.comp
      ((hscale.prodMap IsOpenEmbedding.id).comp (Homeomorph.prodComm _ _).isOpenEmbedding))
  · rintro ⟨u, v⟩
    obtain ⟨η, rfl⟩ := hroot u
    refine ⟨pt (scale v) η, ?_, hG v η⟩
    rw [hpt0, norm_mul, Circle.norm_coe, mul_one]
    exact hscale_lt v
  · refine Subset.antisymm (range_subset_iff.2 fun u => ?_) ?_
    · obtain ⟨η, rfl⟩ := hroot u
      refine ⟨pt (scale 0) η, ?_, hG 0 η⟩
      rw [mem_ofPred_eq, hpt0, hscale0, zero_mul]
    · rintro _ ⟨x, hx, rfl⟩
      have hn : ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ = 1 := by
        have h' := norm_sq_add x
        rw [show (x : EuclideanSpace ℂ (Fin 2)) 0 = 0 from hx, norm_zero] at h'
        nlinarith [norm_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 1)]
      let η : Circle := ⟨_, mem_sphere_zero_iff_norm.2 hn⟩
      refine ⟨η ^ (p : ℤ), ?_⟩
      show G (η ^ (p : ℤ), 0) = f x
      rw [← hG]
      refine congrArg f (ext ?_ ?_)
      · rw [hpt0, hscale0, zero_mul]; exact hx.symm
      · rw [hpt1]; simp [hscale0, η]
  · refine ⟨pt (scale (v : ℂ)) η, ?_, ?_, hG _ η⟩
    · rw [hpt0, hscale1, Circle.coe_mul, mul_assoc]
    · rw [hpt1, hscale1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]

/-- The boundary torus of the tube, folded, in the coordinates of the torus about the axis. -/
theorem sphereFold_axisTube {p : ℕ} {m k j : ℤ} (hkj : m * k + j * p = 1) {ε : ℝ} (hε : 0 < ε)
    (η v : Circle) {x : EuclideanSpace ℂ (Fin 2)}
    (h0 : x 0 = (ε : ℂ) * ((v * η ^ k : Circle) : ℂ))
    (h1 : x 1 = ((√(1 - ε ^ 2) : ℝ) : ℂ) * (η : ℂ)) :
    sphereFold p m x 0 = (ε : ℂ) * ((v ^ (p : ℤ) * (η ^ (p : ℤ)) ^ k : Circle) : ℂ) ∧
      sphereFold p m x 1 =
        ((√(1 - ε ^ 2) : ℝ) : ℂ) * (((η ^ (p : ℤ)) ^ j * v ^ (-m) : Circle) : ℂ) := by
  have hn : ‖x 0‖ = ε := by
    rw [h0, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hu : x 0 / (‖x 0‖ : ℂ) = ((v * η ^ k : Circle) : ℂ) := by
    rw [hn, h0, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hε.ne')]
  constructor
  · show (‖x 0‖ : ℂ) * (x 0 / (‖x 0‖ : ℂ)) ^ p = _
    rw [hu, hn, ← Circle.coe_pow, ← zpow_natCast, mul_zpow, ← zpow_mul η k, ← zpow_mul η (p : ℤ),
      mul_comm k]
  · show x 1 * (x 0 / (‖x 0‖ : ℂ)) ^ (-m) = _
    rw [hu, h1, mul_assoc, ← Circle.coe_zpow, ← Circle.coe_mul, mul_zpow, ← zpow_mul η k,
      ← zpow_mul η (p : ℤ), mul_left_comm, ← zpow_one_add,
      show 1 + k * -m = (p : ℤ) * j by linear_combination -hkj, mul_comm,
      mul_comm _ (v ^ (-m))]
    exact mul_comm _ _

end Manifold3.LensClassification
