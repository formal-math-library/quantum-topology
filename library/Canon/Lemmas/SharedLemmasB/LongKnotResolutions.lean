import Canon.Lemmas.SharedLemmasB.LongKnotClosures
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Lasagna.DiffeoIsotopy.Rotation
import Canon.Lemmas.Vassiliev.PositivePushoff
import Canon.Lemmas.Vassiliev.Pushoff
import Canon.Vassiliev.Symbol

/-!
# Resolutions of singular long knots and positive resolutions

The point at infinity closes a singular long knot and the long knots that resolve it to curves in
the 3-sphere.  All these curves miss one point of the sphere, so that a rotation of the sphere makes
them curves in space.  There the knots are a positive resolution of the singular knot: the crossings
that are positive for long knots are positive in space.

## Main definitions

* `SharedLemmasB.LongKnotResolutions.spaceCurve`: the closure of a curve as a curve in space.

## Main results

* `SharedLemmasB.LongKnotResolutions.exists_isPositiveResolution`: resolutions of singular long knots
  close to positive resolutions.
-/

open Metric Knot Real Set InnerProductGeometry
open scoped Manifold ContDiff Topology

namespace SharedLemmasB.LongKnotResolutions

open LongKnotClosures

/-! ### An inversion of space -/

/-- The rotation of the 3-sphere that takes the point over `(0, r, 0)` to the pole. -/
noncomputable def turn (r : ℝ) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  coordRotation 1 3 (by decide) (2 * arctan r⁻¹)

/-- The rotation in coordinates. -/
theorem turn_apply {r : ℝ} (hr : r ≠ 0) (y : EuclideanSpace ℝ (Fin 4)) :
    turn r y = !₂[y 0, ((r ^ 2 - 1) * y 1 - 2 * r * y 3) / (r ^ 2 + 1), y 2,
      (2 * r * y 1 + (r ^ 2 - 1) * y 3) / (r ^ 2 + 1)] := by
  have hc : cos (2 * arctan r⁻¹) = (r ^ 2 - 1) / (r ^ 2 + 1) := by
    rw [cos_two_mul, cos_sq_arctan]
    field_simp
    ring
  have hs : sin (2 * arctan r⁻¹) = 2 * r / (r ^ 2 + 1) := by
    have h := cos_sq_arctan r⁻¹
    rw [sin_two_mul, ← tan_mul_cos (cos_arctan_pos _).ne', tan_arctan, mul_assoc, mul_assoc, ← sq,
      h]
    field_simp
  ext i
  fin_cases i <;> simp [turn, coordRotation_apply, hc, hs] <;> ring

/-- The inversion of space in a sphere about `(0, r, 0)`, followed by a reflection. -/
noncomputable def invert (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ((r ^ 2 + 1) / (x 0 ^ 2 + (x 1 - r) ^ 2 + x 2 ^ 2)) • !₂[x 0, r - x 1, x 2] - !₂[0, r, 0]

/-- The distance of a turned point from the height of the pole. -/
theorem one_sub_turn_stereoInv {r : ℝ} (hr : r ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    1 - turn r (stereoInv x) 3 =
      2 * (x 0 ^ 2 + (x 1 - r) ^ 2 + x 2 ^ 2) / ((r ^ 2 + 1) * (‖x‖ ^ 2 + 1)) := by
  have h := norm_sq_eq_sum_three x
  have h1 : 0 < ‖x‖ ^ 2 + 1 := by positivity
  rw [turn_apply hr, stereoInv_apply]
  simp
  field_simp
  rw [h]
  ring

/-- Seen in space, the rotation of the 3-sphere is the inversion. -/
theorem stereoProj_turn_stereoInv {r : ℝ} (hr : r ≠ 0) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 ^ 2 + (x 1 - r) ^ 2 + x 2 ^ 2 ≠ 0) :
    stereoProj (turn r (stereoInv x)) = invert r x := by
  have h := norm_sq_eq_sum_three x
  have h1 : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  have h2 : r ^ 2 + 1 ≠ 0 := by positivity
  rw [stereoProj, one_sub_turn_stereoInv hr, turn_apply hr, stereoInv_apply]
  ext i
  fin_cases i
  · simp [invert]
    field_simp
  · simp [invert]
    field_simp
    rw [h]
    ring
  · simp [invert]
    field_simp

/-- The differential of the inversion at the point `x`. -/
noncomputable def invertDeriv (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := ((r ^ 2 + 1) / (x 0 ^ 2 + (x 1 - r) ^ 2 + x 2 ^ 2)) • !₂[v 0, -v 1, v 2] -
    ((r ^ 2 + 1) * (2 * (x 0 * v 0 + (x 1 - r) * v 1 + x 2 * v 2)) /
      (x 0 ^ 2 + (x 1 - r) ^ 2 + x 2 ^ 2) ^ 2) • !₂[x 0, r - x 1, x 2]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a v := by
    ext i
    fin_cases i <;> simp <;> ring

/-- The derivative of the inversion along a curve. -/
theorem hasDerivAt_invert {r : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hg : HasDerivAt g v t)
    (hx : g t 0 ^ 2 + (g t 1 - r) ^ 2 + g t 2 ^ 2 ≠ 0) :
    HasDerivAt (fun s => invert r (g s)) (invertDeriv r (g t) v) t := by
  have hc (i : Fin 3) : HasDerivAt (fun s => g s i) (v i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hg
  have hS := (((hc 0).pow 2).add (((hc 1).sub_const r).pow 2)).add ((hc 2).pow 2)
  have hq := (hasDerivAt_const t (r ^ 2 + 1)).div hS hx
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · refine ((hq.mul (hc 0)).sub_const 0).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall ?_)
    · simp [invertDeriv]
      field_simp
      ring
    · intro s
      simp [invert]
  · refine ((hq.mul ((hc 1).const_sub r)).sub_const r).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall ?_)
    · simp [invertDeriv]
      field_simp
      ring
    · intro s
      simp [invert]
  · refine ((hq.mul (hc 2)).sub_const 0).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall ?_)
    · simp [invertDeriv]
      field_simp
      ring
    · intro s
      simp [invert]

/-- The inversion preserves the orientation of space. -/
theorem tripleProduct_invertDeriv_pos {r : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 ^ 2 + (x 1 - r) ^ 2 + x 2 ^ 2 ≠ 0) {a b c : EuclideanSpace ℝ (Fin 3)}
    (h : 0 < tripleProduct a b c) :
    0 < tripleProduct (invertDeriv r x a) (invertDeriv r x b) (invertDeriv r x c) := by
  have hS : 0 < x 0 ^ 2 + (x 1 - r) ^ 2 + x 2 ^ 2 := lt_of_le_of_ne (by positivity) hx.symm
  have h1 : tripleProduct (invertDeriv r x (EuclideanSpace.single 0 1))
      (invertDeriv r x (EuclideanSpace.single 1 1)) (invertDeriv r x (EuclideanSpace.single 2 1)) =
      ((r ^ 2 + 1) / (x 0 ^ 2 + (x 1 - r) ^ 2 + x 2 ^ 2)) ^ 3 := by
    rw [Vassiliev.tripleProduct_eq]
    simp [invertDeriv]
    field_simp
    ring
  rw [tripleProduct_map, h1]
  positivity

/-! ### Bounded unfoldings -/

variable {k : ℕ} {K : SingularLongKnot k}

/-- A smooth map from the line to `[-1, 1]` that fixes `0`, `1` and `-1`. -/
noncomputable def shrink (x : ℝ) : ℝ := 2 * Vassiliev.Pushoff.squash 1 x

/-- Only `0` is mapped to `0`. -/
theorem shrink_eq_zero_iff {x : ℝ} : shrink x = 0 ↔ x = 0 := by
  simp [shrink, Vassiliev.Pushoff.squash_eq_zero_iff]

/-- The values are in `[-1, 1]`. -/
theorem shrink_mem_Icc (x : ℝ) : shrink x ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by
  have := Vassiliev.Pushoff.abs_squash_le one_pos x
  rw [shrink, abs_mul, abs_two]
  linarith)

/-- A singular long knot that can be unfolded has an unfolding with the same corners whose curves
are bounded together where they leave the line. -/
theorem exists_bounded_unfolding {F : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : K.IsUnfolding F) :
    ∃ G, K.IsUnfolding G ∧ (∀ ε : Fin k → Bool, G (fun j => if ε j then 1 else -1) =
      F fun j => if ε j then 1 else -1) ∧
      ∃ B, ∀ u t, G u t = LongKnot.line t ∨ ‖G u t‖ ≤ B := by
  obtain ⟨h1, h2, h3, ⟨R, hR⟩, h5, h6⟩ := hF
  have hs0 : shrink 0 = 0 := shrink_eq_zero_iff.2 rfl
  have hs1 : ContDiff ℝ ∞ shrink := contDiff_const.mul (Vassiliev.Pushoff.contDiff_squash 1)
  have hsd : HasDerivAt shrink 2 0 :=
    ((Vassiliev.Pushoff.hasDerivAt_squash_zero 1).const_mul 2).congr_deriv (mul_one 2)
  refine ⟨fun u => F fun j => shrink (u j),
    ⟨?_, ?_, fun u t => h3 _ t, ⟨R, fun u t => hR _ t⟩, ?_, ?_⟩,
    fun ε => congrArg F (funext fun j => ?_), ?_⟩
  · exact h1.comp ((contDiff_pi.2 fun j =>
      hs1.comp ((contDiff_apply ℝ ℝ j).comp contDiff_fst)).prodMk contDiff_snd)
  · intro t
    simpa [hs0, ← Pi.zero_def] using h2 t
  · intro u s t
    simpa only [shrink_eq_zero_iff] using h5 (fun j => shrink (u j)) s t
  · intro u j hu
    have hd (b : ℝ) : deriv (fun a => F (fun i => shrink (Function.update u j a i)) b) 0 =
        (2 : ℝ) • deriv (fun a => F (Function.update (fun i => shrink (u i)) j a) b) 0 := by
      have h7 : Differentiable ℝ fun a => F (Function.update (fun i => shrink (u i)) j a) b :=
        (h1.comp ((Vassiliev.contDiff_update _ j).prodMk contDiff_const)).differentiable (by simp)
      have h8 : HasDerivAt (fun a => F (Function.update (fun i => shrink (u i)) j a) b)
          (deriv (fun a => F (Function.update (fun i => shrink (u i)) j a) b) 0) (shrink 0) := by
        rw [hs0]
        exact (h7 0).hasDerivAt
      rw [← (h8.scomp 0 hsd).deriv]
      congr 1
      funext a
      exact congrArg (fun v => F v b) (Function.comp_update shrink u j a)
    simp only [hd, ← smul_sub, Vassiliev.tripleProduct_smul_right]
    exact mul_pos two_pos (h6 _ j (shrink_eq_zero_iff.2 hu))
  · cases h : ε j <;> norm_num [shrink, Vassiliev.Pushoff.squash, h]
  · obtain ⟨B, hB⟩ := ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn
      (f := fun x : (Fin k → ℝ) × ℝ => F x.1 x.2) h1.continuous.continuousOn
    refine ⟨B, fun u t => ?_⟩
    rcases le_or_gt R |t| with h | h
    · exact .inl (hR _ t h)
    · exact .inr (hB (fun j => shrink (u j), t) ⟨fun j _ => shrink_mem_Icc _, abs_le.1 h.le⟩)

/-! ### Closed curves in space -/

/-- The closed curve of a curve that misses `(0, r, 0)`, turned so that it lies in space. -/
noncomputable def spaceCurve (r : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  stereoProj (turn r (closedCurve γ θ))

variable {r : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The turned closed curve misses the pole. -/
theorem turn_closedCurve_three_ne_one (hr : r ≠ 0)
    (hγ : ∀ t, γ t 0 ^ 2 + (γ t 1 - r) ^ 2 + γ t 2 ^ 2 ≠ 0) (θ : ℝ) :
    turn r (closedCurve γ θ) 3 ≠ 1 := by
  intro h
  by_cases h0 : cos (θ / 2) = 0
  · have h1 : r ^ 2 + 1 ≠ 0 := by positivity
    rw [closedCurve, if_pos h0, turn_apply hr] at h
    simp at h
    field_simp at h
    linarith
  · rw [closedCurve_of_cos_ne_zero h0] at h
    have h1 := one_sub_turn_stereoInv hr (γ (tan (θ / 2)))
    rw [h, sub_self, eq_comm, div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · exact hγ _ (by linarith)
    · exact absurd h1 (by positivity)

/-- Seen in the sphere, the curve in space is the turned closed curve. -/
theorem stereoInv_spaceCurve (hr : r ≠ 0)
    (hγ : ∀ t, γ t 0 ^ 2 + (γ t 1 - r) ^ 2 + γ t 2 ^ 2 ≠ 0) (θ : ℝ) :
    (stereoInv (spaceCurve r γ θ) : EuclideanSpace ℝ (Fin 4)) = turn r (closedCurve γ θ) :=
  stereoInv_stereoProj (by simp) (turn_closedCurve_three_ne_one hr hγ θ)

/-- Two angles have one image in space exactly when they have one image in the sphere. -/
theorem spaceCurve_eq_iff (hr : r ≠ 0)
    (hγ : ∀ t, γ t 0 ^ 2 + (γ t 1 - r) ^ 2 + γ t 2 ^ 2 ≠ 0) (s t : ℝ) :
    spaceCurve r γ s = spaceCurve r γ t ↔ closedCurve γ s = closedCurve γ t := by
  rw [← stereoInv_injective.eq_iff, Subtype.ext_iff, stereoInv_spaceCurve hr hγ,
    stereoInv_spaceCurve hr hγ, (turn r).injective.eq_iff, Subtype.ext_iff]

/-- Away from infinity the curve in space is the image of `γ` under the inversion. -/
theorem spaceCurve_of_cos_ne_zero (hr : r ≠ 0)
    (hγ : ∀ t, γ t 0 ^ 2 + (γ t 1 - r) ^ 2 + γ t 2 ^ 2 ≠ 0) {θ : ℝ} (h : cos (θ / 2) ≠ 0) :
    spaceCurve r γ θ = invert r (γ (tan (θ / 2))) := by
  rw [spaceCurve, closedCurve_of_cos_ne_zero h, stereoProj_turn_stereoInv hr (hγ _)]

/-- At the angle `2 arctan a` the curve in space is at the image of `γ a` under the inversion. -/
theorem spaceCurve_two_mul_arctan (hr : r ≠ 0)
    (hγ : ∀ t, γ t 0 ^ 2 + (γ t 1 - r) ^ 2 + γ t 2 ^ 2 ≠ 0) (a : ℝ) :
    spaceCurve r γ (2 * arctan a) = invert r (γ a) := by
  rw [spaceCurve, closedCurve_two_mul_arctan, stereoProj_turn_stereoInv hr (hγ _)]

/-- A smooth family of curves that follow the line outside one ball has a smooth family of closed
curves in space. -/
theorem contDiff_spaceCurve {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {R : ℝ}
    {F : P → ℝ → EuclideanSpace ℝ (Fin 3)} (hF : ContDiff ℝ ∞ fun x : P × ℝ => F x.1 x.2)
    (hR : ∀ u t, R ≤ |t| → F u t = LongKnot.line t) (hr : r ≠ 0)
    (hS : ∀ u t, F u t 0 ^ 2 + (F u t 1 - r) ^ 2 + F u t 2 ^ 2 ≠ 0) :
    ContDiff ℝ ∞ fun x : P × ℝ => spaceCurve r (F x.1) x.2 :=
  contDiffOn_stereoProj.comp_contDiff ((turn r).contDiff.comp (contDiff_closedCurve hF hR))
    fun x => turn_closedCurve_three_ne_one hr (hS x.1) x.2

/-- As a curve in the space around the sphere, the closed curve of an immersed curve is immersed. -/
theorem deriv_coe_closedCurve_ne_zero {R : ℝ} (hc : ContDiff ℝ ∞ γ) (h0 : ∀ t, deriv γ t ≠ 0)
    (hR : ∀ t, R ≤ |t| → γ t = LongKnot.line t) (θ : ℝ) :
    deriv (fun t => (closedCurve γ t : EuclideanSpace ℝ (Fin 4))) θ ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      (closedCurve γ θ) := (contMDiff_coe_sphere (n := 3) (m := 1)).mdifferentiable one_ne_zero _
  exact Link.deriv_comp_ne_zero_of_injective_mfderiv h1
    ((contMDiff_closedCurve hc hR).mdifferentiable (by simp) _)
    (injective_mvfderiv_subtypeVal_sphere (n := 3) (closedCurve γ θ))
    (mfderiv_closedCurve_ne_zero hc h0 hR θ)

/-- The curve in space of an immersed curve is immersed. -/
theorem deriv_spaceCurve_ne_zero {R : ℝ} (hc : ContDiff ℝ ∞ γ) (h0 : ∀ t, deriv γ t ≠ 0)
    (hR : ∀ t, R ≤ |t| → γ t = LongKnot.line t) (hr : r ≠ 0)
    (hγ : ∀ t, γ t 0 ^ 2 + (γ t 1 - r) ^ 2 + γ t 2 ^ 2 ≠ 0) (θ : ℝ) :
    deriv (spaceCurve r γ) θ ≠ 0 := by
  have h1 := contDiff_spaceCurve (F := fun _ : ℝ => γ) (hc.comp contDiff_snd) (fun _ => hR) hr
    fun _ => hγ
  have h2 : ContDiff ℝ ∞ (spaceCurve r γ) :=
    ContDiff.comp (g := fun x : ℝ × ℝ => spaceCurve r γ x.2) (f := fun t => ((0 : ℝ), t)) h1
      (contDiff_const.prodMk contDiff_id)
  have h3 : ContDiff ℝ ∞ fun x => (turn r).symm (stereoInv x : EuclideanSpace ℝ (Fin 4)) :=
    (turn r).symm.contDiff.comp contDiff_coe_stereoInv
  have h4 : (fun t => (closedCurve γ t : EuclideanSpace ℝ (Fin 4))) =
      (fun x => (turn r).symm (stereoInv x : EuclideanSpace ℝ (Fin 4))) ∘ spaceCurve r γ :=
    funext fun t => by
      rw [Function.comp_apply, stereoInv_spaceCurve hr hγ, LinearIsometryEquiv.symm_apply_apply]
  intro h
  refine deriv_coe_closedCurve_ne_zero hc h0 hR θ ?_
  rw [h4, fderiv_comp_deriv _ (h3.differentiable (by simp) _) (h2.differentiable (by simp) _), h,
    map_zero]

/-- The velocity of the curve in space at the angle that belongs to the parameter `a`. -/
theorem hasDerivAt_spaceCurve (hc : ContDiff ℝ ∞ γ) (hr : r ≠ 0)
    (hγ : ∀ t, γ t 0 ^ 2 + (γ t 1 - r) ^ 2 + γ t 2 ^ 2 ≠ 0) (a : ℝ) :
    HasDerivAt (spaceCurve r γ)
      (invertDeriv r (γ a) ((2 * cos (arctan a) ^ 2)⁻¹ • deriv γ a)) (2 * arctan a) := by
  have h : 2 * arctan a / 2 = arctan a := by ring
  have h0 : cos (2 * arctan a / 2) ≠ 0 := by
    rw [h]
    exact (cos_arctan_pos a).ne'
  have h1 : HasDerivAt (fun θ => tan (θ / 2)) (1 / cos (2 * arctan a / 2) ^ 2 * (1 / 2))
      (2 * arctan a) :=
    HasDerivAt.comp (h₂ := tan) _ (hasDerivAt_tan h0) ((hasDerivAt_id _).div_const 2)
  have h2 := hasDerivAt_invert (r := r) (HasDerivAt.scomp (g₁ := γ) (2 * arctan a)
    (hc.differentiable (by simp) _).hasDerivAt h1) (hγ _)
  simp only [Function.comp_apply, h, tan_arctan] at h2
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq ((eventually_cos_ne_zero h0).mono fun t ht =>
    spaceCurve_of_cos_ne_zero hr hγ ht)
  congr 2
  field_simp

/-- The velocity of a point of the curves in space while one coordinate of the family varies. -/
theorem hasDerivAt_spaceCurve_update {G : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => G x.1 x.2) (hr : r ≠ 0)
    (hS : ∀ u t, G u t 0 ^ 2 + (G u t 1 - r) ^ 2 + G u t 2 ^ 2 ≠ 0) {u : Fin k → ℝ} {j : Fin k}
    (hu : u j = 0) (a : ℝ) :
    HasDerivAt (fun s => spaceCurve r (G (Function.update u j s)) (2 * arctan a))
      (invertDeriv r (G u a) (deriv (fun s => G (Function.update u j s) a) 0)) 0 := by
  have h0 : Function.update u j 0 = u := by rw [← hu, Function.update_eq_self]
  have h1 : HasDerivAt (fun s => G (Function.update u j s) a)
      (deriv (fun s => G (Function.update u j s) a) 0) 0 :=
    ((hG.comp ((Vassiliev.contDiff_update u j).prodMk contDiff_const)).differentiable
      (by simp) 0).hasDerivAt
  have h2 := hasDerivAt_invert (r := r) h1 (hS _ _)
  rw [h0] at h2
  simpa only [spaceCurve_two_mul_arctan hr (hS _)] using h2

/-! ### Positive resolutions -/

/-- **Resolutions of singular long knots close to positive resolutions.**  The closures of a
complete resolution of a singular long knot, turned by one rotation of the 3-sphere so that they
come from knots in space, are a positive resolution of the closure of the singular long knot, turned
by the same rotation. -/
theorem exists_isPositiveResolution {T : (Fin k → Bool) → LongKnot} (hT : K.IsResolution T) :
    ∃ (φ : ℝ) (L : MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k)
      (T' : (Fin k → Bool) → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      L.IsPositiveResolution T' ∧
      (∀ t, (stereoInv (L 0 t) : EuclideanSpace ℝ (Fin 4)) =
        coordRotation 1 3 (by decide) φ (singularClosure K 0 t)) ∧
      ∀ ε, (∀ t, (stereoInv (T' ε 0 t) : EuclideanSpace ℝ (Fin 4)) =
        coordRotation 1 3 (by decide) φ (closure (T ε) 0 t)) ∧
        (closure (T ε)).IsotopicB (T' ε).toSphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨F, hF, hFT⟩ := hT
  obtain ⟨G, hG, hGF, B, hB⟩ := exists_bounded_unfolding hF
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ B < r := ⟨|B| + 1, by positivity, by
    linarith [le_abs_self B]⟩
  have hr1 : r ≠ 0 := hr0.ne'
  have hS (u : Fin k → ℝ) (t : ℝ) : G u t 0 ^ 2 + (G u t 1 - r) ^ 2 + G u t 2 ^ 2 ≠ 0 := by
    have h1 : G u t 1 - r ≠ 0 := by
      rcases hB u t with h | h
      · simp [h, LongKnot.line, hr1]
      · have h2 := (le_abs_self _).trans ((PiLp.norm_apply_le (G u t) 1).trans h)
        linarith
    positivity
  obtain ⟨h1, h2, h3, ⟨R, hR⟩, h5, h6⟩ := hG
  have hs (u : Fin k → ℝ) : ContDiff ℝ ∞ (G u) := h1.comp (contDiff_const.prodMk contDiff_id)
  have hpos (u : Fin k → ℝ) (j : Fin k) (hu : u j = 0) : 0 < tripleProduct
      (deriv (spaceCurve r (G u)) (2 * arctan (K.branch j true)))
      (deriv (spaceCurve r (G u)) (2 * arctan (K.branch j false)))
      (deriv (fun s => spaceCurve r (G (Function.update u j s)) (2 * arctan (K.branch j true))) 0 -
        deriv (fun s => spaceCurve r (G (Function.update u j s))
          (2 * arctan (K.branch j false))) 0) := by
    have hx : G u (K.branch j true) = G u (K.branch j false) :=
      (h5 u _ _).2 (.inr ⟨j, true, hu, rfl, rfl⟩)
    rw [(hasDerivAt_spaceCurve (hs u) hr1 (hS u) _).deriv,
      (hasDerivAt_spaceCurve (hs u) hr1 (hS u) _).deriv,
      (hasDerivAt_spaceCurve_update h1 hr1 hS hu _).deriv,
      (hasDerivAt_spaceCurve_update h1 hr1 hS hu _).deriv, hx, ← map_sub]
    refine tripleProduct_invertDeriv_pos (hS _ _) ?_
    have h7 (a b : ℝ) (x y z : EuclideanSpace ℝ (Fin 3)) :
        tripleProduct (a • x) (b • y) z = a * b * tripleProduct x y z := by
      simp only [Vassiliev.tripleProduct_eq, PiLp.smul_apply, smul_eq_mul]
      ring
    have h8 := cos_arctan_pos (K.branch j true)
    have h9 := cos_arctan_pos (K.branch j false)
    rw [h7]
    exact mul_pos (by positivity) (h6 u j hu)
  have hC (u : Fin k → ℝ) (θ : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (spaceCurve r (G u)) θ ≠ 0 := by
    rw [Ne, ← velocity_eq_zero_iff, velocity_eq_deriv]
    exact deriv_spaceCurve_ne_zero (hs u) (h3 u) (hR u) hr1 (hS u) θ
  have hD : ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => spaceCurve r (G x.1) x.2 :=
    contDiff_spaceCurve h1 hR hr1 hS
  have hE (u : Fin k → ℝ) (p q : Fin 1 × ℝ) :
      spaceCurve r (G u) p.2 = spaceCurve r (G u) q.2 ↔ SameParam p q ∨
        ∃ j b, u j = 0 ∧ SameParam p (0, 2 * arctan (K.branch j b)) ∧
          SameParam q (0, 2 * arctan (K.branch j !b)) := by
    rw [spaceCurve_eq_iff hr1 (hS u)]
    exact closedCurve_eq_iff_sameParam (h5 u) p q
  have hTG (ε : Fin k → Bool) : (T ε : ℝ → EuclideanSpace ℝ (Fin 3)) =
      G fun j => if ε j then 1 else -1 := by
    rw [hGF]
    exact funext (hFT ε)
  have hT (ε : Fin k → Bool) : ∃ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      M.toSphere = (closure (T ε)).rotate (turn r) :=
    Lasagna.exists_toSphere_eq _ fun i t h => by
      refine turn_closedCurve_three_ne_one hr1 (hS fun j => if ε j then 1 else -1) t ?_
      rw [← hTG]
      exact (congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 3) h).trans (by
        simp [spherePole])
  choose T' hT' using hT
  have hv (ε : Fin k → Bool) (i : Fin 1) (t : ℝ) :
      (stereoInv (T' ε i t) : EuclideanSpace ℝ (Fin 4)) = turn r (closure (T ε) i t) := by
    rw [← Link.toSphere_apply, hT']
    rfl
  refine ⟨2 * arctan r⁻¹, MarkedSingularLink.mk
    (toFun := fun _ => spaceCurve r (G 0))
    (branch := fun j b => (0, 2 * arctan (K.branch j b)))
    (contMDiff := fun _ => (hD.comp (contDiff_const.prodMk contDiff_id)).contMDiff)
    (mfderiv_ne_zero := fun _ => hC 0)
    (isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint)
    (eq_iff := fun p q => by simpa using hE 0 p q)
    (branch_injective := (singularClosure K).branch_injective)
    (transversal := fun j => ?_), T',
    ⟨fun u _ => spaceCurve r (G u), ⟨fun _ => ?_, fun _ _ => rfl, fun u _ => hC u, hE, ?_⟩, ?_, ?_⟩,
    ?_, fun ε => ⟨hv ε 0, ?_⟩⟩
  · simp only [velocity_eq_deriv]
    exact Vassiliev.linearIndependent_pair_of_tripleProduct_ne_zero (hpos 0 j rfl).ne'
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hD.contMDiff
  · intro u j hu
    simp only [velocity_eq_deriv]
    exact Vassiliev.linearIndependent_of_tripleProduct_ne_zero (hpos u j hu).ne'
  · intro u j hu
    simp only [velocity_eq_deriv]
    exact hpos u j hu
  · intro ε i t
    refine stereoInv_injective (Subtype.ext ?_)
    rw [hv, stereoInv_spaceCurve hr1 (hS _), ← hTG]
    rfl
  · intro t
    refine (stereoInv_spaceCurve hr1 (hS 0) t).trans ?_
    rw [show G 0 = K.toFun from funext h2]
    rfl
  · rw [hT']
    exact Link.isotopic_rotate_coordRotation _ _ _

end SharedLemmasB.LongKnotResolutions
