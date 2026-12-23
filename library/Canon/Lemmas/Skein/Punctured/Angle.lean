/-
The angle function along a contractible curve of the once-punctured torus whose lift closes up.
-/
import Canon.Lemmas.Skein.Punctured.CircleEssential

/-!
# The angle along a contractible curve

Let the lift `c` to the plane of a simple closed curve of the once-punctured torus close up.  If
the curve is contractible, a contraction, read on the square, lifts coordinate by coordinate
through `Circle.exp` to a map from the square to the plane which avoids the origin, is constant
on one side, takes the same values on the two adjacent sides and is `2π c` on the fourth side.
By `Surface.lift_one_eq_lift_zero` the direction of `c`, seen from the origin, then has a
continuous lift to the line with equal values at the two ends of a period, which descends to a
continuous angle function on the image of `c`.

## Main results

* `Skein.Punctured.IsPLoop.exists_square_of_isContractibleCurve`: the lifted contraction.
* `Skein.Punctured.IsPLoop.exists_angle_of_isContractibleCurve`: the angle function on the image
  of the lift of a contractible curve.
-/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- The lift of a simple closed curve which closes up has period `1`. -/
theorem IsPLoop.apply_add_one_of_zero {c : ℝ → ℝ × ℝ} (hc : IsPLoop c 0) (s : ℝ) :
    c (s + 1) = c s := by
  rw [hc.2.1 s]
  simp

/-- The lift of a simple closed curve which closes up is periodic under the integers. -/
theorem IsPLoop.apply_add_intCast_of_zero {c : ℝ → ℝ × ℝ} (hc : IsPLoop c 0) (s : ℝ) (n : ℤ) :
    c (s + n) = c s := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h := hc.apply_add_one_of_zero (s + ((n : ℤ) : ℝ))
    rw [← ih, ← h]
    congr 1
    push_cast
    ring
  | pred n ih =>
    have h := hc.apply_add_one_of_zero (s + ((-(n : ℤ) - 1 : ℤ) : ℝ))
    rw [← ih, ← h]
    congr 1
    push_cast
    ring

/-- **The lifted contraction.**  If the lift `c` of a simple closed curve of the punctured torus
closes up and the curve is contractible, there is a map `(W₁, W₂)` from the square to the plane
which avoids the origin, is constant on the side `s = 0`, takes the same values on the sides
`t = 0` and `t = 1`, and is `2π c` on the side `s = 1`. -/
theorem IsPLoop.exists_square_of_isContractibleCurve {c : ℝ → ℝ × ℝ} (hc : IsPLoop c 0)
    (h : Surface.IsContractibleCurve (Set.range fun s => proj (c s))) :
    ∃ W₁ W₂ : C(I × I, ℝ), (∀ p, ¬ (W₁ p = 0 ∧ W₂ p = 0)) ∧
      (∀ t, W₁ (0, t) = W₁ (0, 0)) ∧ (∀ t, W₂ (0, t) = W₂ (0, 0)) ∧
      (∀ s, W₁ (s, 0) = W₁ (s, 1)) ∧ (∀ s, W₂ (s, 0) = W₂ (s, 1)) ∧
      (∀ t : I, W₁ (1, t) = 2 * Real.pi * (c t).1) ∧
      ∀ t : I, W₂ (1, t) = 2 * Real.pi * (c t).2 := by
  obtain ⟨γ, hγ, hrange, y, ⟨G⟩⟩ := h
  have hoff : ∀ s, c s ∉ lattice := hc.2.2.2.1
  have hℓ : Continuous fun t : ℝ => proj (c t) :=
    (contMDiff_proj_comp hc.1.contMDiff hoff).continuous
  -- the loop read on the circle which parametrises the curve
  have hex : ∀ t : I, ∃ z : Circle, γ z = proj (c t) := fun t => by
    have h : proj (c t) ∈ range γ := by
      rw [hrange]
      exact mem_range_self (t : ℝ)
    exact h
  choose θ hθ using hex
  have hθc : Continuous θ := by
    refine hγ.continuous_iff.2 ?_
    have h : (γ ∘ θ) = fun t : I => proj (c t) := funext hθ
    rw [h]
    exact hℓ.comp continuous_subtype_val
  have hθ01 : θ 0 = θ 1 := by
    refine hγ.injective ?_
    rw [hθ, hθ]
    have h : c ((1 : I) : ℝ) = c ((0 : I) : ℝ) := by
      have h2 := hc.apply_add_one_of_zero 0
      rw [zero_add] at h2
      rw [Set.Icc.coe_one, Set.Icc.coe_zero, h2]
    rw [h]
  -- the contraction read on the square, from the constant to the loop
  let Hx : C(I × I, Circle × Circle) :=
    ⟨fun p => ((G (unitInterval.symm p.1, θ p.2) : Surface.puncturedTorus) : Circle × Circle),
      continuous_subtype_val.comp (G.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (hθc.comp continuous_snd)))⟩
  have hHx : ∀ s t, Hx (s, t) =
      ((G (unitInterval.symm s, θ t) : Surface.puncturedTorus) : Circle × Circle) := fun _ _ => rfl
  have hHx0 : ∀ t, Hx (0, t) = ((y : Surface.puncturedTorus) : Circle × Circle) := fun t => by
    rw [hHx, unitInterval.symm_zero, G.apply_one]
    rfl
  have hHx1 : ∀ t : I, Hx (1, t) = pexp (c t) := fun t => by
    rw [hHx, unitInterval.symm_one, G.apply_zero, hθ, coe_proj_of_notMem (hoff t)]
  have hHxne : ∀ p, Hx p ≠ 1 := fun p => (G (unitInterval.symm p.1, θ p.2)).2
  have hHxside : ∀ s, Hx (s, 0) = Hx (s, 1) := fun s => by rw [hHx, hHx, hθ01]
  -- the lifts of the two coordinates
  have cov := Circle.isCoveringMap_exp
  have key : ∀ (π : C(Circle × Circle, Circle)) (d : ℝ → ℝ), Continuous d →
      (∀ t : I, π (pexp (c t)) = Circle.exp (2 * Real.pi * d t)) →
      ∃ W : C(I × I, ℝ), (∀ p, Circle.exp (W p) = π (Hx p)) ∧ (∀ t, W (0, t) = W (0, 0)) ∧
        (∀ s, W (s, 0) = W (s, 1)) ∧ ∀ t : I, W (1, t) = 2 * Real.pi * d t := by
    intro π d hd hπ
    obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (π ((y : Surface.puncturedTorus) : Circle × Circle))
    have H_0 : ∀ t, (π.comp Hx) (0, t) = Circle.exp ((ContinuousMap.const I e₀) t) := fun t => by
      rw [ContinuousMap.comp_apply, hHx0, ContinuousMap.const_apply, he₀]
    obtain ⟨Hl, hHl⟩ : ∃ Hl, Hl = cov.liftHomotopy (π.comp Hx) (ContinuousMap.const I e₀) H_0 :=
      ⟨_, rfl⟩
    have hlifts : ∀ p, Circle.exp (Hl p) = π (Hx p) := fun p => by
      rw [hHl]
      exact congr_fun (cov.liftHomotopy_lifts (π.comp Hx) (ContinuousMap.const I e₀) H_0) p
    have hzero : ∀ t, Hl (0, t) = e₀ := fun t => by
      rw [hHl]
      exact cov.liftHomotopy_zero (π.comp Hx) _ H_0 t
    have hside : (fun s : I => Hl (s, 0)) = fun s : I => Hl (s, 1) :=
      cov.eq_of_comp_eq (Hl.continuous.comp (continuous_id.prodMk continuous_const))
        (Hl.continuous.comp (continuous_id.prodMk continuous_const))
        (funext fun s => by simp only [Function.comp_apply, hlifts, hHxside s]) 0
        (by rw [hzero, hzero])
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hlifts (1, 0)).trans ((congrArg π (hHx1 0)).trans
      (hπ 0)))
    have htop : (fun t : I => Hl (1, t) - m * (2 * Real.pi)) = fun t : I => 2 * Real.pi * d t :=
      cov.eq_of_comp_eq ((Hl.continuous.comp (continuous_const.prodMk continuous_id)).sub
          continuous_const)
        (continuous_const.mul (hd.comp continuous_subtype_val))
        (funext fun t => by
          simp only [Function.comp_apply]
          rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hlifts, hHx1, hπ]) 0
        (by rw [hm]; ring)
    refine ⟨⟨fun p => Hl p - m * (2 * Real.pi), Hl.continuous.sub continuous_const⟩,
      fun p => ?_, fun t => ?_, fun s => ?_, fun t => congr_fun htop t⟩
    · change Circle.exp (Hl p - m * (2 * Real.pi)) = π (Hx p)
      rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hlifts]
    · change Hl (0, t) - m * (2 * Real.pi) = Hl (0, 0) - m * (2 * Real.pi)
      rw [hzero, hzero]
    · change Hl (s, 0) - m * (2 * Real.pi) = Hl (s, 1) - m * (2 * Real.pi)
      rw [congr_fun hside s]
  obtain ⟨W₁, hW₁, hW₁0, hW₁s, hW₁1⟩ := key ContinuousMap.fst (fun t => (c t).1)
    (continuous_fst.comp hc.1.continuous) fun t => by
      rw [pexp, SmoothCover.torus_apply]
      rfl
  obtain ⟨W₂, hW₂, hW₂0, hW₂s, hW₂1⟩ := key ContinuousMap.snd (fun t => (c t).2)
    (continuous_snd.comp hc.1.continuous) fun t => by
      rw [pexp, SmoothCover.torus_apply]
      rfl
  refine ⟨W₁, W₂, fun p hp => hHxne p (Prod.ext ?_ ?_), hW₁0, hW₂0, hW₁s, hW₂s, hW₁1, hW₂1⟩
  · have := hW₁ p
    rw [hp.1, Circle.exp_zero] at this
    exact this.symm
  · have := hW₂ p
    rw [hp.2, Circle.exp_zero] at this
    exact this.symm

/-- **The angle along a period.**  If the lift `c` of a simple closed curve of the punctured
torus closes up and the curve is contractible, the direction of `c` seen from the origin has a
continuous angle along a period which takes the same value at both ends. -/
theorem IsPLoop.exists_angle_unitInterval {c : ℝ → ℝ × ℝ} (hc : IsPLoop c 0)
    (h : Surface.IsContractibleCurve (Set.range fun s => proj (c s))) :
    ∃ a : I → ℝ, Continuous a ∧ a 1 = a 0 ∧ ∀ t : I,
      (c t).1 * Real.sin (a t) = (c t).2 * Real.cos (a t) ∧
        0 < (c t).1 * Real.cos (a t) + (c t).2 * Real.sin (a t) := by
  obtain ⟨W₁, W₂, hne0, hW₁0, hW₂0, hW₁s, hW₂s, hW₁1, hW₂1⟩ :=
    hc.exists_square_of_isContractibleCurve h
  have hne : ∀ p, (W₁ p : ℂ) + W₂ p * Complex.I ≠ 0 := by
    intro p h
    have h1 : W₁ p = 0 := by simpa using congrArg Complex.re h
    have h2 : W₂ p = 0 := by simpa using congrArg Complex.im h
    exact hne0 p ⟨h1, h2⟩
  -- the direction of the lift
  let D : C(I × I, Circle) := Circle.ofNonzero.comp
    ⟨fun p => ⟨(W₁ p : ℂ) + W₂ p * Complex.I, hne p⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hD : ∀ p, ((D p : Circle) : ℂ) =
      ((W₁ p : ℂ) + W₂ p * Complex.I) / ‖(W₁ p : ℂ) + W₂ p * Complex.I‖ := fun p => rfl
  -- a lift of the direction along the side `s = 1`
  have cov := Circle.isCoveringMap_exp
  let top : C(I, Circle) := ⟨fun t => D (1, t), D.continuous.comp (by fun_prop)⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (top 0)
  obtain ⟨a, ha⟩ : ∃ a : C(I, ℝ), a = cov.liftPath top e₀ he₀.symm := ⟨_, rfl⟩
  have hlift : ∀ t, Circle.exp (a t) = D (1, t) := fun t => by
    rw [ha]
    exact congr_fun (cov.liftPath_lifts top e₀ he₀.symm) t
  have h01 : a 1 = a 0 := Surface.lift_one_eq_lift_zero D (fun t => ?_) (fun s => ?_)
    (a := fun t : I => a t) a.continuous hlift
  · refine ⟨fun t => a t, a.continuous, h01, fun t => ?_⟩
    have hz := congrArg (fun z : Circle => (z : ℂ)) (hlift t)
    beta_reduce at hz
    rw [Circle.coe_exp, hD, hW₁1 t, hW₂1 t] at hz
    have hz0 := hne (1, t)
    rw [hW₁1 t, hW₂1 t] at hz0
    have hN : 0 < ‖((2 * Real.pi * (c t).1 : ℝ) : ℂ) + ((2 * Real.pi * (c t).2 : ℝ) : ℂ) *
        Complex.I‖ := norm_pos_iff.2 hz0
    have hcos : Real.cos (a t) = 2 * Real.pi * (c t).1 /
        ‖((2 * Real.pi * (c t).1 : ℝ) : ℂ) + ((2 * Real.pi * (c t).2 : ℝ) : ℂ) * Complex.I‖ := by
      have h1 := congrArg Complex.re hz
      rw [Complex.exp_ofReal_mul_I_re, Complex.div_ofReal_re] at h1
      simpa using h1
    have hsin : Real.sin (a t) = 2 * Real.pi * (c t).2 /
        ‖((2 * Real.pi * (c t).1 : ℝ) : ℂ) + ((2 * Real.pi * (c t).2 : ℝ) : ℂ) * Complex.I‖ := by
      have h1 := congrArg Complex.im hz
      rw [Complex.exp_ofReal_mul_I_im, Complex.div_ofReal_im] at h1
      simpa using h1
    have hxy : 0 < (c t).1 ^ 2 + (c t).2 ^ 2 := by
      by_contra hcon
      have h1 : (c t).1 = 0 := by nlinarith [sq_nonneg (c t).1, sq_nonneg (c t).2]
      have h2 : (c t).2 = 0 := by nlinarith [sq_nonneg (c t).1, sq_nonneg (c t).2]
      have h3 : c t = 0 := Prod.ext h1 h2
      exact hc.2.2.2.1 t (h3 ▸ lattice.zero_mem)
    rw [hcos, hsin]
    constructor
    · ring
    · have e : (c t).1 * (2 * Real.pi * (c t).1 /
          ‖((2 * Real.pi * (c t).1 : ℝ) : ℂ) + ((2 * Real.pi * (c t).2 : ℝ) : ℂ) * Complex.I‖) +
          (c t).2 * (2 * Real.pi * (c t).2 /
          ‖((2 * Real.pi * (c t).1 : ℝ) : ℂ) + ((2 * Real.pi * (c t).2 : ℝ) : ℂ) * Complex.I‖) =
          2 * Real.pi * ((c t).1 ^ 2 + (c t).2 ^ 2) /
          ‖((2 * Real.pi * (c t).1 : ℝ) : ℂ) + ((2 * Real.pi * (c t).2 : ℝ) : ℂ) * Complex.I‖ := by
        ring
      rw [e]
      have hpi := Real.pi_pos
      positivity
  · apply Circle.ext
    rw [hD, hD, hW₁0 t, hW₂0 t]
  · apply Circle.ext
    rw [hD, hD, hW₁s s, hW₂s s]

/-- **The angle function along a contractible curve.**  If the lift `c` of a simple closed curve
of the punctured torus closes up and the curve is contractible, there is a continuous function
on the image of `c` which gives at every point the angle of the direction of the point seen
from the origin. -/
theorem IsPLoop.exists_angle_of_isContractibleCurve {c : ℝ → ℝ × ℝ} (hc : IsPLoop c 0)
    (h : Surface.IsContractibleCurve (Set.range fun s => proj (c s))) :
    ∃ Θ : ℝ × ℝ → ℝ, ContinuousOn Θ (Set.range c) ∧ ∀ p ∈ Set.range c,
      p.1 * Real.sin (Θ p) = p.2 * Real.cos (Θ p) ∧
        0 < p.1 * Real.cos (Θ p) + p.2 * Real.sin (Θ p) := by
  obtain ⟨a, ha, h01, hang⟩ := hc.exists_angle_unitInterval h
  -- a period of the curve, as a map onto its image
  let f : I → range c := fun t => ⟨c t, mem_range_self (t : ℝ)⟩
  have hf : Continuous f := (hc.1.continuous.comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective f := by
    rintro ⟨q, s, rfl⟩
    refine ⟨⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, Subtype.ext ?_⟩
    show c (Int.fract s) = c s
    have h1 := hc.apply_add_intCast_of_zero s (-⌊s⌋)
    rw [← h1]
    congr 1
    rw [Int.fract]
    push_cast
    ring
  have hq : Topology.IsQuotientMap f := hf.isClosedMap.isQuotientMap hf hsurj
  -- the angle depends on the point only
  have hwell : ∀ t t' : I, f t = f t' → a t = a t' := by
    intro t t' htt
    have h1 : c t = c t' := congrArg Subtype.val htt
    obtain ⟨k, hk⟩ := hc.2.2.2.2 t t' (by rw [h1, sub_self]; exact lattice.zero_mem)
    have ht := t.2
    have ht' := t'.2
    have hk1 : (k : ℝ) ≤ 1 := by linarith [ht.1, ht'.2]
    have hk2 : (-1 : ℝ) ≤ k := by linarith [ht.2, ht'.1]
    have hk1' : k ≤ 1 := by exact_mod_cast hk1
    have hk2' : -1 ≤ k := by exact_mod_cast hk2
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · have e1 : t = 1 := Subtype.ext (by
        push_cast at hk
        rw [Set.Icc.coe_one]
        linarith [ht.2, ht'.1])
      have e0 : t' = 0 := Subtype.ext (by
        push_cast at hk
        rw [Set.Icc.coe_zero]
        linarith [ht.2, ht'.1])
      rw [e1, e0, h01]
    · have e : t = t' := Subtype.ext (by
        push_cast at hk
        linarith)
      rw [e]
    · have e0 : t = 0 := Subtype.ext (by
        push_cast at hk
        rw [Set.Icc.coe_zero]
        linarith [ht.1, ht'.2])
      have e1 : t' = 1 := Subtype.ext (by
        push_cast at hk
        rw [Set.Icc.coe_one]
        linarith [ht.1, ht'.2])
      rw [e0, e1, h01]
  let Θ' : range c → ℝ := fun q => a (Function.surjInv hsurj q)
  have hΘ'f : Θ' ∘ f = a := funext fun t => hwell _ _ (Function.surjInv_eq hsurj (f t))
  have hΘ'c : Continuous Θ' := hq.continuous_iff.2 (by rw [hΘ'f]; exact ha)
  classical
  refine ⟨fun p => if hp : p ∈ range c then Θ' ⟨p, hp⟩ else 0, ?_, fun p hp => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : (range c).domRestrict (fun p => if hp : p ∈ range c then Θ' ⟨p, hp⟩ else 0) =
        Θ' := by
      funext q
      show (if hp : (q : ℝ × ℝ) ∈ range c then Θ' ⟨q, hp⟩ else 0) = Θ' q
      rw [dif_pos q.2]
    rw [e]
    exact hΘ'c
  · obtain ⟨t, ht⟩ := hsurj ⟨p, hp⟩
    have hpt : c t = p := congrArg Subtype.val ht
    have hval : (if hp : p ∈ range c then Θ' ⟨p, hp⟩ else 0) = a t := by
      rw [dif_pos hp, ← ht]
      exact congr_fun hΘ'f t
    beta_reduce
    rw [hval, ← hpt]
    exact hang t

end Skein.Punctured
