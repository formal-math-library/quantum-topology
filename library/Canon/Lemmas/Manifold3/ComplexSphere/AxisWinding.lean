/-
Self-maps of the sphere of ℂ² that keep a great circle.
-/
import Canon.Lemmas.Manifold3.ComplexSphere.Degree
import Canon.Lemmas.Topology.AnnulusCore

/-!
# Maps of the sphere of `ℂ²` that keep the circle `w = 0`

A map `H` that sends exactly the circle `w = 0` into itself acts on this circle with a degree `e`
and multiplies the winding of loops around it by an integer `d`.  It is homotopic to the map that
raises the first direction to the power `e` and the second to the power `d`, so its degree is
`e d`: linking numbers with the circle are preserved by a map of degree `1` that is the identity
on it up to homotopy.

## Main results

* `Manifold3.ComplexSphere.exists_degree_eq_mul`: the degree and the action on windings.
-/

open Metric Real
open scoped unitInterval

namespace Manifold3.ComplexSphere

/-- The plane `ℂ²`. -/
private abbrev E : Type := EuclideanSpace ℂ (Fin 2)

/-- The unit sphere of `ℂ²`. -/
private abbrev S : Type := ↥(sphere (0 : E) 1)

/-- A continuous norm times a direction that is continuous where the norm is positive is
continuous. -/
theorem continuous_norm_mul {X : Type*} [TopologicalSpace X] {b : X → ℝ} (hb : Continuous b)
    {θ : X → Circle} (hθ : ∀ x, b x ≠ 0 → ContinuousAt θ x) :
    Continuous fun x => (b x : ℂ) * (θ x : ℂ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne (b x) 0 with h | h
  · have h0 : (b x : ℂ) * (θ x : ℂ) = 0 := by simp [h]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    exact (continuous_norm.comp hb).tendsto' x 0 (by simp [h])
  · exact (Complex.continuous_ofReal.comp hb).continuousAt.mul
      (continuous_subtype_val.continuousAt.comp (hθ x h))

/-- A continuous family of pairs of complex numbers on the sphere. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X] {a b : X → ℂ} (ha : Continuous a)
    (hb : Continuous b) (h : ∀ x, ‖a x‖ ^ 2 + ‖b x‖ ^ 2 = 1) :
    Continuous fun x => mk (a x) (b x) (h x) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  exacts [ha, hb]

/-- The direction of a continuous function is continuous where it does not vanish. -/
theorem continuousAt_unitDirection_comp {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) {x : X} (hx : f x ≠ 0) : ContinuousAt (fun y => unitDirection (f y)) x :=
  (continuousAt_unitDirection hx).comp hf.continuousAt

/-- The winding map of a loop off the circle `w = 0`. -/
noncomputable def sndDirection (γ : C(Circle, S)) (h : ∀ u, (γ u : E) 1 ≠ 0) :
    C(Circle, Circle) :=
  ⟨fun u => unitDirection ((γ u : E) 1), continuous_iff_continuousAt.2 fun u =>
    continuousAt_unitDirection_comp ((continuous_coord 1).comp γ.continuous) (h u)⟩

/-- The point at time `t` of the deformation of the complement of the circle `w = 0` onto the
circle `z = 0`. -/
noncomputable def sndRetraction (p : I × S) : S :=
  mk (((1 - (p.1 : ℝ)) : ℝ) * (p.2 : E) 0)
    ((√(1 - (1 - (p.1 : ℝ)) ^ 2 * ‖(p.2 : E) 0‖ ^ 2) : ℝ) * (unitDirection ((p.2 : E) 1) : ℂ))
    (by
      have h0 := norm_sq_add p.2
      have h1 := p.1.2.1
      have h2 := p.1.2.2
      have h3 : (1 - (p.1 : ℝ)) ^ 2 * ‖(p.2 : E) 0‖ ^ 2 ≤ 1 :=
        mul_le_one₀ (by nlinarith) (sq_nonneg _) (by nlinarith [sq_nonneg ‖(p.2 : E) 1‖])
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
        mul_pow, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, sq_sqrt (by linarith)]
      ring)

/-- The deformation is continuous off the circle `w = 0`. -/
theorem continuousAt_sndRetraction {p : I × S} (hp : (p.2 : E) 1 ≠ 0) :
    ContinuousAt sndRetraction p := by
  refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2
    ((PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_))
  have hd : ContinuousAt (fun q : I × S => unitDirection ((q.2 : E) 1)) p :=
    continuousAt_unitDirection_comp ((continuous_coord 1).comp continuous_snd) hp
  fin_cases i
  · exact ((Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
        ((continuous_coord 0).comp continuous_snd)).continuousAt
  · exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).pow 2).mul
        ((continuous_norm.comp ((continuous_coord 0).comp continuous_snd)).pow 2))))).continuousAt.mul
      (continuous_subtype_val.continuousAt.comp hd)

/-- The deformation starts at the identity. -/
theorem sndRetraction_zero (x : S) : sndRetraction (0, x) = x := by
  have h := norm_sq_add x
  apply ext
  · simp [sndRetraction]
  · show ((√(1 - (1 - ((0 : I) : ℝ)) ^ 2 * ‖(x : E) 0‖ ^ 2) : ℝ) : ℂ) * _ = _
    rw [Set.Icc.coe_zero, sub_zero, one_pow, one_mul,
      show 1 - ‖(x : E) 0‖ ^ 2 = ‖(x : E) 1‖ ^ 2 by linarith, sqrt_sq (norm_nonneg _)]
    exact norm_mul_unitDirection _

/-- The deformation ends on the circle `z = 0`, in the direction of the second coordinate. -/
theorem sndRetraction_one (x : S) :
    sndRetraction (1, x) = mk 0 (unitDirection ((x : E) 1)) (by simp [Circle.norm_coe]) := by
  apply ext <;> simp [sndRetraction]

/-- The deformation stays off the circle `w = 0`. -/
theorem sndRetraction_ne_zero {p : I × S} (hp : (p.2 : E) 1 ≠ 0) :
    (sndRetraction p : E) 1 ≠ 0 := by
  have h0 := norm_sq_add p.2
  have h2 : 0 < ‖(p.2 : E) 1‖ ^ 2 := by positivity
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt (Real.sqrt_pos.2 ?_))) (Circle.coe_ne_zero _)
  have h3 : (1 - (p.1 : ℝ)) ^ 2 * ‖(p.2 : E) 0‖ ^ 2 ≤ ‖(p.2 : E) 0‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [p.1.2.1, p.1.2.2])
  linarith

/-- A map that keeps the norm of its second coordinate and deforms the direction is homotopic to
the deformed one. -/
theorem homotopic_of_direction (H : C(S, S)) (θ : I → S → Circle)
    (hθ : ∀ p : I × S, (H p.2 : E) 1 ≠ 0 → ContinuousAt (fun q : I × S => θ q.1 q.2) p)
    (H₀ H₁ : C(S, S))
    (h₀ : ∀ x, (H₀ x : E) 0 = (H x : E) 0 ∧ (H₀ x : E) 1 = ‖(H x : E) 1‖ * (θ 0 x : ℂ))
    (h₁ : ∀ x, (H₁ x : E) 0 = (H x : E) 0 ∧ (H₁ x : E) 1 = ‖(H x : E) 1‖ * (θ 1 x : ℂ)) :
    H₀.Homotopic H₁ := by
  have hn : ∀ p : I × S,
      ‖(H p.2 : E) 0‖ ^ 2 + ‖((‖(H p.2 : E) 1‖ : ℝ) : ℂ) * (θ p.1 p.2 : ℂ)‖ ^ 2 = 1 := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
    exact norm_sq_add _
  have hc : Continuous fun p : I × S =>
      mk ((H p.2 : E) 0) ((‖(H p.2 : E) 1‖ : ℝ) * (θ p.1 p.2 : ℂ)) (hn p) :=
    continuous_mk ((continuous_coord 0).comp (H.continuous.comp continuous_snd))
      (continuous_norm_mul
        (continuous_norm.comp ((continuous_coord 1).comp (H.continuous.comp continuous_snd)))
        fun p hp => hθ p fun h => hp (show ‖(H p.2 : E) 1‖ = 0 by rw [h, norm_zero])) hn
  exact ⟨{ toFun := fun p => mk ((H p.2 : E) 0) ((‖(H p.2 : E) 1‖ : ℝ) * (θ p.1 p.2 : ℂ)) (hn p)
           continuous_toFun := hc
           map_zero_left := fun x => ext (h₀ x).1.symm (h₀ x).2.symm
           map_one_left := fun x => ext (h₁ x).1.symm (h₁ x).2.symm }⟩

/-- **Maps that keep a great circle.**  Let `H` send exactly the circle `w = 0` into itself and
act on it by `g`.  For some integer `d` the degree of `H` is `d` times the degree of `g`, and `H`
multiplies by `d` the winding around the circle of every loop off it. -/
theorem exists_degree_eq_mul (H : C(S, S)) (hH : ∀ x : S, (H x : E) 1 = 0 ↔ (x : E) 1 = 0)
    (g : C(Circle, Circle))
    (hg : ∀ u : Circle, (H (mk (u : ℂ) 0 (by simp [Circle.norm_coe])) : E) 0 = (g u : ℂ)) :
    ∃ d : ℤ, degree H = Circle.degree g * d ∧
      ∀ (γ : C(Circle, S)) (hγ : ∀ u, (γ u : E) 1 ≠ 0),
        Circle.degree (sndDirection (H.comp γ) fun u => mt (hH _).1 (hγ u)) =
          d * Circle.degree (sndDirection γ hγ) := by
  -- the action on the circle `z = 0`
  let T : C(Circle, Circle) := sndDirection
    (H.comp ⟨fun u : Circle => mk 0 (u : ℂ) (by simp [Circle.norm_coe]),
      continuous_mk continuous_const continuous_subtype_val fun u : Circle =>
        (show ‖(0 : ℂ)‖ ^ 2 + ‖(u : ℂ)‖ ^ 2 = 1 by simp [Circle.norm_coe])⟩)
    fun u => mt (hH _).1 (Circle.coe_ne_zero u)
  set d := Circle.degree T with hd
  obtain ⟨G⟩ := Circle.homotopic_of_degree_eq (f := T)
    (g := ⟨fun z : Circle => z ^ d, continuous_zpow d⟩) (by rw [Circle.degree_zpow])
  have hθ : ∀ p : I × S, (p.2 : E) 1 ≠ 0 →
      ContinuousAt (fun q : I × S => unitDirection ((H (sndRetraction q) : E) 1)) p := fun p hp =>
    (continuousAt_unitDirection (mt (hH _).1 (sndRetraction_ne_zero hp))).comp
      (f := fun q : I × S => (H (sndRetraction q) : E) 1)
      (((continuous_coord 1).comp H.continuous).continuousAt.comp (continuousAt_sndRetraction hp))
  refine ⟨d, ?_, fun γ hγ => ?_⟩
  · have hB : ∀ x : S, ‖(H x : E) 1‖ ≠ 0 → (x : E) 1 ≠ 0 := fun x h h' =>
      h (by rw [(hH x).2 h', norm_zero])
    have hdir : ∀ x : S, (H x : E) 1 ≠ 0 →
        ContinuousAt (fun y : S => unitDirection ((y : E) 1)) x := fun x hx =>
      continuousAt_unitDirection_comp (continuous_coord 1) (mt (hH x).2 hx)
    -- the second direction of `H` replaced by that of `T`, and then by a power
    have hn : ∀ θ : S → Circle, ∀ x,
        ‖(H x : E) 0‖ ^ 2 + ‖((‖(H x : E) 1‖ : ℝ) : ℂ) * (θ x : ℂ)‖ ^ 2 = 1 := fun θ x => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
      exact norm_sq_add _
    have hcH : ∀ θ : S → Circle, (∀ x, (H x : E) 1 ≠ 0 → ContinuousAt θ x) →
        Continuous fun x => mk ((H x : E) 0) ((‖(H x : E) 1‖ : ℝ) * (θ x : ℂ)) (hn θ x) :=
      fun θ hc => continuous_mk ((continuous_coord 0).comp H.continuous)
        (continuous_norm_mul (continuous_norm.comp ((continuous_coord 1).comp H.continuous))
          fun x hx => hc x fun h => hx (show ‖(H x : E) 1‖ = 0 by rw [h, norm_zero])) (hn θ)
    let H₁ : C(S, S) := ⟨_, hcH (fun x => T (unitDirection ((x : E) 1)))
      fun x hx => T.continuous.continuousAt.comp (hdir x hx)⟩
    let H₂ : C(S, S) := ⟨_, hcH (fun x => unitDirection ((x : E) 1) ^ d)
      fun x hx => (continuous_zpow d).continuousAt.comp (hdir x hx)⟩
    have e₁ : H.Homotopic H₁ := homotopic_of_direction H
      (fun t x => unitDirection ((H (sndRetraction (t, x)) : E) 1))
      (fun p hp => hθ p (mt (hH _).2 hp)) H H₁
      (fun x => ⟨rfl, by simp only [sndRetraction_zero, norm_mul_unitDirection]⟩)
      (fun x => ⟨rfl, by
        show _ = (‖(H x : E) 1‖ : ℂ) * _
        rw [sndRetraction_one]
        rfl⟩)
    have e₂ : H₁.Homotopic H₂ := homotopic_of_direction H
      (fun t x => G (t, unitDirection ((x : E) 1)))
      (fun p hp => G.continuous.continuousAt.comp (continuousAt_fst.prodMk
        (continuousAt_unitDirection_comp ((continuous_coord 1).comp continuous_snd)
          (mt (hH _).2 hp)))) H₁ H₂
      (fun x => ⟨rfl, by rw [G.apply_zero]; rfl⟩) (fun x => ⟨rfl, by rw [G.apply_one]; rfl⟩)
    -- positive combinations with the join of `g` and the power
    let M : C(S, S) := ((swap : C(S, S)).comp ((radialMap g).comp (swap : C(S, S)))).comp
      (powerMap d)
    have hM0 : ∀ x : S, (M x : E) 0 = (‖(x : E) 0‖ : ℂ) * g (unitDirection ((x : E) 0)) :=
      fun x => rfl
    have hM1 : ∀ x : S, (M x : E) 1 = powC d ((x : E) 1) := fun x => rfl
    let A : I × S → ℂ := fun p => ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (H p.2 : E) 0 +
      ((p.1 : ℝ) : ℂ) * (M p.2 : E) 0
    let b : I × S → ℝ := fun p => (1 - (p.1 : ℝ)) * ‖(H p.2 : E) 1‖ + (p.1 : ℝ) * ‖(p.2 : E) 1‖
    have hA : Continuous A :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub
        (continuous_subtype_val.comp continuous_fst))).mul ((continuous_coord 0).comp
          (H.continuous.comp continuous_snd))).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_coord 0).comp (M.continuous.comp continuous_snd)))
    have hb : Continuous b :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_norm.comp ((continuous_coord 1).comp (H.continuous.comp continuous_snd)))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_norm.comp ((continuous_coord 1).comp continuous_snd)))
    have hpos : ∀ p : I × S, 0 < ‖A p‖ ^ 2 + b p ^ 2 := fun ⟨t, x⟩ => by
      rcases eq_or_ne ((x : E) 1) 0 with hw | hw
      · have hn : ‖(x : E) 0‖ = 1 := by
          have h := norm_sq_add x
          rw [hw, norm_zero, zero_pow two_ne_zero, add_zero,
            sq_eq_one_iff] at h
          exact h.resolve_right (by linarith [norm_nonneg ((x : E) 0)])
        have hu : (x : E) 0 = (unitDirection ((x : E) 0) : ℂ) := by
          conv_lhs => rw [← norm_mul_unitDirection ((x : E) 0), hn, Complex.ofReal_one, one_mul]
        have hx : x = mk (unitDirection ((x : E) 0) : ℂ) 0 (by simp [Circle.norm_coe]) := ext hu hw
        have h1 : (H x : E) 0 = (g (unitDirection ((x : E) 0)) : ℂ) := by
          conv_lhs => rw [hx]
          exact hg _
        have h2 : A (t, x) = (g (unitDirection ((x : E) 0)) : ℂ) := by
          simp only [A, h1, hM0, hn]
          push_cast
          ring
        rw [h2, Circle.norm_coe]
        positivity
      · have h1 : 0 < ‖(H x : E) 1‖ := norm_pos_iff.2 (mt (hH x).1 hw)
        have h2 : 0 < ‖(x : E) 1‖ := norm_pos_iff.2 hw
        have : 0 < b (t, x) := by
          show 0 < (1 - (t : ℝ)) * _ + (t : ℝ) * _
          rcases t.2.1.eq_or_lt with h | h
          · rw [← h]; simpa using h1
          · have := t.2.2
            positivity
        positivity
    let N : I × S → ℝ := fun p => √(‖A p‖ ^ 2 + b p ^ 2)
    have hN : Continuous N := by fun_prop
    have hN0 : ∀ p, N p ≠ 0 := fun p => ne_of_gt (Real.sqrt_pos.2 (hpos p))
    have hdir' : ∀ p : I × S, b p / N p ≠ 0 →
        ContinuousAt (fun q : I × S => unitDirection ((q.2 : E) 1) ^ d) p := fun p hp =>
      (continuous_zpow d).continuousAt.comp (continuousAt_unitDirection_comp
        ((continuous_coord 1).comp continuous_snd) fun h => hp (by
          have h' : (p.2 : E) 1 = 0 := h
          simp [b, h', (hH p.2).2 h']))
    have hnorm : ∀ p : I × S, ‖A p / (N p : ℂ)‖ ^ 2 +
        ‖((b p / N p : ℝ) : ℂ) * ((unitDirection ((p.2 : E) 1) ^ d : Circle) : ℂ)‖ ^ 2 = 1 :=
      fun p => by
        rw [norm_mul, Circle.norm_coe, mul_one, norm_div, Complex.norm_real, Complex.norm_real,
          norm_div, norm_eq_abs, norm_eq_abs, div_pow, div_pow, sq_abs, sq_abs, ← add_div,
          Real.sq_sqrt (hpos p).le, div_self (hpos p).ne']
    have hcont : Continuous fun p : I × S => mk (A p / (N p : ℂ))
        (((b p / N p : ℝ) : ℂ) * ((unitDirection ((p.2 : E) 1) ^ d : Circle) : ℂ)) (hnorm p) :=
      continuous_mk (hA.div₀ (Complex.continuous_ofReal.comp hN)
        fun p => Complex.ofReal_ne_zero.2 (hN0 p))
        (continuous_norm_mul (hb.div₀ hN hN0) hdir') hnorm
    have e₃ : H₂.Homotopic M := ⟨{
      toFun := fun p => mk (A p / (N p : ℂ))
        (((b p / N p : ℝ) : ℂ) * ((unitDirection ((p.2 : E) 1) ^ d : Circle) : ℂ)) (hnorm p)
      continuous_toFun := hcont
      map_zero_left := fun x => by
        have h : N (0, x) = 1 := by
          simp [N, A, b, norm_sq_add (H x)]
        refine ext ?_ ?_
        · show A (0, x) / (N (0, x) : ℂ) = _
          simp [h, A, H₂]
        · show ((b (0, x) / N (0, x) : ℝ) : ℂ) * _ = _
          rw [h]
          simp [b, H₂]
      map_one_left := fun x => by
        have h : N (1, x) = 1 := by
          simp [N, A, b, hM0, Circle.norm_coe, norm_sq_add x]
        refine ext ?_ ?_
        · show A (1, x) / (N (1, x) : ℂ) = _
          simp [h, A]
        · show ((b (1, x) / N (1, x) : ℝ) : ℂ) * _ = _
          rw [h, hM1, powC]
          rcases eq_or_ne ((x : E) 1) 0 with hw | hw
          · simp [b, hw]
          · have hn : (‖(x : E) 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
            have : (x : E) 1 / (‖(x : E) 1‖ : ℂ) = (unitDirection ((x : E) 1) : ℂ) := by
              rw [div_eq_iff hn, mul_comm]
              exact (norm_mul_unitDirection _).symm
            simp [b, this, Circle.coe_zpow] }⟩
    have e₄ : (radialMap g).Homotopic (powerMap (Circle.degree g)) := by
      rw [← radialMap_zpow]
      refine radialMap_homotopic (Circle.homotopic_of_degree_eq ?_)
      exact (Circle.degree_zpow _).symm
    rw [homotopic_iff_degree_eq.1 ((e₁.trans e₂).trans e₃), degree_comp, degree_powerMap,
      homotopic_iff_degree_eq.1 ((ContinuousMap.Homotopic.refl _).comp
        (e₄.comp (ContinuousMap.Homotopic.refl (swap : C(S, S))))),
      ← powerMapFst, degree_powerMapFst]
  · rw [hd, ← Circle.degree_comp]
    refine Circle.degree_eq_of_homotopic ⟨{
      toFun := fun p => unitDirection ((H (sndRetraction (p.1, γ p.2)) : E) 1)
      continuous_toFun := continuous_iff_continuousAt.2 fun p =>
        (hθ (p.1, γ p.2) (hγ p.2)).comp (f := fun q : I × Circle => (q.1, γ q.2))
          (continuous_fst.prodMk (γ.continuous.comp continuous_snd)).continuousAt
      map_zero_left := fun u => by rw [sndRetraction_zero]; rfl
      map_one_left := fun u => by rw [sndRetraction_one]; rfl }⟩

end Manifold3.ComplexSphere
