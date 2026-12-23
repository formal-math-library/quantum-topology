/-
The self-linking number of a framed closed component of a framed tangle, defined in
`Canon.Lemmas.Tangle.SelfLinking`, is invariant under the three isotopy relations of framed
tangles, which distinguishes the framings of a round circle that make different numbers of turns.
The closed components of a framed tangle also form a framed link of `Canon.Knot.Framed`; the
isotopy relations of framed tangles give equivalences of these framed links, and an isotopy of
framed links inside the box is a fixed-end isotopy of framed tangles without arcs.
-/
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.SelfLinking
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Analysis.GaussLinking.HopfValue
import Canon.Lemmas.Analysis.GaussLinking.ParallelValue

open Set Filter
open scoped ContDiff Topology

namespace FramedTangleB

open GaussLinking

variable {a c : ℕ}

/-! ### Invariance of the self-linking number -/

/-- A rescaling `(x, y, z) ↦ (f x, y, g z)` of a framed tangle, which carries the framing along
by its differential, does not change the self-linking numbers of the closed components. -/
theorem IsRescaling.selfLinking_eq {T T' : FramedTangleB a c} (h : T.IsRescaling T')
    (j : Fin c) : T'.selfLinking j = T.selfLinking j := by
  obtain ⟨f, g, hV, -, hC⟩ := h
  have hf := hV.diffeo_fst
  have hg := hV.diffeo_snd
  have hf2 : ContDiff ℝ 2 f := contDiff_infty.1 hf.contDiff 2
  have hg2 : ContDiff ℝ 2 g := contDiff_infty.1 hg.contDiff 2
  have hf' : ContDiff ℝ 2 (deriv f) := contDiff_infty.1 (contDiff_deriv_of_isIncrDiffeo hf) 2
  have hg' : ContDiff ℝ 2 (deriv g) := contDiff_infty.1 (contDiff_deriv_of_isIncrDiffeo hg) 2
  have hc2 : ContDiff ℝ 2 (T.circle j) := contDiff_infty.1 (T.circle_contDiff j) 2
  have hν2 : ContDiff ℝ 2 (T.circleFrame j) := contDiff_infty.1 (T.circleFrame_contDiff j) 2
  have hσ : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  -- the interpolation between the identity and the rescaling, and its action on the framing
  set γ : ℝ → ℝ → ℝ × ℝ × ℝ := fun l t =>
    ((T.circle j t).1 + Real.smoothTransition l * (f (T.circle j t).1 - (T.circle j t).1),
      (T.circle j t).2.1,
      (T.circle j t).2.2 +
        Real.smoothTransition l * (g (T.circle j t).2.2 - (T.circle j t).2.2)) with hγdef
  set ν : ℝ → ℝ → ℝ × ℝ × ℝ := fun l t =>
    ((1 + Real.smoothTransition l * (deriv f (T.circle j t).1 - 1)) * (T.circleFrame j t).1,
      (T.circleFrame j t).2.1,
      (1 + Real.smoothTransition l * (deriv g (T.circle j t).2.2 - 1)) *
        (T.circleFrame j t).2.2) with hνdef
  have hx : ContDiff ℝ 2 fun p : ℝ × ℝ => (T.circle j p.2).1 := (hc2.comp contDiff_snd).fst
  have hy : ContDiff ℝ 2 fun p : ℝ × ℝ => (T.circle j p.2).2.1 :=
    (hc2.comp contDiff_snd).snd.fst
  have hz : ContDiff ℝ 2 fun p : ℝ × ℝ => (T.circle j p.2).2.2 :=
    (hc2.comp contDiff_snd).snd.snd
  have hl : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 := hσ.comp contDiff_fst
  have hγ : ContDiff ℝ 2 fun p : ℝ × ℝ => γ p.1 p.2 :=
    (hx.add (hl.mul ((hf2.comp hx).sub hx))).prodMk
      (hy.prodMk (hz.add (hl.mul ((hg2.comp hz).sub hz))))
  have hν : ContDiff ℝ 2 fun p : ℝ × ℝ => ν p.1 p.2 :=
    ((contDiff_const.add (hl.mul ((hf'.comp hx).sub contDiff_const))).mul
        (hν2.comp contDiff_snd).fst).prodMk
      ((hν2.comp contDiff_snd).snd.fst.prodMk
        ((contDiff_const.add (hl.mul ((hg'.comp hz).sub contDiff_const))).mul
          (hν2.comp contDiff_snd).snd.snd))
  -- the derivative factors are positive
  have hpos : ∀ (l : ℝ) {d : ℝ}, 0 < d → 0 < 1 + Real.smoothTransition l * (d - 1) := by
    intro l d hd
    have h0 := Real.smoothTransition.nonneg l
    have h1 := Real.smoothTransition.le_one l
    have h2 := mul_nonneg h0 hd.le
    rcases h1.lt_or_eq with h | h
    · nlinarith
    · rw [h]
      linarith
  have hderiv : ∀ l t, HasDerivAt (γ l)
      ((1 + Real.smoothTransition l * (deriv f (T.circle j t).1 - 1)) * (deriv (T.circle j) t).1,
        (deriv (T.circle j) t).2.1,
        (1 + Real.smoothTransition l * (deriv g (T.circle j t).2.2 - 1)) *
          (deriv (T.circle j) t).2.2) t := by
    intro l t
    have hd : HasDerivAt (T.circle j) (deriv (T.circle j) t) t :=
      ((T.circle_contDiff j).differentiable (by simp) t).hasDerivAt
    have hF : HasDerivAt (fun x => x + Real.smoothTransition l * (f x - x))
        (1 + Real.smoothTransition l * (deriv f (T.circle j t).1 - 1)) (T.circle j t).1 :=
      (hasDerivAt_id _).add (((hf.hasDerivAt _).sub (hasDerivAt_id _)).const_mul _)
    have hG : HasDerivAt (fun z => z + Real.smoothTransition l * (g z - z))
        (1 + Real.smoothTransition l * (deriv g (T.circle j t).2.2 - 1)) (T.circle j t).2.2 :=
      (hasDerivAt_id _).add (((hg.hasDerivAt _).sub (hasDerivAt_id _)).const_mul _)
    exact TangleB.hasDerivAt_scale hF hG hd
  obtain ⟨ε₀, hε₀, hfam⟩ := exists_forall_gaussLinking_pushOff_eq (γ := γ) (ν := ν)
    (a := 0) (b := 1) hγ hν
    (fun l t => by simp only [hγdef, T.circle_periodic j t])
    (fun l t => by simp only [hνdef, T.circle_periodic j t, T.circleFrame_periodic j t])
    (fun l _ t e => by
      rw [(hderiv l t).deriv] at e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
      have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      simp only [Prod.fst_zero, Prod.snd_zero] at e1 e2 e3
      refine T.circle_deriv_ne_zero j t (Prod.ext ?_ (Prod.ext e2 ?_))
      · exact (mul_eq_zero.1 e1).resolve_left (hpos l (hf.deriv_pos _)).ne'
      · exact (mul_eq_zero.1 e3).resolve_left (hpos l (hg.deriv_pos _)).ne')
    (fun l _ t t' e => by
      have h0 := Real.smoothTransition.nonneg l
      have h1 := Real.smoothTransition.le_one l
      simp only [hγdef, Prod.mk.injEq] at e
      obtain ⟨ex, ey, ez⟩ := e
      have ex' := (strictMono_add_mul_sub hf.strictMono h0 h1).injective ex
      have ez' := (strictMono_add_mul_sub hg.strictMono h0 h1).injective ez
      obtain ⟨n, hn⟩ := (T.circle_eq_imp (Prod.ext ex' (Prod.ext ey ez'))).2
      exact ⟨-n, by push_cast; linarith⟩)
    (fun l _ t r e => by
      rw [(hderiv l t).deriv] at e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
      have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      simp only [hνdef, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2 e3
      refine T.circleFrame_not_tangent j t r (Prod.ext ?_ (Prod.ext e2 ?_))
      · have hp := hpos l (hf.deriv_pos (T.circle j t).1)
        have : (1 + Real.smoothTransition l * (deriv f (T.circle j t).1 - 1)) *
            (T.circleFrame j t).1 =
            (1 + Real.smoothTransition l * (deriv f (T.circle j t).1 - 1)) *
              (r * (deriv (T.circle j) t).1) := by
          rw [e1]
          ring
        exact mul_left_cancel₀ hp.ne' this
      · have hp := hpos l (hg.deriv_pos (T.circle j t).2.2)
        have : (1 + Real.smoothTransition l * (deriv g (T.circle j t).2.2 - 1)) *
            (T.circleFrame j t).2.2 =
            (1 + Real.smoothTransition l * (deriv g (T.circle j t).2.2 - 1)) *
              (r * (deriv (T.circle j) t).2.2) := by
          rw [e3]
          ring
        exact mul_left_cancel₀ hp.ne' this)
  have hγ0 : γ 0 = T.circle j := by
    funext t
    simp [hγdef, Real.smoothTransition.zero]
  have hν0 : ν 0 = T.circleFrame j := by
    funext t
    simp [hνdef, Real.smoothTransition.zero]
  have hγ1 : γ 1 = T'.circle j := by
    funext t
    rw [show T'.circle j t = _ from hV.circle_eq j t]
    simp [hγdef, Real.smoothTransition.one]
  have hν1 : ν 1 = T'.circleFrame j := by
    funext t
    rw [hC j t]
    simp [hνdef, Real.smoothTransition.one]
  refine selfLinking_eq_of_eventually_eq ?_
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  have key := hfam ε hε 1 (right_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
  rw [hγ0, hν0, hγ1, hν1] at key
  unfold pushOffLinking
  rw [key]

/-- Framed tangles that are isotopic with free ends have, after a renumbering of the closed
components, the same self-linking numbers. -/
theorem FreeEndIsotopic.exists_perm_selfLinking_eq {T T' : FramedTangleB a c}
    (h : T.FreeEndIsotopic T') :
    ∃ τ : Equiv.Perm (Fin c), ∀ j, T'.selfLinking (τ j) = T.selfLinking j := by
  obtain ⟨T₁, hT₁, F, hF, ⟨σ₀, τ₀, φ₀, ψ₀, h0, -, hC0⟩, ⟨σ₁, τ₁, φ₁, ψ₁, h1, -, hC1⟩⟩ := h
  refine ⟨τ₀.trans τ₁, fun j => ?_⟩
  rw [Equiv.trans_apply, selfLinking_eq_of_isReparamVia h1 hC1, hF.selfLinking_eq (τ₀ j) 1 0,
    selfLinking_eq_of_isReparamVia h0 hC0, hT₁.selfLinking_eq]

/-! ### The self-linking numbers of the twisted rings -/

/-- The quarter turn `(x, y, z) ↦ (x, -z, y)` about the `x`-axis, which carries the plane
`z = 0` to the plane `y = 0`. -/
def quarterTurn (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, -p.2.2, p.2.1)

/-- The Gauss linking integral of two disjoint closed curves does not change under the quarter
turn about the `x`-axis. -/
theorem gaussLinking_quarterTurn {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (h₁ : ContDiff ℝ 2 c₁)
    (h₂ : ContDiff ℝ 2 c₂) (hp₁ : ∀ s, c₁ (s + T) = c₁ s) (hp₂ : ∀ t, c₂ (t + T) = c₂ t)
    (hne : ∀ s t, c₁ s ≠ c₂ t) :
    gaussLinking T (fun s => quarterTurn (c₁ s)) (fun t => quarterTurn (c₂ t)) =
      gaussLinking T c₁ c₂ := by
  have key := gaussLinking_comp_eq_of_family (T := T) (c₁ := c₁) (c₂ := c₂)
    (Φ := fun u p => (p.1, Real.cos u * p.2.1 - Real.sin u * p.2.2,
      Real.sin u * p.2.1 + Real.cos u * p.2.2)) ?_ ?_ h₁ h₂ hp₁ hp₂ hne (Real.pi / 2) 0
  · simpa [quarterTurn] using key
  · have hx : ContDiff ℝ 2 fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.1 := contDiff_fst.comp contDiff_snd
    have hy : ContDiff ℝ 2 fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.2.1 :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hz : ContDiff ℝ 2 fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.2.2 :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    have hc : ContDiff ℝ 2 fun p : ℝ × (ℝ × ℝ × ℝ) => Real.cos p.1 :=
      Real.contDiff_cos.comp contDiff_fst
    have hs : ContDiff ℝ 2 fun p : ℝ × (ℝ × ℝ × ℝ) => Real.sin p.1 :=
      Real.contDiff_sin.comp contDiff_fst
    exact hx.prodMk (((hc.mul hy).sub (hs.mul hz)).prodMk ((hs.mul hy).add (hc.mul hz)))
  · intro u p q hpq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨hx, hy, hz⟩ := hpq
    have hu := Real.sin_sq_add_cos_sq u
    have ey : p.2.1 = q.2.1 := by
      have : (p.2.1 - q.2.1) * (Real.sin u ^ 2 + Real.cos u ^ 2) = 0 := by
        linear_combination Real.cos u * hy + Real.sin u * hz
      rw [hu, mul_one] at this
      linarith
    have ez : p.2.2 = q.2.2 := by
      have : (p.2.2 - q.2.2) * (Real.sin u ^ 2 + Real.cos u ^ 2) = 0 := by
        linear_combination Real.cos u * hz - Real.sin u * hy
      rw [hu, mul_one] at this
      linarith
    exact Prod.ext hx (Prod.ext ey ez)

/-- The curve that runs once along the plane unit circle at distance `δ` from it while winding
`k` times around it: at the angle `θ` it is the point of the unit circle pushed by
`δ • (sin (kθ) • (cos θ, sin θ, 0) + cos (kθ) • (0, 0, 1))`. -/
noncomputable def windingCurve (k : ℤ) (δ θ : ℝ) : ℝ × ℝ × ℝ :=
  ((1 + δ * Real.sin (k * θ)) * Real.cos θ, (1 + δ * Real.sin (k * θ)) * Real.sin θ,
    δ * Real.cos (k * θ))

/-- The winding curves are smooth. -/
theorem contDiff_windingCurve (k : ℤ) (δ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (windingCurve k δ) := by
  unfold windingCurve
  fun_prop

/-- The winding curves have period `2π`. -/
theorem periodic_windingCurve (k : ℤ) (δ : ℝ) :
    Function.Periodic (windingCurve k δ) (2 * Real.pi) := fun θ => by
  have h : (k : ℝ) * (θ + 2 * Real.pi) = k * θ + k * (2 * Real.pi) := by ring
  simp only [windingCurve, h, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
    Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- No point between a winding curve at distance `0 < δ ≤ 1` and the curve
`GaussLinking.parallelCurve k`, on the segment joining the points of the same angle, lies on the
plane unit circle. -/
theorem planeCircle_ne_combo (k : ℤ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (s θ : ℝ) :
    planeCircle s ≠ (1 - u) • windingCurve k δ θ + u • parallelCurve k θ := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  simp only [planeCircle, windingCurve, parallelCurve, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 h3
  have hDpos : 0 < √2 - Real.sin (k * θ) := sqrt_two_sub_sin_pos _
  have h20 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨hu0, hu1⟩ := hu
  -- the height of the point vanishes only where `cos (kθ) = 0`
  have hC : 0 < (1 - u) * δ + u / (√2 - Real.sin (k * θ)) := by
    rcases hu0.lt_or_eq with h | h
    · have := div_pos h hDpos
      have := mul_nonneg (sub_nonneg.2 hu1) hδ.le
      linarith
    · rw [← h]
      simpa using hδ
  have hck : Real.cos (k * θ) = 0 := by
    have : ((1 - u) * δ + u / (√2 - Real.sin (k * θ))) * Real.cos (k * θ) = 0 := by
      rw [show ((1 - u) * δ + u / (√2 - Real.sin (k * θ))) * Real.cos (k * θ) =
        (1 - u) * (δ * Real.cos (k * θ)) + u * (Real.cos (k * θ) / (√2 - Real.sin (k * θ))) by
          ring]
      exact h3.symm
    exact (mul_eq_zero.1 this).resolve_left hC.ne'
  -- the distance of the point from the axis
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (1 - u) * (1 + δ * Real.sin (k * θ)) +
      u / (√2 - Real.sin (k * θ)) := ⟨_, rfl⟩
  have hc : Real.cos s = B * Real.cos θ := by
    rw [h1, hB]
    ring
  have hs : Real.sin s = B * Real.sin θ := by
    rw [h2, hB]
    ring
  have hB1 : B ^ 2 = 1 := by
    have e1 := Real.sin_sq_add_cos_sq s
    have e2 := Real.sin_sq_add_cos_sq θ
    rw [hs, hc] at e1
    linear_combination e1 - B ^ 2 * e2
  have hsk := Real.sin_sq_add_cos_sq (k * θ)
  rw [hck] at hsk
  have hsk' : Real.sin (k * θ) = 1 ∨ Real.sin (k * θ) = -1 := by
    have : (Real.sin (k * θ) - 1) * (Real.sin (k * θ) + 1) = 0 := by linear_combination hsk
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hsk' with hk1 | hk1
  · -- on the outer side the distance is larger than `1`
    rw [hk1] at hB hDpos
    have hd : 2 * u ≤ u / (√2 - 1) := by
      rw [le_div_iff₀ hDpos]
      nlinarith
    have hB2 : 1 < B := by
      rw [hB]
      nlinarith
    nlinarith
  · -- on the inner side the distance is smaller than `1`
    rw [hk1] at hB hDpos
    have hd0 : 0 ≤ u / (√2 - -1) := div_nonneg hu0 hDpos.le
    have hd : u / (√2 - -1) ≤ u / 2 := by
      rw [div_le_div_iff₀ hDpos (by norm_num)]
      nlinarith
    have hB0 : 0 ≤ B := by
      rw [hB]
      nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hδ1)]
    have hB2 : B < 1 := by
      rw [hB]
      rcases le_or_gt u (1 / 2) with h | h
      · nlinarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hu1) hδ.le]
    nlinarith

/-- The Gauss linking integral of the plane unit circle and a curve winding `k` times around it
at a distance `0 < δ ≤ 1` is `4πk`. -/
theorem gaussLinking_planeCircle_windingCurve (k : ℤ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    gaussLinking (2 * Real.pi) planeCircle (windingCurve k δ) = 4 * Real.pi * k := by
  have h := gaussLinking_eq_of_disjoint_on_uIcc (c₁ := fun _ => planeCircle)
    (c₂ := fun u θ => (1 - u) • windingCurve k δ θ + u • parallelCurve k θ)
    (T := 2 * Real.pi) (u := 0) (u' := 1)
    (contDiff_planeCircle.comp contDiff_snd)
    (((contDiff_const.sub contDiff_fst).smul ((contDiff_windingCurve k δ).comp contDiff_snd)).add
      (contDiff_fst.smul ((contDiff_parallelCurve k).comp contDiff_snd)))
    (fun _ => periodic_planeCircle)
    (fun u θ => by rw [periodic_windingCurve k δ θ, periodic_parallelCurve k θ])
    (fun u hu s θ => planeCircle_ne_combo k hδ hδ1 (by rwa [uIcc_of_le zero_le_one] at hu) s θ)
  have e0 : (fun θ => (1 - (0 : ℝ)) • windingCurve k δ θ + (0 : ℝ) • parallelCurve k θ) =
      windingCurve k δ := by
    funext θ
    simp
  have e1 : (fun θ => (1 - (1 : ℝ)) • windingCurve k δ θ + (1 : ℝ) • parallelCurve k θ) =
      parallelCurve k := by
    funext θ
    simp
  have hh : gaussLinking (2 * Real.pi) planeCircle
      (fun t => (1 + Real.cos t, 0, Real.sin t)) = -(4 * Real.pi) := gaussLinking_hopf_eq
  rw [e0, e1, gaussLinking_planeCircle_parallelCurve, hh] at h
  rw [h]
  ring

/-- The normalised Gauss integral of the twisted ring with `k` turns and its push-off by a
distance `0 < ε ≤ 1/2` is `k`. -/
theorem pushOffLinking_twistedRing (k : ℤ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (twistedRing k).pushOffLinking 0 ε = k := by
  have hδ : 0 < 2 * ε := by linarith
  have hδ1 : 2 * ε ≤ 1 := by linarith
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have e1 : (twistedRing k).circle 0 = fun t =>
      (1 / 2 : ℝ) • quarterTurn (planeCircle (2 * Real.pi * t)) + ((1, 0, 1) : ℝ × ℝ × ℝ) := by
    funext t
    simp only [twistedRing_circle, quarterTurn, planeCircle, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  have e2 : (fun t => (twistedRing k).circle 0 t + ε • (twistedRing k).circleFrame 0 t) =
      fun t => (1 / 2 : ℝ) • quarterTurn (windingCurve k (2 * ε) (2 * Real.pi * t)) +
        ((1, 0, 1) : ℝ × ℝ × ℝ) := by
    funext t
    have harg : (k : ℝ) * (2 * Real.pi * t) = 2 * Real.pi * k * t := by ring
    simp only [twistedRing_circle, twistedRing_circleFrame, quarterTurn, windingCurve, harg,
      Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  have hne : ∀ s t, planeCircle s ≠ windingCurve k (2 * ε) t := fun s t => by
    have := planeCircle_ne_combo k hδ hδ1 (left_mem_Icc.2 zero_le_one) s t
    simpa using this
  have h3 := gaussLinking_comp_mul_left hπ.ne' (2 * Real.pi) (fun s => quarterTurn (planeCircle s))
    (fun s => quarterTurn (windingCurve k (2 * ε) s))
  rw [div_self hπ.ne'] at h3
  have key : gaussLinking 1 ((twistedRing k).circle 0)
      (fun t => (twistedRing k).circle 0 t + ε • (twistedRing k).circleFrame 0 t) =
      4 * Real.pi * k := by
    rw [e2, e1]
    calc gaussLinking 1
          (fun t => (1 / 2 : ℝ) • quarterTurn (planeCircle (2 * Real.pi * t)) +
            ((1, 0, 1) : ℝ × ℝ × ℝ))
          (fun t => (1 / 2 : ℝ) • quarterTurn (windingCurve k (2 * ε) (2 * Real.pi * t)) +
            ((1, 0, 1) : ℝ × ℝ × ℝ))
        = gaussLinking 1 (fun t => (1 / 2 : ℝ) • quarterTurn (planeCircle (2 * Real.pi * t)))
          (fun t => (1 / 2 : ℝ) • quarterTurn (windingCurve k (2 * ε) (2 * Real.pi * t))) :=
          gaussLinking_add_const 1 _ _ _
      _ = gaussLinking 1 (fun t => quarterTurn (planeCircle (2 * Real.pi * t)))
          (fun t => quarterTurn (windingCurve k (2 * ε) (2 * Real.pi * t))) :=
          gaussLinking_const_smul (by norm_num) 1 _ _
      _ = gaussLinking (2 * Real.pi) (fun s => quarterTurn (planeCircle s))
          (fun s => quarterTurn (windingCurve k (2 * ε) s)) := h3
      _ = gaussLinking (2 * Real.pi) planeCircle (windingCurve k (2 * ε)) :=
          gaussLinking_quarterTurn contDiff_planeCircle (contDiff_windingCurve k _)
            periodic_planeCircle (periodic_windingCurve k _) hne
      _ = 4 * Real.pi * k := gaussLinking_planeCircle_windingCurve k hδ hδ1
  unfold pushOffLinking
  rw [key]
  field_simp

/-- The self-linking number of the twisted ring with `k` turns is `k`. -/
theorem selfLinking_twistedRing (k : ℤ) : (twistedRing k).selfLinking 0 = k := by
  obtain ⟨ε, h1, h2⟩ := (((twistedRing k).eventually_pushOffLinking_eq 0).and
    (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  rw [← h1, pushOffLinking_twistedRing k h2.1 h2.2]

/-- Two twisted rings are isotopic with free ends only when their framings make the same number
of turns. -/
theorem freeEndIsotopic_twistedRing_iff (k k' : ℤ) :
    (twistedRing k).FreeEndIsotopic (twistedRing k') ↔ k = k' := by
  refine ⟨fun h => ?_, fun h => h ▸ FreeEndIsotopic.refl _⟩
  obtain ⟨τ, hτ⟩ := h.exists_perm_selfLinking_eq
  have key := hτ 0
  rw [Subsingleton.elim (τ 0) 0, selfLinking_twistedRing, selfLinking_twistedRing] at key
  exact_mod_cast key.symm

end FramedTangleB

/-! ### Framed links under changes of parameter and rescalings -/

namespace Knot.FramedLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- If the components and the fields of `L'` are those of `L` reparametrised by
orientation-preserving diffeomorphisms of the circles, then `L` and `L'` are isotopic framed
links: the changes of parameter are joined to the identity by convex combinations. -/
theorem isotopic_of_reparam {L L' : FramedLink F n} (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (h : ∀ i t, L'.toFun i t = L.toFun i (φ i t))
    (hf : ∀ i t, L'.framing i t = L.framing i (φ i t)) : L.IsotopicB L' := by
  have hψ : ∀ (u : ℝ) (i : Fin n), ContDiff ℝ ∞ fun t : ℝ => (1 - u) * t + u * φ i t :=
    fun u i => (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hφ i))
  have hψd : ∀ (u : ℝ) (i : Fin n) (t : ℝ), HasDerivAt (fun t : ℝ => (1 - u) * t + u * φ i t)
      ((1 - u) * 1 + u * deriv (φ i) t) t := fun u i t =>
    ((hasDerivAt_id t).const_mul _).add
      ((((hφ i).differentiable (by simp)).differentiableAt).hasDerivAt.const_mul _)
  have hψpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i : Fin n) (t : ℝ),
      0 < deriv (fun t : ℝ => (1 - u) * t + u * φ i t) t := by
    intro u hu i t
    rw [(hψd u i t).deriv]
    have hp := hpos i t
    rcases hu.2.lt_or_eq with h | h
    · have : 0 ≤ u * deriv (φ i) t := mul_nonneg hu.1 hp.le
      linarith
    · rw [h]
      linarith
  have hψper : ∀ (u : ℝ) (i : Fin n) (t : ℝ),
      (1 - u) * (t + 2 * Real.pi) + u * φ i (t + 2 * Real.pi) =
        (1 - u) * t + u * φ i t + 2 * Real.pi := by
    intro u i t
    rw [hper]
    ring
  have hc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * p.2 + p.1 * φ i p.2 := fun i =>
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul ((hφ i).comp contDiff_snd))
  refine isotopic_of_family L L' (fun u i t => L.toFun i ((1 - u) * t + u * φ i t))
    (fun u i t => L.framing i ((1 - u) * t + u * φ i t))
    (fun i => (L.toLink.contDiff i).comp (hc i)) (fun i => (L.contDiff_framing i).comp (hc i))
    (fun u hu i => (L.toLink.reparam _ (hψ u) (hψpos u hu) (hψper u)).periodic i)
    (fun u hu i t => (L.toLink.reparam _ (hψ u) (hψpos u hu) (hψper u)).deriv_ne_zero i t)
    (fun u hu i j s t e => (L.toLink.reparam _ (hψ u) (hψpos u hu) (hψper u)).injective e)
    (fun u _ i t => ?_) (fun u _ i t r => ?_) (fun i t => ?_) (fun i t => ?_) (fun i t => ?_)
    (fun i t => ?_)
  · show L.framing i ((1 - u) * (t + 2 * Real.pi) + u * φ i (t + 2 * Real.pi)) = _
    rw [hψper u i t, L.periodic_framing i]
  · have hd : HasDerivAt (L.toFun i) (deriv (L.toFun i) ((1 - u) * t + u * φ i t))
        ((1 - u) * t + u * φ i t) :=
      ((L.toLink.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
    have hcomp := (hd.scomp t (hψd u i t)).deriv
    rw [show (fun t => L.toFun i ((1 - u) * t + u * φ i t)) =
      L.toFun i ∘ fun t => (1 - u) * t + u * φ i t from rfl, hcomp, smul_smul]
    exact L.not_tangent i _ _
  · simp
  · simp
  · simp [h]
  · simp [hf]

/-- The image of a framed link in `ℝ × ℝ × ℝ` under a map `(x, y, z) ↦ (f x, y, g z)`, where `f`
and `g` are increasing diffeomorphisms of the line, with the field carried along by the
differential of the map, is isotopic to the framed link: the map is joined to the identity by
convex combinations. -/
theorem isotopic_of_rescale {L L' : FramedLink (ℝ × ℝ × ℝ) n} {f g : ℝ → ℝ}
    (hf : TangleB.IsIncrDiffeo f) (hg : TangleB.IsIncrDiffeo g)
    (h : ∀ i t, L'.toFun i t = (f (L.toFun i t).1, (L.toFun i t).2.1, g (L.toFun i t).2.2))
    (hν : ∀ i t, L'.framing i t = (deriv f (L.toFun i t).1 * (L.framing i t).1,
      (L.framing i t).2.1, deriv g (L.toFun i t).2.2 * (L.framing i t).2.2)) :
    L.IsotopicB L' := by
  have hf' := FramedTangleB.contDiff_deriv_of_isIncrDiffeo hf
  have hg' := FramedTangleB.contDiff_deriv_of_isIncrDiffeo hg
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ {d : ℝ}, 0 < d → 0 < 1 + u * (d - 1) := by
    intro u hu d hd
    have h2 := mul_nonneg hu.1 hd.le
    rcases hu.2.lt_or_eq with h | h
    · nlinarith
    · rw [h]
      linarith
  have hderiv : ∀ (u : ℝ) (i : Fin n) (t : ℝ), HasDerivAt
      (fun t => ((L.toFun i t).1 + u * (f (L.toFun i t).1 - (L.toFun i t).1), (L.toFun i t).2.1,
        (L.toFun i t).2.2 + u * (g (L.toFun i t).2.2 - (L.toFun i t).2.2)))
      ((1 + u * (deriv f (L.toFun i t).1 - 1)) * (deriv (L.toFun i) t).1,
        (deriv (L.toFun i) t).2.1,
        (1 + u * (deriv g (L.toFun i t).2.2 - 1)) * (deriv (L.toFun i) t).2.2) t := by
    intro u i t
    have hd : HasDerivAt (L.toFun i) (deriv (L.toFun i) t) t :=
      ((L.toLink.contDiff i).differentiable (by simp) t).hasDerivAt
    have hF : HasDerivAt (fun x => x + u * (f x - x)) (1 + u * (deriv f (L.toFun i t).1 - 1))
        (L.toFun i t).1 :=
      (hasDerivAt_id _).add (((hf.hasDerivAt _).sub (hasDerivAt_id _)).const_mul _)
    have hG : HasDerivAt (fun z => z + u * (g z - z)) (1 + u * (deriv g (L.toFun i t).2.2 - 1))
        (L.toFun i t).2.2 :=
      (hasDerivAt_id _).add (((hg.hasDerivAt _).sub (hasDerivAt_id _)).const_mul _)
    exact TangleB.hasDerivAt_scale hF hG hd
  refine isotopic_of_family L L'
    (fun u i t => ((L.toFun i t).1 + u * (f (L.toFun i t).1 - (L.toFun i t).1), (L.toFun i t).2.1,
      (L.toFun i t).2.2 + u * (g (L.toFun i t).2.2 - (L.toFun i t).2.2)))
    (fun u i t => ((1 + u * (deriv f (L.toFun i t).1 - 1)) * (L.framing i t).1,
      (L.framing i t).2.1, (1 + u * (deriv g (L.toFun i t).2.2 - 1)) * (L.framing i t).2.2))
    (fun i => ?_) (fun i => ?_) (fun u _ i t => ?_) (fun u hu i t e => ?_)
    (fun u hu i j s t e => ?_) (fun u _ i t => ?_) (fun u hu i t r e => ?_) (fun i t => ?_)
    (fun i t => ?_) (fun i t => ?_) (fun i t => ?_)
  · have hL : ContDiff ℝ ∞ fun p : ℝ × ℝ => L.toFun i p.2 :=
      (L.toLink.contDiff i).comp contDiff_snd
    exact (hL.fst.add (contDiff_fst.mul ((hf.contDiff.comp hL.fst).sub hL.fst))).prodMk
      (hL.snd.fst.prodMk
        (hL.snd.snd.add (contDiff_fst.mul ((hg.contDiff.comp hL.snd.snd).sub hL.snd.snd))))
  · have hL : ContDiff ℝ ∞ fun p : ℝ × ℝ => L.toFun i p.2 :=
      (L.toLink.contDiff i).comp contDiff_snd
    have hV : ContDiff ℝ ∞ fun p : ℝ × ℝ => L.framing i p.2 :=
      (L.contDiff_framing i).comp contDiff_snd
    exact ((contDiff_const.add (contDiff_fst.mul ((hf'.comp hL.fst).sub contDiff_const))).mul
        hV.fst).prodMk (hV.snd.fst.prodMk
      ((contDiff_const.add (contDiff_fst.mul ((hg'.comp hL.snd.snd).sub contDiff_const))).mul
        hV.snd.snd))
  · show (_, _, _) = (_, _, _)
    simp only [show L.toFun i (t + 2 * Real.pi) = L.toFun i t from L.toLink.periodic i t]
  · rw [(hderiv u i t).deriv] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    simp only [Prod.fst_zero, Prod.snd_zero] at e1 e2 e3
    refine L.toLink.deriv_ne_zero i t (Prod.ext ?_ (Prod.ext e2 ?_))
    · exact (mul_eq_zero.1 e1).resolve_left (hpos u hu (hf.deriv_pos _)).ne'
    · exact (mul_eq_zero.1 e3).resolve_left (hpos u hu (hg.deriv_pos _)).ne'
  · simp only [Prod.mk.injEq] at e
    obtain ⟨ex, ey, ez⟩ := e
    have ex' := (GaussLinking.strictMono_add_mul_sub hf.strictMono hu.1 hu.2).injective ex
    have ez' := (GaussLinking.strictMono_add_mul_sub hg.strictMono hu.1 hu.2).injective ez
    exact L.toLink.injective (Prod.ext ex' (Prod.ext ey ez'))
  · show (_, _, _) = (_, _, _)
    simp only [show L.toFun i (t + 2 * Real.pi) = L.toFun i t from L.toLink.periodic i t,
      L.periodic_framing i t]
  · rw [(hderiv u i t).deriv] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2 e3
    refine L.not_tangent i t r (Prod.ext ?_ (Prod.ext e2 ?_))
    · have hp := hpos u hu (hf.deriv_pos (L.toFun i t).1)
      have : (1 + u * (deriv f (L.toFun i t).1 - 1)) * (L.framing i t).1 =
          (1 + u * (deriv f (L.toFun i t).1 - 1)) * (r * (deriv (L.toFun i) t).1) := by
        rw [e1]
        ring
      exact mul_left_cancel₀ hp.ne' this
    · have hp := hpos u hu (hg.deriv_pos (L.toFun i t).2.2)
      have : (1 + u * (deriv g (L.toFun i t).2.2 - 1)) * (L.framing i t).2.2 =
          (1 + u * (deriv g (L.toFun i t).2.2 - 1)) * (r * (deriv (L.toFun i) t).2.2) := by
        rw [e3]
        ring
      exact mul_left_cancel₀ hp.ne' this
  · simp
  · simp
  · simp [h]
  · simp [hν]

end Knot.FramedLink

/-! ### The framed link of the closed components under isotopy of framed tangles -/

namespace FramedTangleB

variable {a c : ℕ}

/-- A change of parametrisation of a framed tangle changes the framed link of its closed
components by a relabelling of the components and an isotopy of framed links: the two framed
links are equivalent as framed oriented links with unnumbered components. -/
theorem IsReparam.equivalent_circleFramedLink {T T' : FramedTangleB a c} (h : T.IsReparam T') :
    T.circleFramedLink.Equivalent T'.circleFramedLink := by
  obtain ⟨σ, τ, φ, ψ, ⟨-, -, -, hcirc⟩, -, hframe⟩ := h
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Knot.FramedLink.equivalent_iff]
  refine ⟨τ.symm, Knot.FramedLink.isotopic_of_reparam
    (fun i t => 2 * Real.pi * ψ (τ.symm i) (t / (2 * Real.pi))) (fun i => ?_) (fun i t => ?_)
    (fun i t => ?_) (fun i t => ?_) (fun i t => ?_)⟩
  · exact contDiff_const.mul ((hcirc (τ.symm i)).1.1.comp (contDiff_id.div_const _))
  · have hd : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
      simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
    have hψ : HasDerivAt (ψ (τ.symm i)) (deriv (ψ (τ.symm i)) (t / (2 * Real.pi)))
        (t / (2 * Real.pi)) :=
      ((hcirc (τ.symm i)).1.1.differentiable (by simp)).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * ψ (τ.symm i) (t / (2 * Real.pi)))
        (2 * Real.pi * (deriv (ψ (τ.symm i)) (t / (2 * Real.pi)) * (1 / (2 * Real.pi)))) t :=
      (hψ.comp t hd).const_mul _
    rw [h1.deriv]
    have := (hcirc (τ.symm i)).1.2.1 (t / (2 * Real.pi))
    positivity
  · have h1 : (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 := by
      field_simp
    show 2 * Real.pi * ψ (τ.symm i) ((t + 2 * Real.pi) / (2 * Real.pi)) = _
    rw [h1, (hcirc (τ.symm i)).2.1]
    ring
  · show T'.circle i (t / (2 * Real.pi)) =
      T.circle (τ.symm i) (2 * Real.pi * ψ (τ.symm i) (t / (2 * Real.pi)) / (2 * Real.pi))
    have h1 := (hcirc (τ.symm i)).2.2 (t / (2 * Real.pi))
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    congr 1
    field_simp
  · show T'.circleFrame i (t / (2 * Real.pi)) =
      T.circleFrame (τ.symm i) (2 * Real.pi * ψ (τ.symm i) (t / (2 * Real.pi)) / (2 * Real.pi))
    have h1 := hframe (τ.symm i) (t / (2 * Real.pi))
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    congr 1
    field_simp

/-- The framed links of closed components of the members of a smooth family of framed tangles
form an isotopy of framed links. -/
theorem IsSmoothFamily.isotopic_circleFramedLink {F : ℝ → FramedTangleB a c}
    (hF : IsSmoothFamily F) : (F 0).circleFramedLink.IsotopicB (F 1).circleFramedLink := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, p.2 / (2 * Real.pi)) :=
    contDiff_fst.prodMk (contDiff_snd.div_const _)
  exact ⟨fun u => (F u).circleFramedLink, fun j => (hF.1.2.2.2 j).comp h,
    fun j => (hF.2.2 j).comp h, rfl, rfl⟩

/-- A rescaling of the box of a framed tangle, which carries the framing along by its
differential, changes the framed link of the closed components by an isotopy of framed links. -/
theorem IsRescaling.isotopic_circleFramedLink {T T' : FramedTangleB a c} (h : T.IsRescaling T') :
    T.circleFramedLink.IsotopicB T'.circleFramedLink := by
  obtain ⟨f, g, hV, -, hC⟩ := h
  exact Knot.FramedLink.isotopic_of_rescale hV.diffeo_fst hV.diffeo_snd
    (fun j t => hV.circle_eq j _) (fun j t => hC j _)

/-- Framed tangles that are isotopic with free ends have equivalent framed links of closed
components: the rescaling and the isotopy of the framed tangles restrict to isotopies of these
framed links, up to the numbering and the parametrisation of the components. -/
theorem FreeEndIsotopic.equivalent_circleFramedLink {T T' : FramedTangleB a c}
    (h : T.FreeEndIsotopic T') : T.circleFramedLink.Equivalent T'.circleFramedLink := by
  obtain ⟨T₁, hT₁, F, hF, h0, h1⟩ := h
  exact hT₁.isotopic_circleFramedLink.equivalent.trans (h0.equivalent_circleFramedLink.trans
    (hF.isotopic_circleFramedLink.equivalent.trans h1.equivalent_circleFramedLink))

/-- An isotopy of framed links all of whose stages lie in the open box of width `w` and height
`h` is a fixed-end isotopy between the framed tangles without arcs of its first and last
stage. -/
theorem fixedEndIsotopic_ofFramedLink_of_family {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (G : ℝ → Knot.FramedLink (ℝ × ℝ × ℝ) c)
    (hG : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).toFun j p.2)
    (hG' : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).framing j p.2)
    (hbox : ∀ u j t, (G u).toFun j t ∈ TangleB.openBox w h) :
    (ofFramedLink w h hw hh (G 0) (hbox 0)).FixedEndIsotopic
      (ofFramedLink w h hw hh (G 1) (hbox 1)) := by
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 2 * Real.pi * p.2) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  exact ⟨fun u => ofFramedLink w h hw hh (G u) (hbox u),
    ⟨⟨fun _ => rfl, fun _ => rfl, fun i => i.elim0, fun j => (hG j).comp h2⟩,
      fun i => i.elim0, fun j => (hG' j).comp h2⟩,
    fun _ i => i.elim0, IsReparam.refl _, IsReparam.refl _⟩

end FramedTangleB
