import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Corner

/-!
# A chart at a crossing

At a double point of the shadow of a link in general position there are coordinates `(y, w, x)`
in which one branch is the `x`-axis and the other the line `w = 3`, `x = 0`, with the vertical
direction along `w`. A thin slab in them meets the link in these two segments alone.

## Main definitions

* `Canon.Link.crossingLift`: the coordinates, at a given scale.

## Main results

* `Canon.Link.eventually_isCrossingChart`
-/

noncomputable section

open Set Filter Function Metric
open scoped ContDiff Topology

namespace Canon.Link

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The coordinates at the crossing of the visits `(a, t₀)` and `(b, u₀)`, at the scale `c`. -/
def crossingLift (M : Link) (a b : Fin M.numComponents) (t₀ u₀ c : ℝ) (q : E) : E :=
  !₂[M.curve a (t₀ + c * q 2) 0 + M.curve b (u₀ + c * q 0) 0 - M.curve b u₀ 0,
    M.curve a (t₀ + c * q 2) 1 + M.curve b (u₀ + c * q 0) 1 - M.curve b u₀ 1,
    M.curve a (t₀ + c * q 2) 2 + (M.curve b (u₀ + c * q 0) 2 - M.curve a t₀ 2) * (q 1 / 3)]

/-- The slab in which the coordinates at a crossing are used. -/
def crossingSlab : Set E := {q | |q 0| < 400 ∧ |q 1| < 50 ∧ |q 2| < 1}

/-- The coordinates at the scale `c` are good on the slab: an embedding that meets the link in the
two segments alone. -/
structure IsCrossingChart (M : Link) (a b : Fin M.numComponents) (t₀ u₀ c : ℝ) : Prop where
  pos : 0 < c
  small : 400 * c < 1 / 4
  injOn : InjOn (crossingLift M a b t₀ u₀ c) crossingSlab
  immersed : ∀ q ∈ crossingSlab, Injective (fderiv ℝ (crossingLift M a b t₀ u₀ c) q)
  height_ne : ∀ y, |y| < 400 → M.curve b (u₀ + c * y) 2 ≠ M.curve a t₀ 2
  shadow_inter : ∀ q ∈ crossingSlab, ∀ k t,
    M.shadow k t = (crossingLift M a b t₀ u₀ c q 0, crossingLift M a b t₀ u₀ c q 1) →
    (k = a ∧ q 0 = 0 ∧ ∃ m : ℤ, t = t₀ + c * q 2 + m) ∨
      (k = b ∧ q 2 = 0 ∧ ∃ m : ℤ, t = u₀ + c * q 0 + m)
  inter : ∀ q ∈ crossingSlab, ∀ k t, M.curve k t = crossingLift M a b t₀ u₀ c q →
    (k = a ∧ q 0 = 0 ∧ q 1 = 0 ∧ ∃ m : ℤ, t = t₀ + c * q 2 + m) ∨
      (k = b ∧ q 1 = 3 ∧ q 2 = 0 ∧ ∃ m : ℤ, t = u₀ + c * q 0 + m)

variable {M : Link} {a b : Fin M.numComponents} {t₀ u₀ c : ℝ}

lemma contDiff_crossingLift : ContDiff ℝ ∞ (crossingLift M a b t₀ u₀ c) := by
  have hx : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : E => M.curve a (t₀ + c * q 2) j := fun j =>
    (contDiff_euclidean.1 (M.smooth a) j).comp
      (contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))
  have hy : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : E => M.curve b (u₀ + c * q 0) j := fun j =>
    (contDiff_euclidean.1 (M.smooth b) j).comp
      (contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff))
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [crossingLift]
  · exact ((hx 0).add (hy 0)).sub contDiff_const
  · exact ((hx 1).add (hy 1)).sub contDiff_const
  · exact (hx 2).add (((hy 2).sub contDiff_const).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.div_const 3))

/-- The derivative of the coordinates. -/
lemma fderiv_crossingLift (q v : E) :
    fderiv ℝ (crossingLift M a b t₀ u₀ c) q v =
      (c * v 2) • deriv (M.curve a) (t₀ + c * q 2) +
        !₂[c * v 0 * deriv (M.curve b) (u₀ + c * q 0) 0,
          c * v 0 * deriv (M.curve b) (u₀ + c * q 0) 1,
          c * v 0 * deriv (M.curve b) (u₀ + c * q 0) 2 * (q 1 / 3) +
            (M.curve b (u₀ + c * q 0) 2 - M.curve a t₀ 2) * (v 1 / 3)] := by
  have hline : HasDerivAt (fun r : ℝ => q + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hd : HasDerivAt (fun r : ℝ => crossingLift M a b t₀ u₀ c (q + r • v))
      (fderiv ℝ (crossingLift M a b t₀ u₀ c) q v) 0 := by
    have hF : HasFDerivAt (crossingLift M a b t₀ u₀ c)
        (fderiv ℝ (crossingLift M a b t₀ u₀ c) q) (q + (0 : ℝ) • v) := by
      simpa using (contDiff_crossingLift.differentiable (by simp) q).hasFDerivAt
    exact hF.comp_hasDerivAt (f := fun r : ℝ => q + r • v) (0 : ℝ) hline
  have hk : ∀ (k : Fin M.numComponents) (s₀ x d : ℝ) (j : Fin 3),
      HasDerivAt (fun r : ℝ => M.curve k (s₀ + c * (x + r * d)) j)
        (c * d * deriv (M.curve k) (s₀ + c * x) j) 0 := fun k s₀ x d j => by
    have h1 : HasDerivAt (fun r : ℝ => s₀ + c * (x + r * d)) (c * d) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const d).const_add x).const_mul c |>.const_add s₀
    have h2 : HasDerivAt (fun s => M.curve k s j) (deriv (M.curve k) (s₀ + c * x) j)
        ((fun r : ℝ => s₀ + c * (x + r * d)) 0) := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt (s₀ + c * x)
          ((M.smooth k).differentiable (by simp) _).hasDerivAt
    have h3 := h2.comp (0 : ℝ) h1
    exact h3.congr_deriv (by ring)
  have hw : HasDerivAt (fun r : ℝ => (q 1 + r * v 1) / 3) (v 1 / 3) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (q 1)).div_const 3
  ext j
  have hj := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd)
  refine hj.unique ?_
  fin_cases j <;>
    simp only [Function.comp_def, crossingLift, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] <;> simp
  · exact (hk a t₀ (q 2) (v 2) 0).add (hk b u₀ (q 0) (v 0) 0)
  · exact (hk a t₀ (q 2) (v 2) 1).add (hk b u₀ (q 0) (v 0) 1)
  · have h := (hk a t₀ (q 2) (v 2) 2).add (((hk b u₀ (q 0) (v 0) 2).sub_const
      (M.curve a t₀ 2)).mul hw)
    exact h.congr_deriv (by simp)

/-- The coordinates are good at every small enough scale. -/
theorem eventually_isCrossingChart (hM : M.IsGeneric) (hne : ¬SameParam (a, t₀) (b, u₀))
    (hs : M.shadow a t₀ = M.shadow b u₀) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), IsCrossingChart M a b t₀ u₀ c := by
  have hht : ∀ᶠ y in 𝓝 (0 : ℝ), M.curve b (u₀ + y) 2 ≠ M.curve a t₀ 2 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((M.smooth b).continuous.comp
        (continuous_const.add continuous_id))).continuousAt.eventually_ne
      fun h => hne (M.eq_imp a b t₀ u₀ (by
        ext j
        fin_cases j
        exacts [congrArg Prod.fst hs, congrArg Prod.snd hs, by simpa using h.symm]))
  obtain ⟨δ, hδ, hδh⟩ := Metric.eventually_nhds_iff.1 hht
  obtain ⟨ε, ⟨⟨hinj, hdet, haxes⟩, hεδ⟩, hε : 0 < ε⟩ :=
    (((hM.eventually_crossingChart (p := (a, t₀)) (q := (b, u₀)) hne hs).and
      (Ioo_mem_nhdsGT hδ)).and self_mem_nhdsWithin).exists
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min ε (1 / 4) / 400 by positivity)] with c hc
  have hc0 : 0 < c := hc.1
  have hlt : 400 * c < min ε (1 / 4) := by linarith [hc.2]
  have hpar : ∀ {y : ℝ}, |y| < 400 → |c * y| < ε := fun {y} hy => by
    rw [abs_mul, abs_of_pos hc0]
    nlinarith [min_le_left ε (1 / 4)]
  have hq : ∀ q ∈ crossingSlab, (c * q 2, c * q 0) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε :=
    fun q ⟨h0, _, h2⟩ => ⟨abs_le.1 (hpar (h2.trans (by norm_num : (1 : ℝ) < 400))).le,
      abs_le.1 (hpar h0).le⟩
  have hchart : ∀ q : E, (crossingLift M a b t₀ u₀ c q 0, crossingLift M a b t₀ u₀ c q 1) =
      M.crossingChart (a, t₀) (b, u₀) (c * q 2, c * q 0) := fun q => by
    simp [crossingLift, crossingChart, shadow]
  have hheight : ∀ y, |y| < 400 → M.curve b (u₀ + c * y) 2 ≠ M.curve a t₀ 2 := fun y hy =>
    hδh (y := c * y) (by simpa using (hpar hy).trans hεδ.2)
  have hsi : ∀ q ∈ crossingSlab, ∀ k t,
      M.shadow k t = (crossingLift M a b t₀ u₀ c q 0, crossingLift M a b t₀ u₀ c q 1) →
      (k = a ∧ q 0 = 0 ∧ ∃ m : ℤ, t = t₀ + c * q 2 + m) ∨
        (k = b ∧ q 2 = 0 ∧ ∃ m : ℤ, t = u₀ + c * q 0 + m) := fun q hqs k t e' => by
    rcases haxes _ (hq q hqs) (k, t) (e'.trans (hchart q)) with
      ⟨h0, hk, m, hm⟩ | ⟨h2, hk, m, hm⟩
    · exact Or.inl ⟨hk, (mul_eq_zero.1 h0).resolve_left hc0.ne', -m, by push_cast; linarith⟩
    · exact Or.inr ⟨hk, (mul_eq_zero.1 h2).resolve_left hc0.ne', -m, by push_cast; linarith⟩
  refine ⟨hc0, hlt.trans_le (min_le_right _ _), fun q hqs q' hqs' e' => ?_, fun q hqs => ?_,
    hheight, hsi, fun q hqs k t e' => ?_⟩
  · have h := hinj (hq q hqs) (hq q' hqs') (by rw [← hchart, ← hchart, e'])
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, hc0.ne', or_false] at h
    have h2 := congrArg (fun p : E => p 2) e'
    simp [crossingLift, h.1, h.2, sub_eq_zero, hheight (q' 0) hqs'.1] at h2
    ext j
    fin_cases j
    exacts [h.2, h2, h.1]
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [fderiv_crossingLift] at hv
    have e0 := congrArg (fun p : E => p 0) hv
    have e1 := congrArg (fun p : E => p 1) hv
    have e2 := congrArg (fun p : E => p 2) hv
    simp at e0 e1 e2
    have hdt := hdet _ (hq q hqs)
    simp only [deriv_shadow, planeCross] at hdt
    have hv2 : v 2 = 0 := by
      have := (mul_eq_zero.1 (show (c * v 2) * _ = 0 by
        linear_combination (deriv (M.curve b) (u₀ + c * q 0) 1) * e0 -
          (deriv (M.curve b) (u₀ + c * q 0) 0) * e1)).resolve_right hdt
      simpa [hc0.ne'] using this
    have hv0 : v 0 = 0 := by
      have := (mul_eq_zero.1 (show (c * v 0) * _ = 0 by
        linear_combination (deriv (M.curve a) (t₀ + c * q 2) 0) * e1 -
          (deriv (M.curve a) (t₀ + c * q 2) 1) * e0)).resolve_right hdt
      simpa [hc0.ne'] using this
    simp [hv2, hv0, sub_eq_zero, hheight (q 0) hqs.1] at e2
    ext j
    fin_cases j <;> simp [hv2, hv0, e2]
  · have h2 := congrArg (fun p : E => p 2) e'
    rcases hsi q hqs k t (by rw [shadow, e']) with ⟨rfl, h0, m, rfl⟩ | ⟨rfl, h0, m, rfl⟩
    · rw [M.curve_add_int] at h2
      simp [crossingLift, h0] at h2
      exact Or.inl ⟨rfl, h0, h2.resolve_left (by simpa [sub_eq_zero] using hheight 0 (by norm_num)),
        m, rfl⟩
    · rw [M.curve_add_int] at h2
      simp [crossingLift, h0] at h2
      have hw : (M.curve k (u₀ + c * q 0) 2 - M.curve a t₀ 2) * (q 1 / 3 - 1) = 0 := by
        linear_combination -h2
      refine Or.inr ⟨rfl, ?_, h0, m, rfl⟩
      have := (mul_eq_zero.1 hw).resolve_left (sub_ne_zero.2 (hheight (q 0) hqs.1))
      linarith

end Canon.Link
