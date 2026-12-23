/-
A round circle put into a framed tangle, and the twist of a framed tangle along its disc.
-/
import Canon.Lemmas.StatementNotions.BlowDown.Exchange

/-!
# The two tangles of a blow down

From a framed tangle off the shell of a cylinder come the tangle with the round circle of the
cylinder added and the image under the twist.  Both constructions commute with stacking when the
cylinder lies in one of the two factors.

## Main definitions and results

* `StatementNotions.BlowDown.withRing`, `StatementNotions.BlowDown.exists_twisted`.
-/

open Set Filter Topology
open scoped ContDiff Manifold
open FiniteTypeFoundations

noncomputable section

namespace StatementNotions.BlowDown

variable {a k : ℕ} {D : FramedTangleB a k} {ε : ℤ} {x₀ r z₀ h : ℝ}

/-- The circle lies in the box. -/
theorem ringPoint_mem_openBox {T : TangleB a k} (hfit : RingFits T x₀ r z₀ h) (t : ℝ) :
    ringPoint x₀ r z₀ t ∈ TangleB.openBox T.width T.height := by
  obtain ⟨hr, hh, h1, h2, h3, h4, h5⟩ := hfit
  have hc := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * t))
  have hs := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * t))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ringPoint] <;> nlinarith

/-- The circle lies in the shell. -/
theorem ringPoint_mem_ringZone (hh : 0 < h) (t : ℝ) :
    ringPoint x₀ r z₀ t ∈ ringZone x₀ r z₀ h := by
  have e : (x₀ + r * Real.cos (2 * Real.pi * t) - x₀) ^ 2 + (r * Real.sin (2 * Real.pi * t)) ^ 2 =
      r ^ 2 := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [ringPoint, e, sub_self, abs_zero] <;> nlinarith

/-- The wall lies in the shell. -/
theorem notMem_wall (hh : 0 < h) {p : ℝ × ℝ × ℝ}
    (hp : p ∉ ringZone x₀ r z₀ h) : p ∉ ringWall x₀ r z₀ h := fun hw => by
  obtain ⟨h1, h2⟩ := hw
  exact hp ⟨by nlinarith, by nlinarith, by linarith⟩

theorem ringPoint_add_one (t : ℝ) : ringPoint x₀ r z₀ (t + 1) = ringPoint x₀ r z₀ t := by
  simp [ringPoint, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem ringField_add_one (ε : ℤ) (d t : ℝ) : ringField r d ε (t + 1) = ringField r d ε t := by
  have e : (ε : ℝ) * (2 * Real.pi * (t + 1)) = ε * (2 * Real.pi * t) + ε * (2 * Real.pi) := by
    ring
  simp [ringField, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

/-- The circle is smooth. -/
theorem contDiff_ringPoint_right : ContDiff ℝ ∞ (ringPoint x₀ r z₀) := by
  unfold ringPoint
  fun_prop

/-- The framing of the circle is smooth. -/
theorem contDiff_ringField_right (d : ℝ) : ContDiff ℝ ∞ (ringField r d ε) := by
  unfold ringField
  fun_prop

/-- The new circle and the old ones are disjoint and simple. -/
theorem circle_injective_cons (hr : 0 < r) (hh : 0 < h)
    (hfree : ∀ p ∈ D.carrier, p ∉ ringZone x₀ r z₀ h) :
    ∀ i i', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
      (Fin.cons (ringPoint x₀ r z₀) D.circle : Fin (k + 1) → ℝ → ℝ × ℝ × ℝ) i t =
        (Fin.cons (ringPoint x₀ r z₀) D.circle : Fin (k + 1) → ℝ → ℝ × ℝ × ℝ) i' t' →
      i = i' ∧ t = t' := fun i i' t ht t' ht' e => by
  induction i using Fin.cases <;> induction i' using Fin.cases <;>
    simp only [Fin.cons_zero, Fin.cons_succ] at e
  · refine ⟨rfl, ?_⟩
    simp only [ringPoint, Prod.mk.injEq, add_right_inj, and_true,
      mul_right_inj' hr.ne'] at e
    have h2 := Real.Angle.cos_sin_inj e.1 e.2
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h2
    obtain ⟨m, hm⟩ := h2
    have hm' : t - t' = m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have : m = 0 := by
      have h1 : (m : ℝ) < 1 := by linarith [ht.2, ht'.1]
      have h0 : (-1 : ℝ) < m := by linarith [ht.1, ht'.2]
      have h1' : m < 1 := by exact_mod_cast h1
      have h0' : -1 < m := by exact_mod_cast h0
      omega
    subst this
    simpa [sub_eq_zero] using hm'
  · exact absurd (e ▸ ringPoint_mem_ringZone hh t)
      (hfree _ (D.toTangleB.circle_mem_carrier _ t'))
  · exact absurd (e.symm ▸ ringPoint_mem_ringZone hh t')
      (hfree _ (D.toTangleB.circle_mem_carrier _ t))
  · exact (D.circle_injective _ _ t ht t' ht' e).imp (congrArg Fin.succ) id

/-- The framed tangle with the round circle put in as its first circle. -/
def withRing (D : FramedTangleB a k) (ε : ℤ) (hfit : RingFits D.toTangleB x₀ r z₀ h)
    (hfree : ∀ p ∈ D.carrier, p ∉ ringZone x₀ r z₀ h) : FramedTangleB a (k + 1) where
  width := D.width
  height := D.height
  width_pos := D.width_pos
  height_pos := D.height_pos
  arc := D.arc
  circle := Fin.cons (ringPoint x₀ r z₀) D.circle
  arc_contDiff := D.arc_contDiff
  circle_contDiff i := by
    induction i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact contDiff_ringPoint_right
    · exact D.circle_contDiff _
  circle_periodic i := by
    induction i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact ringPoint_add_one
    · exact D.circle_periodic _
  arc_deriv_ne_zero := D.arc_deriv_ne_zero
  circle_deriv_ne_zero i := by
    induction i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact deriv_ringPoint_ne_zero hfit.radius_pos.ne'
    · exact D.circle_deriv_ne_zero _
  arc_injective := D.arc_injective
  circle_injective := circle_injective_cons hfit.radius_pos hfit.half_pos hfree
  arc_ne_circle i l t ht t' e := by
    induction l using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] at e
    · exact hfree _ (D.toTangleB.arc_mem_carrier i ht)
        (e ▸ ringPoint_mem_ringZone hfit.half_pos t')
    · exact D.arc_ne_circle i _ t ht t' e
  arc_mem_openBox := D.arc_mem_openBox
  circle_mem_openBox i := by
    induction i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact ringPoint_mem_openBox hfit
    · exact D.circle_mem_openBox _
  arc_zero_mem := D.arc_zero_mem
  arc_one_mem := D.arc_one_mem
  arcFrame := D.arcFrame
  circleFrame := Fin.cons (ringField r (6 * h) ε) D.circleFrame
  arcFrame_not_tangent := D.arcFrame_not_tangent
  arcFrame_zero := D.arcFrame_zero
  arcFrame_one := D.arcFrame_one
  arcFrame_contDiff := D.arcFrame_contDiff
  circleFrame_not_tangent i := by
    induction i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact fun t c => ringField_ne_smul
        hfit.radius_pos.ne' (mul_ne_zero (by norm_num) hfit.half_pos.ne') ε t c
    · exact D.circleFrame_not_tangent _
  circleFrame_periodic i := by
    induction i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact ringField_add_one ε _
    · exact D.circleFrame_periodic _
  circleFrame_contDiff i := by
    induction i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact contDiff_ringField_right _
    · exact D.circleFrame_contDiff _

/-- The oriented curves of the tangle with the circle. -/
theorem orientedCarrier_withRing (hfit : RingFits D.toTangleB x₀ r z₀ h)
    (hfree : ∀ p ∈ D.carrier, p ∉ ringZone x₀ r z₀ h) :
    (withRing D ε hfit hfree).toTangleB.orientedCarrier =
      D.toTangleB.orientedCarrier ∪ ringRays x₀ r z₀ 1 := by
  have hiff : ∀ q, (∃ t c : ℝ, 0 < c ∧
      q = (ringPoint x₀ r z₀ t, c • deriv (ringPoint x₀ r z₀) t)) ↔ q ∈ ringRays x₀ r z₀ 1 :=
    fun q => by
      simpa [TangleB.negParam] using
        mem_ringRays_iff (z₀ := z₀) hfit.radius_pos false (s := 1) rfl q
  ext q
  constructor
  · rintro (hq | ⟨l, t, c, hc, rfl⟩)
    · exact Or.inl (Or.inl hq)
    · induction l using Fin.cases
      · exact Or.inr ((hiff _).1 ⟨t, c, hc, rfl⟩)
      · exact Or.inl (Or.inr ⟨_, t, c, hc, rfl⟩)
  · rintro ((hq | ⟨l, t, c, hc, rfl⟩) | hq)
    · exact Or.inl hq
    · exact Or.inr ⟨l.succ, t, c, hc, rfl⟩
    · obtain ⟨t, c, hc, rfl⟩ := (hiff q).2 hq
      exact Or.inr ⟨0, t, c, hc, rfl⟩

/-- The framing of the tangle with the circle. -/
theorem framing_withRing (hfit : RingFits D.toTangleB x₀ r z₀ h)
    (hfree : ∀ p ∈ D.carrier, p ∉ ringZone x₀ r z₀ h) :
    (withRing D ε hfit hfree).framing = D.framing ∪ ringFrames x₀ r z₀ (6 * h) ε := by
  ext q
  constructor
  · rintro (hq | ⟨l, t, rfl⟩)
    · exact Or.inl (Or.inl hq)
    · induction l using Fin.cases
      · exact Or.inr ⟨t, rfl⟩
      · exact Or.inl (Or.inr ⟨_, t, rfl⟩)
  · rintro ((hq | ⟨l, t, rfl⟩) | ⟨t, rfl⟩)
    · exact Or.inl hq
    · exact Or.inr ⟨l.succ, t, rfl⟩
    · exact Or.inr ⟨0, t, rfl⟩

/-- An image of the tangle is an image of the tangle with the circle, the circle dropped. -/
theorem isImageUnder_dropCircle_withRing {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {D' : FramedTangleB a k}
    (hfit : RingFits D.toTangleB x₀ r z₀ h) (hfree : ∀ p ∈ D.carrier, p ∉ ringZone x₀ r z₀ h)
    (h' : IsImageUnder f D D') : IsImageUnder f (dropCircle (withRing D ε hfit hfree) 0) D' :=
  ⟨h'.size_eq, h'.arc, fun l t => by
    simpa [dropCircle, withRing] using h'.circle l t⟩

/-- A map smooth near a compact set agrees near it with a smooth map. -/
theorem exists_contDiff_eventuallyEq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {K : Set X}
    (hK : IsCompact K) (hf : ∀ᶠ x in 𝓝ˢ K, ContDiffAt ℝ ∞ f x) :
    ∃ g : X → Y, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝ˢ K] f := by
  have : ProperSpace X := FiniteDimensional.proper_real X
  obtain ⟨V, hV, hKV, hfV⟩ := eventually_nhdsSet_iff_exists.1 hf
  obtain ⟨K', hK', hKK', hK'V⟩ := exists_compact_between hK hV hKV
  obtain ⟨K'', hK'', hKK'', hK''V⟩ := exists_compact_between hK' hV hK'V
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, X) (n := (⊤ : ℕ∞))
    (isOpen_interior (s := K'')).isClosed_compl hK'.isClosed
    (disjoint_left.2 fun x hx hx' => hx (hKK'' hx'))
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases hx : x ∈ K''
    · exact (χ.contMDiff.contDiff.contDiffAt).smul (hfV x (hK''V hx))
    · refine (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq ?_
      filter_upwards [hK''.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [show χ y = 0 from h0 fun h => hy (interior_subset h), zero_smul]
  · refine eventually_nhdsSet_iff_exists.2 ⟨interior K', isOpen_interior, hKK', fun x hx => ?_⟩
    show χ x • f x = f x
    rw [show χ x = 1 from h1 (interior_subset hx), one_smul]

/-- **The image of a tangle off the shell under the twist.** -/
theorem exists_twisted (hfit : RingFits D.toTangleB x₀ r z₀ h)
    (hfree : ∀ p ∈ D.carrier, p ∉ ringZone x₀ r z₀ h) (n : ℤ) :
    ∃ D' : FramedTangleB a k, IsImageUnder (ringTwist x₀ r z₀ h n) D D' := by
  obtain ⟨hr, hh, h1, h2, h3, h4, h5⟩ := hfit
  set f := ringTwist x₀ r z₀ h n
  obtain ⟨g, hg, he⟩ := exists_contDiff_eventuallyEq (f := f)
    (TangleB.isCompact_carrier D.toTangleB) (eventually_nhdsSet_iff_forall.2 fun p hp => by
      have hW : IsClosed (ringWall x₀ r z₀ h) :=
        (isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_le (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => |q.2.2 - z₀|)
            continuous_const)
      filter_upwards [hW.isOpen_compl.mem_nhds (notMem_wall hh (hfree p hp))] with q hq
      exact contDiffAt_ringTwist hh n hq)
  have hv : ∀ p ∈ D.carrier, g p = f p := he.self_of_nhdsSet
  have hev : ∀ p ∈ D.carrier, g =ᶠ[𝓝 p] f := fun p hp => eventually_nhdsSet_iff_forall.1 he p hp
  have hd : ∀ p ∈ D.carrier, fderiv ℝ g p = fderiv ℝ f p := fun p hp => (hev p hp).fderiv_eq
  have hinj : ∀ q ∈ D.toTangleB.orientedCarrier,
      Function.Injective (fderiv ℝ g q.1) ∧ q.2 ≠ 0 := by
    rintro _ (⟨i, t, ht, c, hc, rfl⟩ | ⟨l, t, c, hc, rfl⟩)
    · refine ⟨?_, smul_ne_zero hc.ne' (D.arc_deriv_ne_zero i t ht)⟩
      rw [hd _ (D.toTangleB.arc_mem_carrier i ht)]
      exact injective_fderiv_ringTwist hh n
        (notMem_wall hh (hfree _ (D.toTangleB.arc_mem_carrier i ht)))
    · refine ⟨?_, smul_ne_zero hc.ne' (D.circle_deriv_ne_zero l t)⟩
      rw [hd _ (D.toTangleB.circle_mem_carrier l t)]
      exact injective_fderiv_ringTwist hh n
        (notMem_wall hh (hfree _ (D.toTangleB.circle_mem_carrier l t)))
  have hface : ∀ p ∈ D.carrier, p ∈ TangleB.endLines D.width D.height → g =ᶠ[𝓝 p] id :=
    fun p hp hpe => (hev p hp).trans
      (ringTwist_eventuallyEq_id hh n (by
        obtain ⟨-, -, -, hz⟩ := hpe
        rcases hz with hz | hz <;> rw [hz]
        · exact lt_abs.2 (Or.inr (by linarith))
        · exact lt_abs.2 (Or.inl (by linarith))))
  have hI : ∀ i, D.arc i 0 ∈ D.carrier ∧ D.arc i 1 ∈ D.carrier := fun i =>
    ⟨D.toTangleB.arc_mem_carrier i ⟨le_rfl, zero_le_one⟩,
      D.toTangleB.arc_mem_carrier i ⟨zero_le_one, le_rfl⟩⟩
  have hc : D.IsCarriedBy g fun q => fderiv ℝ g q.1 q.2 := by
    refine ⟨⟨hg, fun p hp q hq e => ?_, fun q hq e => ?_, fun p hp hb => ?_, fun i => ?_,
      fun i => ?_⟩, ?_, fun p ν v hν hvel c e => ?_, fun i => ?_, fun i => ?_⟩
    · rw [hv p hp, hv q hq] at e
      simp only [f] at e
      rw [← ringTwist_ringTwist_neg x₀ r z₀ h n p, e, ringTwist_ringTwist_neg]
    · exact (hinj q hq).2 ((hinj q hq).1 (e.trans (map_zero _).symm))
    · rw [hv p hp]
      exact ringTwist_mem_openBox hr (by linarith) (by linarith) (by linarith) n hb
    · exact (hface _ (hI i).1 (D.arc_zero_mem i)).self_of_nhds
    · exact (hface _ (hI i).2 (D.arc_one_mem i)).self_of_nhds
    · exact ((hg.fderiv_right (m := ∞) le_rfl).comp contDiff_fst).clm_apply contDiff_snd
    · exact D.ne_smul_of_mem_framing hν hvel c ((hinj _ hvel).1 (e.trans (map_smul _ _ _).symm))
    · simp [(hface _ (hI i).1 (D.arc_zero_mem i)).fderiv_eq]
    · simp [(hface _ (hI i).2 (D.arc_one_mem i)).fderiv_eq]
  exact ⟨hc.image, ⟨rfl, rfl⟩,
    fun i t ht => ⟨hv _ (D.toTangleB.arc_mem_carrier i ht),
      DFunLike.congr_fun (hd _ (D.toTangleB.arc_mem_carrier i ht)) _⟩,
    fun l t => ⟨hv _ (D.toTangleB.circle_mem_carrier l t),
      DFunLike.congr_fun (hd _ (D.toTangleB.circle_mem_carrier l t)) _⟩⟩

end StatementNotions.BlowDown

end
