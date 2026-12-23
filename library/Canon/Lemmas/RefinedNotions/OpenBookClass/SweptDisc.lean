/-
Discs that the strips of a page sweep in half a turn of the pages.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Band
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook

/-!
# Discs swept by strips

An arc across a strip of a page sweeps an embedded disc in half a turn of the pages.  Its boundary
is the circle of the arc in the band of the strip.

## Main results

* `RefinedNotions.OpenBookClass.exists_sweptDisc`: a square with two collapsed sides is a disc.
* `RefinedNotions.OpenBookClass.exists_turnDisc`: the disc of an arc across a strip.
-/

open Set Function Topology Metric FurtherProofs.ContactClass FarFloer.Contact
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- **Discs swept by arcs.**  A square whose left and right sides are collapsed is a disc. -/
theorem exists_sweptDisc {M : Type*} [TopologicalSpace M] [T2Space M] {f : ℝ × ℝ → M}
    (hf : ContinuousOn f (Icc 0 π ×ˢ Icc 0 π))
    (hend : ∀ s ∈ Icc 0 π, ∀ t, Real.sin s = 0 → f (s, t) = f (s, 0))
    (hinj : ∀ p ∈ Icc 0 π ×ˢ Icc 0 π, ∀ q ∈ Icc 0 π ×ˢ Icc 0 π, f p = f q →
      p.1 = q.1 ∧ (Real.sin p.1 = 0 ∨ p.2 = q.2)) :
    ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F = f '' (Icc 0 π ×ˢ Icc 0 π) ∧
      ∀ (z : closedBall (0 : ℂ) 1), ∀ p ∈ Icc 0 π ×ˢ Icc 0 π,
        (z : ℂ) = ⟨Real.cos p.1, Real.sin p.1 * Real.cos p.2⟩ → F z = f p := by
  let q : ↥(Icc 0 π ×ˢ Icc 0 π) → closedBall (0 : ℂ) 1 := fun p =>
    ⟨⟨Real.cos p.1.1, Real.sin p.1.1 * Real.cos p.1.2⟩, by
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply]
      nlinarith [Real.sin_sq_add_cos_sq p.1.1, Real.sin_sq_add_cos_sq p.1.2,
        sq_nonneg (Real.sin p.1.1 * Real.sin p.1.2)]⟩
  let F : closedBall (0 : ℂ) 1 → M := fun z =>
    f (Real.arccos (z : ℂ).re, Real.arccos ((z : ℂ).im / Real.sin (Real.arccos (z : ℂ).re)))
  have hF : ∀ p, F (q p) = f p := fun ⟨p, hp⟩ => by
    show f (Real.arccos (Real.cos p.1), Real.arccos (Real.sin p.1 * Real.cos p.2 /
      Real.sin (Real.arccos (Real.cos p.1)))) = f p
    rw [Real.arccos_cos hp.1.1 hp.1.2]
    by_cases h0 : Real.sin p.1 = 0
    · exact (hend _ hp.1 _ h0).trans (hend _ hp.1 _ h0).symm
    · rw [mul_div_cancel_left₀ _ h0, Real.arccos_cos hp.2.1 hp.2.2]
  have hq : Continuous q := by
    refine Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun p : ↥(Icc 0 π ×ˢ Icc 0 π) =>
        (Real.cos p.1.1, Real.sin p.1.1 * Real.cos p.1.2)) ?_) _
    fun_prop
  have hqs : Surjective q := fun ⟨z, hz⟩ => by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply] at hz
    have h1 : |z.re| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [mul_self_nonneg z.im])
    have h2 : |z.im| ≤ √(1 - z.re ^ 2) := Real.abs_le_sqrt (by nlinarith)
    refine ⟨⟨(Real.arccos z.re, Real.arccos (z.im / √(1 - z.re ^ 2))), ⟨Real.arccos_nonneg _,
      Real.arccos_le_pi _⟩, Real.arccos_nonneg _, Real.arccos_le_pi _⟩, Subtype.ext ?_⟩
    have h3 : |z.im / √(1 - z.re ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_one_of_le₀ h2 (Real.sqrt_nonneg _)
    refine Complex.ext (Real.cos_arccos (abs_le.1 h1).1 (abs_le.1 h1).2) ?_
    show Real.sin (Real.arccos z.re) * Real.cos (Real.arccos (z.im / √(1 - z.re ^ 2))) = z.im
    rw [Real.sin_arccos, Real.cos_arccos (abs_le.1 h3).1 (abs_le.1 h3).2]
    by_cases h0 : √(1 - z.re ^ 2) = 0
    · rw [h0, zero_mul]
      rw [h0] at h2
      exact (abs_nonpos_iff.1 h2).symm
    · exact mul_div_cancel₀ _ h0
  have : CompactSpace ↥(Icc 0 π ×ˢ Icc 0 π) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hFc : Continuous F := (hq.isClosedMap.isQuotientMap hq hqs).continuous_iff.2
    ((continuousOn_iff_continuous_domRestrict.1 hf).congr fun p => (hF p).symm)
  refine ⟨F, (hFc.isClosedEmbedding fun z z' h => ?_).isEmbedding, ?_, fun z p hp hz => ?_⟩
  · obtain ⟨p, rfl⟩ := hqs z
    obtain ⟨p', rfl⟩ := hqs z'
    rw [hF, hF] at h
    obtain ⟨h1, h2⟩ := hinj _ p.2 _ p'.2 h
    refine Subtype.ext (Complex.ext (congrArg Real.cos h1) ?_)
    show Real.sin p.1.1 * Real.cos p.1.2 = Real.sin p'.1.1 * Real.cos p'.1.2
    rcases h2 with h2 | h2
    · rw [← h1, h2, zero_mul, zero_mul]
    · rw [h1, h2]
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨p, rfl⟩ := hqs z
      exact ⟨p, p.2, (hF p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨q ⟨p, hp⟩, hF _⟩
  · obtain rfl : q ⟨p, hp⟩ = z := Subtype.ext hz.symm
    exact hF _

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {κ : Type*} {δ : ℝ}
  {F : κ → ℝ × ℝ → M}

/-- **The disc of an arc across a strip.**  Half a turn of the pages sweeps an embedded disc,
bounded by the circle of the arc in the band of the strip. -/
theorem exists_turnDisc (h : IsTurnedBook o T ρ H) (hF : IsStripSystem ρ T δ F) (i : κ) {g : ℝ → ℝ}
    (hg : Continuous g) (hgc : ∀ s t, Real.cos s = Real.cos t → g s = g t) :
    ∃ D : closedBall (0 : ℂ) 1 → M, IsEmbedding D ∧
      range D = (fun p : ℝ × ℝ => H (-p.2) (F i (p.1 / π, stripHeight (g p.1)))) ''
        (Icc 0 π ×ˢ Icc 0 π) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (t : ℝ), (z : ℂ) = Circle.exp t →
        D z = turnBand (F i) (H (-π)) (t, g t) := by
  have hp₀ := Real.pi_pos
  let x : ℝ → M := fun s => F i (s / π, stripHeight (g s))
  have hbox : ∀ s ∈ Icc 0 π, (s / π, stripHeight (g s)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun s hs => ⟨⟨div_nonneg hs.1 hp₀.le, div_le_one_of_le₀ hs.2 hp₀.le⟩,
      abs_le.1 (abs_stripHeight_lt _).le⟩
  have hend : ∀ s ∈ Icc 0 π, Real.sin s = 0 → x s ∈ L.carrier := fun s hs h0 => by
    have hcore : ∀ j t, T j (t, ((0 : ℝ) : ℂ)) ∈ L.carrier := fun j t =>
      mem_iUnion.2 ⟨j, t, by rw [Complex.ofReal_zero, T.core]⟩
    rcases hs.1.eq_or_lt with rfl | h1
    · obtain ⟨j, t, c, k, -, -, -, he⟩ := hF.exists_end_zero i
      show F i _ ∈ _
      rw [zero_div, he 0 ⟨le_rfl, hF.pos.le⟩ _ (hbox _ hs).2, mul_zero, neg_zero]
      exact hcore _ _
    · obtain rfl : s = π := hs.2.eq_of_not_lt fun h2 => (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne' h0
      obtain ⟨j, t, c, k, -, -, -, he⟩ := hF.exists_end_one i
      show F i _ ∈ _
      rw [div_self hp₀.ne', he 1 ⟨sub_le_self _ hF.pos.le, le_rfl⟩ _ (hbox _ hs).2, sub_self,
        mul_zero, neg_zero]
      exact hcore _ _
  have hmid : ∀ s ∈ Icc 0 π, Real.sin s ≠ 0 → ρ (x s) = -1 ∧ x s ∉ L.carrier := fun s hs h0 => by
    refine hF.mem_page i _ ⟨⟨div_pos (hs.1.lt_of_ne ?_) hp₀, (div_lt_one hp₀).2 (hs.2.lt_of_ne ?_)⟩,
      (hbox s hs).2⟩
    · rintro rfl
      exact h0 Real.sin_zero
    · rintro rfl
      exact h0 Real.sin_pi
  have hfix : ∀ s ∈ Icc 0 π, Real.sin s = 0 → ∀ t, H t (x s) = x s := fun s hs h0 t =>
    h.turn_of_mem t (hend s hs h0)
  obtain ⟨D, hD, hr, hb⟩ := exists_sweptDisc (f := fun p : ℝ × ℝ => H (-p.2) (x p.1)) (by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => x p.1) (Icc 0 π ×ˢ Icc 0 π) :=
        (hF.continuousOn i).comp (((continuous_fst.div_const π).prodMk
          (contDiff_stripHeight.continuous.comp (hg.comp continuous_fst))).continuousOn)
            fun p hp => hbox p.1 hp.1
      exact h.contMDiff.continuous.comp_continuousOn
        (continuous_snd.neg.continuousOn.prodMk h1)) (fun s hs t h0 => by
      show H _ (x s) = H _ (x s)
      rw [hfix s hs h0, hfix s hs h0]) fun p hp q hq he => by
    have hx : x p.1 = x q.1 → p.1 = q.1 := fun h1 => by
      have h2 := congrArg Prod.fst (hF.injOn i (hbox _ hp.1) (hbox _ hq.1) h1)
      exact (div_left_inj' hp₀.ne').1 h2
    have hL : x p.1 ∈ L.carrier ↔ x q.1 ∈ L.carrier := by
      have h1 : ∀ t y, H t y ∈ L.carrier ↔ y ∈ L.carrier := fun t y =>
        ⟨not_imp_not.1 (h.turn_notMem t), fun hy => by rwa [h.turn_of_mem t hy]⟩
      exact (h1 (-p.2) _).symm.trans ((iff_of_eq (congrArg (· ∈ L.carrier) he)).trans (h1 _ _))
    by_cases h0 : Real.sin p.1 = 0
    · have h1 : Real.sin q.1 = 0 := by_contra fun h1 =>
        (hmid _ hq.1 h1).2 (hL.1 (hend _ hp.1 h0))
      exact ⟨hx ((hfix _ hp.1 h0 _).symm.trans (he.trans (hfix _ hq.1 h1 _))), Or.inl h0⟩
    · obtain ⟨h1, h2⟩ := hmid _ hp.1 h0
      obtain ⟨h3, -⟩ := hmid _ hq.1 fun h3 => h2 (hL.2 (hend _ hq.1 h3))
      have h4 := congrArg (fun y => (ρ y).re) he
      simp only [h.angle_turn _ h2, h.angle_turn _ fun hc => h2 (hL.2 hc), h1, h3, Circle.coe_exp,
        mul_neg, mul_one, Complex.neg_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, neg_inj] at h4
      have h5 := Real.injOn_cos hp.2 hq.2 h4
      exact ⟨hx ((H (-p.2)).injective (he.trans (congrArg (fun t => H (-t) (x q.1)) h5.symm))),
        Or.inr h5⟩
  refine ⟨D, hD, hr, fun z t hz => ?_⟩
  have hs : Real.arccos (Real.cos t) ∈ Icc 0 π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hc := Real.cos_arccos (Real.neg_one_le_cos t) (Real.cos_le_one t)
  have hsin : Real.sin (Real.arccos (Real.cos t)) = |Real.sin t| := by
    rw [Real.sin_arccos, Real.abs_sin_eq_sqrt_one_sub_cos_sq]
  have hz' : (z : ℂ) = ⟨Real.cos t, Real.sin t⟩ := by
    rw [hz, Circle.coe_exp]
    exact Complex.ext (Complex.exp_ofReal_mul_I_re t) (Complex.exp_ofReal_mul_I_im t)
  rw [turnBand, ← hgc _ _ hc]
  split_ifs with h0
  · refine (hb z (Real.arccos (Real.cos t), 0) ⟨hs, le_rfl, hp₀.le⟩ ?_).trans ?_
    · rw [hz', hc, hsin, Real.cos_zero, mul_one, abs_of_nonneg h0]
    · exact (congrArg (fun t => H t _) neg_zero).trans (h.turn_zero _)
  · refine hb z (Real.arccos (Real.cos t), π) ⟨hs, hp₀.le, le_rfl⟩ ?_
    rw [hz', hc, hsin, Real.cos_pi, mul_neg_one, abs_of_neg (not_le.1 h0), neg_neg]

end RefinedNotions.OpenBookClass

end
