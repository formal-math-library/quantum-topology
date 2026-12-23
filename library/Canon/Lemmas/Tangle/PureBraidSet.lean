/-
Tangles made of strands whose velocity is nowhere horizontal: the height is injective along each
strand, every horizontal plane of the box meets the image in one point of each strand, and the
property does not depend on the parametrisation. A strand that leaves the upper face of the box
tangentially.
-/
import Canon.Lemmas.Tangle.StringLinkSet
import Canon.Lemmas.Tangle.CarrierInvariance

open Set
open scoped ContDiff

namespace TangleB

variable {n : ℕ}

/-- The derivative of the height along an arc is the third coordinate of the velocity. -/
theorem hasDerivAt_arc_height (T : TangleB n 0) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s => (T.arc i s).2.2) (deriv (T.arc i) t).2.2 t :=
  (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt.snd.snd

/-- Along an arc whose velocity is nowhere horizontal, the height is injective. -/
theorem arc_height_injOn (T : TangleB n 0) (i : Fin n)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 ≠ 0) :
    InjOn (fun s => (T.arc i s).2.2) (Icc (0 : ℝ) 1) := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s < s' →
      (T.arc i s).2.2 ≠ (T.arc i s').2.2 := by
    intro s hs s' hs' hlt e
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt
      (T.arc_contDiff i).continuous.snd.snd.continuousOn e
    rw [(T.hasDerivAt_arc_height i c).deriv] at hc0
    exact h c ⟨hs.1.trans hc.1.le, hc.2.le.trans hs'.2⟩ hc0
  intro s hs s' hs' e
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key s hs s' hs' hlt e
  · exact key s' hs' s hs hlt e.symm

/-- An arc whose velocity is nowhere horizontal crosses every horizontal plane of the box. -/
theorem exists_arc_height_eq (T : TangleB n 0) (i : Fin n)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 ≠ 0) {c : ℝ} (hc : c ∈ Icc 0 T.height) :
    ∃ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = c := by
  have hcont : ContinuousOn (fun s => (T.arc i s).2.2) (Icc (0 : ℝ) 1) :=
    (T.arc_contDiff i).continuous.snd.snd.continuousOn
  have hne : (T.arc i 0).2.2 ≠ (T.arc i 1).2.2 := fun e => by
    have := T.arc_height_injOn i h (by simp) (by simp) e
    norm_num at this
  rcases T.arc_zero_height i with h0 | h0 <;> rcases T.arc_one_height i with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · have := intermediate_value_Icc (zero_le_one' ℝ) hcont
    exact this (by rw [h0, h1]; exact hc)
  · have := intermediate_value_Icc' (zero_le_one' ℝ) hcont
    exact this (by rw [h0, h1]; exact hc)
  · exact absurd (h0.trans h1.symm) hne

/-- A horizontal plane of the box meets the image of a tangle made of `n` strands whose
velocity is nowhere horizontal in exactly `n` points, one on each strand. -/
theorem ncard_carrier_level (T : TangleB n 0)
    (h : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 ≠ 0) {c : ℝ}
    (hc : c ∈ Icc 0 T.height) : {q | q ∈ T.carrier ∧ q.2.2 = c}.ncard = n := by
  choose t ht htc using fun i => T.exists_arc_height_eq i (h i) hc
  have hset : {q | q ∈ T.carrier ∧ q.2.2 = c} = (fun i => T.arc i (t i)) '' univ := by
    ext q
    simp only [mem_ofPred_eq, image_univ, mem_range]
    constructor
    · rintro ⟨hq, hz⟩
      rw [carrier_eq_iUnion_arc] at hq
      obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hq
      exact ⟨i, by rw [T.arc_height_injOn i (h i) (ht i) hs ((htc i).trans hz.symm)]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨T.arc_mem_carrier i (ht i), htc i⟩
  have hinj : Function.Injective fun i => T.arc i (t i) := fun i j e =>
    (T.arc_injective i j (t i) (ht i) (t j) (ht j) e).1
  rw [hset, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]

/-- Whether the velocity is nowhere horizontal does not depend on the parametrisation: if it is
so for a tangle without closed components, it is so for every tangle in the same box with the
same image. -/
theorem deriv_height_ne_zero_of_carrier_eq {T T' : TangleB n 0} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier)
    (h : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 ≠ 0) :
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T'.arc i) t).2.2 ≠ 0 := by
  obtain ⟨s, r, σ, τ, φ, ψ, hvia⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
  intro j t ht
  obtain ⟨i, rfl⟩ := σ.surjective j
  have hmem : φ i t ∈ Icc (0 : ℝ) 1 :=
    (hvia.arc_diffeo i).mem_Icc (hvia.arc_zero i) (hvia.arc_one i) ht
  have hrev : deriv ((T.reverse s r).arc i) (φ i t) =
      (if s i then (-1 : ℝ) else 1) • deriv (T.arc i) (revParam (s i) (φ i t)) :=
    deriv_comp_revParam (s i) ((T.arc_contDiff i).differentiable (by simp)) _
  rw [hvia.deriv_arc_eq i ht, hrev]
  simp only [Prod.smul_snd, smul_eq_mul]
  refine mul_ne_zero ((hvia.arc_diffeo i).deriv_pos t).ne' (mul_ne_zero ?_
    (h i _ (revParam_mem_Icc (s i) hmem)))
  split_ifs <;> norm_num

/-- An arc that stays in a plane `x = a` has a velocity without component along the first
axis. -/
theorem deriv_arc_fst_eq_zero (T : TangleB n 0) (i : Fin n) {a : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).1 = a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (deriv (T.arc i) t).1 = 0 := by
  have h1 : HasDerivAt (fun s => (T.arc i s).1) (deriv (T.arc i) t).1 t :=
    (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt.fst
  have h2 : HasDerivAt (fun _ : ℝ => a) 0 t := hasDerivAt_const t a
  have he : (fun s => (T.arc i s).1) =ᶠ[nhds t] fun _ => a :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => h s (Ioo_subset_Icc_self hs)
  exact h1.unique (h2.congr_of_eventuallyEq he)

/-- An arc that stays in a plane `y = a` has a velocity without component along the second
axis. -/
theorem deriv_arc_snd_fst_eq_zero (T : TangleB n 0) (i : Fin n) {a : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.1 = a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (deriv (T.arc i) t).2.1 = 0 := by
  have h1 : HasDerivAt (fun s => (T.arc i s).2.1) (deriv (T.arc i) t).2.1 t :=
    (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt.snd.fst
  have h2 : HasDerivAt (fun _ : ℝ => a) 0 t := hasDerivAt_const t a
  have he : (fun s => (T.arc i s).2.1) =ᶠ[nhds t] fun _ => a :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => h s (Ioo_subset_Icc_self hs)
  exact h1.unique (h2.congr_of_eventuallyEq he)

/-! ### A strand that leaves the upper face tangentially -/

/-- The strand in the plane `y = 0` that leaves the point `(1/2, 0, h)` of the upper face in a
horizontal direction and descends from there on to the point `(1/2, 0, 0)`. -/
noncomputable def grazingStrand (h : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  fun t => (1 / 2 + 1 / 4 * Real.sin (Real.pi * t), 0, h * (1 - t ^ 2))

/-- The grazing strand is smooth. -/
theorem grazingStrand_contDiff (h : ℝ) : ContDiff ℝ ∞ (grazingStrand h) := by
  unfold grazingStrand
  fun_prop

/-- The velocity of the grazing strand. -/
theorem grazingStrand_hasDerivAt (h t : ℝ) :
    HasDerivAt (grazingStrand h) (Real.pi / 4 * Real.cos (Real.pi * t), 0, -(2 * h * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 / 2 + 1 / 4 * Real.sin (Real.pi * t))
      (Real.pi / 4 * Real.cos (Real.pi * t)) t :=
    ((((hasDerivAt_id' t).const_mul Real.pi).sin.const_mul (1 / 4)).const_add (1 / 2)).congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have h3 : HasDerivAt (fun t : ℝ => h * (1 - t ^ 2)) (-(2 * h * t)) t :=
    ((((hasDerivAt_id' t).pow 2).const_sub 1).const_mul h).congr_deriv (by simp; ring)
  exact h1.prodMk (h2.prodMk h3)

/-- The velocity of the grazing strand, as a derivative. -/
theorem deriv_grazingStrand (h t : ℝ) :
    deriv (grazingStrand h) t = (Real.pi / 4 * Real.cos (Real.pi * t), 0, -(2 * h * t)) :=
  (grazingStrand_hasDerivAt h t).deriv

/-- The tangle in the box of unit width and height `h` made of the grazing strand. -/
noncomputable def grazingKnot (h : ℝ) (hh : 0 < h) : TangleB 1 0 :=
  ofStrands 1 h one_pos hh (fun _ : Fin 1 => grazingStrand h)
    (fun _ => grazingStrand_contDiff h)
    (fun _ t _ h0 => by
      rw [deriv_grazingStrand] at h0
      have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
      have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
      simp only [Prod.fst_zero, Prod.snd_zero] at hx hz
      have ht : t = 0 := by
        have : 2 * h * t = 0 := by linarith
        simpa [hh.ne'] using this
      rw [ht] at hx
      simp [Real.pi_ne_zero] at hx)
    (fun i i' t ht t' ht' hst => by
      refine ⟨Subsingleton.elim i i', ?_⟩
      have hz : h * (1 - t ^ 2) = h * (1 - t' ^ 2) :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst
      have hsq : t ^ 2 = t' ^ 2 := by
        have := mul_left_cancel₀ hh.ne' hz
        linarith
      exact (pow_left_inj₀ ht.1 ht'.1 two_ne_zero).1 hsq)
    (fun _ t ht => by
      have hs := Real.sin_le_one (Real.pi * t)
      have hs' := Real.neg_one_le_sin (Real.pi * t)
      have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · show 0 < 1 / 2 + 1 / 4 * Real.sin (Real.pi * t)
        linarith
      · show 1 / 2 + 1 / 4 * Real.sin (Real.pi * t) < 1
        linarith
      · show (-1 : ℝ) < 0
        norm_num
      · show (0 : ℝ) < 1
        norm_num
      · show 0 < h * (1 - t ^ 2)
        exact mul_pos hh (by linarith)
      · show h * (1 - t ^ 2) < h
        nlinarith [ht.1, mul_pos hh (pow_pos ht.1 2)])
    (fun _ => by
      refine ⟨?_, ?_, rfl, Or.inr ?_⟩
      · show (0 : ℝ) < 1 / 2 + 1 / 4 * Real.sin (Real.pi * 0)
        simp
      · show 1 / 2 + 1 / 4 * Real.sin (Real.pi * 0) < (1 : ℝ)
        simp
        norm_num
      · show h * (1 - 0 ^ 2) = h
        ring)
    (fun _ => by
      refine ⟨?_, ?_, rfl, Or.inl ?_⟩
      · show (0 : ℝ) < 1 / 2 + 1 / 4 * Real.sin (Real.pi * 1)
        simp
      · show 1 / 2 + 1 / 4 * Real.sin (Real.pi * 1) < (1 : ℝ)
        simp
        norm_num
      · show h * (1 - 1 ^ 2) = 0
        ring)

/-- The box of `TangleB.grazingKnot` has unit width. -/
@[simp] theorem grazingKnot_width (h : ℝ) (hh : 0 < h) : (grazingKnot h hh).width = 1 := rfl

/-- The box of `TangleB.grazingKnot` has the given height. -/
@[simp] theorem grazingKnot_height (h : ℝ) (hh : 0 < h) : (grazingKnot h hh).height = h := rfl

/-- The arc of `TangleB.grazingKnot`. -/
theorem grazingKnot_arc (h : ℝ) (hh : 0 < h) (i : Fin 1) :
    (grazingKnot h hh).arc i = grazingStrand h := rfl

/-- The image of `TangleB.grazingKnot`. -/
theorem carrier_grazingKnot (h : ℝ) (hh : 0 < h) :
    (grazingKnot h hh).carrier = grazingStrand h '' Icc 0 1 := by
  rw [carrier_eq_iUnion_arc]
  simp only [grazingKnot_arc, iUnion_const]

/-- The initial point of the grazing strand. -/
theorem grazingStrand_zero (h : ℝ) : grazingStrand h 0 = (1 / 2, 0, h) := by
  simp [grazingStrand]

/-- The final point of the grazing strand. -/
theorem grazingStrand_one (h : ℝ) : grazingStrand h 1 = (1 / 2, 0, 0) := by
  simp [grazingStrand]

end TangleB
