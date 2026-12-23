import Canon.Lemmas.Port.Topology.Plane.JordanSchoenflies
import Canon.Lemmas.Port.Topology.RadialExtension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Prescribed homeomorphisms on arcs of the circle

Embeddings of one or two arcs in the circle extend to norm-preserving homeomorphisms of the
plane, for two arcs after possibly reflecting the second.
-/

noncomputable section

open Complex Set Metric Function
open scoped Topology Real ComplexConjugate

namespace Port

/-- The point of the unit circle at an angle. -/
def anglePoint (t : ℝ) : ℂ := exp (t * I)

/-- The point of an angle depends continuously on it. -/
@[fun_prop]
lemma continuous_anglePoint : Continuous anglePoint := by
  unfold anglePoint
  fun_prop

/-- The point of an angle lies on the unit circle. -/
@[simp] lemma norm_anglePoint (t : ℝ) : ‖anglePoint t‖ = 1 := norm_exp_ofReal_mul_I t

/-- Two angles give one point iff they differ by whole turns. -/
lemma anglePoint_eq_iff {s t : ℝ} : anglePoint s = anglePoint t ↔ ∃ k : ℤ, s = t + k * (2 * π) := by
  rw [anglePoint, anglePoint, exp_eq_exp_iff_exists_int]
  refine exists_congr fun k ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]; push_cast; ring⟩
  simpa using congrArg Complex.im h

/-- A full turn does not change the point of an angle. -/
lemma anglePoint_add_two_pi (t : ℝ) : anglePoint (t + 2 * π) = anglePoint t :=
  anglePoint_eq_iff.2 ⟨1, by simp⟩

/-- Conjugation reverses the angle. -/
lemma conj_anglePoint (t : ℝ) : conj (anglePoint t) = anglePoint (-t) := by
  simp [anglePoint, ← exp_conj]

/-- Two angles within one turn with the same point are equal or are its two ends. -/
lemma eq_or_eq_of_anglePoint_eq {w s t : ℝ} (hs : s ∈ Icc w (w + 2 * π))
    (ht : t ∈ Icc w (w + 2 * π)) (h : anglePoint s = anglePoint t) :
    s = t ∨ (s = w ∧ t = w + 2 * π) ∨ (s = w + 2 * π ∧ t = w) := by
  obtain ⟨k, hk⟩ := anglePoint_eq_iff.1 h
  have hπ := Real.two_pi_pos
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
    exact Or.inr (Or.inl ⟨by nlinarith [hs.1, ht.2], by nlinarith [hs.1, ht.2]⟩)
  · exact Or.inl (by simpa using hk)
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    exact Or.inr (Or.inr ⟨by nlinarith [hs.2, ht.1], by nlinarith [hs.2, ht.1]⟩)

/-- Angles within less than a turn give different points. -/
lemma injOn_anglePoint {w a b : ℝ} (ha : w < a) (hb : b ≤ w + 2 * π) :
    InjOn anglePoint (Icc a b) := fun s hs t ht h ↦ by
  rcases eq_or_eq_of_anglePoint_eq (w := w) ⟨ha.le.trans hs.1, hs.2.trans hb⟩
    ⟨ha.le.trans ht.1, ht.2.trans hb⟩ h with h' | h' | h'
  · exact h'
  · linarith [hs.1, h'.1]
  · linarith [ht.1, h'.2]

/-- Every point of the circle has an angle in a given turn. -/
lemma exists_anglePoint_eq (w : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t ∈ Ico w (w + 2 * π), anglePoint t = z := by
  refine ⟨toIcoMod Real.two_pi_pos w (arg z), toIcoMod_mem_Ico _ _ _, ?_⟩
  have h : anglePoint (arg z) = z := by
    have := norm_mul_exp_arg_mul_I z
    rwa [hz, ofReal_one, one_mul] at this
  refine Eq.trans ?_ h
  refine anglePoint_eq_iff.2 ⟨-toIcoDiv Real.two_pi_pos w (arg z), ?_⟩
  rw [toIcoMod, zsmul_eq_mul]
  push_cast
  ring

/-- An increasing bijection of two windows of a full turn gives a norm-preserving homeomorphism of
the plane. -/
lemma exists_homeomorph_of_window {w w' : ℝ} {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc w (w + 2 * π))) (hm : StrictMonoOn h (Icc w (w + 2 * π)))
    (h0 : h w = w') (h1 : h (w + 2 * π) = w' + 2 * π) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ z, ‖R z‖ = ‖z‖) ∧
      ∀ t ∈ Icc w (w + 2 * π), R (anglePoint t) = anglePoint (h t) := by
  have hπ := Real.two_pi_pos
  set W := Icc w (w + 2 * π)
  have hW : w ∈ W := ⟨le_rfl, by linarith⟩
  have hW' : w + 2 * π ∈ W := ⟨by linarith, le_rfl⟩
  have hmaps : ∀ t ∈ W, h t ∈ Icc w' (w' + 2 * π) := fun t ht ↦
    ⟨h0 ▸ hm.monotoneOn hW ht ht.1, h1 ▸ hm.monotoneOn ht hW' ht.2⟩
  have hend : anglePoint (h w) = anglePoint (h (w + 2 * π)) := by
    rw [h0, h1, anglePoint_add_two_pi]
  let ψ : W → sphere (0 : ℂ) 1 := fun t ↦ ⟨anglePoint t, by simp⟩
  let φ : W → sphere (0 : ℂ) 1 := fun t ↦ ⟨anglePoint (h t), by simp⟩
  have hψs : Surjective ψ := fun z ↦ by
    obtain ⟨t, ht, htz⟩ := exists_anglePoint_eq w (mem_sphere_zero_iff_norm.1 z.2)
    exact ⟨⟨t, Ico_subset_Icc_self ht⟩, Subtype.ext htz⟩
  choose τ hτ using hψs
  have hcongr : ∀ s t : W, ψ s = ψ t → φ s = φ t := fun s t hst ↦ by
    refine Subtype.ext ?_
    rcases eq_or_eq_of_anglePoint_eq s.2 t.2 (congrArg Subtype.val hst) with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · simp [φ, e]
    · simp [φ, e, e', hend]
    · simp [φ, e, e', hend]
  let κ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun z ↦ φ (τ z)
  have hκψ : κ ∘ ψ = φ := funext fun t ↦ hcongr _ _ (hτ (ψ t))
  have hψc : Continuous ψ := (continuous_anglePoint.comp continuous_subtype_val).subtype_mk _
  have hq : Topology.IsQuotientMap ψ :=
    hψc.isClosedMap.isQuotientMap hψc fun z ↦ ⟨τ z, hτ z⟩
  have hκc : Continuous κ := by
    rw [hq.continuous_iff, hκψ]
    exact (continuous_anglePoint.comp (hc.comp_continuous continuous_subtype_val
      fun t ↦ t.2)).subtype_mk _
  have hκb : Bijective κ := by
    refine ⟨fun y z hyz ↦ ?_, fun z ↦ ?_⟩
    · rw [← hτ y, ← hτ z]
      refine Subtype.ext ?_
      rcases eq_or_eq_of_anglePoint_eq (hmaps _ (τ y).2) (hmaps _ (τ z).2)
        (congrArg Subtype.val hyz) with e | ⟨e, e'⟩ | ⟨e, e'⟩
      · simp [ψ, hm.injOn (τ y).2 (τ z).2 e]
      · simp [ψ, hm.injOn (τ y).2 hW (e.trans h0.symm), hm.injOn (τ z).2 hW' (e'.trans h1.symm),
          anglePoint_add_two_pi]
      · simp [ψ, hm.injOn (τ y).2 hW' (e.trans h1.symm), hm.injOn (τ z).2 hW (e'.trans h0.symm),
          anglePoint_add_two_pi]
    · obtain ⟨y, hy, hyz⟩ := exists_anglePoint_eq w' (mem_sphere_zero_iff_norm.1 z.2)
      have hy' : y ∈ Icc (h w) (h (w + 2 * π)) := by rw [h0, h1]; exact Ico_subset_Icc_self hy
      obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (by linarith) hc hy'
      refine ⟨ψ ⟨t, ht⟩, ?_⟩
      rw [← comp_apply (f := κ) (g := ψ), hκψ]
      exact Subtype.ext (by simp [φ, hty, hyz])
  refine ⟨radialHomeomorph (hκc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective κ hκb)),
    norm_radialHomeomorph _, fun t ht ↦ ?_⟩
  refine (radialHomeomorph_coe _ (ψ ⟨t, ht⟩)).trans ?_
  exact congrArg Subtype.val (congrFun hκψ ⟨t, ht⟩)

/-- Increasing functions on adjacent intervals join. -/
lemma exists_strictMono_glue {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b) ∧ StrictMonoOn u (Icc a b))
    (hv : ContinuousOn v (Icc b c) ∧ StrictMonoOn v (Icc b c)) (h : u b = v b) :
    ∃ f : ℝ → ℝ, (ContinuousOn f (Icc a c) ∧ StrictMonoOn f (Icc a c)) ∧
      EqOn f u (Icc a b) ∧ EqOn f v (Icc b c) := by
  refine ⟨fun t ↦ if t ≤ b then u t else v t, ?_⟩
  have e1 : EqOn (fun t ↦ if t ≤ b then u t else v t) u (Icc a b) := fun t ht ↦ if_pos ht.2
  have e2 : EqOn (fun t ↦ if t ≤ b then u t else v t) v (Icc b c) := fun t ht ↦ by
    by_cases htb : t ≤ b
    · rw [le_antisymm htb ht.1]; simp [h]
    · exact if_neg htb
  refine ⟨⟨?_, ?_⟩, e1, e2⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (hu.1.congr e1).union_of_isClosed (hv.1.congr e2) isClosed_Icc isClosed_Icc
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (hu.2.congr e1.symm).union (hv.2.congr e2.symm) (isGreatest_Icc hab) (isLeast_Icc hbc)

/-- The increasing affine map of one interval onto another. -/
lemma exists_strictMono_affine {a b p q : ℝ} (hab : a < b) (hpq : p < q) :
    ∃ f : ℝ → ℝ, (ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b)) ∧ f a = p ∧ f b = q := by
  have hd : 0 < b - a := sub_pos.2 hab
  refine ⟨fun t ↦ p + (q - p) / (b - a) * (t - a), ⟨by fun_prop, fun s _ t _ hst ↦ ?_⟩,
    by simp, ?_⟩
  · have : 0 < (q - p) / (b - a) := div_pos (sub_pos.2 hpq) hd
    simp only
    nlinarith
  · simp [div_mul_cancel₀ _ hd.ne']

/-- A continuous family of unit vectors missing a direction has a continuous angle. -/
lemma exists_angle_lift {s : Set ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f s)
    (h1 : ∀ t ∈ s, ‖f t‖ = 1) {c : ℝ} (hc : ∀ t ∈ s, f t ≠ anglePoint c) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ s ∧ ∀ t ∈ s, φ t ∈ Ioo c (c + 2 * π) ∧ anglePoint (φ t) = f t := by
  set d := anglePoint (-(c + π))
  have hne : ∀ t ∈ s, f t * d ≠ 0 := fun t ht h ↦ by
    simpa [d, h1 t ht] using congrArg norm h
  have hnorm : ∀ t ∈ s, ‖f t * d‖ = 1 := fun t ht ↦ by simp [d, h1 t ht]
  have harg : ∀ t ∈ s, anglePoint (c + π + arg (f t * d)) = f t := fun t ht ↦ by
    have h := norm_mul_exp_arg_mul_I (f t * d)
    rw [hnorm t ht, ofReal_one, one_mul] at h
    rw [anglePoint, ofReal_add, add_mul, exp_add, h]
    simp only [d, anglePoint]
    rw [mul_comm (f t), ← mul_assoc, ← exp_add]
    push_cast
    ring_nf
    simp
  have hπne : ∀ t ∈ s, arg (f t * d) ≠ π := fun t ht h ↦ hc t ht <| by
    rw [← harg t ht, h, add_assoc, ← two_mul, anglePoint_add_two_pi]
  refine ⟨fun t ↦ c + π + arg (f t * d), continuousOn_const.add fun t ht ↦ ?_, fun t ht ↦
    ⟨⟨?_, ?_⟩, harg t ht⟩⟩
  · have hslit : f t * d ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨hπne t ht, hne t ht⟩
    exact (continuousAt_arg hslit).comp_continuousWithinAt (f := fun x ↦ f x * d)
      ((hf t ht).mul continuousWithinAt_const)
  · linarith [neg_pi_lt_arg (f t * d)]
  · linarith [(arg_le_pi (f t * d)).lt_of_ne (hπne t ht)]

/-- An angle of an injective family of unit vectors on an interval is increasing or decreasing. -/
lemma strictMonoOn_or_strictAntiOn_lift {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hi : InjOn f (Icc a b)) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc a b))
    (h : ∀ t ∈ Icc a b, anglePoint (φ t) = f t) :
    StrictMonoOn φ (Icc a b) ∨ StrictAntiOn φ (Icc a b) :=
  hφ.strictMonoOn_of_injOn_Icc' hab fun s hs t ht hst ↦ hi hs ht (by rw [← h s hs, ← h t ht, hst])

/-- An embedded arc of the circle is not the whole circle. -/
lemma exists_angle_notMem_image {a b : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) : ∃ c, anglePoint c ∉ f '' Icc a b := by
  by_contra! hall
  have hmem : ∀ z : Circle, (z : ℂ) ∈ f '' Icc a b := fun z ↦ by
    obtain ⟨t, -, ht⟩ := exists_anglePoint_eq 0 (Circle.norm_coe z)
    exact ht ▸ hall t
  refine not_injective_of_continuous_circle (v := fun z ↦ invFunOn f (Icc a b) (z : ℂ)) ?_
    fun y z hyz ↦ Circle.ext ?_
  · have hc : ContinuousOn (invFunOn f (Icc a b)) (f '' Icc a b) := by
      refine continuousOn_iff_isClosed.2 fun t ht ↦ ⟨f '' (Icc a b ∩ t),
        ((isCompact_Icc.inter_right ht).image_of_continuousOn
          (hf.mono inter_subset_left)).isClosed, ?_⟩
      ext y
      constructor
      · rintro ⟨hy, x, hx, rfl⟩
        rw [mem_preimage, hi.leftInvOn_invFunOn hx] at hy
        exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, x, hx, rfl⟩
      · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, -⟩
        exact ⟨by rwa [mem_preimage, hi.leftInvOn_invFunOn hx], x, hx, rfl⟩
    exact hc.comp_continuous continuous_subtype_val hmem
  · simp only at hyz
    rw [← invFunOn_eq (hmem y), hyz, invFunOn_eq (hmem z)]

/-- Two disjoint arcs of the circle do not cover it. -/
lemma exists_angle_notMem_union {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hd : Disjoint A B) (hAs : A ⊆ sphere 0 1)
    (hBs : B ⊆ sphere 0 1) : ∃ c, anglePoint c ∉ A ∪ B := by
  by_contra! hall
  have hsph : sphere (0 : ℂ) 1 ⊆ A ∪ B := fun z hz ↦ by
    obtain ⟨t, -, ht⟩ := exists_anglePoint_eq 0 (mem_sphere_zero_iff_norm.1 hz)
    exact ht ▸ hall t
  have hconn : IsPreconnected (sphere (0 : ℂ) 1) :=
    (isConnected_sphere (by simp [Complex.rank_real_complex]) 0 zero_le_one).isPreconnected
  obtain ⟨x, -, hxA, hxB⟩ := isPreconnected_closed_iff.1 hconn A B hA.isClosed hB.isClosed hsph
    (hAne.mono fun x hx ↦ ⟨hAs hx, hx⟩) (hBne.mono fun x hx ↦ ⟨hBs hx, hx⟩)
  exact disjoint_left.1 hd hxA hxB

/-- The lower semicircle, as angles. -/
def lowerArc : Set ℂ := anglePoint '' Icc π (2 * π)

/-- The left arc of the standard pair. -/
def leftArc : Set ℂ := anglePoint '' Icc (3 * π / 4) (5 * π / 4)

/-- The right arc of the standard pair. -/
def rightArc : Set ℂ := anglePoint '' Icc (7 * π / 4) (9 * π / 4)

/-- The right arc is closed under conjugation. -/
lemma conj_mem_rightArc {z : ℂ} (hz : z ∈ rightArc) : conj z ∈ rightArc := by
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨4 * π - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  rw [conj_anglePoint, anglePoint_eq_iff]
  exact ⟨2, by push_cast; ring⟩

/-- Norm-preserving homeomorphisms carry the circle to itself by complex conjugation. -/
lemma exists_homeomorph_conj_comp {R : ℂ ≃ₜ ℂ} (hR : ∀ z, ‖R z‖ = ‖z‖) :
    ∃ R' : ℂ ≃ₜ ℂ, (∀ z, ‖R' z‖ = ‖z‖) ∧ ∀ z, R' z = conj (R z) :=
  ⟨R.trans conjCAE.toHomeomorph, fun z ↦ by simp [hR z], fun _ ↦ rfl⟩

/-- An increasing angle on the lower semicircle extends to a norm-preserving homeomorphism. -/
theorem exists_homeomorph_lowerArc_angle {c : ℝ} {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Icc π (2 * π)))
    (hφm : StrictMonoOn φ (Icc π (2 * π))) (hlo : c < φ π) (hhi : φ (2 * π) < c + 2 * π) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ z, ‖R z‖ = ‖z‖) ∧
      ∀ t ∈ Icc π (2 * π), R (anglePoint t) = anglePoint (φ t) := by
  have hπ := Real.pi_pos
  have ha : π ∈ Icc π (2 * π) := ⟨le_rfl, by linarith⟩
  have hb : 2 * π ∈ Icc π (2 * π) := ⟨by linarith, le_rfl⟩
  obtain ⟨u, hu, hu0, hu1⟩ := exists_strictMono_affine (a := π / 2) (b := π) (p := c)
    (q := φ π) (by linarith) hlo
  obtain ⟨v, hv, hv0, hv1⟩ := exists_strictMono_affine (a := 2 * π) (b := π / 2 + 2 * π)
    (p := φ (2 * π)) (q := c + 2 * π) (by linarith) hhi
  obtain ⟨f₁, hf₁, e1, e2⟩ := exists_strictMono_glue (by linarith) (by linarith) hu ⟨hφc, hφm⟩ hu1
  obtain ⟨f₂, hf₂, e3, e4⟩ := exists_strictMono_glue (c := π / 2 + 2 * π) (by linarith)
    (by linarith) hf₁ hv (by rw [e2 hb, hv0])
  obtain ⟨R, hR, hRh⟩ := exists_homeomorph_of_window hf₂.1 hf₂.2
    (by rw [e3 ⟨le_rfl, by linarith⟩, e1 ⟨le_rfl, by linarith⟩, hu0])
    (by rw [e4 ⟨by linarith, le_rfl⟩, hv1])
  exact ⟨R, hR, fun t ht ↦ by
    rw [hRh t ⟨by linarith [ht.1], by linarith [ht.2]⟩, e3 ⟨by linarith [ht.1], ht.2⟩, e2 ht]⟩

/-- Increasing angles on the standard pair of arcs, in order, extend to a norm-preserving
homeomorphism. -/
theorem exists_homeomorph_pair_angle {c : ℝ} {φ ψ : ℝ → ℝ}
    (hφc : ContinuousOn φ (Icc (3 * π / 4) (5 * π / 4)))
    (hφm : StrictMonoOn φ (Icc (3 * π / 4) (5 * π / 4)))
    (hψc : ContinuousOn ψ (Icc (7 * π / 4) (9 * π / 4)))
    (hψm : StrictMonoOn ψ (Icc (7 * π / 4) (9 * π / 4)))
    (hlo : c < φ (3 * π / 4)) (hmid : φ (5 * π / 4) < ψ (7 * π / 4))
    (hhi : ψ (9 * π / 4) < c + 2 * π) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ z, ‖R z‖ = ‖z‖) ∧
      (∀ t ∈ Icc (3 * π / 4) (5 * π / 4), R (anglePoint t) = anglePoint (φ t)) ∧
      ∀ t ∈ Icc (7 * π / 4) (9 * π / 4), R (anglePoint t) = anglePoint (ψ t) := by
  have hπ := Real.pi_pos
  set IA := Icc (3 * π / 4) (5 * π / 4)
  set IB := Icc (7 * π / 4) (9 * π / 4)
  have a0 : 3 * π / 4 ∈ IA := ⟨le_rfl, by linarith⟩
  have a1 : 5 * π / 4 ∈ IA := ⟨by linarith, le_rfl⟩
  have b0 : 7 * π / 4 ∈ IB := ⟨le_rfl, by linarith⟩
  have b1 : 9 * π / 4 ∈ IB := ⟨by linarith, le_rfl⟩
  obtain ⟨u, hu, hu0, hu1⟩ := exists_strictMono_affine (a := π / 2) (b := 3 * π / 4) (p := c)
    (by linarith) hlo
  obtain ⟨m, hm, hm0, hm1⟩ := exists_strictMono_affine (a := 5 * π / 4) (b := 7 * π / 4)
    (by linarith) hmid
  obtain ⟨v, hv, hv0, hv1⟩ := exists_strictMono_affine (a := 9 * π / 4)
    (b := π / 2 + 2 * π) (q := c + 2 * π) (by linarith) hhi
  obtain ⟨f₁, hf₁, e1, e2⟩ := exists_strictMono_glue (by linarith) (by linarith) hu ⟨hφc, hφm⟩ hu1
  obtain ⟨f₂, hf₂, e3, e4⟩ := exists_strictMono_glue (by linarith) (by linarith) hf₁ hm
    (by rw [e2 a1, hm0])
  obtain ⟨f₃, hf₃, e5, e6⟩ := exists_strictMono_glue (by linarith) (by linarith) hf₂ ⟨hψc, hψm⟩
    (by rw [e4 ⟨by linarith, le_rfl⟩, hm1])
  obtain ⟨f₄, hf₄, e7, e8⟩ := exists_strictMono_glue (c := π / 2 + 2 * π) (by linarith)
    (by linarith) hf₃ hv (by rw [e6 b1, hv0])
  obtain ⟨R, hR, hRh⟩ := exists_homeomorph_of_window hf₄.1 hf₄.2
    (by rw [e7 ⟨le_rfl, by linarith⟩, e5 ⟨le_rfl, by linarith⟩, e3 ⟨le_rfl, by linarith⟩,
      e1 ⟨le_rfl, by linarith⟩, hu0])
    (by rw [e8 ⟨by linarith, le_rfl⟩, hv1])
  refine ⟨R, hR, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hRh t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      e7 ⟨by linarith [ht.1], by linarith [ht.2]⟩, e5 ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      e3 ⟨by linarith [ht.1], ht.2⟩, e2 ht]
  · rw [hRh t ⟨by linarith [ht.1], by linarith [ht.2]⟩, e7 ⟨by linarith [ht.1], ht.2⟩, e6 ht]

/-- **One arc**: an embedding of the lower semicircle in the circle extends to a norm-preserving
homeomorphism of the plane. -/
theorem exists_homeomorph_extend_lowerArc {α : ℂ → ℂ} (hc : ContinuousOn α lowerArc)
    (hi : InjOn α lowerArc) (h1 : ∀ z ∈ lowerArc, ‖α z‖ = 1) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ z, ‖R z‖ = ‖z‖) ∧ EqOn R α lowerArc := by
  have hπ := Real.pi_pos
  have hinj : InjOn anglePoint (Icc π (2 * π)) :=
    injOn_anglePoint (w := π / 2) (by linarith) (by linarith)
  set f : ℝ → ℂ := α ∘ anglePoint
  have hfc : ContinuousOn f (Icc π (2 * π)) :=
    hc.comp continuous_anglePoint.continuousOn (mapsTo_image _ _)
  have hfi : InjOn f (Icc π (2 * π)) := hi.comp hinj (mapsTo_image _ _)
  obtain ⟨c, hcn⟩ := exists_angle_notMem_image hfc hfi
  obtain ⟨φ, hφc, hφ⟩ := exists_angle_lift hfc (fun t ht ↦ h1 _ (mem_image_of_mem _ ht))
    fun t ht h ↦ hcn ⟨t, ht, h⟩
  -- it suffices to treat an increasing angle
  have key : ∀ (β : ℂ → ℂ) (c : ℝ) (φ : ℝ → ℝ), ContinuousOn φ (Icc π (2 * π)) →
      StrictMonoOn φ (Icc π (2 * π)) →
      (∀ t ∈ Icc π (2 * π), φ t ∈ Ioo c (c + 2 * π) ∧ anglePoint (φ t) = β (anglePoint t)) →
      ∃ R : ℂ ≃ₜ ℂ, (∀ z, ‖R z‖ = ‖z‖) ∧ EqOn R β lowerArc := by
    intro β c φ hφc hφm hφ
    obtain ⟨R, hR, hRh⟩ := exists_homeomorph_lowerArc_angle hφc hφm (hφ π ⟨le_rfl, by linarith⟩).1.1
      (hφ _ ⟨by linarith, le_rfl⟩).1.2
    refine ⟨R, hR, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [hRh t ht, (hφ t ht).2]
  rcases strictMonoOn_or_strictAntiOn_lift (by linarith) hfi hφc (fun t ht ↦ (hφ t ht).2) with
    hm | hm
  · exact key α c φ hφc hm fun t ht ↦ hφ t ht
  · obtain ⟨R, hR, hRe⟩ := key (fun z ↦ conj (α z)) (-c - 2 * π) (fun t ↦ -φ t) hφc.neg hm.neg
      fun t ht ↦ ⟨⟨by linarith [(hφ t ht).1.2], by linarith [(hφ t ht).1.1]⟩, by
        rw [← conj_anglePoint, (hφ t ht).2]; rfl⟩
    obtain ⟨R', hR', hR'e⟩ := exists_homeomorph_conj_comp hR
    exact ⟨R', hR', fun z hz ↦ by rw [hR'e, hRe hz, conj_conj]⟩

/-- **Two arcs**: an embedding of the standard pair of arcs in the circle, possibly reflected on
the right arc, extends to a norm-preserving homeomorphism of the plane. -/
theorem exists_homeomorph_extend_pair {α : ℂ → ℂ} (hc : ContinuousOn α (leftArc ∪ rightArc))
    (hi : InjOn α (leftArc ∪ rightArc)) (h1 : ∀ z ∈ leftArc ∪ rightArc, ‖α z‖ = 1) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ z, ‖R z‖ = ‖z‖) ∧ EqOn R α leftArc ∧
      (EqOn R α rightArc ∨ EqOn R (fun z ↦ α (conj z)) rightArc) := by
  have hπ := Real.pi_pos
  set IA := Icc (3 * π / 4) (5 * π / 4)
  set IB := Icc (7 * π / 4) (9 * π / 4)
  have hAmem : ∀ t ∈ IA, anglePoint t ∈ leftArc ∪ rightArc := fun t ht ↦
    Or.inl (mem_image_of_mem _ ht)
  have hBmem : ∀ t ∈ IB, anglePoint t ∈ leftArc ∪ rightArc := fun t ht ↦
    Or.inr (mem_image_of_mem _ ht)
  have hinjA : InjOn anglePoint IA := injOn_anglePoint (w := π / 2) (by linarith) (by linarith)
  have hinjB : InjOn anglePoint IB := injOn_anglePoint (w := π / 2) (by linarith) (by linarith)
  have hAB : ∀ s ∈ IA, ∀ t ∈ IB, anglePoint s ≠ anglePoint t := fun s hs t ht h ↦ by
    rcases eq_or_eq_of_anglePoint_eq (w := π / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ h with e | e | e
    · linarith [hs.2, ht.1]
    · linarith [hs.1, e.1]
    · linarith [hs.2, e.1]
  have hfA : ContinuousOn (α ∘ anglePoint) IA := hc.comp continuous_anglePoint.continuousOn hAmem
  have hfB : ContinuousOn (α ∘ anglePoint) IB := hc.comp continuous_anglePoint.continuousOn hBmem
  have hdisj : Disjoint ((α ∘ anglePoint) '' IA) ((α ∘ anglePoint) '' IB) := disjoint_left.2 <| by
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    exact hAB s hs t ht (hi (hAmem s hs) (hBmem t ht) h.symm)
  obtain ⟨c, hcn⟩ := exists_angle_notMem_union (isCompact_Icc.image_of_continuousOn hfA)
    (isCompact_Icc.image_of_continuousOn hfB) ((nonempty_Icc.2 (by linarith)).image _)
    ((nonempty_Icc.2 (by linarith)).image _) hdisj
    (by rintro _ ⟨t, ht, rfl⟩; exact mem_sphere_zero_iff_norm.2 (h1 _ (hAmem t ht)))
    (by rintro _ ⟨t, ht, rfl⟩; exact mem_sphere_zero_iff_norm.2 (h1 _ (hBmem t ht)))
  -- the case of an increasing left angle, the cut just before the left image
  have key : ∀ (β : ℂ → ℂ) (c : ℝ) (φ ψ : ℝ → ℝ), ContinuousOn φ IA → StrictMonoOn φ IA →
      ContinuousOn ψ IB → StrictMonoOn ψ IB → (∀ t ∈ IA, c < φ t) →
      (∀ s ∈ IA, ∀ t ∈ IB, φ s < ψ t) → (∀ t ∈ IB, ψ t < c + 2 * π) →
      ∃ R : ℂ ≃ₜ ℂ, (∀ z, ‖R z‖ = ‖z‖) ∧ (∀ t ∈ IA, R (anglePoint t) = anglePoint (φ t)) ∧
        ∀ t ∈ IB, R (anglePoint t) = anglePoint (ψ t) := by
    intro β c φ ψ hφc hφm hψc hψm hlo hmid hhi
    exact exists_homeomorph_pair_angle hφc hφm hψc hψm (hlo _ ⟨le_rfl, by linarith⟩)
      (hmid _ ⟨by linarith, le_rfl⟩ _ ⟨le_rfl, by linarith⟩) (hhi _ ⟨by linarith, le_rfl⟩)
  -- it suffices to treat an increasing left angle
  have key' : ∀ (β : ℂ → ℂ) (c : ℝ) (φ ψ : ℝ → ℝ), ContinuousOn φ IA → StrictMonoOn φ IA →
      ContinuousOn ψ IB → (StrictMonoOn ψ IB ∨ StrictAntiOn ψ IB) →
      (∀ t ∈ IA, φ t ∈ Ioo c (c + 2 * π) ∧ anglePoint (φ t) = β (anglePoint t)) →
      (∀ t ∈ IB, ψ t ∈ Ioo c (c + 2 * π) ∧ anglePoint (ψ t) = β (anglePoint t)) →
      (∀ s ∈ IA, ∀ t ∈ IB, φ s ≠ ψ t) →
      ∃ R : ℂ ≃ₜ ℂ, (∀ z, ‖R z‖ = ‖z‖) ∧ EqOn R β leftArc ∧
        (EqOn R β rightArc ∨ EqOn R (fun z ↦ β (conj z)) rightArc) := by
    intro β c φ ψ hφc hφm hψc hψ hφ hψ' hne
    -- a cut with the left image first
    obtain ⟨c', ψ', hψ'c, hψ'm, hlo, hmid, hhi, hψ'e⟩ : ∃ (c' : ℝ) (ψ' : ℝ → ℝ),
        ContinuousOn ψ' IB ∧ (StrictMonoOn ψ' IB ∨ StrictAntiOn ψ' IB) ∧
        (∀ t ∈ IA, c' < φ t) ∧ (∀ s ∈ IA, ∀ t ∈ IB, φ s < ψ' t) ∧
        (∀ t ∈ IB, ψ' t < c' + 2 * π) ∧ ∀ t ∈ IB, anglePoint (ψ' t) = β (anglePoint t) := by
      have hsepar : (∀ s ∈ IA, ∀ t ∈ IB, φ s < ψ t) ∨ ∀ s ∈ IA, ∀ t ∈ IB, ψ t < φ s := by
        have hpre : IsPreconnected (IA ×ˢ IB) := isPreconnected_Icc.prod isPreconnected_Icc
        have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ψ p.2 - φ p.1) (IA ×ˢ IB) :=
          (hψc.comp continuousOn_snd fun p hp ↦ hp.2).sub
            (hφc.comp continuousOn_fst fun p hp ↦ hp.1)
        by_contra! hboth
        obtain ⟨⟨s, hs, t, ht, hst⟩, s', hs', t', ht', hst'⟩ := hboth
        obtain ⟨p, hp, hp0⟩ := hpre.intermediate_value (mk_mem_prod hs ht) (mk_mem_prod hs' ht')
          hcont ⟨show ψ t - φ s ≤ 0 by linarith, show 0 ≤ ψ t' - φ s' by linarith⟩
        exact hne p.1 hp.1 p.2 hp.2 (sub_eq_zero.1 hp0).symm
      rcases hsepar with hlt | hgt
      · exact ⟨c, ψ, hψc, hψ, fun t ht ↦ (hφ t ht).1.1, hlt, fun t ht ↦ (hψ' t ht).1.2,
          fun t ht ↦ (hψ' t ht).2⟩
      · obtain ⟨t₁, ht₁, hmax⟩ :=
          isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith)) hψc
        have a0 : 3 * π / 4 ∈ IA := ⟨le_rfl, by linarith⟩
        refine ⟨(ψ t₁ + φ (3 * π / 4)) / 2, fun t ↦ ψ t + 2 * π, hψc.add continuousOn_const,
          hψ.imp (fun h ↦ h.add_const _) (fun h ↦ h.add_const _),
          fun t ht ↦ ?_, fun s hs t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · have := hφm.monotoneOn a0 ht ht.1
          linarith [hgt _ a0 t₁ ht₁]
        · linarith [(hφ s hs).1.2, (hψ' t ht).1.1]
        · have : ψ t ≤ ψ t₁ := hmax ht
          linarith [hgt _ a0 t₁ ht₁]
        · rw [anglePoint_add_two_pi, (hψ' t ht).2]
    rcases hψ'm with hm | hm
    · obtain ⟨R, hR, hRA, hRB⟩ := key β c' φ ψ' hφc hφm hψ'c hm hlo hmid hhi
      refine ⟨R, hR, ?_, Or.inl ?_⟩
      · rintro _ ⟨t, ht, rfl⟩; rw [hRA t ht, (hφ t ht).2]
      · rintro _ ⟨t, ht, rfl⟩; rw [hRB t ht, hψ'e t ht]
    · have hfl : ∀ t ∈ IB, 4 * π - t ∈ IB := fun t ht ↦
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      obtain ⟨R, hR, hRA, hRB⟩ := key β c' φ (fun t ↦ ψ' (4 * π - t)) hφc hφm
        (hψ'c.comp (by fun_prop) hfl) (fun s hs t ht hst ↦ hm (hfl t ht) (hfl s hs) (by linarith))
        hlo (fun s hs t ht ↦ hmid s hs _ (hfl t ht)) fun t ht ↦ hhi _ (hfl t ht)
      refine ⟨R, hR, ?_, Or.inr ?_⟩
      · rintro _ ⟨t, ht, rfl⟩; rw [hRA t ht, (hφ t ht).2]
      · rintro _ ⟨t, ht, rfl⟩
        rw [hRB t ht, hψ'e _ (hfl t ht)]
        simp only [conj_anglePoint]
        congr 1
        exact anglePoint_eq_iff.2 ⟨2, by push_cast; ring⟩
  obtain ⟨φ, hφc, hφ⟩ := exists_angle_lift hfA (fun t ht ↦ h1 _ (hAmem t ht))
    fun t ht h ↦ hcn (Or.inl ⟨t, ht, h⟩)
  obtain ⟨ψ, hψc, hψ⟩ := exists_angle_lift hfB (fun t ht ↦ h1 _ (hBmem t ht))
    fun t ht h ↦ hcn (Or.inr ⟨t, ht, h⟩)
  have hne : ∀ s ∈ IA, ∀ t ∈ IB, φ s ≠ ψ t := fun s hs t ht h ↦
    disjoint_left.1 hdisj ⟨s, hs, rfl⟩ ⟨t, ht, by rw [← (hφ s hs).2, h, (hψ t ht).2]⟩
  have hψm := strictMonoOn_or_strictAntiOn_lift (by linarith) (hi.comp hinjB hBmem) hψc
    fun t ht ↦ (hψ t ht).2
  rcases strictMonoOn_or_strictAntiOn_lift (by linarith) (hi.comp hinjA hAmem) hφc
    (fun t ht ↦ (hφ t ht).2) with hm | hm
  · exact key' α c φ ψ hφc hm hψc hψm hφ hψ hne
  · obtain ⟨R, hR, hRA, hRB⟩ := key' (fun z ↦ conj (α z)) (-c - 2 * π) (fun t ↦ -φ t)
      (fun t ↦ -ψ t) hφc.neg hm.neg hψc.neg (hψm.symm.imp (fun h ↦ h.neg) fun h ↦ h.neg)
      (fun t ht ↦ ⟨⟨by linarith [(hφ t ht).1.2], by linarith [(hφ t ht).1.1]⟩, by
        rw [← conj_anglePoint, (hφ t ht).2]; rfl⟩)
      (fun t ht ↦ ⟨⟨by linarith [(hψ t ht).1.2], by linarith [(hψ t ht).1.1]⟩, by
        rw [← conj_anglePoint, (hψ t ht).2]; rfl⟩)
      (fun s hs t ht h ↦ hne s hs t ht (neg_injective h))
    obtain ⟨R', hR', hR'e⟩ := exists_homeomorph_conj_comp hR
    refine ⟨R', hR', fun z hz ↦ by rw [hR'e, hRA hz, conj_conj], ?_⟩
    rcases hRB with h | h
    · exact Or.inl fun z hz ↦ by rw [hR'e, h hz, conj_conj]
    · exact Or.inr fun z hz ↦ by rw [hR'e, h hz, conj_conj]

end Port

end
