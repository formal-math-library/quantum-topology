/-
Pinching the sides of a thickened surface with a boundary circle.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

/-!
# Pinching a thickened surface along its boundary circle

Let `D` be an open embedding of the plane into a Hausdorff space and `W` the complement of the
image of the open unit disc; the image `C` of the unit circle bounds it.  There is a family of
maps of `W` into `W × [-1, 1]`, from `x ↦ (x, 0)`, fixed on `C`, whose two ends are injective,
send the points with `|v| < 3/2` over `C`, meet exactly in `C × {0}` and together cover the sides
`W × {±1}` and `C × [-1, 1]`: over the
collar `1 ≤ |v| ≤ 3/2` the ends run up and down the side over `C`, and the rest of the collar
`3/2 ≤ |v| ≤ 2` is stretched over the whole collar at the top and at the bottom.

* `Surface.exists_pinch`: the family.

This file contains lemmas and auxiliary maps only.
-/

open Set Metric Function Topology

noncomputable section

namespace Surface

/-- The new radius in the collar. -/
def pinchRadius (r : ℝ) : ℝ := max 1 (2 * r - 2)

/-- The height on the side in the collar. -/
def pinchHeight (r : ℝ) : ℝ := min 1 (2 * (r - 1))

/-- The radius is read off the new radius and the height. -/
theorem pinch_inverse {r : ℝ} : (1 + pinchHeight r + pinchRadius r) / 2 = r := by
  rw [pinchHeight, pinchRadius]
  rcases le_total r (3 / 2) with h | h
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The moved point of the collar at time `t`. -/
def pinchPoint (t : ℝ) (v : V) : V := (((1 - |t|) * ‖v‖ + |t| * pinchRadius ‖v‖) / ‖v‖) • v

/-- The norm of a moved point. -/
theorem norm_pinchPoint {t : ℝ} (ht : |t| ≤ 1) {v : V} (hv : 1 ≤ ‖v‖) :
    ‖pinchPoint t v‖ = (1 - |t|) * ‖v‖ + |t| * pinchRadius ‖v‖ := by
  have h : 0 ≤ (1 - |t|) * ‖v‖ + |t| * pinchRadius ‖v‖ :=
    add_nonneg (mul_nonneg (by linarith) (norm_nonneg _))
      (mul_nonneg (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _)))
  rw [pinchPoint, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg h, abs_norm,
    div_mul_cancel₀ _ (by linarith)]

/-- A moved point stays in the collar. -/
theorem norm_pinchPoint_mem {t : ℝ} (ht : |t| ≤ 1) {v : V} (hv : ‖v‖ ∈ Icc (1 : ℝ) 2) :
    ‖pinchPoint t v‖ ∈ Icc (1 : ℝ) 2 := by
  rw [norm_pinchPoint ht hv.1]
  have h1 : 1 ≤ pinchRadius ‖v‖ := le_max_left _ _
  have h2 : pinchRadius ‖v‖ ≤ 2 := max_le one_le_two (by linarith [hv.2])
  constructor <;> nlinarith [hv.1, hv.2, abs_nonneg t]

/-- Nothing moves at time `0`. -/
theorem pinchPoint_zero {v : V} (hv : v ≠ 0) : pinchPoint 0 v = v := by
  simp [pinchPoint, hv]

/-- The inner circle is fixed. -/
theorem pinchPoint_of_norm_eq_one (t : ℝ) {v : V} (hv : ‖v‖ = 1) : pinchPoint t v = v := by
  simp [pinchPoint, pinchRadius, hv]

/-- The outer circle is fixed. -/
theorem pinchPoint_of_norm_eq_two (t : ℝ) {v : V} (hv : ‖v‖ = 2) : pinchPoint t v = v := by
  rw [pinchPoint, hv, pinchRadius]
  norm_num
  rw [show ((1 - |t|) * 2 + |t| * 2) / 2 = 1 by ring, one_smul]

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- **Pinching.**  The family of maps of the complement of an open disc into its product with
`[-1, 1]`. -/
theorem exists_pinch {D : EuclideanSpace ℝ (Fin 2) → M} (hD : IsOpenEmbedding D) :
    ∃ P : C(Icc (-1 : ℝ) 1 × ↥(D '' ball 0 1)ᶜ, M × ℝ),
      (∀ p, P p ∈ (D '' ball 0 1)ᶜ ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ (t : Icc (-1 : ℝ) 1) (x : ↥(D '' ball 0 1)ᶜ), (t : ℝ) = 0 → P (t, x) = ((x : M), 0)) ∧
      (∀ (t : Icc (-1 : ℝ) 1) (x : ↥(D '' ball 0 1)ᶜ), (x : M) ∈ D '' sphere 0 1 →
        P (t, x) = ((x : M), 0)) ∧
      (∀ (t : Icc (-1 : ℝ) 1) (x : ↥(D '' ball 0 1)ᶜ), |(t : ℝ)| = 1 →
        (x : M) ∈ D '' ball 0 (3 / 2) → (P (t, x)).1 ∈ D '' sphere 0 1) ∧
      (∀ t : Icc (-1 : ℝ) 1, |(t : ℝ)| = 1 → Injective fun x => P (t, x)) ∧
      (∀ y : M × ℝ, y ∈ (D '' ball 0 1)ᶜ ×ˢ Icc (-1 : ℝ) 1 →
        ((∃ (t : Icc (-1 : ℝ) 1) (x : ↥(D '' ball 0 1)ᶜ), |(t : ℝ)| = 1 ∧ P (t, x) = y) ↔
          y.1 ∈ D '' sphere 0 1 ∨ |y.2| = 1)) ∧
      ∀ x x', P (⟨1, by norm_num⟩, x) = P (⟨-1, by norm_num⟩, x') →
        (x : M) ∈ D '' sphere 0 1 ∧ x = x' := by
  classical
  set W := (D '' ball 0 1)ᶜ with hW
  let collar : Set M := D '' closedBall 0 2
  let inv : M → EuclideanSpace ℝ (Fin 2) := invFun D
  have hinv : ∀ v, inv (D v) = v := leftInverse_invFun hD.injective
  have hr : ∀ v, D v ∈ W ↔ 1 ≤ ‖v‖ := fun v => by
    simp [hW, hD.injective.eq_iff]
  let f : Icc (-1 : ℝ) 1 × W → M × ℝ := fun p =>
    if (p.2 : M) ∈ collar then
      (D (pinchPoint p.1 (inv p.2)), (p.1 : ℝ) * pinchHeight ‖inv p.2‖)
    else ((p.2 : M), (p.1 : ℝ))
  have habs : ∀ t : Icc (-1 : ℝ) 1, |(t : ℝ)| ≤ 1 := fun t => abs_le.2 t.2
  -- every point is of one of two kinds
  have hcases : ∀ x : W, (∃ v, ‖v‖ ∈ Icc (1 : ℝ) 2 ∧ D v = x ∧
      ∀ t, f (t, x) = (D (pinchPoint t v), (t : ℝ) * pinchHeight ‖v‖)) ∨
      ((x : M) ∉ collar ∧ ∀ t, f (t, x) = ((x : M), (t : ℝ))) := fun x => by
    by_cases h : (x : M) ∈ collar
    · obtain ⟨v, hv, hvx⟩ := h
      refine Or.inl ⟨v, ⟨(hr v).1 (hvx ▸ x.2), mem_closedBall_zero_iff.1 hv⟩, hvx, fun t => ?_⟩
      have : inv (x : M) = v := hvx ▸ hinv v
      simp only [f]
      rw [if_pos ⟨v, hv, hvx⟩, this]
    · exact Or.inr ⟨h, fun t => if_neg h⟩
  have hD2 : ∀ v, D v ∈ collar ↔ ‖v‖ ≤ 2 := fun v => by
    simp [collar, hD.injective.eq_iff]
  have hfc : Continuous f := by
    have hcol : IsClosed collar := ((isCompact_closedBall _ _).image hD.continuous).isClosed
    let U : Set (Icc (-1 : ℝ) 1 × W) := {p | (p.2 : M) ∈ collar}
    let O : Set (Icc (-1 : ℝ) 1 × W) := {p | (p.2 : M) ∉ D '' ball 0 2}
    have hUc : IsClosed U := hcol.preimage (continuous_subtype_val.comp continuous_snd)
    have hOc : IsClosed O := (hD.isOpenMap _ isOpen_ball).isClosed_compl.preimage
      (continuous_subtype_val.comp continuous_snd)
    have hinvc : ContinuousOn inv (range D) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (range D).domRestrict inv = hD.isEmbedding.toHomeomorph.symm := by
        funext y
        obtain ⟨v, hv⟩ := y.2
        show inv y.1 = _
        rw [← hv, hinv]
        exact (hD.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext hv.symm)).symm
      rw [this]
      exact (Homeomorph.continuous _)
    refine continuous_iff_continuousAt.2 fun p => ?_
    have hfU : ContinuousOn f U := by
      have h1 : ContinuousOn (fun p : Icc (-1 : ℝ) 1 × W => inv p.2) U :=
        hinvc.comp (continuous_subtype_val.comp continuous_snd).continuousOn
          fun p hp => image_subset_range _ _ hp
      have hne : ∀ p ∈ U, ‖inv (p.2 : M)‖ ≠ 0 := fun p hp => by
        obtain ⟨v, -, hv⟩ := hp
        rw [← hv, hinv]
        have := (hr v).1 (hv ▸ p.2.2)
        linarith
      refine ContinuousOn.congr ?_ fun p hp => if_pos hp
      unfold pinchPoint pinchRadius pinchHeight
      refine ContinuousOn.prodMk (hD.continuous.comp_continuousOn ?_) ?_
      · refine ContinuousOn.smul (ContinuousOn.div ?_ h1.norm hne) h1
        refine ContinuousOn.add (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) h1.norm)
          (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_)
        exact continuousOn_const.sup ((continuousOn_const.mul h1.norm).sub continuousOn_const)
      · exact (Continuous.continuousOn (by fun_prop)).mul
          (continuousOn_const.inf (continuousOn_const.mul (h1.norm.sub continuousOn_const)))
    have hfO : ContinuousOn f O := by
      refine ContinuousOn.congr (f := fun p : Icc (-1 : ℝ) 1 × W => ((p.2 : M), (p.1 : ℝ)))
        (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
      rcases hcases p.2 with ⟨v, hv, hvx, hf⟩ | ⟨-, hf⟩
      · have h2 : ‖v‖ = 2 := le_antisymm hv.2
          (not_lt.1 fun h => hp ⟨v, mem_ball_zero_iff.2 h, hvx⟩)
        rw [show f p = f (p.1, p.2) from rfl, hf, pinchPoint_of_norm_eq_two _ h2, hvx,
          pinchHeight, h2]
        norm_num
      · exact hf p.1
    have hcov : U ∪ O = univ := eq_univ_of_forall fun p => by
      by_cases h : (p.2 : M) ∈ D '' ball 0 2
      · exact Or.inl (image_mono ball_subset_closedBall h)
      · exact Or.inr h
    exact (continuousOn_univ.1 (hcov ▸ hfU.union_of_isClosed hfO hUc hOc)).continuousAt
  refine ⟨⟨f, hfc⟩, fun p => ?_, fun t x ht => ?_, fun t x hx => ?_, fun t x ht hx => ?_,
    fun t ht x x' h => ?_,
    fun y hy => ?_, fun x x' h => ?_⟩ <;> dsimp only [ContinuousMap.coe_mk] at *
  · rcases hcases p.2 with ⟨v, hv, -, hf⟩ | ⟨-, hf⟩ <;>
      rw [show f p = f (p.1, p.2) from rfl, hf]
    · refine ⟨(hr _).2 (norm_pinchPoint_mem (habs _) hv).1, abs_le.1 ?_⟩
      rw [abs_mul]
      refine mul_le_one₀ (habs _) (abs_nonneg _) (abs_le.2 ⟨?_, min_le_left _ _⟩)
      exact le_min (by norm_num) (by linarith [hv.1])
    · exact ⟨p.2.2, p.1.2⟩
  · rcases hcases x with ⟨v, hv, hvx, hf⟩ | ⟨-, hf⟩
    · rw [hf, ht, pinchPoint_zero (norm_ne_zero_iff.1 (by linarith [hv.1])), hvx, zero_mul]
    · rw [hf, ht]
  · obtain ⟨u, hu, hux⟩ := hx
    rw [mem_sphere_zero_iff_norm] at hu
    rcases hcases x with ⟨v, -, hvx, hf⟩ | ⟨hn, -⟩
    · obtain rfl : u = v := hD.injective (hux.trans hvx.symm)
      rw [hf, pinchPoint_of_norm_eq_one _ hu, hvx, pinchHeight, hu]
      norm_num
    · exact absurd (hux ▸ (hD2 u).2 (by linarith)) hn
  · obtain ⟨u, hu, hux⟩ := hx
    rw [mem_ball_zero_iff] at hu
    rcases hcases x with ⟨v, hv, hvx, hf⟩ | ⟨hn, -⟩
    · obtain rfl : u = v := hD.injective (hux.trans hvx.symm)
      rw [hf]
      refine ⟨_, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      rw [norm_pinchPoint (habs t) hv.1, ht, pinchRadius, max_eq_left (by linarith)]
      ring
    · exact absurd (hux ▸ (hD2 u).2 (by linarith)) hn
  · have ht0 : (t : ℝ) ≠ 0 := fun e => by simp [e] at ht
    rcases hcases x with ⟨v, hv, hvx, hf⟩ | ⟨hn, hf⟩ <;>
      rcases hcases x' with ⟨v', hv', hvx', hf'⟩ | ⟨hn', hf'⟩ <;>
      rw [hf, hf', Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
    · have h1' := hD.injective h1
      have hn := congrArg (‖·‖) h1'
      rw [norm_pinchPoint (habs t) hv.1, norm_pinchPoint (habs t) hv'.1, ht] at hn
      have hrr : pinchRadius ‖v‖ = pinchRadius ‖v'‖ := by linarith
      have hnn : ‖v‖ = ‖v'‖ := by
        rw [← pinch_inverse (r := ‖v‖), ← pinch_inverse (r := ‖v'‖), hrr,
          mul_left_cancel₀ ht0 h2]
      simp only [pinchPoint, ← hnn, ht, sub_self, zero_mul, one_mul, zero_add] at h1'
      have hne : pinchRadius ‖v‖ / ‖v‖ ≠ 0 := div_ne_zero
        (by linarith [le_max_left (1 : ℝ) (2 * ‖v‖ - 2), show pinchRadius ‖v‖ = max 1 (2 * ‖v‖ - 2)
          from rfl]) (by linarith [hv.1])
      exact Subtype.ext (by rw [← hvx, ← hvx', smul_right_injective _ hne h1'])
    · exact absurd (h1 ▸ (hD2 _).2 (norm_pinchPoint_mem (habs t) hv).2) hn'
    · exact absurd (h1.symm ▸ (hD2 _).2 (norm_pinchPoint_mem (habs t) hv').2) hn
    · exact Subtype.ext h1
  · constructor
    · rintro ⟨t, x, ht, rfl⟩
      rcases hcases x with ⟨v, hv, -, hf⟩ | ⟨-, hf⟩ <;> rw [hf]
      · rcases le_total ‖v‖ (3 / 2) with h | h
        · refine Or.inl ⟨_, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
          rw [norm_pinchPoint (habs t) hv.1, ht, pinchRadius, max_eq_left (by linarith)]
          ring
        · refine Or.inr ?_
          show |(t : ℝ) * pinchHeight ‖v‖| = 1
          rw [pinchHeight, min_eq_left (by linarith), mul_one, ht]
      · exact Or.inr ht
    · intro h
      obtain ⟨x, s⟩ := y
      obtain ⟨hx, hs⟩ := hy
      -- the source of a point over the collar, from the radius it must have
      have key : ∀ (u : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (t : Icc (-1 : ℝ) 1), |(t : ℝ)| = 1 →
          r ∈ Icc (1 : ℝ) 2 → ‖u‖ = pinchRadius r → (t : ℝ) * pinchHeight r = s → D u = x →
          ∃ (t : Icc (-1 : ℝ) 1) (w : W), |(t : ℝ)| = 1 ∧ f (t, w) = (x, s) := by
        intro u r t ht hrr hu hts hux
        have hu0 : 0 < pinchRadius r := lt_of_lt_of_le one_pos (le_max_left _ _)
        have hv : ‖(r / pinchRadius r) • u‖ = r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [hrr.1]) hu0.le),
            hu, div_mul_cancel₀ _ hu0.ne']
        refine ⟨t, ⟨D ((r / pinchRadius r) • u), (hr _).2 (by rw [hv]; exact hrr.1)⟩, ht, ?_⟩
        rcases hcases ⟨D ((r / pinchRadius r) • u), (hr _).2 (by rw [hv]; exact hrr.1)⟩ with
          ⟨v, -, hvx, hf⟩ | ⟨hn, -⟩
        · obtain rfl := hD.injective hvx
          rw [hf, hv, hts, pinchPoint, hv, ht, sub_self, zero_mul, one_mul, zero_add, smul_smul,
            div_mul_div_cancel₀ (by linarith [hrr.1] : r ≠ 0), div_self hu0.ne', one_smul, hux]
        · exact absurd ((hD2 _).2 (by rw [hv]; exact hrr.2)) hn
      by_cases hc : x ∈ D '' sphere 0 1
      · obtain ⟨u, hu, rfl⟩ := hc
        rw [mem_sphere_zero_iff_norm] at hu
        have hrad : 1 = pinchRadius (1 + |s| / 2) := by
          rw [pinchRadius, max_eq_left (by linarith [abs_le.2 hs])]
        have hhei : pinchHeight (1 + |s| / 2) = |s| := by
          rw [pinchHeight, min_eq_right (by linarith [abs_le.2 hs])]
          ring
        have hmem : 1 + |s| / 2 ∈ Icc (1 : ℝ) 2 :=
          ⟨by linarith [abs_nonneg s], by linarith [abs_le.2 hs]⟩
        rcases le_total 0 s with h0 | h0
        · exact key u _ ⟨1, by norm_num⟩ abs_one hmem (hu.trans hrad)
            (by rw [hhei, abs_of_nonneg h0]; simp) rfl
        · exact key u _ ⟨-1, by norm_num⟩ (by simp) hmem (hu.trans hrad)
            (by rw [hhei, abs_of_nonpos h0]; simp) rfl
      · have hs1 := h.resolve_left hc
        by_cases hcol : x ∈ collar
        · obtain ⟨u, hu, rfl⟩ := hcol
          have h1 := (hr u).1 hx
          rw [mem_closedBall_zero_iff] at hu
          refine key u (1 + ‖u‖ / 2) ⟨s, hs⟩ hs1 ⟨by linarith, by linarith⟩ ?_ ?_ rfl
          · rw [pinchRadius, max_eq_right (by linarith)]
            ring
          · show s * _ = s
            rw [pinchHeight, min_eq_left (by linarith), mul_one]
        · refine ⟨⟨s, hs⟩, ⟨x, hx⟩, hs1, ?_⟩
          exact if_neg hcol
  · have hne : ∀ r : ℝ, 1 ≤ r → (1 : ℝ) * pinchHeight r = (-1 : ℝ) * pinchHeight r → r = 1 := by
      intro r hr1 he
      have h0 : pinchHeight r = 0 := by linarith
      rw [pinchHeight] at h0
      rcases min_choice (1 : ℝ) (2 * (r - 1)) with hm | hm <;> rw [hm] at h0 <;> linarith
    rcases hcases x with ⟨v, hv, hvx, hf⟩ | ⟨hn, hf⟩ <;>
      rcases hcases x' with ⟨v', hv', hvx', hf'⟩ | ⟨hn', hf'⟩ <;>
      rw [hf, hf', Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
    · have hp : 0 ≤ pinchHeight ‖v‖ := le_min zero_le_one (by linarith [hv.1])
      have hp' : 0 ≤ pinchHeight ‖v'‖ := le_min zero_le_one (by linarith [hv'.1])
      simp only at h2
      have hv1 : ‖v‖ = 1 := hne _ hv.1 (by linarith)
      have hv'1 : ‖v'‖ = 1 := hne _ hv'.1 (by linarith)
      rw [pinchPoint_of_norm_eq_one _ hv1, pinchPoint_of_norm_eq_one _ hv'1, hvx, hvx'] at h1
      exact ⟨⟨v, mem_sphere_zero_iff_norm.2 hv1, hvx⟩, Subtype.ext h1⟩
    · exact absurd (h1 ▸ (hD2 _).2 (norm_pinchPoint_mem (by norm_num) hv).2) hn'
    · exact absurd (h1.symm ▸ (hD2 _).2 (norm_pinchPoint_mem (by norm_num) hv').2) hn
    · simp only at h2
      norm_num at h2

end Surface
