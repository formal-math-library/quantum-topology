/-
Round circles in the lower sheet of the standard surface of genus two.
-/
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Surface.GenusTwoHumphries
import Canon.Lemmas.Surface.GenusTwoSheets

/-!
# Round circles in the lower sheet of genus two

The lower sheet of `Surface.standard 2` is the open disc with two holes, by projection.  A round
circle in it is a simple closed curve of the surface; it crosses a section `y = 0` once when the
interval of the section holds one of its two points on the axis.

## Main definitions

* `Surface.GenusTwo.lowerCircle c r`: the points below the circle of radius `r` about `c`.

## Main results

* `Surface.GenusTwo.isSimpleClosedCurve_lowerCircle`
* `Surface.GenusTwo.crossOnce_lowerCircle_axisSection`
* `Surface.CrossOnce.union_singleton`, `Surface.not_isSimpleClosedCurve_union_singleton`
-/

noncomputable section

open Topology Set

namespace Surface

variable {X : Type*} [TopologicalSpace X]

variable [T1Space X] {a b : Set X} {p : X}

/-- A further point off both sets does not affect crossing once. -/
theorem CrossOnce.union_singleton (h : CrossOnce a b) (ha : p ∉ a) (hb : p ∉ b) :
    CrossOnce (a ∪ {p}) b := by
  have hU : IsOpen ({p}ᶜ : Set X) := isOpen_compl_singleton
  have e : (a ∪ {p}) ∩ {p}ᶜ = a ∩ {p}ᶜ := by
    ext x
    by_cases hx : x = p <;> simp [hx]
  rw [← crossOnce_inter_open_iff hU (by rintro x ⟨-, hx⟩ rfl; exact hb hx), e,
    crossOnce_inter_open_iff hU (by rintro x ⟨hx, -⟩ rfl; exact ha hx)]
  exact h

/-- A curve and a further point are no simple closed curve. -/
theorem not_isSimpleClosedCurve_union_singleton [T2Space X] (ha : IsSimpleClosedCurve a)
    (hp : p ∉ a) : ¬ IsSimpleClosedCurve (a ∪ {p}) := by
  rintro ⟨γ, hγ, e⟩
  obtain ⟨δ, hδ, rfl⟩ := ha
  have hconn : IsPreconnected (range δ ∪ {p}) := e ▸ isPreconnected_range hγ.continuous
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 hconn (range δ) {p}
    (isCompact_range hδ.continuous).isClosed isClosed_singleton Subset.rfl
    ⟨δ 1, .inl (mem_range_self _), mem_range_self _⟩ ⟨p, .inr rfl, rfl⟩
  exact hp (mem_singleton_iff.1 hx' ▸ hx)

namespace GenusTwo

/-- The points of the lower sheet below the circle of radius `r` about `c`. -/
def lowerCircle (c : ℂ) (r : ℝ) : Set (standard 2) :=
  {q | (q : EuclideanSpace ℝ (Fin 3)) 2 < 0 ∧ dist (proj q) c = r}

/-- The open lower sheet projects homeomorphically onto the region under it. -/
def lowerProj : {q : standard 2 | (q : EuclideanSpace ℝ (Fin 3)) 2 < 0} ≃ₜ {w : ℂ | 0 < prof w} :=
  lowerSheet.trans upperSheet

/-- The projection of a point of the lower sheet. -/
theorem coe_lowerProj (q : {q : standard 2 | (q : EuclideanSpace ℝ (Fin 3)) 2 < 0}) :
    (lowerProj q : ℂ) = proj q.1 := rfl

/-- The point of the lower sheet below a point of the region. -/
theorem exists_lower {w : ℂ} (hw : 0 < prof w) :
    ∃ q : standard 2, (q : EuclideanSpace ℝ (Fin 3)) 2 < 0 ∧ proj q = w :=
  ⟨(lowerProj.symm ⟨w, hw⟩).1, (lowerProj.symm ⟨w, hw⟩).2,
    congrArg Subtype.val (lowerProj.apply_symm_apply ⟨w, hw⟩)⟩

/-- A round circle in the lower sheet is a simple closed curve. -/
theorem isSimpleClosedCurve_lowerCircle {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ w : ℂ, dist w c = r → 0 < prof w) : IsSimpleClosedCurve (lowerCircle c r) := by
  have hd : ∀ z : Circle, dist (c + r * z) c = r := fun z => by
    simp [dist_eq_norm, abs_of_pos hr, Circle.norm_coe]
  let γ : Circle → standard 2 := fun z => (lowerProj.symm ⟨c + r * z, h _ (hd z)⟩).1
  have hproj : ∀ z, proj (γ z) = c + r * z := fun z =>
    congrArg Subtype.val (lowerProj.apply_symm_apply ⟨c + r * z, h _ (hd z)⟩)
  have hγ : Continuous γ :=
    continuous_subtype_val.comp (lowerProj.symm.continuous.comp (by fun_prop))
  refine ⟨γ, (hγ.isClosedEmbedding fun z w e => ?_).isEmbedding, Set.ext fun q => ⟨?_, ?_⟩⟩
  · have e' : (c + r * z : ℂ) = c + r * w := by rw [← hproj z, e, hproj w]
    exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel e'))
  · rintro ⟨z, rfl⟩
    exact ⟨(lowerProj.symm ⟨c + r * z, h _ (hd z)⟩).2, by rw [hproj, hd]⟩
  · rintro ⟨hq, hq'⟩
    refine ⟨⟨(proj q - c) / r, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_div, ← dist_eq_norm, hq', Complex.norm_real, Real.norm_of_nonneg hr.le,
        div_self hr.ne']
    · have e : (c + r * ((proj q - c) / r) : ℂ) = proj q := by
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]; ring
      show (lowerProj.symm ⟨_, _⟩).1 = q
      simp only [e]
      exact congrArg Subtype.val (lowerProj.symm_apply_apply ⟨q, hq⟩)

/-- In the plane a circle crosses once a segment of its axis through one of its two points. -/
theorem crossOnce_sphere_segment {c r σ a b : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hin : a < c + σ * r ∧ c + σ * r < b) (hout : ¬ (a ≤ c - σ * r ∧ c - σ * r ≤ b)) :
    CrossOnce {w : ℂ | dist w (c : ℂ) = r} {w : ℂ | w.im = 0 ∧ a ≤ w.re ∧ w.re ≤ b} := by
  have hdist : ∀ w : ℂ, dist w (c : ℂ) = r ↔ (w.re - c) ^ 2 + w.im ^ 2 = r ^ 2 := fun w => by
    rw [← pow_left_inj₀ dist_nonneg hr.le two_ne_zero, dist_eq_norm, norm_sub_ofReal_sq]
  let W : Set ℂ := {w | a < w.re ∧ w.re < b ∧ 0 < σ * (w.re - c)}
  let Q : Set (ℝ × ℝ) := {p | 0 < r ^ 2 + p.2 - p.1 ^ 2 ∧
    a < c + σ * √(r ^ 2 + p.2 - p.1 ^ 2) ∧ c + σ * √(r ^ 2 + p.2 - p.1 ^ 2) < b}
  have hQ : IsOpen Q := by
    simp only [Q, ofPred_and]
    refine (isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)) <;> fun_prop
  have hW : IsOpen W := by
    simp only [W, ofPred_and]
    refine (isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)) <;> fun_prop
  have hrad : ∀ w ∈ W, r ^ 2 + ((w.re - c) ^ 2 + w.im ^ 2 - r ^ 2) - w.im ^ 2 =
      (σ * (w.re - c)) ^ 2 := fun w _ => by rw [mul_pow, hσ]; ring
  let e : W ≃ₜ Q :=
    { toFun := fun w => ⟨(w.1.im, (w.1.re - c) ^ 2 + w.1.im ^ 2 - r ^ 2), by
        obtain ⟨h1, h2, h3⟩ := w.2
        have h4 : c + σ * (σ * (w.1.re - c)) = w.1.re := by
          linear_combination (w.1.re - c) * hσ
        simp only [Q, mem_ofPred_eq, hrad _ w.2, Real.sqrt_sq h3.le, h4]
        exact ⟨pow_pos h3 2, h1, h2⟩⟩
      invFun := fun p => ⟨⟨c + σ * √(r ^ 2 + p.1.2 - p.1.1 ^ 2), p.1.1⟩, p.2.2.1, p.2.2.2, by
        show 0 < σ * (c + σ * √(r ^ 2 + p.1.2 - p.1.1 ^ 2) - c)
        rw [add_sub_cancel_left, ← mul_assoc, ← sq, hσ, one_mul]
        exact Real.sqrt_pos.2 p.2.1⟩
      left_inv := fun w => by
        refine Subtype.ext (Complex.ext ?_ rfl)
        show c + σ * √(r ^ 2 + ((w.1.re - c) ^ 2 + w.1.im ^ 2 - r ^ 2) - w.1.im ^ 2) = w.1.re
        rw [hrad _ w.2, Real.sqrt_sq w.2.2.2.le]
        linear_combination (w.1.re - c) * hσ
      right_inv := fun p => by
        refine Subtype.ext (Prod.ext rfl ?_)
        show (c + σ * √(r ^ 2 + p.1.2 - p.1.1 ^ 2) - c) ^ 2 + p.1.1 ^ 2 - r ^ 2 = p.1.2
        rw [add_sub_cancel_left, mul_pow, hσ, Real.sq_sqrt p.2.1.le]
        ring
      continuous_toFun := by fun_prop
      continuous_invFun := (Complex.equivRealProdCLM.symm.continuous.comp
        ((show Continuous fun p : Q => c + σ * √(r ^ 2 + p.1.2 - p.1.1 ^ 2) by fun_prop).prodMk
          (show Continuous fun p : Q => p.1.1 by fun_prop))).subtype_mk _ }
  have hχ : IsOpenEmbedding (Subtype.val ∘ e : W → ℝ × ℝ) :=
    hQ.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hax : CrossOnce {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.1 = 0} :=
    ⟨id, IsOpenEmbedding.id, by ext ⟨u, v⟩; simp [and_comm], rfl, rfl⟩
  have h0 : ((0, 0) : ℝ × ℝ) ∈ Q := by
    simp [Q, Real.sqrt_sq hr.le, pow_pos hr 2, hin]
  have h := (crossOnce_preimage_iff hχ (by
    rintro ⟨u, v⟩ ⟨hv, hu⟩
    exact ⟨e.symm ⟨(0, 0), h0⟩, by simp [show u = 0 from hu, show v = 0 from hv]⟩)).2 hax
  have h1 : (Subtype.val ∘ e : W → ℝ × ℝ) ⁻¹' {p | p.2 = 0} =
      Subtype.val ⁻¹' {w : ℂ | dist w (c : ℂ) = r} := by
    ext w
    show _ - r ^ 2 = 0 ↔ dist w.1 (c : ℂ) = r
    rw [hdist, sub_eq_zero]
  have h2 : (Subtype.val ∘ e : W → ℝ × ℝ) ⁻¹' {p | p.1 = 0} =
      Subtype.val ⁻¹' {w : ℂ | w.im = 0 ∧ a ≤ w.re ∧ w.re ≤ b} := by
    ext w
    exact ⟨fun h => ⟨h, w.2.1.le, w.2.2.1.le⟩, And.left⟩
  rw [h1, h2] at h
  refine (crossOnce_preimage_iff hW.isOpenEmbedding_subtypeVal ?_).1 h
  rintro w ⟨hw, him, ha, hb⟩
  have hsq : (σ * (w.re - c)) ^ 2 = r ^ 2 := by
    have := (hdist w).1 hw
    rw [him] at this
    linear_combination (w.re - c) ^ 2 * hσ + this
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hs | hs
  · have e' : w.re = c + σ * r := by linear_combination σ * hs - (w.re - c) * hσ
    exact ⟨⟨w, e'.symm ▸ hin.1, e'.symm ▸ hin.2, hs.symm ▸ hr⟩, rfl⟩
  · have e' : w.re = c - σ * r := by linear_combination σ * hs - (w.re - c) * hσ
    exact absurd ⟨e' ▸ ha, e' ▸ hb⟩ hout

/-- A circle of the lower sheet crosses once a section through one of its two points on the
axis. -/
theorem crossOnce_lowerCircle_axisSection {c r σ a b : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (h : ∀ w : ℂ, dist w (c : ℂ) = r → 0 < prof w)
    (hin : a < c + σ * r ∧ c + σ * r < b) (hout : ¬ (a ≤ c - σ * r ∧ c - σ * r ≤ b)) :
    CrossOnce (lowerCircle c r) (axisSection a b) := by
  have hD : IsOpen {w : ℂ | 0 < prof w} := isOpen_lt continuous_const continuous_prof
  have hV : IsOpen {q : standard 2 | (q : EuclideanSpace ℝ (Fin 3)) 2 < 0} :=
    isOpen_lt continuous_height continuous_const
  have h0 := (crossOnce_preimage_iff hD.isOpenEmbedding_subtypeVal
    (fun w hw => ⟨⟨w, h w hw.1⟩, rfl⟩)).2 (crossOnce_sphere_segment hr hσ hin hout)
  have h1 := (crossOnce_preimage_iff lowerProj.isOpenEmbedding
    (fun w _ => lowerProj.surjective w)).2 h0
  refine (crossOnce_preimage_iff hV.isOpenEmbedding_subtypeVal
    (fun q hq => ⟨⟨q, hq.1.1⟩, rfl⟩)).1 ?_
  convert h1 using 1
  · ext q
    exact ⟨And.right, fun h => ⟨q.2, h⟩⟩
  · ext q
    rfl

end GenusTwo

end Surface
