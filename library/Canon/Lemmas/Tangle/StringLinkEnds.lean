/-
Framed tangles whose strands keep their order are string links up to isotopy.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.StandardRealised
import Canon.Tangle.StringLink

/-!
# Strands that keep their order

If all the strands of a framed tangle run downwards and stand in the same order on the two lines,
their ends can be moved along the lines to given points, so that the tangle becomes a string link.

## Main results

* `FramedTangleB.exists_isStringLink`.
-/

open Set TangleB
open FiniteTypeFoundations (exists_isIncrDiffeo_apply)

noncomputable section

namespace FramedTangleB

variable {m : ℕ}

/-- **Strands that keep their order** form a string link over any points that stand in this order,
up to isotopy. -/
theorem exists_isStringLink (T : FramedTangleB m 0) {p : Fin m → ℝ} (hp : ∀ i, p i ∈ Ioo 0 1)
    (hT : ∀ i b, T.IsTopEnd (i, b) ↔ b = false)
    (h : ∀ i j b, (T.endPoint (i, b)).1 < (T.endPoint (j, b)).1 → p i < p j) :
    ∃ L : FramedTangleB m 0, L.toTangleB.IsStringLink p ∧ T.FreeEndIsotopic L := by
  have hw := T.width_pos
  have hh := T.height_pos
  have hend : ∀ i b, T.endPoint (i, b) = ((T.endPoint (i, b)).1, 0, if b then 0 else T.height) :=
    fun i b => by
      obtain ⟨-, -, hy, -⟩ := T.endPoint_mem_endLines (i, b)
      refine Prod.ext rfl (Prod.ext hy ?_)
      cases b
      · exact (hT i false).2 rfl
      · exact (T.toTangleB.not_isTopEnd_iff _).1 fun h => by simpa using (hT i true).1 h
  have hline : ∀ b : Bool, ∃ χ : ℝ → ℝ, IsIncrDiffeo χ ∧ χ 0 = 0 ∧ χ T.width = T.width ∧
      ∀ i, χ (T.endPoint (i, b)).1 = T.width * p i := fun b =>
    exists_isIncrDiffeo_apply hw (fun i => (T.endPoint (i, b)).1) _
      (fun i => ⟨(T.endPoint_mem_endLines _).1, (T.endPoint_mem_endLines _).2.1⟩)
      (fun i => ⟨mul_pos hw (hp i).1, mul_lt_of_lt_one_right hw (hp i).2⟩)
      (fun i j e => by
        have := T.endPoint_injective ((hend i b).trans ((congrArg (fun x =>
          (x, (0 : ℝ), if b then 0 else T.height)) e).trans (hend j b).symm))
        exact congrArg Prod.fst this)
      fun i j hij => mul_lt_mul_of_pos_left (h i j b hij) hw
  obtain ⟨χt, ht1, ht2, ht3, ht4⟩ := hline false
  obtain ⟨χb, hb1, hb2, hb3, hb4⟩ := hline true
  let ρ : ℝ → ℝ := fun z => Real.smoothTransition (z / T.height)
  have hχ : IsXShear (fun p => (1 - ρ p.2) * χb p.1 + ρ p.2 * χt p.1) T.width :=
    isXShear_lerp hb1 ht1 hb2 hb3 ht2 ht3
      (Real.smoothTransition.contDiff.comp (contDiff_id.div_const _))
      fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hmove : ∀ i b z, (T.endPoint (i, b)).2.2 = z → (1 - ρ z) * χb (T.endPoint (i, b)).1 +
      ρ z * χt (T.endPoint (i, b)).1 = T.width * p i → (T.width⁻¹ * (xShearMap (fun p =>
        (1 - ρ p.2) * χb p.1 + ρ p.2 * χt p.1) (T.endPoint (i, b))).1, (T.endPoint (i, b)).2) =
          (p i, 0, z) := fun i b z hz e => by
    refine Prod.ext ?_ (Prod.ext (congrArg (·.2.1) (hend i b)) hz)
    rw [← hz] at e
    exact (congrArg _ e).trans (inv_mul_cancel_left₀ hw.ne' _)
  exact ⟨(T.xShear _ hχ).rescale _ _ (isIncrDiffeo_const_mul (inv_pos.2 hw)) isIncrDiffeo_id
    (mul_zero _) rfl, ⟨inv_mul_cancel₀ hw.ne', fun i =>
      ⟨hmove i false T.height (congrArg (·.2.2) (hend i false)) (by simp [ρ, hh.ne', ht4]),
        hmove i true 0 (congrArg (·.2.2) (hend i true)) (by simp [ρ, hb4])⟩⟩,
    (T.freeEndIsotopic_xShear hχ).trans (isotopic_rescale _ _ _ _ _).freeEndIsotopic⟩

end FramedTangleB

end
