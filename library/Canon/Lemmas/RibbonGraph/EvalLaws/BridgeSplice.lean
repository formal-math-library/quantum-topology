/-
The bridge of a mark near the two bases: the spliced curves of the two legs.
-/
import Canon.Lemmas.RibbonGraph.Tail.StrandsFigure

/-!
# The bridge near the bases

Let `ℓ₀` and `ℓ₁` be a leg of the bottom base and a leg of the top base of a coupon of a diagram
with a system of tails. Near the bottom base the bridge of `ℓ₀` and `ℓ₁` is the spliced curve of
`ℓ₀`, in the time `η / legSpeed ℓ₀`, and near the top base it is the spliced curve of `ℓ₁`, in
the time `(1 - η) / legSpeed ℓ₁`. So the jets of the spliced curves there are jets of the
bridge.

## Main results

* `RibbonGraphB.Diagram.TailSystem.bridge_eq_splice_bottom`,
  `RibbonGraphB.Diagram.TailSystem.bridge_eq_splice_top`: the bridge near the bases.
* `RibbonGraphB.Diagram.TailSystem.jetSet_splice_eq_bridgeJets_bottom`,
  `RibbonGraphB.Diagram.TailSystem.jetSet_splice_eq_bridgeJets_top`: the jets of the spliced
  curves of the two legs are the jets of the bridge.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The product of the signs of two truth values is the sign of their equality. -/
theorem outward_mul_outward (a b : Bool) : outward a * outward b = outward (a == b) := by
  cases a <;> cases b <;> simp [outward]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

namespace TailSystem

variable {D : Diagram A B} (τ : D.TailSystem) {δ : ℝ} {c : Fin D.graph.coupons}

/-! ### The continuations of the legs near the bases -/

/-- The continuation of a leg of the bottom base starts as the vertical line of the chart
through the point where the leg is attached. -/
theorem cont_bottom_of_le (i : Fin (D.graph.legs c false).length) {t : ℝ}
    (ht : τ.legSpeed ⟨c, false, i⟩ * t ≤ (τ c).turnSize) :
    τ.cont ⟨c, false, i⟩ t =
      (τ c).chart (D.legX ⟨c, false, i⟩, τ.legSpeed ⟨c, false, i⟩ * t) := by
  have h := τ.le_turnHeight i
  rw [cont, legCurve_bottom, turnCurve_of_le (τ c).turnSize_pos (by linarith)]

/-- The framing of the continuation of a leg of the bottom base near the base. -/
theorem contFrame_bottom_of_le (i : Fin (D.graph.legs c false).length) {t : ℝ}
    (ht : τ.legSpeed ⟨c, false, i⟩ * t ≤ (τ c).turnSize) :
    τ.contFrame ⟨c, false, i⟩ t =
      chartNormal (τ c).chart (D.legX ⟨c, false, i⟩, τ.legSpeed ⟨c, false, i⟩ * t) := by
  have h := τ.le_turnHeight i
  rw [contFrame, legCurve_bottom, turnCurve_of_le (τ c).turnSize_pos (by linarith)]

/-- The continuation of a leg of the top base starts as the vertical line of the chart through
the point where the leg is attached. -/
theorem cont_top_of_le (j : Fin (D.graph.legs c true).length) {t : ℝ}
    (ht : τ.legSpeed ⟨c, true, j⟩ * t ≤ 1 / 3) :
    τ.cont ⟨c, true, j⟩ t =
      (τ c).chart (D.legX ⟨c, true, j⟩, 1 - τ.legSpeed ⟨c, true, j⟩ * t) := by
  rw [cont, legCurve_top, shiftCurve_of_le ht]

/-- The framing of the continuation of a leg of the top base near the base. -/
theorem contFrame_top_of_le (j : Fin (D.graph.legs c true).length) {t : ℝ}
    (ht : τ.legSpeed ⟨c, true, j⟩ * t ≤ 1 / 3) :
    τ.contFrame ⟨c, true, j⟩ t =
      chartNormal (τ c).chart (D.legX ⟨c, true, j⟩, 1 - τ.legSpeed ⟨c, true, j⟩ * t) := by
  rw [contFrame, legCurve_top, shiftCurve_of_le ht]

/-! ### The bridge near the bases -/

variable (i : Fin (D.graph.legs c false).length) (j : Fin (D.graph.legs c true).length)

/-- **The bridge near the bottom base** is the spliced curve of the bottom leg. -/
theorem bridge_eq_splice_bottom (hδ : 0 < δ) {η : ℝ} (h1 : η ≤ (τ c).turnSize)
    (h2 : η ≤ 1 - 2 * δ * τ.legSpeed ⟨c, true, j⟩) :
    τ.bridge δ ⟨c, false, i⟩ ⟨c, true, j⟩ η =
      τ.splice δ ⟨c, false, i⟩ (η / τ.legSpeed ⟨c, false, i⟩) := by
  have hsp₀ := τ.legSpeed_pos ⟨c, false, i⟩
  have hsp₁ := τ.legSpeed_pos ⟨c, true, j⟩
  have hη : τ.legSpeed ⟨c, false, i⟩ * (η / τ.legSpeed ⟨c, false, i⟩) = η :=
    mul_div_cancel₀ _ hsp₀.ne'
  have h3 : smoothStep δ (2 * δ) ((1 - η) / τ.legSpeed ⟨c, true, j⟩) = 1 :=
    smoothStep_of_ge (by linarith) (by rw [le_div_iff₀ hsp₁]; linarith)
  rw [bridge, splice, τ.cont_bottom_of_le i (by rw [hη]; exact h1), hη,
    chordCol_of_le (h1.trans ((τ c).turnSize_le.trans (by norm_num))), h3, sub_self, zero_smul,
    add_zero, sub_smul, one_smul, smul_sub, smul_sub]
  abel

/-- The framing of the bridge near the bottom base is the framing of the spliced curve of the
bottom leg. -/
theorem bridgeFrame_eq_spliceFrame_bottom (hδ : 0 < δ) {η : ℝ} (h1 : η ≤ (τ c).turnSize)
    (h2 : η ≤ 1 - 2 * δ * τ.legSpeed ⟨c, true, j⟩) :
    τ.bridgeFrame δ ⟨c, false, i⟩ ⟨c, true, j⟩ η =
      τ.spliceFrame δ ⟨c, false, i⟩ (η / τ.legSpeed ⟨c, false, i⟩) := by
  have hsp₀ := τ.legSpeed_pos ⟨c, false, i⟩
  have hsp₁ := τ.legSpeed_pos ⟨c, true, j⟩
  have hη : τ.legSpeed ⟨c, false, i⟩ * (η / τ.legSpeed ⟨c, false, i⟩) = η :=
    mul_div_cancel₀ _ hsp₀.ne'
  have h3 : smoothStep δ (2 * δ) ((1 - η) / τ.legSpeed ⟨c, true, j⟩) = 1 :=
    smoothStep_of_ge (by linarith) (by rw [le_div_iff₀ hsp₁]; linarith)
  rw [bridgeFrame, spliceFrame, τ.contFrame_bottom_of_le i (by rw [hη]; exact h1), hη,
    chordCol_of_le (h1.trans ((τ c).turnSize_le.trans (by norm_num))), h3, sub_self, zero_smul,
    add_zero, sub_smul, one_smul, smul_sub, smul_sub]
  abel

/-- **The bridge near the top base** is the spliced curve of the top leg, run backwards. -/
theorem bridge_eq_splice_top (hδ : 0 < δ) {η : ℝ} (h1 : 2 / 3 ≤ η)
    (h2 : 2 * δ * τ.legSpeed ⟨c, false, i⟩ ≤ η) :
    τ.bridge δ ⟨c, false, i⟩ ⟨c, true, j⟩ η =
      τ.splice δ ⟨c, true, j⟩ ((1 - η) / τ.legSpeed ⟨c, true, j⟩) := by
  have hsp₀ := τ.legSpeed_pos ⟨c, false, i⟩
  have hsp₁ := τ.legSpeed_pos ⟨c, true, j⟩
  have hη : τ.legSpeed ⟨c, true, j⟩ * ((1 - η) / τ.legSpeed ⟨c, true, j⟩) = 1 - η :=
    mul_div_cancel₀ _ hsp₁.ne'
  have h3 : smoothStep δ (2 * δ) (η / τ.legSpeed ⟨c, false, i⟩) = 1 :=
    smoothStep_of_ge (by linarith) (by rw [le_div_iff₀ hsp₀]; linarith)
  rw [bridge, splice, τ.cont_top_of_le j (by rw [hη]; linarith), hη, chordCol_of_ge h1, h3,
    sub_self, zero_smul, add_zero, sub_sub_cancel, sub_smul, one_smul, smul_sub, smul_sub]
  abel

/-- The framing of the bridge near the top base is the framing of the spliced curve of the top
leg. -/
theorem bridgeFrame_eq_spliceFrame_top (hδ : 0 < δ) {η : ℝ} (h1 : 2 / 3 ≤ η)
    (h2 : 2 * δ * τ.legSpeed ⟨c, false, i⟩ ≤ η) :
    τ.bridgeFrame δ ⟨c, false, i⟩ ⟨c, true, j⟩ η =
      τ.spliceFrame δ ⟨c, true, j⟩ ((1 - η) / τ.legSpeed ⟨c, true, j⟩) := by
  have hsp₀ := τ.legSpeed_pos ⟨c, false, i⟩
  have hsp₁ := τ.legSpeed_pos ⟨c, true, j⟩
  have hη : τ.legSpeed ⟨c, true, j⟩ * ((1 - η) / τ.legSpeed ⟨c, true, j⟩) = 1 - η :=
    mul_div_cancel₀ _ hsp₁.ne'
  have h3 : smoothStep δ (2 * δ) (η / τ.legSpeed ⟨c, false, i⟩) = 1 :=
    smoothStep_of_ge (by linarith) (by rw [le_div_iff₀ hsp₀]; linarith)
  rw [bridgeFrame, spliceFrame, τ.contFrame_top_of_le j (by rw [hη]; linarith), hη,
    chordCol_of_ge h1, h3, sub_self, zero_smul, add_zero, sub_sub_cancel, sub_smul, one_smul,
    smul_sub, smul_sub]
  abel

/-! ### The jets of the bridge near the bases -/

/-- **The jets of the spliced curve of the bottom leg are jets of the bridge**, at the height
`legSpeed ℓ₀ * t` of the chart, as long as the continuation of the leg is vertical and the
top leg is not felt. -/
theorem jetSet_splice_eq_bridgeJets_bottom (hδ : 0 < δ) {t : ℝ}
    (h1 : τ.legSpeed ⟨c, false, i⟩ * t < (τ c).turnSize)
    (h2 : τ.legSpeed ⟨c, false, i⟩ * t < 1 - 2 * δ * τ.legSpeed ⟨c, true, j⟩) :
    jetSet (τ.splice δ ⟨c, false, i⟩) (τ.spliceFrame δ ⟨c, false, i⟩)
        (outward (D.graph.dir (D.graph.legEnd ⟨c, false, i⟩).1) *
          outward (D.graph.legEnd ⟨c, false, i⟩).2)
        (D.colouring.ribbon (D.graph.legEnd ⟨c, false, i⟩).1) t =
      τ.bridgeJets δ ⟨c, false, i⟩ ⟨c, true, j⟩ (τ.legSpeed ⟨c, false, i⟩ * t) := by
  have hsp₀ := τ.legSpeed_pos ⟨c, false, i⟩
  have ht : τ.legSpeed ⟨c, false, i⟩ * t / τ.legSpeed ⟨c, false, i⟩ = t :=
    mul_div_cancel_left₀ _ hsp₀.ne'
  have hev : τ.bridge δ ⟨c, false, i⟩ ⟨c, true, j⟩ =ᶠ[𝓝 (τ.legSpeed ⟨c, false, i⟩ * t)]
      fun η => τ.splice δ ⟨c, false, i⟩ (η / τ.legSpeed ⟨c, false, i⟩) := by
    filter_upwards [Iio_mem_nhds h1, Iio_mem_nhds h2] with η hη1 hη2
    exact τ.bridge_eq_splice_bottom i j hδ (mem_Iio.1 hη1).le (mem_Iio.1 hη2).le
  have hd : HasDerivAt (fun η => τ.splice δ ⟨c, false, i⟩ (η / τ.legSpeed ⟨c, false, i⟩))
      ((τ.legSpeed ⟨c, false, i⟩)⁻¹ • deriv (τ.splice δ ⟨c, false, i⟩) t)
      (τ.legSpeed ⟨c, false, i⟩ * t) := by
    have h3 : HasDerivAt (τ.splice δ ⟨c, false, i⟩) (deriv (τ.splice δ ⟨c, false, i⟩) t)
        (τ.legSpeed ⟨c, false, i⟩ * t / τ.legSpeed ⟨c, false, i⟩) := by
      rw [ht]
      exact ((τ.contDiff_splice δ _).differentiable (by simp) t).hasDerivAt
    have h4 : HasDerivAt (fun η : ℝ => η / τ.legSpeed ⟨c, false, i⟩)
        (τ.legSpeed ⟨c, false, i⟩)⁻¹ (τ.legSpeed ⟨c, false, i⟩ * t) := by
      simpa using (hasDerivAt_id (τ.legSpeed ⟨c, false, i⟩ * t)).div_const
        (τ.legSpeed ⟨c, false, i⟩)
    exact HasDerivAt.scomp (τ.legSpeed ⟨c, false, i⟩ * t)
      (h := fun η : ℝ => η / τ.legSpeed ⟨c, false, i⟩) h3 h4
  have hdb : deriv (τ.bridge δ ⟨c, false, i⟩ ⟨c, true, j⟩) (τ.legSpeed ⟨c, false, i⟩ * t) =
      (τ.legSpeed ⟨c, false, i⟩)⁻¹ • deriv (τ.splice δ ⟨c, false, i⟩) t := by
    rw [hev.deriv_eq, hd.deriv]
  have h := jetSet_eq_of_deriv_eq (k := τ.legSpeed ⟨c, false, i⟩) (σ := 1)
    (ε := outward (D.graph.dir (D.graph.legEnd ⟨c, false, i⟩).1) *
      outward (D.graph.legEnd ⟨c, false, i⟩).2)
    (D.colouring.ribbon (D.graph.legEnd ⟨c, false, i⟩).1)
    (show τ.splice δ ⟨c, false, i⟩ t = τ.bridge δ ⟨c, false, i⟩ ⟨c, true, j⟩
        (τ.legSpeed ⟨c, false, i⟩ * t) by
      rw [τ.bridge_eq_splice_bottom i j hδ h1.le h2.le, ht])
    (show τ.spliceFrame δ ⟨c, false, i⟩ t = τ.bridgeFrame δ ⟨c, false, i⟩ ⟨c, true, j⟩
        (τ.legSpeed ⟨c, false, i⟩ * t) by
      rw [τ.bridgeFrame_eq_spliceFrame_bottom i j hδ h1.le h2.le, ht])
    (by rw [hdb, mul_one, smul_smul, mul_inv_cancel₀ hsp₀.ne', one_smul]) hsp₀ (one_mul 1)
  rw [mul_one] at h
  rw [bridgeJets, ← outward_mul_outward]
  exact h

/-- **The jets of the spliced curve of the top leg are jets of the bridge**, at the height
`1 - legSpeed ℓ₁ * t` of the chart, as long as the continuation of the leg is vertical and the
bottom leg is not felt; here the two ribbons have the same colour and pass the coupon in the
same direction, as at a mark. -/
theorem jetSet_splice_eq_bridgeJets_top (hδ : 0 < δ) {t : ℝ}
    (h1 : τ.legSpeed ⟨c, true, j⟩ * t < 1 / 3)
    (h2 : 2 * δ * τ.legSpeed ⟨c, false, i⟩ < 1 - τ.legSpeed ⟨c, true, j⟩ * t)
    (hdir : (D.graph.dir (D.graph.legEnd ⟨c, false, i⟩).1 == (D.graph.legEnd ⟨c, false, i⟩).2) =
      !(D.graph.dir (D.graph.legEnd ⟨c, true, j⟩).1 == (D.graph.legEnd ⟨c, true, j⟩).2))
    (hcol : D.colouring.ribbon (D.graph.legEnd ⟨c, true, j⟩).1 =
      D.colouring.ribbon (D.graph.legEnd ⟨c, false, i⟩).1) :
    jetSet (τ.splice δ ⟨c, true, j⟩) (τ.spliceFrame δ ⟨c, true, j⟩)
        (outward (D.graph.dir (D.graph.legEnd ⟨c, true, j⟩).1) *
          outward (D.graph.legEnd ⟨c, true, j⟩).2)
        (D.colouring.ribbon (D.graph.legEnd ⟨c, true, j⟩).1) t =
      τ.bridgeJets δ ⟨c, false, i⟩ ⟨c, true, j⟩ (1 - τ.legSpeed ⟨c, true, j⟩ * t) := by
  have hsp₁ := τ.legSpeed_pos ⟨c, true, j⟩
  have ht : (1 - (1 - τ.legSpeed ⟨c, true, j⟩ * t)) / τ.legSpeed ⟨c, true, j⟩ = t := by
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ hsp₁.ne']
  have hev : τ.bridge δ ⟨c, false, i⟩ ⟨c, true, j⟩ =ᶠ[𝓝 (1 - τ.legSpeed ⟨c, true, j⟩ * t)]
      fun η => τ.splice δ ⟨c, true, j⟩ ((1 - η) / τ.legSpeed ⟨c, true, j⟩) := by
    filter_upwards [Ioi_mem_nhds (show (2 : ℝ) / 3 < 1 - τ.legSpeed ⟨c, true, j⟩ * t by linarith),
      Ioi_mem_nhds h2] with η hη1 hη2
    exact τ.bridge_eq_splice_top i j hδ (mem_Ioi.1 hη1).le (mem_Ioi.1 hη2).le
  have hd : HasDerivAt (fun η => τ.splice δ ⟨c, true, j⟩ ((1 - η) / τ.legSpeed ⟨c, true, j⟩))
      ((-(τ.legSpeed ⟨c, true, j⟩)⁻¹) • deriv (τ.splice δ ⟨c, true, j⟩) t)
      (1 - τ.legSpeed ⟨c, true, j⟩ * t) := by
    have h3 : HasDerivAt (τ.splice δ ⟨c, true, j⟩) (deriv (τ.splice δ ⟨c, true, j⟩) t)
        ((1 - (1 - τ.legSpeed ⟨c, true, j⟩ * t)) / τ.legSpeed ⟨c, true, j⟩) := by
      rw [ht]
      exact ((τ.contDiff_splice δ _).differentiable (by simp) t).hasDerivAt
    have h4 : HasDerivAt (fun η : ℝ => (1 - η) / τ.legSpeed ⟨c, true, j⟩)
        (-(τ.legSpeed ⟨c, true, j⟩)⁻¹) (1 - τ.legSpeed ⟨c, true, j⟩ * t) := by
      simpa [neg_div] using ((hasDerivAt_id (1 - τ.legSpeed ⟨c, true, j⟩ * t)).const_sub
        1).div_const (τ.legSpeed ⟨c, true, j⟩)
    exact HasDerivAt.scomp (1 - τ.legSpeed ⟨c, true, j⟩ * t)
      (h := fun η : ℝ => (1 - η) / τ.legSpeed ⟨c, true, j⟩) h3 h4
  have hdb : deriv (τ.bridge δ ⟨c, false, i⟩ ⟨c, true, j⟩)
      (1 - τ.legSpeed ⟨c, true, j⟩ * t) =
      (-(τ.legSpeed ⟨c, true, j⟩)⁻¹) • deriv (τ.splice δ ⟨c, true, j⟩) t := by
    rw [hev.deriv_eq, hd.deriv]
  have hsign : outward (D.graph.dir (D.graph.legEnd ⟨c, false, i⟩).1 ==
      (D.graph.legEnd ⟨c, false, i⟩).2) =
      outward (D.graph.dir (D.graph.legEnd ⟨c, true, j⟩).1) *
        outward (D.graph.legEnd ⟨c, true, j⟩).2 * -1 := by
    rw [hdir, outward_mul_outward]
    cases (D.graph.dir (D.graph.legEnd ⟨c, true, j⟩).1 == (D.graph.legEnd ⟨c, true, j⟩).2) <;>
      simp [outward]
  have e : τ.legSpeed ⟨c, true, j⟩ * -1 * -(τ.legSpeed ⟨c, true, j⟩)⁻¹ = 1 := by
    field_simp
  have h := jetSet_eq_of_deriv_eq (k := τ.legSpeed ⟨c, true, j⟩) (σ := -1)
    (ε := outward (D.graph.dir (D.graph.legEnd ⟨c, true, j⟩).1) *
      outward (D.graph.legEnd ⟨c, true, j⟩).2)
    (D.colouring.ribbon (D.graph.legEnd ⟨c, true, j⟩).1)
    (show τ.splice δ ⟨c, true, j⟩ t = τ.bridge δ ⟨c, false, i⟩ ⟨c, true, j⟩
        (1 - τ.legSpeed ⟨c, true, j⟩ * t) by
      rw [τ.bridge_eq_splice_top i j hδ (by linarith) h2.le, ht])
    (show τ.spliceFrame δ ⟨c, true, j⟩ t = τ.bridgeFrame δ ⟨c, false, i⟩ ⟨c, true, j⟩
        (1 - τ.legSpeed ⟨c, true, j⟩ * t) by
      rw [τ.bridgeFrame_eq_spliceFrame_top i j hδ (by linarith) h2.le, ht])
    (by rw [hdb, smul_smul, e, one_smul]) hsp₁ (by norm_num)
  rw [bridgeJets, hsign, ← hcol]
  exact h

end TailSystem

end Diagram

end RibbonGraphB

end
