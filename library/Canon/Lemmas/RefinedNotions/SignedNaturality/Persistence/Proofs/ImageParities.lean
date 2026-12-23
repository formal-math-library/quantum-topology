/-
The parities of common points after diffeomorphisms that preserve orientation.
-/
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.Relocation
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.MovingCrossings
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyTriangles

/-!
# Parities of images

The parity of a common point of two tori counts the negative crossings of their circles.  So a
diffeomorphism that preserves orientation keeps it, and a generator of a diagram has one parity on
all marked surfaces.

## Main results

* `RefinedNotions.SignedNaturality.floor_crossingFrame_image`: the angles of an image.
* `RefinedNotions.SignedNaturality.endParity_crossingFrame_image`: the parity of an image.
* `RefinedNotions.SignedNaturality.parity_markedPoint`: the parity on a marked surface.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.SymFamily
open FarFloer.Signs FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerTheory.GradingDefect (velocity_comp_of_ne_zero)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Numbers in one half plane have arguments in one half turn. -/
theorem floor_arg_div_pi_eq {z w : ℂ} (h : 0 < z.im * w.im) :
    ⌊z.arg / Real.pi⌋ = ⌊w.arg / Real.pi⌋ := by
  have key : ∀ z : ℂ, (0 < z.im → ⌊z.arg / Real.pi⌋ = 0) ∧
      (z.im < 0 → ⌊z.arg / Real.pi⌋ = -1) := by
    refine fun z => ⟨fun hz => Int.floor_eq_iff.2 ?_, fun hz => Int.floor_eq_iff.2 ?_⟩
    · have h0 := Complex.arg_nonneg_iff.2 hz.le
      have h1 : z.arg < Real.pi := (Complex.arg_le_pi z).lt_of_ne fun e =>
        hz.ne' (Complex.arg_eq_pi_iff.1 e).2
      simp only [Int.cast_zero, zero_add]
      exact ⟨div_nonneg h0 Real.pi_pos.le, (div_lt_one Real.pi_pos).2 h1⟩
    · have h0 := Complex.arg_neg_iff.2 hz
      have h1 := Complex.neg_pi_lt_arg z
      push_cast
      rw [le_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
      constructor <;> linarith
  rcases mul_pos_iff.1 h with h | h
  · rw [(key z).1 h.1, (key w).1 h.2]
  · rw [(key z).2 h.1, (key w).2 h.2]

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {h : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'} {a b : Fin d → Circle → S}

/-- The imaginary part of a quotient of two vectors after a map that preserves orientation. -/
theorem im_map_div_map_mul_pos {L : ℂ →L[ℝ] ℂ} (hL : 0 < L.det) {z w : ℂ} (h : (z / w).im ≠ 0) :
    0 < (L z / L w).im * (z / w).im := by
  have key : ∀ z w : ℂ, (z / w).im = (starRingEnd ℂ w * z).im / Complex.normSq w := fun z w => by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, mul_comm z, Complex.im_mul_ofReal,
      div_eq_mul_inv]
  rw [key] at h
  have h0 := left_ne_zero_of_mul (div_eq_mul_inv (_ : ℝ) _ ▸ h)
  have hw : w ≠ 0 := by
    rintro rfl
    simp at h0
  have hLw : L w ≠ 0 := fun e => by
    have := im_conj_map_mul L w z
    rw [e, map_zero, zero_mul, Complex.zero_im] at this
    exact mul_ne_zero hL.ne' h0 this.symm
  rw [key, key, im_conj_map_mul, div_mul_div_comm, mul_assoc]
  exact div_pos (mul_pos hL (mul_self_pos.2 h0))
    (mul_pos (Complex.normSq_pos.2 hLw) (Complex.normSq_pos.2 hw))

section Image

variable (ho : IsOrientationPreservingOn h univ) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  (ha' : IsCurveFamily fun k => h ∘ a k) (hb' : IsCurveFamily fun k => h ∘ b k) (hab : Crosses a b)
  {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
include ho ha hb ha' hb' hab hx

/-- **The angles of a common point** and of its image under a diffeomorphism that preserves
orientation are in the same half turns. -/
theorem floor_crossingFrame_image (k : Fin d) :
    ⌊(crossingFrame (fun k => h ∘ a k) (fun k => h ∘ b k) (symmetricHomeomorph h x)).1 k /
      Real.pi⌋ = ⌊(crossingFrame a b x).1 k / Real.pi⌋ := by
  have hm : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h := h.contMDiff.mdifferentiable (by simp)
  have hπ := crossingPerm_image ha hb ha' hb' hx
  have key : 0 < (crossingRatio (fun k => h ∘ a k) (fun k => h ∘ b k)
      (symmetricHomeomorph h x) k).im * (crossingRatio a b x k).im := by
    have e := crossingPerm_spec ha hb hx ((crossingPerm a b x).symm k)
    rw [Equiv.apply_symm_apply] at e
    have hL : ∀ p, p = a k (Orientation.torusParam a x k) → ∀ v : ℂ,
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p v) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (a k (Orientation.torusParam a x k)) v := by
      rintro p rfl v
      rfl
    rw [crossingRatio, hπ, torusParam_image ha ha' hx.1, torusParam_image hb hb' hx.2,
      velocity_comp_of_ne_zero hm (ha.continuous k) (ha.velocity_ne_zero k _),
      velocity_comp_of_ne_zero hm (hb.continuous _) (hb.velocity_ne_zero _ _)]
    refine Eq.subst (motive := fun v : ℂ => 0 < (_ / v).im * _) (hL _ e _).symm
      (im_map_div_map_mul_pos (ho _ (mem_univ _)) (im_crossingRatio_ne_zero ha hb hab hx k))
  change ⌊Complex.arg (evenSign _ k * crossingRatio _ _ _ k) / Real.pi⌋ =
    ⌊Complex.arg (evenSign _ k * crossingRatio _ _ _ k) / Real.pi⌋
  rw [hπ]
  refine floor_arg_div_pi_eq ?_
  rcases evenSign_eq_or (crossingPerm a b x) k with h | h <;> simpa [h] using key

/-- **The parity of a common point** is that of its image under a diffeomorphism that preserves
orientation. -/
theorem endParity_crossingFrame_image :
    endParity (crossingFrame (fun k => h ∘ a k) (fun k => h ∘ b k) (symmetricHomeomorph h x)).1 =
      endParity (crossingFrame a b x).1 :=
  congrArg (fun n : ℤ => (n : ZMod 2)) (Finset.sum_congr rfl fun k _ =>
    floor_crossingFrame_image ho ha hb ha' hb' hab hx k)

end Image

variable {N : ℕ} {M : MultiDiagram N} {i j : Fin N}

/-- **The parity of a generator** is the same on all marked surfaces. -/
theorem parity_markedPoint (X : MarkedSurface M.Surface) (hij : i ≠ j) (x : M.Generator i j) :
    (absoluteRule X.Carrier M.d).parity ((markedMulti M X).curve i) ((markedMulti M X).curve j)
      (markedPoint M X i j x) = (absoluteRule M.Surface M.d).parity (M.curve i) (M.curve j) x :=
  endParity_crossingFrame_image X.isOrientationPreservingOn (M.isCurveFamily_curve i)
    (M.isCurveFamily_curve j) ((markedMulti M X).isCurveFamily_curve i)
    ((markedMulti M X).isCurveFamily_curve j) (M.transverse i j hij) x.2

end RefinedNotions.SignedNaturality
