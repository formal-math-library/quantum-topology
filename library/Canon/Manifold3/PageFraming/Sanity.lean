/-
Tests for the page framing of a binding.
-/
import Canon.Lemmas.Manifold3.SphereBook
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.PageFramedBook
import Canon.Manifold3.Contact
import Canon.Manifold3.PageFraming
import Mathlib.Tactic

/-!
# Tests for the page framing

* The untwisted tube frames the great circle of the three-sphere by the disc pages; the tubes
  twisted by a non-zero number of turns do not.
* In a page framed tube each parallel lies in the page of angle zero, and the meridian runs once
  through all pages.
* The angle of a fibration frames the binding in one way only: seen in one page framed tube, the
  push-offs of another do not turn about the core.
* On a closed manifold a submersion of the complement of a link to the circle is an open book
  exactly when some positive tube is page framed.
* Surgery on a connected binding along the page framing gives a manifold fibred over the circle.
-/

noncomputable section

namespace Manifold3

namespace PageFramingSanity

open scoped Manifold ContDiff
open Set Manifold3.ContactSanity Knot.SphereTube

/-- The angle of the open book with disc pages on the tubes of the great circle. -/
theorem pageAngle_tube (k : ℤ) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    pageAngle (Knot.SphereTube.tubeMap k (t, w)) = twist k (t, w) / (‖w‖ : ℂ) := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  unfold pageAngle
  rw [coe_tubeMap]
  have hρ := (rho_pos (t, w)).ne'
  have e : ∀ j, tubeFun k (t, w) j = (rho (t, w))⁻¹ *
      ![Real.cos t, Real.sin t, (twist k (t, w)).re, (twist k (t, w)).im] j := fun j => by
    fin_cases j <;> simp [tubeFun]
  rw [e 2, e 3]
  have hsq : Real.sqrt (((rho (t, w))⁻¹ *
        ![Real.cos t, Real.sin t, (twist k (t, w)).re, (twist k (t, w)).im] 2) ^ 2 +
      ((rho (t, w))⁻¹ *
        ![Real.cos t, Real.sin t, (twist k (t, w)).re, (twist k (t, w)).im] 3) ^ 2) =
      (rho (t, w))⁻¹ * ‖w‖ := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity)
      (mul_nonneg (inv_nonneg.2 (rho_pos _).le) (norm_nonneg _)), mul_pow _ ‖w‖]
    simp
    rw [mul_pow, mul_pow, ← mul_add, twist_re_sq_add_im_sq, inv_pow]
  rw [hsq]
  apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im] <;> field_simp

/-- Example: the untwisted tube frames the great circle by the disc pages. -/
theorem isPageFramed_sphere : IsPageFramed greatCircle pageAngle (tube 0) := fun i t w hw => by
  refine (pageAngle_tube 0 t hw).trans ?_
  simp [twist]

/-- Non-example: a tube twisted by a non-zero number of turns is not page framed. -/
theorem not_isPageFramed_twisted {k : ℤ} (hk : k ≠ 0) :
    ¬ IsPageFramed greatCircle pageAngle (tube k) := fun h => by
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
  have h1 := (pageAngle_tube k (Real.pi / k) (w := (1 : ℂ)) one_ne_zero).symm.trans
    (h 0 (Real.pi / k) 1 one_ne_zero)
  rw [twist, Complex.ofReal_div, Complex.ofReal_intCast, mul_div_cancel₀ _ hk',
    Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-- In a page framed tube the parallel lies in the page of angle zero and the meridian meets the
page of each angle `θ` at the parameter `θ`. -/
theorem isPageFramed_curves {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
    {T : Knot.Tube L} (h : IsPageFramed L π T) (i : Fin n) (t θ : ℝ) :
    π (T i (t, 1)) = 1 ∧ π (T.meridian i 0 θ) = Complex.exp (θ * Complex.I) := by
  refine ⟨(h i t 1 one_ne_zero).trans (by simp), ?_⟩
  refine (h i 0 _ (Complex.exp_ne_zero _)).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I]
  simp

/-- The pages determine the framing: where the push-offs of a page framed tube run in another one,
their disc coordinate is a positive number, so they do not turn about the core. -/
theorem disc_coordinate_pos {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
    {T T' : Knot.Tube L} (h : IsPageFramed L π T) (h' : IsPageFramed L π T') {i : Fin n} {t s r : ℝ}
    {w : ℂ} (hr : 0 < r) (hw : T' i (t, r) = T i (s, w)) : w = ‖w‖ ∧ w ≠ 0 := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0, T.core, ← T'.core] at hw
    exact hr' (T'.disc_eq_of_apply_eq hw)
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0)
  have e := (h' i t r hr').symm.trans ((congrArg π hw).trans (h i s w hw0))
  rw [Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr', eq_comm, div_eq_one_iff_eq hn] at e
  exact ⟨e, hw0⟩

/-- A smooth submersion of the complement of a link in a closed manifold to the unit circle is an
open book exactly when it frames the link by its level sets. -/
theorem isOpenBook_iff_exists_isPageFramed {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
    (hπ : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) :
    IsSupportingOpenBook.IsOpenBook o L π ↔
      ∃ T : Knot.Tube L, T.PreservesOrientation o ∧ IsPageFramed L π T :=
  ⟨fun h => h.2.2, fun ⟨_, hT, hf⟩ => FurtherTheorems.ZeroSurgery.isOpenBook_of_isPageFramed hT hπ hf⟩

/-- Surgery on the connected binding of an open book, framed by the pages, gives a manifold fibred
over the circle by the capped pages. -/
theorem nonempty_bindingSurgery {X : FloerAnalysis.BasedThreeManifold}
    {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}
    (hπ : IsSupportingOpenBook.IsOpenBook X.orientation K π) (hw : X.basepoint ∉ range (K 0)) :
    Nonempty (HeegaardFloer.BindingSurgery X K π) :=
  FurtherProofs.ContactClass.nonempty_bindingSurgery hπ hw

end PageFramingSanity

end Manifold3

end
