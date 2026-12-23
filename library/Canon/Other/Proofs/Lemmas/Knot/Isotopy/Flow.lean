import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Knot.Move
import Mathlib.Analysis.ODE.Gronwall

/-!
# Isotopies from vector fields, and conjugated isotopies

A smooth field of compact support flows space by an ambient isotopy that fixes the zeros of the
field and keeps the zero sets of functions whose derivative along the field they bound. An isotopy
of a model is carried to the image of the model by conjugation.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff NNReal

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A function on the line whose derivative it bounds vanishes everywhere once it vanishes
somewhere. -/
lemma eq_zero_of_abs_deriv_le_mul {f f' : ℝ → ℝ} {M : ℝ} (hf : ∀ u, HasDerivAt f (f' u) u)
    (hM : ∀ u, |f' u| ≤ M * |f u|) {a : ℝ} (ha : f a = 0) (b : ℝ) : f b = 0 := by
  have key : ∀ {g g' : ℝ → ℝ}, (∀ u, HasDerivAt g (g' u) u) → (∀ u, |g' u| ≤ M * |g u|) →
      ∀ {a b : ℝ}, a ≤ b → g a = 0 → g b = 0 := fun {g g'} hg hg' {a b} hab h0 =>
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun u _ => (hg u).continuousAt.continuousWithinAt) (fun u _ => (hg u).hasDerivWithinAt) h0
      (fun u _ => by simpa using hg' u) b (right_mem_Icc.2 hab)
  rcases le_total a b with h | h
  · exact key hf hM h ha
  · have h' : ∀ u, HasDerivAt (fun u => f (-u)) (-f' (-u)) u := fun u =>
      ((hf (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
    simpa using key h' (fun u => by simpa using hM (-u)) (neg_le_neg h) (a := -a) (b := -b)
      (by simpa using ha)

namespace AmbientIsotopy

/-- The isotopy of the model carried by the end of another isotopy. -/
def conjEnd (Φ H : AmbientIsotopy) : AmbientIsotopy where
  toFun t x := Φ.toFun 1 (H.toFun t (Φ.invFun 1 x))
  invFun t x := Φ.toFun 1 (H.invFun t (Φ.invFun 1 x))
  smooth := (Φ.smooth_at 1).comp
    (H.smooth.comp (contDiff_fst.prodMk ((Φ.smooth_inv_at 1).comp contDiff_snd)))
  smooth_inv := (Φ.smooth_at 1).comp
    (H.smooth_inv.comp (contDiff_fst.prodMk ((Φ.smooth_inv_at 1).comp contDiff_snd)))
  left_inv t x := by rw [Φ.left_inv, H.left_inv, Φ.right_inv]
  right_inv t x := by rw [Φ.left_inv, H.right_inv, Φ.right_inv]
  map_zero x := by rw [H.map_zero, Φ.right_inv]

/-- The conjugated isotopy on the image of a point of the model. -/
lemma conjEnd_toFun (Φ H : AmbientIsotopy) (p : E3) :
    (Φ.conjEnd H).toFun 1 (Φ.toFun 1 p) = Φ.toFun 1 (H.toFun 1 p) := by
  show Φ.toFun 1 _ = _
  rw [Φ.left_inv]

/-- The conjugated isotopy fixes the points outside the image of the moved set. -/
lemma conjEnd_toFun_of_notMem {Φ H : AmbientIsotopy} {U : Set E3}
    (hH : ∀ p ∉ U, H.toFun 1 p = p) {x : E3} (hx : x ∉ Φ.toFun 1 '' U) :
    (Φ.conjEnd H).toFun 1 x = x := by
  show Φ.toFun 1 (H.toFun 1 (Φ.invFun 1 x)) = x
  rw [hH _ fun h => hx ⟨_, h, Φ.right_inv 1 x⟩, Φ.right_inv]

/-- `ψ` flows space along the field `V`. -/
def FlowsAlong (ψ : AmbientIsotopy) (V : E3 → E3) : Prop :=
  ∀ x t, HasDerivAt (fun u => ψ.toFun u x) (V (ψ.toFun t x)) t

/-- A smooth field of compact support has a flow. -/
theorem exists_flowsAlong {V : E3 → E3} (hV : ContDiff ℝ ∞ V) (hV' : HasCompactSupport V) :
    ∃ ψ : AmbientIsotopy, ψ.FlowsAlong V ∧ ∀ t x, ψ.invFun t x = ψ.toFun (-t) x := by
  obtain ⟨B, hB⟩ := hV'.exists_bound_of_continuous hV.continuous
  obtain ⟨K, hK⟩ := (hV.of_le (by simp) : ContDiff ℝ 1 V).lipschitzWith_of_hasCompactSupport
    hV' one_ne_zero
  obtain ⟨Φ, hΦs, hΦ0, hΦa, hΦ⟩ :=
    exists_smoothFlow hK (L := ⟨B, (norm_nonneg _).trans (hB 0)⟩) (fun x => hB x) hV
  exact ⟨.ofFlow Φ hΦs hΦ0 fun s t x => (hΦa s t x).symm, hΦ, fun _ _ => rfl⟩

variable {ψ : AmbientIsotopy} {V : E3 → E3}

/-- The flow fixes the zeros of the field. -/
lemma FlowsAlong.toFun_eq_self (hψ : ψ.FlowsAlong V) (hV : ContDiff ℝ ∞ V)
    (hV' : HasCompactSupport V) {x : E3} (hx : V x = 0) (t : ℝ) : ψ.toFun t x = x := by
  obtain ⟨K, hK⟩ := (hV.of_le (by simp) : ContDiff ℝ 1 V).lipschitzWith_of_hasCompactSupport
    hV' one_ne_zero
  exact congrFun (integralCurve_unique hK (δ := fun _ => x) (hψ x)
    (fun u => by simpa [hx] using hasDerivAt_const u x) (t₀ := 0) (ψ.map_zero x)) t

/-- The flow keeps the zero set of a function that bounds its derivative along the field. -/
lemma FlowsAlong.eq_zero_iff (hψ : ψ.FlowsAlong V) {h : E3 → ℝ} (hh : Differentiable ℝ h) {M : ℝ}
    (hM : ∀ p, |fderiv ℝ h p (V p)| ≤ M * |h p|) (t : ℝ) (x : E3) :
    h (ψ.toFun t x) = 0 ↔ h x = 0 := by
  have hd : ∀ u, HasDerivAt (fun u => h (ψ.toFun u x))
      (fderiv ℝ h (ψ.toFun u x) (V (ψ.toFun u x))) u := fun u =>
    (hh _).hasFDerivAt.comp_hasDerivAt u (hψ x u)
  constructor <;> intro h0
  · simpa [ψ.map_zero] using eq_zero_of_abs_deriv_le_mul hd (fun u => hM _) (a := t) h0 0
  · exact eq_zero_of_abs_deriv_le_mul hd (fun u => hM _) (a := 0)
      (by simpa [ψ.map_zero] using h0) t

end AmbientIsotopy

end Canon
