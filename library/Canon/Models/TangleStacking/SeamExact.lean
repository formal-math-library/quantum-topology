import Canon.Models.TangleStacking.InterchangeAnnuli

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- Below the middle plane, at a point that the lower map moves by the translation `n`, the seam
blend is the lower map. -/
theorem seamBlend_of_fix_low (f f' : ℝ × ℝ → ℝ) (n : ℝ) {η : ℝ} (hη : 0 < η) {h x : ℝ}
    (hh : h ≤ 1 / 2) (hfix : f (x, 2 * h) = x + n) :
    seamBlend f f' n η (x, h) = f (x, 2 * h) := by
  rw [seamBlend_of_le_half f f' n hη hh x, hfix]
  ring

/-- Above the middle plane, at a point that the upper map moves by the translation `n`, the seam
blend is the upper map. -/
theorem seamBlend_of_fix_high (f f' : ℝ × ℝ → ℝ) (n : ℝ) {η : ℝ} (hη : 0 < η) {h x : ℝ}
    (hh : 1 / 2 ≤ h) (hfix : f' (x, 2 * h - 1) = x + n) :
    seamBlend f f' n η (x, h) = f' (x, 2 * h - 1) := by
  rw [seamBlend_of_half_le f f' n hη hh x, hfix]
  ring

/-- A point of the lower factor, placed through the stacking, at which the lower map moves by the
translation of the seam blend, is carried by the level map exactly to the point placed by the
lower map. -/
theorem levelMap_lowPlace_of_fix {T T' TT : RibbonTangle Lab} {P f f' φ : ℝ × ℝ → ℝ}
    {η n : ℝ} (hη : 0 < η) (hTT : T.IsStacking T' TT)
    (eTT : ∀ X, φ (P ((TT.toFun X).1, (TT.toFun X).2.2), (TT.toFun X).2.2) =
      seamBlend f f' n η ((TT.toFun X).1, (TT.toFun X).2.2))
    (W : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I))
    (hfix : f ((T.toFun W).1, (T.toFun W).2.2) = (T.toFun W).1 + n) :
    levelMap φ (lowPlace (fun q => P (q.1, q.2 / 2)) (T.toFun W)) = lowPlace f (T.toFun W) := by
  obtain ⟨X, hX, -⟩ := exists_labelled_of_placed
    (m := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 / 2)) (fun q hq => hTT.1 (Or.inl hq)) W
  have e := eTT X
  rw [hX] at e
  have h1 := (T.mem_Icc W).2
  have hfix' : f ((T.toFun W).1, 2 * ((T.toFun W).2.2 / 2)) = (T.toFun W).1 + n := by
    rw [show 2 * ((T.toFun W).2.2 / 2) = (T.toFun W).2.2 by ring]
    exact hfix
  simp only [lowPlace, levelMap]
  rw [e, seamBlend_of_fix_low f f' n hη (by linarith) hfix',
    show 2 * ((T.toFun W).2.2 / 2) = (T.toFun W).2.2 by ring]

/-- A point of the upper factor, placed through the stacking, at which the upper map moves by the
translation of the seam blend, is carried by the level map exactly to the point placed by the
upper map. -/
theorem levelMap_highPlace_of_fix {T T' TT : RibbonTangle Lab} {P f f' φ : ℝ × ℝ → ℝ}
    {η n : ℝ} (hη : 0 < η) (hTT : T'.IsStacking T TT)
    (eTT : ∀ X, φ (P ((TT.toFun X).1, (TT.toFun X).2.2), (TT.toFun X).2.2) =
      seamBlend f f' n η ((TT.toFun X).1, (TT.toFun X).2.2))
    (W : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I))
    (hfix : f' ((T.toFun W).1, (T.toFun W).2.2) = (T.toFun W).1 + n) :
    levelMap φ (highPlace (fun q => P (q.1, (1 + q.2) / 2)) (T.toFun W)) =
      highPlace f' (T.toFun W) := by
  obtain ⟨X, hX, -⟩ := exists_labelled_of_placed
    (m := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (1 + p.2.2) / 2)) (fun q hq => hTT.1 (Or.inr hq)) W
  have e := eTT X
  rw [hX] at e
  have h0 := (T.mem_Icc W).1
  have hfix' : f' ((T.toFun W).1, 2 * ((1 + (T.toFun W).2.2) / 2) - 1) =
      (T.toFun W).1 + n := by
    rw [show 2 * ((1 + (T.toFun W).2.2) / 2) - 1 = (T.toFun W).2.2 by ring]
    exact hfix
  simp only [highPlace, levelMap]
  rw [e, seamBlend_of_fix_high f f' n hη (by linarith) hfix',
    show 2 * ((1 + (T.toFun W).2.2) / 2) - 1 = (T.toFun W).2.2 by ring]

end TangleStacking
