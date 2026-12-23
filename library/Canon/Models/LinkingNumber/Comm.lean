import Canon.Models.LinkingNumber.Mirror

/-!
# Symmetry of the linking number

The square of differences of `β` and `α` is the negative of the square of `α` and `β` with its
parameters exchanged; the point reflection is the mirror followed by a half turn, and a half turn
does not change the count of a square with matching opposite sides.
-/

noncomputable section

open Set Real
open scoped unitInterval

namespace Linking

/-- The turn by `π t` about the first axis, after the mirror. -/
def mirrorTurn : C(I × E, E) where
  toFun p := (-p.2.1, cos (π * p.1) * p.2.2.1 - sin (π * p.1) * p.2.2.2,
    sin (π * p.1) * p.2.2.1 + cos (π * p.1) * p.2.2.2)
  continuous_toFun := by fun_prop

lemma mirrorTurn_ne_zero {t : I} {x : E} (hx : x ≠ 0) : mirrorTurn (t, x) ≠ 0 := by
  intro h
  simp only [mirrorTurn, ContinuousMap.coe_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    neg_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hsc := sin_sq_add_cos_sq (π * t)
  refine hx (Prod.ext h1 (Prod.ext ?_ ?_))
  · show x.2.1 = 0
    linear_combination cos (π * t) * h2 + sin (π * t) * h3 - x.2.1 * hsc
  · show x.2.2 = 0
    linear_combination cos (π * t) * h3 - sin (π * t) * h2 - x.2.2 * hsc

/-- The linking number of two disjoint closed curves does not depend on their order. -/
theorem lk_comm (α β : C(I, E)) (hα : α 0 = α 1) (hβ : β 0 = β 1) (hne : ∀ u v, α u ≠ β v) :
    lk β α = lk α β := by
  set F := α.comp ContinuousMap.fst - β.comp ContinuousMap.snd with hF
  set G := β.comp ContinuousMap.fst - α.comp ContinuousMap.snd with hG
  have hFne : ∀ p, F p ≠ 0 := fun p => sub_ne_zero.2 (hne _ _)
  have hGne : ∀ p, G p ≠ 0 := fun p => sub_ne_zero.2 (hne _ _).symm
  let H : C(I × I × I, E) := mirrorTurn.comp ⟨fun p => (p.1, G p.2), by fun_prop⟩
  have key := isCount_theCount.cube H fun p => mirrorTurn_ne_zero (hGne _)
  have h1 : face H 1 1 = face H 1 0 := by
    ext p : 1
    show mirrorTurn (p.1, G (1, p.2)) = mirrorTurn (p.1, G (0, p.2))
    simp [hG, hβ]
  have h2 : face H 2 1 = face H 2 0 := by
    ext p : 1
    show mirrorTurn (p.1, G (p.2, 1)) = mirrorTurn (p.1, G (p.2, 0))
    simp [hG, hα]
  have e0 : face H 0 0 = mirror.comp G := by
    ext p : 1
    show mirrorTurn (0, G p) = mirror (G p)
    simp [mirrorTurn, mirror]
  have e1 : face H 0 1 = F.comp ContinuousMap.prodSwap := by
    ext p : 1
    show mirrorTurn (1, G p) = F (p.2, p.1)
    simp [mirrorTurn, hF, hG, Prod.ext_iff]
  rw [h1, h2, e0, e1, isCount_theCount.swap F hFne,
    isCount_theCount.reflect G hGne (fun s => by simp [hG, hα]) (fun t => by simp [hG, hβ])] at key
  show theCount G = theCount F
  omega

end Linking
