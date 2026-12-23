import Canon.Other.Proofs.Knot.Manifold.ProperLink
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Loops
import Canon.Other.Proofs.Lemmas.Knot.ProperImmersion
import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Closures of pure braids as proper links

The closure of a pure braid word by parallel return paths is a link in space, as is every knot;
such a link may be placed in either of two copies of space.
-/

noncomputable section

open scoped Manifold ContDiff
open Module

namespace Canon.PureBraidClosure

open Canon.BraidGroup

/-- Three-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Smooth periodic regular curves without common points as a link in space. -/
def ofCurves {n : ℕ} (γ : Fin n → ℝ → Space) (h₁ : ∀ p, ContDiff ℝ ∞ (γ p))
    (h₂ : ∀ p, Function.Periodic (γ p) 1) (h₃ : ∀ p t, deriv (γ p) t ≠ 0)
    (h₄ : ∀ p q s t, γ p s = γ q t → p = q ∧ ∃ j : ℤ, t = s + j) :
    ProperLink (𝓡 3) Space n 0 where
  circle := γ
  arc i := i.elim0
  isProperLinkFamily :=
    { toIsProperImmersionFamily := isProperImmersionFamily_of_circles (fun p => (h₁ p).contMDiff)
        h₂ (fun p t h => h₃ p t ((curveVelocity_eq_deriv _ _).symm.trans h)) _
      circle_injective := h₄
      arc_injective := fun i => i.elim0
      disjoint := fun _ j => j.elim0 }

/-- The closure of a pure braid word by parallel return paths behind the box. -/
def closureLink {n : ℕ} (w : BraidWord n) (hw : toPerm (ofWord w) = 1) :
    ProperLink (𝓡 3) Space n 0 :=
  ofCurves (BraidWord.PureLoop.loop w) (BraidWord.PureLoop.contDiff_loop w)
    (BraidWord.PureLoop.loop_periodic w) (BraidWord.PureLoop.loop_deriv_ne_zero w hw)
    fun _ _ _ _ => BraidWord.PureLoop.loop_eq_imp w hw

/-- `n` unlinked loops. -/
def trivialLink (n : ℕ) : ProperLink (𝓡 3) Space n 0 :=
  closureLink ([] : BraidWord n) (by simp [ofWord])

/-- A knot as a link with one circle. -/
def ofKnot (K : Knot) : ProperLink (𝓡 3) Space 1 0 :=
  ofCurves (fun _ => K.curve) (fun _ => K.contDiff_curve) (fun _ => K.periodic_curve)
    (fun _ => K.deriv_curve_ne_zero) fun p q s t h => ⟨Subsingleton.elim p q, by
      obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1
        (QuotientAddGroup.eq.1 (K.coe_eq_of_curve_eq h))
      exact ⟨j, by simp at hj; linarith⟩⟩

/-- The orientation of two copies of space. -/
def twoSpaces : ManifoldOrientation (𝓡 3) (Space ⊕ Space) :=
  (standardOrientation 3).sum (standardOrientation 3)

/-- A link in space placed in the first or in the second copy. -/
def inCopy {n : ℕ} (b : Bool) (L : ProperLink (𝓡 3) Space n 0) :
    ProperLink (𝓡 3) (Space ⊕ Space) n 0 where
  circle p t := if b then Sum.inl (L.circle p t) else Sum.inr (L.circle p t)
  arc i := i.elim0
  isProperLinkFamily :=
    { toIsProperImmersionFamily := by
        refine isProperImmersionFamily_of_circles (fun p => ?_)
          (fun p t => by simp only [L.isProperLinkFamily.circle_periodic p t]) (fun p t => ?_) _
        · cases b
          · exact ContMDiff.inr.comp (L.isProperLinkFamily.circle_smooth p)
          · exact ContMDiff.inl.comp (L.isProperLinkFamily.circle_smooth p)
        · have hd : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (L.circle p) t :=
            (L.isProperLinkFamily.circle_smooth p).mdifferentiableAt (by simp)
          intro h
          refine L.isProperLinkFamily.circle_velocity p t ?_
          cases b
          · have := mfderiv_comp_apply t
              (ContMDiff.inr (n := ∞) (M := Space) |>.mdifferentiableAt (by simp)) hd (1 : ℝ)
            exact (congrArg (fun A : Space →L[ℝ] Space => A (curveVelocity (𝓡 3) (L.circle p) t))
              (differential_inr (I := 𝓡 3) (M := Space) (L.circle p t))).symm.trans
                (this.symm.trans h)
          · have := mfderiv_comp_apply t
              (ContMDiff.inl (n := ∞) (M' := Space) |>.mdifferentiableAt (by simp)) hd (1 : ℝ)
            exact (congrArg (fun A : Space →L[ℝ] Space => A (curveVelocity (𝓡 3) (L.circle p) t))
              (differential_inl (I := 𝓡 3) (M' := Space) (L.circle p t))).symm.trans
                (this.symm.trans h)
      circle_injective := fun p q s t h => L.isProperLinkFamily.circle_injective p q s t (by
        cases b <;> simpa using h)
      arc_injective := fun i => i.elim0
      disjoint := fun _ j => j.elim0 }

/-- Two circles in different copies of space; the numbers are exchanged when `b` holds. -/
def apart (b : Bool) : ProperLink (𝓡 3) (Space ⊕ Space) 2 0 where
  circle i := (inCopy (if i = 0 then !b else b) (trivialLink 1)).circle 0
  arc i := i.elim0
  isProperLinkFamily :=
    { toIsProperImmersionFamily := isProperImmersionFamily_of_circles
        (fun _ => (inCopy _ (trivialLink 1)).isProperLinkFamily.circle_smooth 0)
        (fun _ => (inCopy _ (trivialLink 1)).isProperLinkFamily.circle_periodic 0)
        (fun _ => (inCopy _ (trivialLink 1)).isProperLinkFamily.circle_velocity 0) _
      circle_injective := fun i j s t h => by
        have hij : i = j := by
          have := congrArg Sum.isLeft h
          fin_cases i <;> fin_cases j <;> cases b <;> simp [inCopy] at this ⊢
        subst hij
        exact ⟨rfl, ((inCopy _ (trivialLink 1)).isProperLinkFamily.circle_injective 0 0 s t h).2⟩
      arc_injective := fun i => i.elim0
      disjoint := fun _ j => j.elim0 }

end Canon.PureBraidClosure
