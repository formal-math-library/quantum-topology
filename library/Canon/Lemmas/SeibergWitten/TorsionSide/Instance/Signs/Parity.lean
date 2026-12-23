/-
The signs of closings and of fillings.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.CapField
import Canon.Lemmas.SeibergWitten.TurnDefect.Parity

/-!
# The signs of fillings

The sign of a closing is the parity of its field on the closed manifold, times one sign for each
core.  A sign belongs to a filling along a slope when it carries the sign of every closing of the
filled manifold to that of the closing of the manifold itself.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.closedParity`: the parity of a field on a closed
  manifold.
* `SeibergWitten.TorsionSide.TorusManifold.Closing.fieldSign`: the sign against a field.
* `SeibergWitten.TorsionSide.TorusManifold.Closing.sign`: the sign of a closing.
* `SeibergWitten.TorsionSide.TorusFilling.HasSign`: the signs of a filling.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.HasSign.sign_comp`: signs of fillings compose.
-/

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace SeibergWitten.TorsionSide

namespace TorusManifold

open Classical in
/-- The parity of a smooth field without zeros on a closed manifold, read in a positive frame;
`1` when there is no such frame or field. -/
def closedParity (Y : TorusManifold) (X : Y.Field) : ℤˣ :=
  if h : ((Y.numEnds = 0 ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧
      ∀ x, X x ≠ 0) ∧
      ∃ (e : Fin 3 → Y.Field)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
        ∀ x, ((he.toBasisAt (mem_univ x)).reindex
          (finCongr finrank_euclideanSpace_fin.symm)).orientation = Y.orientation.toFun x then
    have := Y.compactSpace_of_numEnds_eq_zero h.1.1.1
    have he := h.2.choose_spec.choose
    turnParity finrank_euclideanSpace_fin he (u := h.2.choose 0)
      ⟨contMDiff_totalSpace_of_isLocalFrameOn he 0,
        fun x => (he.linearIndependent (mem_univ x)).ne_zero 0⟩
      (q := direction he X) (contMDiff_direction he X h.1.1.2 h.1.2)
  else 1

namespace Closing

variable {E : TorusManifold}

/-- The parity of a closing against an outward field, times one sign for each core. -/
def fieldSign (κ : E.Closing) (Q : E.OutwardField) : ℤˣ :=
  (-1) ^ E.numEnds * κ.space.closedParity (κ.capField Q)

open Classical in
/-- **The sign of a closing**: its sign against one outward field of the manifold, which is the
field along the ends from height `-1` on, so that it can be glued. -/
def sign (κ : E.Closing) : ℤˣ :=
  if h : ∃ Q : E.OutwardField, Q.bound ≤ -1 then κ.fieldSign h.choose else 1

/-- The sign of a closing is read against the chosen outward field. -/
theorem sign_eq_fieldSign (κ : E.Closing) (h : ∃ Q : E.OutwardField, Q.bound ≤ -1) :
    κ.sign = κ.fieldSign h.choose :=
  dif_pos h

end Closing

end TorusManifold

namespace TorusFilling

variable {E M : TorusManifold}

/-- The filling is along a slope and `σ` carries the signs of the closings of the filled
manifold to those of the manifold itself. -/
def HasSign (f : TorusFilling E M) (σ : ℤˣ) : Prop :=
  ∃ hf : f.IsSlopeStandard, ∀ κ : M.Closing, (κ.comp f hf.isLinear).sign = σ * κ.sign

theorem HasSign.isSlopeStandard {f : TorusFilling E M} {σ : ℤˣ} (h : f.HasSign σ) :
    f.IsSlopeStandard :=
  h.choose

theorem HasSign.isLinear {f : TorusFilling E M} {σ : ℤˣ} (h : f.HasSign σ) : f.IsLinear :=
  h.isSlopeStandard.isLinear

/-- **Signs of fillings compose.** -/
theorem HasSign.sign_comp {f : TorusFilling E M} {σ : ℤˣ} (h : f.HasSign σ) (κ : M.Closing) :
    (κ.comp f h.isLinear).sign = σ * κ.sign :=
  h.choose_spec κ

/-- A filling has at most one sign. -/
theorem HasSign.unique {f : TorusFilling E M} {σ σ' : ℤˣ} (h : f.HasSign σ) (h' : f.HasSign σ') :
    σ = σ' := by
  obtain ⟨κ⟩ := M.nonempty_closing
  exact mul_right_cancel ((h.sign_comp κ).symm.trans (h'.sign_comp κ))

end TorusFilling

end SeibergWitten.TorsionSide

end
