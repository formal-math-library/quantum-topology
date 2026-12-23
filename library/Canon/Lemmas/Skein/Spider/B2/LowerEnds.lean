/-
Non-elliptic B2 webs with lower ends.
-/
import Canon.Lemmas.Skein.Spider.B2.FormalAngles
import Canon.Lemmas.Skein.Spider.Bend

/-!
# Non-elliptic B2 webs with lower ends

A web is drawn in the lower half plane, with its ends on the real line.  A web that also has lower
ends is drawn there after these are bent up on the left.  This changes neither its double edges nor
its faces: the web is non-elliptic exactly when the bent one is.

## Main results

* `Skein.B2.isNonElliptic_arcs_iff`: all lower ends are bent up.
* `Skein.B2.isNonElliptic_iff_exteriorAngle_arcs`: non-elliptic webs and their drawings.
-/

namespace Skein.B2

open PlanarWebSignature WebDrawing Strand FurtherTheory.G2Spider PresentedBicategory

variable {s t w : List extendedSignature.Colour}

/-- A local picture in a non-elliptic web is non-elliptic. -/
theorem IsNonElliptic.of_contains {s' t' : List extendedSignature.Colour}
    {d : extendedSignature.Web s t} {d' : extendedSignature.Web s' t'}
    (h : IsNonElliptic (Quot.mk _ d)) (hd : Contains d d') : IsNonElliptic (Quot.mk _ d') := by
  intro x hx
  have hx' : Contains d x := contains_trans hd (contains_of_isotopic (Quot.eqvGen_exact hx.symm))
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h d rfl
  exact ⟨fun e => h₁ (contains_trans hx' e), fun l e => h₂ l (contains_trans hx' e),
    fun a e => h₃ a (contains_trans hx' e), fun a b e => h₄ a b (contains_trans hx' e),
    fun a b c e => h₅ a b c (contains_trans hx' e)⟩

/-- **The lower ends are bent up.** -/
theorem isNonElliptic_arcs_iff (hw : (s.map extendedSignature.dual).reverse ++ t = w)
    (d : extendedSignature.Web s t) (h : extendedSignature.IsWeb [] w
      (arcs s ++ whiskLayers (s.map extendedSignature.dual).reverse [] d.1)) :
    IsNonElliptic (Quot.mk _ (⟨_, h⟩ : extendedSignature.Web [] w)) ↔
      IsNonElliptic (Quot.mk _ d) :=
  arcs_iff (P := fun _ _ => IsNonElliptic) IsNonElliptic.of_contains hw d h

/-- **Non-elliptic B2 webs and their drawings.** A web is non-elliptic exactly when the web with all
lower ends bent up has no internal double edge and the exterior angles of each internal face of its
drawing add up to at least `360°`. -/
theorem isNonElliptic_iff_exteriorAngle_arcs (d : extendedSignature.Web s t) :
    ∃ b : extendedSignature.Web [] ((s.map extendedSignature.dual).reverse ++ t),
      b.1 = arcs s ++ whiskLayers (s.map extendedSignature.dual).reverse [] d.1 ∧
      (IsNonElliptic (Quot.mk _ d) ↔
        (∀ z ∈ strandsOf double b.1,
          ¬ Disjoint (connectedComponentIn (strandsOf double b.1) z) {z | z.im = 0}) ∧
        ∀ p ∈ {z : ℂ | z.im ≤ 0} \ drawing b.1,
          Disjoint (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing b.1) p) {z | z.im = 0} →
            360 ≤ totalAngle (fun v r => 180 - formalAngle v r) b.1
              (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing b.1) p)) := by
  obtain ⟨_, he⟩ := exists_equiv_bend_all (S := extendedSignature) s (t := t) rfl
  obtain ⟨h, -⟩ := he d
  exact ⟨⟨_, h⟩, rfl, (isNonElliptic_arcs_iff rfl d h).symm.trans
    (isNonElliptic_iff_exteriorAngle ⟨_, h⟩)⟩

end Skein.B2
