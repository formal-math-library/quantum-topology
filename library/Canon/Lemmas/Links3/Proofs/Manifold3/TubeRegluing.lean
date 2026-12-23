/-
The regluing of a tube about a core as a linear map of the punctured solid torus.
-/
import Canon.Lemmas.CassonGordon.Filling.Reglue
import Canon.Published3.Manifold3.PuncturedSolidTorus

/-!
# Regluing a tube about a core

An integer matrix acts on the punctured tube about a core of the standard handlebody
(`Knot.CassonGordon.Filling.reglue`) and on the solid torus without its core
(`Published3.PuncturedSolidTorus.linearMap`).  The angle along the core and the position in the
meridian half-plane identify the tube with the part of the solid torus of smaller radius, and the
two actions agree.

## Main definitions and results

* `Published3.Links.TubeRegluing.coordinates`: the identification.
* `Published3.Links.TubeRegluing.coordinates_reglue`: it carries one action to the other.
-/

open Complex Knot.CassonGordon.Filling
open scoped Topology

noncomputable section

namespace Published3.Links.TubeRegluing

variable {g : ℕ} {i : Fin g} {ε : ℝ}

/-- The point of a punctured tube with given coordinates. -/
theorem torusPoint_mem (hε : ε ≤ coreRadius g) (x : {x : PuncturedSolidTorus // ‖x.1.2‖ < ε}) :
    torusPoint i x.1.1.1 x.1.1.2 ∈ punctured i ε := by
  show 0 < ‖toCore i _‖ ∧ ‖toCore i _‖ < ε
  rw [toCore_torusPoint i (Circle.norm_coe _) (x.2.trans_le hε)]
  exact ⟨norm_pos_iff.2 x.1.2, x.2⟩

/-- The angle along a core is continuous near the core. -/
theorem continuous_angle (hε : ε ≤ coreRadius g) : Continuous fun q : punctured i ε => angle i q :=
  continuous_iff_continuousAt.2 fun q => (((continuousAt_circleArg (toAxis_ne_zero hε q.2)).comp
    (contDiff_toAxis (n := 0) i).continuous.continuousAt).comp continuousAt_subtype_val :)

/-- The punctured tube of radius `ε` about a core is the part of the solid torus without its core
of radius less than `ε`. -/
def coordinates (hε : ε ≤ coreRadius g) :
    punctured i ε ≃ₜ {x : PuncturedSolidTorus // ‖x.1.2‖ < ε} where
  toFun q := ⟨⟨(angle i q, toCore i q), toCore_ne_zero q.2⟩, q.2.2⟩
  invFun x := ⟨torusPoint i x.1.1.1 x.1.1.2, torusPoint_mem hε x⟩
  left_inv q := Subtype.ext (torusPoint_toCore i q)
  right_inv x := by
    have h := toCore_torusPoint i (Circle.norm_coe x.1.1.1) (x.2.trans_le hε)
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ h))
    show circleArg (toAxis i _) = x.1.1.1
    rw [toAxis_torusPoint, circleArg_ofReal_mul_coe]
    linarith [neg_abs_le x.1.1.2.re, abs_re_le_norm x.1.1.2, x.2.trans_le hε]
  continuous_toFun := (((continuous_angle hε).prodMk
    ((continuous_toCore i).comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  continuous_invFun := ((contDiff_torusPoint (n := 0) i).continuous.comp (by fun_prop :
    Continuous fun x : {x : PuncturedSolidTorus // ‖x.1.2‖ < ε} =>
      ((x.1.1.1 : ℂ), x.1.1.2))).subtype_mk _

/-- **The regluing of a tube is the linear map of the punctured solid torus.** -/
theorem coordinates_reglue (hε : ε ≤ coreRadius g) (P : Matrix (Fin 2) (Fin 2) ℤ)
    (q : punctured i ε) :
    (coordinates hε ⟨reglue i P q, reglue_mem hε P q.2⟩).1 =
      PuncturedSolidTorus.linearMap P (coordinates hε q).1 :=
  Subtype.ext (Prod.ext (angle_reglue hε P q.2) (toCore_reglue hε P q.2))

end Published3.Links.TubeRegluing
