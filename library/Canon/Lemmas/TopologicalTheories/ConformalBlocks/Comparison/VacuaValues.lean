/-
Values of the vacua modular functors which other modular functors on the same labels miss.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TurnEigenvalue
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.VacuaClass
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.BaseCurve

/-!
# Values of the vacua modular functors

The sphere with three points, one of which is labelled by the box, follows the fusion rule with
the vector representation, and a full turn at a point of label `1` of the sphere with two points
multiplies by `i` for `sl(2)` at level one: its mirror image, which would multiply by `-i`, is no
vacua modular functor.

## Main results

* `FarTopology.ConformalBlocks.VacuaValues.finrank_obj_sphere_box`.
* `FarTopology.ConformalBlocks.VacuaValues.finrank_obj_sphere_three_boxes_two`.
* `FarTopology.ConformalBlocks.VacuaValues.map_pointTurnHom_levelOne`.
* `FarTopology.ConformalBlocks.VacuaValues.not_isVacuaModularFunctor_of_turn`.
-/

noncomputable section

open BordismB BordismB.MarkedSurface CFT
open _root_.ModularFunctor (LabelSet)
open scoped Manifold

namespace FarTopology.ConformalBlocks.VacuaValues

section Box

variable {n K : ℕ} {hN : 2 ≤ n + 2} {V : BordismB.ModularFunctor (LevelLabel hN K)}

open Classical in
/-- **Fusion with the box**: on the sphere with three points, the third labelled by the box, the
space is a line when the dual of the second label is the first plus a weight of the vector
representation, and zero otherwise. -/
theorem finrank_obj_sphere_box (hV : IsVacuaModularFunctor V)
    {P : Finset (ClosedOrientedManifold.sphere 2).carrier}
    {R : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier))}
    (l : P → LevelLabel hN K) (x y z : P) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ w : P, w = x ∨ w = y ∨ w = z) (hz : (l z).weight.1 = boxShift (n + 2) 0) :
    Module.finrank ℂ (V.obj (Labeled.mk (markedSphere P R) l)) =
      if ∃ k, dualWeight (l y).weight.1 = (l x).weight.1 + boxShift (n + 2) k then 1 else 0 := by
  obtain ⟨m, ⟨c⟩⟩ := exists_pointedCurve (markedSphere P R)
  exact (VacuaClass.finrank_obj_eq_vacua hV (Labeled.mk (markedSphere P R) l) c).trans
    (finrank_vacua_markedSphere_box hN l x y z hxy hxz hyz h hz c)

end Box

variable {K : ℕ}

/-- **Parity**: for `sl(2)` the sphere with three points labelled `1` has the space zero, and with
labels `1`, `0`, `1` a line. -/
theorem finrank_obj_sphere_three_boxes_two
    {V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) K)} (hV : IsVacuaModularFunctor V)
    {P : Finset (ClosedOrientedManifold.sphere 2).carrier}
    {R : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier))}
    (l : P → LevelLabel (le_rfl : 2 ≤ 2) K) (x y z : P) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ w : P, w = x ∨ w = y ∨ w = z) (hz : (l z).weight.1 = fun _ => 1)
    (hx : (l x).weight.1 = fun _ => 1) :
    ((l y).weight.1 = (fun _ => 1) →
        Module.finrank ℂ (V.obj (Labeled.mk (markedSphere P R) l)) = 0) ∧
      ((l y).weight.1 = 0 → Module.finrank ℂ (V.obj (Labeled.mk (markedSphere P R) l)) = 1) := by
  classical
  have hbox : boxShift (0 + 2) 0 = fun _ => 1 := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    decide
  have hrule := finrank_obj_sphere_box (n := 0) hV (R := R) l x y z hxy hxz hyz h
    (hz.trans hbox.symm)
  refine ⟨fun hy => hrule.trans (if_neg ?_), fun hy => hrule.trans (if_pos ⟨(1 : Fin 2), ?_⟩)⟩
  · rintro ⟨k, hk⟩
    have hk' := congrFun hk (0 : Fin 1)
    rw [hy, hx] at hk'
    fin_cases k <;> simp [dualWeight, boxShift] at hk'
  · rw [hy, hx]
    funext i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    simp [dualWeight, boxShift]

/-- The label `1` of `sl(2)` at level one. -/
def levelOneBox : LevelLabel (le_rfl : 2 ≤ 2) 1 :=
  ⟨fun _ => 1, (QuantumGroup.CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
    ⟨fun _ => zero_le_one, by simp⟩⟩

variable {V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 1)}

/-- The two-pointed sphere with both labels `1` has a line. -/
theorem finrank_obj_standard_pair (V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 1)) :
    Module.finrank ℂ (V.obj (standardLabeled fun _ : Fin 2 => levelOneBox)) = 1 := by
  refine (V.finrank_sphere_two _ _ (fun _ => levelOneBox) (standardNumbering 2 0)
    (standardNumbering 2 1) ((standardNumbering 2).injective.ne (by decide)) fun z => ?_).1
    (Subtype.ext (funext fun i => rfl))
  obtain ⟨j, rfl⟩ := (standardNumbering 2).surjective z
  fin_cases j
  exacts [Or.inl rfl, Or.inr rfl]

/-- **A full turn at a point of label `1` multiplies by `i`**: `exp (2 π i Δ)` with `Δ = 1/4`. -/
theorem map_pointTurnHom_levelOne (hV : IsVacuaModularFunctor V)
    (x : V.obj (standardLabeled fun _ : Fin 2 => levelOneBox)) :
    V.map (pointTurnHom (fun _ : Fin 2 => levelOneBox) 0 1 0) x = Complex.I • x := by
  have hΔ : conformalWeight levelOneBox.weight = 1 / 4 := by
    simp [conformalWeight, LevelLabel.weight, levelOneBox]
    norm_num
  rw [IsVacuaModularFunctor.map_pointTurnHom hV]
  congr 1
  rw [hΔ, ← Complex.exp_add]
  refine Eq.trans (congrArg Complex.exp ?_) Complex.exp_pi_div_two_mul_I
  push_cast
  ring

/-- **The mirror image is none**: a functor in which that turn multiplies by `-i` is no vacua
modular functor. -/
theorem not_isVacuaModularFunctor_of_turn
    (h : ∀ x : V.obj (standardLabeled fun _ : Fin 2 => levelOneBox),
      V.map (pointTurnHom (fun _ : Fin 2 => levelOneBox) 0 1 0) x = -Complex.I • x) :
    ¬ IsVacuaModularFunctor V := fun hV => by
  have : Nontrivial (V.obj (standardLabeled fun _ : Fin 2 => levelOneBox)) :=
    Module.nontrivial_of_finrank_eq_succ (n := 0) (finrank_obj_standard_pair V)
  obtain ⟨x, hx⟩ := exists_ne (0 : V.obj (standardLabeled fun _ : Fin 2 => levelOneBox))
  have h₁ := (map_pointTurnHom_levelOne hV x).symm.trans (h x)
  have h₂ := congrArg Complex.im (smul_left_injective ℂ hx h₁)
  norm_num at h₂

end FarTopology.ConformalBlocks.VacuaValues

end
