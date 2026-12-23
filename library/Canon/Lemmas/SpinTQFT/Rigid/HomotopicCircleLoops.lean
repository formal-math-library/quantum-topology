import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.Covering.TransportGluing

/-!
# Freely homotopic loops have the same transport

* `PathTransport.toFun_circleLoop_eq_of_homotopic`: freely homotopic loops have one transport, the
  group being abelian.
-/

open Set Function
open scoped unitInterval

noncomputable section

universe u v

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [CommGroup G]

/-- Freely homotopic loops have one transport, the group being abelian. -/
theorem toFun_circleLoop_eq_of_homotopic (τ : PathTransport X G) {f g : C(Circle, X)}
    (F : f.Homotopy g) :
    τ.toFun (FundamentalGroup.circleLoop f) = τ.toFun (FundamentalGroup.circleLoop g) := by
  let G' := F.toContinuousMap.comp
    ((ContinuousMap.id I).prodMap ⟨fun t : I => Circle.exp (2 * Real.pi * t), by fun_prop⟩)
  let F' : (f.comp ⟨fun t : I => Circle.exp (2 * Real.pi * t), by fun_prop⟩).Homotopy
      (g.comp ⟨fun t : I => Circle.exp (2 * Real.pi * t), by fun_prop⟩) :=
    { toContinuousMap := G'
      map_zero_left := fun t => F.apply_zero _
      map_one_left := fun t => F.apply_one _ }
  let idp : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  have h := τ.map_homotopic (Path.Homotopic.map_trans_evalAt F' idp)
  rw [τ.map_trans, τ.map_trans] at h
  have e : τ.toFun (F'.evalAt 0) = τ.toFun (F'.evalAt 1) :=
    τ.toFun_congr _ _ fun s => by
      show F (s, Circle.exp (2 * Real.pi * ((0 : I) : ℝ))) =
        F (s, Circle.exp (2 * Real.pi * ((1 : I) : ℝ)))
      simp
  rw [e, mul_comm] at h
  refine ((τ.toFun_congr _ _ ?_).trans (mul_left_cancel h)).trans (τ.toFun_congr _ _ ?_) <;>
    exact fun _ => rfl

end PathTransport

end
