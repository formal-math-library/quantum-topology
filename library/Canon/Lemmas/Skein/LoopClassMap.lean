/-
The homology class of a loop under maps and homotopies.
-/
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.Skein.LoopClass

/-!
# The homology class of a loop under maps and homotopies

## Main results

* `loopClass_comp`: the class of the image of a loop is the image of its class.
* `loopClass_eq_of_homotopic`: homotopic loops have one class.
* `loopClass_comp_eq_zero`: a loop that runs along a loop of class zero has class zero.
-/

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of the image of a loop. -/
theorem loopClass_comp (f : C(X, Y)) (γ : C(Circle, X)) :
    loopClass ℤ (f.comp γ) = (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom (loopClass ℤ γ) := by
  rw [loopClass_int_eq_hurewicz, loopClass_int_eq_hurewicz, Hurewicz.loopClass_map]
  rfl

/-- Homotopic loops have one class. -/
theorem loopClass_eq_of_homotopic {γ γ' : C(Circle, X)} (h : γ.Homotopic γ') :
    loopClass ℤ γ = loopClass ℤ γ' := by
  have e := AlgebraicTopology.singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ ℤ) 1
    (f := TopCat.ofHom γ) (g := TopCat.ofHom γ') h
  rw [← γ.comp_id, ← γ'.comp_id, loopClass_comp, loopClass_comp, e]

/-- A loop that runs along one of class zero has class zero. -/
theorem loopClass_comp_eq_zero {c : C(Circle, X)} (hc : loopClass ℤ c = 0) (u : C(Circle, Circle)) :
    loopClass ℤ (c.comp u) = 0 := by
  rw [loopClass_comp]
  have h : AddMonoidHom.ker ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom c)).hom.toAddMonoidHom) = ⊤ :=
    eq_top_of_loopClass_id_circle_mem (by
      rw [AddMonoidHom.mem_ker]
      exact (loopClass_comp c (ContinuousMap.id _)).symm.trans hc)
  exact (AddMonoidHom.mem_ker).1 (h ▸ AddSubgroup.mem_top _)
