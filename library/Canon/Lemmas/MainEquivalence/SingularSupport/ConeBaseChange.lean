import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom
import Canon.Lemmas.MainEquivalence.SingularSupport.ConeShift

/-!
# Base change of the suspension of a module

Base change takes the cone of the identity of a semifree module, with its null homotopy and its
projection to the shift, to a module with the same structure.

## Main results

* `DerivedGeometry.SemifreeModule.homBaseChange_hom`: base change of maps and of their classes.
* `DerivedGeometry.SemifreeModule.homD_homBaseChange_coneHomotopy`: the null homotopy.
* `DerivedGeometry.SemifreeModule.baseChangeHom_coneProj_homBaseChange`: the suspension.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

open DGModule (homD)

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k} (φ : A ⟶ B) {M N : SemifreeModule A}

/-- The base change of a zero map. -/
theorem baseChangeHom_zero : baseChangeHom φ (0 : M.toDGModule ⟶ N.toDGModule) = 0 :=
  (M.baseChange φ).hom_ext fun i => (baseChangeHom_gen φ _ i).trans (map_zero (N.toBaseChange φ))

/-- The base change of a map of modules, as a graded map and as a map of modules. -/
theorem homBaseChange_hom (f : M.toDGModule ⟶ N.toDGModule) :
    homBaseChange (F := M) (G := N) φ 0 f.toLinearMap.toAddMonoidHom =
      (baseChangeHom φ f).toLinearMap.toAddMonoidHom :=
  hom_ext_gen (φ := φ) (homBaseChange_mem (toAddMonoidHom_mem_homCycles f).1)
    (toAddMonoidHom_mem_homCycles (baseChangeHom φ f)).1 fun _ =>
      (homBaseChange_toBaseChange (toAddMonoidHom_mem_homCycles f).1 _).trans
        (baseChangeHom_toBaseChange φ f _).symm

variable (M)

/-- The base change of the null homotopy of the inclusion in the cone of the identity. -/
theorem homD_homBaseChange_coneHomotopy :
    homD (M.baseChange φ).toDGModule ((cone (𝟙 M.toDGModule)).baseChange φ).toDGModule 1
        (homBaseChange (F := M) (G := cone (𝟙 M.toDGModule)) φ 1 M.coneHomotopy) =
      (baseChangeHom φ (coneIncl (𝟙 M.toDGModule))).toLinearMap.toAddMonoidHom := by
  have h₁ := homD_homBaseChange (φ := φ) M.coneHomotopy_mem
  have h₂ := homBaseChange_hom φ (coneIncl (𝟙 M.toDGModule))
  rw [M.homD_coneHomotopy] at h₁
  exact h₁.trans h₂

/-- The base change of the suspension. -/
theorem baseChangeHom_coneProj_homBaseChange (x : (M.baseChange φ).toDGModule.carrier) :
    (baseChangeHom φ M.coneProj).toLinearMap
        (homBaseChange (F := M) (G := cone (𝟙 M.toDGModule)) φ 1 M.coneHomotopy x) =
      homBaseChange (F := M) (G := M.shift 1) φ 1 M.shiftCycle.1 x := by
  have h := DGModule.comp_mem_gradedHom
    (toAddMonoidHom_mem_homCycles (baseChangeHom φ M.coneProj)).1
    (homBaseChange_mem (φ := φ) M.coneHomotopy_mem)
  refine DFunLike.congr_fun (hom_ext_gen (φ := φ) h (homBaseChange_mem M.shiftCycle.2.1)
    fun i => ?_) x
  refine (congrArg (baseChangeHom φ M.coneProj).toLinearMap
    (homBaseChange_toBaseChange M.coneHomotopy_mem _)).trans ?_
  exact (baseChangeHom_toBaseChange φ M.coneProj _).trans
    (homBaseChange_toBaseChange M.shiftCycle.2.1 _).symm

end DerivedGeometry.SemifreeModule
