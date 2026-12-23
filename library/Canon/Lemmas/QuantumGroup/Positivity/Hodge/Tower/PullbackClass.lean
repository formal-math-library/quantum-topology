/-
Classes of closed two-forms of the base on a projective bundle.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Classes
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.LineClass

/-!
# Classes of the base on a projective bundle

The pullback maps the algebra of closed two-forms of the base to that of the bundle, exact forms
to exact forms, and commutes with the evaluation of polynomials.

* `HodgeRiemann.ChartAtlas.ProjectiveFrame.pullbackClass`: the map.
* `HodgeRiemann.ChartAtlas.ProjectiveFrame.pullbackClass_mem_exactIdeal`: it keeps exactness.
* `HodgeRiemann.ChartAtlas.ProjectiveFrame.classMap_pullbackBase`: it keeps evaluations.
-/

open scoped ContDiff

noncomputable section

namespace HodgeRiemann.ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d}

/-- The zero form is a closed form of degree two. -/
theorem zero_mem_closedTwoForms : (0 : ι → (Fin d → ℂ) → Form d) ∈ X.closedTwoForms :=
  ⟨X.globalForms.zero_mem, Submodule.zero_mem _, extD_zero⟩

/-- The sum of closed forms of degree two is one. -/
theorem add_mem_closedTwoForms {f g : ι → (Fin d → ℂ) → Form d} (hf : f ∈ X.closedTwoForms)
    (hg : g ∈ X.closedTwoForms) : f + g ∈ X.closedTwoForms :=
  ⟨X.globalForms.add_mem hf.isGlobal hg.isGlobal, add_mem hf.mem_gr hg.mem_gr, by
    rw [X.extD_add hf.isGlobal hg.isGlobal, hf.closed, hg.closed, add_zero]⟩

/-- The difference of closed forms of degree two is one. -/
theorem sub_mem_closedTwoForms {f g : ι → (Fin d → ℂ) → Form d} (hf : f ∈ X.closedTwoForms)
    (hg : g ∈ X.closedTwoForms) : f - g ∈ X.closedTwoForms :=
  ⟨X.globalForms.sub_mem hf.isGlobal hg.isGlobal, sub_mem hf.mem_gr hg.mem_gr, by
    rw [X.extD_sub hf.isGlobal hg.isGlobal, hf.closed, hg.closed, sub_zero]⟩

/-- A finite sum of closed forms of degree two is one. -/
theorem sum_mem_closedTwoForms {κ : Type*} {s : Finset κ} {f : κ → ι → (Fin d → ℂ) → Form d}
    (hf : ∀ a ∈ s, f a ∈ X.closedTwoForms) : ∑ a ∈ s, f a ∈ X.closedTwoForms :=
  Finset.sum_induction f (· ∈ X.closedTwoForms) (fun _ _ => add_mem_closedTwoForms)
    zero_mem_closedTwoForms hf

namespace ProjectiveFrame

variable {m : Type} [Fintype m] {r : ℕ} (F : ProjectiveFrame X m r)

/-- The class of the line is closed of degree two. -/
theorem lineClass_mem_closedTwoForms : F.lineClass ∈ F.step.closedTwoForms :=
  ⟨F.isGlobal_lineClass, F.lineClass_mem_gr, F.extD_lineClass⟩

/-- Closed forms of degree two of the base pull back to such forms. -/
theorem pullbackBase_mem_closedTwoForms {w : ι → (Fin d → ℂ) → Form d}
    (hw : w ∈ X.closedTwoForms) : pullbackBase d r w ∈ F.step.closedTwoForms :=
  ⟨F.isGlobal_pullbackBase hw.isGlobal, pullbackBase_mem_gr hw.mem_gr, by
    rw [extD_pullbackBase hw.isGlobal.1, hw.closed, map_zero]⟩

theorem pullbackBase_mem_classForms {a : ι → (Fin d → ℂ) → Form d} (ha : a ∈ X.classForms) :
    pullbackBase d r a ∈ F.step.classForms :=
  (Algebra.adjoin_le (S := F.step.classForms.comap (pullbackBase d r))
    fun _ hw => mem_classForms (F.pullbackBase_mem_closedTwoForms hw)) ha

/-- The pullback of the algebra of classes of the base to the bundle. -/
def pullbackClass : X.classForms →ₐ[ℝ] F.step.classForms :=
  ((pullbackBase d r).comp X.classForms.val).codRestrict F.step.classForms fun a =>
    F.pullbackBase_mem_classForms a.2

theorem coe_pullbackClass (a : X.classForms) :
    (F.pullbackClass a : ι × Fin (r + 1) → (Fin (d + r) → ℂ) → Form (d + r)) =
      pullbackBase d r (a : ι → (Fin d → ℂ) → Form d) :=
  rfl

/-- Exact forms of the base pull back to exact forms. -/
theorem pullbackClass_mem_exactIdeal {a : X.classForms} (ha : a ∈ X.exactIdeal) :
    F.pullbackClass a ∈ F.step.exactIdeal := by
  obtain ⟨β, hβ, hd⟩ := mem_exactIdeal.1 ha
  exact mem_exactIdeal.2 ⟨pullbackBase d r β, F.isGlobal_pullbackBase hβ, by
    rw [extD_pullbackBase hβ.1, hd, coe_pullbackClass]⟩

/-- The pullback commutes with the evaluation of polynomials at closed forms of degree two. -/
theorem classMap_pullbackBase {G : Type*} {w : G → ι → (Fin d → ℂ) → Form d}
    (hw : ∀ g, w g ∈ X.closedTwoForms) (p : MvPolynomial G ℝ) :
    classMap (fun g => pullbackBase d r (w g))
        (fun g => F.pullbackBase_mem_closedTwoForms (hw g)) p =
      F.pullbackClass (classMap w hw p) := by
  refine Subtype.ext ?_
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, coe_pullbackClass,
      Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, AlgHom.commutes]
  | add p q hp hq =>
    rw [map_add, map_add, Subalgebra.coe_add, hp, hq, coe_pullbackClass, coe_pullbackClass,
      coe_pullbackClass, Subalgebra.coe_add, map_add]
  | mul_X p g hp =>
    rw [map_mul, map_mul, Subalgebra.coe_mul, hp, classMap_X, coe_pullbackClass,
      coe_pullbackClass, Subalgebra.coe_mul, map_mul, classMap_X]

end ProjectiveFrame

end HodgeRiemann.ChartAtlas
