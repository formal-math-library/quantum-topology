/-
Objects of a multifusion category that split off from objects of the Drinfeld centre.
-/
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.UnitSplit

/-!
# Central objects of a multifusion category

Let `C` be a multifusion category over an algebraically closed field.

* `TensorCat.DrinfeldCenter.unitLeftMul_forget`: the endomorphisms of the unit object act in the
  same way from both sides on the objects underlying central objects.
* `TensorCat.MoritaCentre.exists_retract_forget_of_unitMul_eq`: conversely, an object with this
  property is a retract of such an object.
* `TensorCat.MoritaCentre.exists_central_loop`: some central object `Y` with `s : 𝟙 ⟶ Y` and a
  retraction `φ` of it has all its loops in the sums of morphisms through the unit object.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace TensorCat

open DrinfeldCenter (forget halfBraiding)

namespace DrinfeldCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half-braiding at the unit object is given by the unitors. -/
theorem halfBraiding_tensorUnit_hom (Y : DrinfeldCenter C) :
    (halfBraiding Y (𝟙_ C)).hom =
      (ρ_ ((forget C).obj Y)).hom ≫ (λ_ ((forget C).obj Y)).inv :=
  (show Center C from Y).2.β_unit_hom

/-- On an object underlying a central object the endomorphisms of the unit object act in the
same way from both sides. -/
theorem unitLeftMul_forget (Y : DrinfeldCenter C) (e : 𝟙_ C ⟶ 𝟙_ C) :
    unitLeftMul e ((forget C).obj Y) = unitRightMul e ((forget C).obj Y) := by
  have h := halfBraiding_naturality Y e
  rw [halfBraiding_tensorUnit_hom] at h
  simp only [unitLeftMul, unitRightMul]
  rw [← cancel_epi (ρ_ ((forget C).obj Y)).hom, Iso.hom_inv_id_assoc]
  simp only [Category.assoc] at h
  have h' := congrArg (fun t => t ≫ (λ_ ((forget C).obj Y)).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  exact h'.symm

end DrinfeldCenter

namespace MoritaCentre

open CenterInduction

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsMultifusion k C]

include k in
/-- An object on which the endomorphisms of the unit object act in the same way from both sides
is a retract of the object underlying a central object. -/
theorem exists_retract_forget_of_unitMul_eq {V : C}
    (hV : ∀ e : 𝟙_ C ⟶ 𝟙_ C, unitLeftMul e V = unitRightMul e V) :
    ∃ (Y : DrinfeldCenter C) (i : V ⟶ (forget C).obj Y) (p : (forget C).obj Y ⟶ V),
      i ≫ p = 𝟙 V := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h := isSplitSemisimple_out_of_isMultifusion k C
  obtain ⟨D⟩ := h.decomp (𝟙_ C)
  let X' : SimpleClass C → C := fun a => a.outᘁ
  refine ⟨indCenter X' h V, inductionUnit X' V h, diagCounit X' D V, ?_⟩
  exact (inductionUnit_diagCounit X' h D V).trans
    (sum_unitLeftMul_unitRightMul_eq_id D hV)

include k in
/-- Some central object `Y` with a split monomorphism `s : 𝟙 ⟶ Y` has all its loops in the sums
of morphisms through the unit object. -/
theorem exists_central_loop :
    ∃ (Y : DrinfeldCenter C) (s : 𝟙_ C ⟶ (forget C).obj Y) (φ : (forget C).obj Y ⟶ 𝟙_ C),
      s ≫ φ = 𝟙 _ ∧ ∀ d : C,
        (λ_ d).inv ≫ s ▷ d ≫ (halfBraiding Y d).hom ≫ d ◁ φ ≫ (ρ_ d).hom ∈
          AddSubmonoid.closure {f : d ⟶ d | ∃ (a : d ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ d), f = a ≫ b} := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h := isSplitSemisimple_out_of_isMultifusion k C
  obtain ⟨D⟩ := h.decomp (𝟙_ C)
  let X' : SimpleClass C → C := fun a => a.outᘁ
  refine ⟨indCenter X' h (𝟙_ C), inductionUnit X' (𝟙_ C) h, diagCounit X' D (𝟙_ C), ?_, fun d => ?_⟩
  · refine (inductionUnit_diagCounit X' h D (𝟙_ C)).trans
      (sum_unitLeftMul_unitRightMul_eq_id D fun e => ?_)
    simp only [unitLeftMul, unitRightMul]
    rw [unitors_equal, rightUnitor_naturality, ← unitors_equal, leftUnitor_naturality,
      unitors_equal]
    simp [unitors_inv_equal]
  · exact loop_mem_closure X' h D d dᘁ

end MoritaCentre

end TensorCat
