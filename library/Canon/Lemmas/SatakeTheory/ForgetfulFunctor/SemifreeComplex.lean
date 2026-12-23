import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.SemifreeOperators
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeCategory

/-!
# Semifree modules over an algebra in degree zero as chain complexes

## Main definitions

* `SatakeTheory.semifreeComplex k A`: semifree modules over an algebra `A` in degree zero, as chain
  complexes of `A`-modules.
* `SatakeTheory.semifreeSingle R`: semifree modules over `R`, as tuples with one position.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

section Parts

variable {M N : DGModule (CommDGAlgCat.ofAlgebra k A).obj}

variable (M) in
/-- The action of an algebra `A` in degree zero on a dg module over it. -/
@[implicit_reducible]
noncomputable def degreeZeroModule : Module A M.carrier :=
  M.module

attribute [local instance] degreeZeroModule

variable (M) in
/-- The homogeneous part of degree `n` of a dg module over an algebra in degree zero. -/
def part (n : ℤ) : Submodule A M.carrier where
  toAddSubmonoid := (M.deg n).toAddSubmonoid
  smul_mem' a x hx := by
    have h := M.smul_mem (CommDGAlgCat.mem_degreeZeroDeg_zero a) hx
    rwa [zero_add] at h

variable (M) in
/-- The differential between two homogeneous parts. -/
noncomputable def partBoundary (n : ℤ) :
    ModuleCat.of A (part M (n + 1)) ⟶ ModuleCat.of A (part M n) :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨M.d x.1, by
        have h : M.d x.1 ∈ M.deg (n + 1 - 1) := M.d_mem x.2
        rwa [add_sub_cancel_right] at h⟩
      map_add' := fun x y => Subtype.ext (map_add M.d x.1 y.1)
      map_smul' := fun a x => Subtype.ext
        ((M.d_smul x.1 (CommDGAlgCat.mem_degreeZeroDeg_zero a)).trans (by
          show (0 : A) • x.1 + _ = _
          rw [zero_smul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]
          rfl)) }

variable (M) in
lemma partBoundary_comp (n : ℤ) : partBoundary M (n + 1) ≫ partBoundary M n = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (M.d_d x.1))

/-- A map of dg modules on the homogeneous parts of degree `n`. -/
noncomputable def partMap (f : M ⟶ N) (n : ℤ) :
    ModuleCat.of A (part M n) ⟶ ModuleCat.of A (part N n) :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨f.toLinearMap x.1, f.map_mem x.2⟩
      map_add' := fun x y => Subtype.ext (map_add f.toLinearMap x.1 y.1)
      map_smul' := fun a x => Subtype.ext (map_smul f.toLinearMap a x.1) }

end Parts

variable (k A) in
/-- Semifree modules over an algebra `A` in degree zero, as chain complexes of `A`-modules: the
terms are the homogeneous parts. -/
noncomputable def semifreeComplex :
    SemifreeModuleCat (CommDGAlgCat.ofAlgebra k A).obj ⥤ ChainComplex (ModuleCat.{u} A) ℤ where
  obj M := ChainComplex.of (fun n => ModuleCat.of A (part M.toDGModule n))
    (partBoundary M.toDGModule) (partBoundary_comp M.toDGModule)
  map {M N} f := ChainComplex.ofHom (partMap f.hom) fun n => by
    simp only [ChainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (f.hom.map_d x.1).symm)

/-- A semifree module, as a tuple with one position. -/
noncomputable def semifreeSingle (R : CommDGAlgCat.{u} k) :
    SemifreeModuleCat R.obj ⥤ SemifreeOperators R where
  obj M := ⟨FinPtd.of 1, fun _ => M⟩
  map {M N} f :=
    ⟨⟨𝟙 R, 𝟙 _, fun a => MultilinearMap.ofSemilinear (𝟙 R.obj) (fun _ => M.toDGModule) a
      (ModuleTuple.fibre_id a) N.toDGModule f.hom.toLinearMap.toAddMonoidHom f.hom.map_mem
      (fun r u => f.hom.toLinearMap.map_smul r u) f.hom.map_d⟩, rfl⟩
  map_id M := Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl)
  map_comp {L M N} f g := Subtype.ext (ModuleTuple.Hom.ext
    (Category.id_comp _).symm (Category.id_comp _).symm fun j x => by
      change g.hom.toLinearMap (f.hom.toLinearMap (x j).val) =
        ((crossing (fun a : Fin 1 => some a) (fibre (fun a : Fin 1 => some a) j)
          fun a => (x a).degree).negOnePow : ℤ) •
            g.hom.toLinearMap (f.hom.toLinearMap (x j).val)
      rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      rintro a - b - ⟨hab, -⟩
      exact hab.ne (Subsingleton.elim a b))

end SatakeTheory
