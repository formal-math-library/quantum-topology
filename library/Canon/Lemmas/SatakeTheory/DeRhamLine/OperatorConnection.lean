import Canon.DerivedGeometry.DG.LineConnection
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom

/-!
# Connections from operators on complexes over the ground ring

A chain endomorphism `D` of a semifree complex over the ground ring gives the connection
`δ ⊗ 1 + 1 ⊗ D` on its base change.  If `D` and `X` satisfy `D X = X D + 1` and `t` is a coordinate
for `δ`, then `t ⊗ 1 - 1 ⊗ X` is an endomorphism of this module with connection.

## Main definitions

* `SatakeTheory.ConnectionModule.ofOperator δ D`: the connection `δ ⊗ 1 + 1 ⊗ D`;
* `SatakeTheory.ConnectionModule.coordinateMap`: the endomorphism `t ⊗ 1 - 1 ⊗ X`.
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (δ : DGDerivation R)

/-- A *coordinate* for a derivation: a cycle of degree zero with derivative one. -/
structure DGDerivation.IsCoordinate (t : R.obj.carrier) : Prop where
  /-- It has degree zero. -/
  mem : t ∈ R.obj.deg 0
  /-- It is a cycle. -/
  d_eq_zero : R.obj.d t = 0
  /-- Its derivative is one. -/
  map_eq_one : δ.toLinearMap t = 1

/-- Elements of degree zero commute with all scalars. -/
theorem smul_comm_of_mem_zero {t : R.obj.carrier} (ht : t ∈ R.obj.deg 0) (M : DGModule R.obj)
    (r : R.obj.carrier) (x : M.carrier) : t • r • x = r • t • x := by
  induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => rw [zero_smul, smul_zero, zero_smul]
  | add a b ha hb => rw [add_smul, smul_add, ha, hb, add_smul]
  | @homogeneous m a =>
    rw [smul_smul_comm_of_mem M ht a.2, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]

/-- Additive maps out of a semifree module that agree on the multiples of the generators. -/
theorem SemifreeModule.addHom_ext_gen {A : DGAlgCat.{u} k} {M : SemifreeModule A} {G : Type u}
    [AddCommGroup G] {f g : M.toDGModule.carrier →+ G}
    (h : ∀ (i : M.basis) (r : A.carrier), f (r • (M.gen i).val) = g (r • (M.gen i).val)) :
    f = g := by
  let f' : (M.basis →₀ A.carrier) →+ G := f
  let g' : (M.basis →₀ A.carrier) →+ G := g
  suffices f' = g' from this
  refine Finsupp.addHom_ext fun i r => ?_
  have e : (Finsupp.single i r : M.basis →₀ A.carrier) = r • Finsupp.single i (1 : A.carrier) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e]
  exact h i r

/-- Multiplication by a coordinate, as a map of dg modules. -/
def DGDerivation.IsCoordinate.mul {δ : DGDerivation R} {t : R.obj.carrier}
    (ht : DGDerivation.IsCoordinate δ t) (M : DGModule R.obj) : M ⟶ M where
  toLinearMap :=
    { toFun := fun u => t • u
      map_add' := smul_add t
      map_smul' := smul_comm_of_mem_zero ht.mem M }
  map_mem hu := by simpa using M.smul_mem ht.mem hu
  map_d u := by
    change t • M.d u = M.d (t • u)
    rw [M.d_smul u ht.mem, ht.d_eq_zero, zero_smul, zero_add, Int.negOnePow_zero, Units.val_one,
      one_smul]

namespace ConnectionModule

variable {N N' : SemifreeModule (groundAlgebra k).obj}

/-- The base change of a complex over the ground ring. -/
abbrev extended (R : CommDGAlgCat.{u} k) (N : SemifreeModule (groundAlgebra k).obj) :
    DGModule R.obj :=
  (N.baseChange (unitMap R).hom).toDGModule

/-- The derivation applied to the coefficients of the elements of a base change. -/
def coefficientDel (N : SemifreeModule (groundAlgebra k).obj) :
    (extended R N).carrier →+ (extended R N).carrier :=
  (constantConnection δ N).del

theorem coefficientDel_smul (r : R.obj.carrier) (u : (extended R N).carrier) :
    coefficientDel δ N (r • u) = δ.toLinearMap r • u + r • coefficientDel δ N u :=
  (constantConnection δ N).del_smul r u

theorem coefficientDel_d (u : (extended R N).carrier) :
    coefficientDel δ N ((extended R N).d u) = (extended R N).d (coefficientDel δ N u) :=
  (constantConnection δ N).del_d u

/-- The constants have zero derivative. -/
theorem coefficientDel_toBaseChange (x : N.basis →₀ k) :
    coefficientDel δ N (N.toBaseChange (unitMap R).hom x) = 0 :=
  Finsupp.ext fun i => δ.map_algebraMap (x i)

theorem coefficientDel_gen (i : (N.baseChange (unitMap R).hom).basis) :
    coefficientDel δ N ((N.baseChange (unitMap R).hom).gen i).val = 0 :=
  (congrArg (coefficientDel δ N) (SemifreeModule.toBaseChange_gen (unitMap R).hom i).symm).trans
    (coefficientDel_toBaseChange δ _)

/-- The extension of a map of complexes over the ground ring. -/
abbrev extendedHom (R : CommDGAlgCat.{u} k) (f : N.toDGModule ⟶ N'.toDGModule) :
    extended R N ⟶ extended R N' :=
  SemifreeModule.baseChangeHom (unitMap R).hom f

theorem extendedHom_id (N : SemifreeModule (groundAlgebra k).obj) :
    extendedHom R (𝟙 N.toDGModule) = 𝟙 _ :=
  SemifreeModule.baseChangeHom_id _

theorem extendedHom_zero : extendedHom R (0 : N.toDGModule ⟶ N'.toDGModule) = 0 :=
  (N.baseChange (unitMap R).hom).hom_ext fun i =>
    (SemifreeModule.baseChangeHom_gen (unitMap R).hom _ i).trans
      (map_zero (N'.toBaseChange (unitMap R).hom))

/-- The derivation of the coefficients commutes with the extended maps. -/
theorem coefficientDel_extendedHom (f : N.toDGModule ⟶ N'.toDGModule)
    (u : (extended R N).carrier) :
    coefficientDel δ N' ((extendedHom R f).toLinearMap u) =
      (extendedHom R f).toLinearMap (coefficientDel δ N u) := by
  let F := (extendedHom R f).toLinearMap
  refine DFunLike.congr_fun (SemifreeModule.addHom_ext_gen
    (f := (coefficientDel δ N').comp F.toAddMonoidHom)
    (g := F.toAddMonoidHom.comp (coefficientDel δ N)) fun i r => ?_) u
  change coefficientDel δ N' (F (r • _)) = F (coefficientDel δ N (r • _))
  have h : coefficientDel δ N' (F ((N.baseChange (unitMap R).hom).gen i).val) = 0 :=
    (congrArg (coefficientDel δ N') (SemifreeModule.baseChangeHom_gen (unitMap R).hom f i)).trans
      (coefficientDel_toBaseChange δ _)
  rw [map_smul, coefficientDel_smul, coefficientDel_smul, coefficientDel_gen, h, smul_zero,
    add_zero, smul_zero, add_zero, map_smul]

/-- The connection `δ ⊗ 1 + 1 ⊗ D` on the base change of a complex over the ground ring. -/
def ofOperator (D : N.toDGModule ⟶ N.toDGModule) : ConnectionModule δ where
  toSemifree := N.baseChange (unitMap R).hom
  del := coefficientDel δ N + (extendedHom R D).toLinearMap.toAddMonoidHom
  del_mem hu := add_mem ((constantConnection δ N).del_mem hu) ((extendedHom R D).map_mem hu)
  del_smul r u := by
    change coefficientDel δ N (r • u) + (extendedHom R D).toLinearMap (r • u) =
      δ.toLinearMap r • u + r • (coefficientDel δ N u + (extendedHom R D).toLinearMap u)
    rw [coefficientDel_smul, map_smul, smul_add, add_assoc]
  del_d u := (congrArg (· + _) (coefficientDel_d δ u)).trans
    ((congrArg (_ + ·) ((extendedHom R D).map_d u)).trans (map_add (extended R N).d _ _).symm)

theorem ofOperator_del (D : N.toDGModule ⟶ N.toDGModule) (u : (extended R N).carrier) :
    (ofOperator δ D).del u = coefficientDel δ N u + (extendedHom R D).toLinearMap u := rfl

/-- For the operator zero this is the constant connection. -/
theorem ofOperator_zero_del (u : (extended R N).carrier) :
    (ofOperator δ (0 : N.toDGModule ⟶ N.toDGModule)).del u = (constantConnection δ N).del u := by
  rw [ofOperator_del, extendedHom_zero]
  exact add_zero _

/-- On the elements `1 ⊗ m` the connection is the operator. -/
theorem ofOperator_del_toBaseChange (D : N.toDGModule ⟶ N.toDGModule) (x : N.basis →₀ k) :
    (ofOperator δ D).del (N.toBaseChange (unitMap R).hom x) =
      N.toBaseChange (unitMap R).hom (D.toLinearMap x) :=
  (congrArg₂ (· + ·) (coefficientDel_toBaseChange δ x)
    (SemifreeModule.baseChangeHom_toBaseChange (unitMap R).hom D x)).trans (zero_add _)

variable {δ} {t : R.obj.carrier} (ht : DGDerivation.IsCoordinate δ t) {D X : N.toDGModule ⟶ N.toDGModule}

/-- The map `t ⊗ 1 - 1 ⊗ X` of dg modules. -/
def coordinateSub (X : N.toDGModule ⟶ N.toDGModule) : extended R N ⟶ extended R N :=
  ht.mul (extended R N) - extendedHom R X

theorem coordinateSub_apply (u : (extended R N).carrier) :
    (coordinateSub ht X).toLinearMap u = t • u - (extendedHom R X).toLinearMap u := rfl

/-- The commutation relation after base change. -/
theorem extendedHom_extendedHom (hDX : X ≫ D = D ≫ X + 𝟙 _) (u : (extended R N).carrier) :
    (extendedHom R D).toLinearMap ((extendedHom R X).toLinearMap u) =
      (extendedHom R X).toLinearMap ((extendedHom R D).toLinearMap u) + u := by
  have h := congrArg (extendedHom R) hDX
  rw [extendedHom, extendedHom, SemifreeModule.baseChangeHom_comp, SemifreeModule.baseChangeHom_add,
    SemifreeModule.baseChangeHom_comp, SemifreeModule.baseChangeHom_id] at h
  exact congrArg (fun g : extended R N ⟶ extended R N => g.toLinearMap u) h

theorem coordinateSub_del (hDX : X ≫ D = D ≫ X + 𝟙 _) (u : (extended R N).carrier) :
    (coordinateSub ht X).toLinearMap
        (coefficientDel δ N u + (extendedHom R D).toLinearMap u) =
      coefficientDel δ N ((coordinateSub ht X).toLinearMap u) +
        (extendedHom R D).toLinearMap ((coordinateSub ht X).toLinearMap u) := by
  rw [coordinateSub_apply, coordinateSub_apply, map_sub, map_sub, coefficientDel_smul,
    ht.map_eq_one, one_smul, map_smul, extendedHom_extendedHom hDX, coefficientDel_extendedHom,
    map_add, smul_add]
  abel

/-- The endomorphism `t ⊗ 1 - 1 ⊗ X` of the module with connection `δ ⊗ 1 + 1 ⊗ D`, for
`D X = X D + 1` and a coordinate `t`. -/
def coordinateMap (hDX : X ≫ D = D ≫ X + 𝟙 _) : ofOperator δ D ⟶ ofOperator δ D where
  toLinearMap := (coordinateSub ht X).toLinearMap
  map_mem := (coordinateSub ht X).map_mem
  map_d := (coordinateSub ht X).map_d
  map_del := coordinateSub_del ht hDX

end ConnectionModule

end SatakeTheory
