/-
Khovanov's field theory on a dual and on the object are perfectly paired.
-/
import Canon.Lemmas.BarNatan.DottedEval
import Canon.Models.FurtherTheory.CobordismDual.Closed
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# The pairing of the field theory with that of duals

Khovanov's field theory pairs the states of a collection of circles with one another: a state and
its complement have the value `1`, other states `0`.  A cobordism turned upside down has the
transposed matrix.  So the part of degree `q` of the field theory on the dual of a shifted
collection of circles is paired perfectly with the part of degree `-q` on the collection, and the
dual of a morphism is its adjoint.

## Main definitions

* `FurtherNotions.ColouredMirror.statePairing`: the pairing of states.
* `FurtherNotions.ColouredMirror.partPairing`: the pairing of the parts of two opposite degrees.

## Main results

* `FurtherNotions.ColouredMirror.partPairing_comp`: the dual of a morphism is its adjoint.
* `FurtherNotions.ColouredMirror.bijective_partPairing`: the pairing is perfect.
-/

namespace FurtherNotions

namespace ColouredMirror

open BarNatan CategoryTheory FurtherTheory.CobordismDual

variable {O O' : Smoothing 0} {R : Type} [CommRing R]

/-- A cobordism turned upside down has the transposed matrix, with the complements of the states. -/
theorem dottedEntry_reflectDot (C : DottedCobordism O O') (S' : Finset O'.Loop)
    (S : Finset O.Loop) : (reflectDot C).dottedEntry S' S = C.dottedEntry Sᶜ S'ᶜ := by
  unfold DottedCobordism.dottedEntry
  refine congrArg (· * _) ?_
  rw [← Finset.map_univ_equiv (swapPort O O'), show (reflectDot C).toCobordism =
    reflect C.toCobordism from rfl, image_cls_reflect, Finset.prod_map]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Function.Embedding.coeFn_mk]
  have h1 : (r.map (swapPort O O').toEmbedding).sup (reflectDot C).genus = r.sup C.genus :=
    sup_genus_reflect C.toCobordism r
  have h2 : (r.map (swapPort O O').toEmbedding).sup (reflectDot C).dots = r.sup C.dots := by
    rw [Finset.sup_map]
    exact Finset.sup_congr rfl fun p _ => congrArg C.dots (swapPort_swapPort p)
  have h3 : Cobordism.markCount S' S (r.map (swapPort O O').toEmbedding) =
      Cobordism.markCount Sᶜ S'ᶜ r := by
    unfold Cobordism.markCount
    rw [add_comm, compl_compl]
    congr 2 <;>
    · refine Finset.filter_congr fun l _ => ?_
      rw [Finset.mem_map_equiv]
      exact Iff.rfl
  rw [h1, h2, h3]

/-- The pairing of the states of a collection of circles: a state and its complement have the value
`1`, other pairs of states the value `0`. -/
def statePairing (O : Smoothing 0) (R : Type) [CommRing R] :
    (Finset O.Loop → R) →ₗ[R] (Finset O.Loop → R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun v w => ∑ S, v S * w Sᶜ)
    (fun v v' w => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun r v w => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun v w w' => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun r v w => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum])

/-- The pairing written out. -/
theorem statePairing_apply (v w : Finset O.Loop → R) :
    statePairing O R v w = ∑ S, v S * w Sᶜ := rfl

/-- A state is paired with its complement. -/
theorem statePairing_single (T T' : Finset O.Loop) :
    statePairing O R (Pi.single T 1) (Pi.single T' 1) = if Tᶜ = T' then 1 else 0 := by
  rw [statePairing_apply, Finset.sum_eq_single T]
  · rw [Pi.single_eq_same, one_mul, Pi.single_apply]
  · intro S _ hS
    rw [Pi.single_eq_of_ne hS, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The field theory on the morphisms between two collections of circles, by the matrices of
cobordisms. -/
noncomputable def fieldMap (O O' : Smoothing 0) (R : Type) [CommRing R] :
    (Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') →ₗ[R] (Finset O.Loop → R) →ₗ[R] (Finset O'.Loop → R) where
  toFun f := ((dottedFunctor R).map f).hom
  map_add' _ _ := congrArg ModuleCat.Hom.hom (Functor.map_add (F := dottedFunctor R))
  map_smul' r f := congrArg ModuleCat.Hom.hom (Functor.map_smul (dottedFunctor R) r f)

/-- **The dual of a morphism is its adjoint** for the pairing of states. -/
theorem statePairing_dualHom (h : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') (v : Finset O'.Loop → R)
    (w : Finset O.Loop → R) :
    statePairing O R (fieldMap O' O R (dualHom O O' h) v) w =
      statePairing O' R v (fieldMap O O' R h w) := by
  refine LinearMap.congr_fun (f := ((statePairing O R).flip w).comp
      (((fieldMap O' O R).flip v).comp (dualHom O O')))
    (g := (statePairing O' R v).comp ((fieldMap O O' R).flip w))
    (LinearMap.ext_on (Cob3Dotl.span_range_homMk R O O') ?_) h
  rintro _ ⟨C, rfl⟩
  have h1 : ∀ S, fieldMap O' O R (dualHom O O' (Cob3Dotl.homMk R C)) v S =
      ∑ T, v T * ((C.dottedEntry Sᶜ Tᶜ : ℤ) : R) := fun S => by
    rw [dualHom_homMk]
    refine (dottedFunctor_map_homMk R (reflectDot C) v S).trans ?_
    exact Finset.sum_congr rfl fun T _ => by rw [dottedEntry_reflectDot]
  have h2 : ∀ T, fieldMap O O' R (Cob3Dotl.homMk R C) w T =
      ∑ S, w S * ((C.dottedEntry S T : ℤ) : R) := fun T => dottedFunctor_map_homMk R C w T
  change ∑ S, fieldMap O' O R (dualHom O O' (Cob3Dotl.homMk R C)) v S * w Sᶜ =
    ∑ T, v T * fieldMap O O' R (Cob3Dotl.homMk R C) w Tᶜ
  simp only [h1, h2, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Equiv.sum_comp (compl_involutive (α := Finset O.Loop)).toPerm]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Function.Involutive.coe_toPerm, compl_compl]
  ring

/-- The coordinates of an element of the field theory of a degree, at the states. -/
noncomputable def stateCoord (q : ℤ) (X : ShiftedDotted R 0) :
    (ShiftedDotted.emptyShifted R q ⟶ X) →ₗ[R]
      (Finset (Cob3Dotl.smoothing R X.obj.obj).Loop → R) :=
  (dottedEval R (Smoothing.circles 0) (Cob3Dotl.smoothing R X.obj.obj)).comp
    ((Submodule.subtype _).comp
      (ShiftedDotted.homLinearEquiv R (ShiftedDotted.emptyShifted R q) X).toLinearMap)

/-- The elements of the basis have one coordinate. -/
theorem stateCoord_closedHomBasis (q : ℤ) (X : ShiftedDotted R 0)
    (T : (Cob3Dotl.smoothing R X.obj.obj).StatesOfDegree (q - X.obj.shift)) :
    stateCoord q X (ShiftedDotted.closedHomBasis R q X T) = Pi.single T.1 1 := by
  have h : ((Cob3Dotl.homogeneousBasis R (Smoothing.circles 0) (Cob3Dotl.smoothing R X.obj.obj)
      (q - X.obj.shift) T : Cob3Dotl.homogeneous R (Smoothing.circles 0) _ (q - X.obj.shift)) :
        Cob3Dotl.of R (Smoothing.circles 0) ⟶ Cob3Dotl.of R (Cob3Dotl.smoothing R X.obj.obj)) =
      Cob3Dotl.homMk R (DottedCobordism.dotDisks (Smoothing.circles 0) _ T.1) := by
    rw [Cob3Dotl.homogeneousBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
      Module.Basis.span_apply]
    exact dottedDisksBasis_apply R _ _ T.1
  refine (congrArg (dottedEval R (Smoothing.circles 0) (Cob3Dotl.smoothing R X.obj.obj)) h).trans ?_
  exact dottedEvalEquiv_homMk_dotDisks R (Smoothing.circles 0) _ T.1

/-- Composition with a morphism applies its matrix. -/
theorem stateCoord_comp (q : ℤ) {X Y : ShiftedDotted R 0} (f : ShiftedDotted.emptyShifted R q ⟶ X)
    (h : X ⟶ Y) :
    stateCoord q Y (f ≫ h) = fieldMap _ _ R h.hom (stateCoord q X f) :=
  dottedEval_comp (O₀ := Smoothing.circles 0) (O' := Cob3Dotl.smoothing R X.obj.obj)
    (O'' := Cob3Dotl.smoothing R Y.obj.obj) f.hom h.hom

/-- The pairing of the part of degree `q` of the dual with the part of degree `-q`. -/
noncomputable def partPairing (q : ℤ) (X : ShiftedDotted R 0) :
    (ShiftedDotted.emptyShifted R q ⟶ dualObj X) →ₗ[R]
      Module.Dual R (ShiftedDotted.emptyShifted R (-q) ⟶ X) :=
  (statePairing (Cob3Dotl.smoothing R X.obj.obj) R).compl₁₂ (stateCoord q (dualObj X))
    (stateCoord (-q) X)

/-- **The dual of a morphism is its adjoint** on the parts of the field theory. -/
theorem partPairing_comp (q : ℤ) {X Y : ShiftedDotted R 0} (h : X ⟶ Y)
    (g : ShiftedDotted.emptyShifted R q ⟶ dualObj Y) (f : ShiftedDotted.emptyShifted R (-q) ⟶ X) :
    partPairing q X (g ≫ dualMap h) f = partPairing q Y g (f ≫ h) := by
  change statePairing _ R (stateCoord q (dualObj X) (g ≫ dualMap h)) (stateCoord (-q) X f) =
    statePairing _ R (stateCoord q (dualObj Y) g) (stateCoord (-q) Y (f ≫ h))
  rw [stateCoord_comp, stateCoord_comp]
  exact statePairing_dualHom h.hom _ _

/-- **The pairing is perfect**: the part of degree `q` of the dual is the dual of the part of degree
`-q`. -/
theorem bijective_partPairing (q : ℤ) (X : ShiftedDotted R 0) :
    Function.Bijective (partPairing q X) := by
  let b := ShiftedDotted.closedHomBasis R q (dualObj X)
  let b' := ShiftedDotted.closedHomBasis R (-q) X
  let c := complState (Cob3Dotl.smoothing R X.obj.obj) (d := q - -X.obj.shift)
    (e := -q - X.obj.shift) (by ring)
  have h : partPairing q X = (b.equiv b'.dualBasis c).toLinearMap := by
    refine b.ext fun T => b'.ext fun T' => ?_
    have h1 : b.equiv b'.dualBasis c (b T) (b' T') = if T' = c T then 1 else 0 :=
      (congrArg (fun φ => φ (b' T')) (b.equiv_apply T b'.dualBasis c)).trans
        (b'.dualBasis_apply_self (c T) T')
    have h2 : stateCoord q (dualObj X) (b T) = Pi.single T.1 1 := stateCoord_closedHomBasis q _ T
    have h3 : stateCoord (-q) X (b' T') = Pi.single T'.1 1 := stateCoord_closedHomBasis (-q) X T'
    have h4 : T' = c T ↔ (T.1)ᶜ = T'.1 := ⟨fun h => h ▸ rfl, fun h => Subtype.ext h.symm⟩
    refine Eq.trans ((congrArg₂ (fun v w => statePairing _ R v w) h2 h3).trans
      (statePairing_single T.1 T'.1)) (Eq.trans ?_ h1.symm)
    by_cases h : T' = c T
    · exact (if_pos (h4.1 h)).trans (if_pos h).symm
    · exact (if_neg fun h' => h (h4.2 h')).trans (if_neg h).symm
  rw [h]
  exact (b.equiv b'.dualBasis c).bijective

end ColouredMirror

end FurtherNotions
