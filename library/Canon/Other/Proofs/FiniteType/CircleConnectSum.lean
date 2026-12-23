import Canon.Other.Proofs.FiniteType.ChordAlgebra
import Canon.Other.Proofs.FiniteType.ChordClosure

/-!
# The graded ring of chord diagrams on the circle

Connected sum is associative and commutative, with the circle without chords as unit, so the
spaces of framed chord diagrams on the circle of all orders form a graded commutative algebra.
-/

noncomputable section

namespace Canon.FiniteType

open DirectSum FramedChordSpace

variable {R : Type*} [CommRing R] {n i j k : ℕ}

namespace FramedChordSpace

theorem degreeCast_map {X Y : Skeleton}
    (φ : ∀ n, FramedChordSpace R X n →ₗ[R] FramedChordSpace R Y n) (h : i = j)
    (x : FramedChordSpace R X i) : degreeCast h (φ i x) = φ j (degreeCast h x) := by
  subst h
  rfl

/-- Stacking on one strand is commutative, as the circle does not remember where it was cut. -/
theorem stack_comm_interval (a : FramedChordSpace R Skeleton.interval i)
    (b : FramedChordSpace R Skeleton.interval j) :
    degreeCast (add_comm i j) (stack a b) = stack b a := by
  refine closeUpEquiv.injective ?_
  refine (degreeCast_map (fun _ => closeUpEquiv.toLinearMap) (add_comm i j) _).symm.trans ?_
  induction a using induction_on with
  | diagram D =>
    induction b using induction_on with
    | diagram D' =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective D'
      simp only [stack_ofDiagram, LinearEquiv.coe_coe, closeUpEquiv_ofDiagram,
        ChordDiagram.stack_mk]
      refine degreeCast_ofDiagram (add_comm i j) (u.stack v).closeUp (v.stack u).closeUp
        (by simp) (by simp) ⟨Equiv.sumComm _ _, fun c => ?_⟩
      rcases c with c | c
      · simp only [ChordWord.closeUp, ChordWord.stack, List.map_append, List.map_map,
          Skeleton.SameOrder]
        exact List.isRotated_append
      · exact c.elim0
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- The class of the circle without chords. -/
def circleOne : FramedChordSpace R Skeleton.circle 0 := closeUpEquiv one

theorem connectSum_assoc (a : FramedChordSpace R Skeleton.circle i)
    (b : FramedChordSpace R Skeleton.circle j) (c : FramedChordSpace R Skeleton.circle k) :
    degreeCast (add_assoc i j k) (connectSum (connectSum a b) c) =
      connectSum a (connectSum b c) := by
  simp only [connectSum_apply, LinearEquiv.symm_apply_apply]
  rw [← stack_assoc]
  exact degreeCast_map (R := R) (X := Skeleton.interval) (Y := Skeleton.circle)
    (fun _ => closeUpEquiv.toLinearMap) _ _

theorem connectSum_comm (a : FramedChordSpace R Skeleton.circle i)
    (b : FramedChordSpace R Skeleton.circle j) :
    degreeCast (add_comm i j) (connectSum a b) = connectSum b a :=
  (degreeCast_map (fun _ => closeUpEquiv.toLinearMap) (add_comm i j)
    (stack (closeUpEquiv.symm a) (closeUpEquiv.symm b))).trans
    (congrArg closeUpEquiv (stack_comm_interval _ _))

theorem connectSum_one (a : FramedChordSpace R Skeleton.circle n) :
    connectSum a circleOne = a := by
  simp only [connectSum_apply, circleOne, LinearEquiv.symm_apply_apply, stack_one,
    LinearEquiv.apply_symm_apply]

theorem one_connectSum (a : FramedChordSpace R Skeleton.circle n) :
    degreeCast (zero_add n) (connectSum circleOne a) = a :=
  (connectSum_comm (R := R) circleOne a).trans (connectSum_one a)

end FramedChordSpace

instance : GradedMonoid.GOne (FramedChordSpace R Skeleton.circle) where
  one := circleOne

instance : GradedMonoid.GMul (FramedChordSpace R Skeleton.circle) where
  mul a b := connectSum a b

/-- Connected sum as the product of the graded family of chord diagrams on the circle. -/
instance : GradedMonoid.GCommMonoid (FramedChordSpace R Skeleton.circle) where
  one_mul _ := gradedMk_eq (zero_add _) (one_connectSum _)
  mul_one _ := gradedMk_eq (add_zero _) (connectSum_one _)
  mul_assoc _ _ _ := gradedMk_eq (add_assoc _ _ _) (connectSum_assoc _ _ _)
  mul_comm _ _ := gradedMk_eq (add_comm _ _) (connectSum_comm _ _)

/-- The graded semiring of chord diagrams on the circle. -/
instance : DirectSum.GSemiring (FramedChordSpace R Skeleton.circle) where
  mul_zero a := (connectSum a).map_zero
  zero_mul b := LinearMap.congr_fun (map_zero connectSum) b
  mul_add a b c := (connectSum a).map_add b c
  add_mul a b c := LinearMap.congr_fun (map_add connectSum a b) c
  natCast k := k • circleOne
  natCast_zero := zero_smul ℕ _
  natCast_succ k := succ_nsmul _ k

/-- The graded commutative ring of chord diagrams on the circle. -/
instance : DirectSum.GCommRing (FramedChordSpace R Skeleton.circle) where
  intCast k := k • circleOne
  intCast_ofNat k := natCast_zsmul _ k
  intCast_negSucc_ofNat k := negSucc_zsmul _ k
  mul_comm _ _ := gradedMk_eq (add_comm _ _) (connectSum_comm _ _)

/-- The coefficient ring maps to multiples of the circle without chords. -/
instance : DirectSum.GAlgebra R (FramedChordSpace R Skeleton.circle) where
  toFun :=
    (LinearMap.toSpanSingleton R (FramedChordSpace R Skeleton.circle 0) circleOne).toAddMonoidHom
  map_one := one_smul R (circleOne (R := R))
  map_mul r s := gradedMk_eq (zero_add 0).symm (by
    show (r * s) • (circleOne (R := R)) =
      connectSum (r • (circleOne (R := R))) (s • (circleOne (R := R)))
    simp [connectSum_one, mul_smul, smul_comm r s])
  commutes r x := gradedMk_eq (add_comm _ _) (connectSum_comm _ _)
  smul_def r x := gradedMk_eq (zero_add _).symm (by
    show degreeCast _ (r • x.2) = connectSum (r • (circleOne (R := R))) x.2
    conv_lhs => rw [← one_connectSum x.2, ← map_smul]
    simp)

end Canon.FiniteType
