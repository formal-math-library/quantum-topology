import Canon.Other.Proofs.FiniteType.UnframedConnectSum

/-!
# The graded ring of unframed chord diagrams on the circle

The connected sum of diagrams modulo the four-term and one-term relations is associative,
commutative and has the circle without chords as unit.
-/

noncomputable section

namespace Canon.FiniteType

open DirectSum

variable {R : Type*} [CommRing R] {n i j k : ℕ}

namespace ChordSpace

theorem gradedMk_ofFramed {a : FramedChordSpace R Skeleton.circle i}
    {b : FramedChordSpace R Skeleton.circle j}
    (h : (GradedMonoid.mk i a : GradedMonoid (FramedChordSpace R Skeleton.circle)) =
      GradedMonoid.mk j b) :
    (GradedMonoid.mk i (ofFramed R a) : GradedMonoid (ChordSpace R Skeleton.circle)) =
      GradedMonoid.mk j (ofFramed R b) :=
  congrArg (Sigma.map id fun n => ofFramed R (X := Skeleton.circle) (n := n)) h

/-- The class of the circle without chords. -/
def circleOne : ChordSpace R Skeleton.circle 0 := ofFramed R FramedChordSpace.circleOne

end ChordSpace

open ChordSpace

instance : GradedMonoid.GOne (ChordSpace R Skeleton.circle) where
  one := ChordSpace.circleOne

instance : GradedMonoid.GMul (ChordSpace R Skeleton.circle) where
  mul a b := ChordSpace.connectSum a b

/-- Connected sum as the product of the graded family of unframed diagrams on the circle. -/
instance : GradedMonoid.GCommMonoid (ChordSpace R Skeleton.circle) where
  one_mul := by
    rintro ⟨n, a⟩
    obtain ⟨a, rfl⟩ := ofFramed_surjective R a
    exact (congrArg (GradedMonoid.mk _) (connectSum_ofFramed _ _)).trans
      (gradedMk_ofFramed (one_mul (GradedMonoid.mk n a)))
  mul_one := by
    rintro ⟨n, a⟩
    obtain ⟨a, rfl⟩ := ofFramed_surjective R a
    exact (congrArg (GradedMonoid.mk _) (connectSum_ofFramed _ _)).trans
      (gradedMk_ofFramed (mul_one (GradedMonoid.mk n a)))
  mul_assoc := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩
    obtain ⟨a, rfl⟩ := ofFramed_surjective R a
    obtain ⟨b, rfl⟩ := ofFramed_surjective R b
    obtain ⟨c, rfl⟩ := ofFramed_surjective R c
    show GradedMonoid.mk _ (connectSum (connectSum _ _) _) =
      GradedMonoid.mk _ (connectSum _ (connectSum _ _))
    simp only [connectSum_ofFramed]
    exact gradedMk_ofFramed
      (mul_assoc (GradedMonoid.mk i a) (GradedMonoid.mk j b) (GradedMonoid.mk k c))
  mul_comm := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    obtain ⟨a, rfl⟩ := ofFramed_surjective R a
    obtain ⟨b, rfl⟩ := ofFramed_surjective R b
    show GradedMonoid.mk _ (connectSum _ _) = GradedMonoid.mk _ (connectSum _ _)
    simp only [connectSum_ofFramed]
    exact gradedMk_ofFramed (mul_comm (GradedMonoid.mk i a) (GradedMonoid.mk j b))

/-- The graded semiring of unframed chord diagrams on the circle. -/
instance : DirectSum.GSemiring (ChordSpace R Skeleton.circle) where
  mul_zero a := (ChordSpace.connectSum a).map_zero
  zero_mul b := LinearMap.congr_fun (map_zero ChordSpace.connectSum) b
  mul_add a b c := (ChordSpace.connectSum a).map_add b c
  add_mul a b c := LinearMap.congr_fun (map_add ChordSpace.connectSum a b) c
  natCast k := k • ChordSpace.circleOne
  natCast_zero := zero_smul ℕ _
  natCast_succ k := succ_nsmul _ k

/-- The graded commutative ring of unframed chord diagrams on the circle. -/
instance : DirectSum.GCommRing (ChordSpace R Skeleton.circle) where
  intCast k := k • ChordSpace.circleOne
  intCast_ofNat k := natCast_zsmul _ k
  intCast_negSucc_ofNat k := negSucc_zsmul _ k
  mul_comm := GradedMonoid.GCommMonoid.mul_comm

/-- The coefficient ring maps to multiples of the circle without chords. -/
instance : DirectSum.GAlgebra R (ChordSpace R Skeleton.circle) where
  toFun :=
    (LinearMap.toSpanSingleton R (ChordSpace R Skeleton.circle 0)
      ChordSpace.circleOne).toAddMonoidHom
  map_one := one_smul R (ChordSpace.circleOne (R := R))
  map_mul r s := by
    show GradedMonoid.mk 0 ((r * s) • (ChordSpace.circleOne (R := R))) =
      GradedMonoid.mk _ (ChordSpace.connectSum (r • (ChordSpace.circleOne (R := R)))
        (s • (ChordSpace.circleOne (R := R))))
    simp only [ChordSpace.circleOne, ← map_smul, connectSum_ofFramed]
    exact gradedMk_ofFramed (FramedChordSpace.gradedMk_eq (zero_add 0).symm (by
      simp [FramedChordSpace.connectSum_one, mul_smul, smul_comm r s]))
  commutes r x := mul_comm _ x
  smul_def r x := by
    obtain ⟨n, x⟩ := x
    obtain ⟨a, rfl⟩ := ofFramed_surjective R x
    show GradedMonoid.mk n (r • ofFramed R a) =
      GradedMonoid.mk _
        (ChordSpace.connectSum (r • (ChordSpace.circleOne (R := R))) (ofFramed R a))
    simp only [ChordSpace.circleOne, ← map_smul, connectSum_ofFramed]
    exact gradedMk_ofFramed (FramedChordSpace.gradedMk_eq (zero_add n).symm (by
      conv_lhs => rw [← FramedChordSpace.one_connectSum a, ← map_smul]
      simp))

end Canon.FiniteType
