import Canon.LanglandsStatement.Hecke.Twist

/-!
# Square roots of lines that differ by a square

The product of a square root of a line `N` with a line `R` is a square root of `N ⊗ (R ⊗ R)`.  So
half-twisted D-modules have an inverse image along a morphism under which two lines differ by the
square of a line.

## Main definitions

* `MainEquivalence.LeviTwist.rootTwist`: the map of gerbes of square roots.
* `MainEquivalence.LeviTwist.rootTwistAlong`: the map of gerbes along a morphism.
* `MainEquivalence.LeviTwist.halfTwistedAlong`: the inverse image of half-twisted D-modules.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry LanglandsStatement

namespace MainEquivalence.LeviTwist

/-- The linear map of the bilinear map of a surjective linear map is surjective. -/
theorem surjective_lift_curry {A : Type u} [CommRing A] {M N P : Type u} [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    {q : M ⊗[A] N →ₗ[A] P} (hq : Function.Surjective q) :
    Function.Surjective (TensorProduct.lift (TensorProduct.curry q)) :=
  (show TensorProduct.lift (TensorProduct.curry q) = q from TensorProduct.ext' fun _ _ => rfl) ▸ hq

variable {k : Type u} [CommRing k] {Y : ClassicalPrestack k} {N : StackLine Y} (R : StackLine Y)

/-- The pairing of a product of a square root and a line, as a map on the tensor square. -/
def twistedSquare (P : SquareRootPoint N) :
    (P.root ⊗[Y.p.obj P.point] R.module P.point) ⊗[Y.p.obj P.point]
        (P.root ⊗[Y.p.obj P.point] R.module P.point) →ₗ[Y.p.obj P.point]
      N.module P.point ⊗[Y.p.obj P.point] (R.module P.point ⊗[Y.p.obj P.point] R.module P.point) :=
  TensorProduct.map (TensorProduct.lift P.square) LinearMap.id ∘ₗ
    (TensorProduct.tensorTensorTensorComm _ _ _ _ _).toLinearMap

/-- The product of a square root and a line. -/
def twistedRoot (P : SquareRootPoint N) : SquareRootPoint (N.tensor (R.tensor R)) where
  point := P.point
  root := ModuleCat.of _ (P.root ⊗[Y.p.obj P.point] R.module P.point)
  invertible := inferInstanceAs
    (Module.Invertible _ (P.root ⊗[Y.p.obj P.point] R.module P.point))
  square := TensorProduct.curry (twistedSquare R P)
  square_surjective := surjective_lift_curry ((TensorProduct.map_surjective P.square_surjective
    (g' := LinearMap.id) Function.surjective_id).comp (LinearEquiv.surjective _))

/-- The map of a product of a square root and a line along a morphism of square roots. -/
def twistedRootMap {P Q : SquareRootPoint N} (m : P ⟶ Q) :
    P.root ⊗[Y.p.obj P.point] R.module P.point →+ Q.root ⊗[Y.p.obj Q.point] R.module Q.point :=
  semilinearTensor (σ := (Y.p.map m.point).hom.toRingHom) m.root m.root_smul (R.map m.point)
    (R.map_smul m.point)

/-- The maps of the products respect the pairings. -/
theorem map_twistedSquare {P Q : SquareRootPoint N} (m : P ⟶ Q)
    (x y : P.root ⊗[Y.p.obj P.point] R.module P.point) :
    semilinearTensor (σ := (Y.p.map m.point).hom.toRingHom) (N.map m.point) (N.map_smul _)
        (semilinearTensor (σ := (Y.p.map m.point).hom.toRingHom) (R.map m.point) (R.map_smul _)
          (R.map m.point) (R.map_smul _)) (semilinearTensor_smul _ _ _ _)
        (twistedSquare R P (x ⊗ₜ y)) =
      twistedSquare R Q (twistedRootMap R m x ⊗ₜ twistedRootMap R m y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add x x' hx hx' => simp only [map_add, TensorProduct.add_tmul, hx, hx']
  | tmul a r =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
    | tmul b s =>
      exact congrArg (· ⊗ₜ[Y.p.obj Q.point] (R.map m.point r ⊗ₜ[Y.p.obj Q.point] R.map m.point s))
        (m.map_square a b)

theorem twistedRootMap_id (P : SquareRootPoint N) :
    twistedRootMap R (𝟙 P) = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x r => exact congrArg (x ⊗ₜ[Y.p.obj P.point] ·) (R.map_id _ r)
  | add z w hz hw => simp only [map_add, hz, hw]

theorem twistedRootMap_comp {P Q T : SquareRootPoint N} (f : P ⟶ Q) (g : Q ⟶ T) :
    twistedRootMap R (f ≫ g) = (twistedRootMap R g).comp (twistedRootMap R f) := by
  refine AddMonoidHom.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x r => exact congrArg (g.root (f.root x) ⊗ₜ[Y.p.obj T.point] ·) (R.map_comp _ _ r)
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The product of square roots of a line with a further line. -/
def rootTwist (N R : StackLine Y) : (squareRootGerbe N).toBasedCategory ⥤ᵇ
    (squareRootGerbe (N.tensor (R.tensor R))).toBasedCategory where
  obj P := twistedRoot R P
  map m :=
    { point := m.point
      root := twistedRootMap R m
      root_smul := semilinearTensor_smul (σ := (Y.p.map m.point).hom.toRingHom) _ _ _ _
      span_range_root := span_range_semilinearTensor (σ := (Y.p.map m.point).hom.toRingHom)
        _ _ _ _ m.span_range_root (R.span_range_map m.point)
      map_square := map_twistedSquare R m }
  map_id P := SquareRootPoint.Hom.ext rfl (twistedRootMap_id R P)
  map_comp f g := SquareRootPoint.Hom.ext rfl (twistedRootMap_comp R f g)
  w := rfl

/-- Negation of a root negates its product with a line. -/
theorem twistedRootMap_negHom (P : SquareRootPoint N)
    (z : P.root ⊗[Y.p.obj P.point] R.module P.point) : twistedRootMap R (negHom P) z = -z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, neg_zero]
  | tmul x r =>
    exact (congrArg ((-x) ⊗ₜ[Y.p.obj P.point] ·) (R.map_id _ r)).trans (TensorProduct.neg_tmul _ _)
  | add z w hz hw => simp only [map_add, hz, hw, neg_add]

/-- The product with a line commutes with `-1`. -/
theorem rootTwist_map_negHom (P : (squareRootGerbe N).obj) :
    (rootTwist N R).map (negHom P) = negHom ((rootTwist N R).obj P) :=
  SquareRootPoint.Hom.ext rfl (AddMonoidHom.ext (twistedRootMap_negHom R P))

variable {R} {X : ClassicalPrestack k} {L : StackLine X}
  (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (e : StackLine.Iso (N.tensor (R.tensor R)) (L.pullback F))

/-- The map of gerbes of square roots along a morphism under which two lines differ by a square. -/
def rootTwistAlong : (squareRootGerbe N).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory :=
  (rootTwist N R).comp (squareRootGerbeMap F e)

/-- It lies over the morphism. -/
theorem rootTwistAlong_comp_proj : (rootTwistAlong F e).comp (squareRootGerbeProj L) =
    (squareRootGerbeProj N).comp F :=
  rfl

/-- It commutes with `-1`. -/
theorem rootTwistAlong_map_negHom (P : (squareRootGerbe N).obj) :
    (rootTwistAlong F e).map (negHom P) = negHom ((rootTwistAlong F e).obj P) :=
  (congrArg (squareRootGerbeMap F e).map (rootTwist_map_negHom R P)).trans
    (SquareRootPoint.Hom.ext (F.map_id _) rfl)

/-- The inverse image of half-twisted D-modules along a morphism under which two lines differ by a
square. -/
def halfTwistedAlong [Algebra ℚ k] : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted N :=
  SSet.Subcomplex.lift ((halfTwisted L).ι ≫ ClassicalPrestack.dmodPullback (rootTwistAlong F e))
    (range_dmodPullback_negatedSheaves_le _ fun _ he =>
      automorphismLoops_image _ (rootTwistAlong_map_negHom F e) he)

end MainEquivalence.LeviTwist
