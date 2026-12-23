import Canon.Lemmas.MainEquivalence.LeviTwist.LineIsos
import Canon.Lemmas.MainEquivalence.LeviTwist.RootTwist

/-!
# Inverse images of products of square roots with a line

The product of square roots with a line respects inverse images.

## Main definitions

* `MainEquivalence.LeviTwist.pullbackTwistIso`: inverse images of a line times a square.
* `MainEquivalence.LeviTwist.twistedImage`: inverse images of products of square roots with a line.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry LanglandsStatement

namespace MainEquivalence.LeviTwist

variable {k : Type u} [CommRing k] {Y Z : ClassicalPrestack k} {N R : StackLine Y}
  (F : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory)

variable (N R) in
/-- The inverse image of a line times a square. -/
def pullbackTwistIso : StackLine.Iso ((N.pullback F).tensor ((R.pullback F).tensor (R.pullback F)))
    ((N.tensor (R.tensor R)).pullback F) :=
  ((StackLine.Iso.refl _).tensor (StackLine.pullbackTensorIso F R R)).trans
    (StackLine.pullbackTensorIso F N (R.tensor R))

/-- A product of a root and a vector, read over an equal algebra. -/
def twistedImageRoot (P : SquareRootPoint (N.pullback F)) :
    P.root ⊗[Z.p.obj P.point] (R.pullback F).module P.point →+
      transportModule (F.w_obj P.point) P.root ⊗[Y.p.obj (F.obj P.point)]
        R.module (F.obj P.point) :=
  semilinearTensor (σ := (eqToHom (F.w_obj P.point).symm : Z.p.obj P.point ⟶ _).hom.toRingHom)
    (AddMonoidHom.id P.root) (fun r x => congrArg (· • x)
      congr($((eqToHom_trans (F.w_obj P.point).symm (F.w_obj P.point)).symm).hom r))
    (AddMonoidHom.id (R.module (F.obj P.point))) (fun _ _ => rfl)

/-- All elements are sums of such products. -/
theorem surjective_twistedImageRoot (P : SquareRootPoint (N.pullback F)) :
    Function.Surjective (twistedImageRoot (R := R) F P) := fun z => by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul x y => exact ⟨(show P.root from x) ⊗ₜ (show (R.pullback F).module P.point from y), rfl⟩
  | add w w' hw hw' =>
    obtain ⟨v, rfl⟩ := hw
    obtain ⟨v', rfl⟩ := hw'
    exact ⟨v + v', map_add _ _ _⟩

/-- The products have the same pairing. -/
theorem twistedSquare_twistedImageRoot (P : SquareRootPoint (N.pullback F))
    (x y : P.root ⊗[Z.p.obj P.point] (R.pullback F).module P.point) :
    (show N.module (F.obj P.point) ⊗[Y.p.obj (F.obj P.point)] (R.module (F.obj P.point)
      ⊗[Y.p.obj (F.obj P.point)] R.module (F.obj P.point)) from
        (pullbackTwistIso N R F).app P.point (twistedSquare (R.pullback F) P (x ⊗ₜ y))) =
      twistedSquare R (SquareRootPoint.image F (.refl _) P)
        (twistedImageRoot F P x ⊗ₜ twistedImageRoot F P y) := by
  let V := transportModule (F.w_obj P.point) P.root ⊗[Y.p.obj (F.obj P.point)]
    R.module (F.obj P.point)
  let q : V ⊗[Y.p.obj (F.obj P.point)] V →ₗ[Y.p.obj (F.obj P.point)]
      N.module (F.obj P.point) ⊗[Y.p.obj (F.obj P.point)] (R.module (F.obj P.point)
        ⊗[Y.p.obj (F.obj P.point)] R.module (F.obj P.point)) :=
    twistedSquare R (SquareRootPoint.image F (.refl _) P)
  let q' := ((pullbackTwistIso N R F).app P.point).toLinearMap ∘ₗ twistedSquare (R.pullback F) P
  change q' (x ⊗ₜ y) = q (twistedImageRoot F P x ⊗ₜ twistedImageRoot F P y)
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero]
    exact (map_zero q).symm
  | add x x' hx hx' =>
    rw [map_add, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add]
    exact (congrArg₂ (· + ·) hx hx').trans (map_add q _ _).symm
  | tmul a r =>
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero, map_zero]
      exact (map_zero q).symm
    | add y y' hy hy' =>
      rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add]
      exact (congrArg₂ (· + ·) hy hy').trans (map_add q _ _).symm
    | tmul b s => rfl

/-- The image of a product of a square root and a line is the product of the images. -/
def twistedImageMap (P : SquareRootPoint (N.pullback F)) :
    (SquareRootPoint.image F (pullbackTwistIso N R F) (twistedRoot (R.pullback F) P)).Hom
      (twistedRoot R (SquareRootPoint.image F (.refl _) P)) where
  point := 𝟙 (F.obj P.point)
  root := twistedImageRoot F P
  root_smul r x := (semilinearTensor_smul _ _ _ _ _ _).trans <|
    congrArg (· • twistedImageRoot F P x)
      congr($((eqToHom_trans (F.w_obj P.point) (F.w_obj P.point).symm).trans
        (Y.p.map_id (F.obj P.point)).symm).hom r)
  span_range_root := (congrArg _ (surjective_twistedImageRoot F P).range_eq).trans
    Submodule.span_univ
  map_square x y := ((N.tensor (R.tensor R)).map_id _ _).trans
    (twistedSquare_twistedImageRoot F P x y)

/-- **Products of square roots with a line** respect inverse images. -/
def twistedImage : (rootTwist (N.pullback F) (R.pullback F)).comp
    (squareRootGerbeMap F (pullbackTwistIso N R F)) ⟶
      (squareRootGerbeMap F (.refl (N.pullback F))).comp (rootTwist N R) where
  app P := twistedImageMap F P
  naturality P Q m := SquareRootPoint.Hom.ext
    ((Category.comp_id (F.map (SquareRootPoint.Hom.point m))).trans (Category.id_comp _).symm)
    (AddMonoidHom.ext fun z => by
      induction z using TensorProduct.induction_on with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | tmul x y => rfl
      | add z w hz hw =>
        exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hz hw).trans (map_add _ _ _).symm))
  isHomLift' P := IsHomLift.of_fac' (squareRootGerbe (N.tensor (R.tensor R))).p _
    (twistedImageMap F P) (F.w_obj P.point) (F.w_obj P.point)
    ((Y.p.map_id (F.obj P.point)).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (eqToHom_trans _ _)).symm)

end MainEquivalence.LeviTwist
