import Canon.Lemmas.CategoryTheory.KaroubiPivotal
import Canon.Lemmas.TensorCat.FreeMod.Fusion
import Canon.Lemmas.TensorCat.TwistedPairing

/-!
# The pivotal structure of the modules over a commutative algebra with trivial twist

Let `C` be a braided monoidal category with duals and a twist `θ`, and let `A` be a commutative
algebra of `C` with `θ_A = 𝟙`.  The free module functor carries the chosen duals of `C` and the
pairings twisted by `θ` (`TensorCat.twistedPairing`) to two-sided duals of free `A`-modules.
For these the two mates of every morphism of free modules agree: a morphism `V ⟶ W ⊗ A` of
free modules is a morphism of `C` followed by the action of `A` on the unit module, and for
that action the two mates are the coevaluation of `A` followed by the inverse braiding, as
`θ_A = 𝟙`.  Hence the category of retracts of free `A`-modules is pivotal.

## Main definitions and results

* `TensorCat.FreeMod.rightMate_inc`, `TensorCat.FreeMod.leftMate_inc`,
  `TensorCat.FreeMod.exactPairing_tensor`: the free module functor commutes with mates and with
  tensor products of pairings.
* `TensorCat.FreeMod.actUnit`: the action `A ⟶ 𝟙` of `A` on the unit module, as a morphism of
  free modules, with `TensorCat.FreeMod.eq_inc_comp_whiskerLeft_actUnit` and
  `TensorCat.FreeMod.matesAgree_actUnit`.
* `TensorCat.FreeMod.matesAgree_twistedPairing`,
  `TensorCat.FreeMod.matesAgree_twistedPairing_tensor`: mates agree for the twisted pairings of
  free modules, compatibly with the tensor product.
* `TensorCat.ProjMod.pivotal`: the pivotal structure of the category of retracts of free
  modules; `TensorCat.ProjMod.rightTrace_pivotal_f`, `TensorCat.ProjMod.leftTrace_pivotal_f`:
  its traces, in terms of free modules.
-/

open CategoryTheory MonoidalCategory MonObj Pivotal CenterInduction

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace FreeMod

variable {A : C} [MonObj A] [IsCommMonObj A]

/-! ### Mates of morphisms of `C` -/

/-- The mate of the morphism of free modules given by a morphism of `C`, for the exact pairings
of free modules given by exact pairings of `C`, is given by the mate. -/
theorem rightMate_inc (V V' W W' : C) [ExactPairing V V'] [ExactPairing W W'] (a : V ⟶ W) :
    @rightMate (FreeMod A) _ _ (of V) (of V') (of W) (of W') (exactPairing A V V')
      (exactPairing A W W') (inc a) = inc (rightMate V V' W W' a) := by
  have hη : @ExactPairing.coevaluation (FreeMod A) _ _ (of V) (of V') (exactPairing A V V') =
      inc (η_ V V') := rfl
  have hε : @ExactPairing.evaluation (FreeMod A) _ _ (of W) (of W') (exactPairing A W W') =
      inc (ε_ W W') := rfl
  dsimp only [rightMate]
  rw [hη, hε, inc_whiskerRight, whiskerLeft_inc, whiskerLeft_inc, inc_whiskerRight,
    associator_eq, rightUnitor_eq, leftUnitor_eq]
  simp only [incIso_inv, incIso_hom, ← inc_comp]

/-- The left mate of the morphism of free modules given by a morphism of `C`, for the exact
pairings of free modules given by exact pairings of `C`, is given by the left mate. -/
theorem leftMate_inc (V V' W W' : C) [ExactPairing V' V] [ExactPairing W' W] (a : V ⟶ W) :
    @leftMate (FreeMod A) _ _ (of V) (of V') (of W) (of W') (exactPairing A V' V)
      (exactPairing A W' W) (inc a) = inc (leftMate V V' W W' a) := by
  have hη : @ExactPairing.coevaluation (FreeMod A) _ _ (of V') (of V) (exactPairing A V' V) =
      inc (η_ V' V) := rfl
  have hε : @ExactPairing.evaluation (FreeMod A) _ _ (of W') (of W) (exactPairing A W' W) =
      inc (ε_ W' W) := rfl
  dsimp only [leftMate]
  rw [hη, hε, whiskerLeft_inc, inc_whiskerRight, inc_whiskerRight, whiskerLeft_inc,
    associator_eq, rightUnitor_eq, leftUnitor_eq]
  simp only [incIso_inv, incIso_hom, ← inc_comp]

/-- If the two mates of a morphism of `C` agree, so do the two mates of the morphism of free
modules that it gives. -/
theorem matesAgree_inc (V V' W W' : C) [ExactPairing V V'] [ExactPairing V' V]
    [ExactPairing W W'] [ExactPairing W' W] {a : V ⟶ W} (h : MatesAgree V V' W W' a) :
    @MatesAgree (FreeMod A) _ _ (of V) (of V') (of W) (of W') (exactPairing A V V')
      (exactPairing A V' V) (exactPairing A W W') (exactPairing A W' W) (inc a) := by
  dsimp only [MatesAgree] at h ⊢
  rw [rightMate_inc, leftMate_inc, h]

/-! ### Tensor products of pairings -/

omit [BraidedCategory C] in
/-- Two exact pairings of the same objects with the same coevaluation and the same evaluation
are equal. -/
theorem _root_.CategoryTheory.ExactPairing.ext_of_eq {X Y : C} (p q : ExactPairing X Y)
    (hη : @ExactPairing.coevaluation C _ _ X Y p = @ExactPairing.coevaluation C _ _ X Y q)
    (hε : @ExactPairing.evaluation C _ _ X Y p = @ExactPairing.evaluation C _ _ X Y q) :
    p = q := by
  cases p
  cases q
  dsimp only [ExactPairing.coevaluation, ExactPairing.evaluation] at hη hε
  subst hη
  subst hε
  rfl

/-- The tensor product of the exact pairings of free modules given by two exact pairings of
`C` is the exact pairing given by their tensor product. -/
theorem exactPairing_tensor (V V' W W' : C) [ExactPairing V V'] [ExactPairing W W'] :
    @ExactPairing.tensor (FreeMod A) _ _ (of V) (of W) (of V') (of W') (exactPairing A V V')
      (exactPairing A W W') = exactPairing A (V ⊗ W) (W' ⊗ V') := by
  have hηV : @ExactPairing.coevaluation (FreeMod A) _ _ (of V) (of V') (exactPairing A V V') =
      inc (η_ V V') := rfl
  have hηW : @ExactPairing.coevaluation (FreeMod A) _ _ (of W) (of W') (exactPairing A W W') =
      inc (η_ W W') := rfl
  have hεV : @ExactPairing.evaluation (FreeMod A) _ _ (of V) (of V') (exactPairing A V V') =
      inc (ε_ V V') := rfl
  have hεW : @ExactPairing.evaluation (FreeMod A) _ _ (of W) (of W') (exactPairing A W W') =
      inc (ε_ W W') := rfl
  apply ExactPairing.ext_of_eq
  · rw [@ExactPairing.tensor_coevaluation_eq_comp (FreeMod A) _ _ (of V) (of W) (of V') (of W')
      (exactPairing A V V') (exactPairing A W W'), hηV, hηW, whiskerLeft_inc, inc_whiskerRight,
      associator_eq, associator_eq, rightUnitor_eq]
    simp only [incIso_inv, incIso_hom, inc_whiskerRight, ← inc_comp]
    exact congrArg inc (ExactPairing.tensor_coevaluation_eq_comp (X₁ := V) (X₂ := W)).symm
  · rw [@ExactPairing.tensor_evaluation_eq_comp (FreeMod A) _ _ (of V) (of W) (of V') (of W')
      (exactPairing A V V') (exactPairing A W W'), hεV, hεW, inc_whiskerRight, whiskerLeft_inc,
      associator_eq, associator_eq, leftUnitor_eq]
    simp only [incIso_inv, incIso_hom, whiskerLeft_inc, ← inc_comp]
    exact congrArg inc (ExactPairing.tensor_evaluation_eq_comp (X₁ := V) (X₂ := W)).symm

/-! ### The action of `A` on the unit module -/

/-- The morphism from the free module on `A` to the unit free module given by the identity of
`A`: through it every morphism of free modules is given by morphisms of `C`. -/
def actUnit (A : C) [MonObj A] [IsCommMonObj A] : (of A : FreeMod A) ⟶ 𝟙_ (FreeMod A) :=
  ⟨(λ_ A).inv⟩

/-- Every morphism of free modules is the morphism given by a morphism of `C` followed by the
action of `A` on the unit module. -/
theorem eq_inc_comp_whiskerLeft_actUnit {V W : FreeMod A} (f : V ⟶ W) :
    f = (inc f.hom : V ⟶ of (W.obj ⊗ A)) ≫ (W ◁ actUnit A : W ⊗ of A ⟶ W ⊗ 𝟙_ (FreeMod A)) ≫
      (ρ_ W).hom := by
  ext
  rw [rightUnitor_eq, incIso_hom, inc_comp_hom, comp_inc_hom, whiskerLeft_hom]
  simp only [actUnit, tensorUnit_obj]
  monoidal

section Twist

variable [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The two mates of the action of `A` on the unit module agree, for the duality of `A` twisted
by an automorphism of the identity functor that is trivial on `A`. -/
theorem matesAgree_actUnit (hA : θ.hom.app A = 𝟙 A) :
    @MatesAgree (FreeMod A) _ _ (of A) (of (Aᘁ : C)) (𝟙_ (FreeMod A)) (𝟙_ (FreeMod A))
      (exactPairing A A (Aᘁ : C))
      (@exactPairing C _ _ _ A _ _ (Aᘁ : C) A (twistedPairing θ A)) _ _ (actUnit A) := by
  have hη : @ExactPairing.coevaluation (FreeMod A) _ _ (of A) (of (Aᘁ : C))
      (exactPairing A A (Aᘁ : C)) = inc (η_ A (Aᘁ : C)) := rfl
  have hη' : @ExactPairing.coevaluation (FreeMod A) _ _ (of (Aᘁ : C)) (of A)
      (@exactPairing C _ _ _ A _ _ (Aᘁ : C) A (twistedPairing θ A)) =
      inc (η_ A (Aᘁ : C) ≫ (β_ (Aᘁ : C) A).inv) := by
    have h : @ExactPairing.coevaluation C _ _ (Aᘁ : C) A (twistedPairing θ A) =
        (η_ A (Aᘁ : C) ≫ (β_ (Aᘁ : C) A).inv) ≫ (Aᘁ : C) ◁ θ.inv.app A := rfl
    have hinv : θ.inv.app A = 𝟙 A := by
      have h2 : θ.hom.app A ≫ θ.inv.app A = 𝟙 A := Iso.hom_inv_id_app θ A
      rw [hA] at h2
      exact (Category.id_comp _).symm.trans h2
    rw [hinv, whiskerLeft_id, Category.comp_id] at h
    exact congrArg inc h
  have hε : ε_ (𝟙_ (FreeMod A)) (𝟙_ (FreeMod A)) = inc (ρ_ (𝟙_ C)).hom := rfl
  dsimp only [MatesAgree, rightMate, leftMate]
  ext
  rw [hη, hη', hε]
  simp only [rightUnitor_eq, leftUnitor_eq, associator_eq, whiskerLeft_inc, inc_whiskerRight,
    incIso_inv, incIso_hom, ← inc_comp]
  simp only [inc_comp_hom, comp_inc_hom, whiskerLeft_hom, whiskerRight_hom, actUnit, slide,
    tensorUnit_obj, tensorObj_obj, braiding_inv_tensorUnit_left]
  monoidal

/-- The left duality of a free module determined by an automorphism `θ` of the identity
functor of `C`: the pairing of free modules given by the pairing of `C` twisted by `θ`. -/
@[instance_reducible]
def twistedPairing (V : FreeMod A) : ExactPairing (Vᘁ : FreeMod A) V :=
  @exactPairing C _ _ _ A _ _ (V.objᘁ : C) V.obj (TensorCat.twistedPairing θ V.obj)

variable {θ}

/-- For a twist, the two mates of the identity of a tensor product of free modules agree,
between its chosen dual and the tensor product of the duals. -/
theorem matesAgree_twistedPairing_tensor (hθ : IsTwist θ) (V W : FreeMod A) :
    @MatesAgree (FreeMod A) _ _ (V ⊗ W) ((V ⊗ W)ᘁ : FreeMod A) (V ⊗ W)
      ((Wᘁ : FreeMod A) ⊗ (Vᘁ : FreeMod A)) _ (twistedPairing θ (V ⊗ W)) _
      (@ExactPairing.tensor (FreeMod A) _ _ (Wᘁ : FreeMod A) (Vᘁ : FreeMod A) W V
        (twistedPairing θ W) (twistedPairing θ V)) (𝟙 (V ⊗ W)) := by
  have h := @matesAgree_inc C _ _ _ A _ _ (V.obj ⊗ W.obj) ((V.obj ⊗ W.obj)ᘁ : C)
    (V.obj ⊗ W.obj) ((W.objᘁ : C) ⊗ (V.objᘁ : C)) _
    (TensorCat.twistedPairing θ (V.obj ⊗ W.obj)) _
    (@ExactPairing.tensor C _ _ (W.objᘁ : C) (V.objᘁ : C) W.obj V.obj
      (TensorCat.twistedPairing θ W.obj) (TensorCat.twistedPairing θ V.obj))
    (𝟙 (V.obj ⊗ W.obj)) (TensorCat.matesAgree_twistedPairing_tensor hθ V.obj W.obj)
  rw [inc_id, ← exactPairing_tensor V.obj (V.objᘁ : C) W.obj (W.objᘁ : C),
    ← @exactPairing_tensor C _ _ _ A _ _ (W.objᘁ : C) W.obj (V.objᘁ : C) V.obj
      (TensorCat.twistedPairing θ W.obj) (TensorCat.twistedPairing θ V.obj)] at h
  exact h

/-- **Morphisms of free modules slide through the twisted pairings.**  For a twist `θ` of `C`
that is trivial on the commutative algebra `A`, the two mates of every morphism of free
`A`-modules agree, for the chosen duals and the pairings twisted by `θ`. -/
theorem matesAgree_twistedPairing (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) {V W : FreeMod A}
    (f : V ⟶ W) :
    @MatesAgree (FreeMod A) _ _ V (Vᘁ : FreeMod A) W (Wᘁ : FreeMod A) _ (twistedPairing θ V) _
      (twistedPairing θ W) f := by
  -- the morphism of `C`
  have h1 : @MatesAgree (FreeMod A) _ _ V (Vᘁ : FreeMod A) (W ⊗ of A)
      ((W ⊗ of A)ᘁ : FreeMod A) _ (twistedPairing θ V) _ (twistedPairing θ (W ⊗ of A))
      (inc f.hom) :=
    @matesAgree_inc C _ _ _ A _ _ V.obj (V.objᘁ : C) (W.obj ⊗ A) ((W.obj ⊗ A)ᘁ : C) _
      (TensorCat.twistedPairing θ V.obj) _ (TensorCat.twistedPairing θ (W.obj ⊗ A)) f.hom
      (TensorCat.matesAgree_twistedPairing θ f.hom)
  -- the change of duals of the tensor product
  have h2 := matesAgree_twistedPairing_tensor hθ W (of A : FreeMod A)
  -- the action of `A`
  have h3 := @matesAgree_whiskerLeft (FreeMod A) _ _ (of A) (of (Aᘁ : C)) (𝟙_ (FreeMod A))
    (𝟙_ (FreeMod A)) (exactPairing A A (Aᘁ : C))
    (@exactPairing C _ _ _ A _ _ (Aᘁ : C) A (TensorCat.twistedPairing θ A)) _ _ W
    (Wᘁ : FreeMod A) _ (twistedPairing θ W) (actUnit A) (matesAgree_actUnit θ hA)
  -- the unitor
  have h4 := @matesAgree_rightUnitor_hom (FreeMod A) _ _ W (Wᘁ : FreeMod A) _
    (twistedPairing θ W)
  have h := @matesAgree_comp (FreeMod A) _ _ V (Vᘁ : FreeMod A) (W ⊗ of A)
    ((W ⊗ of A)ᘁ : FreeMod A) _ (twistedPairing θ V) _ (twistedPairing θ (W ⊗ of A)) W
    (Wᘁ : FreeMod A) _ (twistedPairing θ W) (inc f.hom)
    (𝟙 (W ⊗ of A) ≫ W ◁ actUnit A ≫ (ρ_ W).hom) h1
    (@matesAgree_comp (FreeMod A) _ _ (W ⊗ of A) ((W ⊗ of A)ᘁ : FreeMod A) (W ⊗ of A)
      ((of (Aᘁ : C) : FreeMod A) ⊗ (Wᘁ : FreeMod A)) _ (twistedPairing θ (W ⊗ of A))
      (@ExactPairing.tensor (FreeMod A) _ _ W (of A) (Wᘁ : FreeMod A) (of (Aᘁ : C)) _
        (exactPairing A A (Aᘁ : C)))
      (@ExactPairing.tensor (FreeMod A) _ _ (of (Aᘁ : C)) (Wᘁ : FreeMod A) (of A) W
        (twistedPairing θ (of A)) (twistedPairing θ W)) W (Wᘁ : FreeMod A) _
      (twistedPairing θ W) (𝟙 (W ⊗ of A)) (W ◁ actUnit A ≫ (ρ_ W).hom) h2
      (@matesAgree_comp (FreeMod A) _ _ (W ⊗ of A)
        ((of (Aᘁ : C) : FreeMod A) ⊗ (Wᘁ : FreeMod A)) (W ⊗ 𝟙_ (FreeMod A))
        (𝟙_ (FreeMod A) ⊗ (Wᘁ : FreeMod A))
        (@ExactPairing.tensor (FreeMod A) _ _ W (of A) (Wᘁ : FreeMod A) (of (Aᘁ : C)) _
          (exactPairing A A (Aᘁ : C)))
        (@ExactPairing.tensor (FreeMod A) _ _ (of (Aᘁ : C)) (Wᘁ : FreeMod A) (of A) W
          (twistedPairing θ (of A)) (twistedPairing θ W)) _
        (@ExactPairing.tensor (FreeMod A) _ _ (𝟙_ (FreeMod A)) (Wᘁ : FreeMod A)
          (𝟙_ (FreeMod A)) W _ (twistedPairing θ W)) W (Wᘁ : FreeMod A) _
        (twistedPairing θ W) (W ◁ actUnit A) (ρ_ W).hom h3 h4))
  rw [Category.id_comp, ← eq_inc_comp_whiskerLeft_actUnit f] at h
  exact h

end Twist

end FreeMod

namespace ProjMod

open CategoryTheory.Idempotents

variable {A : C} [MonObj A] [IsCommMonObj A] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The pivotal structure of the category of modules over a commutative algebra with
trivial twist.**  Let `θ` be a twist of a braided monoidal category `C` with duals and `A` a
commutative algebra of `C` with `θ_A = 𝟙`.  Then the category of retracts of free `A`-modules
has a pivotal structure: the one for which the left duals are the chosen right duals, by the
pairings of free modules twisted by `θ` and cut down by the idempotents. -/
@[instance_reducible]
noncomputable def pivotal (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) :
    PivotalCategoryB (ProjMod A) :=
  Karoubi.pivotalOfMatesAgree (FreeMod.twistedPairing θ)
    (fun f => FreeMod.matesAgree_twistedPairing hθ hA f)
    (fun V W => FreeMod.matesAgree_twistedPairing_tensor hθ V W)

/-- The right trace of an endomorphism of a retract of a free module is the right trace of the
underlying endomorphism of the free module, for the duality twisted by `θ`. -/
theorem rightTrace_pivotal_f (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) {P : ProjMod A}
    (f : P ⟶ P) :
    (@PivotalCategoryB.rightTrace (ProjMod A) _ _ _ (pivotal hθ hA) P f).f =
      @Pivotal.rightTrace (FreeMod A) _ _ P.X (P.Xᘁ : FreeMod A) _
        (FreeMod.twistedPairing θ P.X) f.f :=
  Karoubi.rightTrace_pivotalOfMatesAgree_f (FreeMod.twistedPairing θ)
    (fun f => FreeMod.matesAgree_twistedPairing hθ hA f)
    (fun V W => FreeMod.matesAgree_twistedPairing_tensor hθ V W) f

/-- The left trace of an endomorphism of a retract of a free module is the left trace of the
underlying endomorphism of the free module, for the duality twisted by `θ`. -/
theorem leftTrace_pivotal_f (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A) {P : ProjMod A}
    (f : P ⟶ P) :
    (@PivotalCategoryB.leftTrace (ProjMod A) _ _ _ (pivotal hθ hA) P f).f =
      @Pivotal.leftTrace (FreeMod A) _ _ P.X (P.Xᘁ : FreeMod A) _
        (FreeMod.twistedPairing θ P.X) f.f :=
  Karoubi.leftTrace_pivotalOfMatesAgree_f (FreeMod.twistedPairing θ)
    (fun f => FreeMod.matesAgree_twistedPairing hθ hA f)
    (fun V W => FreeMod.matesAgree_twistedPairing_tensor hθ V W) f

end ProjMod

end TensorCat
