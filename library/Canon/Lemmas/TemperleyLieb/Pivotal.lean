import Canon.Lemmas.CategoryTheory.ExactPairingHom
import Canon.Lemmas.TemperleyLieb.Rainbow
import Canon.TensorCat.Pivotal
import Canon.Lemmas.TensorCat.PivotalOfDuals

/-!
# The Temperley–Lieb category is rigid, pivotal and spherical

Every object `n` of the Temperley–Lieb category is its own dual: the coevaluation is the rainbow
cup and the evaluation is the rainbow cap on `n + n` points. The mate of a morphism is its
rotation by a half turn, the same pairings make `n` a dual of itself on the other side, and the
resulting pivotal structure is spherical: closing up a diagram on the left or on the right
gives the same number of loops.

* `TLCat.exactPairing`, `TLCat.rightRigidCategory`: the duals;
* `TLCat.rightAdjointMate_eq_rotLin`: the mate of a morphism is its rotation;
* `TLCat.pivotalCategory`, `TLCat.isSpherical`: the pivotal structure, and its sphericality;
* `TLCat.leftTrace_eq`, `TLCat.rightTrace_eq`: the traces as closures by the rainbow cup and
  the rainbow cap;
* `TLCat.exists_leftTrace_single`: the left trace of a diagram is a power of the loop value,
  with the exponent determined by the number of colourings that the diagram fixes.
-/

open CategoryTheory MonoidalCategory

namespace TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- The rainbow cup and the rainbow cap make the object `n` of the Temperley–Lieb category its
own dual. -/
@[instance_reducible]
noncomputable def TLCat.exactPairing (n : ℕ) :
    ExactPairing (TLCat.obj k δ n) (TLCat.obj k δ n) where
  coevaluation' := (Finsupp.single (Diagram.rainbowCup n) 1 : Diagram 0 (n + n) →₀ k)
  evaluation' := (Finsupp.single (Diagram.rainbowCap n) 1 : Diagram (n + n) 0 →₀ k)
  coevaluation_evaluation' :=
    (rainbowCap_zigzag n (congrArg (TLCat.obj k δ) (Nat.add_assoc n n n)).symm
      ((congrArg (TLCat.obj k δ) (Nat.add_zero n)).trans
        (congrArg (TLCat.obj k δ) (Nat.zero_add n)).symm)).trans
      (eqToHom_trans (congrArg (TLCat.obj k δ) (Nat.add_zero n))
        (congrArg (TLCat.obj k δ) (Nat.zero_add n)).symm).symm
  evaluation_coevaluation' :=
    (rainbowCup_zigzag n (congrArg (TLCat.obj k δ) (Nat.add_assoc n n n))
      ((congrArg (TLCat.obj k δ) (Nat.zero_add n)).trans
        (congrArg (TLCat.obj k δ) (Nat.add_zero n)).symm)).trans
      (eqToHom_trans (congrArg (TLCat.obj k δ) (Nat.zero_add n))
        (congrArg (TLCat.obj k δ) (Nat.add_zero n)).symm).symm

/-- The Temperley–Lieb category is rigid: every object is its own dual, through the rainbow
cup and the rainbow cap. -/
noncomputable instance TLCat.rightRigidCategory : RightRigidCategory (TLCat k δ) where
  rightDual n := { rightDual := TLCat.obj k δ n, exact := TLCat.exactPairing n }

/-- The mate of a morphism of the Temperley–Lieb category is its rotation by a half turn. -/
theorem TLCat.rightAdjointMate_eq_rotLin {m n : ℕ} (f : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    (fᘁ : ((TLCat.obj k δ n)ᘁ : TLCat k δ) ⟶ ((TLCat.obj k δ m)ᘁ : TLCat k δ)) = rotLin f := by
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := TLCat.obj k δ m)
    (B' := ((TLCat.obj k δ m)ᘁ : TLCat k δ))
  rw [rightAdjointMate_comp_evaluation]
  exact (rotLin_slide δ f).symm

/-- Sliding: a morphism passes through the rainbow cap as its mate. -/
theorem TLCat.whiskerRight_comp_rainbowCap {m n : ℕ} (f : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    f ▷ ((TLCat.obj k δ n)ᘁ : TLCat k δ) ≫
        @ExactPairing.evaluation _ _ _ ((TLCat.obj k δ n)ᘁ : TLCat k δ) (TLCat.obj k δ n)
          (TLCat.exactPairing n) =
      TLCat.obj k δ m ◁ fᘁ ≫
        @ExactPairing.evaluation _ _ _ ((TLCat.obj k δ m)ᘁ : TLCat k δ) (TLCat.obj k δ m)
          (TLCat.exactPairing m) := by
  rw [TLCat.rightAdjointMate_eq_rotLin]
  exact slide_rotLin δ f


/-- The evaluation of the tensor product of the rainbow pairings of `y` and of `x` is the
rainbow cap on `x + y` points, up to an identification of equal objects. -/
theorem TLCat.tensor_evaluation (x y N : ℕ) (hN : N + N = x + y + (y + x)) :
    @ExactPairing.evaluation _ _ _ (TLCat.obj k δ y ⊗ TLCat.obj k δ x)
        (TLCat.obj k δ x ⊗ TLCat.obj k δ y)
        (@ExactPairing.tensor _ _ _ (TLCat.obj k δ y) (TLCat.obj k δ x) (TLCat.obj k δ y)
          (TLCat.obj k δ x) (TLCat.exactPairing y) (TLCat.exactPairing x)) =
      eqToHom (congrArg (TLCat.obj k δ) hN.symm) ≫
        (Finsupp.single (Diagram.rainbowCap N) 1 : Diagram (N + N) 0 →₀ k) := by
  refine (@ExactPairing.tensor_evaluation_eq _ _ _ (TLCat.obj k δ y) (TLCat.obj k δ x)
    (TLCat.obj k δ y) (TLCat.obj k δ x) (TLCat.exactPairing y) (TLCat.exactPairing x)).trans ?_
  have s1 : TLCat.obj k δ x ◁ (α_ (TLCat.obj k δ y) (TLCat.obj k δ y) (TLCat.obj k δ x)).inv =
      eqToHom (congrArg (fun a => TLCat.obj k δ (x + a)) (Nat.add_assoc y y x).symm) :=
    TLCat.id_tensorHom_eqToHom x (Nat.add_assoc y y x).symm
  have s2 : TLCat.obj k δ x ◁ (λ_ (TLCat.obj k δ x)).hom =
      eqToHom (congrArg (fun a => TLCat.obj k δ (x + a)) (Nat.zero_add x)) :=
    TLCat.id_tensorHom_eqToHom x (Nat.zero_add x)
  refine (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) s1
    (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) s2 rfl)))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg₂ (· ≫ ·) (eqToHom_trans (congrArg (TLCat.obj k δ) (Nat.add_assoc x y (y + x)))
    (congrArg (fun a => TLCat.obj k δ (x + a)) (Nat.add_assoc y y x).symm)) rfl).trans ?_
  exact rainbowCap_nested x y N hN _ _ _


/-- The comparison of the dual of `x ⊗ y` with the tensor product of the duals in the reverse
order is the identification of `y + x` with `x + y`. -/
theorem TLCat.rightDualTensorIso_inv (x y : ℕ) :
    (rightDualTensorIso (TLCat.obj k δ x) (TLCat.obj k δ y)).inv =
      eqToHom (congrArg (TLCat.obj k δ) (Nat.add_comm y x)) := by
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq
    (B := TLCat.obj k δ x ⊗ TLCat.obj k δ y)
    (B' := ((TLCat.obj k δ x ⊗ TLCat.obj k δ y)ᘁ : TLCat k δ))
  refine (PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation
    (@ExactPairing.tensor _ _ _ (TLCat.obj k δ x) (TLCat.obj k δ y) (TLCat.obj k δ x)
      (TLCat.obj k δ y) (TLCat.exactPairing x) (TLCat.exactPairing y))
    (TLCat.exactPairing (x + y))).trans ?_
  exact (TLCat.tensor_evaluation y x (x + y) (by omega)).trans
    (congrArg₂ (· ≫ ·) (TLCat.eqToHom_tensorHom_id (Nat.add_comm y x) (x + y)).symm rfl)

/-- The rainbow pairing of `x + y` is the tensor product of the rainbow pairings of `y` and of
`x`, under the comparison of the dual of a tensor product. -/
theorem TLCat.whiskerLeft_rightDualTensorIso_inv_comp_rainbowCap (x y : ℕ) :
    (TLCat.obj k δ x ⊗ TLCat.obj k δ y) ◁
          (rightDualTensorIso (TLCat.obj k δ x) (TLCat.obj k δ y)).inv ≫
        @ExactPairing.evaluation _ _ _ ((TLCat.obj k δ x ⊗ TLCat.obj k δ y)ᘁ : TLCat k δ)
          (TLCat.obj k δ x ⊗ TLCat.obj k δ y) (TLCat.exactPairing (x + y)) =
      @ExactPairing.evaluation _ _ _ (TLCat.obj k δ y ⊗ TLCat.obj k δ x)
        (TLCat.obj k δ x ⊗ TLCat.obj k δ y)
        (@ExactPairing.tensor _ _ _ (TLCat.obj k δ y) (TLCat.obj k δ x) (TLCat.obj k δ y)
          (TLCat.obj k δ x) (TLCat.exactPairing y) (TLCat.exactPairing x)) :=
  (congrArg₂ (· ≫ ·)
    ((congrArg (fun t => (TLCat.obj k δ x ⊗ TLCat.obj k δ y) ◁ t)
      (TLCat.rightDualTensorIso_inv x y)).trans
      (TLCat.id_tensorHom_eqToHom (x + y) (Nat.add_comm y x))) rfl).trans
    (TLCat.tensor_evaluation x y (x + y) (by omega)).symm

/-- The Temperley–Lieb category is pivotal: the rainbow pairing makes every object its own
dual on both sides. -/
noncomputable instance TLCat.pivotalCategory : PivotalCategoryB (TLCat k δ) :=
  PivotalCategoryB.ofLeftDualPairings (fun n => TLCat.exactPairing n)
    (fun f => TLCat.whiskerRight_comp_rainbowCap f)
    (fun x y => TLCat.whiskerLeft_rightDualTensorIso_inv_comp_rainbowCap x y)


/-- The left trace of an endomorphism of `n`: the rainbow cup, followed by `n` strands with the
endomorphism on their right, followed by the rainbow cap. -/
theorem TLCat.leftTrace_eq {n : ℕ} (f : TLCat.obj k δ n ⟶ TLCat.obj k δ n) :
    PivotalCategoryB.leftTrace f =
      compose δ (Finsupp.single (Diagram.rainbowCup n) (1 : k))
        (compose δ (tensorLin (Finsupp.single (Diagram.id n) (1 : k)) f)
          (Finsupp.single (Diagram.rainbowCap n) 1)) :=
  PivotalCategoryB.leftTrace_ofLeftDualPairings _ _ _ f

/-- The right trace of an endomorphism of `n`: the rainbow cup, followed by the endomorphism
with `n` strands on its right, followed by the rainbow cap. -/
theorem TLCat.rightTrace_eq {n : ℕ} (f : TLCat.obj k δ n ⟶ TLCat.obj k δ n) :
    PivotalCategoryB.rightTrace f =
      compose δ (Finsupp.single (Diagram.rainbowCup n) (1 : k))
        (compose δ (tensorLin f (Finsupp.single (Diagram.id n) 1))
          (Finsupp.single (Diagram.rainbowCap n) 1)) :=
  PivotalCategoryB.rightTrace_ofLeftDualPairings _ _ _ f

/-- The Temperley–Lieb category is spherical: closing an endomorphism on the left or on the
right gives the same multiple of the empty diagram. -/
instance TLCat.isSpherical : IsSpherical (TLCat k δ) where
  leftTrace_eq_rightTrace f :=
    (TLCat.leftTrace_eq f).trans
      ((rainbow_closure_left_eq_right δ f).trans (TLCat.rightTrace_eq f).symm)

/-- The left trace of a diagram is a power of the loop value times the identity of the unit
object, and two to the exponent is the number of colourings of the `n` points that the diagram
fixes. -/
theorem TLCat.exists_leftTrace_single {n : ℕ} (D : Diagram n n) :
    ∃ e : ℕ, PivotalCategoryB.leftTrace (X := TLCat.obj k δ n) (Finsupp.single D (1 : k)) =
        δ ^ e • 𝟙 (𝟙_ (TLCat k δ)) ∧
      2 ^ e = ∑ U : Fin n → Bool, colMatrix Bool D.1 U U := by
  obtain ⟨e, he, hc⟩ := exists_rainbow_closure_left δ D
  exact ⟨e, (TLCat.leftTrace_eq _).trans he, hc⟩

end TemperleyLiebB
