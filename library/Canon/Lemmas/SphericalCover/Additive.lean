/-
Direct sums and split idempotents in the spherical cover of a monoidal category.
-/
import Canon.Lemmas.SphericalCover.Pivotal
import Canon.Lemmas.Center.InductionPairing
import Canon.Lemmas.Pivotal.Linear
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Direct sums and split idempotents in the spherical cover

The spherical cover `TensorCat.SphericalCover C` of a linear monoidal category inherits finite
direct sums and split idempotents from `C`, and its morphism spaces are subspaces of those of
`C`.

* `TensorCat.retractPairing`: an exact pairing `(A, A')` restricts to a retract `W` of `A` and
  the retract `W'` of `A'` cut out by the mate of the idempotent of `W`;
  `TensorCat.rightMate_retract_ι`, `TensorCat.rightMate_retract_π`: the mates of the inclusion
  and of the projection of `W` are the projection and the inclusion of `W'`.
* `TensorCat.SphericalCover.retractObj`, `TensorCat.SphericalCover.isIdempotentComplete`: a
  retract of an object of the spherical cover along an idempotent of the spherical cover is an
  object of the spherical cover, so idempotents split when they split in `C`.
* `TensorCat.SphericalCover.biproductObj`, `TensorCat.SphericalCover.hasFiniteBiproducts`: the
  direct sum of the underlying objects, with the direct sum of the duals and the sums of the
  pairings, is a direct sum in the spherical cover.
* `TensorCat.SphericalCover.finite_hom`, `TensorCat.SphericalCover.algebraMap_end_bijective`:
  morphism spaces are finite dimensional when those of `C` are, and an object whose underlying
  object has only scalar endomorphisms has only scalar endomorphisms.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal

universe w v u

namespace TensorCat

section RetractPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {A A' W W' : C} [ExactPairing A A'] (ι : W ⟶ A) (π : A ⟶ W) (ι' : W' ⟶ A')
  (π' : A' ⟶ W')

/-- For a retract `W` of `A` and a retract `W'` of the dual `A'` along the mate of the
idempotent of `W`, the projection of `A'` slides through the restricted evaluation. -/
theorem retract_evaluation (h : ι ≫ π = 𝟙 W)
    (hm : π' ≫ ι' = rightMate A A' A A' (π ≫ ι)) :
    π' ▷ W ≫ (ι' ⊗ₘ ι) ≫ ε_ A A' = A' ◁ ι ≫ ε_ A A' := by
  rw [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, hm, ← whisker_exchange_assoc,
    rightMate_evaluation, ← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h]

/-- For a retract `W` of `A` and a retract `W'` of the dual `A'` along the mate of the
idempotent of `W`, the projection of `A` slides through the restricted evaluation. -/
theorem retract_evaluation' (h' : ι' ≫ π' = 𝟙 W')
    (hm : π' ≫ ι' = rightMate A A' A A' (π ≫ ι)) :
    W' ◁ π ≫ (ι' ⊗ₘ ι) ≫ ε_ A A' = ι' ▷ A ≫ ε_ A A' := by
  rw [tensorHom_def', Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whisker_exchange_assoc, ← rightMate_evaluation A A' A A' (π ≫ ι), ← hm,
    ← comp_whiskerRight_assoc, reassoc_of% h']

/-- For a retract `W` of `A` and a retract `W'` of the dual `A'` along the mate of the
idempotent of `W`, the inclusion of `W` slides through the restricted coevaluation. -/
theorem retract_coevaluation (h' : ι' ≫ π' = 𝟙 W')
    (hm : π' ≫ ι' = rightMate A A' A A' (π ≫ ι)) :
    (η_ A A' ≫ (π ⊗ₘ π')) ≫ ι ▷ W' = η_ A A' ≫ A ◁ π' := by
  rw [tensorHom_def', Category.assoc, Category.assoc, ← comp_whiskerRight, whisker_exchange,
    ← reassoc_of% coevaluation_rightMate A A' A A' (π ≫ ι), ← hm,
    ← MonoidalCategory.whiskerLeft_comp, Category.assoc, h', Category.comp_id]

/-- The pairing of a retract `W` of `A` with a retract `W'` of the dual `A'` along the mate of
the idempotent of `W`: the restrictions of the coevaluation and of the evaluation. -/
@[instance_reducible]
def retractPairing (h : ι ≫ π = 𝟙 W) (h' : ι' ≫ π' = 𝟙 W')
    (hm : π' ≫ ι' = rightMate A A' A A' (π ≫ ι)) : ExactPairing W W' where
  coevaluation' := η_ A A' ≫ (π ⊗ₘ π')
  evaluation' := (ι' ⊗ₘ ι) ≫ ε_ A A'
  evaluation_coevaluation' := by
    calc
      _ = 𝟙 _ ⊗≫ (η_ A A' ≫ π ▷ A') ▷ W ⊗≫ W ◁ (π' ▷ W ≫ (ι' ⊗ₘ ι) ≫ ε_ A A') ⊗≫ 𝟙 _ := by
        rw [tensorHom_def π π']
        monoidal
      _ = 𝟙 _ ⊗≫ η_ A A' ▷ W ⊗≫ (π ▷ A' ▷ W ≫ (W ⊗ A') ◁ ι) ⊗≫ W ◁ ε_ A A' ⊗≫ 𝟙 _ := by
        rw [retract_evaluation ι π ι' π' h hm]
        monoidal
      _ = 𝟙 _ ⊗≫ (η_ A A' ▷ W ≫ (A ⊗ A') ◁ ι) ⊗≫ (π ▷ (A' ⊗ A) ≫ W ◁ ε_ A A') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ ι ⊗≫ (η_ A A' ▷ A ⊗≫ A ◁ ε_ A A') ⊗≫ π ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ (ι ≫ π) ⊗≫ 𝟙 _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal
      _ = _ := by
        rw [h]
        monoidal
  coevaluation_evaluation' := by
    calc
      _ = 𝟙 _ ⊗≫ ι' ▷ 𝟙_ C ⊗≫ (π' ▷ 𝟙_ C ≫ W' ◁ (η_ A A' ≫ (π ⊗ₘ π'))) ⊗≫
          ((ι' ⊗ₘ ι) ≫ ε_ A A') ▷ W' ⊗≫ 𝟙 _ := by
        have h0 : 𝟙 W' = ι' ≫ π' := h'.symm
        calc
          _ = 𝟙 _ ⊗≫ 𝟙 W' ▷ 𝟙_ C ⊗≫ W' ◁ (η_ A A' ≫ (π ⊗ₘ π')) ⊗≫
              ((ι' ⊗ₘ ι) ≫ ε_ A A') ▷ W' ⊗≫ 𝟙 _ := by
            monoidal
          _ = _ := by
            rw [h0]
            monoidal
      _ = 𝟙 _ ⊗≫ ι' ▷ 𝟙_ C ⊗≫ A' ◁ (η_ A A' ≫ (π ⊗ₘ π')) ⊗≫
          (π' ▷ W ≫ (ι' ⊗ₘ ι) ≫ ε_ A A') ▷ W' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ ι' ▷ 𝟙_ C ⊗≫ A' ◁ ((η_ A A' ≫ (π ⊗ₘ π')) ≫ ι ▷ W') ⊗≫ ε_ A A' ▷ W' ⊗≫ 𝟙 _ := by
        rw [retract_evaluation ι π ι' π' h hm]
        monoidal
      _ = 𝟙 _ ⊗≫ ι' ▷ 𝟙_ C ⊗≫ A' ◁ η_ A A' ⊗≫ ((A' ⊗ A) ◁ π' ≫ ε_ A A' ▷ W') ⊗≫ 𝟙 _ := by
        rw [retract_coevaluation ι π ι' π' h' hm]
        monoidal
      _ = 𝟙 _ ⊗≫ ι' ▷ 𝟙_ C ⊗≫ (A' ◁ η_ A A' ⊗≫ ε_ A A' ▷ A') ⊗≫ 𝟙_ C ◁ π' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ (ι' ≫ π') ⊗≫ 𝟙 _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal
      _ = _ := by
        rw [h']
        monoidal

/-- The mate of the inclusion of a retract, for the restricted pairing, is the projection of
the dual. -/
theorem rightMate_retract_ι (h : ι ≫ π = 𝟙 W) (h' : ι' ≫ π' = 𝟙 W')
    (hm : π' ≫ ι' = rightMate A A' A A' (π ≫ ι)) :
    @rightMate C _ _ W W' A A' (retractPairing ι π ι' π' h h' hm) _ ι = π' := by
  let := retractPairing ι π ι' π' h h' hm
  symm
  apply CenterInduction.eq_rightMate_of_evaluation
  exact retract_evaluation ι π ι' π' h hm

/-- The mate of the projection to a retract, for the restricted pairing, is the inclusion of
the dual. -/
theorem rightMate_retract_π (h : ι ≫ π = 𝟙 W) (h' : ι' ≫ π' = 𝟙 W')
    (hm : π' ≫ ι' = rightMate A A' A A' (π ≫ ι)) :
    @rightMate C _ _ A A' W W' _ (retractPairing ι π ι' π' h h' hm) π = ι' := by
  let := retractPairing ι π ι' π' h h' hm
  symm
  apply CenterInduction.eq_rightMate_of_evaluation
  exact (retract_evaluation' ι π ι' π' h' hm).symm

end RetractPairing

namespace SphericalCover

section Retract

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (A : SphericalCover C) {W W' : C} (ι : W ⟶ A.obj) (π : A.obj ⟶ W) (ι' : W' ⟶ A.dual)
  (π' : A.dual ⟶ W') (h : ι ≫ π = 𝟙 W) (h' : ι' ≫ π' = 𝟙 W')
  (hm : π' ≫ ι' = rightMate A.obj A.dual A.obj A.dual (π ≫ ι))
  (ha : MatesAgree A.obj A.dual A.obj A.dual (π ≫ ι))

include hm ha in
/-- If the two mates of the idempotent of a retract of an object of the spherical cover agree
and the dual is cut by their common value, the idempotent is the mate of the idempotent of the
dual for the second pairing. -/
theorem retract_mate_symm :
    π ≫ ι = rightMate A.dual A.obj A.dual A.obj (π' ≫ ι') := by
  rw [hm, ha]
  exact (rightMate_leftMate A.dual A.obj A.dual A.obj (π ≫ ι)).symm

/-- The mates of the inclusion of a retract agree, for the restricted pairings. -/
theorem matesAgree_retract_ι :
    @MatesAgree C _ _ W W' A.obj A.dual (retractPairing ι π ι' π' h h' hm)
      (retractPairing ι' π' ι π h' h (retract_mate_symm A ι π ι' π' hm ha)) _ _ ι := by
  let := retractPairing ι π ι' π' h h' hm
  let := retractPairing ι' π' ι π h' h (retract_mate_symm A ι π ι' π' hm ha)
  refine (matesAgree_iff_twist _).2 ?_
  unfold SquaredNorm.twist
  rw [rightMate_retract_ι ι π ι' π' h h' hm]
  exact rightMate_retract_π ι' π' ι π h' h (retract_mate_symm A ι π ι' π' hm ha)

/-- The mates of the projection to a retract agree, for the restricted pairings. -/
theorem matesAgree_retract_π :
    @MatesAgree C _ _ A.obj A.dual W W' _ _ (retractPairing ι π ι' π' h h' hm)
      (retractPairing ι' π' ι π h' h (retract_mate_symm A ι π ι' π' hm ha)) π := by
  let := retractPairing ι π ι' π' h h' hm
  let := retractPairing ι' π' ι π h' h (retract_mate_symm A ι π ι' π' hm ha)
  refine (matesAgree_iff_twist _).2 ?_
  unfold SquaredNorm.twist
  rw [rightMate_retract_π ι π ι' π' h h' hm]
  exact rightMate_retract_ι ι' π' ι π h' h (retract_mate_symm A ι π ι' π' hm ha)

/-- A retract of an object of the spherical cover along an idempotent whose two mates agree,
with a retract of the dual along the mate, as an object of the spherical cover. -/
def retractObj : SphericalCover C where
  obj := W
  dual := W'
  pairing := retractPairing ι π ι' π' h h' hm
  copairing := retractPairing ι' π' ι π h' h (retract_mate_symm A ι π ι' π' hm ha)
  balanced f := by
    let := retractPairing ι π ι' π' h h' hm
    let := retractPairing ι' π' ι π h' h (retract_mate_symm A ι π ι' π' hm ha)
    have hf : f = ι ≫ π ≫ f := by rw [reassoc_of% h]
    have hι := matesAgree_retract_ι A ι π ι' π' h h' hm ha
    rw [hf, rightTrace_cyclic W W' A.obj A.dual ι hι, leftTrace_cyclic W W' A.obj A.dual ι hι]
    exact A.balanced _

/-- An idempotent of the spherical cover splits in the spherical cover as soon as its
underlying idempotent and the mate of the latter split. -/
theorem exists_splitting (e : A ⟶ A)
    (hs : ∃ (W : C) (ι : W ⟶ A.obj) (π : A.obj ⟶ W), ι ≫ π = 𝟙 W ∧ π ≫ ι = e.hom)
    (hs' : ∃ (W' : C) (ι' : W' ⟶ A.dual) (π' : A.dual ⟶ W'), ι' ≫ π' = 𝟙 W' ∧
      π' ≫ ι' = rightMate A.obj A.dual A.obj A.dual e.hom) :
    ∃ (B : SphericalCover C) (i : B ⟶ A) (r : A ⟶ B), i ≫ r = 𝟙 B ∧ r ≫ i = e := by
  obtain ⟨W, ι, π, h, he⟩ := hs
  obtain ⟨W', ι', π', h', he'⟩ := hs'
  have hm : π' ≫ ι' = rightMate A.obj A.dual A.obj A.dual (π ≫ ι) := by rw [he, he']
  have ha : MatesAgree A.obj A.dual A.obj A.dual (π ≫ ι) := by
    rw [he]
    exact e.agree
  exact ⟨retractObj A ι π ι' π' h h' hm ha, ⟨ι, matesAgree_retract_ι A ι π ι' π' h h' hm ha⟩,
    ⟨π, matesAgree_retract_π A ι π ι' π' h h' hm ha⟩, hom_ext h, hom_ext he⟩

/-- The spherical cover of an idempotent complete monoidal category is idempotent complete. -/
theorem isIdempotentComplete [IsIdempotentComplete C] :
    IsIdempotentComplete (SphericalCover C) :=
  ⟨fun A e he => exists_splitting A e
    (IsIdempotentComplete.idempotents_split A.obj e.hom (congrArg Hom.hom he))
    (IsIdempotentComplete.idempotents_split A.dual (rightMate A.obj A.dual A.obj A.dual e.hom)
      (by
        rw [← CenterInduction.rightMate_comp]
        exact congrArg _ (congrArg Hom.hom he)))⟩

end Retract

section Biproduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]
variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
variable {J : Type} [Fintype J] (F : J → SphericalCover C) [HasBiproduct fun j => (F j).obj]
  [HasBiproduct fun j => (F j).dual]

/-- The pairing of the direct sum of the underlying objects with the direct sum of the duals:
the sum of the pairings of the summands. -/
@[instance_reducible]
noncomputable def biproductPairing :
    ExactPairing (⨁ fun j => (F j).obj) (⨁ fun j => (F j).dual) :=
  CenterInduction.biprodPairing (fun j => (F j).obj) (fun j => (F j).dual) (fun _ => (1 : k))
    fun _ => one_ne_zero

/-- The pairing of the direct sum of the duals with the direct sum of the underlying objects:
the sum of the second pairings of the summands. -/
@[instance_reducible]
noncomputable def biproductCopairing :
    ExactPairing (⨁ fun j => (F j).dual) (⨁ fun j => (F j).obj) :=
  CenterInduction.biprodPairing (fun j => (F j).dual) (fun j => (F j).obj) (fun _ => (1 : k))
    fun _ => one_ne_zero

/-- The mates of the projection of the direct sum to a summand agree. -/
theorem matesAgree_biproduct_π (j : J) :
    @MatesAgree C _ _ (⨁ fun j => (F j).obj) (⨁ fun j => (F j).dual) (F j).obj (F j).dual
      (biproductPairing k F) (biproductCopairing k F) _ _
      (biproduct.π (fun j => (F j).obj) j) := by
  let := biproductPairing k F
  let := biproductCopairing k F
  exact (matesAgree_iff_twist _).2
    (CenterInduction.twist_biproduct_π (fun j => (F j).obj) (fun j => (F j).dual)
      (fun _ => (1 : k)) rfl rfl j one_ne_zero)

/-- The mates of the inclusion of a summand in the direct sum agree. -/
theorem matesAgree_biproduct_ι (j : J) :
    @MatesAgree C _ _ (F j).obj (F j).dual (⨁ fun j => (F j).obj) (⨁ fun j => (F j).dual)
      _ _ (biproductPairing k F) (biproductCopairing k F)
      (biproduct.ι (fun j => (F j).obj) j) := by
  let := biproductPairing k F
  let := biproductCopairing k F
  exact (matesAgree_iff_twist _).2
    (CenterInduction.twist_biproduct_ι (fun j => (F j).obj) (fun j => (F j).dual)
      (fun _ => (1 : k)) rfl rfl j one_ne_zero)

/-- The direct sum of a finite family of objects of the spherical cover: the direct sum of the
underlying objects, with the direct sum of the duals and the sums of the pairings. -/
noncomputable def biproductObj : SphericalCover C where
  obj := ⨁ fun j => (F j).obj
  dual := ⨁ fun j => (F j).dual
  pairing := biproductPairing k F
  copairing := biproductCopairing k F
  balanced f := by
    let := biproductPairing k F
    let := biproductCopairing k F
    rw [rightTrace_eq_sum_of_decomposition _ _ Finset.univ (fun j => (F j).obj)
        (fun j => (F j).dual) (fun j => biproduct.π (fun j => (F j).obj) j)
        (fun j => biproduct.ι (fun j => (F j).obj) j) (matesAgree_biproduct_π k F)
        (IsBilimit.total (biproduct.isBilimit fun j => (F j).obj)) f,
      leftTrace_eq_sum_of_decomposition _ _ Finset.univ (fun j => (F j).obj)
        (fun j => (F j).dual) (fun j => biproduct.π (fun j => (F j).obj) j)
        (fun j => biproduct.ι (fun j => (F j).obj) j) (matesAgree_biproduct_π k F)
        (IsBilimit.total (biproduct.isBilimit fun j => (F j).obj)) f]
    exact Finset.sum_congr rfl fun j _ => (F j).balanced _

/-- The bicone of the spherical cover over the direct sum of the underlying objects. -/
noncomputable def biproductBicone : Bicone F where
  pt := biproductObj k F
  π j := ⟨biproduct.π (fun j => (F j).obj) j, matesAgree_biproduct_π k F j⟩
  ι j := ⟨biproduct.ι (fun j => (F j).obj) j, matesAgree_biproduct_ι k F j⟩
  ι_π j j' := by
    refine hom_ext ?_
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl]
      exact biproduct.ι_π_self (fun j => (F j).obj) j
    · rw [dif_neg h]
      exact biproduct.ι_π_ne (fun j => (F j).obj) h

/-- The bicone of the spherical cover over the direct sum of the underlying objects is a direct
sum in the spherical cover. -/
noncomputable def biproductIsBilimit : (biproductBicone k F).IsBilimit :=
  isBilimitOfTotal _ <| hom_ext <| by
    change (forget C).map (∑ j, (biproductBicone k F).π j ≫ (biproductBicone k F).ι j) = _
    rw [Functor.map_sum]
    exact IsBilimit.total (biproduct.isBilimit fun j => (F j).obj)

include k in
/-- The spherical cover of a linear monoidal category with finite direct sums has finite direct
sums. -/
theorem hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts (SphericalCover C) :=
  ⟨fun _ => ⟨fun F => HasBiproduct.mk ⟨biproductBicone k F, biproductIsBilimit k F⟩⟩⟩

end Biproduct

section Finite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]
variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

/-- The morphism spaces of the spherical cover are finite dimensional when those of the
underlying category are: they are subspaces. -/
theorem finite_hom (hfin : ∀ V W : C, Module.Finite k (V ⟶ W)) (A B : SphericalCover C) :
    Module.Finite k (A ⟶ B) := by
  have := hfin ((forget C).obj A) ((forget C).obj B)
  exact FiniteDimensional.of_injective ((forget C).mapLinearMap k) (forget C).map_injective

/-- The endomorphisms of an object of the spherical cover are the scalars when those of its
underlying object are. -/
theorem algebraMap_end_bijective (A : SphericalCover C)
    (h : Function.Bijective (algebraMap k (End A.obj))) :
    Function.Bijective (algebraMap k (End A)) := by
  constructor
  · intro c c' hcc
    apply h.1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hcc ⊢
    exact congrArg (fun f : End A => (forget C).map f) hcc
  · intro f
    obtain ⟨c, hc⟩ := h.2 ((forget C).map f)
    refine ⟨c, hom_ext ?_⟩
    rw [Algebra.algebraMap_eq_smul_one] at hc ⊢
    exact hc

end Finite

end SphericalCover

end TensorCat
