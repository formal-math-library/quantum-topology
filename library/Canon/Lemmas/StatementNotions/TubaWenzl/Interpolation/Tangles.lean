/-
Drawn families of interpolation data are the values of tangle diagrams.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TangleValue
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Generator
import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.Category

/-!
# Tangles in the category of interpolation data

* `StatementNotions.Interpolation.gen`, `StatementNotions.Interpolation.genPairing`: the object of
  degree one is its own dual by the cup and the cap.
* `StatementNotions.Interpolation.isTangleValue_of_gen`: a drawn family is the value of a tangle
  diagram.
-/

namespace StatementNotions

open KazhdanWenzl TubaWenzl WordArray CategoryTheory MonoidalCategory

namespace Interpolation

attribute [local instance] fintype decidableEq

variable (D : Interpolation)

/-- The object of degree one. -/
abbrev gen : D.Cat := ⟨1⟩

/-- The object of degree one is its own dual, by the cup and the cap. -/
@[implicit_reducible]
noncomputable def genPairing : ExactPairing D.gen D.gen where
  coevaluation' := homMk (fun i => (D.datum i).C) (by
    have h := (Gen.cup (D := D) 0).mem_hom
    simp only [padR_zero (D.datum _).C_mem] at h
    exact h)
  evaluation' := homMk (fun i => (D.datum i).D) (by
    have h := (Gen.cap (D := D) 0).mem_hom
    simp only [padR_zero (D.datum _).D_mem] at h
    exact h)
  coevaluation_evaluation' := hom_ext fun i => (D.datum i).genPairing.coevaluation_evaluation'
  evaluation_coevaluation' := hom_ext fun i => (D.datum i).genPairing.evaluation_coevaluation'

/-- The degree of a tensor power of the generating object. -/
theorem tensorPow_gen_as : ∀ n, (BraidRep.tensorPow D.gen n).as = n
  | 0 => rfl
  | n + 1 => (Nat.add_comm 1 _).trans (congrArg (· + 1) (tensorPow_gen_as n))

variable {D}

/-- The arrays of a composite with an isomorphism of equal degrees before it. -/
theorem isoOfEq_hom_comp_val {X Y Z : D.Cat} (h : X.as = Y.as) (f : Y ⟶ Z) :
    ((isoOfEq h).hom ≫ f).1 = f.1 := funext fun i => by
  change comp Y.as (one ℂ (D.ι i) X.as) (f.1 i) = f.1 i
  rw [h]
  exact one_comp (WordSystem.val_mem_space (pr i f))

/-- The arrays of a composite with the inverse of an isomorphism of equal degrees before it. -/
theorem isoOfEq_inv_comp_val {X Y Z : D.Cat} (h : X.as = Y.as) (f : X ⟶ Z) :
    ((isoOfEq h).inv ≫ f).1 = f.1 := funext fun i =>
  one_comp (WordSystem.val_mem_space (pr i f))

/-- The arrays of a composite with an isomorphism of equal degrees after it. -/
theorem comp_isoOfEq_hom_val {X Y Z : D.Cat} (h : Y.as = Z.as) (f : X ⟶ Y) :
    (f ≫ (isoOfEq h).hom).1 = f.1 := funext fun i =>
  comp_one (WordSystem.val_mem_space (pr i f))

/-- The braiding of the generating object with itself has the crossings as arrays. -/
theorem braiding_gen_hom_val :
    (β_ D.gen D.gen).hom.1 = fun i => (D.datum i).X :=
  funext fun i => (D.datum i).braiding_gen_val

/-- Its inverse has the inverse crossings as arrays. -/
theorem braiding_gen_inv_val :
    (β_ D.gen D.gen).inv.1 = fun i => (D.datum i).Xinv := by
  have h := (Gen.crossingInv (D := D) 0).mem_hom
  simp only [padR_zero (D.datum _).Xinv_mem] at h
  have e : (homMk (fun i => (D.datum i).Xinv) h : D.gen ⊗ D.gen ⟶ D.gen ⊗ D.gen) =
      (β_ D.gen D.gen).inv := (Iso.comp_hom_eq_id _).1 (Subtype.ext (funext fun i => by
    change comp 2 (D.datum i).Xinv ((β_ D.gen D.gen).hom.1 i) = one ℂ (D.ι i) 2
    rw [braiding_gen_hom_val, (D.datum i).Xinv_X]))
  exact (congrArg Subtype.val e).symm

/-- **Tangles.** A drawn family is the value of a tangle diagram. -/
theorem isTangleValue_of_gen {m n : ℕ} {G : D.Arrays} (hG : D.Gen m n G) :
    ∀ f : BraidRep.tensorPow D.gen m ⟶ BraidRep.tensorPow D.gen n, f.1 = G →
      IsTangleValue D.genPairing m n f := by
  have hm : ∀ {m n : ℕ} {G : D.Arrays}, D.Gen m n G →
      G ∈ D.hom (BraidRep.tensorPow D.gen m).as (BraidRep.tensorPow D.gen n).as := fun h => by
    rw [tensorPow_gen_as, tensorPow_gen_as]
    exact h.mem_hom
  induction hG with
  | one n =>
    intro f hf
    have e : f = 𝟙 _ := Subtype.ext (hf.trans (by
      change _ = fun i => one ℂ (D.ι i) (BraidRep.tensorPow D.gen n).as
      rw [tensorPow_gen_as]))
    rw [e]
    exact .id n
  | @comp m n p F G hF hG ihF ihG =>
    intro f hf
    have e : f = (homMk F (hm hF) : BraidRep.tensorPow D.gen m ⟶ BraidRep.tensorPow D.gen n) ≫
        homMk G (hm hG) := Subtype.ext (hf.trans (by
      change _ = fun i => comp (BraidRep.tensorPow D.gen n).as (F i) (G i)
      rw [tensorPow_gen_as]))
    rw [e]
    exact (ihF _ rfl).comp (ihG _ rfl)
  | @strand m n F hF ih =>
    intro f hf
    have e : f = D.gen ◁ (homMk F (hm hF) :
        BraidRep.tensorPow D.gen m ⟶ BraidRep.tensorPow D.gen n) := Subtype.ext hf
    rw [e]
    exact (ih _ rfl).strand
  | crossing n =>
    intro f hf
    have e : f = (BraidRep.braidFirst D.gen (BraidRep.tensorPow D.gen n)).hom :=
      Subtype.ext (hf.trans (by
        rw [BraidRep.braidFirst_hom]
        refine .trans ?_ (isoOfEq_inv_comp_val _ _).symm
        refine .trans ?_ (comp_isoOfEq_hom_val _ _).symm
        change _ = fun i => padR 2 2 ((β_ D.gen D.gen).hom.1 i) (BraidRep.tensorPow D.gen n).as
        rw [tensorPow_gen_as, braiding_gen_hom_val]))
    rw [e]
    exact .crossing n
  | crossingInv n =>
    intro f hf
    have e : f = (BraidRep.braidFirst D.gen (BraidRep.tensorPow D.gen n)).inv :=
      Subtype.ext (hf.trans (by
        change _ = (((α_ D.gen D.gen (BraidRep.tensorPow D.gen n)).inv ≫
          (β_ D.gen D.gen).inv ▷ BraidRep.tensorPow D.gen n) ≫
            (α_ D.gen D.gen (BraidRep.tensorPow D.gen n)).hom).1
        refine .trans ?_ (comp_isoOfEq_hom_val _ _).symm
        refine .trans ?_ (isoOfEq_inv_comp_val _ _).symm
        change _ = fun i => padR 2 2 ((β_ D.gen D.gen).inv.1 i) (BraidRep.tensorPow D.gen n).as
        rw [tensorPow_gen_as, braiding_gen_inv_val]))
    rw [e]
    exact .crossingInv n
  | cup n =>
    intro f hf
    have e : f = (λ_ (BraidRep.tensorPow D.gen n)).inv ≫
        D.genPairing.coevaluation' ▷ BraidRep.tensorPow D.gen n ≫
          (α_ D.gen D.gen (BraidRep.tensorPow D.gen n)).hom := Subtype.ext (hf.trans (by
      refine .trans ?_ (isoOfEq_inv_comp_val _ _).symm
      refine .trans ?_ (comp_isoOfEq_hom_val _ _).symm
      change _ = fun i => padR 0 2 (D.datum i).C (BraidRep.tensorPow D.gen n).as
      rw [tensorPow_gen_as]))
    rw [e]
    exact .cup n
  | cap n =>
    intro f hf
    have e : f = (α_ D.gen D.gen (BraidRep.tensorPow D.gen n)).inv ≫
        D.genPairing.evaluation' ▷ BraidRep.tensorPow D.gen n ≫
          (λ_ (BraidRep.tensorPow D.gen n)).hom := Subtype.ext (hf.trans (by
      refine .trans ?_ (isoOfEq_inv_comp_val _ _).symm
      refine .trans ?_ (comp_isoOfEq_hom_val _ _).symm
      change _ = fun i => padR 2 0 (D.datum i).D (BraidRep.tensorPow D.gen n).as
      rw [tensorPow_gen_as]))
    rw [e]
    exact .cap n

end Interpolation

end StatementNotions
