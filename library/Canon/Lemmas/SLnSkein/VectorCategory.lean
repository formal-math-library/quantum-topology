/-
The ribbon category of strands coloured by the vector representation.
-/
import Canon.Lemmas.Pivotal.CurlRibbon
import Canon.Lemmas.SLnSkein.VectorBraiding

/-!
# The ribbon category of strands coloured by the vector representation

The words in the two directions of a strand, with the morphisms natural for the crossings and
commuting with the twists, form a linear braided category in which every word has the reversed
word of the opposite directions as its dual, by the turns, and in which the twist is a ribbon
structure.

## Main definitions

* `SLnSkein.VectorCat R n v`: the category.
* `SLnSkein.VectorCat.twist R n v`: its twist.

## Main results

* `SLnSkein.cupMat_crossing`, `SLnSkein.crossing_capMat`: a turn absorbs a crossing as a curl.
* `SLnSkein.VectorCat.isRibbon_twist`: the twist is a ribbon structure.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ}

/-- **A crossing next to a turn is a curl**, for a turn with its ends on the right. -/
theorem cupMat_crossing (v : Rˣ) (x : Bool) :
    cupMat v ≫ (crossing v x (!x)).hom =
      (↑(curlConst n v)⁻¹ : R) • (cupMat v : 𝟙_ _ ⟶ strandObj R n ⊗ strandObj R n) := by
  ext ⟨⟩ ⟨c, d⟩
  rw [RMat.comp_apply, RMat.sum_tensorObj, RMat.smul_apply]
  have e : crossWeight v x (!x) = (mixNeg v : Fin n → _) := by cases x <;> simp [crossWeight]
  have hterm : ∀ a : Fin n, (wallConst v a : R) * mixNeg v a a.rev c d =
      (wallConst v c : R) * (rNeg v d a c.rev a * (loopWeight v a : R)) := by
    intro a
    rw [mixNeg, Fin.rev_rev, ← wallConst_div_rev, Units.val_mul, Units.val_mul]
    ring
  simp only [crossing, pairMat, e, cupMat, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum, sum_rNeg_mul_loopWeight,
    mul_ite, mul_zero, mul_ite, mul_zero, mul_comm]

/-- **A crossing next to a turn is a curl**, for a turn with its ends on the left. -/
theorem crossing_capMat (v : Rˣ) (x : Bool) :
    (crossing v x (!x)).hom ≫ capMat v =
      (↑(curlConst n v)⁻¹ : R) • (capMat v : strandObj R n ⊗ strandObj R n ⟶ 𝟙_ _) := by
  ext ⟨a, b⟩ ⟨⟩
  rw [RMat.comp_apply, RMat.sum_tensorObj, RMat.smul_apply]
  have h := congrFun (congrFun (cupMat_crossing (n := n) v x) PUnit.unit) (a, b)
  rw [RMat.comp_apply, RMat.sum_tensorObj, RMat.smul_apply] at h
  simp only [crossing, pairMat, cupMat, capMat, mul_ite, ite_mul, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h ⊢
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  calc ∑ e : Fin n, crossWeight v x (!x) a b e.rev e * (↑(wallConst v e)⁻¹ : R)
      = ↑(wallConst v a * wallConst v a.rev)⁻¹ *
          ∑ e : Fin n, (wallConst v e.rev : R) * crossWeight v x (!x) e.rev e.rev.rev a b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [inv_wallConst_eq v e a, crossWeight_comm v x (!x) e.rev, Fin.rev_rev]
        ring
    _ = ↑(wallConst v a * wallConst v a.rev)⁻¹ *
          (if b = a.rev then (↑(curlConst n v)⁻¹ : R) * wallConst v a else 0) := by
        rw [← h]
        exact congrArg _ (Equiv.sum_comp Fin.revPerm
          fun e => (wallConst v e : R) * crossWeight v x (!x) e e.rev a b)
    _ = _ := by
        by_cases hb : b = a.rev
        · subst hb
          rw [if_pos rfl, if_pos (Fin.rev_rev a).symm, inv_wallConst_eq v a.rev a, Fin.rev_rev]
          ring
        · rw [if_neg hb, if_neg (fun e : a = b.rev => hb (by rw [e, Fin.rev_rev])), mul_zero]

/-- A turn with its ends on the right commutes with the twist. -/
theorem cupMat_twist (v : Rˣ) (x : Bool) :
    cupMat v ≫ ((vectorBraiding (R := R) n v).twist (.tensor (.gen x) (.gen !x))).hom =
      cupMat v := by
  have hb : (crossing (n := n) v (!x) x).hom = (crossing v x (!x)).hom := by
    simp only [crossing, crossWeight_symm v (!x) x]
  simp only [GenBraiding.twist, GenBraiding.braid, GenBraiding.braidR, Iso.trans_hom,
    tensorIso_hom, scalarIso, hb]
  rw [← Category.assoc, cupMat_crossing, Linear.smul_comp, ← Category.assoc, cupMat_crossing,
    Linear.smul_comp, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, id_whiskerRight, MonoidalCategory.whiskerLeft_id]
  simp [smul_smul, ← mul_assoc]

/-- A turn with its ends on the left commutes with the twist. -/
theorem twist_capMat (v : Rˣ) (x : Bool) :
    ((vectorBraiding (R := R) n v).twist (.tensor (.gen x) (.gen !x))).hom ≫ capMat v =
      capMat v := by
  have hb : (crossing (n := n) v (!x) x).hom = (crossing v x (!x)).hom := by
    simp only [crossing, crossWeight_symm v (!x) x]
  simp only [GenBraiding.twist, GenBraiding.braid, GenBraiding.braidR, Iso.trans_hom,
    tensorIso_hom, scalarIso, hb, MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
    Category.assoc, crossing_capMat, smul_smul]
  simp [← mul_assoc]

/-- The word of the opposite directions read backwards. -/
def Word.dual : Word Bool → Word Bool
  | .unit => .unit
  | .gen a => .gen !a
  | .tensor l r => .tensor r.dual l.dual

/-- **The category of strands coloured by the vector representation of quantum `sl(n)`.** -/
abbrev VectorCat (R : Type u) [CommRing R] (n : ℕ) (v : Rˣ) :=
  GenBraiding.RibObj (vectorBraiding (R := R) n v)

namespace VectorCat

variable (v : Rˣ)

/-- The turn with its ends on the right as a morphism. -/
def cup (x : Bool) : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor (.gen x) (.gen !x)⟩ :=
  ⟨⟨cupMat v, isNatural_cupMat v x⟩,
    GenBraiding.NatObj.hom_ext ((Category.id_comp _).trans (cupMat_twist v x).symm)⟩

/-- The turn with its ends on the left as a morphism. -/
def cap (x : Bool) : (⟨.tensor (.gen !x) (.gen x)⟩ : VectorCat R n v) ⟶ ⟨.unit⟩ :=
  ⟨⟨capMat v, by
      have h := isNatural_capMat (n := n) v (!x)
      rwa [Bool.not_not] at h⟩,
    GenBraiding.NatObj.hom_ext (by
      have h := twist_capMat (n := n) v (!x)
      rw [Bool.not_not] at h
      exact h.trans (Category.comp_id _).symm)⟩

/-- The turns pair a strand with the strand of the opposite direction. -/
@[implicit_reducible]
def genPairing (x : Bool) :
    ExactPairing (⟨.gen x⟩ : VectorCat R n v) ⟨.gen !x⟩ where
  coevaluation' := cup v x
  evaluation' := cap v x
  coevaluation_evaluation' :=
    GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext (cupMat_capMat v))
  evaluation_coevaluation' :=
    GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext (capMat_cupMat v))

/-- A word is paired with its dual. -/
@[implicit_reducible]
def pairing : ∀ w : Word Bool, ExactPairing (⟨w⟩ : VectorCat R n v) ⟨w.dual⟩
  | .unit => exactPairingUnit
  | .gen x => genPairing v x
  | .tensor l r =>
    @ExactPairing.tensor (VectorCat R n v) _ _ ⟨l⟩ ⟨r⟩ ⟨l.dual⟩ ⟨r.dual⟩ (pairing l) (pairing r)

instance : RightRigidCategory (VectorCat R n v) where
  rightDual X :=
    { rightDual := ⟨X.word.dual⟩
      exact := pairing v X.word }

variable (R n) in
/-- The twist of the category. -/
abbrev twist : 𝟭 (VectorCat R n v) ≅ 𝟭 (VectorCat R n v) :=
  GenBraiding.ribTwist (vectorBraiding (R := R) n v)

/-- The twist of a strand is the constant of a curl. -/
theorem twist_gen (x : Bool) : (twist R n v).hom.app ⟨.gen x⟩ =
    (curlConst n v : R) • 𝟙 (⟨.gen x⟩ : VectorCat R n v) :=
  GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext rfl)

/-- **The twist is a ribbon structure.** -/
theorem isRibbon_twist : TensorCat.IsRibbon (twist R n v) := by
  refine ⟨GenBraiding.isTwist_ribTwist, fun X => ?_⟩
  obtain ⟨w⟩ := X
  induction w with
  | unit =>
    let _ : ExactPairing (𝟙_ (VectorCat R n v)) (⟨.unit⟩ : VectorCat R n v) := pairing v .unit
    exact GenBraiding.isTwist_ribTwist.rightMate_app_unit (⟨.unit⟩ : VectorCat R n v)
  | gen x =>
    have h : ((⟨.gen x⟩ : VectorCat R n v)ᘁ : VectorCat R n v) = ⟨.gen !x⟩ := rfl
    rw [twist_gen]
    refine Eq.trans ?_ (twist_gen v (!x)).symm
    simp [rightAdjointMate]
    rfl
  | tensor l r hl hr =>
    exact GenBraiding.isTwist_ribTwist.rightMate_app_tensor_rightDual
      (X := (⟨l⟩ : VectorCat R n v)) (Y := ⟨r⟩) hl hr

end VectorCat

end SLnSkein
