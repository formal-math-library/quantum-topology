/-
The ribbon category of strands whose crossings satisfy the Hecke relation `X - X⁻¹ = q - q⁻¹`.
-/
import Canon.Lemmas.SLnSkein.VectorSkein

/-!
# The Hecke model of the skein

The crossings of strands coloured by the vector representation of quantum `sl(n)` are `v⁻²` times
crossings with the Hecke relation at `q = v ^ (2 n)`.  Multiplying the crossing of two strands by
`v ^ (± 2)`, with the sign of the product of their directions, and the curl by `v²` keeps every
slide across a turn, so it gives a ribbon category of words again.  For odd `n` its curl is `q ^ n`
and its circle is `(q ^ n - q ^ (-n)) / (q - q⁻¹)`: these are the skein relations of the symmetric
colouring at `a = q ^ n`.

## Main definitions and results

* `SLnSkein.HeckeCat R n v`: the category.
* `SLnSkein.HeckeCat.isRibbon_twist`: it is ribbon.
* `SLnSkein.HeckeCat.braiding_sub_inv`, `twist_gen_eq`, `circle_mul`: the skein relations.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The factor on the crossing of strands with the directions `x` and `y`. -/
def heckeFactor (v : Rˣ) (x y : Bool) : Rˣ :=
  if x = y then v ^ 2 else (v ^ 2)⁻¹

/-- The factor is symmetric. -/
theorem heckeFactor_symm (v : Rˣ) (x y : Bool) : heckeFactor v x y = heckeFactor v y x := by
  simp only [heckeFactor, eq_comm]

/-- The factors of a strand with two opposite strands cancel. -/
theorem heckeFactor_mul_not (v : Rˣ) (x z : Bool) :
    (heckeFactor v x z : R) * heckeFactor v (!x) z = 1 := by
  rw [← Units.val_mul]
  cases x <;> cases z <;> simp [heckeFactor]

/-- **The generators**: strands of the two directions with Hecke crossings and their curl. -/
@[reducible] def heckeBraiding (n : ℕ) (v : Rˣ) : GenBraiding (RMat R) Bool where
  obj _ := strandObj R n
  b x y := crossing v x y ≪≫ scalarIso (heckeFactor v x y) _
  t _ := scalarIso (v ^ 2 * curlConst n v) (strandObj R n)

/-- A crossing of the model. -/
theorem heckeBraiding_b_hom (v : Rˣ) (x y : Bool) :
    ((heckeBraiding n v).b x y).hom =
      (heckeFactor v x y : R) • (crossing (n := n) v x y).hom := by
  simp [scalarIso]

/-- A crossing next to two generators. -/
theorem hecke_braidR_pair (v : Rˣ) (a c z : Bool) :
    ((heckeBraiding n v).braidR (.tensor (.gen a) (.gen c)) z).hom =
      ((heckeFactor v a z : R) * heckeFactor v c z) •
        ((vectorBraiding n v).braidR (.tensor (.gen a) (.gen c)) z).hom := by
  simp only [GenBraiding.braidR, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, scalarIso, Linear.comp_smul, Category.comp_id,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    smul_smul]

/-- A crossing next to two generators, on the left. -/
theorem hecke_braidL_pair (v : Rˣ) (a c z : Bool) :
    ((heckeBraiding n v).braidL z (.tensor (.gen a) (.gen c))).hom =
      ((heckeFactor v z a : R) * heckeFactor v z c) •
        ((vectorBraiding n v).braidL z (.tensor (.gen a) (.gen c))).hom := by
  simp only [GenBraiding.braidL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, scalarIso, Linear.comp_smul, Category.comp_id,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    smul_smul, mul_comm]

/-- **The generators satisfy the braid relations.** -/
theorem isBraided_heckeBraiding (v : Rˣ) : (heckeBraiding (R := R) n v).IsBraided := by
  intro a c
  have h := isBraided_vectorBraiding (R := R) (n := n) v a c
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [hecke_braidR_pair, hecke_braidR_pair, heckeBraiding_b_hom,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [show (crossing (n := n) v a c).hom ▷ _ ≫ _ = _ from h.right z]
    congr 1
    ring
  · rw [hecke_braidL_pair, hecke_braidL_pair, heckeBraiding_b_hom,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [show _ ◁ (crossing (n := n) v a c).hom ≫ _ = _ from h.left z]
    congr 1
    ring

/-- **The generators are balanced.** -/
theorem isBalanced_heckeBraiding (v : Rˣ) : (heckeBraiding (R := R) n v).IsBalanced :=
  ⟨isBraided_heckeBraiding v, fun a => (GenBraiding.IsNatural.id (.gen a)).smul _⟩

instance (v : Rˣ) : Fact (heckeBraiding (R := R) n v).IsBalanced :=
  ⟨isBalanced_heckeBraiding v⟩

/-- A turn with its ends on the right is natural. -/
theorem isNatural_cupMat_hecke (v : Rˣ) (x : Bool) :
    (heckeBraiding n v).IsNatural (u := .unit) (w := .tensor (.gen x) (.gen !x))
      (cupMat v) := by
  have h := isNatural_cupMat (n := n) v x
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [hecke_braidR_pair, heckeFactor_mul_not, one_smul]
    exact h.right z
  · rw [hecke_braidL_pair, heckeFactor_symm v z x, heckeFactor_symm v z (!x),
      heckeFactor_mul_not, one_smul]
    exact h.left z

/-- A turn with its ends on the left is natural. -/
theorem isNatural_capMat_hecke (v : Rˣ) (x : Bool) :
    (heckeBraiding n v).IsNatural (u := .tensor (.gen x) (.gen !x)) (w := .unit)
      (capMat v) := by
  have h := isNatural_capMat (n := n) v x
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [hecke_braidR_pair, heckeFactor_mul_not, one_smul]
    exact h.right z
  · rw [hecke_braidL_pair, heckeFactor_symm v z x, heckeFactor_symm v z (!x),
      heckeFactor_mul_not, one_smul]
    exact h.left z

/-- The twist of two opposite strands is the one of the unscaled generators. -/
theorem hecke_twist_pair (v : Rˣ) (x : Bool) :
    ((heckeBraiding (R := R) n v).twist (.tensor (.gen x) (.gen !x))).hom =
      ((vectorBraiding (R := R) n v).twist (.tensor (.gen x) (.gen !x))).hom := by
  simp only [GenBraiding.twist, GenBraiding.braid, GenBraiding.braidR, Iso.trans_hom,
    tensorIso_hom, scalarIso, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, smul_smul]
  congr 1
  cases x <;>
  · simp [heckeFactor]
    linear_combination
      ((curlConst n v : R) * curlConst n v * (((v : R) * ↑v⁻¹) ^ 3 + ((v : R) * ↑v⁻¹) ^ 2 +
        (v : R) * ↑v⁻¹ + 1)) * v.mul_inv

/-- **The category of strands with Hecke crossings.** -/
abbrev HeckeCat (R : Type u) [CommRing R] (n : ℕ) (v : Rˣ) :=
  GenBraiding.RibObj (heckeBraiding (R := R) n v)

namespace HeckeCat

variable (v : Rˣ)

/-- The strand of a direction. -/
abbrev strand (x : Bool) : HeckeCat R n v := ⟨.gen x⟩

/-- The turn with its ends on the right as a morphism. -/
def cup (x : Bool) : (⟨.unit⟩ : HeckeCat R n v) ⟶ ⟨.tensor (.gen x) (.gen !x)⟩ :=
  ⟨⟨cupMat v, isNatural_cupMat_hecke v x⟩,
    GenBraiding.NatObj.hom_ext ((Category.id_comp _).trans
      (((congrArg (cupMat v ≫ ·) (hecke_twist_pair v x)).trans (cupMat_twist v x)).symm))⟩

/-- The turn with its ends on the left as a morphism. -/
def cap (x : Bool) : (⟨.tensor (.gen !x) (.gen x)⟩ : HeckeCat R n v) ⟶ ⟨.unit⟩ :=
  ⟨⟨capMat v, by
      have h := isNatural_capMat_hecke (n := n) v (!x)
      rwa [Bool.not_not] at h⟩,
    GenBraiding.NatObj.hom_ext (by
      have h := (congrArg (· ≫ capMat v) (hecke_twist_pair (R := R) (n := n) v (!x))).trans
        (twist_capMat v (!x))
      rw [Bool.not_not] at h
      exact h.trans (Category.comp_id _).symm)⟩

/-- The turns pair a strand with the strand of the opposite direction. -/
@[implicit_reducible]
def genPairing (x : Bool) :
    ExactPairing (⟨.gen x⟩ : HeckeCat R n v) ⟨.gen !x⟩ where
  coevaluation' := cup v x
  evaluation' := cap v x
  coevaluation_evaluation' :=
    GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext (cupMat_capMat v))
  evaluation_coevaluation' :=
    GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext (capMat_cupMat v))

/-- A word is paired with its dual. -/
@[implicit_reducible]
def pairing : ∀ w : Word Bool, ExactPairing (⟨w⟩ : HeckeCat R n v) ⟨w.dual⟩
  | .unit => exactPairingUnit
  | .gen x => genPairing v x
  | .tensor l r =>
    @ExactPairing.tensor (HeckeCat R n v) _ _ ⟨l⟩ ⟨r⟩ ⟨l.dual⟩ ⟨r.dual⟩ (pairing l) (pairing r)

instance : RightRigidCategory (HeckeCat R n v) where
  rightDual X :=
    { rightDual := ⟨X.word.dual⟩
      exact := pairing v X.word }

variable (R n) in
/-- The twist of the category. -/
abbrev twist : 𝟭 (HeckeCat R n v) ≅ 𝟭 (HeckeCat R n v) :=
  GenBraiding.ribTwist (heckeBraiding (R := R) n v)

/-- The twist of a strand is the constant of a curl. -/
theorem twist_gen (x : Bool) : (twist R n v).hom.app (strand v x) =
    ((v ^ 2 * curlConst n v : Rˣ) : R) • 𝟙 (strand (R := R) (n := n) v x) :=
  GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext rfl)

/-- **The twist is a ribbon structure.** -/
theorem isRibbon_twist : TensorCat.IsRibbon (twist R n v) := by
  refine ⟨GenBraiding.isTwist_ribTwist, fun X => ?_⟩
  obtain ⟨w⟩ := X
  induction w with
  | unit =>
    let _ : ExactPairing (𝟙_ (HeckeCat R n v)) (⟨.unit⟩ : HeckeCat R n v) := pairing v .unit
    exact GenBraiding.isTwist_ribTwist.rightMate_app_unit (⟨.unit⟩ : HeckeCat R n v)
  | gen x =>
    have h : ((⟨.gen x⟩ : HeckeCat R n v)ᘁ : HeckeCat R n v) = ⟨.gen !x⟩ := rfl
    rw [twist_gen]
    refine Eq.trans ?_ (twist_gen v (!x)).symm
    simp [rightAdjointMate]
    rfl
  | tensor l r hl hr =>
    exact GenBraiding.isTwist_ribTwist.rightMate_app_tensor_rightDual
      (X := (⟨l⟩ : HeckeCat R n v)) (Y := ⟨r⟩) hl hr

/-- **The Hecke relation** of the crossing of two parallel strands. -/
theorem braiding_sub_inv (x : Bool) :
    (β_ (strand (R := R) (n := n) v x) (strand v x)).hom -
        (β_ (strand (R := R) (n := n) v x) (strand v x)).inv =
      ((qParam n v : R) - ↑(qParam n v)⁻¹) • 𝟙 (strand (R := R) (n := n) v x ⊗ strand v x) := by
  rw [sub_eq_iff_eq_add]
  refine GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext ?_)
  show (crossing v x x ≪≫ scalarIso (heckeFactor v x x) _).hom =
    ((qParam n v : R) - ↑(qParam n v)⁻¹) • 𝟙 (strandObj R n ⊗ strandObj R n) +
      (crossing v x x ≪≫ scalarIso (heckeFactor v x x) _).inv
  refine RMat.hom_ext fun p q => ?_
  simp only [Iso.trans_hom, Iso.trans_inv, scalarIso, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Category.id_comp, RMat.add_apply, RMat.smul_apply, RMat.id_apply,
    heckeFactor, if_true, ← sub_eq_iff_eq_add]
  show ((v ^ 2 : Rˣ) : R) * crossWeight v x x p.1 p.2 q.1 q.2 -
    (((v ^ 2)⁻¹ : Rˣ) : R) * crossInvWeight v x x p.1 p.2 q.1 q.2 = _
  simp only [crossWeight, crossInvWeight, if_true, ← inv_pow]
  rw [rPos_skein]
  exact congrArg _ (if_congr ⟨fun h => Prod.ext h.1.symm h.2.symm, fun h => h ▸ ⟨rfl, rfl⟩⟩
    rfl rfl)

/-- For odd `n` **the curl** of a strand is `q ^ n`. -/
theorem twist_gen_eq (hn : Odd n) (x : Bool) : (twist R n v).hom.app (strand v x) =
    ((qParam n v ^ n : Rˣ) : R) • 𝟙 (strand (R := R) (n := n) v x) := by
  rw [twist_gen]
  congr 2
  obtain ⟨m, rfl⟩ := hn
  rw [curlConst, qParam, Nat.add_sub_cancel, pow_mul, neg_one_sq, one_pow, one_mul, ← zpow_natCast,
    ← zpow_natCast (v ^ _), ← zpow_natCast v, ← zpow_mul, ← zpow_add]
  congr 1
  push_cast
  ring

/-- For odd `n` **the circle** is `(q ^ n - q ^ (-n)) / (q - q⁻¹)`. -/
theorem circle_mul (hn : Odd n) (x : Bool) :
    ((qParam n v : R) - ↑(qParam n v)⁻¹) •
        (cup v x ≫ (β_ (strand (R := R) (n := n) v x) (strand v (!x))).hom ≫
          (twist R n v).hom.app (strand v (!x)) ▷ strand v x ≫ cap v x) =
      (((qParam n v ^ n : Rˣ) : R) - ↑(qParam n v ^ n)⁻¹) • 𝟙 (𝟙_ (HeckeCat R n v)) := by
  have hturn : (cup v x ≫ (β_ (strand (R := R) (n := n) v x) (strand v (!x))).hom ≫
      (twist R n v).hom.app (strand v (!x)) ▷ strand v x ≫ cap v x).1.1 =
      (cupMat v : 𝟙_ (RMat R) ⟶ strandObj R n ⊗ strandObj R n) ≫ capMat v := by
    rw [twist_gen, MonoidalLinear.smul_whiskerRight]
    show (cupMat v : 𝟙_ (RMat R) ⟶ strandObj R n ⊗ strandObj R n) ≫
      (crossing v x (!x) ≪≫ scalarIso (heckeFactor v x (!x)) _).hom ≫
      (((v ^ 2 * curlConst n v : Rˣ) : R) • (𝟙 (strandObj R n) ▷ strandObj R n)) ≫
        capMat v = _
    simp only [Iso.trans_hom, scalarIso, id_whiskerRight, Linear.comp_smul, Linear.smul_comp,
      Category.comp_id, Category.id_comp, ← Category.assoc, cupMat_crossing, smul_smul]
    rw [← Units.val_mul, ← Units.val_mul,
      show v ^ 2 * curlConst n v * heckeFactor v x (!x) * (curlConst n v)⁻¹ = 1 by
        rw [show heckeFactor v x (!x) = (v ^ 2)⁻¹ by cases x <;> rfl]
        rw [mul_right_comm (v ^ 2), mul_inv_cancel, one_mul, mul_inv_cancel],
      Units.val_one, one_smul]
  refine GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext (RMat.hom_ext fun p q => ?_))
  show ((qParam n v : R) - ↑(qParam n v)⁻¹) *
      (cup v x ≫ (β_ (strand (R := R) (n := n) v x) (strand v (!x))).hom ≫
        (twist R n v).hom.app (strand v (!x)) ▷ strand v x ≫ cap v x).1.1 p q =
    (((qParam n v ^ n : Rˣ) : R) - ↑(qParam n v ^ n)⁻¹) * (𝟙 (𝟙_ (RMat R)) : _ ⟶ _) p q
  rw [hturn, RMat.comp_apply, RMat.sum_tensorObj, RMat.id_apply, if_pos (by rfl), mul_one]
  simp only [cupMat, capMat, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Fin.rev_rev]
  have e : ∀ c : Fin n, (wallConst v c : R) * ↑(wallConst v c.rev)⁻¹ = loopWeight v c := fun c => by
    rw [← wallConst_div_rev, Units.val_mul]
  rw [Finset.sum_congr rfl fun c _ => e c, mul_sum_loopWeight]
  obtain ⟨m, rfl⟩ := hn
  simp [pow_mul, ← inv_pow]

end HeckeCat

end SLnSkein
