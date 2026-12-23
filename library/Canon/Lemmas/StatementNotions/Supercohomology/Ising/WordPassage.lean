import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Absorption
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.CellReadings
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Kappa
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Passage
import Canon.Lemmas.StatementNotions.Supercohomology.KappaPassage

/-!
# The sign `-1` passes charged words

If the charged words absorb the lines of super vector spaces, the endomorphisms `-1` of their linear
Gray category pass all words up to these lines.

## Main definitions

* `StatementNotions.kappaPassage`: this passage.
* `StatementNotions.IsingCategory.kappaPassage`: it exists in the contexts of an Ising category.
-/

universe u v

open CategoryTheory MonoidalCategory DouglasReutter HigherFusion TensorCat FurtherProofs
open EmergentFermions.StepDelooping RelativeProduct
open Cells (cell)
open EmergentFermions (LineAbsorption StepDelooping sign sign_zero sign_one bit_cases)
open MultifusionClassification (signHom signHom_one signHom_neg signHom_naturality)

namespace StatementNotions

theorem signHom_line (s : Multiplicative (ZMod 2)) (a : ZMod 2) :
    signHom ℂ s (superLines.line a) = sign (s.toAdd * a) • 𝟙 _ := by
  obtain rfl | rfl := SVec.eq_one_or_eq_ofAdd_one s
  · rw [toAdd_one, zero_mul, sign_zero, one_smul]
    exact signHom_one ℂ _
  · rw [toAdd_ofAdd, one_mul]
    obtain rfl | rfl := bit_cases a
    · rw [sign_zero, one_smul]
      exact (signHom_neg ℂ _).trans (parity ℂ).unit
    · rw [sign_one, neg_one_smul]
      exact signHom_fermionLine ℂ

/-- The passage of a super vector space is its parity. -/
theorem passage_obj {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [BraidedCategory D] {j : (SuperVec ℂ).1 ⥤ D}
    [j.Braided] [j.Additive] [j.Linear ℂ] (A : LineAbsorption (superLines.map j))
    {e : (SuperVec ℂ).1} (h : (superLines.map j).HasCharge 0 (j.obj e)) : (A.passage h).hom =
      j.map (signHom ℂ (Multiplicative.ofAdd 1) e) ≫ (ρ_ _).inv ≫
        j.obj e ◁ (superLines.map j).unit.hom := by
  obtain ⟨J, _, a, π, ι, hd⟩ := (SuperVec.pointData ℂ).decomp_pt e
  have key (s : ZMod 2) : (A.passage ((superLines.map j).hasCharge_line s)).hom =
      j.map (signHom ℂ (Multiplicative.ofAdd 1) (superLines.line s)) ≫ (ρ_ _).inv ≫
        j.obj _ ◁ (superLines.map j).unit.hom := by
    rw [A.passage_line, signHom_line, j.map_smul, j.map_id, toAdd_ofAdd, one_mul, Linear.smul_comp,
      Category.id_comp]
    rfl
  have hpt : ∀ b, ∃ h', (A.passage (b := 0) (X := j.obj ((SuperVec.pointData ℂ).pt b)) h').hom =
      j.map (signHom ℂ (Multiplicative.ofAdd 1) _) ≫ (ρ_ _).inv ≫
        j.obj _ ◁ (superLines.map j).unit.hom
    | false => ⟨_, key 0⟩
    | true => ⟨_, key 1⟩
  have hid {Y : D} (f : j.obj e ⟶ Y) : f = ∑ l, j.map (π l) ≫ j.map (ι l) ≫ f := by
    simp only [← Category.assoc, ← Preadditive.sum_comp, ← j.map_comp, ← j.map_sum, hd]
    simp
  rw [hid (A.passage h).hom, hid (_ ≫ _)]
  refine Finset.sum_congr rfl fun l _ => congrArg (_ ≫ ·) ?_
  obtain ⟨h', hl⟩ := hpt (a l)
  rw [A.passage_natural h' h, hl, ← j.map_comp_assoc, signHom_naturality, j.map_comp_assoc]
  simp [whisker_exchange]

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

section Words

variable {j : (SuperVec ℂ).1 ⥤ SignedWord C}

theorem word_renameStep {x y x' y' : StepDelooping (chargeSteps j)} (hx : x' = x) (f : x ⟶ y)
    (hy : y = y') : word (eqToHom hx ≫ f ≫ eqToHom hy) = word f := by
  subst hx hy
  rw [eqToHom_refl, eqToHom_refl, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]

variable [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] {x y : twoCat ℂ (chargeSteps j)} {f g : x ⟶ y}
  {V W : SignedWord C}

theorem reads_smul {η : f ⟶ g} {φ : V ⟶ W} (h : Reads η φ) (r : ℂ) : Reads (r • η) (r • φ) := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain rfl := eq_of_heq h
  exact ⟨rfl, rfl, HEq.rfl⟩

theorem reads_id (h : word f = V) : Reads (𝟙 f) (𝟙 V) := by
  subst h; exact ⟨rfl, rfl, HEq.rfl⟩

end Words

variable [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] (j : (SuperVec ℂ).1 ⥤ SignedWord C)
  [j.Braided] [j.Additive] [j.Linear ℂ] {ι : Type} {i l m : ι}

section Lines

variable (x : (chargeCat j ι).toGrayCat.hom i l)

theorem word_lineAt (s : ZMod 2) :
    word (lineAt (chargeCat j ι) superLines x s : (x : StepDelooping (chargeSteps j)) ⟶ x) =
      (superLines.map j).line s :=
  actLeft_word x _

theorem reads_smul_lineMul (r : ℂ) {a b c : ZMod 2} (h : a + b = c) :
    CellReads (chargeSteps j) x.elt x.elt (cell (r • lineMul (chargeCat j ι) superLines x h))
      (r • ((superLines.map j).mul h).hom) := by
  have h' : CellReads (chargeSteps j) 1 1 (cell (f := endo (chargeCat j ι) (superLines.line a) l ≫
      endo (chargeCat j ι) (superLines.line b) l)
        (r • imageMul superLines ((chargeCat j ι).central.fn l) h))
      (r • ((superLines.map j).mul h).hom) := Reads.cell (R := chargeSteps j) ⟨rfl, rfl, HEq.rfl⟩
  exact (h'.tensorLeft l x).congr (mul_one _) (mul_one _) (cell_smul_lineMul x r h) rfl

theorem reads_lineOne : CellReads (chargeSteps j) x.elt x.elt
    (cell (lineOne (chargeCat j ι) superLines x)) (superLines.map j).unit.hom := by
  have h' : CellReads (chargeSteps j) 1 1 (cell (f := 𝟙 ((chargeCat j ι).toGrayCat.unit l))
        (imageOne superLines ((chargeCat j ι).central.fn l)))
      (superLines.map j).unit.hom := Reads.cell (R := chargeSteps j) ⟨rfl, rfl, HEq.rfl⟩
  exact (h'.tensorLeft l x).congr (mul_one _) (mul_one _) (cell_lineOne x) rfl

variable {x} in
theorem reads_linePass {y : (chargeCat j ι).toGrayCat.hom i l} {p : x ⟶ y} {P : SignedWord C}
    (hp : word p = P) (s : ZMod 2) : CellReads (chargeSteps j) x.elt y.elt
      (cell (linePass (chargeCat j ι) superLines p s).hom)
      (β_ ((superLines.map j).line s) P).hom := by
  subst hp; exact (reads_swapLeft _ p).cell

theorem reads_lineBraiding (y : (chargeCat j ι).toGrayCat.hom l m) (s : ZMod 2) (r : ℂ) :
    CellReads (chargeSteps j) (x.elt * y.elt) (x.elt * y.elt)
      (cell (r • (lineBraiding (chargeCat j ι) superLines x y s).hom))
      ((r * sign (y.elt.toAdd * s)) • 𝟙 ((superLines.map j).line s)) := by
  have h : j.map (signHom ℂ y.elt (superLines.line s)) =
      sign (y.elt.toAdd * s) • 𝟙 ((superLines.map j).line s) := by
    rw [signHom_line, j.map_smul, j.map_id]
    rfl
  have h' : Reads (lineBraiding (chargeCat j ι) superLines x y s).hom
      (j.map (signHom ℂ y.elt (superLines.line s))) :=
    (((reads_chargeBraiding j (superLines.line s) y).left_map x).comp_eqToHom
      (lineAt_tensor (chargeCat j ι) superLines x y s).symm).eqToHom_comp
        ((chargeCat j ι).toGrayCat.act_middle x y _)
  rw [← smul_smul, ← h]
  exact (reads_smul h' r).cell

end Lines

/-- A word between two signs has their sum as charge. -/
theorem hasCharge_step {x y : twoCat ℂ (chargeSteps j)} (f : x ⟶ y) {b : ZMod 2}
    (hb : b = x.elt.toAdd + y.elt.toAdd) : (superLines.map j).HasCharge b (word f) := by
  have := SignedWord.monoidalPreadditive ℂ (C := C)
  have := SignedWord.monoidalLinear ℂ (C := C)
  have h : HasCharge j (y.elt / x.elt) (word f) := Hom.isStep f
  have hs : ∀ a b : Multiplicative (ZMod 2), b / a = Multiplicative.ofAdd (a.toAdd + b.toAdd) := by
    unfold Multiplicative; decide
  exact (hasCharge_map_iff b).2 (hb ▸ hs x.elt y.elt ▸ h)

variable (ι) in
/-- The signs `-1` commute with all signs. -/
noncomputable def kappaInvolutions : Involutions (chargeCat j ι).toGrayCat where
  kappa := kappa j
  mul_self := kappa_tensor_kappa j
  comm _ := StepDelooping.ext (mul_comm _ _)

variable {x y z : (chargeCat j ι).toGrayCat.hom i l}

theorem word_after (f : x ⟶ y) :
    word (R := chargeSteps j) ((kappaInvolutions j ι).after f) = word f :=
  word_renameStep _ _ _

variable {j} (A : LineAbsorption (superLines.map j))

/-- The passage of `-1` past a charged word. -/
noncomputable def passKappa (f : x ⟶ y) :
    (kappaInvolutions j ι).after f ≅ (kappaInvolutions j ι).before f ≫ lineAt (chargeCat j ι)
      superLines ((chargeCat j ι).toGrayCat.tensor ((kappaInvolutions j ι).kappa i) y)
        (x.elt.toAdd + y.elt.toAdd) :=
  Reads.ofIso (word_after j f) (congrArg (word f ⊗ ·) (word_lineAt j _ _))
    (A.passage (hasCharge_step j f rfl))

theorem reads_passKappa (f : x ⟶ y) {b : ZMod 2} (hb : b = x.elt.toAdd + y.elt.toAdd)
    {a a' : Multiplicative (ZMod 2)} (ha : a = Multiplicative.ofAdd 1 * x.elt)
    (ha' : a' = Multiplicative.ofAdd 1 * y.elt) :
    CellReads (chargeSteps j) a a' (cell (passKappa A f).hom)
      (A.passage (hasCharge_step j f hb)).hom := by
  subst hb ha ha'
  exact (Reads.hom_ofIso (word_after j f) (congrArg (word f ⊗ ·) (word_lineAt j _ _)) _).cell

/-- A 2-morphism reads its morphism of words. -/
theorem reads_cell {f g : x ⟶ y} (θ : f ⟶ g) :
    CellReads (chargeSteps j) x.elt y.elt (cell θ) (V := word f) (W := word g) θ :=
  (Reads.of_word (R := chargeSteps j) θ).cell

theorem toAdd_mul_add (a x y : Multiplicative (ZMod 2)) :
    x.toAdd + y.toAdd = (a * x).toAdd + (a * y).toAdd := by
  revert a x y; unfold Multiplicative; decide

variable (ι) in
/-- The signs `-1` pass all charged words up to the lines of super vector spaces. -/
noncomputable def kappaPassage : KappaPassage (chargeCat j ι) superLines (-Complex.I) where
  toInvolutions := kappaInvolutions j ι
  half_kappa i s := by
    have h : j.map (signHom ℂ (Multiplicative.ofAdd 1) (superLines.line s)) =
        sign s • 𝟙 ((superLines.map j).line s) := by
      rw [signHom_line, j.map_smul, j.map_id, toAdd_ofAdd, one_mul]
      rfl
    exact (reads_chargeBraiding j (superLines.line s) (kappa j i)).cell.eq
      ((reads_smul (reads_id (word_lineAt j (kappa j i) s)) (sign s)).cell.congr rfl rfl rfl h.symm)
  degree x := x.elt.toAdd
  degree_kappa _ := rfl
  degree_tensor _ _ := rfl
  pass f := (passKappa A f).hom
  pass_natural {i l x y f g} θ := by
    have h₁ := ((reads_cell θ).tensorRight i (kappa j l)).mul
      (reads_passKappa A g rfl (mul_comm _ _) (mul_comm _ _))
    have h₂ := (reads_passKappa A f rfl rfl rfl).mul
      (((reads_cell θ).tensorLeft l (kappa j i)).right rfl
        (word_lineAt j ((chargeCat j ι).toGrayCat.tensor (kappa j i) y) _))
    exact h₁.eq (h₂.congr (mul_comm _ _) (mul_comm _ _) rfl
      (A.passage_natural (hasCharge_step j f rfl) (hasCharge_step j g rfl) θ).symm)
  pass_comp {i l x y z} f g := by
    have := SignedWord.monoidalPreadditive ℂ (C := C)
    have := SignedWord.monoidalLinear ℂ (C := C)
    have h₁ := (reads_passKappa A f rfl rfl rfl).right
      (x := (chargeCat j ι).toGrayCat.tensor (kappa j i) y) rfl (word_after j g)
    have h₂ := reads_linePass j (word_after j g) (x.elt.toAdd + y.elt.toAdd)
    have h₃ := (reads_passKappa A g rfl rfl rfl).right rfl
      (word_lineAt j ((chargeCat j ι).toGrayCat.tensor (kappa j i) z) (x.elt.toAdd + y.elt.toAdd))
    have h₄ := (reads_smul_lineMul j ((chargeCat j ι).toGrayCat.tensor (kappa j i) z)
      (bitPhase (-Complex.I) (x.elt.toAdd + y.elt.toAdd) (y.elt.toAdd + z.elt.toAdd))
        (add_cancel_middle x.elt.toAdd y.elt.toAdd z.elt.toAdd)).left
          (p := (kappaInvolutions j ι).before g) (P := word g) rfl rfl
    have h₅ := (h₁.comp_eqToHom_comp (SignedWord.ext (List.append_assoc _ _ _))
      ((h₂.mul (h₃.comp_eqToHom_comp (SignedWord.ext (List.append_assoc _ _ _)) h₄)).left
        (p := (kappaInvolutions j ι).before f) (P := word f) rfl rfl)).comp_eqToHom
          (SignedWord.ext (List.append_assoc _ _ _)).symm
    refine (reads_passKappa A (f ≫ g) rfl rfl rfl).eq (h₅.congr rfl rfl rfl
      ((Category.assoc _ _ _).trans (Eq.trans ?_ (A.passage_tensor (hasCharge_step j f rfl)
        (hasCharge_step j g rfl) (hasCharge_step j (f ≫ g) rfl)
          (add_cancel_middle x.elt.toAdd y.elt.toAdd z.elt.toAdd)).symm)))
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, Category.assoc]
    rfl
  pass_central i e := by
    have := SignedWord.monoidalPreadditive ℂ (C := C)
    have h₁ := reads_passKappa A (((chargeCat j ι).central.fn i).obj e) (b := 0) rfl rfl rfl
    have h₂ := (reads_chargeBraiding j e (kappa j i)).cell.comp_eqToHom_comp
      (SignedWord.ext (List.append_nil _)).symm ((reads_lineOne j (kappa j i)).left
        (p := ((chargeCat j ι).toGrayCat.actLeft (kappa j i)).obj
          (((chargeCat j ι).central.fn i).obj e)) rfl (actLeft_word (kappa j i) _))
    exact h₁.eq (h₂.congr rfl rfl rfl (passage_obj A _).symm)
  pass_left {i l m} a {x y} f :=
    (reads_passKappa A ((((chargeCat j ι).toGrayCat.left a).map x y).obj f)
      (toAdd_mul_add a.elt x.elt y.elt) (mul_left_comm _ _ _) (mul_left_comm _ _ _)).eq
        ((reads_passKappa A f rfl rfl rfl).tensorLeft m a)
  pass_right {i l m x y} f a := by
    have := SignedWord.monoidalPreadditive ℂ (C := C)
    have := SignedWord.monoidalLinear ℂ (C := C)
    have h₁ := reads_passKappa A ((((chargeCat j ι).toGrayCat.right a).map x y).obj f)
      ((toAdd_mul_add a.elt x.elt y.elt).trans (by rw [mul_comm, mul_comm a.elt]; rfl))
      (mul_assoc _ _ _) (mul_assoc _ _ _)
    have h₂ := ((reads_passKappa A f rfl rfl rfl).tensorRight i a).mul
      ((reads_lineBraiding j ((chargeCat j ι).toGrayCat.tensor (kappa j i) y) a
        (x.elt.toAdd + y.elt.toAdd) (sign ((x.elt.toAdd + y.elt.toAdd) * a.elt.toAdd))).left
          (p := (((chargeCat j ι).toGrayCat.right a).map _ _).obj ((kappaInvolutions j ι).before f))
            rfl rfl)
    refine h₁.eq (h₂.congr rfl rfl rfl ?_)
    rw [mul_comm a.elt.toAdd, EmergentFermions.sign_mul_self, one_smul,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rfl
  pass_twice {i l x y} f := by
    have := SignedWord.monoidalPreadditive ℂ (C := C)
    have := SignedWord.monoidalLinear ℂ (C := C)
    have e : ∀ z : Multiplicative (ZMod 2),
        Multiplicative.ofAdd 1 * z * Multiplicative.ofAdd 1 = z := by
      unfold Multiplicative; decide
    have e' : ∀ z : Multiplicative (ZMod 2),
        Multiplicative.ofAdd 1 * (Multiplicative.ofAdd 1 * z) = z := by
      unfold Multiplicative; decide
    have h₁ := (reads_passKappa A f rfl rfl rfl).tensorRight i (kappa j l)
    have h₂ := (reads_lineBraiding j ((chargeCat j ι).toGrayCat.tensor (kappa j i) y) (kappa j l)
      (x.elt.toAdd + y.elt.toAdd) 1).left
        (p := (((chargeCat j ι).toGrayCat.right (kappa j l)).map _ _).obj
          ((kappaInvolutions j ι).before f)) (P := word f) rfl rfl
    have h₃ := (((reads_passKappa A f rfl rfl rfl).tensorLeft l (kappa j i)).congr (e' _) (e' _) rfl
      rfl).right (x := y) rfl (word_lineAt j y (x.elt.toAdd + y.elt.toAdd))
    have h₄ := (reads_smul_lineMul j y 1 (CharTwo.add_self_eq_zero (x.elt.toAdd + y.elt.toAdd))).left
      (p := f) rfl rfl
    have h₅ := ((h₁.mul h₂).congr (e _) (e _) rfl rfl).mul
      (h₃.comp_eqToHom_comp (SignedWord.ext (List.append_assoc _ _ _)) h₄)
    have h₆ := ((reads_lineOne j y).left (p := f) rfl rfl).eqToHom_comp
      (SignedWord.ext (List.append_nil _)).symm
    have hs : 1 * sign ((kappa j l).elt.toAdd * (x.elt.toAdd + y.elt.toAdd)) =
        sign (x.elt.toAdd + y.elt.toAdd) :=
      (one_mul _).trans (congrArg sign (one_mul _))
    rw [one_smul, one_smul] at h₅
    refine h₅.eq (h₆.congr rfl rfl rfl ?_)
    rw [hs, one_smul, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      Linear.comp_smul, Category.comp_id, Linear.smul_comp]
    refine Eq.trans ?_ (congrArg (sign (x.elt.toAdd + y.elt.toAdd) • ·)
      (A.passage_passage (hasCharge_step j f rfl))).symm
    rw [smul_smul, EmergentFermions.sign_mul_self, one_smul]
    rfl

/-- The signs `-1` pass all words of an Ising category. -/
noncomputable def IsingCategory.kappaPassage (I : IsingCategory) (n : ℕ) :
    KappaPassage (I.context n).toCentralCat superLines (-Complex.I) :=
  StatementNotions.kappaPassage (Fin (n + 1)) I.nonempty_lineAbsorption.some

end StatementNotions
