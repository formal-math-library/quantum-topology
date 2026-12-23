import Canon.Lemmas.StatementNotions.Supercohomology.KappaPowers
import Canon.Lemmas.StatementNotions.Supercohomology.OddCrossings

/-!
# Laws of the passage of an involution

The passage of endomorphisms `κ` of order two past 1-morphisms, as an equation of words of odd
2-morphisms: past composites, past tensor products, and its naturality for 2-morphisms of both
parities.  Each law holds with multiples, since it holds up to a scalar.

## Main results

* `StatementNotions.KappaPassage.smul_passHom_comp`: the passage past a composite.
* `StatementNotions.KappaPassage.natural_passHom`: the passage is natural, up to a sign.
* `StatementNotions.KappaPassage.smul_passHom_right`: the passage past a 1-morphism tensored with an
  object on its right.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)
open UniversalMonoid (word word_comp word_eqToHom)

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {Y : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}
  {i j l : ι}

namespace OddHom

variable {x y : Y.toGrayCat.hom i j} {f g : OddArrow Y F x y}

variable (F) in
/-- The removal of a line. -/
def removeLine (y : Y.toGrayCat.hom i j) (s : ZMod 2) :
    OddHom (X := Y) (F := F) ⟨lineAt Y F y s⟩ ⟨𝟙 y⟩ := ⟨s, (λ_ _).inv⟩

theorem cell_removeLine (y : Y.toGrayCat.hom i j) (s : ZMod 2) : (removeLine F y s).cell = 1 :=
  Cells.cell_leftUnitor_inv _

/-- A 2-morphism with a parity is one of parity zero, followed by the removal of a line. -/
theorem word_eq_ofEven (θ : OddHom f g) : θ.word =
    (ofEven θ.arrow).word * OddCells.left g.toHom (removeLine F y θ.parity).word := by
  rw [OddCells.left_word, ← word_comp]
  refine word_eq rfl rfl rfl
    (congrArg UniversalMonoid.word (Bicategory.Strict.comp_id _).symm) (zero_add _).symm ?_
  rw [cell_ofEven_comp, cell_whiskerLeft, cell_removeLine, map_one, mul_one]
  rfl

/-- The element of a multiple of a 2-morphism, tensored with an object on its right. -/
theorem cell_smul_tensorRight (b : Y.toGrayCat.hom j l) (r : ℂ) (η : OddHom f g) :
    (r • η.tensorRight b).cell = Cells.tensorRight Y.toGrayCat b η.cell *
      Cells.left (((Y.toGrayCat.right b).map x y).obj g.toHom)
        (Cells.cell (r • (lineBraiding Y F y b η.parity).hom)) := by
  have e : r • η.tensorRight b = ⟨η.parity, ((Y.toGrayCat.right b).map x y).map η.arrow ≫
      eqToHom ((Y.toGrayCat.right b).map_comp _ _) ≫
        _ ◁ (r • (lineBraiding Y F y b η.parity).hom)⟩ := by
    refine congrArg (OddHom.mk _) ?_
    change r • (_ ≫ eqToHom _ ≫ _) = _
    rw [LocallyLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul]
    rfl
  rw [e, cell, Cells.cell_comp, Cells.cell_comp, Cells.cell_eqToHom, one_mul, ← Cells.left_cell]
  rfl

end OddHom

namespace KappaPassage

variable {w : ℂ} (P : KappaPassage Y F w) {x y z : Y.toGrayCat.hom i j}

/-- The multiple of the product of two lines does not depend on the name of its target. -/
theorem cell_smul_lineMul_congr (r : ℂ) (x : Y.toGrayCat.hom i j) {a b c c' : ZMod 2}
    (h : a + b = c) (h' : a + b = c') :
    Cells.cell (r • lineMul Y F x h) = Cells.cell (r • lineMul Y F x h') := by
  obtain rfl : c = c' := h.symm.trans h'
  rfl

/-- The passage past a composite. -/
theorem smul_passHom_comp (f : x ⟶ y) (g : y ⟶ z) {r s t : ℂ}
    (h : r * bitPhase w (P.degree x + P.degree y) (P.degree y + P.degree z) = s * t) :
    (r • P.passHom (f ≫ g)).word = OddCells.right (P.after g) (s • P.passHom f).word *
      OddCells.left (P.before f) (t • P.passHom g).word := by
  rw [OddCells.right_word, OddCells.left_word, ← OddHom.word_comp, OddCells.smul_whiskerLeft,
    OddCells.smul_whiskerRight, OddHom.comp_smul, OddHom.smul_comp, smul_smul, mul_comm, ← h,
    mul_smul]
  refine OddHom.smul_word_congr rfl rfl (congrArg word (P.after_comp f g).symm)
    (congrArg word (P.before_comp f g).symm) r
    (OddHom.word_eq rfl rfl (congrArg word (P.after_comp f g).symm)
      (congrArg word (P.before_comp f g).symm) ?_ ?_)
  · exact (add_comm _ _).trans (add_cancel_middle _ _ _) |>.symm
  · rw [OddHom.cell_smul_comp, OddHom.cell_whiskerRight, OddHom.cell_whiskerLeft]
    refine (P.pass_comp f g).trans ?_
    rw [map_mul, map_mul, Cells.left_right_apply, ← Cells.left_comp_apply, ← mul_assoc]
    exact congrArg (fun t => _ * (_ * Cells.left _ t)) (cell_smul_lineMul_congr _ _ _ _)

/-- The passage past the action of an object of the braided category. -/
theorem cell_pass_rightValue (y : Y.toGrayCat.hom i j) (e : E) :
    Cells.cell (P.pass (rightValue Y y e)) =
      Cells.tensorLeft Y.toGrayCat y (half Y e (P.kappa j)) *
        Cells.left (P.before (rightValue Y y e))
          (Cells.cell (lineOne Y F (Y.toGrayCat.tensor (P.kappa i) y))) := by
  refine (P.cell_pass_castEnd _ _).trans ((P.pass_left y _).trans ?_)
  rw [P.pass_central, map_mul]
  refine congrArg (_ * ·) ?_
  have h : P.before (rightValue Y y e) =
      (Y.toGrayCat.actLeft (Y.toGrayCat.tensor (P.kappa i) y)).obj ((Y.central.fn j).obj e) :=
    (Y.toGrayCat.actLeft_tensor (P.kappa i) y _).symm
  rw [h, P.comm, Cells.mapFun_left, ← Cells.mapFun_cell, tensorLeft_lineOne]
  exact congrArg (fun f => Cells.left f _) (Y.toGrayCat.actLeft_tensor y (P.kappa j) _).symm

/-- The passage is natural for 2-morphisms of parity zero. -/
theorem ofEven_passHom {f g : x ⟶ y} (η : f ⟶ g) (r : ℂ) :
    OddCells.tensorRight (P.kappa j) (OddHom.ofEven η).word * (r • P.passHom g).word =
      (r • P.passHom f).word * OddCells.tensorLeft (P.kappa i) (OddHom.ofEven η).word := by
  let η' : P.after f ⟶ P.after g := _ ◁ ((Y.toGrayCat.right (P.kappa j)).map x y).map η ▷ _
  have h : Cells.cell η' = Cells.tensorRight Y.toGrayCat (P.kappa j) (Cells.cell η) := by
    rw [Cells.mapFun_cell, ← Cells.left_cell, ← Cells.right_cell, Cells.right_eqToHom_cell,
      Cells.left_eqToHom_cell]
  have h' : OddCells.tensorRight (P.kappa j) (OddHom.ofEven (F := F) η).word =
      (OddHom.ofEven (F := F) η').word := by
    rw [OddCells.tensorRight_word, OddHom.ofEven_tensorRight]
    refine OddHom.word_ofEven_congr (P.comm x).symm (P.comm y).symm ?_ ?_ h.symm
    · simp only [word_comp, word_eqToHom, one_mul, mul_one]
    · simp only [word_comp, word_eqToHom, one_mul, mul_one]
  rw [h', OddCells.tensorLeft_word, OddHom.ofEven_tensorLeft, ← OddHom.word_comp,
    ← OddHom.word_comp, OddHom.comp_smul, OddHom.smul_comp]
  refine congrArg (fun θ : OddHom _ _ => (r • θ).word) (OddHom.ext ?_ ?_)
  · exact add_comm _ _
  · rw [OddHom.cell_ofEven_comp, OddHom.cell_comp_ofEven, h]
    exact P.pass_natural η

/-- The unit line, multiplied with a line. -/
theorem lineOne_lineMul (x : Y.toGrayCat.hom i j) {b s t : ZMod 2} (hb : b = 0) (h : s + b = t)
    {f : x ⟶ x} (hf : f = lineAt Y F x s) :
    Cells.left f (Cells.cell (lineOne Y F x)) *
        Cells.cell (lineMul Y F x h) = 1 := by
  subst hb hf
  exact lineMul_one Y F x h

/-- Whiskering on the left by the image of an identity changes nothing. -/
theorem left_map_id {B C : LinearTwoCat.{0, u} ℂ} {G : B → C} (Φ : LinearTwoFun B C G) {b : B}
    {c : C} {f g : G b ⟶ c} (η : f ⟶ g) :
    Cells.left ((Φ.map b b).obj (𝟙 b)) (Cells.cell η) = Cells.cell η := by
  rw [Φ.map_id, Cells.left_id_cell]

/-- The passage is natural for the removal of a line. -/
theorem removeLine_passHom (y : Y.toGrayCat.hom i j) (s : ZMod 2) :
    OddCells.tensorRight (P.kappa j) (OddHom.removeLine F y s).word =
      (P.passHom (lineAt Y F y s)).word *
        OddCells.tensorLeft (P.kappa i) (OddHom.removeLine F y s).word := by
  rw [OddCells.tensorRight_word, OddCells.tensorLeft_word, ← OddHom.word_comp]
  refine OddHom.word_eq (P.comm y).symm (P.comm y).symm ?_ ?_ ?_ ?_
  · simp only [word_comp, word_eqToHom, one_mul, mul_one]
  · simp only [LinearTwoFun.map_id, UniversalMonoid.word_id]
  · change s = P.degree y + P.degree y + s
    rw [CharTwo.add_self_eq_zero, zero_add]
  · rw [OddHom.cell_comp, OddHom.cell_tensorLeft, OddHom.cell_tensorRight, OddHom.cell_removeLine,
      map_one, map_one, map_one, one_mul, one_mul]
    refine (left_map_id _ _).trans ((cell_lineBraiding Y F y (P.kappa j) s).trans ?_)
    refine Eq.trans ?_ (congrArg (_ * ·) (left_map_id _ _).symm)
    refine Eq.trans ?_ (congrArg (· * _) (P.cell_pass_rightValue y (F.line s)).symm)
    rw [mul_assoc]
    refine (mul_one _).symm.trans (congrArg (_ * ·) (Eq.symm ?_))
    exact lineOne_lineMul _ (CharTwo.add_self_eq_zero _) _ (lineAt_tensor Y F (P.kappa i) y s).symm

/-- Whiskering on the right by the image of an identity changes nothing. -/
theorem right_map_id {B : LinearTwoCat.{0, u} ℂ} {G : B → Y.toGrayCat.hom i j}
    (Φ : LinearTwoFun B (Y.toGrayCat.hom i j) G) {b : B} {f g : OddArrow Y F x (G b)}
    (η : OddHom f g) : OddCells.right ((Φ.map b b).obj (𝟙 b)) η.word = η.word := by
  rw [Φ.map_id, OddCells.right_id]

/-- The passage is natural, up to a sign. -/
theorem natural_passHom {f g : OddArrow Y F x y} (θ : OddHom f g) {r s : ℂ}
    (h : s = r * sign ((P.degree x + P.degree y) * θ.parity)) :
    OddCells.tensorRight (P.kappa j) θ.word * (r • P.passHom g.toHom).word =
      (s • P.passHom f.toHom).word * OddCells.tensorLeft (P.kappa i) θ.word := by
  let ζ := (P.passHom (lineAt Y F y θ.parity)).comp
    ((OddHom.removeLine F y θ.parity).tensorLeft (P.kappa i))
  have h₁ : OddCells.tensorRight (P.kappa j)
      (OddCells.left g.toHom (OddHom.removeLine F y θ.parity).word) =
        OddCells.left (P.after g.toHom) ζ.word := by
    rw [OddCells.tensorRight_left, P.removeLine_passHom, OddHom.word_comp, OddCells.tensorLeft_word]
    refine DFunLike.congr_fun (OddCells.left_of_word (P.comm x).symm (P.comm y).symm ?_) _
    simp only [word_comp, word_eqToHom, one_mul, mul_one]
  have h₂ : OddCells.left (P.after g.toHom) ζ.word * (r • P.passHom g.toHom).word =
      (s • P.passHom (g.toHom ≫ lineAt Y F y θ.parity)).word *
        OddCells.left (P.before g.toHom)
          (OddCells.tensorLeft (P.kappa i) (OddHom.removeLine F y θ.parity).word) := by
    have hζ : ζ.parity = θ.parity := by
      change P.degree y + P.degree y + θ.parity = _
      rw [CharTwo.add_self_eq_zero, zero_add]
    have e := OddCells.exchange (r := s) (s := 1) (r' := r) (s' := 1) (P.passHom g.toHom) ζ (by
      rw [hζ, h, mul_one, mul_one, mul_assoc]
      exact (congrArg (r * ·) (EmergentFermions.sign_mul_self _)).trans (mul_one r))
    rw [one_smul, right_map_id] at e
    rw [← e, OddHom.word_comp, map_mul, ← mul_assoc]
    refine congrArg (· * _) (Eq.symm ?_)
    have h' := P.smul_passHom_comp g.toHom (lineAt Y F y θ.parity) (r := s) (s := s) (t := 1) (by
      rw [CharTwo.add_self_eq_zero, bitPhase, mul_zero, if_pos rfl])
    rwa [one_smul] at h'
  rw [OddHom.word_eq_ofEven θ, map_mul, h₁, mul_assoc, h₂, ← mul_assoc, P.ofEven_passHom, map_mul,
    OddCells.tensorLeft_left, mul_assoc]

/-- The passage past a 1-morphism tensored with an object on its right. -/
theorem smul_passHom_right (f : x ⟶ y) (a : Y.toGrayCat.hom j l) {r s : ℂ}
    (h : s = r * sign ((P.degree x + P.degree y) * P.degree a)) :
    (r • P.passHom (((Y.toGrayCat.right a).map x y).obj f)).word =
      OddCells.tensorRight a (s • P.passHom f).word := by
  have hp : P.degree (Y.toGrayCat.tensor x a) + P.degree (Y.toGrayCat.tensor y a) =
      P.degree x + P.degree y := by
    rw [P.degree_tensor, P.degree_tensor, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  have h₁ : word (P.after (((Y.toGrayCat.right a).map x y).obj f)) =
      word (((Y.toGrayCat.right a).map _ _).obj (P.after f)) := by
    simp only [← rightWord_word, word_comp, word_eqToHom, one_mul, mul_one, ← rightWord_tensor,
      P.comm]
  have h₂ : word (P.before (((Y.toGrayCat.right a).map x y).obj f)) =
      word (((Y.toGrayCat.right a).map _ _).obj (P.before f)) := by
    simp only [← rightWord_word, ← leftWord_word, leftWord_rightWord]
  rw [OddCells.tensorRight_word, OddCells.smul_tensorRight, h, mul_smul]
  refine OddHom.smul_word_congr (Y.toGrayCat.tensor_assoc _ _ _).symm
    (Y.toGrayCat.tensor_assoc _ _ _).symm h₁ h₂ r (OddHom.word_eq
      (Y.toGrayCat.tensor_assoc _ _ _).symm (Y.toGrayCat.tensor_assoc _ _ _).symm h₁ h₂ hp ?_)
  rw [OddHom.cell_smul_tensorRight]
  exact P.pass_right f a

end KappaPassage

end StatementNotions
