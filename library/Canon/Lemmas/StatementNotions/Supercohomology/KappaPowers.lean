import Canon.Lemmas.StatementNotions.Supercohomology.ArrowWords
import Canon.Lemmas.StatementNotions.Supercohomology.KappaPassage
import Canon.Lemmas.StatementNotions.Supercohomology.OddIsomorphisms
import Canon.Lemmas.StatementNotions.Supercohomology.OddWhiskers

/-!
# Powers of a passage

Let `κ` be endomorphisms of order two of the objects of a linear Gray category that pass all
1-morphisms up to a fermion.  The powers `κ ^ p` with `p` in `ℤ/2` pass all 1-morphisms `f` by a
2-morphism `f ⊗ κ ^ p ⟶ κ ^ p ⊗ f`.

## Main definitions

* `StatementNotions.KappaPassage.kappaPow`: the powers of `κ`.
* `StatementNotions.KappaPassage.passPow`: their passage past 1-morphisms.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)
open UniversalMonoid (word word_comp word_eqToHom)

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {Y : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}
  {w : ℂ} (P : KappaPassage Y F w) {i j l : ι}

namespace KappaPassage

/-- The powers of `κ`. -/
def kappaPow (p : ZMod 2) (i : ι) : Y.toGrayCat.hom i i :=
  if p = 0 then Y.toGrayCat.unit i else P.kappa i

theorem kappaPow_zero (i : ι) : P.kappaPow 0 i = Y.toGrayCat.unit i := if_pos rfl

theorem kappaPow_one (i : ι) : P.kappaPow 1 i = P.kappa i := if_neg one_ne_zero

theorem eq_zero_or_eq_one (p : ZMod 2) : p = 0 ∨ p = 1 := by
  revert p
  decide

theorem kappaPow_add (p q : ZMod 2) (i : ι) :
    Y.toGrayCat.tensor (P.kappaPow p i) (P.kappaPow q i) = P.kappaPow (p + q) i := by
  obtain rfl | rfl := eq_zero_or_eq_one p
  · rw [kappaPow_zero, Y.toGrayCat.unit_tensor, zero_add]
  obtain rfl | rfl := eq_zero_or_eq_one q
  · rw [kappaPow_zero, Y.toGrayCat.tensor_unit, add_zero]
  · rw [kappaPow_one, P.mul_self, CharTwo.add_self_eq_zero, kappaPow_zero]

/-- The powers of `κ` commute with all objects. -/
theorem comm_kappaPow (p : ZMod 2) (x : Y.toGrayCat.hom i j) :
    Y.toGrayCat.tensor (P.kappaPow p i) x = Y.toGrayCat.tensor x (P.kappaPow p j) := by
  obtain rfl | rfl := eq_zero_or_eq_one p
  · rw [kappaPow_zero, kappaPow_zero, Y.toGrayCat.unit_tensor, Y.toGrayCat.tensor_unit]
  · rw [kappaPow_one, kappaPow_one, P.comm]

variable {x y : Y.toGrayCat.hom i j} (f : x ⟶ y)

/-- The passage past a 1-morphism, as a 2-morphism with a parity. -/
def passHom : OddHom (X := Y) (F := F) ⟨P.after f⟩ ⟨P.before f⟩ where
  parity := P.degree x + P.degree y
  arrow := P.pass f

/-- The passage of a power of `κ` past a 1-morphism. -/
def passPow (p : ZMod 2) : OddHom (X := Y) (F := F)
    ⟨eqToHom (P.comm_kappaPow p x) ≫ ((Y.toGrayCat.right (P.kappaPow p j)).map x y).obj f ≫
      eqToHom (P.comm_kappaPow p y).symm⟩
    ⟨((Y.toGrayCat.left (P.kappaPow p i)).map x y).obj f⟩ :=
  if h : p = 0 then (OddHom.id ⟨f⟩).rename
    (by subst h; rw [kappaPow_zero, Y.toGrayCat.unit_tensor])
    (by subst h; rw [kappaPow_zero, Y.toGrayCat.unit_tensor])
    (by subst h; simp only [word_comp, word_eqToHom, one_mul, mul_one, kappaPow_zero,
      ← rightWord_word, rightWord_unit])
    (by subst h; simp only [kappaPow_zero, ← leftWord_word, leftWord_unit])
  else (P.passHom f).rename (by rw [kappaPow, if_neg h]) (by rw [kappaPow, if_neg h])
    (by simp only [word_comp, word_eqToHom, one_mul, mul_one]; rw [kappaPow, if_neg h])
    (by rw [kappaPow, if_neg h])

theorem word_passPow_zero : (P.passPow f 0).word = 1 := by
  rw [passPow, dif_pos rfl, OddHom.word_rename, OddHom.word_id]

theorem word_passPow_one : (P.passPow f 1).word = (P.passHom f).word := by
  rw [passPow, dif_neg one_ne_zero, OddHom.word_rename]

theorem parity_passPow (p : ZMod 2) :
    (P.passPow f p).parity = p * (P.degree x + P.degree y) := by
  obtain rfl | rfl := eq_zero_or_eq_one p
  · rw [passPow, dif_pos rfl, zero_mul]
    rfl
  · rw [passPow, dif_neg one_ne_zero, one_mul]
    rfl

variable {f} in
/-- The passage only depends on the 1-morphism up to the names of its ends. -/
theorem word_passPow_of_word {x' y' : Y.toGrayCat.hom i j} {f' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (hf : word f = word f') (p : ZMod 2) :
    (P.passPow f p).word = (P.passPow f' p).word := by
  subst hx hy
  rw [UniversalMonoid.word_injective hf]

theorem word_passHom_left (a : Y.toGrayCat.hom l i) :
    (P.passHom (((Y.toGrayCat.left a).map x y).obj f)).word =
      OddCells.tensorLeft a (P.passHom f).word := by
  rw [OddCells.tensorLeft_word]
  refine OddHom.word_eq ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← Y.toGrayCat.tensor_assoc, P.comm, Y.toGrayCat.tensor_assoc]
  · rw [← Y.toGrayCat.tensor_assoc, P.comm, Y.toGrayCat.tensor_assoc]
  · simp only [word_comp, word_eqToHom, one_mul, mul_one, ← leftWord_word, ← rightWord_word,
      leftWord_rightWord]
  · simp only [← leftWord_word, ← leftWord_tensor, P.comm]
  · change P.degree _ + P.degree _ = P.degree _ + P.degree _
    rw [P.degree_tensor, P.degree_tensor, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
  · exact (P.pass_left a f).trans (OddHom.cell_tensorLeft a (P.passHom f)).symm

/-- The passage past a 1-morphism tensored with an object on its left. -/
theorem word_passPow_left (a : Y.toGrayCat.hom l i) (p : ZMod 2) :
    (P.passPow (((Y.toGrayCat.left a).map x y).obj f) p).word =
      OddCells.tensorLeft a (P.passPow f p).word := by
  obtain rfl | rfl := eq_zero_or_eq_one p
  · rw [word_passPow_zero, word_passPow_zero, map_one]
  · rw [word_passPow_one, word_passPow_one, word_passHom_left]

theorem tensor_kappa_kappa (x : Y.toGrayCat.hom i j) :
    Y.toGrayCat.tensor (Y.toGrayCat.tensor (P.kappa i) x) (P.kappa j) = x := by
  rw [← P.comm, ← Y.toGrayCat.tensor_assoc, P.mul_self, Y.toGrayCat.unit_tensor]

theorem kappa_tensor_kappa (x : Y.toGrayCat.hom i j) :
    Y.toGrayCat.tensor (P.kappa i) (Y.toGrayCat.tensor (P.kappa i) x) = x := by
  rw [← Y.toGrayCat.tensor_assoc, P.mul_self, Y.toGrayCat.unit_tensor]

theorem cell_lineMul_congr (x : Y.toGrayCat.hom i j) {a b c c' : ZMod 2} (h : a + b = c)
    (h' : a + b = c') : cell (lineMul Y F x h) = cell (lineMul Y F x h') := by
  obtain rfl : c = c' := h.symm.trans h'
  rfl

/-- Passing twice changes nothing. -/
theorem word_passHom_twice : OddCells.tensorRight (P.kappa j) (P.passHom f).word *
    OddCells.tensorLeft (P.kappa i) (P.passHom f).word = 1 := by
  let m : x ⟶ y := eqToHom (P.tensor_kappa_kappa x).symm ≫
    ((Y.toGrayCat.right (P.kappa j)).map _ _).obj (((Y.toGrayCat.left (P.kappa i)).map x y).obj f) ≫
      eqToHom (P.tensor_kappa_kappa y)
  let η : OddHom (X := Y) (F := F) ⟨f⟩ ⟨m⟩ := ((P.passHom f).tensorRight (P.kappa j)).rename
    (P.tensor_kappa_kappa x) (P.tensor_kappa_kappa y)
    (by simp only [word_comp, word_eqToHom, one_mul, mul_one, ← rightWord_word, ← rightWord_tensor,
      P.mul_self, rightWord_unit])
    (by simp only [m, word_comp, word_eqToHom, one_mul, mul_one])
  let θ : OddHom (X := Y) (F := F) ⟨m⟩ ⟨f⟩ := ((P.passHom f).tensorLeft (P.kappa i)).rename
    (P.kappa_tensor_kappa x) (P.kappa_tensor_kappa y)
    (by simp only [m, word_comp, word_eqToHom, one_mul, mul_one, ← leftWord_word, ← rightWord_word,
      leftWord_rightWord])
    (by simp only [← leftWord_word, ← leftWord_tensor, P.mul_self, leftWord_unit])
  have h : η.comp θ = OddHom.id ⟨f⟩ := by
    refine OddHom.ext (CharTwo.add_self_eq_zero _) ?_
    rw [OddHom.cell_comp, OddHom.cell_id, OddHom.cell_rename, OddHom.cell_rename,
      OddHom.cell_tensorLeft, OddHom.cell_tensorRight]
    exact (congrArg (fun t => _ * (_ * left f t)) (cell_lineMul_congr y _
      (CharTwo.add_self_eq_zero (P.degree x + P.degree y)))).trans (P.pass_twice f)
  rw [OddCells.tensorRight_word, OddCells.tensorLeft_word, ← OddHom.word_id ⟨f⟩, ← h,
    OddHom.word_comp, OddHom.word_rename, OddHom.word_rename]

theorem isIso_passHom : IsIso (P.passHom f).arrow := by
  let θ : OddHom (X := Y) (F := F) ⟨P.before f⟩ ⟨P.after f⟩ :=
    (((P.passHom f).tensorRight (P.kappa j)).tensorLeft (P.kappa i)).rename
      (by rw [P.tensor_kappa_kappa]) (by rw [P.tensor_kappa_kappa])
      (by simp only [word_comp, word_eqToHom, one_mul, mul_one, ← leftWord_word, ← rightWord_word,
        ← rightWord_tensor, P.mul_self, rightWord_unit])
      (by simp only [word_comp, word_eqToHom, one_mul, mul_one, ← leftWord_word, ← rightWord_word,
        leftWord_rightWord,
        ← leftWord_tensor, P.mul_self, leftWord_unit])
  have h : OddCells.tensorRight (P.kappa j) (OddCells.tensorRight (P.kappa j) (P.passHom f).word) =
      (P.passHom f).word := by
    rw [← OddCells.tensorRight_tensor, P.mul_self, OddCells.tensorRight_unit]
  have h' : OddCells.tensorLeft (P.kappa i) (OddCells.tensorLeft (P.kappa i) (P.passHom f).word) =
      (P.passHom f).word := by
    rw [← OddCells.tensorLeft_tensor, P.mul_self, OddCells.tensorLeft_unit]
  have hθ : θ.word = OddCells.tensorLeft (P.kappa i)
    (OddCells.tensorRight (P.kappa j) (P.passHom f).word) := OddHom.word_rename _ _ _ _ _
  refine OddHom.isIso_arrow (θ := θ) (OddHom.word_injective ?_) (OddHom.word_injective ?_)
  · rw [OddHom.word_comp, hθ, OddHom.word_id, OddCells.tensorLeft_tensorRight]
    nth_rw 1 [← h]
    rw [← map_mul, word_passHom_twice, map_one]
  · rw [OddHom.word_comp, hθ, OddHom.word_id]
    nth_rw 2 [← h']
    rw [← map_mul, word_passHom_twice, map_one]

/-- The passage of a product of two powers. -/
theorem word_passPow_add (p q : ZMod 2) :
    OddCells.tensorRight (P.kappaPow q j) (P.passPow f p).word *
      OddCells.tensorLeft (P.kappaPow p i) (P.passPow f q).word = (P.passPow f (p + q)).word := by
  obtain rfl | rfl := eq_zero_or_eq_one p
  · rw [word_passPow_zero, map_one, one_mul, kappaPow_zero, OddCells.tensorLeft_unit, zero_add]
  obtain rfl | rfl := eq_zero_or_eq_one q
  · rw [word_passPow_zero, map_one, mul_one, kappaPow_zero, OddCells.tensorRight_unit, add_zero]
  · rw [word_passPow_one, kappaPow_one, kappaPow_one, word_passHom_twice, CharTwo.add_self_eq_zero,
      word_passPow_zero]

end KappaPassage

end StatementNotions
