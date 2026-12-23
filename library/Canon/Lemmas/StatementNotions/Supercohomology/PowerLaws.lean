import Canon.Lemmas.StatementNotions.Supercohomology.PassageLaws

/-!
# Laws of the passage of the powers of an involution

The laws of the passage of endomorphisms `κ` of order two hold for the powers of `κ` with exponents
in `ℤ/2`.  So no case distinctions are needed in equations with exponents.

## Main results

* `StatementNotions.KappaPassage.smul_passPow_comp`: the passage past a composite.
* `StatementNotions.KappaPassage.natural_passPow`: the passage is natural, up to a sign.
* `StatementNotions.KappaPassage.smul_passPow_add`: the passage of a product of two powers.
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

theorem OddHom.comp_id {x y : Y.toGrayCat.hom i j} {f g : OddArrow Y F x y} (η : OddHom f g) :
    η.comp (OddHom.id g) = η := Category.comp_id (obj := OddArrow Y F x y) η

theorem OddHom.id_comp {x y : Y.toGrayCat.hom i j} {f g : OddArrow Y F x y} (η : OddHom f g) :
    (OddHom.id f).comp η = η := Category.id_comp (obj := OddArrow Y F x y) η

/-- The product of multiples of two 2-morphisms. -/
theorem OddHom.smul_word_mul_smul_word {x y x' y' x'' y'' : Y.toGrayCat.hom i j}
    {f g : OddArrow Y F x y} {g' h' : OddArrow Y F x' y'} {f'' h'' : OddArrow Y F x'' y''}
    {η : OddHom f g} {θ : OddHom g' h'} {ζ : OddHom f'' h''} (hx : x = x') (hy : y = y')
    (hg : UniversalMonoid.word g.toHom = UniversalMonoid.word g'.toHom) (hx' : x = x'')
    (hy' : y = y'') (hf : UniversalMonoid.word f.toHom = UniversalMonoid.word f''.toHom)
    (hh : UniversalMonoid.word h'.toHom = UniversalMonoid.word h''.toHom)
    (e : η.word * θ.word = ζ.word) (r s : ℂ) :
    (r • η).word * (s • θ).word = ((r * s) • ζ).word := by
  subst hx hy hx' hy'
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  obtain ⟨g'⟩ := g'
  obtain ⟨h'⟩ := h'
  obtain ⟨f''⟩ := f''
  obtain ⟨h''⟩ := h''
  obtain rfl : g = g' := UniversalMonoid.word_injective hg
  obtain rfl : f = f'' := UniversalMonoid.word_injective hf
  obtain rfl : h' = h'' := UniversalMonoid.word_injective hh
  rw [← OddHom.word_comp] at e
  rw [← OddHom.word_comp, OddHom.smul_comp, OddHom.comp_smul, smul_smul, OddHom.word_injective e]

namespace KappaPassage

variable {w : ℂ} (P : KappaPassage Y F w) {x y z : Y.toGrayCat.hom i j}

/-- The 1-morphism `f ⊗ κ ^ p`, as one from `κ ^ p ⊗ x` to `κ ^ p ⊗ y`. -/
abbrev afterPow (p : ZMod 2) (f : x ⟶ y) :
    Y.toGrayCat.tensor (P.kappaPow p i) x ⟶ Y.toGrayCat.tensor (P.kappaPow p i) y :=
  eqToHom (P.comm_kappaPow p x) ≫ ((Y.toGrayCat.right (P.kappaPow p j)).map x y).obj f ≫
    eqToHom (P.comm_kappaPow p y).symm

/-- The 1-morphism `κ ^ p ⊗ f`. -/
abbrev beforePow (p : ZMod 2) (f : x ⟶ y) :
    Y.toGrayCat.tensor (P.kappaPow p i) x ⟶ Y.toGrayCat.tensor (P.kappaPow p i) y :=
  ((Y.toGrayCat.left (P.kappaPow p i)).map x y).obj f

theorem smul_passPow_zero (r : ℂ) (f : x ⟶ y) :
    (r • P.passPow f 0).word = (r • OddHom.id (X := Y) (F := F) ⟨f⟩).word := by
  refine OddHom.smul_word_congr ?_ ?_ ?_ ?_ r ?_
  · rw [kappaPow_zero, Y.toGrayCat.unit_tensor]
  · rw [kappaPow_zero, Y.toGrayCat.unit_tensor]
  · simp only [word_comp, word_eqToHom, one_mul, mul_one, kappaPow_zero, ← rightWord_word,
      rightWord_unit]
  · simp only [kappaPow_zero, ← leftWord_word, leftWord_unit]
  · rw [word_passPow_zero, OddHom.word_id]

theorem smul_passPow_one (r : ℂ) (f : x ⟶ y) :
    (r • P.passPow f 1).word = (r • P.passHom f).word := by
  refine OddHom.smul_word_congr ?_ ?_ ?_ ?_ r (P.word_passPow_one f)
  · rw [kappaPow_one]
  · rw [kappaPow_one]
  · simp only [word_comp, word_eqToHom, one_mul, mul_one, ← rightWord_word, kappaPow_one]
  · simp only [← leftWord_word, kappaPow_one]

variable {f : x ⟶ y} in
/-- The passage only depends on the 1-morphism up to the names of its ends. -/
theorem smul_passPow_of_word {x' y' : Y.toGrayCat.hom i j} {f' : x' ⟶ y'} (hx : x = x')
    (hy : y = y') (hf : word f = word f') (p : ZMod 2) (r : ℂ) :
    (r • P.passPow f p).word = (r • P.passPow f' p).word := by
  subst hx hy
  rw [UniversalMonoid.word_injective hf]

/-- The passage of a power is natural, up to a sign. -/
theorem natural_passPow (p : ZMod 2) {f g : OddArrow Y F x y} (θ : OddHom f g) {r s : ℂ}
    (h : s = r * sign (p * ((P.degree x + P.degree y) * θ.parity))) :
    OddCells.tensorRight (P.kappaPow p j) θ.word * (r • P.passPow g.toHom p).word =
      (s • P.passPow f.toHom p).word * OddCells.tensorLeft (P.kappaPow p i) θ.word := by
  obtain rfl | rfl := eq_zero_or_eq_one p
  · obtain rfl : s = r := by rw [h, zero_mul, EmergentFermions.sign_zero, mul_one]
    rw [smul_passPow_zero, smul_passPow_zero, kappaPow_zero, kappaPow_zero,
      OddCells.tensorLeft_unit, OddCells.tensorRight_unit, ← OddHom.word_comp, ← OddHom.word_comp,
      OddHom.comp_smul, OddHom.smul_comp]
    rw [OddHom.comp_id, OddHom.id_comp]
  · rw [smul_passPow_one, smul_passPow_one, kappaPow_one, kappaPow_one]
    exact P.natural_passHom θ (by rw [h, one_mul])

/-- The passage of a power past a composite. -/
theorem smul_passPow_comp (p : ZMod 2) (f : x ⟶ y) (g : y ⟶ z) {r s t : ℂ}
    (h : r * bitPhase w (p * (P.degree x + P.degree y)) (P.degree y + P.degree z) = s * t) :
    (r • P.passPow (f ≫ g) p).word = OddCells.right (P.afterPow p g) (s • P.passPow f p).word *
      OddCells.left (P.beforePow p f) (t • P.passPow g p).word := by
  obtain rfl | rfl := eq_zero_or_eq_one p
  · rw [zero_mul, bitPhase_zero_left, mul_one] at h
    have h₁ : OddCells.right (F := F) (P.afterPow 0 g) = OddCells.right g :=
      OddCells.right_of_word (by rw [kappaPow_zero, Y.toGrayCat.unit_tensor])
        (by rw [kappaPow_zero, Y.toGrayCat.unit_tensor])
        (by simp only [word_comp, word_eqToHom, one_mul, mul_one, ← rightWord_word, kappaPow_zero,
          rightWord_unit])
    have h₂ : OddCells.left (F := F) (P.beforePow 0 f) = OddCells.left f :=
      OddCells.left_of_word (by rw [kappaPow_zero, Y.toGrayCat.unit_tensor])
        (by rw [kappaPow_zero, Y.toGrayCat.unit_tensor])
        (by simp only [← leftWord_word, kappaPow_zero, leftWord_unit])
    have h₃ : (OddHom.id (X := Y) (F := F) ⟨f⟩).whiskerRight g = OddHom.id ⟨f ≫ g⟩ :=
      (OddArrow.whiskerRight g).map_id ⟨f⟩
    have h₄ : (OddHom.id (X := Y) (F := F) ⟨g⟩).whiskerLeft f = OddHom.id ⟨f ≫ g⟩ :=
      (OddArrow.whiskerLeft f).map_id ⟨g⟩
    rw [smul_passPow_zero, smul_passPow_zero, smul_passPow_zero, h₁, h₂, OddCells.right_word,
      OddCells.left_word, OddCells.smul_whiskerRight, OddCells.smul_whiskerLeft, h₃, h₄,
      ← OddHom.word_comp, OddHom.smul_comp, OddHom.comp_smul, smul_smul, OddHom.comp_id, h]
  · rw [one_mul] at h
    have h₁ : OddCells.right (F := F) (P.afterPow 1 g) = OddCells.right (P.after g) :=
      OddCells.right_of_word (by rw [kappaPow_one]) (by rw [kappaPow_one])
        (by simp only [word_comp, word_eqToHom, one_mul, mul_one, ← rightWord_word, kappaPow_one])
    have h₂ : OddCells.left (F := F) (P.beforePow 1 f) = OddCells.left (P.before f) :=
      OddCells.left_of_word (by rw [kappaPow_one]) (by rw [kappaPow_one])
        (by simp only [← leftWord_word, kappaPow_one])
    rw [smul_passPow_one, smul_passPow_one, smul_passPow_one, h₁, h₂]
    exact P.smul_passHom_comp f g h

/-- The passage of a power past a 1-morphism tensored with an object on its left. -/
theorem smul_passPow_left (p : ZMod 2) (a : Y.toGrayCat.hom l i) (f : x ⟶ y) (r : ℂ) :
    (r • P.passPow (((Y.toGrayCat.left a).map x y).obj f) p).word =
      OddCells.tensorLeft a (r • P.passPow f p).word := by
  rw [OddCells.tensorLeft_word, OddCells.smul_tensorLeft]
  refine OddHom.smul_word_congr ?_ ?_ ?_ ?_ r (P.word_passPow_left f a p)
  · rw [← Y.toGrayCat.tensor_assoc, P.comm_kappaPow, Y.toGrayCat.tensor_assoc]
  · rw [← Y.toGrayCat.tensor_assoc, P.comm_kappaPow, Y.toGrayCat.tensor_assoc]
  · simp only [word_comp, word_eqToHom, one_mul, mul_one, ← leftWord_word, ← rightWord_word,
      leftWord_rightWord]
  · simp only [← leftWord_word, ← leftWord_tensor, P.comm_kappaPow]

/-- The passage of a power past a 1-morphism tensored with an object on its right. -/
theorem smul_passPow_right (p : ZMod 2) (f : x ⟶ y) (a : Y.toGrayCat.hom j l) {r s : ℂ}
    (h : s = r * sign (p * ((P.degree x + P.degree y) * P.degree a))) :
    (r • P.passPow (((Y.toGrayCat.right a).map x y).obj f) p).word =
      OddCells.tensorRight a (s • P.passPow f p).word := by
  obtain rfl | rfl := eq_zero_or_eq_one p
  · obtain rfl : s = r := by rw [h, zero_mul, EmergentFermions.sign_zero, mul_one]
    have h₁ : (OddHom.id (X := Y) (F := F) ⟨f⟩).tensorRight a = OddHom.id ⟨_⟩ :=
      (OddArrow.tensorRight a x y).map_id ⟨f⟩
    rw [smul_passPow_zero, smul_passPow_zero, OddCells.tensorRight_word, OddCells.smul_tensorRight,
      h₁]
  · rw [smul_passPow_one, smul_passPow_one]
    exact P.smul_passHom_right f a (by rw [h, one_mul])

/-- The passage of a product of two powers. -/
theorem smul_passPow_add (p q : ZMod 2) (f : x ⟶ y) (r s : ℂ) :
    OddCells.tensorRight (P.kappaPow q j) (r • P.passPow f p).word *
      OddCells.tensorLeft (P.kappaPow p i) (s • P.passPow f q).word =
        ((r * s) • P.passPow f (p + q)).word := by
  rw [OddCells.tensorRight_word, OddCells.tensorLeft_word, OddCells.smul_tensorRight,
    OddCells.smul_tensorLeft]
  refine OddHom.smul_word_mul_smul_word ?_ ?_ ?_ ?_ ?_ ?_ ?_ (P.word_passPow_add f p q) r s
  · rw [Y.toGrayCat.tensor_assoc, ← P.comm_kappaPow]
  · rw [Y.toGrayCat.tensor_assoc, ← P.comm_kappaPow]
  · simp only [word_comp, word_eqToHom, one_mul, mul_one, ← leftWord_word, ← rightWord_word,
      leftWord_rightWord]
  · rw [Y.toGrayCat.tensor_assoc, ← P.comm_kappaPow, ← Y.toGrayCat.tensor_assoc, P.kappaPow_add]
  · rw [Y.toGrayCat.tensor_assoc, ← P.comm_kappaPow, ← Y.toGrayCat.tensor_assoc, P.kappaPow_add]
  · simp only [word_comp, word_eqToHom, one_mul, mul_one, ← rightWord_word, ← rightWord_tensor,
      P.kappaPow_add]
  · simp only [← leftWord_word, ← leftWord_tensor, P.kappaPow_add]

end KappaPassage

end StatementNotions
