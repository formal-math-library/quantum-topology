import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.OddPentagon

/-!
# The five-vertex equation of even cells and its phases

The associators of even cells of a linear Gray category over super vector spaces are 2-morphisms
with parities.  On five vertices the composite of three of them is a multiple of the composite of
two, and the multiples are the phases of the cocycle of the cells.

## Main statements

* `StatementNotions.EvenCells.threeSides_eq_twoSides`: the five-vertex equation.
* `StatementNotions.EvenCells.threeSides_eq_twoSides_iff`: it determines the phases.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion TensorCat

noncomputable section

namespace StatementNotions

open FurtherProofs Cells GrayWords RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines)
open FurtherProofs.MultifusionClassification (PathObj word_paste)
open UniversalMonoid (word_comp word_eqToHom word_injective)

section

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {X : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}
  {i j : ι} {x x' y z : X.toGrayCat.hom i j}

namespace OddHom

/-- The composite of two 2-morphisms whose common end has two names. -/
theorem exists_word_mul (hx : x = x') {f g : OddArrow X F x y} {g' h : OddArrow X F x' y}
    (hg : UniversalMonoid.word g.toHom = UniversalMonoid.word g'.toHom) {η : OddHom f g}
    {θ : OddHom g' h} {A B : Cells (X.toGrayCat.hom i j)} (hη : η.cell = A) (hθ : θ.cell = B)
    (r : ℂ) : ∃ ζ : OddHom f ⟨eqToHom hx ≫ h.toHom⟩,
      ζ.word = η.word * (r • θ).word ∧ ζ.parity = η.parity + θ.parity ∧
        ζ.cell = A * (Cells.right (lineAt X F y η.parity) B *
          Cells.left h.toHom (Cells.cell (r • lineMul X F y (add_comm θ.parity η.parity)))) := by
  subst hx hη hθ
  obtain ⟨g⟩ := g
  obtain ⟨g'⟩ := g'
  obtain rfl : g = g' := UniversalMonoid.word_injective hg
  have h' : UniversalMonoid.word h.toHom = UniversalMonoid.word (eqToHom rfl ≫ h.toHom) :=
    congrArg UniversalMonoid.word (Bicategory.Strict.id_comp _).symm
  refine ⟨(η.comp (r • θ)).rename rfl rfl rfl h', ?_, rfl, ?_⟩
  · rw [word_rename, word_comp]
  · rw [cell_rename, comp_smul, cell_smul_comp]

/-- The composite of a 2-morphism of parity zero and another one, whose common end has two names. -/
theorem exists_even_mul {f g : x ⟶ y} {g' h : OddArrow X F x y}
    (hg : UniversalMonoid.word g = UniversalMonoid.word g'.toHom) (η : f ⟶ g) {θ : OddHom g' h}
    {B : Cells (X.toGrayCat.hom i j)} (hθ : θ.cell = B) :
    ∃ ζ : OddHom ⟨f⟩ h, (∀ r : ℂ, (r • ζ).word = (ofEven η).word * (r • θ).word) ∧
      ζ.parity = θ.parity ∧ ζ.cell = Cells.cell η * B := by
  subst hθ
  obtain ⟨g'⟩ := g'
  obtain rfl : g = g' := UniversalMonoid.word_injective hg
  exact ⟨(ofEven η).comp θ, fun r => by rw [← word_comp, comp_smul], zero_add _,
    cell_ofEven_comp _ _⟩

/-- Whiskering a 2-morphism of parity zero on the right. -/
theorem ofEven_whiskerRight {f g : x ⟶ y} (η : f ⟶ g) (q : y ⟶ z) :
    (ofEven (F := F) η).whiskerRight q = ofEven (η ▷ q) :=
  OddHom.ext rfl <| by
    rw [cell_whiskerRight, cell_ofEven, cell_ofEven, map_mul, ← left_right_apply, right_cell,
      mul_assoc, ← map_mul, left_comp_apply]
    exact congrArg (fun z => _ * Cells.left _ z) (linePass_lineOne X F q)

end OddHom

end

namespace EvenCells

variable {ι : Type} {X : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1} (c : EvenCells X superLines.line)
  (hX : ∀ t, (X.central.fn t).IsEquivalence) (a b d e t : ι)

/-- The associators at a vertex, tensored with an object, are the phases, up to the products of the
lines. -/
theorem tensorLeft_atVertex {A : Cells (X.toGrayCat.hom t t)}
    (hA : A = Cells.cell ((c.atVertex (lineValues X t)).assoc a b d e).hom) {q r : ZMod 2}
    (h : c.parity a b e t + c.parity a b d e = q) (h' : c.parity b d e t + q = r)
    (h'' : c.parity a b d t + c.parity a d e t = r) :
    tensorLeft X.toGrayCat (c.obj a t) A *
        (Cells.left (lineAt X superLines (c.obj a t) (c.parity b d e t))
            (Cells.cell (lineMul X superLines (c.obj a t) h)) *
          Cells.cell (lineMul X superLines (c.obj a t) h')) =
      Cells.cell (((c.cocycle hX).phase a b d e t : ℂ) • lineMul X superLines (c.obj a t) h'') := by
  have h₁ := cell_atVertex_lineValues c hX hA h h' h''
  have h₂ : Cells.cell (imageMul superLines (X.central.fn t) h'') *
      Cells.cell (((c.cocycle hX).phase a b d e t : ℂ) •
        𝟙 ((X.central.fn t).obj (superLines.line r))) =
      Cells.cell
        (((c.cocycle hX).phase a b d e t : ℂ) • imageMul superLines (X.central.fn t) h'') :=
    (cell_comp _ _).symm.trans (congrArg Cells.cell ((Linear.comp_smul _ _ _ _ _ _).trans
      (congrArg (_ • ·) (Category.comp_id _))))
  have h₃ := congrArg (tensorLeft X.toGrayCat (c.obj a t)) (h₁.trans h₂)
  rw [map_mul, map_mul] at h₃
  refine Eq.trans (congrArg (_ * ·) (congrArg₂ (· * ·) ?_ (cell_lineMul _ _))) (h₃.trans
    (cell_smul_lineMul _ _ _).symm)
  rw [left_lineAt, cell_lineMul]
  exact (mapFun_left _ _ _).symm

/-- The product of two lines does not depend on the names of their parities. -/
theorem cell_smul_lineMul_congr {i j : ι} (y : X.toGrayCat.hom i j) {m n r m' n' r' : ZMod 2}
    (hm : m = m') (hn : n = n') (h : m + n = r) (h' : m' + n' = r') (k : ℂ) :
    Cells.cell (k • lineMul X superLines y h) = Cells.cell (k • lineMul X superLines y h') := by
  subst hm hn h h'
  rfl

/-- The composite of three squares at a vertex. -/
abbrev threeSquares : PathObj X.toGrayCat (c.obj · t) a e :=
  ((c.square t a b).tensor (c.square t b d)).tensor (c.square t d e)

/-- The composite of three squares at a vertex, up to the names of its ends. -/
theorem word_threeSquares : UniversalMonoid.word (c.threeSquares a b d e t).arrow =
    leftWord X.toGrayCat (c.obj a b) (leftWord X.toGrayCat (c.obj b d)
        (UniversalMonoid.word (c.mul d e t))) *
      (leftWord X.toGrayCat (c.obj a b) (UniversalMonoid.word (c.mul b d t)) *
        UniversalMonoid.word (c.mul a b t)) := by
  simp only [threeSquares, PathObj.tensor, square, ← leftWord_word, ← rightWord_word, word_paste,
    word_comp, word_eqToHom, map_mul, mul_one, leftWord_tensor, rightWord_unit]

/-- Whiskering on the left by the composite of three squares at a vertex. -/
theorem left_threeSquares {x : X.toGrayCat.hom a t} {f : x ⟶ c.obj a t}
    (hx : x = X.toGrayCat.tensor (c.obj a b) (X.toGrayCat.tensor (c.obj b d)
      (X.toGrayCat.tensor (c.obj d e) (c.obj e t))))
    (h : UniversalMonoid.word f = UniversalMonoid.word (c.threeSquares a b d e t).arrow)
    (z : Cells (X.toGrayCat.hom a t)) :
    Cells.left f z = Cells.left (c.threeSquares a b d e t).arrow z := by
  refine left_of_word (hx.trans ?_) ?_ h z
  · change _ = X.toGrayCat.tensor (X.toGrayCat.tensor (X.toGrayCat.tensor (c.obj a b) (c.obj b d))
      (c.obj d e)) (c.obj e t)
    simp only [X.toGrayCat.tensor_assoc]
  · change _ = X.toGrayCat.tensor (c.obj a t) (X.toGrayCat.tensor (X.toGrayCat.tensor
      (X.toGrayCat.unit t) (X.toGrayCat.unit t)) (X.toGrayCat.unit t))
    simp only [X.toGrayCat.tensor_unit]

/-- The element of the composite of three associators on five vertices. -/
theorem exists_threeSides {q r : ZMod 2} (h : c.parity a b e t + c.parity a b d e = q)
    (h' : c.parity b d e t + q = r) : ∃ (g : OddArrow X superLines _ _)
    (ζ : OddHom ⟨((X.toGrayCat.right (c.obj e t)).map _ _).obj
      (((X.toGrayCat.right (c.obj d e)).map _ _).obj (c.mul a b d) ≫ c.mul a d e) ≫ c.mul a e t⟩ g),
    UniversalMonoid.word g.toHom = UniversalMonoid.word (c.threeSquares a b d e t).arrow ∧
      ζ.word = c.threeSides a b d e t ∧
      ζ.parity = c.parity a b d e + (c.parity a b e t + c.parity b d e t) ∧
      ζ.cell = Cells.right (c.square t a e).arrow
        (tensorRight X.toGrayCat (c.obj e t) (Cells.cell (c.assoc a b d e).hom)) *
          Cells.cell (c.targetHom (lineValues X t) a b d e).iso.hom *
            Cells.left (c.threeSquares a b d e t).arrow
              (Cells.left (lineAt X superLines (c.obj a t) (c.parity b d e t))
                (Cells.cell (lineMul X superLines (c.obj a t) h)) *
                  Cells.cell (lineMul X superLines (c.obj a t) h')) := by
  obtain rfl : r = c.parity a b d e + (c.parity a b e t + c.parity b d e t) := by
    rw [← h', ← h]
    ring
  have e₀ := OddHom.cell_whiskerLeft (((X.toGrayCat.right (c.obj e t)).map _ _).obj
    (((X.toGrayCat.left (c.obj a b)).map _ _).obj (c.mul b d e)))
    (c.oddAssoc (F := superLines) a b e t)
  rw [cell_oddAssoc] at e₀
  obtain ⟨ζ₁, w₁, p₁, k₁⟩ := OddHom.exists_word_mul
    (x := X.toGrayCat.tensor (X.toGrayCat.tensor (c.obj a b)
      (X.toGrayCat.tensor (c.obj b d) (c.obj d e))) (c.obj e t))
    (X.toGrayCat.tensor_assoc _ _ _)
    (by
      simp only [← leftWord_word, ← rightWord_word, word_comp, word_eqToHom, map_mul,
        leftWord_rightWord, one_mul, mul_assoc]) e₀
    (θ := ((c.oddAssoc (F := superLines) b d e t).tensorLeft (c.obj a b)).whiskerRight
      (c.mul a b t)) rfl 1
  obtain ⟨ζ₂, w₂, p₂, k₂⟩ := OddHom.exists_word_mul
    (x := X.toGrayCat.tensor (X.toGrayCat.tensor (X.toGrayCat.tensor (c.obj a b) (c.obj b d))
      (c.obj d e)) (c.obj e t)) (congrArg (X.toGrayCat.tensor · _) (X.toGrayCat.tensor_assoc _ _ _))
    (by
      simp only [← leftWord_word, ← rightWord_word, word_comp, word_eqToHom, map_mul, one_mul,
        mul_assoc])
    (η := ((c.oddAssoc (F := superLines) a b d e).tensorRight (c.obj e t)).whiskerRight
      (c.mul a e t)) rfl (θ := ζ₁) rfl 1
  refine ⟨_, ζ₂, ?_, ?_, ?_, ?_⟩
  · rw [word_threeSquares]
    simp only [← leftWord_word, word_comp, word_eqToHom, map_mul, one_mul, mul_assoc]
  · rw [w₂, one_smul, w₁, one_smul, ← mul_assoc, threeSides, OddCells.tensorRight_word,
      OddCells.right_word, OddCells.left_word, OddCells.tensorLeft_word, OddCells.right_word]
  · rw [p₂, p₁]
    rfl
  · have g₁ (z : Cells (X.toGrayCat.hom a t)) : Cells.left
        (((X.toGrayCat.left (c.obj a b)).map _ _).obj (eqToHom (X.toGrayCat.tensor_assoc _ _ _) ≫
          ((X.toGrayCat.left (c.obj b d)).map _ _).obj (c.mul d e t) ≫ c.mul b d t) ≫ c.mul a b t)
            z = Cells.left (c.threeSquares a b d e t).arrow z := by
      refine c.left_threeSquares a b d e t ?_ ?_ z
      · rw [X.toGrayCat.tensor_assoc]
      · rw [word_threeSquares]
        simp only [← leftWord_word, word_comp, word_eqToHom, map_mul, one_mul, mul_assoc]
    have e₁ : ζ₁.cell = Cells.left (((X.toGrayCat.right (c.obj e t)).map _ _).obj
          (((X.toGrayCat.left (c.obj a b)).map _ _).obj (c.mul b d e)))
            (Cells.cell (c.assoc a b e t).hom) *
          Cells.right (lineAt X superLines (c.obj a t) (c.parity a b e t))
            (((c.oddAssoc (F := superLines) b d e t).tensorLeft (c.obj a b)).whiskerRight
              (c.mul a b t)).cell *
          Cells.left (c.threeSquares a b d e t).arrow (Cells.cell (lineMul X superLines (c.obj a t)
            (add_comm (c.parity b d e t) (c.parity a b e t)))) := by
      rw [k₁, one_smul, ← mul_assoc]
      exact congrArg (_ * ·) (g₁ _)
    have e₂ := lineMul_assoc X superLines (c.obj a t)
      (add_comm (c.parity b d e t) (c.parity a b e t)) (add_comm _ (c.parity a b d e)) h h'
    have e₃ := cell_smul_lineMul_congr (c.obj a t) p₁ rfl (add_comm ζ₁.parity (c.parity a b d e))
      (add_comm (c.parity a b e t + c.parity b d e t) (c.parity a b d e)) 1
    rw [one_smul, one_smul] at e₃
    rw [cell_targetHom_lineValues, k₂, one_smul, e₁]
    refine (congrArg (HMul.hMul _) ?_).trans (mul_assoc _ _ _).symm
    refine (congrArg₂ (· * ·) (map_mul _ _ _) (?_ : _ =
      Cells.left (c.threeSquares a b d e t).arrow (Cells.cell (lineMul X superLines (c.obj a t)
        (add_comm (c.parity a b e t + c.parity b d e t) (c.parity a b d e)))))).trans
      ((mul_assoc _ _ _).trans (congrArg (HMul.hMul _) ?_))
    · refine (congrArg (Cells.left _) e₃).trans (Eq.trans ?_ (g₁ _))
      exact DFunLike.congr_fun (left_eqToHom_comp _ _) _
    · rw [← e₂, map_mul]
      exact congrArg (· * _) (left_right_apply _ _ _).symm

/-- The element of the composite of two associators on five vertices. -/
theorem exists_twoSides {r : ZMod 2} (h : c.parity a b d t + c.parity a d e t = r) (k : ℂ) :
    ∃ (g : OddArrow X superLines _ _) (ζ : OddHom ⟨((X.toGrayCat.right (c.obj e t)).map _ _).obj
      (((X.toGrayCat.right (c.obj d e)).map _ _).obj (c.mul a b d) ≫ c.mul a d e) ≫ c.mul a e t⟩ g),
    UniversalMonoid.word g.toHom = UniversalMonoid.word (c.threeSquares a b d e t).arrow ∧
      ζ.word = c.twoSides a b d e t k ∧ ζ.parity = c.parity a d e t + c.parity a b d t ∧
      ζ.cell = Cells.cell (c.sourceHom (lineValues X t) a b d e).iso.hom *
        Cells.left (c.threeSquares a b d e t).arrow
          (Cells.cell (k • lineMul X superLines (c.obj a t) h)) := by
  obtain rfl : r = c.parity a d e t + c.parity a b d t := h.symm.trans (add_comm _ _)
  have e₁ := OddHom.cell_whiskerLeft (((X.toGrayCat.right (c.obj e t)).map _ _).obj
    (((X.toGrayCat.right (c.obj d e)).map _ _).obj (c.mul a b d)))
    (c.oddAssoc (F := superLines) a d e t)
  have e₂ := OddHom.cell_whiskerLeft (((X.toGrayCat.left (X.toGrayCat.tensor
    (c.obj a b) (c.obj b d))).map _ _).obj (c.mul d e t)) (c.oddAssoc (F := superLines) a b d t)
  rw [cell_oddAssoc] at e₁ e₂
  obtain ⟨ζ₁, w₁, p₁, k₁⟩ := OddHom.exists_even_mul (F := superLines)
    (by simp only [word_comp, mul_assoc])
    ((X.toGrayCat.interchange (c.mul a b d) (c.mul d e t)).hom ▷ c.mul a d t) e₂
  obtain ⟨ζ₂, w₂, p₂, k₂⟩ := OddHom.exists_word_mul
    (x := X.toGrayCat.tensor (X.toGrayCat.tensor (X.toGrayCat.tensor (c.obj a b) (c.obj b d))
      (c.obj d e)) (c.obj e t)) (X.toGrayCat.tensor_assoc _ _ _)
    (by
      simp only [← leftWord_word, ← rightWord_word, word_comp, word_eqToHom, one_mul, mul_assoc,
        rightWord_tensor]) e₁ k₁ k
  have hg : UniversalMonoid.word (((X.toGrayCat.left (X.toGrayCat.tensor (c.obj a b)
      (c.obj b d))).map _ _).obj (c.mul d e t) ≫ eqToHom (X.toGrayCat.tensor_assoc _ _ _) ≫
        ((X.toGrayCat.left (c.obj a b)).map _ _).obj (c.mul b d t) ≫ c.mul a b t) =
      UniversalMonoid.word (c.threeSquares a b d e t).arrow := by
    rw [word_threeSquares]
    simp only [← leftWord_word, word_comp, word_eqToHom, one_mul, leftWord_tensor]
  refine ⟨_, ζ₂.rename rfl rfl ?_ rfl, ?_, ?_, ?_, ?_⟩
  · simp only [LinearTwoFun.map_comp, word_comp, mul_assoc]
  · exact (word_comp _ _).trans ((congrArg (· * _) (word_eqToHom _)).trans ((one_mul _).trans hg))
  · rw [OddHom.word_rename, w₂, w₁, ← mul_assoc, twoSides, OddCells.left_word, OddCells.cross,
      OddCells.right_word, OddHom.ofEven_whiskerRight, OddCells.left_word,
      OddCells.smul_whiskerLeft]
  · exact p₂.trans (congrArg (_ + ·) p₁)
  · refine (OddHom.cell_rename _ _ _ _ _).trans (k₂.trans ?_)
    rw [cell_sourceHom_lineValues, mul_assoc]
    refine congrArg (HMul.hMul _) (congrArg₂ (· * ·) (congrArg _ (congrArg (· * _)
      (right_cell _ _).symm)) ((congrArg _ (cell_smul_lineMul_congr _ p₁ rfl _ h k)).trans
        (c.left_threeSquares a b d e t ?_ hg _)))
    rw [X.toGrayCat.tensor_assoc]

include hX in
/-- The products of the values of the lines are not zero. -/
theorem imageMul_ne_zero {m n r : ZMod 2} (h : m + n = r) :
    imageMul superLines (X.central.fn t) h ≠ 0 := fun h₀ => by
  have := hX t
  have := (X.central.linear t).1
  have h₁ : (X.central.fn t).map (superLines.mul h).hom = (X.central.fn t).map 0 :=
    ((cancel_epi (Functor.LaxMonoidal.μ (X.central.fn t) _ _)).1
      (h₀.trans Limits.comp_zero.symm)).trans ((X.central.fn t).map_zero _ _).symm
  have := SuperVec.isFusion ℂ
  have := simple_unit_of_isSemisimple ℂ (C := (SuperVec ℂ).1)
  have := superLines.simple_line r
  refine id_nonzero (superLines.line r) ?_
  rw [← (superLines.mul h).inv_hom_id, (X.central.fn t).map_injective h₁, Limits.comp_zero]

include hX in
/-- Both composites have the same parity. -/
theorem parity_add_eq : c.parity a b d t + c.parity a d e t =
    c.parity b d e t + (c.parity a b e t + c.parity a b d e) := by
  have two : (2 : ZMod 2) = 0 := rfl
  have h : c.parity b d e t + c.parity a d e t + c.parity a b e t + c.parity a b d t +
    c.parity a b d e = 0 := (c.cocycle hX).line_coboundary a b d e t
  linear_combination h - (c.parity b d e t + c.parity a b e t + c.parity a b d e) * two

/-- 2-morphisms are equal if their products with an object are, for which this is an equivalence and
whose product has another name. -/
theorem eq_of_left_tensorLeft_of_eq {D : LinearGrayCat.{0, 0} ℂ ι} {i j l : ι} {p : D.hom i j}
    (hp : ∀ x y : D.hom j l, ((D.left p).map x y).IsEquivalence) {q : D.hom i l} {x y z : D.hom j l}
    (hz : z = x) {A : q ⟶ D.tensor p z} (hA : Bicategory.IsEquivalence A) {u v : x ⟶ y}
    {θ θ' : u ⟶ v} (h : Cells.left A (tensorLeft D p (Cells.cell θ)) =
      Cells.left A (tensorLeft D p (Cells.cell θ'))) : θ = θ' := by
  subst hz
  exact eq_of_left_tensorLeft hp hA h

include hX in
/-- Different multiples of the composite of two associators are different. -/
theorem twoSides_injective : Function.Injective (c.twoSides a b d e t) := fun r r' h => by
  obtain ⟨g, ζ, hg, hζ, -, kζ⟩ := c.exists_twoSides a b d e t rfl r
  obtain ⟨g', ζ', hg', hζ', -, kζ'⟩ := c.exists_twoSides a b d e t rfl r'
  have k := (OddHom.eq_of_word rfl rfl rfl (hg.trans hg'.symm) (hζ.trans (h.trans hζ'.symm))).2
  rw [kζ, kζ'] at k
  have k' := (CoherentSections.isUnit_cell (c.sourceHom (lineValues X t) a b d
    e).iso).mul_left_cancel k
  rw [cell_smul_lineMul, cell_smul_lineMul] at k'
  have e := eq_of_left_tensorLeft_of_eq (D := X.toGrayCat) (p := c.obj a t)
    (fun x y => (c.isEquivalence_left a t t).1 x y)
    ((X.toGrayCat.tensor_unit _).trans (X.toGrayCat.tensor_unit _))
    (c.threeSquares a b d e t).isEquivalence k'
  exact smul_left_injective ℂ (imageMul_ne_zero hX t rfl) e

/-- **The five-vertex equation.** -/
theorem threeSides_eq_twoSides :
    c.threeSides a b d e t = c.twoSides a b d e t ((c.cocycle hX).phase a b d e t) := by
  have hr := c.parity_add_eq hX a b d e t
  obtain ⟨g, ζ, hg, hζ, pζ, kζ⟩ := c.exists_threeSides a b d e t rfl rfl
  obtain ⟨g', ζ', hg', hζ', pζ', kζ'⟩ := c.exists_twoSides a b d e t hr
    ((c.cocycle hX).phase a b d e t)
  rw [← hζ, ← hζ']
  refine OddHom.word_eq rfl rfl rfl (hg.trans hg'.symm) ?_ ?_
  · rw [pζ, pζ', add_comm (c.parity a d e t), hr]
    ring
  · rw [kζ, kζ', c.pentagon, mul_assoc, ← map_mul]
    exact congrArg (_ * ·) (congrArg _ (c.tensorLeft_atVertex hX a b d e t rfl rfl rfl hr))

/-- The five-vertex equation determines the phases. -/
theorem threeSides_eq_twoSides_iff (r : ℂ) :
    c.threeSides a b d e t = c.twoSides a b d e t r ↔ (c.cocycle hX).phase a b d e t = r := by
  rw [c.threeSides_eq_twoSides hX, (c.twoSides_injective hX a b d e t).eq_iff]

end EvenCells

end StatementNotions
