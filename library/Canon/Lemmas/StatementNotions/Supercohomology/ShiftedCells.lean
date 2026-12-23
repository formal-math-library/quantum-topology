import Canon.Lemmas.StatementNotions.Supercohomology.KappaPowers

/-!
# Shifts of even cells

Let `κ` be endomorphisms of order two of the objects of a linear Gray category that pass all
1-morphisms up to a fermion.  A cocycle `z` of degree one with values in `ℤ/2` acts on even cells:
it tensors their objects with powers of `κ`.

## Main definitions

* `StatementNotions.EvenCells.act`: the action.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)
open FurtherProofs.MultifusionClassification (IsInvertible)
open CoherentSections (isEquivalence_eqToHom isEquivalence_map)
open UniversalMonoid (word word_comp word_eqToHom)

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {Y : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}
  {w : ℂ}

/-- An invertible 2-morphism with a parity to a composite of three 1-morphisms, as an
isomorphism. -/
def OddHom.toIso {i j : ι} {x y z t : Y.toGrayCat.hom i j} {f : x ⟶ t} {h : x = y} {g : y ⟶ z}
    {g' : z ⟶ t} (η : OddHom (X := Y) (F := F) ⟨f⟩ ⟨eqToHom h ≫ g ≫ g'⟩) [IsIso η.arrow] :
    f ≅ eqToHom h ≫ g ≫ g' ≫ lineAt Y F t η.parity :=
  asIso η.arrow ≪≫ eqToIso (by simp only [Bicategory.Strict.assoc])

theorem OddHom.cell_toIso {i j : ι} {x y z t : Y.toGrayCat.hom i j} {f : x ⟶ t} {h : x = y}
    {g : y ⟶ z} {g' : z ⟶ t} (η : OddHom (X := Y) (F := F) ⟨f⟩ ⟨eqToHom h ≫ g ≫ g'⟩)
    [IsIso η.arrow] : Cells.cell η.toIso.hom = η.cell := by
  rw [toIso, Iso.trans_hom, eqToIso.hom, Cells.cell_comp, cell_eqToHom, mul_one]
  rfl

/-- The associator of even cells as a 2-morphism with a parity. -/
def EvenCells.oddAssoc (c : EvenCells Y F.line) (a b d e : ι) : OddHom (X := Y) (F := F)
    ⟨((Y.toGrayCat.right (c.obj d e)).map _ _).obj (c.mul a b d) ≫ c.mul a d e⟩
    ⟨eqToHom (Y.toGrayCat.tensor_assoc _ _ _) ≫
      ((Y.toGrayCat.left (c.obj a b)).map _ _).obj (c.mul b d e) ≫ c.mul a b e⟩ where
  parity := c.parity a b d e
  arrow := (c.assoc a b d e).hom ≫ eqToHom (by simp only [Bicategory.Strict.assoc])

theorem EvenCells.cell_oddAssoc (c : EvenCells Y F.line) (a b d e : ι) :
    (c.oddAssoc a b d e).cell = cell (c.assoc a b d e).hom := by
  rw [OddHom.cell, oddAssoc, cell_comp, cell_eqToHom, mul_one]

instance (c : EvenCells Y F.line) (a b d e : ι) : IsIso (c.oddAssoc a b d e).arrow := by
  unfold EvenCells.oddAssoc
  infer_instance

/-- Even cells with the same objects, multiplications and associators are equal. -/
theorem EvenCells.ext_word {c c' : EvenCells Y F.line} (ho : ∀ a b, c.obj a b = c'.obj a b)
    (hm : ∀ a b d, word (c.mul a b d) = word (c'.mul a b d))
    (hs : ∀ a b d e, (c.oddAssoc a b d e).word = (c'.oddAssoc a b d e).word) : c = c' := by
  have h a b d e := OddHom.eq_of_word (η := c.oddAssoc a b d e) (θ := c'.oddAssoc a b d e)
    (by rw [ho, ho, ho]) (ho a e)
    (by simp only [word_comp, ← rightWord_word, hm, ho])
    (by simp only [word_comp, word_eqToHom, ← leftWord_word, hm, ho]) (hs a b d e)
  exact EvenCells.ext' ho hm (fun a b d e => (h a b d e).1)
    fun a b d e => by rw [← cell_oddAssoc, ← cell_oddAssoc, (h a b d e).2]

variable (P : KappaPassage Y F w) {i j l m : ι}

namespace KappaPassage

theorem isIso_passPow {x y : Y.toGrayCat.hom i j} (f : x ⟶ y) (p : ZMod 2) :
    IsIso (P.passPow f p).arrow := by
  have := P.isIso_passHom f
  by_cases h : p = 0
  · rw [passPow, dif_pos h]
    infer_instance
  · rw [passPow, dif_neg h]
    infer_instance

theorem kappaPow_tensor {p q r : ZMod 2} (h : p + q = r) (x : Y.toGrayCat.hom i j)
    (y : Y.toGrayCat.hom j l) : Y.toGrayCat.tensor (Y.toGrayCat.tensor (P.kappaPow p i) x)
      (Y.toGrayCat.tensor (P.kappaPow q j) y) =
        Y.toGrayCat.tensor (P.kappaPow r i) (Y.toGrayCat.tensor x y) := by
  rw [Y.toGrayCat.tensor_assoc, ← Y.toGrayCat.tensor_assoc x, ← P.comm_kappaPow,
    Y.toGrayCat.tensor_assoc, ← Y.toGrayCat.tensor_assoc, P.kappaPow_add, h]

theorem kappaPow_tensor_kappaPow {p q r : ZMod 2} (h : p + q = r) (x : Y.toGrayCat.hom i j) :
    Y.toGrayCat.tensor (Y.toGrayCat.tensor (P.kappaPow p i) x) (P.kappaPow q j) =
      Y.toGrayCat.tensor (P.kappaPow r i) x := by
  rw [← P.comm_kappaPow, ← Y.toGrayCat.tensor_assoc, P.kappaPow_add, add_comm, h]

theorem isInvertible_kappaPow_tensor (p : ZMod 2) {x : Y.toGrayCat.hom i j}
    (hx : IsInvertible x) : IsInvertible (Y.toGrayCat.tensor (P.kappaPow p i) x) := by
  obtain ⟨y, ev, coev, h, h'⟩ := hx
  refine ⟨Y.toGrayCat.tensor (P.kappaPow p j) y, eqToHom ?_ ≫ ev, coev ≫ eqToHom ?_,
    (isEquivalence_eqToHom _).comp h, h'.comp (isEquivalence_eqToHom _)⟩
  · rw [P.kappaPow_tensor (CharTwo.add_self_eq_zero p), kappaPow_zero, Y.toGrayCat.unit_tensor]
  · rw [P.kappaPow_tensor (CharTwo.add_self_eq_zero p), kappaPow_zero, Y.toGrayCat.unit_tensor]

end KappaPassage

namespace EvenCells

open KappaPassage

variable {z : ι → ι → ZMod 2} (hz : ∀ a b c, z b c + z a c + z a b = 0) (c : EvenCells Y F.line)

include hz in
theorem add_of_cocycle (a b d : ι) : z a b + z b d = z a d := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination hz a b d - z a d * h2

/-- The objects of the shifted cells. -/
abbrev actObj (z : ι → ι → ZMod 2) (a b : ι) : Y.toGrayCat.hom a b :=
  Y.toGrayCat.tensor (P.kappaPow (z a b) a) (c.obj a b)

/-- The multiplications of the shifted cells. -/
def actMul (a b d : ι) :
    Y.toGrayCat.tensor (c.actObj P z a b) (c.actObj P z b d) ⟶ c.actObj P z a d :=
  eqToHom (P.kappaPow_tensor (add_of_cocycle hz a b d) _ _) ≫
    ((Y.toGrayCat.left (P.kappaPow (z a d) a)).map _ _).obj (c.mul a b d)

theorem word_actMul (a b d : ι) : word (c.actMul P hz a b d) =
    leftWord Y.toGrayCat (P.kappaPow (z a d) a) (word (c.mul a b d)) := by
  rw [actMul, word_comp, word_eqToHom, one_mul, leftWord_word]

include hz in
theorem tensor_actObj (a b d e : ι) :
    Y.toGrayCat.tensor (Y.toGrayCat.tensor (c.actObj P z a b) (c.actObj P z b d))
      (c.actObj P z d e) = Y.toGrayCat.tensor (P.kappaPow (z a e) a)
        (Y.toGrayCat.tensor (Y.toGrayCat.tensor (c.obj a b) (c.obj b d)) (c.obj d e)) := by
  rw [P.kappaPow_tensor (add_of_cocycle hz a b d), P.kappaPow_tensor (add_of_cocycle hz a d e)]

/-- The multiplication of the first two cells, before the last one. -/
def actMid (a b d e : ι) : Y.toGrayCat.tensor (Y.toGrayCat.tensor (c.actObj P z a b)
    (c.actObj P z b d)) (c.actObj P z d e) ⟶
      Y.toGrayCat.tensor (c.actObj P z a d) (c.actObj P z d e) :=
  eqToHom (c.tensor_actObj P hz a b d e) ≫
    ((Y.toGrayCat.left (P.kappaPow (z a e) a)).map _ _).obj
      (((Y.toGrayCat.right (c.obj d e)).map _ _).obj (c.mul a b d)) ≫
    eqToHom (P.kappaPow_tensor (add_of_cocycle hz a d e) _ _).symm

theorem word_actMid (a b d e : ι) : word (c.actMid P hz a b d e) =
    leftWord Y.toGrayCat (P.kappaPow (z a e) a)
      (rightWord Y.toGrayCat (c.obj d e) (word (c.mul a b d))) := by
  rw [actMid, word_comp, word_comp, word_eqToHom, word_eqToHom, one_mul, mul_one, rightWord_word,
    leftWord_word]

/-- The passage in the associator. -/
def actPass (a b d e : ι) : OddHom (X := Y) (F := F)
    ⟨((Y.toGrayCat.right (c.actObj P z d e)).map _ _).obj (c.actMul P hz a b d)⟩
    ⟨c.actMid P hz a b d e⟩ :=
  (((P.passPow (c.mul a b d) (z d e)).tensorRight (c.obj d e)).tensorLeft
    (P.kappaPow (z a d) a)).rename
      (by
        rw [c.tensor_actObj P hz, Y.toGrayCat.tensor_assoc, ← Y.toGrayCat.tensor_assoc,
          P.kappaPow_add, add_of_cocycle hz])
      (by
        rw [P.kappaPow_tensor (add_of_cocycle hz a d e), Y.toGrayCat.tensor_assoc,
          ← Y.toGrayCat.tensor_assoc, P.kappaPow_add, add_of_cocycle hz])
      (by simp only [word_actMul, word_comp, word_eqToHom, one_mul, mul_one, ← leftWord_word,
        ← rightWord_word, leftWord_rightWord, rightWord_tensor])
      (by simp only [word_actMid, ← leftWord_word, ← rightWord_word, ← leftWord_rightWord,
        ← leftWord_tensor, P.kappaPow_add, add_of_cocycle hz])

/-- The associator of the shifted cells, as a 2-morphism with a parity. -/
def actAssoc (a b d e : ι) : OddHom (X := Y) (F := F)
    ⟨((Y.toGrayCat.right (c.actObj P z d e)).map _ _).obj (c.actMul P hz a b d) ≫
      c.actMul P hz a d e⟩
    ⟨eqToHom (Y.toGrayCat.tensor_assoc _ _ _) ≫
      ((Y.toGrayCat.left (c.actObj P z a b)).map _ _).obj (c.actMul P hz b d e) ≫
        c.actMul P hz a b e⟩ :=
  ((c.actPass P hz a b d e).whiskerRight (c.actMul P hz a d e)).comp
    (((c.oddAssoc a b d e).tensorLeft (P.kappaPow (z a e) a)).rename
      (c.tensor_actObj P hz a b d e).symm rfl
      (by simp only [word_actMid, word_actMul, word_comp, ← leftWord_word, ← rightWord_word,
        map_mul])
      (by simp only [word_actMul, word_comp, word_eqToHom, one_mul, ← leftWord_word, map_mul,
        ← leftWord_tensor, P.kappaPow_tensor_kappaPow (add_of_cocycle hz a b e)]))

instance (a b d e : ι) : IsIso (c.actAssoc P hz a b d e).arrow := by
  have := P.isIso_passPow (c.mul a b d) (z d e)
  unfold actAssoc actPass
  infer_instance

/-- The action of a cocycle of degree one on even cells. -/
def act : EvenCells Y F.line where
  obj := c.actObj P z
  isInvertible_obj a b := P.isInvertible_kappaPow_tensor _ (c.isInvertible_obj a b)
  mul := c.actMul P hz
  isEquivalence_mul a b d :=
    (isEquivalence_eqToHom _).comp (isEquivalence_map _ (c.isEquivalence_mul a b d))
  parity a b d e := (c.actAssoc P hz a b d e).parity
  assoc a b d e := (c.actAssoc P hz a b d e).toIso

theorem word_act_mul (a b d : ι) : word ((c.act P hz).mul a b d) =
    leftWord Y.toGrayCat (P.kappaPow (z a d) a) (word (c.mul a b d)) := c.word_actMul P hz a b d

theorem oddAssoc_act (a b d e : ι) :
    (c.act P hz).oddAssoc a b d e = c.actAssoc P hz a b d e :=
  OddHom.ext rfl (((c.act P hz).cell_oddAssoc a b d e).trans
    (OddHom.cell_toIso (c.actAssoc P hz a b d e)))

theorem word_actPass (a b d e : ι) : (c.actPass P hz a b d e).word =
    OddCells.tensorLeft (P.kappaPow (z a d) a)
      (OddCells.tensorRight (c.obj d e) (P.passPow (c.mul a b d) (z d e)).word) :=
  OddHom.word_rename _ _ _ _ _

/-- The associator of the shifted cells is a passage, followed by the given associator. -/
theorem word_oddAssoc_act (a b d e : ι) : ((c.act P hz).oddAssoc a b d e).word =
    OddCells.right ((c.act P hz).mul a d e) (c.actPass P hz a b d e).word *
      OddCells.tensorLeft (P.kappaPow (z a e) a) (c.oddAssoc a b d e).word := by
  refine (congrArg OddHom.word (c.oddAssoc_act P hz a b d e)).trans ?_
  refine (OddHom.word_comp _ _).trans (congrArg₂ (· * ·) ?_ (OddHom.word_rename _ _ _ _ _))
  exact (OddCells.right_word _ _).symm

theorem parity_act (a b d e : ι) : (c.act P hz).parity a b d e =
    z d e * (P.degree (Y.toGrayCat.tensor (c.obj a b) (c.obj b d)) + P.degree (c.obj a d)) +
      c.parity a b d e :=
  congrArg (· + _) (P.parity_passPow _ _)

/-- The cocycle zero acts trivially. -/
theorem act_zero (h : ι → ι → ι → (0 : ZMod 2) + 0 + 0 = 0) :
    c.act P (z := fun _ _ => 0) h = c := by
  refine ext_word (fun a b => ?_) (fun a b d => ?_) fun a b d e => ?_
  · exact (congrArg (Y.toGrayCat.tensor · _) (P.kappaPow_zero a)).trans (Y.toGrayCat.unit_tensor _)
  · rw [word_act_mul, P.kappaPow_zero, leftWord_unit]
  · rw [word_oddAssoc_act, word_actPass, P.word_passPow_zero, map_one, map_one, map_one, one_mul,
      P.kappaPow_zero, OddCells.tensorLeft_unit]

/-- The passage past a multiplication of the shifted cells. -/
theorem word_passPow_act_mul (a b d : ι) (p : ZMod 2) :
    (P.passPow ((c.act P hz).mul a b d) p).word =
      OddCells.tensorLeft (P.kappaPow (z a d) a) (P.passPow (c.mul a b d) p).word := by
  rw [← P.word_passPow_left]
  exact P.word_passPow_of_word (P.kappaPow_tensor (add_of_cocycle hz a b d) _ _) rfl
    (c.word_actMul P hz a b d) p

/-- Powers of `κ` at the end of a passage. -/
theorem passPow_mul_passPow {a b d : ι} {x y : Y.toGrayCat.hom a b} (f : x ⟶ y)
    (t : Y.toGrayCat.hom b d) (p q p' q' : ZMod 2) :
    OddCells.tensorLeft (P.kappaPow q a) (OddCells.tensorRight
        (Y.toGrayCat.tensor (P.kappaPow p' b) t)
          (OddCells.tensorLeft (P.kappaPow q' a) (P.passPow f p).word)) *
      OddCells.tensorLeft (P.kappaPow (q + p) a) (OddCells.tensorLeft (P.kappaPow q' a)
        (OddCells.tensorRight t (P.passPow f p').word)) =
      OddCells.tensorLeft (P.kappaPow (q + q') a)
        (OddCells.tensorRight t (P.passPow f (p + p')).word) := by
  rw [← P.word_passPow_add, map_mul, map_mul, OddCells.tensorRight_tensor,
    ← OddCells.tensorLeft_tensorRight, ← OddCells.tensorLeft_tensorRight,
    ← OddCells.tensorLeft_tensorRight, ← OddCells.tensorLeft_tensor, ← OddCells.tensorLeft_tensor,
    ← OddCells.tensorLeft_tensor, P.kappaPow_add, P.kappaPow_add, P.kappaPow_add,
    add_right_comm q p q']

/-- The sum of two cocycles acts by one after the other. -/
theorem act_add {z' : ι → ι → ZMod 2} (hz' : ∀ a b c, z' b c + z' a c + z' a b = 0)
    (h : ∀ a b c, z b c + z' b c + (z a c + z' a c) + (z a b + z' a b) = 0) :
    c.act P (z := fun a b => z a b + z' a b) h = (c.act P hz').act P hz := by
  have ho a b : (c.act P (z := fun a b => z a b + z' a b) h).obj a b =
      ((c.act P hz').act P hz).obj a b :=
    (congrArg (Y.toGrayCat.tensor · _) (P.kappaPow_add _ _ a).symm).trans
      (Y.toGrayCat.tensor_assoc _ _ _)
  have hm a b d : word ((c.act P (z := fun a b => z a b + z' a b) h).mul a b d) =
      word (((c.act P hz').act P hz).mul a b d) := by
    rw [word_act_mul, word_act_mul, word_act_mul, ← P.kappaPow_add, leftWord_tensor]
  refine ext_word ho hm fun a b d e => ?_
  have h₁ := OddCells.right_of_word (F := F) (by rw [ho, ho]) (ho a e) (hm a d e)
  have h₂ : OddCells.tensorLeft (P.kappaPow (z a e) a)
      (OddCells.right ((c.act P hz').mul a d e) (c.actPass P hz' a b d e).word) =
        OddCells.right (((c.act P hz').act P hz).mul a d e)
          (OddCells.tensorLeft (P.kappaPow (z a e) a) (c.actPass P hz' a b d e).word) := by
    refine (OddCells.tensorLeft_right _ _ _).trans (DFunLike.congr_fun (OddCells.right_of_word
      (P.kappaPow_tensor (add_of_cocycle hz a d e) _ _).symm rfl ?_) _)
    exact ((c.act P hz').word_actMul P hz a d e).symm
  rw [word_oddAssoc_act, word_oddAssoc_act, word_oddAssoc_act, h₁, map_mul, h₂, ← mul_assoc,
    ← map_mul, word_actPass, word_actPass, word_actPass, word_passPow_act_mul,
    ← P.kappaPow_add (z a e), OddCells.tensorLeft_tensor]
  have h₃ := passPow_mul_passPow P (c.mul a b d) (c.obj d e) (z d e) (z a d) (z' d e) (z' a d)
  rw [add_of_cocycle hz] at h₃
  exact congrArg (fun ω => OddCells.right _ ω * _) h₃.symm

end EvenCells

end StatementNotions
