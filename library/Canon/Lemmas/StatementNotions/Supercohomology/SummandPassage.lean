import Canon.Lemmas.StatementNotions.Supercohomology.SummandLines

/-!
# Passages of linear Gray categories of summands

A passage of endomorphisms `κ i` of the objects of a linear Gray category gives one of the same
endomorphisms in the linear Gray category of its summands.

## Main definitions

* `StatementNotions.KappaPassage.summands`: the passage of the summands.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)
open FurtherProofs.GrayCategories (Summand)
open FurtherProofs.MultifusionClassification (summands word_castEnd)
open UniversalMonoid (word)

variable {ι : Type} {i j l : ι} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {Y : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}
  {w : ℂ}

namespace KappaPassage

variable (P : KappaPassage Y F w)

/-- The endomorphisms `κ i`, as summands of themselves. -/
def summandInvolutions : Involutions (summands.obj Y).toGrayCat where
  kappa i := Summand.whole (B := Y.toGrayCat.hom i i) (P.kappa i)
  mul_self i := Summand.ext_cell
    ((Summand.whole_tensor (GrayCategories.toBox Y.toGrayCat) (P.kappa i) (P.kappa i)).symm.trans
      (congrArg (fun z : Y.toGrayCat.hom i i => GrayCategories.cell (Summand.whole z).idem)
        (P.mul_self i)))
  comm {i j} x := by
    have h {a b : Y.toGrayCat.hom i j} (h : a = b) {o : a ⟶ a} {o' : b ⟶ b} (ho : o = 𝟙 a)
        (ho' : o' = 𝟙 b) : o ≍ o' := by
      subst h ho ho'; rfl
    have h' := h (P.comm (underObj x)) (Summand.tensor (D := GrayCategories.toBox Y.toGrayCat)
      (Summand.whole (P.kappa i)) x).one_eq (Summand.tensor (D := GrayCategories.toBox Y.toGrayCat)
        x (Summand.whole (P.kappa j))).one_eq
    refine Summand.ext_cell (GrayCategories.cell_eq_iff.2 ⟨P.comm _, P.comm _, h', h',
      Cells.heq_of_cell (P.comm _) (P.comm _) h' h' ?_⟩)
    exact (cell_boxMap_one rfl _).trans ((P.tensorRight_kappa (Summand.one_eq x) _).symm.trans
      (cell_boxMap_one' rfl _).symm)

variable {x y z : (summands.obj Y).toGrayCat.hom i j}

theorem underArrow_after (f : x ⟶ y) :
    underArrow (P.summandInvolutions.after f) = P.after (underArrow f) := by
  refine UniversalMonoid.word_injective (Eq.trans ?_ (P.word_after _).symm)
  refine (word_underArrow_comp _ _).trans ((congrArg₂ (· * ·) (word_underArrow_eqToHom _)
    ((word_underArrow_comp _ _).trans (congrArg (_ * ·) (word_underArrow_eqToHom _)))).trans ?_)
  rw [one_mul, mul_one]
  exact word_underArrow_right f _

theorem underArrow_before (f : x ⟶ y) :
    underArrow (P.summandInvolutions.before f) = P.before (underArrow f) :=
  UniversalMonoid.word_injective (word_underArrow_left _ f)

theorem underArrow_before_line (f : x ⟶ y) (s : ZMod 2) :
    underArrow (P.summandInvolutions.before f ≫ lineAt (summands.obj Y) F
        ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) y) s) =
      P.before (underArrow f) ≫
        lineAt Y F (Y.toGrayCat.tensor (P.kappa i) (underObj y)) s :=
  congrArg₂ (· ≫ ·) (P.underArrow_before f) (underArrow_lineAt F _ s)

/-- The passage past the 1-morphism of a summand. -/
def passUnder (f : x ⟶ y) : underArrow (P.summandInvolutions.after f) ⟶
    underArrow (P.summandInvolutions.before f ≫ lineAt (summands.obj Y) F
      ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) y)
        (P.degree (underObj x) + P.degree (underObj y))) :=
  eqToHom (P.underArrow_after f) ≫ P.pass (underArrow f) ≫
    eqToHom (P.underArrow_before_line f _).symm

theorem cell_passUnder (f : x ⟶ y) : cell (P.passUnder f) = cell (P.pass (underArrow f)) :=
  cell_rename _ _ _

/-- The passage commutes with the idempotents. -/
theorem idemOf_passUnder (f : x ⟶ y) :
    idemOf (P.summandInvolutions.after f) ≫ P.passUnder f = P.passUnder f ≫ idemOf _ := by
  let s := P.degree (underObj x) + P.degree (underObj y)
  let z := (summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) y
  have h₁ : cell (idemOf (P.summandInvolutions.after f)) =
      Cells.tensorRight Y.toGrayCat (P.kappa j) (cell (idemOf f)) :=
    (cell_idemOf_rename _ _ _).trans (cell_idemOf_right f _)
  have h₂ : cell (idemOf (P.summandInvolutions.before f)) =
      Cells.tensorLeft Y.toGrayCat (P.kappa i) (cell (idemOf f)) := cell_idemOf_left _ f
  have h₃ : cell (idemOf (P.summandInvolutions.before f ≫ lineAt (summands.obj Y) F z s)) =
      right (lineAt Y F (underObj z) s) (cell (idemOf (P.summandInvolutions.before f))) := by
    refine (cell_idemOf_comp _ _).trans ?_
    refine (congrArg₂ (· * ·) (congrArg (right · _) (underArrow_lineAt F z s))
      (congrArg _ (cell_idemOf_actLeft z _))).trans ?_
    refine (congrArg (_ * ·) (left_right_apply _ _ _)).trans ((map_mul _ _ _).symm.trans ?_)
    exact congrArg _ (cell_idemOf_mul _)
  refine cell_injective ((cell_comp _ _).trans (Eq.trans ?_ (cell_comp _ _).symm))
  refine (congrArg₂ (· * ·) h₁ (P.cell_passUnder f)).trans ((P.pass_natural (idemOf f)).trans ?_)
  exact congrArg₂ (· * ·) (P.cell_passUnder f).symm (h₃.trans (congrArg _ h₂)).symm

/-- The passage past a summand of a 1-morphism. -/
def passSummand (f : x ⟶ y) : P.summandInvolutions.after f ⟶
    P.summandInvolutions.before f ≫ lineAt (summands.obj Y) F
      ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) y)
        (P.degree (underObj x) + P.degree (underObj y)) :=
  part (B := Y.toGrayCat.hom i j) (P.passUnder f) (P.idemOf_passUnder f)

theorem isPart_passSummand (f : x ⟶ y) : IsPart (B := Y.toGrayCat.hom i j)
    (P.summandInvolutions.after f) (P.summandInvolutions.before f ≫ lineAt (summands.obj Y) F
      ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) y)
        (P.degree (underObj x) + P.degree (underObj y)))
    (cell (P.passSummand f)) (cell (P.pass (underArrow f))) :=
  (isPart_part (B := Y.toGrayCat.hom i j) _ _).congr rfl (P.cell_passUnder f)

theorem passSummand_natural {f g : x ⟶ y} (θ : f ⟶ g) :
    Cells.tensorRight (summands.obj Y).toGrayCat (P.summandInvolutions.kappa j) (cell θ) *
        cell (P.passSummand g) =
      cell (P.passSummand f) * right (lineAt (summands.obj Y) F
          ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) y)
          (P.degree (underObj x) + P.degree (underObj y)))
        (Cells.tensorLeft (summands.obj Y).toGrayCat (P.summandInvolutions.kappa i) (cell θ)) := by
  have h : IsPart (B := Y.toGrayCat.hom i j) f g (cell θ) (cell θ.1) :=
    ⟨θ, θ.1, θ.2.1, θ.2.2, rfl, rfl⟩
  refine (((h.tensorRight (D := Y.toGrayCat) (P.summandInvolutions.kappa j)).rename
    (P.summandInvolutions.comm x).symm (P.summandInvolutions.comm y).symm
    (P.summandInvolutions.word_after f).symm (P.summandInvolutions.word_after g).symm).comp
      (P.isPart_passSummand g)).eq ((P.isPart_passSummand f).comp
        ((h.tensorLeft (D := Y.toGrayCat) (P.summandInvolutions.kappa i)).whiskerRight _)) ?_
  exact (P.pass_natural θ.1).trans (congrArg (fun q => _ * right q _) (underArrow_lineAt F
    ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) y) _).symm)

theorem passSummand_comp (f : x ⟶ y) (g : y ⟶ z) : cell (P.passSummand (f ≫ g)) =
    right (P.summandInvolutions.after g) (cell (P.passSummand f)) *
      left (P.summandInvolutions.before f)
        (cell (linePass (summands.obj Y) F (P.summandInvolutions.after g)
          (P.degree (underObj x) + P.degree (underObj y))).hom *
          (right (lineAt (summands.obj Y) F
              ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) z)
              (P.degree (underObj x) + P.degree (underObj y))) (cell (P.passSummand g)) *
            left (P.summandInvolutions.before g)
              (cell (bitPhase w (P.degree (underObj x) + P.degree (underObj y))
                  (P.degree (underObj y) + P.degree (underObj z)) •
                lineMul (summands.obj Y) F
                  ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) z)
                  (add_cancel_middle (P.degree (underObj x)) (P.degree (underObj y))
                    (P.degree (underObj z))))))) := by
  have h₁ := ((P.isPart_passSummand f).whiskerRight (P.summandInvolutions.after g)).rename rfl rfl
    rfl (congrArg word (Bicategory.Strict.assoc _ _ _))
  have h₂ := IsPart.linePass F (P.summandInvolutions.after g)
    (P.degree (underObj x) + P.degree (underObj y))
  have h₃ := ((P.isPart_passSummand g).whiskerRight (lineAt (summands.obj Y) F
    ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) z)
    (P.degree (underObj x) + P.degree (underObj y)))).rename rfl rfl rfl
      (congrArg word (Bicategory.Strict.assoc _ _ _))
  have h₄ := (IsPart.lineMul F ((summands.obj Y).toGrayCat.tensor
    (P.summandInvolutions.kappa i) z) (bitPhase w (P.degree (underObj x) +
      P.degree (underObj y)) (P.degree (underObj y) + P.degree (underObj z)))
        (add_cancel_middle (P.degree (underObj x)) (P.degree (underObj y))
          (P.degree (underObj z)))).whiskerLeft (P.summandInvolutions.before g)
  have h₅ := (h₂.comp (h₃.comp h₄)).whiskerLeft (P.summandInvolutions.before f)
  refine (P.isPart_passSummand (f ≫ g)).eq ((h₁.comp h₅).rename rfl rfl
    (congrArg word (P.summandInvolutions.after_comp f g))
    (congrArg word ((Bicategory.Strict.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (P.summandInvolutions.before_comp f g))))) ?_
  exact P.pass_comp_of_eq (underArrow f) (underArrow g) (P.underArrow_after g)
      (underArrow_lineAt F _ _) (P.underArrow_before f) (P.underArrow_before g)

theorem passSummand_central (i : ι) (e : E) :
    cell (P.passSummand (((summands.obj Y).central.fn i).obj e)) =
      half (summands.obj Y) e (P.summandInvolutions.kappa i) *
        left (((summands.obj Y).toGrayCat.actLeft (P.summandInvolutions.kappa i)).obj
          (((summands.obj Y).central.fn i).obj e))
          (cell (lineOne (summands.obj Y) F (P.summandInvolutions.kappa i))) := by
  have h₁ := IsPart.half e (P.summandInvolutions.kappa i)
  have h₂ := ((IsPart.lineOne F (P.summandInvolutions.kappa i)).whiskerLeft
    (((summands.obj Y).toGrayCat.actLeft (P.summandInvolutions.kappa i)).obj
      (((summands.obj Y).central.fn i).obj e))).rename rfl rfl
        (congrArg word (Bicategory.Strict.comp_id _)) rfl
  refine (P.isPart_passSummand _).eq ((h₁.comp h₂).rename
    ((summands.obj Y).toGrayCat.tensor_unit _).symm ((summands.obj Y).toGrayCat.tensor_unit _).symm
    ((word_castEnd _ _).trans (Involutions.word_after _ _).symm)
    (word_comp_congr (word_castEnd _ _) (word_lineAt_congr F
      ((summands.obj Y).toGrayCat.tensor_unit _).symm (CharTwo.add_self_eq_zero _).symm))) ?_
  exact (P.pass_central i e).trans (congrArg (_ * left · _) (underArrow_actLeft (D := Y.toGrayCat)
    (P.summandInvolutions.kappa i) (((summands.obj Y).central.fn i).obj e)).symm)

theorem passSummand_left (a : (summands.obj Y).toGrayCat.hom i j)
    {x y : (summands.obj Y).toGrayCat.hom j l} (f : x ⟶ y) :
    cell (P.passSummand ((((summands.obj Y).toGrayCat.left a).map x y).obj f)) =
      Cells.tensorLeft (summands.obj Y).toGrayCat a (cell (P.passSummand f)) := by
  refine (P.isPart_passSummand _).eq (((P.isPart_passSummand f).tensorLeft (D := Y.toGrayCat)
    a).rename (P.summandInvolutions.left_comm a x) (P.summandInvolutions.left_comm a y)
    (P.summandInvolutions.word_left_after a f) ?_) ?_
  · refine (congrArg word (LinearTwoFun.map_comp _ _ _)).trans ?_
    refine word_comp_congr (P.summandInvolutions.word_left_before a f) ?_
    refine (congrArg word (lineAt_tensor (summands.obj Y) F a _ _)).symm.trans
      (word_lineAt_congr F (P.summandInvolutions.left_comm a y) ?_)
    exact (P.degree_tensor_add (underObj a) (underObj x) (underObj y)).symm
  · have h : underArrow ((((summands.obj Y).toGrayCat.left a).map x y).obj f) =
        ((Y.toGrayCat.left (underObj a)).map _ _).obj (underArrow f) :=
      UniversalMonoid.word_injective (word_underArrow_left a f)
    exact (congrArg (fun p => cell (P.pass p)) h).trans (P.pass_left (underObj a) (underArrow f))

theorem passSummand_right {x y : (summands.obj Y).toGrayCat.hom i j} (f : x ⟶ y)
    (a : (summands.obj Y).toGrayCat.hom j l) :
    cell (P.passSummand ((((summands.obj Y).toGrayCat.right a).map x y).obj f)) =
      Cells.tensorRight (summands.obj Y).toGrayCat a (cell (P.passSummand f)) *
        left ((((summands.obj Y).toGrayCat.right a).map _ _).obj
            (P.summandInvolutions.before f))
          (cell (sign ((P.degree (underObj x) + P.degree (underObj y)) * P.degree (underObj a)) •
            (lineBraiding (summands.obj Y) F
              ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) y) a
                (P.degree (underObj x) + P.degree (underObj y))).hom)) := by
  have h₁ := ((P.isPart_passSummand f).tensorRight (D := Y.toGrayCat) a).rename rfl rfl rfl
    (congrArg word (LinearTwoFun.map_comp _ _ _))
  have h₂ := (IsPart.lineBraiding F
    ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) y) a
    (P.degree (underObj x) + P.degree (underObj y))
    (sign ((P.degree (underObj x) + P.degree (underObj y)) *
      P.degree (underObj a)))).whiskerLeft
        ((((summands.obj Y).toGrayCat.right a).map _ _).obj (P.summandInvolutions.before f))
  refine (P.isPart_passSummand _).eq ((h₁.comp h₂).rename
    ((summands.obj Y).toGrayCat.tensor_assoc _ _ _)
    ((summands.obj Y).toGrayCat.tensor_assoc _ _ _)
    (P.summandInvolutions.word_right_after f a) ?_) ?_
  · refine word_comp_congr (P.summandInvolutions.word_right_before f a) ?_
    exact word_lineAt_congr F ((summands.obj Y).toGrayCat.tensor_assoc _ _ _)
      (P.degree_add_tensor (underObj x) (underObj y) (underObj a)).symm
  · have h {z : (summands.obj Y).toGrayCat.hom i j} {z' : (summands.obj Y).toGrayCat.hom i j}
        (f : z ⟶ z') : underArrow ((((summands.obj Y).toGrayCat.right a).map z z').obj f) =
          ((Y.toGrayCat.right (underObj a)).map _ _).obj (underArrow f) :=
      UniversalMonoid.word_injective (word_underArrow_right f a)
    refine (congrArg (fun p => cell (P.pass p)) (h f)).trans
      ((P.pass_right (underArrow f) (underObj a)).trans (congrArg (_ * left · _) ?_))
    exact ((h (P.summandInvolutions.before f)).trans
      (congrArg ((Y.toGrayCat.right (underObj a)).map _ _).obj (P.underArrow_before f))).symm

theorem half_summands (i : ι) (s : ZMod 2) :
    half (summands.obj Y) (F.line s) (P.summandInvolutions.kappa i) =
      cell (sign s • 𝟙 (lineAt (summands.obj Y) F (P.summandInvolutions.kappa i) s)) := by
  refine (IsPart.half_whole (F.line s) (P.kappa i)).trans ((congrArg _ (P.half_kappa i s)).trans ?_)
  have h : Summand.Hom.whole (lineAt Y F (P.kappa i) s) =
      lineAt (summands.obj Y) F (P.summandInvolutions.kappa i) s :=
    CategoryTheory.Functor.congr_obj
      ((Summand.inclusion.app Y.toGrayCat).actLeft_comp_fn (P.kappa i)) _
  exact congrArg (fun p : P.summandInvolutions.kappa i ⟶ P.summandInvolutions.kappa i =>
    cell (sign s • 𝟙 p)) h

theorem passSummand_twice (f : x ⟶ y) :
    Cells.tensorRight (summands.obj Y).toGrayCat (P.summandInvolutions.kappa j)
          (cell (P.passSummand f)) *
        left ((((summands.obj Y).toGrayCat.right (P.summandInvolutions.kappa j)).map _ _).obj
            (P.summandInvolutions.before f))
          (cell (lineBraiding (summands.obj Y) F
            ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) y)
              (P.summandInvolutions.kappa j)
                (P.degree (underObj x) + P.degree (underObj y))).hom) *
        (right (lineAt (summands.obj Y) F y (P.degree (underObj x) + P.degree (underObj y)))
          (Cells.tensorLeft (summands.obj Y).toGrayCat (P.summandInvolutions.kappa i)
            (cell (P.passSummand f))) *
            left f (cell (lineMul (summands.obj Y) F y
              (CharTwo.add_self_eq_zero (P.degree (underObj x) + P.degree (underObj y)))))) =
      left f (cell (lineOne (summands.obj Y) F y)) := by
  have hT (x : (summands.obj Y).toGrayCat.hom i j) :
      (summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i)
        ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) x) = x :=
    ((summands.obj Y).toGrayCat.tensor_assoc _ _ _).symm.trans ((congrArg
      ((summands.obj Y).toGrayCat.tensor · x) (P.summandInvolutions.mul_self i)).trans
        ((summands.obj Y).toGrayCat.unit_tensor x))
  have hT' (x : (summands.obj Y).toGrayCat.hom i j) :
      (summands.obj Y).toGrayCat.tensor
        ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) x)
          (P.summandInvolutions.kappa j) = x :=
    (P.summandInvolutions.comm _).symm.trans (hT x)
  let g : x ⟶ y := eqToHom (hT x).symm ≫
    (((summands.obj Y).toGrayCat.left (P.summandInvolutions.kappa i)).map _ _).obj
      (P.summandInvolutions.after f) ≫ eqToHom (hT y)
  have h₁ := ((P.isPart_passSummand f).tensorRight (D := Y.toGrayCat)
    (P.summandInvolutions.kappa j)).rename rfl rfl rfl (congrArg word (LinearTwoFun.map_comp _ _ _))
  have h₂ := (IsPart.lineBraiding F
    ((summands.obj Y).toGrayCat.tensor (P.summandInvolutions.kappa i) y)
    (P.summandInvolutions.kappa j) (P.degree (underObj x) + P.degree (underObj y))
      1).whiskerLeft ((((summands.obj Y).toGrayCat.right
        (P.summandInvolutions.kappa j)).map _ _).obj (P.summandInvolutions.before f))
  have h₃ := (h₁.comp h₂).rename (f' := f) (g' := g ≫ lineAt (summands.obj Y) F y
    (P.degree (underObj x) + P.degree (underObj y))) (hT' x) (hT' y)
    (P.summandInvolutions.word_after_after f) (word_comp_congr
      ((P.summandInvolutions.word_before_after f).trans (word_rename _ _ _).symm)
        (word_lineAt_congr F (hT' y) rfl))
  have h₄ := ((P.isPart_passSummand f).tensorLeft (D := Y.toGrayCat)
    (P.summandInvolutions.kappa i)).rename (f' := g) (g' := f ≫ lineAt (summands.obj Y) F y
    (P.degree (underObj x) + P.degree (underObj y))) (hT x) (hT y) (word_rename _ _ _).symm
      ((congrArg word (LinearTwoFun.map_comp _ _ _)).trans (word_comp_congr
        (P.summandInvolutions.word_before_before f) ((congrArg word
          (lineAt_tensor (summands.obj Y) F _ _ _)).symm.trans (word_lineAt_congr F (hT y) rfl))))
  have h₅ := (h₄.whiskerRight (lineAt (summands.obj Y) F y
    (P.degree (underObj x) + P.degree (underObj y)))).rename rfl rfl rfl
      (congrArg word (Bicategory.Strict.assoc _ _ _))
  have h₆ := (IsPart.lineMul F y 1 (CharTwo.add_self_eq_zero
    (P.degree (underObj x) + P.degree (underObj y)))).whiskerLeft f
  have h₇ := ((IsPart.lineOne F y).whiskerLeft f).rename rfl rfl
    (congrArg word (Bicategory.Strict.comp_id f)) rfl
  have e : underArrow ((((summands.obj Y).toGrayCat.right
      (P.summandInvolutions.kappa j)).map _ _).obj (P.summandInvolutions.before f)) =
        ((Y.toGrayCat.right (P.kappa j)).map _ _).obj (P.before (underArrow f)) :=
    (UniversalMonoid.word_injective (word_underArrow_right (P.summandInvolutions.before f)
      (P.summandInvolutions.kappa j))).trans
        (congrArg ((Y.toGrayCat.right (P.kappa j)).map _ _).obj (P.underArrow_before f))
  have h := (h₃.comp (h₅.comp h₆)).eq h₇ (by
    rw [one_smul, one_smul]
    exact P.pass_twice_of_eq (underArrow f) e (underArrow_lineAt F y _))
  rw [one_smul, one_smul] at h
  exact h

/-- **The passage of the linear Gray category of summands.** -/
def summands : KappaPassage (summands.obj Y) F w where
  toInvolutions := P.summandInvolutions
  half_kappa := P.half_summands
  degree x := P.degree (underObj x)
  degree_kappa := P.degree_kappa
  degree_tensor x y := P.degree_tensor (underObj x) (underObj y)
  pass f := P.passSummand f
  pass_natural θ := P.passSummand_natural θ
  pass_comp f g := P.passSummand_comp f g
  pass_central i e := P.passSummand_central i e
  pass_left a _ _ f := P.passSummand_left a f
  pass_right f a := P.passSummand_right f a
  pass_twice f := P.passSummand_twice f

end KappaPassage

end StatementNotions
