import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Over
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.WordTensors
import Canon.Lemmas.StatementNotions.Supercohomology.KappaWords

/-!
# Passages of relative tensor products

A passage of endomorphisms `κ i` of the objects of the second factor of a relative tensor product
gives one of the endomorphisms `(1, κ i)` of the product.

## Main definitions

* `StatementNotions.KappaPassage.product`: the passage of the product.
-/

universe v v'

open CategoryTheory Bicategory HigherFusion TensorCat

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)
open FurtherProofs.MultifusionClassification (restricted word_castEnd)
open UniversalMonoid (word)

variable {ι : Type} {E : Type v} [Category.{0} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] [IsMultifusion ℂ E] {E' : Type v'} [Category.{0} E'] [Preadditive E']
  [Linear ℂ E'] [MonoidalCategory E'] [BraidedCategory E'] (X : CentralCat.{0, 0} ℂ ι E)
  (t : E ⥤ E') [t.Braided] [t.Additive] [t.Linear ℂ] {V : CentralCat.{0, 0} ℂ ι E'}
  (F : FermionLines E') {i j l : ι}

variable {X t}

/-- The second object of a pair. -/
abbrev secondObj (Q : (productOver X t V).toGrayCat.hom i j) : V.toGrayCat.hom i j :=
  Pair.snd (D := restricted t V) Q

/-- The second 1-morphism of a pair. -/
abbrev secondArrow {Q R : (productOver X t V).toGrayCat.hom i j} (p : Q ⟶ R) :
    secondObj Q ⟶ secondObj R := PairHom.snd (D := restricted t V) p

section Lines

variable {Q R : (productOver X t V).toGrayCat.hom i j}

/-- The product of two lines, acting on a pair of objects. -/
theorem word_lineMul (Q : (productOver X t V).toGrayCat.hom i j) (r : ℂ) {a b c : ZMod 2}
    (h : a + b = c) :
    IsPairWord (X := X) (D := restricted t V)
      (lineAt (productOver X t V) F Q a ≫ lineAt (productOver X t V) F Q b)
      (lineAt (productOver X t V) F Q c) (cell (r • lineMul (productOver X t V) F Q h)) 1
      (cell (r • lineMul V F (secondObj Q) h)) :=
  ((((word_productMul X (D := restricted t V) V.central j (F.line a) (F.line b)).comp
    (word_productMap X (D := restricted t V) V.central j (r • (F.mul h).hom))).actLeft Q).cast
      ((productOver X t V).toGrayCat.actLeft_comp Q _ _) rfl).congr
        (cell_smul_lineMul' F (Y := productOver X t V) Q r h).symm (by rw [one_mul, map_one])
        (cell_smul_lineMul' F (secondObj Q) r h).symm

/-- The unit and the line of zero, acting on a pair of objects. -/
theorem word_lineOne (Q : (productOver X t V).toGrayCat.hom i j) :
    IsPairWord (X := X) (D := restricted t V) (𝟙 Q) (lineAt (productOver X t V) F Q 0)
      (cell (lineOne (productOver X t V) F Q)) 1 (cell (lineOne V F (secondObj Q))) :=
  ((((word_productUnit X (D := restricted t V) V.central j).comp
    (word_productMap X (D := restricted t V) V.central j F.unit.hom)).actLeft Q).cast
      ((congrArg (LinearTwoCat.castEnd _).obj
        (((productOver X t V).toGrayCat.left Q).map_id _)).trans (LinearTwoCat.castEnd_id _))
      rfl).congr (cell_lineOne' F (Y := productOver X t V) Q).symm (by rw [one_mul, map_one])
        (cell_lineOne' F (secondObj Q)).symm

/-- The passage of a line past a pair of 1-morphisms. -/
theorem word_linePass (p : Q ⟶ R) (s : ZMod 2) :
    IsPairWord (X := X) (D := restricted t V)
      (lineAt (productOver X t V) F Q s ≫ p) (p ≫ lineAt (productOver X t V) F R s)
      (cell (linePass (productOver X t V) F p s).hom) 1
      (cell (linePass V F (secondArrow p) s).hom) :=
  (IsPairWord.swapLeft _ p).congr (cell_linePass (productOver X t V) F p s).symm
    (crossInv_id_right _ _ _) (cell_linePass V F (secondArrow p) s).symm

/-- The second 1-morphism of the action of a line. -/
theorem secondArrow_lineAt (Q : (productOver X t V).toGrayCat.hom i j) (s : ZMod 2) :
    secondArrow (lineAt (productOver X t V) F Q s) = lineAt V F (secondObj Q) s :=
  snd_actLeft (D := restricted t V) Q _

/-- A multiple of an identity. -/
theorem word_smul_id {Q R : (productOver X t V).toGrayCat.hom i j} (p : Q ⟶ R) (r : ℂ) :
    IsPairWord (X := X) (D := restricted t V) p p (cell (r • 𝟙 p)) 1
      (cell (r • 𝟙 (secondArrow p))) :=
  ⟨r • 𝟙 p, rfl, 𝟙 _, r • 𝟙 _, (toHom_ofPair_smul _ _ _).symm, cell_id _, rfl⟩

/-- The passage of a line past a pair of objects. -/
theorem word_lineBraiding (Q : (productOver X t V).toGrayCat.hom i j)
    (R : (productOver X t V).toGrayCat.hom j l) (s : ZMod 2) (r : ℂ) :
    IsPairWord (X := X) (D := restricted t V)
      ((((productOver X t V).toGrayCat.right R).map Q Q).obj (lineAt (productOver X t V) F Q s))
      (lineAt (productOver X t V) F ((productOver X t V).toGrayCat.tensor Q R) s)
      (cell (r • (lineBraiding (productOver X t V) F Q R s).hom)) 1
      (cell (r • (lineBraiding V F (secondObj Q) (secondObj R) s).hom)) := by
  refine ((((word_productHalf X (D := restricted t V) V.central (F.line s) R).tensorLeft Q).cast
    ((productOver X t V).toGrayCat.act_middle Q R _).symm
    (lineAt_tensor (productOver X t V) F Q R s).symm).comp (word_smul_id _ r)).congr
      ?_ (by rw [map_one, one_mul]) ?_
  · exact mul_smul_id (cell_lineBraiding (productOver X t V) F Q R s).symm r rfl
  · exact mul_smul_id (cell_lineBraiding V F (secondObj Q) (secondObj R) s).symm r
      (secondArrow_lineAt F _ s)

end Lines

/-- The endomorphisms `(1, κ i)`. -/
def Involutions.product (K : Involutions V.toGrayCat) :
    Involutions (productOver X t V).toGrayCat where
  kappa i := Pair.mk (D := restricted t V) (X.toGrayCat.unit i) (K.kappa i)
  mul_self i := Pair.ext' (X.toGrayCat.unit_tensor _) (K.mul_self i)
  comm x := Pair.ext' ((X.toGrayCat.unit_tensor _).trans (X.toGrayCat.tensor_unit _).symm)
    (K.comm (secondObj x))

section Arrows

variable (K : Involutions V.toGrayCat) {Q R S : (productOver X t V).toGrayCat.hom i j}

theorem secondArrow_after (f : Q ⟶ R) :
    secondArrow ((K.product (X := X) (t := t)).after f) = K.after (secondArrow f) := by
  have h {P' Q' R' S' : (productOver X t V).toGrayCat.hom i j} (h : P' = Q') (g : Q' ⟶ R')
      (h' : R' = S') : secondArrow (eqToHom h ≫ g ≫ eqToHom h') =
        eqToHom (congrArg secondObj h) ≫ secondArrow g ≫ eqToHom (congrArg secondObj h') := by
    subst h h'
    rfl
  exact h _ _ _

theorem secondArrow_before (f : Q ⟶ R) (s : ZMod 2) :
    secondArrow ((K.product (X := X) (t := t)).before f ≫ lineAt (productOver X t V) F _ s) =
      K.before (secondArrow f) ≫ lineAt V F _ s :=
  congrArg (K.before (secondArrow f) ≫ ·)
    (secondArrow_lineAt F ((productOver X t V).toGrayCat.tensor ((K.product).kappa i) R) s)

/-- The first 1-morphism of a pair. -/
abbrev firstArrow (f : Q ⟶ R) :
    Pair.fst (D := restricted t V) Q ⟶ Pair.fst (D := restricted t V) R :=
  PairHom.fst (D := restricted t V) f

theorem firstArrow_after (f : Q ⟶ R) (s : ZMod 2) :
    firstArrow ((K.product (X := X) (t := t)).after f) =
      firstArrow ((K.product (X := X) (t := t)).before f ≫ lineAt (productOver X t V) F _ s) := by
  have h {P' Q' R' S' : (productOver X t V).toGrayCat.hom i j} (h : P' = Q') (g : Q' ⟶ R')
      (h' : R' = S') : word (firstArrow (eqToHom h ≫ g ≫ eqToHom h')) = word (firstArrow g) := by
    subst h h'
    refine congrArg word ?_
    refine congrArg firstArrow ?_
    simp
  refine UniversalMonoid.word_injective ((h _ _ _).trans ?_)
  refine (GrayWords.word_unit_right X.toGrayCat (firstArrow f)).trans ?_
  refine (GrayWords.word_unit_left X.toGrayCat (firstArrow f)).symm.trans ?_
  refine Eq.trans ?_ (UniversalMonoid.word_comp _ _).symm
  refine (mul_one _).symm.trans (congrArg (_ * ·) ?_)
  exact ((congrArg word (fst_actLeft (D := restricted t V) _ _)).trans
    (UniversalMonoid.word_id _)).symm

end Arrows

namespace KappaPassage

variable {F} {w : ℂ} (P : KappaPassage V F w)

section Pass

variable {Q R S : (productOver X t V).toGrayCat.hom i j}

/-- The passage past a pair of 1-morphisms. -/
def passPair (f : Q ⟶ R) : (P.toInvolutions.product (X := X) (t := t)).after f ⟶
    (P.toInvolutions.product (X := X) (t := t)).before f ≫
      lineAt (productOver X t V) F _ (P.degree (secondObj Q) + P.degree (secondObj R)) :=
  (PureTensor.ofPair (X := X) (D := restricted t V)
    (p := (P.toInvolutions.product (X := X) (t := t)).after f)
    (q := (P.toInvolutions.product (X := X) (t := t)).before f ≫
      lineAt (productOver X t V) F _ (P.degree (secondObj Q) + P.degree (secondObj R)))
    (eqToHom (firstArrow_after F _ f _)) (eqToHom (secondArrow_after _ f) ≫
      P.pass (secondArrow f) ≫ eqToHom (secondArrow_before F _ f _).symm)).toHom

theorem word_passPair (f : Q ⟶ R) : IsPairWord (X := X) (D := restricted t V)
    ((P.toInvolutions.product (X := X) (t := t)).after f)
    ((P.toInvolutions.product (X := X) (t := t)).before f ≫
      lineAt (productOver X t V) F _ (P.degree (secondObj Q) + P.degree (secondObj R)))
    (cell (P.passPair f)) 1 (cell (P.pass (secondArrow f))) := by
  refine ⟨_, rfl, eqToHom (firstArrow_after F _ f _), eqToHom (secondArrow_after _ f) ≫
    P.pass (secondArrow f) ≫ eqToHom (secondArrow_before F _ f _).symm, rfl, cell_eqToHom _, ?_⟩
  refine (cell_comp _ _).trans ((congrArg₂ (· * ·) (cell_eqToHom _) (cell_comp _ _)).trans ?_)
  exact (one_mul _).trans ((congrArg (_ * ·) (cell_eqToHom _)).trans (mul_one _))

theorem eqToHom_conj {B : LinearTwoCat.{0, 0} ℂ} {a b : B} (p : a ⟶ b) :
    p = eqToHom rfl ≫ p ≫ eqToHom rfl := by
  rw [eqToHom_refl, eqToHom_refl, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]

theorem tensorWord_rename {Q R Q' R' : (productOver X t V).toGrayCat.hom i j} {p q : Q ⟶ R}
    {u : Cells ((productOver X t V).toGrayCat.hom i j)} {e : E} {x : Cells (X.toGrayCat.hom i j)}
    {y : Cells (V.toGrayCat.hom i j)}
    (h : IsTensorWord (X := X) (D := restricted t V) p q u e x y) (hQ : Q' = Q) (hR : R = R') :
    IsTensorWord (X := X) (D := restricted t V) (eqToHom hQ ≫ p ≫ eqToHom hR)
      (eqToHom hQ ≫ q ≫ eqToHom hR) u e x y := by
  subst hQ hR
  exact h.cast (eqToHom_conj p) (eqToHom_conj q)

theorem cell_passLeft_inv {B : Type*} [Category B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] (Y : CentralCat.{0, 0} ℂ ι B) (e : B)
    (a : Y.toGrayCat.hom i j) (x : Y.toGrayCat.hom j l) :
    cell (passLeft Y e a x).inv = Cells.tensorRight Y.toGrayCat x (half Y e a) :=
  inv_eq_inv (cell_passLeft Y e a x) (cell_hom_inv _) (by
    rw [← map_mul]
    exact (congrArg _ (half_mul_halfInv Y e a)).trans (map_one _))

theorem congr_lines {B : LinearTwoCat.{0, 0} ℂ} {a b : B} {p q : a ⟶ b} (h : p = q) {v v' : Cells B}
    (h' : v = v') {c : B} (f : c ⟶ a) (z z' : Cells B) :
    z * right p (right f v) * right p z' = z * right q (right f v') * right q z' := by
  rw [h, h']

theorem passPair_natural {f g : Q ⟶ R} (θ : f ⟶ g) :
    Cells.tensorRight (productOver X t V).toGrayCat (P.toInvolutions.product.kappa j) (cell θ) *
        cell (P.passPair g) =
      cell (P.passPair f) * right (lineAt (productOver X t V) F
        ((productOver X t V).toGrayCat.tensor (P.toInvolutions.product.kappa i) R)
        (P.degree (secondObj Q) + P.degree (secondObj R)))
          (Cells.tensorLeft (productOver X t V).toGrayCat (P.toInvolutions.product.kappa i)
            (cell θ)) := by
  obtain ⟨e, x, y, h⟩ := exists_isTensor (X := X) (D := restricted t V) θ
  have hw : IsTensorWord (X := X) (D := restricted t V) f g (cell θ) e x y := ⟨θ, rfl, h⟩
  refine ((tensorWord_rename (hw.tensorRight (P.toInvolutions.product.kappa j))
    (P.toInvolutions.product.comm Q) (P.toInvolutions.product.comm R).symm).comp
      (P.word_passPair g)).eq ((P.word_passPair f).comp_tensor
        ((hw.tensorLeft (P.toInvolutions.product.kappa i)).whiskerRight _)) ?_ ?_
  · obtain ⟨a, b, -, rfl, rfl⟩ := h
    have key (o : Pair.fst ((productOver X t V).toGrayCat.tensor
        (P.toInvolutions.product.kappa i) R) ⟶ _) (ho : o = 𝟙 _) :
        Cells.tensorRight X.toGrayCat (X.toGrayCat.unit j) (cell a) * 1 =
          1 * (right o (Cells.tensorLeft X.toGrayCat (X.toGrayCat.unit i) (cell a) *
            left (((X.toGrayCat.left (X.toGrayCat.unit i)).map _ _).obj (PairHom.fst g))
              (cell (passLeft X e (X.toGrayCat.unit i) (Pair.fst R)).hom)) *
            left (((X.toGrayCat.left (X.toGrayCat.unit i)).map _ _).obj (PairHom.fst g))
              (cell (RelativeProduct.pass X e o).hom)) := by
      subst ho
      rw [passLeft_unitObj, pass_id, map_one, mul_one, mul_one, mul_one, one_mul,
        Cells.tensorRight_unit]
      refine (Cells.tensorLeft_unit X.toGrayCat (cell a)).symm.trans ?_
      exact (right_id_cell _).symm
    rw [map_one]
    exact key _ (fst_actLeft (D := restricted t V) _ _)
  · obtain ⟨a, b, -, rfl, rfl⟩ := h
    refine (P.pass_natural b).trans ?_
    refine (congrArg (· * _) (P.cell_pass_act_comp (t.obj e) (secondArrow f))).trans ?_
    refine Eq.trans ?_ (congrArg (_ * ·) (map_mul _ _ _).symm)
    refine Eq.trans ?_ (mul_assoc _ _ _)
    let u : act V (V.toGrayCat.tensor (P.kappa i) (secondObj Q)) (t.obj e) ⟶
      P.before (act V (secondObj Q) (t.obj e)) :=
        (passLeft V (t.obj e) (P.kappa i) (secondObj Q)).inv
    have h₁ := exchange u (P.pass (secondArrow f))
    have hu : cell u = Cells.tensorRight V.toGrayCat (secondObj Q) (half V (t.obj e) (P.kappa i)) :=
      cell_passLeft_inv V (t.obj e) (P.kappa i) (secondObj Q)
    rw [right_comp_apply, hu] at h₁
    refine (congrArg (· * _) h₁.symm).trans ?_
    exact congr_lines (secondArrow_lineAt F ((productOver X t V).toGrayCat.tensor
      (P.toInvolutions.product.kappa i) R) _).symm hu.symm _ _ _

theorem passPair_comp (f : Q ⟶ R) (g : R ⟶ S) : cell (P.passPair (f ≫ g)) =
    right (P.toInvolutions.product.after g) (cell (P.passPair f)) *
      left (P.toInvolutions.product.before f)
        (cell (linePass (productOver X t V) F (P.toInvolutions.product.after g)
          (P.degree (secondObj Q) + P.degree (secondObj R))).hom *
          (right (lineAt (productOver X t V) F
              ((productOver X t V).toGrayCat.tensor (P.toInvolutions.product.kappa i) S)
              (P.degree (secondObj Q) + P.degree (secondObj R))) (cell (P.passPair g)) *
            left (P.toInvolutions.product.before g)
              (cell (bitPhase w (P.degree (secondObj Q) + P.degree (secondObj R))
                  (P.degree (secondObj R) + P.degree (secondObj S)) •
                lineMul (productOver X t V) F
                  ((productOver X t V).toGrayCat.tensor (P.toInvolutions.product.kappa i) S)
                  (add_cancel_middle (P.degree (secondObj Q)) (P.degree (secondObj R))
                    (P.degree (secondObj S))))))) := by
  have h₁ := ((P.word_passPair f).whiskerRight (P.toInvolutions.product.after g)).cast rfl
    (Bicategory.Strict.assoc _ _ _)
  have h₂ := word_linePass F (P.toInvolutions.product.after g)
    (P.degree (secondObj Q) + P.degree (secondObj R))
  have h₃ := ((P.word_passPair g).whiskerRight (lineAt (productOver X t V) F
    ((productOver X t V).toGrayCat.tensor (P.toInvolutions.product.kappa i) S)
    (P.degree (secondObj Q) + P.degree (secondObj R)))).cast rfl (Bicategory.Strict.assoc _ _ _)
  have h₄ := (word_lineMul F ((productOver X t V).toGrayCat.tensor
    (P.toInvolutions.product.kappa i) S) (bitPhase w (P.degree (secondObj Q) +
      P.degree (secondObj R)) (P.degree (secondObj R) + P.degree (secondObj S)))
        (add_cancel_middle (P.degree (secondObj Q)) (P.degree (secondObj R))
          (P.degree (secondObj S)))).whiskerLeft (P.toInvolutions.product.before g)
  have h₅ := (h₂.comp (h₃.comp h₄)).whiskerLeft (P.toInvolutions.product.before f)
  refine (P.word_passPair (f ≫ g)).eq ((h₁.comp h₅).cast (P.toInvolutions.product.after_comp f g)
    ((Bicategory.Strict.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (P.toInvolutions.product.before_comp f g)))) ?_ ?_
  · simp only [map_one, one_mul]
  · exact P.pass_comp_of_eq (secondArrow f) (secondArrow g) (secondArrow_after _ g)
      (secondArrow_lineAt F _ _) rfl rfl

theorem pairWord_rename {Q R Q' R' : (productOver X t V).toGrayCat.hom i j} {p q : Q ⟶ R}
    {p' q' : Q' ⟶ R'} {u : Cells ((productOver X t V).toGrayCat.hom i j)}
    {x : Cells (X.toGrayCat.hom i j)} {y : Cells (V.toGrayCat.hom i j)}
    (h : IsPairWord (X := X) (D := restricted t V) p q u x y) (hQ : Q = Q') (hR : R = R')
    (hp : word p = word p') (hq : word q = word q') :
    IsPairWord (X := X) (D := restricted t V) p' q' u x y := by
  subst hQ hR
  exact h.cast (UniversalMonoid.word_injective hp) (UniversalMonoid.word_injective hq)

theorem passPair_central (i : ι) (e : E') :
    cell (P.passPair (X := X) (t := t) (((productOver X t V).central.fn i).obj e)) =
      half (productOver X t V) e (P.toInvolutions.product.kappa i) *
        left (((productOver X t V).toGrayCat.actLeft (P.toInvolutions.product.kappa i)).obj
          (((productOver X t V).central.fn i).obj e))
          (cell (lineOne (productOver X t V) F (P.toInvolutions.product.kappa i))) := by
  have h₁ := word_productHalf X (D := restricted t V) V.central e (P.toInvolutions.product.kappa i)
  have h₂ := (word_lineOne F ((P.toInvolutions.product (X := X) (t := t)).kappa i)).whiskerLeft
    (((productOver X t V).toGrayCat.actLeft (P.toInvolutions.product.kappa i)).obj
      (((productOver X t V).central.fn i).obj e))
  refine (P.word_passPair _).eq (pairWord_rename (h₁.comp (h₂.cast (Bicategory.Strict.comp_id _)
    rfl)) ?_ ?_ ?_ ?_) ?_ ?_
  · exact ((productOver X t V).toGrayCat.tensor_unit _).symm
  · exact ((productOver X t V).toGrayCat.tensor_unit _).symm
  · exact (word_castEnd _ _).trans (Involutions.word_after _ _).symm
  · refine (UniversalMonoid.word_comp _ _).trans (Eq.trans ?_ (UniversalMonoid.word_comp _ _).symm)
    refine congrArg₂ (· * ·) (word_castEnd _ _) ?_
    exact word_lineAt_congr F ((productOver X t V).toGrayCat.tensor_unit _).symm
      (CharTwo.add_self_eq_zero _).symm
  · rw [map_one, one_mul]
  · refine (P.pass_central i e).trans (congrArg (_ * left · _) ?_)
    exact (snd_actLeft (X := X) (D := restricted t V) (P.toInvolutions.product.kappa i)
      ((V.central.fn i).obj e)).symm

theorem passPair_left (a : (productOver X t V).toGrayCat.hom i j)
    {Q R : (productOver X t V).toGrayCat.hom j l} (f : Q ⟶ R) :
    cell (P.passPair ((((productOver X t V).toGrayCat.left a).map Q R).obj f)) =
      Cells.tensorLeft (productOver X t V).toGrayCat a (cell (P.passPair f)) := by
  refine (P.word_passPair _).eq (pairWord_rename ((P.word_passPair f).tensorLeft a)
    (P.toInvolutions.product.left_comm a Q) (P.toInvolutions.product.left_comm a R)
    (P.toInvolutions.product.word_left_after a f) ?_) (map_one _).symm
      (P.pass_left (secondObj a) (secondArrow f))
  refine (congrArg word (LinearTwoFun.map_comp _ _ _)).trans ((UniversalMonoid.word_comp _ _).trans
    (Eq.trans ?_ (UniversalMonoid.word_comp _ _).symm))
  refine congrArg₂ (· * ·) (P.toInvolutions.product.word_left_before a f) ?_
  refine (congrArg word (lineAt_tensor (productOver X t V) F a _ _)).symm.trans
    (word_lineAt_congr F (P.toInvolutions.product.left_comm a R) ?_)
  exact (P.degree_tensor_add (secondObj a) (secondObj Q) (secondObj R)).symm

theorem passPair_right {Q R : (productOver X t V).toGrayCat.hom i j} (f : Q ⟶ R)
    (a : (productOver X t V).toGrayCat.hom j l) :
    cell (P.passPair ((((productOver X t V).toGrayCat.right a).map Q R).obj f)) =
      Cells.tensorRight (productOver X t V).toGrayCat a (cell (P.passPair f)) *
        left ((((productOver X t V).toGrayCat.right a).map _ _).obj
            (P.toInvolutions.product.before f))
          (cell (sign ((P.degree (secondObj Q) + P.degree (secondObj R)) * P.degree (secondObj a)) •
            (lineBraiding (productOver X t V) F
              ((productOver X t V).toGrayCat.tensor (P.toInvolutions.product.kappa i) R) a
                (P.degree (secondObj Q) + P.degree (secondObj R))).hom)) := by
  have h₁ := ((P.word_passPair f).tensorRight a).cast rfl (LinearTwoFun.map_comp _ _ _)
  have h₂ := (word_lineBraiding F
    ((productOver X t V).toGrayCat.tensor (P.toInvolutions.product.kappa i) R) a
    (P.degree (secondObj Q) + P.degree (secondObj R))
    (sign ((P.degree (secondObj Q) + P.degree (secondObj R)) *
      P.degree (secondObj a)))).whiskerLeft
        ((((productOver X t V).toGrayCat.right a).map _ _).obj (P.toInvolutions.product.before f))
  refine (P.word_passPair _).eq (pairWord_rename (h₁.comp h₂)
    ((productOver X t V).toGrayCat.tensor_assoc _ _ _)
    ((productOver X t V).toGrayCat.tensor_assoc _ _ _)
    (P.toInvolutions.product.word_right_after f a) ?_) ?_
      (P.pass_right (secondArrow f) (secondObj a))
  · refine (UniversalMonoid.word_comp _ _).trans (Eq.trans ?_ (UniversalMonoid.word_comp _ _).symm)
    refine congrArg₂ (· * ·) (P.toInvolutions.product.word_right_before f a) ?_
    exact word_lineAt_congr F ((productOver X t V).toGrayCat.tensor_assoc _ _ _)
      (P.degree_add_tensor (secondObj Q) (secondObj R) (secondObj a)).symm
  · simp only [map_one, one_mul]

theorem passPair_twice (f : Q ⟶ R) :
    Cells.tensorRight (productOver X t V).toGrayCat (P.toInvolutions.product.kappa j)
          (cell (P.passPair f)) *
        left ((((productOver X t V).toGrayCat.right (P.toInvolutions.product.kappa j)).map _ _).obj
            (P.toInvolutions.product.before f))
          (cell (lineBraiding (productOver X t V) F
            ((productOver X t V).toGrayCat.tensor (P.toInvolutions.product.kappa i) R)
              (P.toInvolutions.product.kappa j)
                (P.degree (secondObj Q) + P.degree (secondObj R))).hom) *
        (right (lineAt (productOver X t V) F R (P.degree (secondObj Q) + P.degree (secondObj R)))
          (Cells.tensorLeft (productOver X t V).toGrayCat (P.toInvolutions.product.kappa i)
            (cell (P.passPair f))) *
            left f (cell (lineMul (productOver X t V) F R
              (CharTwo.add_self_eq_zero (P.degree (secondObj Q) + P.degree (secondObj R)))))) =
      left f (cell (lineOne (productOver X t V) F R)) := by
  have hT (Q : (productOver X t V).toGrayCat.hom i j) :
      (productOver X t V).toGrayCat.tensor (P.toInvolutions.product.kappa i)
        ((productOver X t V).toGrayCat.tensor (P.toInvolutions.product.kappa i) Q) = Q :=
    ((productOver X t V).toGrayCat.tensor_assoc _ _ _).symm.trans ((congrArg
      ((productOver X t V).toGrayCat.tensor · Q) (P.toInvolutions.product.mul_self i)).trans
        ((productOver X t V).toGrayCat.unit_tensor Q))
  have hT' (Q : (productOver X t V).toGrayCat.hom i j) :
      (productOver X t V).toGrayCat.tensor
        ((productOver X t V).toGrayCat.tensor (P.toInvolutions.product.kappa i) Q)
          (P.toInvolutions.product.kappa j) = Q :=
    (P.toInvolutions.product.comm _).symm.trans (hT Q)
  let g : Q ⟶ R := eqToHom (hT Q).symm ≫
    (((productOver X t V).toGrayCat.left (P.toInvolutions.product.kappa i)).map _ _).obj
      (P.toInvolutions.product.after f) ≫ eqToHom (hT R)
  have h₁ := ((P.word_passPair f).tensorRight (P.toInvolutions.product.kappa j)).cast rfl
    (LinearTwoFun.map_comp _ _ _)
  have h₂ := (word_lineBraiding F
    ((productOver X t V).toGrayCat.tensor (P.toInvolutions.product.kappa i) R)
    (P.toInvolutions.product.kappa j) (P.degree (secondObj Q) + P.degree (secondObj R))
      1).whiskerLeft ((((productOver X t V).toGrayCat.right
        (P.toInvolutions.product.kappa j)).map _ _).obj (P.toInvolutions.product.before f))
  have h₃ := pairWord_rename (p' := f) (q' := g ≫ lineAt (productOver X t V) F R
    (P.degree (secondObj Q) + P.degree (secondObj R))) (h₁.comp h₂) (hT' Q) (hT' R)
    (P.toInvolutions.product.word_after_after f) ((UniversalMonoid.word_comp _ _).trans
      ((congrArg₂ (· * ·) ((P.toInvolutions.product.word_before_after f).trans
        (word_rename _ _ _).symm) (word_lineAt_congr F (hT' R) rfl)).trans
          (UniversalMonoid.word_comp _ _).symm))
  have h₄ := pairWord_rename (p' := g) (q' := f ≫ lineAt (productOver X t V) F R
    (P.degree (secondObj Q) + P.degree (secondObj R)))
    ((P.word_passPair f).tensorLeft (P.toInvolutions.product.kappa i)) (hT Q) (hT R)
    (word_rename _ _ _).symm ((congrArg word (LinearTwoFun.map_comp _ _ _)).trans
      ((UniversalMonoid.word_comp _ _).trans ((congrArg₂ (· * ·)
        (P.toInvolutions.product.word_before_before f) ((congrArg word
          (lineAt_tensor (productOver X t V) F _ _ _)).symm.trans
            (word_lineAt_congr F (hT R) rfl))).trans (UniversalMonoid.word_comp _ _).symm)))
  have h₅ := (h₄.whiskerRight (lineAt (productOver X t V) F R
    (P.degree (secondObj Q) + P.degree (secondObj R)))).cast rfl (Bicategory.Strict.assoc _ _ _)
  have h₆ := (word_lineMul F R 1 (CharTwo.add_self_eq_zero
    (P.degree (secondObj Q) + P.degree (secondObj R)))).whiskerLeft f
  have h₇ := ((word_lineOne F R).whiskerLeft f).cast (Bicategory.Strict.comp_id f) rfl
  have h := (h₃.comp (h₅.comp h₆)).eq h₇ (by simp only [map_one, one_mul]) (by
    rw [one_smul, one_smul]
    refine Eq.trans ?_ (P.pass_twice (secondArrow f))
    exact congrArg (fun q => _ * (right q _ * _)) (secondArrow_lineAt F R _))
  rw [one_smul, one_smul] at h
  exact h

end Pass

theorem half_product (i : ι) (s : ZMod 2) :
    half (productOver X t V) (F.line s) (P.toInvolutions.product.kappa i) =
      cell (sign s • 𝟙 (lineAt (productOver X t V) F (P.toInvolutions.product.kappa i) s)) := by
  have h₁ := word_productHalf X (D := restricted t V) V.central (F.line s)
    (P.toInvolutions.product.kappa i)
  have h₂ := word_smul_id (lineAt (productOver X t V) F (P.toInvolutions.product.kappa i) s)
    (sign s)
  have hq : ((V.toGrayCat.actRight (P.kappa i)).obj ((V.central.fn i).obj (F.line s))) =
      lineAt V F (P.kappa i) s := ends_eq_of_cell (P.half_kappa i s)
  refine (h₁.cast (congrArg₂ (PairHom.mk (D := restricted t V)) ?_ ?_) rfl).eq h₂ rfl
    ((P.half_kappa i s).trans ?_)
  · exact (fst_actRight (D := restricted t V) _ _).trans
      (fst_actLeft (D := restricted t V) _ _).symm
  · exact (snd_actRight (D := restricted t V) _ _).trans
      (hq.trans (secondArrow_lineAt F (P.toInvolutions.product.kappa i) s).symm)
  · exact congrArg (fun q => cell (sign s • 𝟙 q))
      (secondArrow_lineAt F (P.toInvolutions.product.kappa i) s).symm

/-- The passage of a relative tensor product. -/
def product : KappaPassage (productOver X t V) F w where
  toInvolutions := P.toInvolutions.product
  half_kappa := P.half_product
  degree Q := P.degree (secondObj Q)
  degree_kappa := P.degree_kappa
  degree_tensor Q R := P.degree_tensor (secondObj Q) (secondObj R)
  pass f := P.passPair f
  pass_natural θ := P.passPair_natural θ
  pass_comp f g := P.passPair_comp f g
  pass_central i e := P.passPair_central i e
  pass_left a _ _ f := P.passPair_left a f
  pass_right f a := P.passPair_right f a
  pass_twice f := P.passPair_twice f

end KappaPassage

end StatementNotions
