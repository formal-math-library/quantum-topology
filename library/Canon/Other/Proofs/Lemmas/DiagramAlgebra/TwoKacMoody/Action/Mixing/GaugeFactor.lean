import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.BlockAAB
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.DotPolynomials
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.InterchangeSymm

/-!
# The factor that makes an interchange a mixing

For two strands of different actions the factor is `Q i j` in the dots for different colours and
minus the squared inverse of the difference of the dots for one colour. It commutes with what
commutes with the dots, and the crossings of an action exchange it up to divided differences.

## Main definitions

* `Canon.TwoKacMoody.Action.stayInv`: the inverse of the difference of the dots.
* `Canon.TwoKacMoody.Action.gauge`: the factor.

## Main statements

* `Canon.TwoKacMoody.Action.Interchange.gauge_cross`: two factors pass through a crossing.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.TwoKacMoody.Action

open SignedIndex MixedCrossings

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u} {A B : Action k D I} {Q : I → I → MvPolynomial (Fin 2) k}

/-- The difference of the dots commutes with morphisms. -/
lemma dotSub_naturality (i : I) {M N : D} (f : M ⟶ N) :
    (A.G (pos i)).map ((B.G (pos i)).map f) ≫ dotSub A B i N =
      dotSub A B i M ≫ (A.G (pos i)).map ((B.G (pos i)).map f) := by
  simp only [dotSub, Preadditive.comp_sub, Preadditive.sub_comp, ← Functor.map_comp,
    (B.dot i).naturality]
  exact congrArg (· - _) ((A.dot i).naturality _)

variable (hiso : ∀ i M, IsIso (dotSub A B i M))

/-- The inverse of the difference of the dots. -/
def stayInv (i : I) : B.G (pos i) ⋙ A.G (pos i) ⟶ B.G (pos i) ⋙ A.G (pos i) where
  app M := haveI := hiso i M; inv (dotSub A B i M)
  naturality M N f := by
    have := hiso i M
    have := hiso i N
    exact (inv_intertwine (dotSub_naturality i f).symm (IsIso.inv_hom_id (dotSub A B i M))
      (IsIso.hom_inv_id (dotSub A B i N))).symm

@[reassoc]
lemma stayInv_dotSub (i : I) (M : D) : (stayInv hiso i).app M ≫ dotSub A B i M = 𝟙 _ := by
  have := hiso i M
  exact IsIso.inv_hom_id _

@[reassoc]
lemma dotSub_stayInv (i : I) (M : D) : dotSub A B i M ≫ (stayInv hiso i).app M = 𝟙 _ := by
  have := hiso i M
  exact IsIso.hom_inv_id _

variable (A B) in
/-- A polynomial in the dots of two strands, as a natural transformation. -/
def dotPoly (p : MvPolynomial (Fin 2) k) (i j : I) :
    B.G (pos j) ⋙ A.G (pos i) ⟶ B.G (pos j) ⋙ A.G (pos i) where
  app M := evalPair₂ A B p i j M
  naturality M N f := by
    show (A.G (pos i)).map ((B.G (pos j)).map f) ≫ evalPair₂ A B p i j N =
      evalPair₂ A B p i j M ≫ (A.G (pos i)).map ((B.G (pos j)).map f)
    rw [evalPair₂_eq, evalPair₂_eq]
    refine (evalPair_intertwine p ((A.dot i).naturality _).symm ?_).symm
    rw [End.of, End.of, ← Functor.map_comp, ← Functor.map_comp, (B.dot j).naturality]

variable (Q) in
open scoped Classical in
/-- The factor for a strand of `A` left of a strand of `B`. -/
def gauge (i j : I) : B.G (pos j) ⋙ A.G (pos i) ⟶ B.G (pos j) ⋙ A.G (pos i) :=
  if h : i = j then h ▸ (-(stayInv hiso i ≫ stayInv hiso i)) else dotPoly A B (Q i j) i j

/-- The factor at an object. -/
abbrev gaugeApp (Q : I → I → MvPolynomial (Fin 2) k) (hiso : ∀ i M, IsIso (dotSub A B i M))
    (i j : I) (M : D) :
    (A.G (pos i)).obj ((B.G (pos j)).obj M) ⟶ (A.G (pos i)).obj ((B.G (pos j)).obj M) :=
  (gauge Q hiso i j).app M

/-- The inverse of the difference of the dots at an object. -/
abbrev stayApp (i : I) (M : D) :
    (A.G (pos i)).obj ((B.G (pos i)).obj M) ⟶ (A.G (pos i)).obj ((B.G (pos i)).obj M) :=
  (stayInv hiso i).app M

lemma gauge_app_self (i : I) (M : D) :
    gaugeApp Q hiso i i M = -(stayApp hiso i M ≫ stayApp hiso i M) := by
  rw [gaugeApp, gauge, dif_pos rfl]
  rfl

lemma gauge_app_of_ne {i j : I} (h : i ≠ j) (M : D) :
    gaugeApp Q hiso i j M = evalPair₂ A B (Q i j) i j M := by
  rw [gaugeApp, gauge, dif_neg h]
  rfl

/-- What carries dots to dots carries inverse differences to inverse differences. -/
lemma stayInv_intertwine (F F' : D ⥤ D) [F.Additive] [F'.Additive] {i : I} {M N : D}
    {P : F.obj ((A.G (pos i)).obj ((B.G (pos i)).obj M)) ⟶
      F'.obj ((A.G (pos i)).obj ((B.G (pos i)).obj N))}
    (ha : F.map ((A.dot i).app ((B.G (pos i)).obj M)) ≫ P =
      P ≫ F'.map ((A.dot i).app ((B.G (pos i)).obj N)))
    (hb : F.map ((A.G (pos i)).map ((B.dot i).app M)) ≫ P =
      P ≫ F'.map ((A.G (pos i)).map ((B.dot i).app N))) :
    F.map (stayApp hiso i M) ≫ P = P ≫ F'.map (stayApp hiso i N) :=
  inv_intertwine (x := F.map (dotSub A B i M)) (y := F'.map (dotSub A B i N))
    (by simp only [dotSub, Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, ha, hb])
    ((F.map_comp _ _).symm.trans ((congrArg F.map (stayInv_dotSub hiso i M)).trans (F.map_id _)))
    ((F'.map_comp _ _).symm.trans
      ((congrArg F'.map (dotSub_stayInv hiso i N)).trans (F'.map_id _)))

/-- What carries dots to dots carries factors to factors. -/
lemma gauge_intertwine (F F' : D ⥤ D) [F.Additive] [F.Linear k] [F'.Additive] [F'.Linear k]
    {i j : I} {M N : D}
    {P : F.obj ((A.G (pos i)).obj ((B.G (pos j)).obj M)) ⟶
      F'.obj ((A.G (pos i)).obj ((B.G (pos j)).obj N))}
    (ha : F.map ((A.dot i).app ((B.G (pos j)).obj M)) ≫ P =
      P ≫ F'.map ((A.dot i).app ((B.G (pos j)).obj N)))
    (hb : F.map ((A.G (pos i)).map ((B.dot j).app M)) ≫ P =
      P ≫ F'.map ((A.G (pos i)).map ((B.dot j).app N))) :
    F.map (gaugeApp Q hiso i j M) ≫ P = P ≫ F'.map (gaugeApp Q hiso i j N) := by
  by_cases h : i = j
  · subst h
    simp only [gauge_app_self, Functor.map_neg, Functor.map_comp, Preadditive.neg_comp,
      Preadditive.comp_neg, Category.assoc]
    rw [stayInv_intertwine hiso F F' ha hb, reassoc_of% stayInv_intertwine hiso F F' ha hb]
  · simp only [gauge_app_of_ne hiso h, evalPair₂_eq, map_evalPair_end]
    exact evalPair_intertwine _ ha hb

/-- The left dot commutes with the factor. -/
lemma dot_gauge (i j : I) (M : D) :
    (A.dot i).app ((B.G (pos j)).obj M) ≫ gaugeApp Q hiso i j M =
      gaugeApp Q hiso i j M ≫ (A.dot i).app ((B.G (pos j)).obj M) :=
  (gauge_intertwine hiso (𝟭 D) (𝟭 D) (P := (A.dot i).app ((B.G (pos j)).obj M)) rfl
    ((A.dot i).naturality _)).symm

/-- The right dot commutes with the factor. -/
lemma map_dot_gauge (i j : I) (M : D) :
    (A.G (pos i)).map ((B.dot j).app M) ≫ gaugeApp Q hiso i j M =
      gaugeApp Q hiso i j M ≫ (A.G (pos i)).map ((B.dot j).app M) :=
  (gauge_intertwine hiso (𝟭 D) (𝟭 D) (P := (A.G (pos i)).map ((B.dot j).app M))
    ((A.dot i).naturality _).symm rfl).symm

namespace Interchange

variable (K : Interchange A B)

/-- The interchange at an object, for upward strands. -/
abbrev past (i j : I) (M : D) :
    (A.G (pos i)).obj ((B.G (pos j)).obj M) ⟶ (B.G (pos j)).obj ((A.G (pos i)).obj M) :=
  (K.iso (pos i) (pos j)).hom.app M

/-- Its inverse. -/
abbrev back (i j : I) (M : D) :
    (B.G (pos j)).obj ((A.G (pos i)).obj M) ⟶ (A.G (pos i)).obj ((B.G (pos j)).obj M) :=
  (K.iso (pos i) (pos j)).inv.app M

lemma dot_back (i j : I) (M : D) :
    (B.G (pos j)).map ((A.dot i).app M) ≫ K.back i j M =
      K.back i j M ≫ (A.dot i).app ((B.G (pos j)).obj M) :=
  inv_comp_of_comp_hom ((K.iso _ _).app M) ((K.iso _ _).app M) (K.dot_left i (pos j) M)

lemma map_dot_back (i j : I) (M : D) :
    (B.dot j).app ((A.G (pos i)).obj M) ≫ K.back i j M =
      K.back i j M ≫ (A.G (pos i)).map ((B.dot j).app M) :=
  inv_comp_of_comp_hom ((K.iso _ _).app M) ((K.iso _ _).app M) (K.dot_right (pos i) j M)

/-- Differences of dots pass through the interchange with the sign `-1`. -/
lemma dotSub_past (i : I) (M : D) :
    dotSub A B i M ≫ K.past i i M = -(K.past i i M ≫ dotSub B A i M) := by
  simp only [dotSub, Preadditive.sub_comp, Preadditive.comp_sub, past, K.dot_left, K.dot_right,
    neg_sub]

include K hiso in
/-- The difference of the dots is invertible in the other order. -/
lemma isIso_dotSub_symm (i : I) (M : D) : IsIso (dotSub B A i M) := by
  have := hiso i M
  have h : dotSub B A i M = -(K.back i i M ≫ dotSub A B i M ≫ K.past i i M) := by
    rw [K.dotSub_past, Preadditive.comp_neg, neg_neg]
    exact (Iso.inv_hom_id_assoc ((K.iso (pos i) (pos i)).app M) _).symm
  rw [h]
  exact ⟨⟨-inv (K.back i i M ≫ dotSub A B i M ≫ K.past i i M),
    by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, IsIso.hom_inv_id],
    by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, IsIso.inv_hom_id]⟩⟩

variable (hiso' : ∀ i M, IsIso (dotSub B A i M))

/-- Inverse differences pass through the interchange with the sign `-1`. -/
lemma stayInv_past (i : I) (M : D) :
    stayApp hiso i M ≫ K.past i i M = -(K.past i i M ≫ stayApp hiso' i M) := by
  rw [← Preadditive.comp_neg]
  refine inv_intertwine (y := -(dotSub B A i M)) ?_ (stayInv_dotSub hiso i M) ?_
  · rw [K.dotSub_past, Preadditive.comp_neg]
  · rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    exact dotSub_stayInv hiso' i M

variable (i j l : I) (M : D)

lemma dot_map_past :
    (A.dot i).app ((A.G (pos j)).obj ((B.G (pos l)).obj M)) ≫
        (A.G (pos i)).map (K.past j l M) =
      (A.G (pos i)).map (K.past j l M) ≫ (A.dot i).app _ :=
  ((A.dot i).naturality _).symm

lemma dot_map_back :
    (A.dot i).app ((B.G (pos l)).obj ((A.G (pos j)).obj M)) ≫
        (A.G (pos i)).map (K.back j l M) =
      (A.G (pos i)).map (K.back j l M) ≫ (A.dot i).app _ :=
  ((A.dot i).naturality _).symm

lemma map_dot_map_past :
    (A.G (pos i)).map ((A.G (pos j)).map ((B.dot l).app M)) ≫ (A.G (pos i)).map (K.past j l M) =
      (A.G (pos i)).map (K.past j l M) ≫ (A.G (pos i)).map ((B.dot l).app _) := by
  rw [← Functor.map_comp, past, K.dot_right, Functor.map_comp]

lemma map_dot_map_back :
    (A.G (pos i)).map ((B.dot l).app ((A.G (pos j)).obj M)) ≫ (A.G (pos i)).map (K.back j l M) =
      (A.G (pos i)).map (K.back j l M) ≫ (A.G (pos i)).map ((A.G (pos j)).map ((B.dot l).app M)) :=
  by rw [← Functor.map_comp, K.map_dot_back, Functor.map_comp]

variable (Q) in
/-- The factor of the outer two of three strands. -/
def gaugeOuter : (A.G (pos i)).obj ((A.G (pos j)).obj ((B.G (pos l)).obj M)) ⟶
    (A.G (pos i)).obj ((A.G (pos j)).obj ((B.G (pos l)).obj M)) :=
  (A.G (pos i)).map (K.past j l M) ≫ gaugeApp Q hiso i l ((A.G (pos j)).obj M) ≫
    (A.G (pos i)).map (K.back j l M)

@[reassoc]
lemma gauge_map_back :
    gaugeApp Q hiso i l ((A.G (pos j)).obj M) ≫ (A.G (pos i)).map (K.back j l M) =
      (A.G (pos i)).map (K.back j l M) ≫ K.gaugeOuter Q hiso i j l M := by
  rw [gaugeOuter, ← Functor.map_comp_assoc]
  simp

@[reassoc]
lemma map_past_gauge :
    (A.G (pos i)).map (K.past j l M) ≫ gaugeApp Q hiso i l ((A.G (pos j)).obj M) =
      K.gaugeOuter Q hiso i j l M ≫ (A.G (pos i)).map (K.past j l M) := by
  rw [gaugeOuter, Category.assoc, Category.assoc, ← Functor.map_comp]
  simp

/-- The factors of the outer and the inner pair commute. -/
lemma gaugeOuter_comm :
    K.gaugeOuter Q hiso i j l M ≫ (A.G (pos i)).map (gaugeApp Q hiso j l M) =
      (A.G (pos i)).map (gaugeApp Q hiso j l M) ≫ K.gaugeOuter Q hiso i j l M := by
  set R : (A.G (pos i)).obj ((B.G (pos l)).obj ((A.G (pos j)).obj M)) ⟶
      (A.G (pos i)).obj ((B.G (pos l)).obj ((A.G (pos j)).obj M)) :=
    (A.G (pos i)).map (K.back j l M ≫ gaugeApp Q hiso j l M ≫ K.past j l M)
  have h : gaugeApp Q hiso i l ((A.G (pos j)).obj M) ≫ R =
      R ≫ gaugeApp Q hiso i l ((A.G (pos j)).obj M) := by
    refine gauge_intertwine hiso (𝟭 D) (𝟭 D) ((A.dot i).naturality _).symm ?_
    show _ ≫ R = R ≫ _
    simp only [R, Functor.id_map, ← Functor.map_comp, Category.assoc]
    refine congrArg _ ?_
    rw [reassoc_of% K.map_dot_back j l M, reassoc_of% map_dot_gauge (Q := Q) hiso j l M, past,
      K.dot_right]
  have hR : (A.G (pos i)).map (K.past j l M) ≫ R ≫ (A.G (pos i)).map (K.back j l M) =
      (A.G (pos i)).map (gaugeApp Q hiso j l M) := by
    simp only [R, ← Functor.map_comp]
    simp
  conv_lhs => rw [← hR]
  conv_rhs => rw [← hR]
  simp only [gaugeOuter, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% h]

variable (hA : A.IsQuiverHecke Q)

include hA

/-- The outer factor becomes the inner one through a crossing of different colours. -/
lemma gaugeOuter_cross (hij : i ≠ j) :
    K.gaugeOuter Q hiso i j l M ≫ A.crossApp i j ((B.G (pos l)).obj M) =
      A.crossApp i j ((B.G (pos l)).obj M) ≫ (A.G (pos j)).map (gaugeApp Q hiso i l M) := by
  have h : gaugeApp Q hiso i l ((A.G (pos j)).obj M) ≫
      ((A.G (pos i)).map (K.back j l M) ≫ A.crossApp i j ((B.G (pos l)).obj M)) =
      ((A.G (pos i)).map (K.back j l M) ≫ A.crossApp i j ((B.G (pos l)).obj M)) ≫
        (A.G (pos j)).map (gaugeApp Q hiso i l M) := by
    refine gauge_intertwine hiso (𝟭 D) (A.G (pos j)) ?_ ?_
    · rw [Functor.id_map, reassoc_of% K.dot_map_back i j l M, hA.dotSlide_left i j hij,
        Category.assoc]
    · rw [Functor.id_map, reassoc_of% K.map_dot_map_back i j l M, crossApp_naturality,
        Category.assoc]
  simp only [gaugeOuter, Category.assoc, h, ← Functor.map_comp_assoc]
  simp

/-- The inner factor becomes the outer one through a crossing of different colours. -/
lemma map_gauge_cross (hij : i ≠ j) :
    (A.G (pos i)).map (gaugeApp Q hiso j l M) ≫ A.crossApp i j ((B.G (pos l)).obj M) =
      A.crossApp i j ((B.G (pos l)).obj M) ≫ K.gaugeOuter Q hiso j i l M := by
  have h : (A.G (pos i)).map (gaugeApp Q hiso j l M) ≫
      (A.crossApp i j ((B.G (pos l)).obj M) ≫ (A.G (pos j)).map (K.past i l M)) =
      (A.crossApp i j ((B.G (pos l)).obj M) ≫ (A.G (pos j)).map (K.past i l M)) ≫
        gaugeApp Q hiso j l ((A.G (pos i)).obj M) := by
    refine gauge_intertwine hiso (A.G (pos i)) (𝟭 D) ?_ ?_
    · rw [Functor.id_map, reassoc_of% hA.dotSlide_right i j hij ((B.G (pos l)).obj M),
        K.dot_map_past, Category.assoc]
    · rw [Functor.id_map, crossApp_naturality_assoc, K.map_dot_map_past, Category.assoc]
  rw [gaugeOuter, reassoc_of% h.symm, ← Functor.map_comp]
  simp

omit hA

/-- For different colours the outer factor is `Q` in the outer dots. -/
lemma gaugeOuter_of_ne (hil : i ≠ l) :
    K.gaugeOuter Q hiso i j l M = (KLR.evalPair (Q i l)
      (End.of ((A.dot i).app ((A.G (pos j)).obj ((B.G (pos l)).obj M))))
      (End.of ((A.G (pos i)).map ((A.G (pos j)).map ((B.dot l).app M)))) : End _) := by
  rw [gaugeOuter, gauge_app_of_ne hiso hil, evalPair₂_eq, evalPair_intertwine (Q i l)
    (P := (A.G (pos i)).map (K.back j l M)) (K.dot_map_back i j l M)
    (K.map_dot_map_back i j l M), ← Functor.map_comp_assoc]
  simp

/-- The inverse of the difference of the outer dots. -/
def outerStay : (A.G (pos i)).obj ((A.G (pos j)).obj ((B.G (pos i)).obj M)) ⟶
    (A.G (pos i)).obj ((A.G (pos j)).obj ((B.G (pos i)).obj M)) :=
  (A.G (pos i)).map (K.past j i M) ≫ stayApp hiso i ((A.G (pos j)).obj M) ≫
    (A.G (pos i)).map (K.back j i M)

lemma dotSubOuter_eq :
    dotSubOuter A A B i j M = (A.G (pos i)).map (K.past j i M) ≫
      dotSub A B i ((A.G (pos j)).obj M) ≫ (A.G (pos i)).map (K.back j i M) := by
  simp only [dotSub, Preadditive.sub_comp, Preadditive.comp_sub, K.dot_map_back,
    K.map_dot_map_back, ← Functor.map_comp_assoc]
  simp

lemma outerStay_dotSubOuter : K.outerStay hiso i j M ≫ dotSubOuter A A B i j M = 𝟙 _ := by
  simp only [outerStay, K.dotSubOuter_eq, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp,
    stayInv_dotSub_assoc, ← Functor.map_comp]
  simp

lemma dotSubOuter_outerStay : dotSubOuter A A B i j M ≫ K.outerStay hiso i j M = 𝟙 _ := by
  simp only [outerStay, K.dotSubOuter_eq, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp,
    dotSub_stayInv_assoc, ← Functor.map_comp]
  simp

/-- For one colour the outer factor is minus the square of that inverse. -/
lemma gaugeOuter_self :
    K.gaugeOuter Q hiso i j i M = -(K.outerStay hiso i j M ≫ K.outerStay hiso i j M) := by
  simp only [gaugeOuter, gauge_app_self, outerStay, Preadditive.neg_comp, Preadditive.comp_neg,
    Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.comp_obj,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The inverse differences of the outer and of the inner pair commute. -/
lemma outerStay_comm :
    K.outerStay hiso i i M ≫ (A.G (pos i)).map (stayApp hiso i M) =
      (A.G (pos i)).map (stayApp hiso i M) ≫ K.outerStay hiso i i M := by
  refine inv_intertwine (P := (A.G (pos i)).map (stayApp hiso i M)) ?_
    (K.outerStay_dotSubOuter hiso i i M) (K.dotSubOuter_outerStay hiso i i M)
  simp only [dotSubOuter, Preadditive.sub_comp, Preadditive.comp_sub]
  refine congrArg₂ (· - ·) ((A.dot i).naturality _).symm ?_
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (stayInv_intertwine hiso (𝟭 D) (𝟭 D)
    (P := (A.G (pos i)).map ((B.dot i).app M)) ((A.dot i).naturality _).symm rfl).symm

include hA

/-- The divided difference by which a crossing of one colour exchanges the two factors, when the
third strand has another colour. -/
lemma gaugeOuter_cross_of_ne (hil : i ≠ l) :
    (K.gaugeOuter Q hiso i i l M ≫ A.crossApp i i ((B.G (pos l)).obj M) -
        A.crossApp i i ((B.G (pos l)).obj M) ≫ (A.G (pos i)).map (gaugeApp Q hiso i l M) =
      (KLR.dividedDiff (Q i l)
        (End.of ((A.dot i).app ((A.G (pos i)).obj ((B.G (pos l)).obj M))))
        (End.of ((A.G (pos i)).map ((A.G (pos i)).map ((B.dot l).app M))))
        (End.of ((A.G (pos i)).map ((A.dot i).app ((B.G (pos l)).obj M)))) : End _)) ∧
    (A.crossApp i i ((B.G (pos l)).obj M) ≫ K.gaugeOuter Q hiso i i l M -
        (A.G (pos i)).map (gaugeApp Q hiso i l M) ≫ A.crossApp i i ((B.G (pos l)).obj M) =
      (KLR.dividedDiff (Q i l)
        (End.of ((A.dot i).app ((A.G (pos i)).obj ((B.G (pos l)).obj M))))
        (End.of ((A.G (pos i)).map ((A.G (pos i)).map ((B.dot l).app M))))
        (End.of ((A.G (pos i)).map ((A.dot i).app ((B.G (pos l)).obj M)))) : End _)) := by
  set M₁ := (B.G (pos l)).obj M
  set u := End.of ((A.dot i).app ((A.G (pos i)).obj M₁))
  set v := End.of ((A.G (pos i)).map ((A.G (pos i)).map ((B.dot l).app M)))
  set w := End.of ((A.G (pos i)).map ((A.dot i).app M₁))
  set t := End.of (A.crossApp i i M₁)
  have hI : (A.G (pos i)).map (gaugeApp Q hiso i l M) = (KLR.evalPair (Q i l) w v : End _) := by
    rw [gauge_app_of_ne hiso hil, evalPair₂_eq, map_evalPair_end]
    rfl
  have huw : Commute u w := (A.dot i).naturality ((A.dot i).app M₁)
  have hv : Commute v t := (crossApp_naturality A i i ((B.dot l).app M)).symm
  rw [K.gaugeOuter_of_ne hiso i i l M hil, hI]
  refine ⟨KLR.mul_evalPair_sub_evalPair_mul _ (hA.nilHecke_left i M₁) huw hv, ?_⟩
  have e := KLR.mul_evalPair_sub_evalPair_mul (Q i l) (u := w) (v := v) (w := u) (t := -t)
    (by
      rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub]
      exact hA.nilHecke_right i M₁) huw.symm hv.neg_right
  rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub] at e
  exact e.trans (KLR.dividedDiff_comm _ huw)

/-- The difference by which a crossing exchanges the two factors, when all colours are equal. -/
lemma gaugeOuter_cross_self :
    (K.gaugeOuter Q hiso i i i M ≫ A.crossApp i i ((B.G (pos i)).obj M) -
        A.crossApp i i ((B.G (pos i)).obj M) ≫ (A.G (pos i)).map (gaugeApp Q hiso i i M) =
      K.outerStay hiso i i M ≫ (A.G (pos i)).map (stayApp hiso i M) ≫
          (A.G (pos i)).map (stayApp hiso i M) +
        K.outerStay hiso i i M ≫ K.outerStay hiso i i M ≫
          (A.G (pos i)).map (stayApp hiso i M)) ∧
    (A.crossApp i i ((B.G (pos i)).obj M) ≫ K.gaugeOuter Q hiso i i i M -
        (A.G (pos i)).map (gaugeApp Q hiso i i M) ≫ A.crossApp i i ((B.G (pos i)).obj M) =
      K.outerStay hiso i i M ≫ (A.G (pos i)).map (stayApp hiso i M) ≫
          (A.G (pos i)).map (stayApp hiso i M) +
        K.outerStay hiso i i M ≫ K.outerStay hiso i i M ≫
          (A.G (pos i)).map (stayApp hiso i M)) := by
  rw [K.gaugeOuter_self, gauge_app_self, Functor.map_neg, Functor.map_comp]
  set t := A.crossApp i i ((B.G (pos i)).obj M)
  set q := K.outerStay hiso i i M
  set p := (A.G (pos i)).map (stayApp hiso i M)
  have hp : p ≫ (A.G (pos i)).map (dotSub A B i M) = 𝟙 _ := by
    rw [← Functor.map_comp, stayInv_dotSub]
    exact (A.G (pos i)).map_id _
  have hp' : (A.G (pos i)).map (dotSub A B i M) ≫ p = 𝟙 _ := by
    rw [← Functor.map_comp, dotSub_stayInv]
    exact (A.G (pos i)).map_id _
  have hqp : q ≫ p = p ≫ q := K.outerStay_comm hiso i M
  have e₁ : t ≫ p = q ≫ p + q ≫ t :=
    sub_eq_iff_eq_add.1 (inv_commutator (hA.commutator_left i M)
      (K.outerStay_dotSubOuter hiso i i M) hp')
  have e₂ : t ≫ q = p ≫ t - p ≫ q := by
    have e := inv_commutator (M := (A.G (pos i)).obj ((A.G (pos i)).obj ((B.G (pos i)).obj M)))
      (t := -t) (b := dotSubOuter A A B i i M) (rb := q)
      (by simpa [Preadditive.comp_neg, Preadditive.neg_comp, add_comm, sub_eq_add_neg] using
        hA.commutator_right (B := B) i M) hp (K.dotSubOuter_outerStay hiso i i M)
    rw [Preadditive.neg_comp, Preadditive.comp_neg, sub_eq_iff_eq_add, neg_eq_iff_eq_neg] at e
    rw [e]
    abel
  constructor <;>
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc, sub_neg_eq_add]
  · rw [reassoc_of% e₁]
    simp only [Preadditive.add_comp, Category.assoc]
    rw [e₁]
    simp only [Preadditive.comp_add]
    abel
  · rw [reassoc_of% e₂, Preadditive.sub_comp, Category.assoc, Category.assoc, e₂]
    simp only [Preadditive.comp_sub, hqp, reassoc_of% hqp]
    abel

/-- The two factors pass through a crossing. -/
lemma gauge_cross :
    K.gaugeOuter Q hiso i j l M ≫ (A.G (pos i)).map (gaugeApp Q hiso j l M) ≫
        A.crossApp i j ((B.G (pos l)).obj M) =
      A.crossApp i j ((B.G (pos l)).obj M) ≫ K.gaugeOuter Q hiso j i l M ≫
        (A.G (pos j)).map (gaugeApp Q hiso i l M) := by
  by_cases hij : i = j
  swap
  · rw [K.map_gauge_cross hiso i j l M hA hij, reassoc_of% K.gaugeOuter_cross hiso i j l M hA hij,
      K.gaugeOuter_comm]
  subst hij
  set O := K.gaugeOuter Q hiso i i l M
  set G := (A.G (pos i)).map (gaugeApp Q hiso i l M)
  set t := A.crossApp i i ((B.G (pos l)).obj M)
  obtain ⟨Δ, e₁, e₂, hΔ⟩ : ∃ Δ, O ≫ t - t ≫ G = Δ ∧ t ≫ O - G ≫ t = Δ ∧ Δ ≫ G = G ≫ Δ := by
    by_cases hil : i = l
    · subst hil
      refine ⟨_, (K.gaugeOuter_cross_self hiso i M hA).1, (K.gaugeOuter_cross_self hiso i M hA).2,
        ?_⟩
      have hqp := K.outerStay_comm hiso i M
      simp only [G, gauge_app_self, Functor.map_neg, Functor.map_comp, Preadditive.comp_neg,
        Preadditive.neg_comp, Preadditive.add_comp, Preadditive.comp_add, Category.assoc, hqp,
        reassoc_of% hqp, neg_add]
    · refine ⟨_, (K.gaugeOuter_cross_of_ne hiso i l M hA hil).1,
        (K.gaugeOuter_cross_of_ne hiso i l M hA hil).2, ?_⟩
      refine dividedDiff_intertwine _ ((A.dot i).naturality _).symm ?_ ?_
      · rw [End.of, ← Functor.map_comp, ← Functor.map_comp, map_dot_gauge]
      · rw [End.of, ← Functor.map_comp, ← Functor.map_comp, dot_gauge]
  rw [sub_eq_iff_eq_add] at e₂
  calc O ≫ G ≫ t = G ≫ (t ≫ G + Δ) := by
        rw [← sub_eq_iff_eq_add'.1 e₁, ← Category.assoc, K.gaugeOuter_comm, Category.assoc]
    _ = (Δ + G ≫ t) ≫ G := by
        rw [Preadditive.comp_add, Preadditive.add_comp, ← hΔ, Category.assoc]
        abel
    _ = _ := by rw [← e₂, Category.assoc]

end Interchange

end Canon.TwoKacMoody.Action

end
