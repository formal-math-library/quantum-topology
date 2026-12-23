import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Map
import Canon.Lemmas.StatementNotions.Supercohomology.KappaPassage

/-!
# Morphisms that keep a passage

A morphism of linear Gray categories over a braided category keeps the passages of endomorphisms of
order two if it sends them to each other, up to the comparison of the lines.

## Main definitions

* `StatementNotions.KappaPassage.IsMap`: the morphism keeps the passages.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)
open FurtherProofs.MultifusionClassification (word_fn_left word_fn_right)
open UniversalMonoid (word)

variable {ι : Type}

section Scalars

variable {B C : LinearTwoCat.{0, u} ℂ} {a b : B} {f g h : a ⟶ b}

theorem mapFun_smul_cell {G : B → C} (Φ : LinearTwoFun B C G) (r : ℂ) (η : f ⟶ g) :
    mapFun Φ (cell (r • η)) = cell (r • (Φ.map a b).map η) := by
  have := (Φ.linear a b).1
  have := (Φ.linear a b).2
  rw [mapFun_cell, Functor.map_smul]

theorem cell_smul_of_mul {η : f ⟶ h} {η₁ : f ⟶ g} {η₂ : g ⟶ h} (e : cell η = cell η₁ * cell η₂)
    (r r' : ℂ) : cell ((r * r') • η) = cell (r • η₁) * cell (r' • η₂) := by
  rw [← cell_comp] at e
  rw [cell_injective e, ← cell_comp, Linear.smul_comp, Linear.comp_smul, smul_smul]

end Scalars

section Involutions

variable {D D' : LinearGrayCat.{0, u} ℂ ι} {K : Involutions D} {K' : Involutions D'} {Φ : D ⟶ D'}
  (h : ∀ i, Φ.obj i i (K.kappa i) = K'.kappa i) {i j : ι} {x y : D.hom i j} (f : x ⟶ y)

include h

theorem Involutions.obj_tensor_kappa (x : D.hom i j) :
    Φ.obj i j (D.tensor (K.kappa i) x) = D'.tensor (K'.kappa i) (Φ.obj i j x) := by
  rw [Φ.obj_tensor, h]

theorem Involutions.word_map_before : word (((Φ.fn i j).map _ _).obj (K.before f)) =
    word (K'.before (((Φ.fn i j).map x y).obj f)) :=
  (word_fn_left Φ _ f).trans (word_left_congr (h i) _)

theorem Involutions.word_map_after : word (((Φ.fn i j).map _ _).obj (K.after f)) =
    word (K'.after (((Φ.fn i j).map x y).obj f)) :=
  (word_map_rename _ _ _ _).trans ((word_fn_right Φ _ f).trans ((word_right_congr (h j) _).trans
    (K'.word_after _).symm))

end Involutions

namespace KappaPassage

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] {X Y Z : CentralCat.{0, u} ℂ ι E} {F : FermionLines E} {w : ℂ}

/-- The comparison of the image of the line at an object with the line at its image. -/
def lineMap (Φ : X ⟶ Y) (F : FermionLines E) {i j : ι} (x : X.toGrayCat.hom i j) (s : ZMod 2) :
    ((Φ.functor.fn i j).map x x).obj (lineAt X F x s) ≅ lineAt Y F (Φ.functor.obj i j x) s :=
  eqToIso (Functor.congr_obj (Φ.functor.actLeft_comp_fn x) _) ≪≫
    (Y.toGrayCat.actLeft (Φ.functor.obj i j x)).mapIso (compatIso Φ j (F.line s))

theorem cell_lineMap (Φ : X ⟶ Y) {i j : ι} (x : X.toGrayCat.hom i j) (s : ZMod 2) :
    cell (lineMap Φ F x s).hom = Cells.tensorLeft Y.toGrayCat (Φ.functor.obj i j x)
      (cell (compatIso Φ j (F.line s)).hom) := by
  refine (cell_comp _ _).trans ((congrArg₂ (· * ·) (cell_eqToHom
    (Functor.congr_obj (Φ.functor.actLeft_comp_fn x) _)) ?_).trans (one_mul _))
  exact cell_actLeft _ _ _

theorem lineMap_id {i j : ι} (x : X.toGrayCat.hom i j) (s : ZMod 2) :
    cell (lineMap (𝟙 X) F x s).hom = 1 := by
  rw [cell_lineMap, cell_compatIso_id, map_one]

theorem lineMap_comp (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) {i j : ι} (x : X.toGrayCat.hom i j) (s : ZMod 2) :
    cell (lineMap (Φ ≫ Ψ) F x s).hom = mapFun (Ψ.functor.fn i j) (cell (lineMap Φ F x s).hom) *
      cell (lineMap Ψ F (Φ.functor.obj i j x) s).hom := by
  rw [cell_lineMap, cell_compatIso_comp, map_mul, cell_lineMap, cell_lineMap, mapFun_tensorLeft]
  rfl

theorem lineMap_smul_comp (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) {i j : ι} (x : X.toGrayCat.hom i j)
    (s : ZMod 2) (r r' : ℂ) : cell ((r * r') • (lineMap (Φ ≫ Ψ) F x s).hom) =
      mapFun (Ψ.functor.fn i j) (cell (r • (lineMap Φ F x s).hom)) *
        cell (r' • (lineMap Ψ F (Φ.functor.obj i j x) s).hom) := by
  rw [mapFun_smul_cell]
  exact cell_smul_of_mul ((lineMap_comp Φ Ψ x s).trans (congrArg (· * _) (mapFun_cell _ _))) r r'

theorem left_lineMap_congr (Ψ : X ⟶ Y) {i j : ι} {x y x' y' : X.toGrayCat.hom i j} {p : x ⟶ y}
    {p' : x' ⟶ y'} (hx : x = x') (hy : y = y') (h : word p = word p') (s : ZMod 2) (r : ℂ) :
    left (((Ψ.functor.fn i j).map x y).obj p) (cell (r • (lineMap Ψ F y s).hom)) =
      left (((Ψ.functor.fn i j).map x' y').obj p') (cell (r • (lineMap Ψ F y' s).hom)) := by
  subst hx hy
  rw [UniversalMonoid.word_injective h]

/-- A morphism keeps the passages, up to signs and changes of the degrees given by a cochain `q` of
the vertices. -/
structure IsMap (q : ι → ZMod 2) (P : KappaPassage X F w) (Q : KappaPassage Y F w) (Φ : X ⟶ Y) :
    Prop where
  kappa (i : ι) : Φ.functor.obj i i (P.kappa i) = Q.kappa i
  degree {i j : ι} (x : X.toGrayCat.hom i j) :
    Q.degree (Φ.functor.obj i j x) = P.degree x + (q i + q j)
  pass {i j : ι} {x y : X.toGrayCat.hom i j} (f : x ⟶ y) :
    cell (Q.pass (((Φ.functor.fn i j).map x y).obj f)) =
      mapFun (Φ.functor.fn i j) (cell (P.pass f)) *
        left (((Φ.functor.fn i j).map _ _).obj (P.before f))
          (cell (sign ((P.degree x + P.degree y) * q j) •
            (lineMap Φ F (X.toGrayCat.tensor (P.kappa i) y) (P.degree x + P.degree y)).hom))

variable {κ : Type} (t : κ → ι)

/-- The restriction of endomorphisms of order two along a map of vertices. -/
def _root_.StatementNotions.Involutions.reindex {D : LinearGrayCat.{0, u} ℂ ι} (K : Involutions D) :
    Involutions (D.reindex t) where
  kappa i := K.kappa (t i)
  mul_self i := K.mul_self (t i)
  comm x := K.comm x

/-- The restriction of a passage along a map of vertices. -/
def reindex (P : KappaPassage X F w) : KappaPassage (X.reindex t) F w where
  toInvolutions := P.toInvolutions.reindex t
  half_kappa i s := P.half_kappa (t i) s
  degree x := P.degree x
  degree_kappa i := P.degree_kappa (t i)
  degree_tensor x y := P.degree_tensor x y
  pass f := P.pass f
  pass_natural θ := P.pass_natural θ
  pass_comp f g := P.pass_comp f g
  pass_central i e := P.pass_central (t i) e
  pass_left a _ _ f := P.pass_left a f
  pass_right f a := P.pass_right f a
  pass_twice f := P.pass_twice f

namespace IsMap

variable {P : KappaPassage X F w} {Q : KappaPassage Y F w} {R : KappaPassage Z F w}
  {q q' : ι → ZMod 2}

theorem degree_add {Φ : X ⟶ Y} (h : IsMap q P Q Φ) {i j : ι} (x y : X.toGrayCat.hom i j) :
    Q.degree (Φ.functor.obj i j x) + Q.degree (Φ.functor.obj i j y) = P.degree x + P.degree y := by
  rw [h.degree, h.degree, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]

theorem id (P : KappaPassage X F w) : IsMap 0 P P (𝟙 X) where
  kappa _ := rfl
  degree x := by
    rw [Pi.zero_apply, Pi.zero_apply, add_zero, add_zero]
    rfl
  pass f := by
    rw [Pi.zero_apply, mul_zero, EmergentFermions.sign_zero, one_smul, lineMap_id, map_one, mul_one]
    exact (mapFun_cell ((𝟙 X : X ⟶ X).functor.fn _ _) (P.pass f)).symm

theorem comp {Φ : X ⟶ Y} {Ψ : Y ⟶ Z} (h : IsMap q P Q Φ) (h' : IsMap q' Q R Ψ) :
    IsMap (q + q') P R (Φ ≫ Ψ) where
  kappa i := (congrArg (Ψ.functor.obj i i) (h.kappa i)).trans (h'.kappa i)
  degree x := by
    refine (h'.degree _).trans ?_
    rw [h.degree, add_assoc, Pi.add_apply, Pi.add_apply, add_add_add_comm (q _)]
  pass f := by
    refine (h'.pass (((Φ.functor.fn _ _).map _ _).obj f)).trans ?_
    rw [h.pass f, Pi.add_apply, mul_add, EmergentFermions.sign_add, lineMap_smul_comp, map_mul,
      map_mul, mapFun_left, h.degree_add, mul_assoc]
    exact congrArg (fun z => _ * (_ * z)) (left_lineMap_congr Ψ
      (Involutions.obj_tensor_kappa h.kappa _).symm (Involutions.obj_tensor_kappa h.kappa _).symm
      (Involutions.word_map_before h.kappa f).symm _ _)

/-- The inverse of a morphism that keeps the passages keeps them as well. -/
theorem inv {Φ : X ⟶ Y} {Ψ : Y ⟶ X} (h : IsMap q P Q Φ) (e : Φ ≫ Ψ = 𝟙 X) (e' : Ψ ≫ Φ = 𝟙 Y) :
    IsMap q Q P Ψ where
  kappa i := (congrArg (Ψ.functor.obj i i) (h.kappa i)).symm.trans
    (congrArg (fun Θ : X ⟶ X => Θ.functor.obj i i (P.kappa i)) e)
  degree {i j} x := by
    have hx : Q.degree x = P.degree (Ψ.functor.obj i j x) + (q i + q j) :=
      (congrArg (fun Θ : Y ⟶ Y => Q.degree (Θ.functor.obj i j x)) e').symm.trans (h.degree _)
    rw [hx, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  pass {i j x y} f := by
    let g := ((Ψ.functor.fn i j).map x y).obj f
    have h₁ : mapFun (Ψ.functor.fn i j) (cell (Q.pass f)) = _ :=
      congrArg (mapFun (Ψ.functor.fn i j)) ((congrArg (fun Θ : Y ⟶ Y =>
        cell (Q.pass (((Θ.functor.fn i j).map x y).obj f))) e').symm.trans (h.pass g))
    have h₂ : mapFun (Ψ.functor.fn i j) (mapFun (Φ.functor.fn i j) (cell (P.pass g))) =
        cell (P.pass g) :=
      congrArg (fun Θ : X ⟶ X => cell (((Θ.functor.fn i j).map _ _).map (P.pass g))) e
    have hx (z : Y.toGrayCat.hom i j) : Φ.functor.obj i j (X.toGrayCat.tensor (P.kappa i)
        (Ψ.functor.obj i j z)) = Y.toGrayCat.tensor (Q.kappa i) z :=
      (Involutions.obj_tensor_kappa h.kappa _).trans
        (congrArg (fun Θ : Y ⟶ Y => Y.toGrayCat.tensor (Q.kappa i) (Θ.functor.obj i j z)) e')
    have h₃ := left_lineMap_congr (F := F) Ψ (hx x) (hx y)
      ((Involutions.word_map_before h.kappa g).trans (congrArg (fun Θ : Y ⟶ Y =>
        word (Q.before (((Θ.functor.fn i j).map x y).obj f))) e'))
    have h₄ (z : X.toGrayCat.hom i j) (s : ZMod 2) {r : ℂ} (hr : r * r = 1) :
        mapFun (Ψ.functor.fn i j) (cell (r • (lineMap Φ F z s).hom)) *
          cell (r • (lineMap Ψ F (Φ.functor.obj i j z) s).hom) = 1 := by
      rw [← lineMap_smul_comp, hr, one_smul]
      exact (congrArg (fun Θ : X ⟶ X => cell (lineMap Θ F z s).hom) e).trans (lineMap_id z s)
    have hd : Q.degree x + Q.degree y = P.degree (Ψ.functor.obj i j x) +
        P.degree (Ψ.functor.obj i j y) := (congrArg (fun Θ : Y ⟶ Y =>
      Q.degree (Θ.functor.obj i j x) + Q.degree (Θ.functor.obj i j y)) e').symm.trans
        (h.degree_add _ _)
    rw [h₁, map_mul, h₂, mapFun_left, mul_assoc, hd]
    refine (mul_one _).symm.trans (congrArg (_ * ·) (((map_one _).symm.trans
      ((congrArg (left _) (h₄ _ _ ?_)).symm.trans (map_mul _ _ _))).trans
        (congrArg (_ * ·) (h₃ _ _))))
    rw [← EmergentFermions.sign_add, CharTwo.add_self_eq_zero, EmergentFermions.sign_zero]

theorem reindex {Φ : X ⟶ Y} (h : IsMap q P Q Φ) :
    IsMap (q ∘ t) (P.reindex t) (Q.reindex t) (CentralCat.reindexHom t Φ) where
  kappa i := h.kappa (t i)
  degree x := h.degree x
  pass f := h.pass f

end IsMap

end KappaPassage

end StatementNotions
