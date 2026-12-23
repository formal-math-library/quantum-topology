import Canon.Lemmas.SatakeTheory.Existence.Eigen.StepProduct
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.ColourProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.PlacedJoins
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.PulledEvaluation
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.PulledSheaves

/-!
# Values of objects over placed steps

Let objects and arrows over operators between placed steps have values: tuples of objects of
symmetric monoidal infinity-categories over spaces with faces, that commute with faces.  The values
of a functor over one step on all spaces are then pullbacks of its values over the whole step.

## Main definitions and results

* `SatakeTheory.PlacedValues`: the values, with `SatakeTheory.PlacedValues.colour` at a step between two
  places.
* `SatakeTheory.PlacedValues.placeIso`: the values of a functor as pullbacks, with
  `SatakeTheory.PlacedValues.placeIso_face` on a face.
-/

noncomputable section

universe w u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators LanglandsStatement
open InfinityCat.SymmetricMonoidalInfinityCategory (IsSymmetricMonoidalFunctor)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.PlacedSteps (toOperad along)

namespace SatakeTheory

section Colours

variable {E : Type u₁} [Category.{v₁} E] {P : E ⥤ FinPtd.{w}} {hP : IsOperatorCategory P}

/-- An isomorphism of pointed sets with one element is the identity. -/
theorem eq_id_of_isIso_one (φ : FinPtd.of.{w} 1 ⟶ FinPtd.of 1) [IsIso φ] : φ = 𝟙 _ := by
  refine funext fun (i : Fin 1) => ?_
  have h : (φ i).bind (inv φ) = some i := congrFun (IsIso.hom_inv_id φ) i
  obtain ⟨j, hj, -⟩ := Option.bind_eq_some_iff.1 h
  exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) j i))

/-- Isomorphisms between objects over one point lie over the identity. -/
theorem isHomLift_id_of_isIso {x y : Colours hP} (f : x.1 ⟶ y.1) [IsIso f] :
    P.IsHomLift (𝟙 (FinPtd.of 1)) f :=
  IsHomLift.of_fac' P _ _ x.2 y.2 (by
    rw [← eq_id_of_isIso_one (eqToHom x.2.symm ≫ P.map f ≫ eqToHom y.2)]
    simp)

/-- Isomorphisms between colours. -/
def colourIso {x y : Colours hP} (f : x.1 ≅ y.1) : x ≅ y where
  hom := ⟨f.hom, isHomLift_id_of_isIso f.hom⟩
  inv := ⟨f.inv, isHomLift_id_of_isIso f.inv⟩
  hom_inv_id := Subtype.ext f.hom_inv_id
  inv_hom_id := Subtype.ext f.inv_hom_id

/-- Three commutative squares. -/
theorem comp_three_squares {C : Type u₁} [Category.{v₁} C] {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : C}
    {f₀ : X₀ ⟶ Y₀} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f₃ : X₃ ⟶ Y₃} {u₀ : X₀ ⟶ X₁} {u₁ : X₁ ⟶ X₂}
    {u₂ : X₂ ⟶ X₃} {v₀ : Y₀ ⟶ Y₁} {v₁ : Y₁ ⟶ Y₂} {v₂ : Y₂ ⟶ Y₃} (h₀ : f₀ ≫ v₀ = u₀ ≫ f₁)
    (h₁ : f₁ ≫ v₁ = u₁ ≫ f₂) (h₂ : f₂ ≫ v₂ = u₂ ≫ f₃) :
    f₀ ≫ v₀ ≫ v₁ ≫ v₂ = (u₀ ≫ u₁ ≫ u₂) ≫ f₃ := by
  rw [reassoc_of% h₀, reassoc_of% h₁, h₂, Category.assoc, Category.assoc]

/-- Five maps. -/
theorem comp_five_maps {C : Type u₁} [Category.{v₁} C] {X₀ X₁ X₂ X₃ X₄ X₅ Y Z : C} {i : X₂ ⟶ X₃}
    {k : X₃ ⟶ X₄} {j : X₄ ⟶ X₅} {k' : X₂ ⟶ Y} {i' : Y ⟶ X₄} (h₁ : k' ≫ i' = i ≫ k) {l : Y ⟶ Z}
    {j' : Z ⟶ X₅} (h₂ : l ≫ j' = i' ≫ j) (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) :
    (a ≫ b ≫ i) ≫ k ≫ j = a ≫ (b ≫ k' ≫ l) ≫ j' := by
  simp only [Category.assoc, h₂, reassoc_of% h₁]

/-- Identifications of colours. -/
theorem eqToHom_colour_val {x y : Colours hP} (p : x = y) :
    (eqToHom p).1 = eqToHom (congrArg Subtype.val p) := by
  subst p
  rfl

end Colours

section Steps

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {𝒟 : Type u₃}
  [Category.{v₃} 𝒟] {G : 𝒟 ⥤ 𝒳}
  (hG : ∀ {M N : 𝒟} (f : M ⟶ N), P.IsHomLift (𝟙 (steps 1)) (G.map f)) {n : ℕ}

include hG in
theorem obj_eq_steps (M : 𝒟) : P.obj (G.obj M) = steps 1 :=
  have := hG (𝟙 M)
  IsHomLift.domain_eq P (𝟙 (steps 1)) (G.map (𝟙 M))

/-- The objects of a functor over one step at a step between two places. -/
def placedStep (e : Fin 2 ↪o Fin (n + 1)) : 𝒟 ⥤ Placed (toOperad.{w} n) P where
  obj M := ⟨⟨1, e⟩, G.obj M, obj_eq_steps hG M⟩
  map f := ⟨𝟙 _, G.map f, hG f⟩
  map_id M := Placed.Hom.ext rfl (G.map_id M)
  map_comp f g := Placed.Hom.ext (Category.comp_id _).symm (G.map_comp f g)

end Steps

/-- Objects over operators between places among some of the places. -/
@[reducible] def alongPlaces {𝒳 : Type u₂} [Category.{v₂} 𝒳] (P : 𝒳 ⥤ FactorisationOperad.{w})
    {n m : ℕ} (c : Fin (m + 1) ↪o Fin (n + 1)) :
    Placed (toOperad.{w} m) P ⥤ Placed (toOperad.{w} n) P :=
  Placed.along (along c) (toOperad n) P

/-- The homotopy category of the tuples of a symmetric monoidal infinity-category. -/
@[reducible] def TupleHo (C : SymmetricMonoidalInfinityCategory.{w}) : Type w :=
  ((SSet.truncation 2).obj C.total).HomotopyCategory

variable {ℬ : Type u₁} [Category.{v₁} ℬ] {T : ℬ → SymmetricMonoidalInfinityCategory.{w}}
  {F : ∀ {X Y : ℬ}, (X ⟶ Y) → ((T Y).total ⟶ (T X).total)}
  (hF : ∀ {X Y : ℬ} (f : X ⟶ Y), IsSymmetricMonoidalFunctor (T Y) (T X) (F f))
  {Q : ℕ → ℬ} (face : ∀ {n m : ℕ}, (Fin (m + 2) ↪o Fin (n + 2)) → (Q n ⟶ Q m))
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] (P : 𝒳 ⥤ FactorisationOperad.{w})

/-- Functors from the objects and arrows over operators between placed steps to tuples of sheaves on
spaces with faces, that commute with faces. -/
structure PlacedValues where
  /-- The functors. -/
  functor (n : ℕ) : Placed (toOperad.{w} (n + 1)) P ⥤ TupleHo (T (Q n))
  isHomLift {n : ℕ} {x y : Placed (toOperad.{w} (n + 1)) P} (f : x ⟶ y) :
    (homotopyIndex (T (Q n)).proj).IsHomLift
      (FactorisationOperad.toFinPtd.map ((toOperad (n + 1)).map f.place)) ((functor n).map f)
  isUniversalArrow {n : ℕ} {x y : Placed (toOperad.{w} (n + 1)) P} {f : x ⟶ y}
    (hf : P.IsStronglyCocartesian ((toOperad (n + 1)).map f.place) f.hom)
    (hone : ∀ b, ∃! a, InfinityCat.positionMap FactorisationOperad.toFinPtd
      ((toOperad (n + 1)).map f.place) a =
      some b) : IsUniversalArrow (homotopyIndex (T (Q n)).proj) ((functor n).map f)
  /-- They commute with faces. -/
  restrict {n m : ℕ} (c : Fin (m + 2) ↪o Fin (n + 2)) :
    alongPlaces P c ⋙ functor n ≅ functor m ⋙ (ofSymMon (hF (face c))).functor
  restrict_comp {n m l : ℕ} (c : Fin (m + 2) ↪o Fin (n + 2)) (d : Fin (l + 2) ↪o Fin (m + 2))
    (x : Placed (toOperad.{w} (l + 1)) P) : ∃ p, (restrict (d.trans c)).hom.app x =
      (restrict c).hom.app ((alongPlaces P d).obj x) ≫
        (ofSymMon (hF (face c))).functor.map ((restrict d).hom.app x) ≫ eqToHom p

namespace PlacedValues

variable {hF face P} (E : PlacedValues hF face P) {n m l : ℕ}

theorem index_obj (x : Placed (toOperad.{w} (n + 1)) P) :
    (homotopyIndex (T (Q n)).proj).obj ((E.functor n).obj x) =
      FactorisationOperad.toFinPtd.obj ((toOperad (n + 1)).obj x.place) := by
  have := E.isHomLift (𝟙 x)
  exact IsHomLift.domain_eq (homotopyIndex (T (Q n)).proj)
    (FactorisationOperad.toFinPtd.map ((toOperad (n + 1)).map (𝟙 x : x ⟶ x).place))
    ((E.functor n).map (𝟙 x))

/-- The value of an object over one step at a step between two places. -/
def colour (e : Fin 2 ↪o Fin (n + 2)) {x : 𝒳} (hx : P.obj x = steps 1) :
    Colours (isOperatorCategory_homotopyIndex (T (Q n))) :=
  ⟨(E.functor n).obj ⟨⟨1, e⟩, x, hx⟩, E.index_obj _⟩

/-- The value of an arrow over one step. -/
def colourHom (e : Fin 2 ↪o Fin (n + 2)) {x y : 𝒳} (hx : P.obj x = steps 1) (hy : P.obj y = steps 1)
    (f : x ⟶ y) (hf : P.IsHomLift (𝟙 (steps 1)) f) : E.colour e hx ⟶ E.colour e hy :=
  ⟨(E.functor n).map ⟨𝟙 _, f, hf⟩, E.isHomLift (n := n) (x := ⟨⟨1, e⟩, x, hx⟩)
    (y := ⟨⟨1, e⟩, y, hy⟩) ⟨𝟙 _, f, hf⟩⟩

theorem colourHom_id (e : Fin 2 ↪o Fin (n + 2)) {x : 𝒳} (hx : P.obj x = steps 1)
    (h : P.IsHomLift (𝟙 (steps 1)) (𝟙 x)) : E.colourHom e hx hx (𝟙 x) h = 𝟙 _ :=
  Subtype.ext ((E.functor n).map_id _)

/-- Values on a face. -/
def colourFace (c : Fin (m + 2) ↪o Fin (n + 2)) (e : Fin 2 ↪o Fin (m + 2)) {x : 𝒳}
    (hx : P.obj x = steps 1) :
    E.colour (e.trans c) hx ≅ (colourMap (hF (face c))).obj (E.colour e hx) :=
  colourIso ((E.restrict c).app ⟨⟨1, e⟩, x, hx⟩)

/-- Values on a face are natural. -/
theorem colourHom_comp_colourFace (c : Fin (m + 2) ↪o Fin (n + 2)) (e : Fin 2 ↪o Fin (m + 2))
    {x y : 𝒳} (hx : P.obj x = steps 1) (hy : P.obj y = steps 1) (f : x ⟶ y)
    (hf : P.IsHomLift (𝟙 (steps 1)) f) :
    E.colourHom (e.trans c) hx hy f hf ≫ (E.colourFace c e hy).hom =
      (E.colourFace c e hx).hom ≫ (colourMap (hF (face c))).map (E.colourHom e hx hy f hf) :=
  Subtype.ext ((E.restrict c).hom.naturality (X := ⟨⟨1, e⟩, x, hx⟩) (Y := ⟨⟨1, e⟩, y, hy⟩)
    ⟨𝟙 _, f, hf⟩)

/-- Values on a face of a face. -/
theorem colourFace_trans (hF' : ∀ {X Y Z : ℬ} (f : X ⟶ Y) (g : Y ⟶ Z), F (f ≫ g) = F g ≫ F f)
    (hface : ∀ {n m l : ℕ} (c : Fin (m + 2) ↪o Fin (n + 2)) (d : Fin (l + 2) ↪o Fin (m + 2)),
      face c ≫ face d = face (d.trans c)) (c : Fin (m + 2) ↪o Fin (n + 2))
    (d : Fin (l + 2) ↪o Fin (m + 2)) (e : Fin 2 ↪o Fin (l + 2)) {x : 𝒳} (hx : P.obj x = steps 1) :
    (E.colourFace (d.trans c) e hx).hom = (E.colourFace c (e.trans d) hx).hom ≫
      (colourMap (hF (face c))).map (E.colourFace d e hx).hom ≫
        ((PullbackComp.ofStrict T F hF hF').iso (hface c d) (E.colour e hx)).hom := by
  obtain ⟨p, hp⟩ := E.restrict_comp c d ⟨⟨1, e⟩, x, hx⟩
  obtain ⟨p', hp'⟩ := exists_colourMapComp_app (hF (face d)) (hF (face c)) (hF (face (d.trans c)))
    ((hF' (face c) (face d)).symm.trans (congrArg F (hface c d))) (E.colour e hx)
  refine Subtype.ext (hp.trans ?_)
  refine congrArg (fun f => _ ≫ _ ≫ f) ?_
  exact ((congrArg Subtype.val hp').trans (eqToHom_colour_val p')).symm

section Crystals

variable (hF' : ∀ {X Y Z : ℬ} (f : X ⟶ Y) (g : Y ⟶ Z), F (f ≫ g) = F g ≫ F f)
  (hface : ∀ {n m l : ℕ} (c : Fin (m + 2) ↪o Fin (n + 2)) (d : Fin (l + 2) ↪o Fin (m + 2)),
    face c ≫ face d = face (d.trans c))
  {𝒟 : Type u₃} [Category.{v₃} 𝒟] {G : 𝒟 ⥤ 𝒳} (hG : ∀ {M N : 𝒟} (f : M ⟶ N),
    P.IsHomLift (𝟙 (steps 1)) (G.map f)) {L : ℬ} (q : Q 0 ⟶ L)
  {A : 𝒟 ⥤ Colours (isOperatorCategory_homotopyIndex (T L))}

/-- The values of a functor over one step at a step between two places. -/
def colours (e : Fin 2 ↪o Fin (n + 2)) :
    𝒟 ⥤ Colours (isOperatorCategory_homotopyIndex (T (Q n))) where
  obj M := E.colour e (obj_eq_steps hG M)
  map f := E.colourHom e _ _ (G.map f) (hG f)
  map_id M := Subtype.ext ((placedStep hG e ⋙ E.functor n).map_id M)
  map_comp f g := Subtype.ext ((placedStep hG e ⋙ E.functor n).map_comp f g)

variable (κ₀ : E.colours hG (OrderIso.refl (Fin 2)).toOrderEmbedding ≅ A ⋙ colourMap (hF q))

/-- **The values as pullbacks.** -/
def placeIso (e : Fin 2 ↪o Fin (n + 2)) (M : 𝒟) : (E.colours hG e).obj M ≅
    (colourMap (hF (face (m := 0) e ≫ q))).obj (A.obj M) :=
  E.colourFace (m := 0) e (OrderIso.refl (Fin 2)).toOrderEmbedding (obj_eq_steps hG M) ≪≫
    (colourMap (hF (face (m := 0) e))).mapIso (κ₀.app M) ≪≫
      (PullbackComp.ofStrict T F hF hF').iso rfl (A.obj M)

/-- They are natural. -/
theorem placeIso_naturality (e : Fin 2 ↪o Fin (n + 2)) {M N : 𝒟} (f : M ⟶ N) :
    (E.colours hG e).map f ≫ (E.placeIso hF' hG q κ₀ e N).hom = (E.placeIso hF' hG q κ₀ e M).hom ≫
      (colourMap (hF (face (m := 0) e ≫ q))).map (A.map f) :=
  comp_three_squares (E.colourHom_comp_colourFace (m := 0) e
    (OrderIso.refl (Fin 2)).toOrderEmbedding (obj_eq_steps hG M) (obj_eq_steps hG N) (G.map f)
      (hG f))
    (((colourMap (hF (face (m := 0) e))).map_comp _ _).symm.trans
      ((congrArg (colourMap (hF (face (m := 0) e))).map (κ₀.hom.naturality f)).trans
        ((colourMap (hF (face (m := 0) e))).map_comp _ _)))
    ((PullbackComp.ofStrict T F hF hF').naturality (f := face (m := 0) e) (g := q) rfl (A.map f))

include hface in
/-- **Values on a face** are pullbacks of values. -/
theorem placeIso_face (c : Fin (m + 2) ↪o Fin (n + 2)) (e : Fin 2 ↪o Fin (m + 2)) (M : 𝒟) :
    (E.placeIso hF' hG q κ₀ (e.trans c) M).hom = (E.colourFace c e (obj_eq_steps hG M)).hom ≫
      (colourMap (hF (face c))).map (E.placeIso hF' hG q κ₀ e M).hom ≫
        ((PullbackComp.ofStrict T F hF hF').iso (by
          rw [← Category.assoc, hface (l := 0)]) (A.obj M)).hom := by
  let κ := PullbackComp.ofStrict T F hF hF'
  have key := E.colourFace_trans hF' hface (l := 0) c e (OrderIso.refl (Fin 2)).toOrderEmbedding
    (obj_eq_steps hG M)
  have h := comp_five_maps (κ.naturality (hface (l := 0) c e) (κ₀.hom.app M))
    (κ.iso_iso (f := face (m := 0) e) (g := q) rfl
      (by rw [← Category.assoc, hface (l := 0)]) (hface (l := 0) c e) rfl (A.obj M))
    (E.colourFace c e (obj_eq_steps hG M)).hom ((colourMap (hF (face c))).map
      (E.colourFace (m := 0) e (OrderIso.refl (Fin 2)).toOrderEmbedding (obj_eq_steps hG M)).hom)
  refine (congrArg (· ≫ _) key).trans (h.trans ?_)
  exact congrArg (fun f => _ ≫ f ≫ _) (((colourMap (hF (face c))).map_comp _ _).trans
    (congrArg (_ ≫ ·) ((colourMap (hF (face c))).map_comp _ _))).symm

end Crystals

end PlacedValues

end SatakeTheory

end
