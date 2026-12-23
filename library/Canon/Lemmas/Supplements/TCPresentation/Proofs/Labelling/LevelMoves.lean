/-
The images of the points of level diagrams under morphisms.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelPoints
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.TransComposites

/-!
# Images of the points of level diagrams

A morphism of level diagrams takes the points of the restrictions of one diagram to those of the
other.  This is a transformation of the diagrams of the categories of points, and on the spines of
points it is the transformation of diagrams of families of categories that the morphism gives.

## Main definitions

* `Supplements.levelMove`: the transformation, as a functor of the morphism.
* `Supplements.levelMoveIso`: its comparison with that of the families of categories.
-/

universe w u

noncomputable section

open CategoryTheory Simplicial SSet Canon
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Points

namespace Supplements

section Squares

variable {C : Type*} [Category C]

/-- Squares that are glued from triangles are composed if the triangles are. -/
theorem square_comp {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : C} {t : x₀ ⟶ x₁} {c₁ : x₁ ⟶ x₂} (c₂ : x₃ ≅ x₂)
    {d₁ : x₀ ⟶ x₄} (d₂ : x₅ ≅ x₄) {d : x₄ ⟶ x₂} {e₁ : x₅ ⟶ x₆} (e₂ : x₇ ≅ x₆) {e : x₆ ⟶ x₂}
    {s : x₇ ⟶ x₃} (h₁ : d₁ ≫ d = t ≫ c₁) (h₂ : d₂.hom ≫ d = e₁ ≫ e)
    (h₃ : s ≫ c₂.hom = e₂.hom ≫ e) : t ≫ c₁ ≫ c₂.inv = (d₁ ≫ d₂.inv) ≫ (e₁ ≫ e₂.inv) ≫ s := by
  rw [← cancel_mono c₂.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h₃, e₂.inv_hom_id_assoc, ← h₂, d₂.inv_hom_id_assoc, h₁]

/-- Squares that are glued from triangles are natural if the triangles are. -/
theorem square_natural {x₀ x₁ x₂ x₃ x₄ x₅ : C} {c : x₀ ⟶ x₁} (d : x₂ ≅ x₁) {c' : x₃ ⟶ x₄}
    (d' : x₅ ≅ x₄) {t : x₀ ⟶ x₃} {i : x₃ ⟶ x₃} {i' : x₂ ⟶ x₂} {s : x₂ ⟶ x₅} {h : x₁ ⟶ x₄}
    (hi : i = 𝟙 x₃) (hi' : i' = 𝟙 x₂) (h₁ : (t ≫ i) ≫ c' = c ≫ h)
    (h₂ : (i' ≫ s) ≫ d'.hom = d.hom ≫ h) : t ≫ c' ≫ d'.inv = (c ≫ d.inv) ≫ s := by
  subst hi hi'
  rw [Category.comp_id] at h₁
  rw [Category.id_comp] at h₂
  rw [← cancel_mono d'.hom]
  simp [h₁, h₂]

/-- Squares that are glued from triangles are carried to each other if the triangles are. -/
theorem square_carry {D : Type*} [Category D] (S : C ⥤ D) {y₀ y₁ y₂ : C} {m₁ : y₀ ⟶ y₁}
    (m₂ : y₂ ≅ y₁) {x₀ x₁ x₂ x₃ x₄ : D} {c₁ : x₀ ⟶ x₁} (c₂ : x₂ ≅ x₁) {z : x₁ ⟶ S.obj y₁}
    {p₁ : x₀ ⟶ x₃} {p₂ : x₃ ⟶ S.obj y₀} {q₁ : x₂ ⟶ x₄} {q₂ : x₄ ⟶ S.obj y₂}
    (h₁ : c₁ ≫ z = p₁ ≫ p₂ ≫ S.map m₁) (h₂ : c₂.hom ≫ z = q₁ ≫ q₂ ≫ S.map m₂.hom) :
    p₁ ≫ p₂ ≫ S.map (m₁ ≫ m₂.inv) = ((c₁ ≫ c₂.inv) ≫ q₁) ≫ q₂ := by
  rw [← cancel_mono (S.map m₂.hom)]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Category.comp_id]
  rw [← h₁, ← h₂, c₂.inv_hom_id_assoc]

end Squares

variable {k : Type w} [Field k] {m a : ℕ}

section Moves

variable {L L' : LevelData k m (Fin (a + 1))} {p q r : Place.{u} m a}

/-- Images of points under a morphism of level diagrams commute with restrictions. -/
def moveSquare (G : LevelHom L L') (f : p ⟶ q) :
    Place.move G (𝟙 p) ⋙ Place.move (LevelHom.id L') f ≅
      Place.move (LevelHom.id L) f ⋙ Place.move G (𝟙 q) :=
  Place.moveComp (LevelHom.compIdIso G) (Category.id_comp f) ≪≫
    (Place.moveComp (LevelHom.idCompIso G) (Category.comp_id f)).symm

/-- The comparisons of images of points with restrictions are compatible with composition. -/
theorem moveSquare_comp (G : LevelHom L L') {f : p ⟶ q} {g : q ⟶ r} {h : p ⟶ r} (e : f ≫ g = h)
    (x : LevelPoint (L.pullback p.colourMap p.index)) :
    (Place.moveComp (LevelHom.idCompIso (LevelHom.id L')) e).hom.app
          ((Place.move G (𝟙 p)).obj x) ≫ (moveSquare G h).hom.app x =
      (Place.move (LevelHom.id L') g).map ((moveSquare G f).hom.app x) ≫
        (moveSquare G g).hom.app ((Place.move (LevelHom.id L) f).obj x) ≫
          (Place.move G (𝟙 r)).map
            ((Place.moveComp (LevelHom.idCompIso (LevelHom.id L)) e).hom.app x) :=
  (square_comp ((Place.moveComp (LevelHom.idCompIso G) (Category.comp_id h)).app x)
    ((Place.move (LevelHom.id L') g).mapIso
      ((Place.moveComp (LevelHom.idCompIso G) (Category.comp_id f)).app x))
    ((Place.moveComp (LevelHom.idCompIso G) (Category.comp_id g)).app
      ((Place.move (LevelHom.id L) f).obj x))
    (Place.moveComp_assoc (LevelHom.compIdIso G) (LevelHom.compIdIso G)
      (LevelHom.idCompIso (LevelHom.id L')) (LevelHom.compIdIso G) (by intros; rfl)
      (Category.id_comp f) e e (Category.id_comp h) x)
    (Place.moveComp_assoc (LevelHom.idCompIso G) (LevelHom.compIdIso G)
      (LevelHom.compIdIso G) (LevelHom.idCompIso G) (by intros; rfl)
      (Category.comp_id f) e (Category.id_comp g) e x)
    (Place.moveComp_assoc (LevelHom.idCompIso (LevelHom.id L)) (LevelHom.idCompIso G)
      (LevelHom.idCompIso G) (LevelHom.idCompIso G)
      (by intros; exact congrArg (· ≫ 𝟙 _) (CategoryTheory.Functor.map_id _ _))
      e (Category.comp_id h) (Category.comp_id g) e x)).trans
    (congrArg (· ≫ _) ((Place.move (LevelHom.id L') g).map_comp _ _).symm)

/-- The transformation of an identity. -/
theorem moveMap_id (G : LevelHom L L') (f : p ⟶ q) :
    Place.moveMap (𝟙 G) f = 𝟙 (Place.move G f) := by
  induction f using Place.Hom.ind
  rfl

/-- The comparisons of images of points with restrictions are natural in the morphism. -/
theorem moveSquare_naturality {G G' : LevelHom L L'} (η : G ⟶ G') (f : p ⟶ q)
    (x : LevelPoint (L.pullback p.colourMap p.index)) :
    (Place.move (LevelHom.id L') f).map ((Place.moveMap η (𝟙 p)).app x) ≫
        (moveSquare G' f).hom.app x =
      (moveSquare G f).hom.app x ≫
        (Place.moveMap η (𝟙 q)).app ((Place.move (LevelHom.id L) f).obj x) :=
  square_natural ((Place.moveComp (LevelHom.idCompIso G) (Category.comp_id f)).app x)
    ((Place.moveComp (LevelHom.idCompIso G') (Category.comp_id f)).app x)
    (congrArg (fun α => NatTrans.app α _) (moveMap_id _ f))
    ((congrArg (fun α => (Place.move G (𝟙 q)).map (NatTrans.app α x)) (moveMap_id _ f)).trans
      ((Place.move G (𝟙 q)).map_id _))
    (Place.moveComp_naturality (LevelHom.compIdIso G) (LevelHom.compIdIso G') η (𝟙 _) η
      (fun _ _ _ _ _ => comp_id_comp_id _) (Category.id_comp f) x)
    (Place.moveComp_naturality (LevelHom.idCompIso G) (LevelHom.idCompIso G') (𝟙 _) η η
      (fun _ _ _ _ _ => map_id_comp_comp_id _ _ _) (Category.comp_id f) x)

end Moves

section

variable {K : SSet.{u}} (P : K ⟶ nerve (Place.{u} m a)) {L L' : LevelData k m (Fin (a + 1))}

/-- The images of the points at a vertex under a morphism of level diagrams. -/
def levelMoveApp (G : LevelHom L L') (s : K _⦋0⦌) :
    (levelPoints P L).obj s ⥤ (levelPoints P L').obj s :=
  Place.move G (𝟙 (placeAt P s))

/-- The images of points commute with the restriction along an edge. -/
def levelMoveSquare (G : LevelHom L L') {s t : K _⦋0⦌} (e : Edge s t) :
    levelMoveApp P G s ⋙ (levelPoints P L').map e ≅ (levelPoints P L).map e ⋙ levelMoveApp P G t :=
  moveSquare G (placeHom P e)

/-- The comparisons at the edges of a triangle are composed. -/
theorem levelMoveSquare_comp (G : LevelHom L L') {s t r : K _⦋0⦌} {e : Edge s t} {f : Edge t r}
    {g : Edge s r} (T : Edge.CompStruct e f g) (x : (levelPoints P L).obj s) :
    ((levelPoints P L').comp T).hom.app ((levelMoveApp P G s).obj x) ≫
        (levelMoveSquare P G g).hom.app x =
      ((levelPoints P L').map f).map ((levelMoveSquare P G e).hom.app x) ≫
        (levelMoveSquare P G f).hom.app (((levelPoints P L).map e).obj x) ≫
          (levelMoveApp P G r).map (((levelPoints P L).comp T).hom.app x) := by
  have h := moveSquare_comp G (placeHom_comp P T) x
  exact h

/-- The transformation of the images of points that an icon gives. -/
def levelMoveMap {G G' : LevelHom L L'} (η : G ⟶ G') (s : K _⦋0⦌) :
    levelMoveApp P G s ⟶ levelMoveApp P G' s :=
  Place.moveMap η (𝟙 (placeAt P s))

/-- The comparisons at an edge are natural in the morphism. -/
theorem levelMoveSquare_naturality {G G' : LevelHom L L'} (η : G ⟶ G') {s t : K _⦋0⦌}
    (e : Edge s t) (x : (levelPoints P L).obj s) :
    ((levelPoints P L').map e).map ((levelMoveMap P η s).app x) ≫
        (levelMoveSquare P G' e).hom.app x =
      (levelMoveSquare P G e).hom.app x ≫
        (levelMoveMap P η t).app (((levelPoints P L).map e).obj x) := by
  have h := moveSquare_naturality η (placeHom P e) x
  exact h

variable (L L') in
/-- The images of points under morphisms of level diagrams, as transformations of the diagrams of
the categories of points. -/
def levelMove : LevelHom L L' ⥤ CatTrans (levelPoints P L) (levelPoints P L') where
  obj G :=
    { app := levelMoveApp P G
      naturality := levelMoveSquare P G
      naturality_comp := levelMoveSquare_comp P G }
  map η :=
    { app := levelMoveMap P η
      naturality := levelMoveSquare_naturality P η }
  map_id G := CatTrans.Hom.ext (funext fun s => moveMap_id G (𝟙 (placeAt P s)))
  map_comp _ _ := CatTrans.Hom.ext (funext fun _ => rfl)

end

section

variable {L L' : LevelData k m (Fin (a + 1))}

/-- The comparison of the images of spines with the spines of images is compatible with the
restriction along a morphism of places. -/
theorem arrowIso_square (G : LevelHom L L') {p q : Place.{u} m a} (f : p ⟶ q)
    (x : LevelPoint (L.pullback p.colourMap p.index)) :
    (Place.arrow (LevelHom.id L') f).functor.map ((Place.arrowIso G (𝟙 p)).hom.app x) ≫
        (Place.arrowIso (LevelHom.id L') f).hom.app ((Place.move G (𝟙 p)).obj x) ≫
          (q.spine L').map ((moveSquare G f).hom.app x) =
      ((levelSquare G f).inv.natTrans.app ((p.spine L).obj x) ≫
        (Place.arrow G (𝟙 q)).functor.map ((Place.arrowIso (LevelHom.id L) f).hom.app x)) ≫
          (Place.arrowIso G (𝟙 q)).hom.app ((Place.move (LevelHom.id L) f).obj x) :=
  square_carry (q.spine L')
    ((Place.moveComp (LevelHom.idCompIso G) (Category.comp_id f)).app x)
    ((natIso (Place.arrowComp (LevelHom.idCompIso G) (Category.comp_id f))).app
      ((p.spine L).obj x))
    (Place.arrowComp_hom_app (LevelHom.compIdIso G) (Category.id_comp f) x)
    (Place.arrowComp_hom_app (LevelHom.idCompIso G) (Category.comp_id f) x)

variable (L L') in
/-- The images of the spines of points are the spines of the images. -/
def levelMoveIso {K : SSet.{w + 2}} (P : K ⟶ nerve (Place.{w + 2} m a)) :
    levelTrans P L L' ⋙ totalFunctor ⋙ CatTrans.precomp (levelSpine P L) ≅
      levelMove P L L' ⋙ CatTrans.postcomp (levelSpine P L') :=
  NatIso.ofComponents (fun G => compIsoMk (σ := levelSpine P L)
    (τ := totalFunctor.obj ((levelTrans P L L').obj G)) (σ' := (levelMove P L L').obj G)
    (τ' := levelSpine P L') (fun s => Place.arrowIso G (𝟙 (placeAt P s))) fun e x => by
      have h := arrowIso_square G (placeHom P e) x
      exact h) fun {G G'} η => CatTrans.hom_ext fun s x => by
        have h := Place.arrowIso_naturality η (𝟙 (placeAt P s)) x
        exact h

end

end Supplements
