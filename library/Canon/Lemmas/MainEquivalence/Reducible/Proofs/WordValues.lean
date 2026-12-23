import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ExteriorArrows
import Canon.Lemmas.MainEquivalence.Reducible.MapsFromWords

/-!
# Values of words

Words have values on the objects of a category: sheaves on the product of a prestack `G` with the
tuples of points of the word.  The maps from the exterior products of a sheaf on `G` to these values
are maps from words in the sense of `WordMaps`, natural in the sheaf and in the prestack.

## Main definitions

* `SatakeTheory.MainEquivalence.ExteriorHom`: maps from exterior products.
* `SatakeTheory.MainEquivalence.WordValues`: values of words.
* `SatakeTheory.MainEquivalence.WordValues.maps`: maps from exterior products to values.
* `SatakeTheory.MainEquivalence.WordValues.pull`: they are natural in the sheaf and the prestack.
-/

noncomputable section

universe u

open CategoryTheory Function MonoidalCategory Functor.LaxMonoidal DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section Squares

variable {A A' B B' C D K : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Category* C] [Category* D] [Category* K] {F : A ⥤ B} {F' : A' ⥤ B'} {J : A ⥤ A'} {J' : B ⥤ B'}
  {I : A ⥤ B'} {N : C ⥤ D} {Z : C ⥤ A} {Z' : C ⥤ A'} {Y : D ⥤ B} {Y' : D ⥤ B'}

/-- Two restrictions of an arrow, in either order. -/
theorem comp_restrictArrow_squareArrow (h₁ : J ⋙ F' = I) (h₂ : F ⋙ J' = I) {a : A} {a' : A'}
    {b : B} {b' : B'} {c : b ⟶ F.obj a} {c' : b' ⟶ F'.obj a'} {e : b' ⟶ J'.obj b}
    {e' : a' ⟶ J.obj a} (h : c' ≫ restrictArrow F' h₁ e' = e ≫ restrictArrow J' h₂ c)
    (h₃ : Z ⋙ F = N ⋙ Y) (h₄ : Z' ⋙ F' = N ⋙ Y') (h₅ : Y ⋙ J' = Y') (h₆ : Z ⋙ J = Z')
    {R : C} {S : D} (r : a ⟶ Z.obj R) (m : N.obj R ⟶ S) :
    e ≫ restrictArrow J' h₅ (c ≫ squareArrow h₃ r ≫ Y.map m) =
      c' ≫ squareArrow h₄ (e' ≫ restrictArrow J h₆ r) ≫ Y'.map m := by
  subst h₁ h₅ h₆
  have h₀ := Functor.congr_hom h₂ r
  simp only [Functor.comp_map] at h₀
  simp only [restrictArrow, squareArrow, eqToHom_refl, Category.comp_id, Functor.map_comp,
    Category.assoc, eqToHom_map, Functor.comp_map, h₀] at h ⊢
  rw [reassoc_of% h]
  simp

end Squares

section Exterior

variable {k : Type u} [Field k] [CharZero k] {G Y Y' T T' : Prestack k}

/-- **Maps from the exterior product** of a sheaf on `Y` and one on `T` to a sheaf on `G × T`, along
a map `Y ⟶ G`. -/
abbrev ExteriorHom (z : Y ⟶ G) (E : sheafColours Y) (P : sheafColours T)
    (M : sheafColours (prod G T)) : Type _ :=
  (colourPullback (prod.fst Y T)).obj E ⊗ (colourPullback (prod.snd Y T)).obj P ⟶
    (colourPullback (prod.map z (𝟙 T))).obj M

namespace ExteriorHom

variable {z : Y ⟶ G} {E : sheafColours Y} {P : sheafColours T} {P' : sheafColours T'}
  {M : sheafColours (prod G T)} {M' : sheafColours (prod G T')}

/-- Restriction along a map of the second factor. -/
def along (f : T ⟶ T') (p : P ⟶ (colourPullback f).obj P')
    (m : (colourPullback (prod.map (𝟙 G) f)).obj M' ⟶ M) (r : ExteriorHom z E P' M') :
    ExteriorHom z E P M :=
  coverArrow E p ((prod.map_fst _ _).trans (Category.comp_id _)) (prod.map_snd (𝟙 Y) f).symm ≫
    squareArrow ((colourPullback_of_comp (by simp [prod.map_map])).trans
      (colourPullback_comp rfl)) r ≫ (colourPullback (prod.map z (𝟙 T))).map m

/-- Restriction along a map of the first factor, with a map of sheaves. -/
def pull {g : Y' ⟶ Y} {z' : Y' ⟶ G} (hz : g ≫ z = z') {E' : sheafColours Y'}
    (w : E' ⟶ (colourPullback g).obj E) (r : ExteriorHom z E P M) : ExteriorHom z' E' P M :=
  exteriorArrow (prod.map_fst g (𝟙 T)).symm ((prod.map_snd g (𝟙 T)).trans (Category.comp_id _))
    w P ≫ restrictArrow (colourPullback (prod.map g (𝟙 T)))
      (colourPullback_of_comp (by simp [prod.map_map, hz])) r

variable {g : Y' ⟶ Y} {z' : Y' ⟶ G} (hz : g ≫ z = z') {E' : sheafColours Y'}
  (w : E' ⟶ (colourPullback g).obj E)

theorem pull_comp {N : sheafColours (prod G T)} (r : ExteriorHom z E P M) (φ : M ⟶ N) :
    pull hz w (r ≫ (colourPullback (prod.map z (𝟙 T))).map φ) =
      pull hz w r ≫ (colourPullback (prod.map z' (𝟙 T))).map φ := by
  rw [pull, restrictArrow_comp, pull, Category.assoc]

/-- The two restrictions commute. -/
theorem pull_along (f : T ⟶ T') (p : P ⟶ (colourPullback f).obj P')
    (m : (colourPullback (prod.map (𝟙 G) f)).obj M' ⟶ M) (r : ExteriorHom z E P' M') :
    pull hz w (along f p m r) = along f p m (pull hz w r) := by
  have h := coverArrow_comp_exteriorArrow (d := prod.map (𝟙 Y) f) (d' := prod.map (𝟙 Y') f)
    (ζ := prod.map g (𝟙 T')) (j := prod.map g (𝟙 T))
    (prod.map_fst g (𝟙 T')).symm ((prod.map_snd g (𝟙 T')).trans (Category.comp_id _)) w p
    ((prod.map_fst _ _).trans (Category.comp_id _)) (prod.map_snd (𝟙 Y) f).symm
    ((prod.map_fst _ _).trans (Category.comp_id _)) (prod.map_snd (𝟙 Y') f).symm
    (prod.map_fst g (𝟙 T)).symm ((prod.map_snd g (𝟙 T)).trans (Category.comp_id _))
    (by simp [prod.map_map])
  exact comp_restrictArrow_squareArrow _ _ h _ _ _ _ r m

end ExteriorHom

end Exterior

/-- **Values of words** on a prestack `G`: each word has tuples of points with a sheaf, and sends
the objects of a category to sheaves on the product of `G` with the tuples.  Maps of words and a
further factor `v` of a word give maps. -/
structure WordValues (𝔚 : Type*) [Quiver 𝔚] (v : 𝔚 → 𝔚) {𝒞 : Type*} [Category* 𝒞] (W' : 𝒞 ⥤ 𝒞)
    {k : Type u} [Field k] [CharZero k] (G : Prestack k) where
  /-- The tuples of points of a word. -/
  tuples : 𝔚 → Prestack k
  /-- The sheaf of a word. -/
  crystal (a : 𝔚) : sheafColours (tuples a)
  /-- The value of a word. -/
  value (a : 𝔚) : 𝒞 ⥤ sheafColours (prod G (tuples a))
  /-- A map of words as a map of tuples. -/
  tuplesMap {a b : 𝔚} (i : a ⟶ b) : tuples a ⟶ tuples b
  /-- A map of words as a map of sheaves. -/
  crystalMap {a b : 𝔚} (i : a ⟶ b) : crystal a ⟶ (colourPullback (tuplesMap i)).obj (crystal b)
  /-- A map of words as a map of values. -/
  valueMap {a b : 𝔚} (i : a ⟶ b) :
    value b ⋙ colourPullback (prod.map (𝟙 G) (tuplesMap i)) ⟶ value a
  /-- A further factor as a map of tuples. -/
  stepMap (a : 𝔚) : tuples a ⟶ tuples (v a)
  /-- A further factor as a map of sheaves. -/
  stepCrystal (a : 𝔚) : crystal a ⟶ (colourPullback (stepMap a)).obj (crystal (v a))
  /-- A further factor acts first. -/
  stepValue (a : 𝔚) :
    value (v a) ⋙ colourPullback (prod.map (𝟙 G) (stepMap a)) ⟶ W' ⋙ value a

namespace WordValues

variable {𝔚 𝒞 : Type*} [Quiver 𝔚] [Category* 𝒞] {v : 𝔚 → 𝔚} {W' : 𝒞 ⥤ 𝒞} {k : Type u} [Field k]
  [CharZero k] {G Y Y' : Prestack k} (D : WordValues 𝔚 v W' G)

/-- The maps from the exterior products of a sheaf with the sheaves on tuples. -/
@[simps]
def maps (z : Y ⟶ G) (E : sheafColours Y) : WordMaps 𝔚 v W' where
  Hom a T := ExteriorHom z E (D.crystal a) ((D.value a).obj T)
  comp r f := r ≫ (colourPullback _).map ((D.value _).map f)
  map i T := ExteriorHom.along (D.tuplesMap i) (D.crystalMap i) ((D.valueMap i).app T)
  step {a T} := ExteriorHom.along (D.stepMap a) (D.stepCrystal a) ((D.stepValue a).app T)

/-- They are natural in the sheaf and the prestack. -/
def pull {z : Y ⟶ G} {E : sheafColours Y} {g : Y' ⟶ Y} {z' : Y' ⟶ G} (hz : g ≫ z = z')
    {E' : sheafColours Y'} (w : E' ⟶ (colourPullback g).obj E) :
    (D.maps z E).Map (D.maps z' E') where
  app r := ExteriorHom.pull hz w r
  app_comp r _ := ExteriorHom.pull_comp hz w r _
  app_map _ _ := ExteriorHom.pull_along hz w _ _ _
  app_step := ExteriorHom.pull_along hz w _ _ _

end WordValues

end SatakeTheory.MainEquivalence
