/-
Monoidal functors on planar webs compared through their values on strands.
-/
import Canon.Skein.Spider.TensorWord
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.LinearCombination

/-!
# Comparing functors on webs piece by piece

Let two monoidal functors `F`, `G` on planar webs have isomorphic values on every colour.  The
values on words are then isomorphic compatibly with tensor products, so moving a value of `F`
along these isomorphisms respects stacking and strands on either side.  If it multiplies every
piece of `G` by a scalar it multiplies every web by the product of these scalars.

* `Skein.PlanarWebCategory.gauge`: the isomorphisms on words.
* `Skein.PlanarWebCategory.conjMap`: the values of `F` moved to `G`.
* `Skein.PlanarWebCategory.conjMap_web`: the values on webs from those on pieces.
-/

universe u v w

open CategoryTheory MonoidalCategory

namespace Skein.PlanarWebCategory

open PresentedBicategory PlanarWebSignature Functor.LaxMonoidal Functor.OplaxMonoidal

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} {rel : S.Relations K}
  {C : Type v} [Category.{w} C] [MonoidalCategory C]
  {F G : PlanarWebCategory S rel ⥤ C} [F.Monoidal] [G.Monoidal]

/-- The web with one piece and nothing beside it. -/
def pieceMor (rel : S.Relations K) (p : S.Piece) :
    (⟨p.dom⟩ : PlanarWebCategory S rel) ⟶ ⟨p.cod⟩ :=
  homMk (layer K [] p []) (ι_mem_cells ⟨rfl, rfl, by simp, by simp [isDiag_nil_iff]⟩)

/-- The isomorphisms of the values on words made from those on colours. -/
noncomputable def gauge (e : ∀ c, F.obj (ofColour rel c) ≅ G.obj (ofColour rel c))
    (X : PlanarWebCategory S rel) : F.obj X ≅ G.obj X :=
  wordIso F e X.word ≪≫ (wordIso G (fun c => Iso.refl (G.obj (ofColour rel c))) X.word).symm

variable {e : ∀ c, F.obj (ofColour rel c) ≅ G.obj (ofColour rel c)}

/-- The isomorphism on the empty word is that of the units. -/
theorem gauge_nil : (gauge e (⟨[]⟩ : PlanarWebCategory S rel)).hom =
    Functor.OplaxMonoidal.η F ≫ Functor.LaxMonoidal.ε G := rfl

/-- The isomorphism on a word with a first colour. -/
theorem gauge_cons (c : S.Colour) (x : List S.Colour) :
    μ F (ofColour rel c) ⟨x⟩ ≫ (gauge e ⟨c :: x⟩).hom =
      ((e c).hom ⊗ₘ (gauge e (⟨x⟩ : PlanarWebCategory S rel)).hom) ≫ μ G (ofColour rel c) ⟨x⟩ := by
  change μ F (ofColour rel c) ⟨x⟩ ≫ ((δ F (ofColour rel c) ⟨x⟩ ≫
      ((e c).hom ⊗ₘ (wordIso F e x).hom)) ≫
      ((𝟙 _ ⊗ₘ (wordIso G (fun c => Iso.refl (G.obj (ofColour rel c))) x).inv) ≫
        μ G (ofColour rel c) ⟨x⟩)) = _
  simp [gauge, tensorHom_def, MonoidalCategory.whiskerLeft_comp]

/-- The isomorphisms respect tensor products. -/
theorem gauge_append (Y : PlanarWebCategory S rel) : ∀ x : List S.Colour,
    μ F ⟨x⟩ Y ≫ (gauge e ⟨x ++ Y.word⟩).hom =
      ((gauge e (⟨x⟩ : PlanarWebCategory S rel)).hom ⊗ₘ (gauge e Y).hom) ≫ μ G ⟨x⟩ Y
  | [] => by
    have hF : μ F (⟨[]⟩ : PlanarWebCategory S rel) Y =
        Functor.OplaxMonoidal.η F ▷ F.obj Y ≫ (λ_ (F.obj Y)).hom := by
      rw [Functor.LaxMonoidal.left_unitality F Y, Functor.Monoidal.whiskerRight_η_ε_assoc]
      exact ((congrArg (μ F (𝟙_ _) Y ≫ ·) (F.map_id Y)).trans (Category.comp_id _)).symm
    have hG : Functor.LaxMonoidal.ε G ▷ G.obj Y ≫ μ G (⟨[]⟩ : PlanarWebCategory S rel) Y =
        (λ_ (G.obj Y)).hom := by
      rw [Functor.LaxMonoidal.left_unitality G Y]
      exact congrArg (_ ≫ ·) (((congrArg (μ G (𝟙_ _) Y ≫ ·) (G.map_id Y)).trans
        (Category.comp_id _)).symm)
    rw [hF, gauge_nil, tensorHom_def', Category.assoc, comp_whiskerRight, Category.assoc,
      Category.assoc]
    change _ ≫ _ ≫ (gauge e Y).hom = _ ≫ _ ≫ _ ≫ _
    rw [hG, whisker_exchange_assoc]
    erw [leftUnitor_naturality]
  | c :: x => by
    have key : ∀ (H : PlanarWebCategory S rel ⥤ C) [H.Monoidal],
        μ H (ofColour rel c) ⟨x⟩ ▷ H.obj Y ≫ μ H (ofColour rel c ⊗ ⟨x⟩) Y =
          (α_ _ _ _).hom ≫ H.obj (ofColour rel c) ◁ μ H ⟨x⟩ Y ≫
            μ H (ofColour rel c) ⟨x ++ Y.word⟩ := fun H _ => by
      refine Eq.trans ?_ (Functor.LaxMonoidal.associativity H (ofColour rel c) ⟨x⟩ Y)
      refine congrArg (_ ≫ ·) (((congrArg (μ H _ _ ≫ ·) ?_).trans (Category.comp_id _)).symm)
      exact H.map_id _
    have hc : μ F (ofColour rel c) ⟨x⟩ ≫ (gauge e (ofColour rel c ⊗ ⟨x⟩)).hom =
        ((e c).hom ⊗ₘ (gauge e (⟨x⟩ : PlanarWebCategory S rel)).hom) ≫
          μ G (ofColour rel c) ⟨x⟩ := gauge_cons c x
    have hc' : μ F (ofColour rel c) ⟨x ++ Y.word⟩ ≫
          (gauge e (ofColour rel c ⊗ ⟨x ++ Y.word⟩)).hom =
        ((e c).hom ⊗ₘ (gauge e (⟨x ++ Y.word⟩ : PlanarWebCategory S rel)).hom) ≫
          μ G (ofColour rel c) ⟨x ++ Y.word⟩ := gauge_cons c (x ++ Y.word)
    have ih := gauge_append Y x
    change μ F (ofColour rel c ⊗ ⟨x⟩) Y ≫
        (gauge e (ofColour rel c ⊗ (⟨x ++ Y.word⟩ : PlanarWebCategory S rel))).hom =
      ((gauge e (ofColour rel c ⊗ ⟨x⟩)).hom ⊗ₘ (gauge e Y).hom) ≫
        μ G (ofColour rel c ⊗ ⟨x⟩) Y
    refine (cancel_epi (μ F (ofColour rel c) ⟨x⟩ ▷ F.obj Y)).1 ?_
    erw [reassoc_of% (key F), Category.assoc, Category.assoc, hc']
    rw [tensorHom_def' (e c).hom, Category.assoc, ← whiskerLeft_comp_assoc, ih]
    erw [tensorHom_def' (gauge e (ofColour rel c ⊗ ⟨x⟩)).hom, Category.assoc,
      ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, hc, comp_whiskerRight_assoc, key G]
    simp [tensorHom_def']
    erw [whisker_exchange_assoc (e c).hom (μ G ⟨x⟩ Y)]
    simp

variable (e)

/-- A value of `F` moved to `G`. -/
noncomputable def conjMap {X Y : PlanarWebCategory S rel} (f : X ⟶ Y) : G.obj X ⟶ G.obj Y :=
  (gauge e X).inv ≫ F.map f ≫ (gauge e Y).hom

/-- The moved values respect identities. -/
theorem conjMap_id (X : PlanarWebCategory S rel) : conjMap e (𝟙 X) = 𝟙 _ := by
  simp [conjMap]

/-- The moved values respect stacking. -/
theorem conjMap_comp {X Y Z : PlanarWebCategory S rel} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjMap e (f ≫ g) = conjMap e f ≫ conjMap e g := by
  simp [conjMap]

/-- The moved values respect strands on the left. -/
theorem conjMap_whiskerLeft (X : PlanarWebCategory S rel) {Y Z : PlanarWebCategory S rel}
    (f : Y ⟶ Z) : conjMap e (X ◁ f) = δ G X Y ≫ G.obj X ◁ conjMap e f ≫ μ G X Z := by
  have hZ : μ F X Z ≫ (gauge e (X ⊗ Z)).hom =
      ((gauge e X).hom ⊗ₘ (gauge e Z).hom) ≫ μ G X Z := gauge_append (e := e) Z X.word
  have hY : μ F X Y ≫ (gauge e (X ⊗ Y)).hom =
      ((gauge e X).hom ⊗ₘ (gauge e Y).hom) ≫ μ G X Y := gauge_append (e := e) Y X.word
  have hY' : (gauge e (X ⊗ Y)).inv ≫ δ F X Y =
      δ G X Y ≫ ((gauge e X).inv ⊗ₘ (gauge e Y).inv) := by
    rw [Iso.inv_comp_eq, ← cancel_epi (μ F X Y), Functor.Monoidal.μ_δ, ← Category.assoc, hY]
    simp
  rw [conjMap, Functor.Monoidal.map_whiskerLeft, conjMap]
  simp only [Category.assoc]
  rw [hZ, reassoc_of% hY']
  simp [tensorHom_def, ← whisker_exchange_assoc]

/-- The moved values respect strands on the right. -/
theorem conjMap_whiskerRight {X Y : PlanarWebCategory S rel} (f : X ⟶ Y)
    (Z : PlanarWebCategory S rel) :
    conjMap e (f ▷ Z) = δ G X Z ≫ conjMap e f ▷ G.obj Z ≫ μ G Y Z := by
  have hY : μ F Y Z ≫ (gauge e (Y ⊗ Z)).hom =
      ((gauge e Y).hom ⊗ₘ (gauge e Z).hom) ≫ μ G Y Z := gauge_append (e := e) Z Y.word
  have hX : μ F X Z ≫ (gauge e (X ⊗ Z)).hom =
      ((gauge e X).hom ⊗ₘ (gauge e Z).hom) ≫ μ G X Z := gauge_append (e := e) Z X.word
  have hX' : (gauge e (X ⊗ Z)).inv ≫ δ F X Z =
      δ G X Z ≫ ((gauge e X).inv ⊗ₘ (gauge e Z).inv) := by
    rw [Iso.inv_comp_eq, ← cancel_epi (μ F X Z), Functor.Monoidal.μ_δ, ← Category.assoc, hX]
    simp
  rw [conjMap, Functor.Monoidal.map_whiskerRight, conjMap]
  simp only [Category.assoc]
  rw [hY, reassoc_of% hX']
  simp [tensorHom_def', whisker_exchange_assoc]

section Linear

variable [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  (κ : S.Piece → K)

/-- The product of the scalars of the pieces of a list of layers. -/
def pieceProd (d : List S.Layer) : K :=
  (d.map fun x => κ x.2.1).prod

/-- If every piece is moved to a multiple of itself, so is every web, by the product of the
scalars. -/
theorem conjMap_web (h : ∀ p, conjMap e (pieceMor rel p) = κ p • G.map (pieceMor rel p)) :
    ∀ {X Y : PlanarWebCategory S rel} (d : List S.Layer) (hd : S.IsWeb X.word Y.word d),
      conjMap e (homMk (layerProd K d) (prod_mem_cells hd) : X ⟶ Y) =
        pieceProd κ d • G.map (homMk (layerProd K d) (prod_mem_cells hd) : X ⟶ Y)
  | X, Y, [], hd => by
    obtain rfl : X = Y := by
      cases X; cases Y; exact congrArg mk hd
    have e₁ : (homMk (layerProd K ([] : List S.Layer)) (prod_mem_cells hd) : X ⟶ X) = 𝟙 X :=
      Hom₂.mk_congr (by simp [layerProd])
    rw [e₁, conjMap_id, G.map_id]
    simp [pieceProd]
  | X, Y, ⟨l, p, r⟩ :: d, hd => by
    obtain ⟨h₁, h₂, hx, hd'⟩ := isDiag_cons_iff.1 hd
    obtain ⟨x⟩ := X
    change x = l ++ p.dom ++ r at hx
    subst hx
    let core : (⟨l ++ p.dom ++ r⟩ : PlanarWebCategory S rel) ⟶ ⟨l ++ p.cod ++ r⟩ :=
      ((⟨l⟩ : PlanarWebCategory S rel) ◁ pieceMor rel p) ▷ ⟨r⟩
    let rest : (⟨l ++ p.cod ++ r⟩ : PlanarWebCategory S rel) ⟶ Y :=
      homMk (layerProd K d) (prod_mem_cells hd')
    have e₁ : (homMk (layerProd K ((l, p, r) :: d)) (prod_mem_cells hd) :
        (⟨l ++ p.dom ++ r⟩ : PlanarWebCategory S rel) ⟶ Y) = core ≫ rest :=
      Hom₂.mk_congr (by simp [layerProd, layer, whisk_ι])
    have e₂ : conjMap e core = κ p • G.map core := by
      simp only [core, conjMap_whiskerRight, conjMap_whiskerLeft, h, Linear.smul_comp,
        Linear.comp_smul, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
        Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight]
    rw [e₁, conjMap_comp, e₂, conjMap_web h d hd', G.map_comp, Linear.smul_comp, Linear.comp_smul,
      smul_smul]
    simp [pieceProd, rest]

omit [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C] in
/-- The product of the scalars of a web telescopes when each is a ratio of powers of `t`. -/
theorem pieceProd_telescope (t : K) (h : ∀ p : S.Piece, κ p * t ^ p.cod.length = t ^ p.dom.length) :
    ∀ {x y : List S.Colour} (d : List S.Layer), S.IsWeb x y d →
      pieceProd κ d * t ^ y.length = t ^ x.length
  | x, y, [], hd => by
    obtain rfl : x = y := hd
    simp [pieceProd]
  | x, y, ⟨l, p, r⟩ :: d, hd => by
    obtain ⟨-, -, rfl, hd'⟩ := isDiag_cons_iff.1 hd
    have ih := pieceProd_telescope t h d hd'
    simp only [pieceProd, List.map_cons, List.prod_cons, List.length_append, pow_add] at ih ⊢
    rw [mul_assoc, ih]
    linear_combination t ^ l.length * t ^ r.length * h p

end Linear

end Skein.PlanarWebCategory
