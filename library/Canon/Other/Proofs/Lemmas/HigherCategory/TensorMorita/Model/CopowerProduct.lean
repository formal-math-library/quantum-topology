import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CopowerBifunctor

/-!
# Copowers and products of collages

A product of collages can be flipped, and the exchanges of copowers with its bifunctors commute
with the exchange of products with composition.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe w

variable {k : Type w} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}

namespace CollageProduct

open UnitVect UnitVect.Copower

variable (Φ : CollageProduct A B C)

/-- A product with its two factors exchanged. -/
def flip : CollageProduct B A C where
  functor i j h := (Φ.functor i j h).flip
  rightExactLinear_left i j h Y := Φ.rightExactLinear_right i j h Y
  rightExactLinear_right i j h X := Φ.rightExactLinear_left i j h X
  interchange h h' Y X Y' X' := Φ.interchange h h' X Y X' Y'
  unitIso i := Φ.unitIso i
  interchange_naturality h h' _ _ f _ _ g _ _ f' _ _ g' := by
    simp only [bimap_flip]
    exact Φ.interchange_naturality h h' g f g' f'
  interchange_assoc h h' h'' X Y X' Y' X'' Y'' := by
    simp only [bimap_flip]
    exact Φ.interchange_assoc h h' h'' Y X Y' X' Y'' X''
  interchange_lu h X Y := by
    simp only [bimap_flip]
    exact Φ.interchange_lu h Y X
  interchange_ru h X Y := by
    simp only [bimap_flip]
    exact Φ.interchange_ru h Y X

variable (c : ∀ (i j : P) (h : i ≤ j), Copower k (A.Cell i j h))
  (d : ∀ (i j : P) (h : i ≤ j), Copower k (B.Cell i j h))
  (e : ∀ (i j : P) (h : i ≤ j), Copower k (C.Cell i j h))

/-- A copower passes out of the first factor of a product. -/
abbrev pushLeft {i j : P} (h : i ≤ j) (V : (code k).Obj) (X : A.Cell i j h) (Y : B.Cell i j h) :
    Φ.obj h ((c i j h).obj V X) Y ≅ (e i j h).obj V (Φ.obj h X Y) :=
  Copower.pushLeft (Φ.functor i j h) (Φ.rightExactLinear_right i j h) (c i j h) (e i j h) V X Y

/-- A copower passes into the second factor of a product. -/
abbrev pushRight {i j : P} (h : i ≤ j) (V : (code k).Obj) (X : A.Cell i j h) (Y : B.Cell i j h) :
    (e i j h).obj V (Φ.obj h X Y) ≅ Φ.obj h X ((d i j h).obj V Y) :=
  Copower.pushRight (Φ.functor i j h) (Φ.rightExactLinear_left i j h) (d i j h) (e i j h) V X Y

/-- A copower passes from the first to the second factor of a product. -/
abbrev pushMiddle {i j : P} (h : i ≤ j) (V : (code k).Obj) (X : A.Cell i j h) (Y : B.Cell i j h) :
    Φ.obj h ((c i j h).obj V X) Y ≅ Φ.obj h X ((d i j h).obj V Y) :=
  Copower.pushMiddle (Φ.functor i j h) (Φ.rightExactLinear_left i j h)
    (Φ.rightExactLinear_right i j h) (c i j h) (d i j h) (e i j h) V X Y

variable {i j l : P} (h : i ≤ j) (h' : j ≤ l) (V V' : (code k).Obj) (X : A.Cell i j h)
  (X' : A.Cell j l h') (Y : B.Cell i j h) (Y' : B.Cell j l h')

/-- Composites of members of copowers in the first factor span. -/
theorem isSpanning_mulHom_map :
    IsSpanningFamily fun t : (Elem V × Unit) × (Elem V' × Unit) ↦
      C.mulHom h h' (Φ.map h ((c i j h).ι V X t.1.1) (𝟙 Y))
        (Φ.map h' ((c j l h').ι V' X' t.2.1) (𝟙 Y')) :=
  (isSpanning_bimap (Φ.functor i j h) (Φ.rightExactLinear_left i j h)
      (Φ.rightExactLinear_right i j h) ((c i j h).isSpanning V X) (IsSpanningFamily.id Y)).bimap
    (C.comp h h') (fun X ↦ (C.rightExactLinear_left h h' X).additive)
    (fun Y ↦ (C.rightExactLinear_right h h' Y).additive)
    (isSpanning_bimap (Φ.functor j l h') (Φ.rightExactLinear_left j l h')
      (Φ.rightExactLinear_right j l h') ((c j l h').isSpanning V' X') (IsSpanningFamily.id Y'))

/-- Passing out of the first factor commutes with composition. -/
theorem pushLeft_comp :
    (Φ.interchange h h' ((c i j h).obj V X) Y ((c j l h').obj V' X') Y').hom ≫
        Φ.map (h.trans h') (copowerInterchange A c h h' V X V' X').hom (𝟙 (B.mul h h' Y Y')) ≫
          (Φ.pushLeft c e (h.trans h') (V ⊗ V') (A.mul h h' X X') (B.mul h h' Y Y')).hom =
      C.mulHom h h' (Φ.pushLeft c e h V X Y).hom (Φ.pushLeft c e h' V' X' Y').hom ≫
        (copowerInterchange C e h h' V (Φ.obj h X Y) V' (Φ.obj h' X' Y')).hom ≫
          bimap (e i l (h.trans h')).act (𝟙 (V ⊗ V')) (Φ.interchange h h' X Y X' Y').hom := by
  refine (Φ.isSpanning_mulHom_map c h h' V V' X X' Y Y').hom_ext fun ⟨⟨v, _⟩, ⟨v', _⟩⟩ ↦ ?_
  rw [reassoc_of% (Φ.interchange_naturality h h' ((c i j h).ι V X v) (𝟙 Y)
    ((c j l h').ι V' X' v') (𝟙 Y'))]
  simp [bimap_comp_assoc, C.mulHom_comp_assoc, mulHom_ι_copowerInterchange,
    mulHom_ι_copowerInterchange_assoc]

/-- Passing into the second factor commutes with composition. -/
theorem pushRight_comp :
    (copowerInterchange C e h h' V (Φ.obj h X Y) V' (Φ.obj h' X' Y')).hom ≫
        bimap (e i l (h.trans h')).act (𝟙 (V ⊗ V')) (Φ.interchange h h' X Y X' Y').hom ≫
          (Φ.pushRight d e (h.trans h') (V ⊗ V') (A.mul h h' X X') (B.mul h h' Y Y')).hom =
      C.mulHom h h' (Φ.pushRight d e h V X Y).hom (Φ.pushRight d e h' V' X' Y').hom ≫
        (Φ.interchange h h' X ((d i j h).obj V Y) X' ((d j l h').obj V' Y')).hom ≫
          Φ.map (h.trans h') (𝟙 (A.mul h h' X X')) (copowerInterchange B d h h' V Y V' Y').hom := by
  refine (isSpanning_mulHom C e h h' V V' _ _).hom_ext fun ⟨v, v'⟩ ↦ ?_
  rw [C.mulHom_comp_assoc, ι_pushRight, ι_pushRight,
    reassoc_of% (Φ.interchange_naturality h h' (𝟙 X) ((d i j h).ι V Y v) (𝟙 X')
      ((d j l h').ι V' Y' v'))]
  simp [bimap_comp, mulHom_ι_copowerInterchange, mulHom_ι_copowerInterchange_assoc]

/-- Passing from the first to the second factor commutes with composition. -/
theorem pushMiddle_comp :
    (Φ.interchange h h' ((c i j h).obj V X) Y ((c j l h').obj V' X') Y').hom ≫
        Φ.map (h.trans h') (copowerInterchange A c h h' V X V' X').hom (𝟙 (B.mul h h' Y Y')) ≫
          (Φ.pushMiddle c d e (h.trans h') (V ⊗ V') (A.mul h h' X X') (B.mul h h' Y Y')).hom =
      C.mulHom h h' (Φ.pushMiddle c d e h V X Y).hom (Φ.pushMiddle c d e h' V' X' Y').hom ≫
        (Φ.interchange h h' X ((d i j h).obj V Y) X' ((d j l h').obj V' Y')).hom ≫
          Φ.map (h.trans h') (𝟙 (A.mul h h' X X')) (copowerInterchange B d h h' V Y V' Y').hom := by
  refine (Φ.isSpanning_mulHom_map c h h' V V' X X' Y Y').hom_ext fun ⟨⟨v, _⟩, ⟨v', _⟩⟩ ↦ ?_
  rw [reassoc_of% (Φ.interchange_naturality h h' ((c i j h).ι V X v) (𝟙 Y)
    ((c j l h').ι V' X' v') (𝟙 Y')), C.mulHom_comp_assoc, ι_pushMiddle, ι_pushMiddle,
    Category.id_comp, Category.id_comp,
    reassoc_of% (Φ.interchange_naturality h h' (𝟙 X) ((d i j h).ι V Y v) (𝟙 X')
      ((d j l h').ι V' Y' v'))]
  simp [bimap_comp_assoc, bimap_comp, mulHom_ι_copowerInterchange]

end CollageProduct

end Canon

end
