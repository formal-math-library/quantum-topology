import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Level

/-!
# Composites of nested products of cells

Comparisons of nested products of cells that commute with composition and respect units, with the
objects and morphisms as parameters: the associativity and symmetry that they determine do so too.

Original citation: Segal, Categories and cohomology theories.
See more: Mandell, An inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4
(after Segal, 1974).
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w

variable {k : Type w} [Field k] {P : Type} [Preorder P] {A B C D F G : Collage k P}
  {i j l : P}

namespace CollageProduct

section Comp

variable {h : i ≤ j} {h' : j ≤ l} {a : A.Cell i j h} {a' : A.Cell j l h'}
  {a'' : A.Cell i l (h.trans h')} {b : B.Cell i j h} {b' : B.Cell j l h'}
  {b'' : B.Cell i l (h.trans h')} {c : C.Cell i j h} {c' : C.Cell j l h'}
  {c'' : C.Cell i l (h.trans h')} {d : D.Cell i j h} {d' : D.Cell j l h'}
  {d'' : D.Cell i l (h.trans h')} {f : F.Cell i j h} {f' : F.Cell j l h'}
  {f'' : F.Cell i l (h.trans h')} {g : G.Cell i j h} {g' : G.Cell j l h'}
  {g'' : G.Cell i l (h.trans h')}

/-- Compatible comparisons give a compatible one of the products bracketed to the left. -/
theorem comp_left (Φ₁ : CollageProduct A B C) (Φ₂ : CollageProduct C D F)
    {μA : A.mul h h' a a' ⟶ a''} {μB : B.mul h h' b b' ⟶ b''} {μC : C.mul h h' c c' ⟶ c''}
    {μD : D.mul h h' d d' ⟶ d''} {μF : F.mul h h' f f' ⟶ f''} {u : Φ₁.obj h a b ⟶ c}
    {u' : Φ₁.obj h' a' b' ⟶ c'} {u'' : Φ₁.obj (h.trans h') a'' b'' ⟶ c''}
    {v : Φ₂.obj h c d ⟶ f} {v' : Φ₂.obj h' c' d' ⟶ f'}
    {v'' : Φ₂.obj (h.trans h') c'' d'' ⟶ f''}
    (e₁ : (Φ₁.interchange h h' a b a' b').hom ≫ Φ₁.map (h.trans h') μA μB ≫ u'' =
      C.mulHom h h' u u' ≫ μC)
    (e₂ : (Φ₂.interchange h h' c d c' d').hom ≫ Φ₂.map (h.trans h') μC μD ≫ v'' =
      F.mulHom h h' v v' ≫ μF) :
    (Φ₂.interchange h h' (Φ₁.obj h a b) d (Φ₁.obj h' a' b') d').hom ≫
        Φ₂.map (h.trans h') ((Φ₁.interchange h h' a b a' b').hom ≫ Φ₁.map (h.trans h') μA μB) μD ≫
        Φ₂.map (h.trans h') u'' (𝟙 d'') ≫ v'' =
      F.mulHom h h' (Φ₂.map h u (𝟙 d) ≫ v) (Φ₂.map h' u' (𝟙 d') ≫ v') ≫ μF := by
  rw [map_comp_assoc, Category.assoc, e₁, Category.comp_id, ← Category.id_comp μD,
    ← map_comp_assoc, ← Collage.mulHom_id, ← reassoc_of% Φ₂.interchange_naturality h h', e₂,
    Collage.mulHom_comp_assoc]

/-- Compatible comparisons give a compatible one of the products bracketed to the right. -/
theorem comp_right (Φ₃ : CollageProduct B D G) (Φ₄ : CollageProduct A G F)
    {μA : A.mul h h' a a' ⟶ a''} {μB : B.mul h h' b b' ⟶ b''} {μD : D.mul h h' d d' ⟶ d''}
    {μF : F.mul h h' f f' ⟶ f''} {μG : G.mul h h' g g' ⟶ g''} {u : Φ₃.obj h b d ⟶ g}
    {u' : Φ₃.obj h' b' d' ⟶ g'} {u'' : Φ₃.obj (h.trans h') b'' d'' ⟶ g''}
    {v : Φ₄.obj h a g ⟶ f} {v' : Φ₄.obj h' a' g' ⟶ f'}
    {v'' : Φ₄.obj (h.trans h') a'' g'' ⟶ f''}
    (e₁ : (Φ₃.interchange h h' b d b' d').hom ≫ Φ₃.map (h.trans h') μB μD ≫ u'' =
      G.mulHom h h' u u' ≫ μG)
    (e₂ : (Φ₄.interchange h h' a g a' g').hom ≫ Φ₄.map (h.trans h') μA μG ≫ v'' =
      F.mulHom h h' v v' ≫ μF) :
    (Φ₄.interchange h h' a (Φ₃.obj h b d) a' (Φ₃.obj h' b' d')).hom ≫
        Φ₄.map (h.trans h') μA ((Φ₃.interchange h h' b d b' d').hom ≫ Φ₃.map (h.trans h') μB μD) ≫
        Φ₄.map (h.trans h') (𝟙 a'') u'' ≫ v'' =
      F.mulHom h h' (Φ₄.map h (𝟙 a) u ≫ v) (Φ₄.map h' (𝟙 a') u' ≫ v') ≫ μF := by
  rw [map_comp_assoc, Category.assoc, e₁, Category.comp_id, ← Category.id_comp μA,
    ← map_comp_assoc, ← Collage.mulHom_id, ← reassoc_of% Φ₄.interchange_naturality h h', e₂,
    Collage.mulHom_comp_assoc]

/-- Associativity determined by compatible comparisons commutes with composition. -/
theorem comp_assoc_iso (Φ₁ : CollageProduct A B C) (Φ₂ : CollageProduct C D F)
    (Φ₃ : CollageProduct B D G) (Φ₄ : CollageProduct A G F)
    {μA : A.mul h h' a a' ⟶ a''} {μB : B.mul h h' b b' ⟶ b''} {μC : C.mul h h' c c' ⟶ c''}
    {μD : D.mul h h' d d' ⟶ d''} {μF : F.mul h h' f f' ⟶ f''} {μG : G.mul h h' g g' ⟶ g''}
    {u : Φ₁.obj h a b ⟶ c} {u' : Φ₁.obj h' a' b' ⟶ c'}
    {u'' : Φ₁.obj (h.trans h') a'' b'' ⟶ c''} {v : Φ₂.obj h c d ⟶ f} {v' : Φ₂.obj h' c' d' ⟶ f'}
    {v'' : Φ₂.obj (h.trans h') c'' d'' ⟶ f''} {p : Φ₃.obj h b d ⟶ g} {p' : Φ₃.obj h' b' d' ⟶ g'}
    {p'' : Φ₃.obj (h.trans h') b'' d'' ⟶ g''} {q : Φ₄.obj h a g ⟶ f} {q' : Φ₄.obj h' a' g' ⟶ f'}
    {q'' : Φ₄.obj (h.trans h') a'' g'' ⟶ f''}
    (e₁ : (Φ₁.interchange h h' a b a' b').hom ≫ Φ₁.map (h.trans h') μA μB ≫ u'' =
      C.mulHom h h' u u' ≫ μC)
    (e₂ : (Φ₂.interchange h h' c d c' d').hom ≫ Φ₂.map (h.trans h') μC μD ≫ v'' =
      F.mulHom h h' v v' ≫ μF)
    (e₃ : (Φ₃.interchange h h' b d b' d').hom ≫ Φ₃.map (h.trans h') μB μD ≫ p'' =
      G.mulHom h h' p p' ≫ μG)
    (e₄ : (Φ₄.interchange h h' a g a' g').hom ≫ Φ₄.map (h.trans h') μA μG ≫ q'' =
      F.mulHom h h' q q' ≫ μF)
    {r : Φ₂.obj h (Φ₁.obj h a b) d ⟶ Φ₄.obj h a (Φ₃.obj h b d)}
    {r' : Φ₂.obj h' (Φ₁.obj h' a' b') d' ⟶ Φ₄.obj h' a' (Φ₃.obj h' b' d')}
    {r'' : Φ₂.obj (h.trans h') (Φ₁.obj (h.trans h') a'' b'') d'' ⟶
      Φ₄.obj (h.trans h') a'' (Φ₃.obj (h.trans h') b'' d'')}
    {rm : Φ₂.obj (h.trans h') (Φ₁.obj (h.trans h') (A.mul h h' a a') (B.mul h h' b b'))
        (D.mul h h' d d') ⟶ Φ₄.obj (h.trans h') (A.mul h h' a a')
          (Φ₃.obj (h.trans h') (B.mul h h' b b') (D.mul h h' d d'))}
    (n : Φ₂.map (h.trans h') (Φ₁.map (h.trans h') μA μB) μD ≫ r'' =
      rm ≫ Φ₄.map (h.trans h') μA (Φ₃.map (h.trans h') μB μD))
    (hr : r ≫ Φ₄.map h (𝟙 a) p ≫ q = Φ₂.map h u (𝟙 d) ≫ v)
    (hr' : r' ≫ Φ₄.map h' (𝟙 a') p' ≫ q' = Φ₂.map h' u' (𝟙 d') ≫ v')
    (hr'' : r'' ≫ Φ₄.map (h.trans h') (𝟙 a'') p'' ≫ q'' =
      Φ₂.map (h.trans h') u'' (𝟙 d'') ≫ v'') :
    ((Φ₂.interchange h h' (Φ₁.obj h a b) d (Φ₁.obj h' a' b') d').hom ≫
        Φ₂.map (h.trans h') (Φ₁.interchange h h' a b a' b').hom (𝟙 _) ≫ rm) ≫
        Φ₄.map (h.trans h') μA (Φ₃.map (h.trans h') μB μD) ≫
          Φ₄.map (h.trans h') (𝟙 a'') p'' ≫ q'' =
      (F.mulHom h h' r r' ≫
        (Φ₄.interchange h h' a (Φ₃.obj h b d) a' (Φ₃.obj h' b' d')).hom ≫
          Φ₄.map (h.trans h') (𝟙 _) (Φ₃.interchange h h' b d b' d').hom) ≫
        Φ₄.map (h.trans h') μA (Φ₃.map (h.trans h') μB μD) ≫
          Φ₄.map (h.trans h') (𝟙 a'') p'' ≫ q'' := by
  simp only [Category.assoc]
  rw [← reassoc_of% n, hr'', map_comp_assoc Φ₂ _ _ (Φ₁.map (h.trans h') μA μB), Category.id_comp,
    comp_left Φ₁ Φ₂ e₁ e₂, map_comp_assoc Φ₄ _ _ μA, Category.id_comp, comp_right Φ₃ Φ₄ e₃ e₄,
    Collage.mulHom_comp_assoc, hr, hr']

/-- Symmetry determined by compatible comparisons commutes with composition. -/
theorem comp_symm_iso (Φ₁ : CollageProduct A B C) (Φ₂ : CollageProduct B A C)
    {μA : A.mul h h' a a' ⟶ a''} {μB : B.mul h h' b b' ⟶ b''} {μC : C.mul h h' c c' ⟶ c''}
    {u : Φ₁.obj h a b ⟶ c} {u' : Φ₁.obj h' a' b' ⟶ c'}
    {u'' : Φ₁.obj (h.trans h') a'' b'' ⟶ c''}
    {v : Φ₂.obj h b a ⟶ c} {v' : Φ₂.obj h' b' a' ⟶ c'}
    {v'' : Φ₂.obj (h.trans h') b'' a'' ⟶ c''}
    (e₁ : (Φ₁.interchange h h' a b a' b').hom ≫ Φ₁.map (h.trans h') μA μB ≫ u'' =
      C.mulHom h h' u u' ≫ μC)
    (e₂ : (Φ₂.interchange h h' b a b' a').hom ≫ Φ₂.map (h.trans h') μB μA ≫ v'' =
      C.mulHom h h' v v' ≫ μC)
    {r : Φ₁.obj h a b ⟶ Φ₂.obj h b a} {r' : Φ₁.obj h' a' b' ⟶ Φ₂.obj h' b' a'}
    {r'' : Φ₁.obj (h.trans h') a'' b'' ⟶ Φ₂.obj (h.trans h') b'' a''}
    {rm : Φ₁.obj (h.trans h') (A.mul h h' a a') (B.mul h h' b b') ⟶
      Φ₂.obj (h.trans h') (B.mul h h' b b') (A.mul h h' a a')}
    (n : Φ₁.map (h.trans h') μA μB ≫ r'' = rm ≫ Φ₂.map (h.trans h') μB μA)
    (hr : r ≫ v = u) (hr' : r' ≫ v' = u') (hr'' : r'' ≫ v'' = u'') :
    ((Φ₁.interchange h h' a b a' b').hom ≫ rm) ≫ Φ₂.map (h.trans h') μB μA ≫ v'' =
      (C.mulHom h h' r r' ≫ (Φ₂.interchange h h' b a b' a').hom) ≫
        Φ₂.map (h.trans h') μB μA ≫ v'' := by
  simp only [Category.assoc]
  rw [← reassoc_of% n, hr'', e₁, e₂, Collage.mulHom_comp_assoc, hr, hr']

end Comp

section Unit

variable {a : A.Cell i i le_rfl} {b : B.Cell i i le_rfl} {c : C.Cell i i le_rfl}
  {d : D.Cell i i le_rfl} {f : F.Cell i i le_rfl} {g : G.Cell i i le_rfl}

/-- Associativity determined by compatible comparisons respects units. -/
theorem unit_assoc_iso (Φ₁ : CollageProduct A B C) (Φ₂ : CollageProduct C D F)
    (Φ₃ : CollageProduct B D G) (Φ₄ : CollageProduct A G F) {εA : A.unit i ⟶ a}
    {εB : B.unit i ⟶ b} {εC : C.unit i ⟶ c} {εD : D.unit i ⟶ d} {εF : F.unit i ⟶ f}
    {εG : G.unit i ⟶ g} {u : Φ₁.obj le_rfl a b ⟶ c} {v : Φ₂.obj le_rfl c d ⟶ f}
    {p : Φ₃.obj le_rfl b d ⟶ g} {q : Φ₄.obj le_rfl a g ⟶ f}
    (e₁ : (Φ₁.unitIso i).hom ≫ Φ₁.map le_rfl εA εB ≫ u = εC)
    (e₂ : (Φ₂.unitIso i).hom ≫ Φ₂.map le_rfl εC εD ≫ v = εF)
    (e₃ : (Φ₃.unitIso i).hom ≫ Φ₃.map le_rfl εB εD ≫ p = εG)
    (e₄ : (Φ₄.unitIso i).hom ≫ Φ₄.map le_rfl εA εG ≫ q = εF)
    {r : Φ₂.obj le_rfl (Φ₁.obj le_rfl a b) d ⟶ Φ₄.obj le_rfl a (Φ₃.obj le_rfl b d)}
    {rm : Φ₂.obj le_rfl (Φ₁.obj le_rfl (A.unit i) (B.unit i)) (D.unit i) ⟶
      Φ₄.obj le_rfl (A.unit i) (Φ₃.obj le_rfl (B.unit i) (D.unit i))}
    (n : Φ₂.map le_rfl (Φ₁.map le_rfl εA εB) εD ≫ r =
      rm ≫ Φ₄.map le_rfl εA (Φ₃.map le_rfl εB εD))
    (hr : r ≫ Φ₄.map le_rfl (𝟙 a) p ≫ q = Φ₂.map le_rfl u (𝟙 d) ≫ v) :
    ((Φ₂.unitIso i).hom ≫ Φ₂.map le_rfl (Φ₁.unitIso i).hom (𝟙 _) ≫ rm) ≫
        Φ₄.map le_rfl εA (Φ₃.map le_rfl εB εD) ≫ Φ₄.map le_rfl (𝟙 a) p ≫ q =
      ((Φ₄.unitIso i).hom ≫ Φ₄.map le_rfl (𝟙 _) (Φ₃.unitIso i).hom) ≫
        Φ₄.map le_rfl εA (Φ₃.map le_rfl εB εD) ≫ Φ₄.map le_rfl (𝟙 a) p ≫ q := by
  simp only [Category.assoc]
  rw [← reassoc_of% n, hr, map_comp_assoc Φ₂ _ _ (Φ₁.map le_rfl εA εB), Category.id_comp,
    map_comp_assoc Φ₂, Category.assoc, e₁, Category.comp_id, e₂, map_comp_assoc Φ₄ _ _ εA,
    Category.id_comp, map_comp_assoc Φ₄, Category.assoc, e₃, Category.comp_id, e₄]

end Unit

end CollageProduct

end Canon

end
