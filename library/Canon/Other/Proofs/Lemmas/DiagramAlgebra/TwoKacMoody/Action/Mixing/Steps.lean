import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Blocks

/-!
# A crossing on a block of three strands

In a sum of two mixed actions, what a crossing of the two left strands or of the two right strands
does on each block of three upward strands.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody.Action.Blocks

open SignedIndex

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u} {A B S : Action k D I} {X : MixedCrossings A B} (T : Blocks X S)
  {H H' : D ⥤ D}

@[reassoc]
lemma outer₁₁ (i j : I) (c : H ⟶ H') (M : D) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos j)) c M ≫ S.crossApp i j (H'.obj M) =
      A.crossApp i j (H.obj M) ≫ blockIn₃ (T.incl₁ (pos j)) (T.incl₁ (pos i)) c M := by
  rw [blockIn₃_outer, blockIn₃_outer, Category.assoc, T.cross₁₁, crossApp_naturality_assoc]

@[reassoc]
lemma outer₂₂ (i j : I) (c : H ⟶ H') (M : D) :
    blockIn₃ (T.incl₂ (pos i)) (T.incl₂ (pos j)) c M ≫ S.crossApp i j (H'.obj M) =
      B.crossApp i j (H.obj M) ≫ blockIn₃ (T.incl₂ (pos j)) (T.incl₂ (pos i)) c M :=
  T.symm.outer₁₁ i j c M

@[reassoc]
lemma outer₁₂_of_ne {i j : I} (h : i ≠ j) (c : H ⟶ H') (M : D) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos j)) c M ≫ S.crossApp i j (H'.obj M) =
      X.f i j (H.obj M) ≫ blockIn₃ (T.incl₂ (pos j)) (T.incl₁ (pos i)) c M := by
  rw [blockIn₃_outer, blockIn₃_outer, Category.assoc, T.cross₁₂_of_ne i j h]
  exact (X.swap₁₂ i j).naturality_assoc (c.app M) _

@[reassoc]
lemma outer₂₁_of_ne {i j : I} (h : i ≠ j) (c : H ⟶ H') (M : D) :
    blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos j)) c M ≫ S.crossApp i j (H'.obj M) =
      X.g i j (H.obj M) ≫ blockIn₃ (T.incl₁ (pos j)) (T.incl₂ (pos i)) c M :=
  T.symm.outer₁₂_of_ne h c M

@[reassoc]
lemma outer₁₂_self (i : I) (c : H ⟶ H') (M : D) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos i)) c M ≫ S.crossApp i i (H'.obj M) =
      X.r i (H.obj M) ≫ blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos i)) c M +
        X.f i i (H.obj M) ≫ blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos i)) c M := by
  rw [blockIn₃_outer, blockIn₃_outer, Category.assoc, T.cross₁₂_self i, Preadditive.comp_add]
  exact congrArg₂ (· + ·) ((X.stay₁₂ i).naturality_assoc (c.app M) _)
    ((X.swap₁₂ i i).naturality_assoc (c.app M) _)

@[reassoc]
lemma outer₂₁_self (i : I) (c : H ⟶ H') (M : D) :
    blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos i)) c M ≫ S.crossApp i i (H'.obj M) =
      X.r' i (H.obj M) ≫ blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos i)) c M +
        X.g i i (H.obj M) ≫ blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos i)) c M :=
  T.symm.outer₁₂_self i c M

variable (a : H ⟶ H')

@[reassoc]
lemma inner₁₁ (i j : I) (M : D) :
    blockIn₃ a (T.incl₁ (pos i)) (T.incl₁ (pos j)) M ≫ H'.map (S.crossApp i j M) =
      H.map (A.crossApp i j M) ≫ blockIn₃ a (T.incl₁ (pos j)) (T.incl₁ (pos i)) M := by
  rw [blockIn₃_inner, T.cross₁₁, H.map_comp, Category.assoc, blockIn₃]

@[reassoc]
lemma inner₂₂ (i j : I) (M : D) :
    blockIn₃ a (T.incl₂ (pos i)) (T.incl₂ (pos j)) M ≫ H'.map (S.crossApp i j M) =
      H.map (B.crossApp i j M) ≫ blockIn₃ a (T.incl₂ (pos j)) (T.incl₂ (pos i)) M :=
  T.symm.inner₁₁ a i j M

@[reassoc]
lemma inner₁₂_of_ne {i j : I} (h : i ≠ j) (M : D) :
    blockIn₃ a (T.incl₁ (pos i)) (T.incl₂ (pos j)) M ≫ H'.map (S.crossApp i j M) =
      H.map (X.f i j M) ≫ blockIn₃ a (T.incl₂ (pos j)) (T.incl₁ (pos i)) M := by
  rw [blockIn₃_inner, T.cross₁₂_of_ne i j h, H.map_comp, Category.assoc, blockIn₃]

@[reassoc]
lemma inner₂₁_of_ne {i j : I} (h : i ≠ j) (M : D) :
    blockIn₃ a (T.incl₂ (pos i)) (T.incl₁ (pos j)) M ≫ H'.map (S.crossApp i j M) =
      H.map (X.g i j M) ≫ blockIn₃ a (T.incl₁ (pos j)) (T.incl₂ (pos i)) M :=
  T.symm.inner₁₂_of_ne a h M

@[reassoc]
lemma inner₁₂_self [H.Additive] (i : I) (M : D) :
    blockIn₃ a (T.incl₁ (pos i)) (T.incl₂ (pos i)) M ≫ H'.map (S.crossApp i i M) =
      H.map (X.r i M) ≫ blockIn₃ a (T.incl₁ (pos i)) (T.incl₂ (pos i)) M +
        H.map (X.f i i M) ≫ blockIn₃ a (T.incl₂ (pos i)) (T.incl₁ (pos i)) M := by
  rw [blockIn₃_inner, T.cross₁₂_self i, H.map_add, H.map_comp, H.map_comp,
    Preadditive.add_comp, Category.assoc, Category.assoc, blockIn₃, blockIn₃]

@[reassoc]
lemma inner₂₁_self [H.Additive] (i : I) (M : D) :
    blockIn₃ a (T.incl₂ (pos i)) (T.incl₁ (pos i)) M ≫ H'.map (S.crossApp i i M) =
      H.map (X.r' i M) ≫ blockIn₃ a (T.incl₂ (pos i)) (T.incl₁ (pos i)) M +
        H.map (X.g i i M) ≫ blockIn₃ a (T.incl₁ (pos i)) (T.incl₂ (pos i)) M :=
  T.symm.inner₁₂_self a i M

end Canon.TwoKacMoody.Action.Blocks

end
