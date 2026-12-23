import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Slides
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Steps

/-!
# The braid relations on the block `A A B`

In a sum of two mixed actions the braid relations hold on the block of three upward strands whose
two left strands belong to the first action.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.TwoKacMoody.Action

open SignedIndex MixedCrossings

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u}

/-- The composite of crossings at positions one, two, one. -/
abbrev braidLeft (S : Action k D I) (i j l : I) (M : D) :
    (S.G (pos i)).obj ((S.G (pos j)).obj ((S.G (pos l)).obj M)) ⟶
      (S.G (pos l)).obj ((S.G (pos j)).obj ((S.G (pos i)).obj M)) :=
  S.crossApp i j ((S.G (pos l)).obj M) ≫ (S.G (pos j)).map (S.crossApp i l M) ≫
    S.crossApp j l ((S.G (pos i)).obj M)

/-- The composite of crossings at positions two, one, two. -/
abbrev braidRight (S : Action k D I) (i j l : I) (M : D) :
    (S.G (pos i)).obj ((S.G (pos j)).obj ((S.G (pos l)).obj M)) ⟶
      (S.G (pos l)).obj ((S.G (pos j)).obj ((S.G (pos i)).obj M)) :=
  (S.G (pos i)).map (S.crossApp j l M) ≫ S.crossApp i l ((S.G (pos j)).obj M) ≫
    (S.G (pos l)).map (S.crossApp i j M)

variable {A B S : Action k D I} {X : MixedCrossings A B} {Q : I → I → MvPolynomial (Fin 2) k}

namespace IsHalfMixing

variable (h : IsHalfMixing Q X) (hA : A.IsQuiverHecke Q) (i j : I) (M : D)

include h

/-- The outer difference passes through a swap of the right pair. -/
lemma dotSubOuter_map_f :
    dotSubOuter A A B i j M ≫ (A.G (pos i)).map (X.f j i M) =
      (A.G (pos i)).map (X.f j i M) ≫ dotSub A B i ((A.G (pos j)).obj M) := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub, ← Functor.map_comp, ← Functor.map_comp,
    h.dot_right]
  exact congrArg₂ (· - ·) ((A.dot i).naturality _).symm rfl

end IsHalfMixing


namespace IsQuiverHecke

variable (hA : A.IsQuiverHecke Q) (i j : I) (M : D)

include hA

lemma map_dotSub_cross (hij : i ≠ j) :
    (A.G (pos i)).map (dotSub A B j M) ≫ A.crossApp i j ((B.G (pos j)).obj M) =
      A.crossApp i j ((B.G (pos j)).obj M) ≫ dotSubOuter A A B j i M := by
  rw [Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, hA.dotSlide_right i j hij,
    crossApp_naturality]

lemma dotSubOuter_cross (hij : i ≠ j) :
    dotSubOuter A A B i j M ≫ A.crossApp i j ((B.G (pos i)).obj M) =
      A.crossApp i j ((B.G (pos i)).obj M) ≫ (A.G (pos j)).map (dotSub A B i M) := by
  rw [Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, hA.dotSlide_left i j hij,
    crossApp_naturality]

end IsQuiverHecke

/-- Staying passes through a swap with the sign `-1`. -/
lemma IsMixing.stay_f (h : IsMixing Q X) (i : I) (M : D) :
    X.r i M ≫ X.f i i M = -(X.f i i M ≫ X.r' i M) := by
  rw [← Preadditive.comp_neg]
  refine inv_intertwine (y := -(dotSub B A i M)) ?_ (h.left.stay_dotSub i M) ?_
  · rw [Preadditive.sub_comp, Preadditive.comp_neg, Preadditive.comp_sub, h.left.dot_left,
      h.left.dot_right, neg_sub]
  · rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    exact h.right.dotSub_stay i M

variable (T : Blocks X S) (h : IsHalfMixing Q X) (hA : A.IsQuiverHecke Q)
  (hQ : ∀ i j, rename (Equiv.swap 0 1) (Q i j) = Q j i) (i j l : I) (M : D)

include h in
lemma Blocks.braid₁₁₂_distinct (hi : i ≠ l) (hj : j ≠ l) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos j)) (T.incl₂ (pos l)) M ≫ braidLeft S i j l M =
      blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos j)) (T.incl₂ (pos l)) M ≫ braidRight S i j l M := by
  simp only [braidLeft, braidRight, T.outer₁₁_assoc, T.inner₁₂_of_ne_assoc _ hi,
    T.outer₁₂_of_ne hj, T.inner₁₂_of_ne_assoc _ hj, T.outer₁₂_of_ne_assoc hi, T.inner₁₁]
  exact h.hex_f i j l M =≫ _ |> (by simpa only [Category.assoc] using ·)

include h hA in
lemma Blocks.braid₁₁₂_right (hij : i ≠ j) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos j)) (T.incl₂ (pos j)) M ≫ braidLeft S i j j M =
      blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos j)) (T.incl₂ (pos j)) M ≫ braidRight S i j j M := by
  simp only [braidLeft, braidRight, T.inner₁₂_of_ne_assoc _ hij,
    T.outer₁₂_self, T.inner₁₂_self_assoc, Preadditive.comp_add, Preadditive.add_comp,
    Category.assoc, T.outer₁₁_assoc, T.outer₁₂_of_ne_assoc hij, T.inner₁₂_of_ne _ hij, T.inner₁₁]
  refine congrArg₂ (· + ·) ?_ (h.hex_f i j j M =≫ _ |> (by simpa only [Category.assoc] using ·))
  have key : (A.G (pos i)).map (X.r j M) ≫
      (A.crossApp i j ((B.G (pos j)).obj M) ≫ (A.G (pos j)).map (X.f i j M)) =
      (A.crossApp i j ((B.G (pos j)).obj M) ≫ (A.G (pos j)).map (X.f i j M)) ≫
        X.r j ((A.G (pos i)).obj M) := by
    refine inv_intertwine (x := (A.G (pos i)).map (dotSub A B j M)) ?_ ?_ (h.dotSub_stay j _)
    · rw [reassoc_of% hA.map_dotSub_cross (B := B) i j M hij, Category.assoc,
        h.dotSubOuter_map_f]
    · rw [← Functor.map_comp, h.stay_dotSub, CategoryTheory.Functor.map_id]
  simpa only [Category.assoc] using (key =≫ _).symm

include h hA hQ in
lemma Blocks.braid₁₁₂_difference (hij : i ≠ j) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos j)) (T.incl₂ (pos i)) M ≫
        (braidLeft S i j i M - braidRight S i j i M) =
      evalDiff₃ A A B (Q i j) i j M ≫
        blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos j)) (T.incl₂ (pos i)) M := by
  simp only [braidLeft, braidRight, Preadditive.comp_sub, T.outer₁₁_assoc, T.inner₁₂_self_assoc,
    Preadditive.comp_add, Preadditive.add_comp, Category.assoc, T.outer₁₁,
    T.outer₁₂_of_ne hij.symm, T.inner₁₂_of_ne_assoc _ hij.symm, T.outer₁₂_self_assoc,
    T.inner₂₁_of_ne _ hij, T.inner₁₁]
  have : IsIso (dotSubOuter A A B i j M) := h.isIso_dotSubOuter₁ i j M
  set q := inv (dotSubOuter A A B i j M) with hq
  have h₁ : A.crossApp i j ((B.G (pos i)).obj M) ≫ (A.G (pos j)).map (X.r i M) =
      q ≫ A.crossApp i j ((B.G (pos i)).obj M) := by
    refine (inv_intertwine (hA.dotSubOuter_cross i j M hij) (IsIso.inv_hom_id _) ?_).symm
    rw [← Functor.map_comp, h.dotSub_stay, CategoryTheory.Functor.map_id]
  have h₂ : (A.G (pos i)).map (X.f j i M) ≫ X.r i ((A.G (pos j)).obj M) =
      q ≫ (A.G (pos i)).map (X.f j i M) :=
    (inv_intertwine (h.dotSubOuter_map_f i j M) (IsIso.inv_hom_id _) (h.dotSub_stay _ _)).symm
  have key : evalDiff₃ A A B (Q i j) i j M =
      q ≫ (A.crossApp i j ((B.G (pos i)).obj M) ≫ A.crossApp j i ((B.G (pos i)).obj M) -
        (A.G (pos i)).map (X.f j i M ≫ X.g i j M)) := by
    rw [hA.cross_square, h.square_of_ne j i hij.symm, ← hQ i j, ← evalPair₂_self,
      ← dotSubOuter_evalDiff₃, hq, IsIso.inv_hom_id_assoc]
  rw [key, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% (h.hex_f i j i M)]
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, Functor.map_comp]
  abel

include hA in
lemma IsQuiverHecke.commutator_left :
    dotSubOuter A A B i i M ≫ A.crossApp i i ((B.G (pos i)).obj M) -
      A.crossApp i i ((B.G (pos i)).obj M) ≫ (A.G (pos i)).map (dotSub A B i M) = 𝟙 _ := by
  rw [← hA.nilHecke_left i ((B.G (pos i)).obj M), Functor.map_sub, Preadditive.sub_comp,
    Preadditive.comp_sub, crossApp_naturality]
  abel

include hA in
lemma IsQuiverHecke.commutator_right :
    A.crossApp i i ((B.G (pos i)).obj M) ≫ dotSubOuter A A B i i M -
      (A.G (pos i)).map (dotSub A B i M) ≫ A.crossApp i i ((B.G (pos i)).obj M) = 𝟙 _ := by
  rw [← hA.nilHecke_right i ((B.G (pos i)).obj M), Functor.map_sub, Preadditive.sub_comp,
    Preadditive.comp_sub, crossApp_naturality]
  abel

lemma IsQuiverHecke.cross_cross_self (hA : A.IsQuiverHecke Q) (hQ0 : Q i i = 0) (N : D) :
    A.crossApp i i N ≫ A.crossApp i i N = 0 := by
  rw [hA.cross_square, hQ0, evalTwo, MvPolynomial.support_zero, Finset.sum_empty]

include hA in
lemma Blocks.braid₁₁₂_self (h : IsMixing Q X) (hQ0 : Q i i = 0) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos i)) (T.incl₂ (pos i)) M ≫ braidLeft S i i i M =
      blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos i)) (T.incl₂ (pos i)) M ≫ braidRight S i i i M := by
  simp only [braidLeft, braidRight, T.outer₁₁_assoc, T.inner₁₂_self_assoc,
    Preadditive.comp_add, Preadditive.add_comp, Category.assoc, T.outer₁₁, T.outer₁₂_self,
    T.outer₁₂_self_assoc, T.inner₂₁_self, T.inner₁₁, T.inner₁₂_self]
  have : IsIso (dotSubOuter A A B i i M) := h.left.isIso_dotSubOuter₁ i i M
  set t := A.crossApp i i ((B.G (pos i)).obj M)
  set p := (A.G (pos i)).map (X.r i M)
  set q := inv (dotSubOuter A A B i i M)
  have hp : p ≫ (A.G (pos i)).map (dotSub A B i M) = 𝟙 _ := by
    rw [← Functor.map_comp, h.left.stay_dotSub, CategoryTheory.Functor.map_id]
  have hp' : (A.G (pos i)).map (dotSub A B i M) ≫ p = 𝟙 _ := by
    rw [← Functor.map_comp, h.left.dotSub_stay, CategoryTheory.Functor.map_id]
  have hqp : q ≫ p = p ≫ q := by
    refine (inv_intertwine (P := q) (x := (A.G (pos i)).map (dotSub A B i M)) ?_ hp hp').symm
    refine (inv_intertwine (P := (A.G (pos i)).map (dotSub A B i M)) ?_ (IsIso.inv_hom_id _)
      (IsIso.hom_inv_id _)).symm
    rw [Functor.map_sub]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, (A.dot i).naturality,
      ← Functor.map_comp]
    abel
  have e₁ : t ≫ p - q ≫ t = q ≫ p :=
    inv_commutator (hA.commutator_left i M) (IsIso.inv_hom_id _) hp'
  have e₂ : t ≫ q = p ≫ t - p ≫ q := by
    have e := inv_commutator (M := (A.G (pos i)).obj ((A.G (pos i)).obj ((B.G (pos i)).obj M)))
      (t := -t) (b := dotSubOuter A A B i i M) (rb := q)
      (by simpa [Preadditive.comp_neg, Preadditive.neg_comp, add_comm, sub_eq_add_neg] using
        hA.commutator_right (B := B) i M) hp (IsIso.hom_inv_id _)
    rw [Preadditive.neg_comp, Preadditive.comp_neg, sub_eq_iff_eq_add, neg_eq_iff_eq_neg] at e
    rw [e]
    abel
  have h₂ : (A.G (pos i)).map (X.f i i M) ≫ X.r i ((A.G (pos i)).obj M) =
      q ≫ (A.G (pos i)).map (X.f i i M) :=
    (inv_intertwine (h.left.dotSubOuter_map_f i i M) (IsIso.inv_hom_id _)
      (h.left.dotSub_stay _ _)).symm
  have h₃ : (A.G (pos i)).map (X.f i i M) ≫ (A.G (pos i)).map (X.r' i M) =
      -(p ≫ (A.G (pos i)).map (X.f i i M)) := by
    rw [← Functor.map_comp, ← neg_eq_iff_eq_neg.2 (h.stay_f i M), Functor.map_neg,
      Functor.map_comp]
  have h₄ : (A.G (pos i)).map (X.f i i M) ≫ (A.G (pos i)).map (X.g i i M) = -(p ≫ p) := by
    rw [← Functor.map_comp, h.left.square_self, Functor.map_neg, Functor.map_comp]
  have s₁ : t ≫ p ≫ t = p ≫ t ≫ p + (A.G (pos i)).map (X.f i i M) ≫
      X.r i ((A.G (pos i)).obj M) ≫ (A.G (pos i)).map (X.g i i M) := by
    have e₁' : t ≫ p = q ≫ p + q ≫ t := sub_eq_iff_eq_add.1 e₁
    rw [reassoc_of% h₂, h₄, reassoc_of% e₁', e₁']
    simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_neg, Category.assoc,
      hA.cross_cross_self i hQ0, t, Limits.comp_zero, add_zero]
    simp only [reassoc_of% hqp]
    abel
  have s₂ : t ≫ (A.G (pos i)).map (X.f i i M) ≫ X.r i ((A.G (pos i)).obj M) =
      p ≫ t ≫ (A.G (pos i)).map (X.f i i M) + (A.G (pos i)).map (X.f i i M) ≫
        X.r i ((A.G (pos i)).obj M) ≫ (A.G (pos i)).map (X.r' i M) := by
    rw [reassoc_of% h₂, h₃, h₂, reassoc_of% e₂, Preadditive.sub_comp]
    simp only [Preadditive.comp_neg, Category.assoc, reassoc_of% hqp]
    abel
  rw [reassoc_of% s₁, reassoc_of% s₂, reassoc_of% (h.left.hex_f i i i M)]
  simp only [Preadditive.add_comp, Category.assoc]
  abel

include hA in
/-- The braid relation on the block `A A B`. -/
theorem Blocks.braid₁₁₂ (h : IsMixing Q X) (hQ0 : ∀ i, Q i i = 0) (hl : i = l → i = j) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos j)) (T.incl₂ (pos l)) M ≫ braidLeft S i j l M =
      blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos j)) (T.incl₂ (pos l)) M ≫
        braidRight S i j l M := by
  by_cases hil : i = l
  · obtain rfl := hl hil
    subst hil
    exact T.braid₁₁₂_self hA i M h (hQ0 i)
  · by_cases hjl : j = l
    · subst hjl
      exact T.braid₁₁₂_right h.left hA i j M hil
    · exact T.braid₁₁₂_distinct h.left i j l M hil hjl

end Canon.TwoKacMoody.Action

end
