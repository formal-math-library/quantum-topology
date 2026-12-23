import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.BlockAAB

/-!
# The braid relations on the block `A B A`

In a sum of two mixed actions the braid relations hold on the block of three upward strands whose
outer strands belong to the first action and whose middle strand belongs to the second.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody.Action

open SignedIndex MixedCrossings

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u} {A B S : Action k D I} {X : MixedCrossings A B}
  {Q : I → I → MvPolynomial (Fin 2) k}

namespace IsMixing

variable (h : IsMixing Q X) (i j : I) (M : D)

include h

/-- The difference of the left pair passes through a swap of the right pair. -/
lemma dotSub_map_g :
    dotSub A B i ((A.G (pos j)).obj M) ≫ (A.G (pos i)).map (X.g i j M) =
      (A.G (pos i)).map (X.g i j M) ≫ dotSubOuter A A B i j M := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg₂ (· - ·) ((A.dot i).naturality _).symm
    (congrArg _ (h.right.dot_left i j M))

/-- The difference of the right pair passes through a swap of the left pair. -/
lemma map_dotSub_f :
    (A.G (pos i)).map (dotSub B A j M) ≫ X.f i j ((A.G (pos j)).obj M) =
      X.f i j ((A.G (pos j)).obj M) ≫ dotSubOuter B A A j i M := by
  rw [Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, h.left.dot_right]
  exact congrArg₂ (· - ·) rfl ((X.swap₁₂ i j).naturality _)

end IsMixing

namespace IsQuiverHecke

variable (hA : A.IsQuiverHecke Q) (i j : I) (M : D)

include hA

lemma dotSubOuter_map_cross (hij : i ≠ j) :
    dotSubOuter B A A j i M ≫ (B.G (pos j)).map (A.crossApp i j M) =
      (B.G (pos j)).map (A.crossApp i j M) ≫ dotSub B A j ((A.G (pos i)).obj M) := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub, ← Functor.map_comp, ← Functor.map_comp,
    hA.dotSlide_right i j hij]
  exact congrArg₂ (· - ·) ((B.dot j).naturality _).symm rfl

lemma map_commutator :
    dotSubOuter B A A i i M ≫ (B.G (pos i)).map (A.crossApp i i M) -
      (B.G (pos i)).map (A.crossApp i i M) ≫ dotSub B A i ((A.G (pos i)).obj M) = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_id, ← hA.nilHecke_right i M, Functor.map_sub, Functor.map_comp,
    Functor.map_comp, Preadditive.sub_comp, Preadditive.comp_sub, (B.dot i).naturality]
  abel

end IsQuiverHecke

variable (T : Blocks X S) (h : IsMixing Q X) (hA : A.IsQuiverHecke Q) (i j l : I) (M : D)

include h

lemma Blocks.braid₁₂₁_distinct (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos j)) (T.incl₁ (pos l)) M ≫ braidLeft S i j l M =
      blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos j)) (T.incl₁ (pos l)) M ≫
        braidRight S i j l M := by
  simp only [braidLeft, braidRight, T.outer₁₂_of_ne_assoc hij, T.inner₁₁_assoc,
    T.outer₂₁_of_ne hjl, T.inner₂₁_of_ne_assoc _ hjl, T.outer₁₁_assoc, T.inner₁₂_of_ne _ hij]
  exact h.left.middle_of_ne i j l hil M =≫ _ |> (by simpa only [Category.assoc] using ·)

lemma Blocks.braid₁₂₁_difference (hij : i ≠ j) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos j)) (T.incl₁ (pos i)) M ≫
        (braidLeft S i j i M - braidRight S i j i M) =
      evalDiff₃ A B A (Q i j) i j M ≫
        blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos j)) (T.incl₁ (pos i)) M := by
  simp only [braidLeft, braidRight, Preadditive.comp_sub, T.outer₁₂_of_ne_assoc hij,
    T.inner₁₁_assoc, T.outer₂₁_of_ne hij.symm, T.inner₂₁_of_ne_assoc _ hij.symm, T.outer₁₁_assoc,
    T.inner₁₂_of_ne _ hij]
  rw [← h.left.middle_difference i j hij M]
  simp only [Preadditive.sub_comp, Category.assoc]

include hA

lemma Blocks.braid₁₂₁_left (hil : i ≠ l) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos i)) (T.incl₁ (pos l)) M ≫ braidLeft S i i l M =
      blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos i)) (T.incl₁ (pos l)) M ≫
        braidRight S i i l M := by
  simp only [braidLeft, braidRight, T.outer₁₂_self_assoc, T.inner₂₁_of_ne_assoc _ hil,
    T.inner₁₁_assoc, Preadditive.comp_add, Preadditive.add_comp, Category.assoc, T.outer₁₁,
    T.outer₂₁_of_ne hil, T.outer₁₁_assoc, T.inner₁₂_self]
  have key : X.r i ((A.G (pos l)).obj M) ≫
      ((A.G (pos i)).map (X.g i l M) ≫ A.crossApp i l ((B.G (pos i)).obj M)) =
      ((A.G (pos i)).map (X.g i l M) ≫ A.crossApp i l ((B.G (pos i)).obj M)) ≫
        (A.G (pos l)).map (X.r i M) := by
    refine inv_intertwine (x := dotSub A B i ((A.G (pos l)).obj M)) ?_ (h.left.stay_dotSub i _) ?_
      (y := (A.G (pos l)).map (dotSub A B i M))
    · rw [reassoc_of% h.dotSub_map_g i l M, hA.dotSubOuter_cross i l M hil, Category.assoc]
    · rw [← Functor.map_comp, h.left.dotSub_stay, CategoryTheory.Functor.map_id]
  exact congrArg₂ (· + ·) (by simpa only [Category.assoc] using key =≫ _)
    (h.left.middle_of_ne i i l hil M =≫ _ |> (by simpa only [Category.assoc] using ·))

lemma Blocks.braid₁₂₁_right (hij : i ≠ j) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos j)) (T.incl₁ (pos j)) M ≫ braidLeft S i j j M =
      blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos j)) (T.incl₁ (pos j)) M ≫
        braidRight S i j j M := by
  simp only [braidLeft, braidRight, T.outer₁₂_of_ne_assoc hij, T.inner₁₁_assoc, T.outer₂₁_self,
    T.inner₂₁_self_assoc, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    T.outer₁₁_assoc, T.inner₁₂_of_ne _ hij, T.inner₁₁]
  have key : (A.G (pos i)).map (X.r' j M) ≫
      (X.f i j ((A.G (pos j)).obj M) ≫ (B.G (pos j)).map (A.crossApp i j M)) =
      (X.f i j ((A.G (pos j)).obj M) ≫ (B.G (pos j)).map (A.crossApp i j M)) ≫
        X.r' j ((A.G (pos i)).obj M) := by
    refine inv_intertwine (x := (A.G (pos i)).map (dotSub B A j M)) ?_ ?_ (h.right.dotSub_stay j _)
    · rw [reassoc_of% h.map_dotSub_f i j M, hA.dotSubOuter_map_cross i j M hij, Category.assoc]
    · rw [← Functor.map_comp]
      exact (congrArg _ (h.right.stay_dotSub j M)).trans (CategoryTheory.Functor.map_id _ _)
  exact congrArg₂ (· + ·) (by simpa only [Category.assoc] using (key =≫ _).symm)
    (h.left.middle_of_ne i j j hij M =≫ _ |> (by simpa only [Category.assoc] using ·))

lemma Blocks.braid₁₂₁_self :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos i)) (T.incl₁ (pos i)) M ≫ braidLeft S i i i M =
      blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos i)) (T.incl₁ (pos i)) M ≫
        braidRight S i i i M := by
  simp only [braidLeft, braidRight, T.inner₂₁_self_assoc,
    T.inner₁₁_assoc, Preadditive.comp_add, Preadditive.add_comp, Category.assoc, T.outer₁₁,
    T.outer₂₁_self, T.outer₁₂_self, T.outer₁₁_assoc, T.inner₁₂_self, T.outer₁₂_self_assoc,
    T.inner₁₁, T.inner₂₁_self]
  have : IsIso (dotSubOuter A A B i i M) := h.left.isIso_dotSubOuter₁ i i M
  have : IsIso (dotSubOuter B A A i i M) := h.right.isIso_dotSubOuter₂ i i M
  set t := A.crossApp i i ((B.G (pos i)).obj M)
  set q := inv (dotSubOuter A A B i i M)
  set q' := inv (dotSubOuter B A A i i M)
  set p := (A.G (pos i)).map (X.r i M)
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
  have h₁ : X.r i ((A.G (pos i)).obj M) ≫ (A.G (pos i)).map (X.g i i M) =
      (A.G (pos i)).map (X.g i i M) ≫ q :=
    inv_intertwine (h.dotSub_map_g i i M) (h.left.stay_dotSub i _) (IsIso.hom_inv_id _)
  have h₂ : (A.G (pos i)).map (X.r' i M) ≫ (A.G (pos i)).map (X.g i i M) =
      -((A.G (pos i)).map (X.g i i M) ≫ p) := by
    rw [← Functor.map_comp]
    refine (congrArg _ (h.symm.stay_f i M)).trans ?_
    rw [Functor.map_neg, Functor.map_comp]
    rfl
  have s₁ : X.r i ((A.G (pos i)).obj M) ≫ (A.G (pos i)).map (X.g i i M) ≫ t =
      (A.G (pos i)).map (X.r' i M) ≫ X.r i ((A.G (pos i)).obj M) ≫
          (A.G (pos i)).map (X.g i i M) +
        (A.G (pos i)).map (X.g i i M) ≫ t ≫ p := by
    rw [reassoc_of% h₁, h₁, reassoc_of% h₂, sub_eq_iff_eq_add.1 e₁, hqp]
    simp only [Preadditive.comp_add, Preadditive.neg_comp, Category.assoc]
    abel
  have hr : X.r' i ((A.G (pos i)).obj M) ≫ q' = q' ≫ X.r' i ((A.G (pos i)).obj M) := by
    refine inv_intertwine (x := dotSub B A i ((A.G (pos i)).obj M)) ?_
      (h.right.stay_dotSub i _) (h.right.dotSub_stay i _)
    refine (inv_intertwine (P := dotSub B A i ((A.G (pos i)).obj M)) ?_ (IsIso.inv_hom_id _)
      (IsIso.hom_inv_id _)).symm
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, (B.dot i).naturality,
      ← Functor.map_comp, (A.dot i).naturality]
    abel
  have e₂ : (B.G (pos i)).map (A.crossApp i i M) ≫ X.r' i ((A.G (pos i)).obj M) -
      q' ≫ (B.G (pos i)).map (A.crossApp i i M) = q' ≫ X.r' i ((A.G (pos i)).obj M) :=
    inv_commutator (hA.map_commutator i M) (IsIso.inv_hom_id _) (h.right.dotSub_stay i _)
  have h₃ : (A.G (pos i)).map (X.r' i M) ≫ X.f i i ((A.G (pos i)).obj M) =
      X.f i i ((A.G (pos i)).obj M) ≫ q' := by
    refine inv_intertwine (h.map_dotSub_f i i M) ?_ (IsIso.hom_inv_id _)
    rw [← Functor.map_comp]
    exact (congrArg _ (h.right.stay_dotSub i M)).trans (CategoryTheory.Functor.map_id _ _)
  have s₂ : X.r i ((A.G (pos i)).obj M) ≫ (A.G (pos i)).map (X.r' i M) ≫
        X.f i i ((A.G (pos i)).obj M) +
      X.f i i ((A.G (pos i)).obj M) ≫ (B.G (pos i)).map (A.crossApp i i M) ≫
        X.r' i ((A.G (pos i)).obj M) =
      (A.G (pos i)).map (X.r' i M) ≫ X.f i i ((A.G (pos i)).obj M) ≫
        (B.G (pos i)).map (A.crossApp i i M) := by
    rw [reassoc_of% h₃, h₃, reassoc_of% (h.stay_f i ((A.G (pos i)).obj M)),
      sub_eq_iff_eq_add.1 e₂, ← hr]
    simp only [Preadditive.comp_add, Preadditive.neg_comp, Category.assoc]
    abel
  have s₃ := sub_eq_sub_iff_add_eq_add.1 (h.left.middle_self i M)
  have a₁ := s₁ =≫ blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos i)) (T.incl₂ (pos i)) M
  have a₂ := s₂ =≫ blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos i)) (T.incl₁ (pos i)) M
  have a₃ := s₃ =≫ blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos i)) (T.incl₁ (pos i)) M
  simp only [Preadditive.add_comp, Category.assoc] at a₁ a₂ a₃
  linear_combination (norm := abel) a₁ + a₂ + a₃

/-- The braid relation on the block `A B A`. -/
theorem Blocks.braid₁₂₁ (hl : i = l → i = j) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos j)) (T.incl₁ (pos l)) M ≫ braidLeft S i j l M =
      blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos j)) (T.incl₁ (pos l)) M ≫
        braidRight S i j l M := by
  by_cases hil : i = l
  · obtain rfl := hl hil
    subst hil
    exact T.braid₁₂₁_self h hA i M
  · by_cases hij : i = j
    · subst hij
      exact T.braid₁₂₁_left h hA i l M hil
    · by_cases hjl : j = l
      · subst hjl
        exact T.braid₁₂₁_right h hA i j M hij
      · exact T.braid₁₂₁_distinct h i j l M hij hjl hil

end Canon.TwoKacMoody.Action

end
