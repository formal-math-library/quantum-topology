import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.BlockABA

/-!
# The braid relations on the block `B A A`

In a sum of two mixed actions the braid relations hold on the block of three upward strands whose
two right strands belong to the first action and whose left strand belongs to the second.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.TwoKacMoody.Action

open SignedIndex MixedCrossings

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u} {A B S : Action k D I} {X : MixedCrossings A B}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- The outer difference passes through a swap of the left pair. -/
lemma IsMixing.dotSubOuter_g (h : IsMixing Q X) (i j : I) (M : D) :
    dotSubOuter B A A i j M ≫ X.g i j ((A.G (pos i)).obj M) =
      X.g i j ((A.G (pos i)).obj M) ≫ (A.G (pos j)).map (dotSub B A i M) := by
  rw [Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub]
  exact congrArg₂ (· - ·) (h.right.dot_left i j _) ((X.swap₂₁ i j).naturality _)

/-- The left difference passes through a crossing of the two right strands. -/
lemma IsQuiverHecke.dotSub_map_cross (hA : A.IsQuiverHecke Q) (i j : I) (M : D) (hij : i ≠ j) :
    dotSub B A i ((A.G (pos j)).obj M) ≫ (B.G (pos i)).map (A.crossApp i j M) =
      (B.G (pos i)).map (A.crossApp i j M) ≫ dotSubOuter B A A i j M := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub, ← Functor.map_comp, ← Functor.map_comp,
    hA.dotSlide_left i j hij]
  exact congrArg₂ (· - ·) ((B.dot i).naturality _).symm rfl

variable (T : Blocks X S) (h : IsMixing Q X) (hA : A.IsQuiverHecke Q)
  (hQ : ∀ i j, rename (Equiv.swap 0 1) (Q i j) = Q j i) (i j l : I) (M : D)

include h

lemma Blocks.braid₂₁₁_distinct (hij : i ≠ j) (hil : i ≠ l) :
    blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos j)) (T.incl₁ (pos l)) M ≫ braidLeft S i j l M =
      blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos j)) (T.incl₁ (pos l)) M ≫
        braidRight S i j l M := by
  simp only [braidLeft, braidRight, T.outer₂₁_of_ne_assoc hij, T.inner₂₁_of_ne_assoc _ hil,
    T.outer₁₁, T.inner₁₁_assoc, T.outer₂₁_of_ne_assoc hil, T.inner₂₁_of_ne _ hij]
  exact h.left.hex_g i j l M =≫ _ |> (by simpa only [Category.assoc] using ·)

include hA

lemma Blocks.braid₂₁₁_left (hil : i ≠ l) :
    blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos i)) (T.incl₁ (pos l)) M ≫ braidLeft S i i l M =
      blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos i)) (T.incl₁ (pos l)) M ≫
        braidRight S i i l M := by
  simp only [braidLeft, braidRight, T.outer₂₁_self_assoc, T.inner₂₁_of_ne_assoc _ hil,
    T.inner₁₁_assoc, Preadditive.comp_add, Preadditive.add_comp, Category.assoc, T.outer₁₁,
    T.outer₂₁_of_ne hil, T.outer₂₁_of_ne_assoc hil, T.inner₂₁_self]
  have key : X.r' i ((A.G (pos l)).obj M) ≫
      ((B.G (pos i)).map (A.crossApp i l M) ≫ X.g i l ((A.G (pos i)).obj M)) =
      ((B.G (pos i)).map (A.crossApp i l M) ≫ X.g i l ((A.G (pos i)).obj M)) ≫
        (A.G (pos l)).map (X.r' i M) := by
    refine inv_intertwine (x := dotSub B A i ((A.G (pos l)).obj M))
      (y := (A.G (pos l)).map (dotSub B A i M)) ?_ (h.right.stay_dotSub i _) ?_
    · rw [reassoc_of% hA.dotSub_map_cross i l M hil, h.dotSubOuter_g, Category.assoc]
    · rw [← Functor.map_comp]
      exact (congrArg _ (h.right.dotSub_stay i M)).trans (CategoryTheory.Functor.map_id _ _)
  exact congrArg₂ (· + ·) (by simpa only [Category.assoc] using key =≫ _)
    (h.left.hex_g i i l M =≫ _ |> (by simpa only [Category.assoc] using ·))

include hQ in
lemma Blocks.braid₂₁₁_difference (hij : i ≠ j) :
    blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos j)) (T.incl₁ (pos i)) M ≫
        (braidLeft S i j i M - braidRight S i j i M) =
      evalDiff₃ B A A (Q i j) i j M ≫
        blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos j)) (T.incl₁ (pos i)) M := by
  simp only [braidLeft, braidRight, Preadditive.comp_sub, T.outer₂₁_of_ne_assoc hij,
    T.inner₂₁_self_assoc, T.inner₁₁_assoc, Preadditive.comp_add, Preadditive.add_comp,
    Category.assoc, T.outer₁₁, T.outer₁₂_of_ne hij.symm, T.outer₂₁_self_assoc, T.inner₁₁,
    T.inner₂₁_of_ne _ hij]
  have : IsIso (dotSubOuter B A A i j M) := h.right.isIso_dotSubOuter₂ i j M
  set q := inv (dotSubOuter B A A i j M)
  have h₁ : X.g i j ((A.G (pos i)).obj M) ≫ (A.G (pos j)).map (X.r' i M) =
      q ≫ X.g i j ((A.G (pos i)).obj M) := by
    refine (inv_intertwine (h.dotSubOuter_g i j M) (IsIso.inv_hom_id _) ?_).symm
    rw [← Functor.map_comp]
    exact (congrArg _ (h.right.dotSub_stay i M)).trans (CategoryTheory.Functor.map_id _ _)
  have h₂ : (B.G (pos i)).map (A.crossApp j i M) ≫ X.r' i ((A.G (pos j)).obj M) =
      q ≫ (B.G (pos i)).map (A.crossApp j i M) :=
    (inv_intertwine (hA.dotSubOuter_map_cross j i M hij.symm) (IsIso.inv_hom_id _)
      (h.right.dotSub_stay i _)).symm
  have key : evalDiff₃ B A A (Q i j) i j M =
      q ≫ (X.g i j ((A.G (pos i)).obj M) ≫ X.f j i ((A.G (pos i)).obj M) -
        (B.G (pos i)).map (A.crossApp j i M ≫ A.crossApp i j M)) := by
    rw [hA.cross_square, show X.g i j ((A.G (pos i)).obj M) ≫ X.f j i ((A.G (pos i)).obj M) = _
      from h.right.square_of_ne i j hij _, ← hQ i j, ← evalPair₂_self, ← dotSubOuter_evalDiff₃,
      IsIso.inv_hom_id_assoc]
  rw [key, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% (h.left.hex_g i j i M)]
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, Functor.map_comp]
  abel

lemma Blocks.braid₂₁₁_self (hQ0 : Q i i = 0) :
    blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos i)) (T.incl₁ (pos i)) M ≫ braidLeft S i i i M =
      blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos i)) (T.incl₁ (pos i)) M ≫
        braidRight S i i i M := by
  simp only [braidLeft, braidRight, T.outer₂₁_self_assoc, T.inner₂₁_self_assoc,
    T.inner₁₁_assoc, Preadditive.comp_add, Preadditive.add_comp, Category.assoc, T.outer₁₁,
    T.outer₁₂_self, T.outer₂₁_self, T.inner₁₁, T.inner₂₁_self]
  have : IsIso (dotSubOuter B A A i i M) := h.right.isIso_dotSubOuter₂ i i M
  set q := inv (dotSubOuter B A A i i M)
  set b := X.r' i ((A.G (pos i)).obj M)
  set t := (B.G (pos i)).map (A.crossApp i i M)
  have hb : b ≫ q = q ≫ b := by
    refine inv_intertwine (x := dotSub B A i ((A.G (pos i)).obj M)) ?_
      (h.right.stay_dotSub i _) (h.right.dotSub_stay i _)
    refine (inv_intertwine (P := dotSub B A i ((A.G (pos i)).obj M)) ?_ (IsIso.inv_hom_id _)
      (IsIso.hom_inv_id _)).symm
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, (B.dot i).naturality,
      ← Functor.map_comp, (A.dot i).naturality]
    abel
  have e₁ : t ≫ b - q ≫ t = q ≫ b :=
    inv_commutator (hA.map_commutator i M) (IsIso.inv_hom_id _) (h.right.dotSub_stay i _)
  have e₂ : b ≫ t = t ≫ q + b ≫ q := by
    have e : dotSub B A i ((A.G (pos i)).obj M) ≫ (-t) -
        (-t) ≫ dotSubOuter B A A i i M = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_id, ← hA.nilHecke_left i M, Functor.map_sub,
        Functor.map_comp, Functor.map_comp]
      simp only [t, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_neg,
        Preadditive.neg_comp, (B.dot i).naturality]
      abel
    have e' := inv_commutator e (h.right.stay_dotSub i _) (IsIso.hom_inv_id _)
    rw [Preadditive.neg_comp, Preadditive.comp_neg, sub_neg_eq_add, neg_add_eq_sub,
      sub_eq_iff_eq_add] at e'
    exact e'.trans (add_comm _ _)
  have h₁ : (A.G (pos i)).map (X.r' i M) ≫ X.f i i ((A.G (pos i)).obj M) =
      X.f i i ((A.G (pos i)).obj M) ≫ q := by
    refine inv_intertwine (h.map_dotSub_f i i M) ?_ (IsIso.hom_inv_id _)
    rw [← Functor.map_comp]
    exact (congrArg _ (h.right.stay_dotSub i M)).trans (CategoryTheory.Functor.map_id _ _)
  have h₂ : X.g i i ((A.G (pos i)).obj M) ≫ (A.G (pos i)).map (X.r' i M) =
      q ≫ X.g i i ((A.G (pos i)).obj M) := by
    refine (inv_intertwine (h.dotSubOuter_g i i M) (IsIso.inv_hom_id _) ?_).symm
    rw [← Functor.map_comp]
    exact (congrArg _ (h.right.dotSub_stay i M)).trans (CategoryTheory.Functor.map_id _ _)
  have hgf : X.g i i ((A.G (pos i)).obj M) ≫ X.f i i ((A.G (pos i)).obj M) = -(b ≫ b) :=
    h.right.square_self i _
  have hgr : X.g i i ((A.G (pos i)).obj M) ≫ X.r i ((A.G (pos i)).obj M) =
      -(b ≫ X.g i i ((A.G (pos i)).obj M)) :=
    (neg_eq_iff_eq_neg.2 (h.symm.stay_f i _)).symm
  have ht : t ≫ t = 0 := by
    rw [← Functor.map_comp, hA.cross_cross_self i hQ0, Functor.map_zero]
  have s₁ : b ≫ t ≫ b + X.g i i ((A.G (pos i)).obj M) ≫ (A.G (pos i)).map (X.r' i M) ≫
      X.f i i ((A.G (pos i)).obj M) = t ≫ b ≫ t := by
    rw [h₁, reassoc_of% hgf, sub_eq_iff_eq_add.1 e₁, reassoc_of% (sub_eq_iff_eq_add.1 e₁)]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
      ht, Limits.comp_zero, add_zero, reassoc_of% hb, hb]
    abel
  have s₂ : b ≫ t ≫ X.g i i ((A.G (pos i)).obj M) + X.g i i ((A.G (pos i)).obj M) ≫
      (A.G (pos i)).map (X.r' i M) ≫ X.r i ((A.G (pos i)).obj M) =
      t ≫ X.g i i ((A.G (pos i)).obj M) ≫ (A.G (pos i)).map (X.r' i M) := by
    rw [reassoc_of% h₂, hgr, h₂, reassoc_of% e₂]
    simp only [Preadditive.comp_neg, Preadditive.add_comp, Category.assoc, reassoc_of% hb]
    abel
  have a₁ := s₁ =≫ blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos i)) (T.incl₁ (pos i)) M
  have a₂ := s₂ =≫ blockIn₃ (T.incl₁ (pos i)) (T.incl₂ (pos i)) (T.incl₁ (pos i)) M
  have a₃ := h.left.hex_g i i i M =≫
    blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos i)) (T.incl₂ (pos i)) M
  simp only [Preadditive.add_comp, Category.assoc] at a₁ a₂ a₃
  linear_combination (norm := abel) a₁ + a₂ + a₃

/-- The braid relation on the block `B A A`. -/
theorem Blocks.braid₂₁₁ (hQ0 : ∀ i, Q i i = 0) (hl : i = l → i = j) :
    blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos j)) (T.incl₁ (pos l)) M ≫ braidLeft S i j l M =
      blockIn₃ (T.incl₂ (pos i)) (T.incl₁ (pos j)) (T.incl₁ (pos l)) M ≫
        braidRight S i j l M := by
  by_cases hil : i = l
  · obtain rfl := hl hil
    subst hil
    exact T.braid₂₁₁_self h hA i M (hQ0 i)
  · by_cases hij : i = j
    · subst hij
      exact T.braid₂₁₁_left h hA i l M hil
    · exact T.braid₂₁₁_distinct h i j l M hij hil

end Canon.TwoKacMoody.Action

end
