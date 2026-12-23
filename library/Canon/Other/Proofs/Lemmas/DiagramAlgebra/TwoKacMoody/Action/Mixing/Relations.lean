import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.BlockBAA

/-!
# The quiver Hecke relations for a sum of two mixed actions

If two actions satisfy the quiver Hecke relations and are mixed by lawful crossings, their sum
satisfies the quiver Hecke relations.

## Main statements

* `Canon.TwoKacMoody.Action.Blocks.isQuiverHecke`: the relations hold in the sum.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.TwoKacMoody.Action

open SignedIndex MixedCrossings

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u} {A B S : Action k D I}

section dots

variable {P P' Pl : Action k D I} {i j : I} (a : P.G (pos i) ⟶ S.G (pos i))
  (b : P'.G (pos j) ⟶ S.G (pos j)) (c : Pl.G (pos i) ⟶ S.G (pos i))

/-- Powers of dots pass through a map that commutes with the dots. -/
lemma app_dotPow (ha : ∀ N, a.app N ≫ (S.dot i).app N = (P.dot i).app N ≫ a.app N) (n : ℕ)
    (M : D) : a.app M ≫ (S.dotPow i n).app M = (P.dotPow i n).app M ≫ a.app M := by
  induction n with
  | zero => simp [dotPow_zero]
  | succ n ih => rw [dotPow_succ_app, dotPow_succ_app, reassoc_of% ih, ha, Category.assoc]

variable (ha : ∀ N, a.app N ≫ (S.dot i).app N = (P.dot i).app N ≫ a.app N)
  (hb : ∀ N, b.app N ≫ (S.dot j).app N = (P'.dot j).app N ≫ b.app N)

include ha hb

/-- A polynomial in two dots on a block. -/
lemma blockIn₂_evalTwo (p : MvPolynomial (Fin 2) k) (M : D) :
    blockIn₂ a b M ≫ S.evalTwo p i j M = evalPair₂ P P' p i j M ≫ blockIn₂ a b M := by
  simp only [evalTwo, evalPair₂, Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul,
    Linear.smul_comp]
  refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
  rw [reassoc_of% blockIn₂_outer (app_dotPow a ha (m 0)) b M,
    blockIn₂_map a (app_dotPow b hb (m 1) M), Category.assoc]

/-- A divided difference on a block. -/
lemma blockIn₃_evalDiff (hc : ∀ N, c.app N ≫ (S.dot i).app N = (Pl.dot i).app N ≫ c.app N)
    (p : MvPolynomial (Fin 2) k) (M : D) :
    blockIn₃ a b c M ≫ S.evalDiff p i j M = evalDiff₃ P P' Pl p i j M ≫ blockIn₃ a b c M := by
  simp only [evalDiff, evalDiff₃, Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul,
    Linear.smul_comp]
  refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
  simp only [Category.assoc]
  rw [reassoc_of% blockIn₃_map_outer (app_dotPow a ha n) b c M,
    reassoc_of% blockIn₃_map a (blockIn₂_map b (app_dotPow c hc (m 0 - 1 - n) M)),
    blockIn₃_map a (blockIn₂_outer (app_dotPow b hb (m 1)) c M)]

end dots

variable {X : MixedCrossings A B} {Q : I → I → MvPolynomial (Fin 2) k} (T : Blocks X S)
  (h : IsMixing Q X) (hA : A.IsQuiverHecke Q) (hB : B.IsQuiverHecke Q)
  (hQ : ∀ i j, rename (Equiv.swap 0 1) (Q i j) = Q j i) (hQ0 : ∀ i, Q i i = 0)

namespace Blocks

include T in
lemma ext₂ (i j : I) {M N : D} {φ ψ : (S.G (pos i)).obj ((S.G (pos j)).obj M) ⟶ N}
    (h₁₁ : blockIn₂ (T.incl₁ _) (T.incl₁ _) M ≫ φ = blockIn₂ (T.incl₁ _) (T.incl₁ _) M ≫ ψ)
    (h₁₂ : blockIn₂ (T.incl₁ _) (T.incl₂ _) M ≫ φ = blockIn₂ (T.incl₁ _) (T.incl₂ _) M ≫ ψ)
    (h₂₁ : blockIn₂ (T.incl₂ _) (T.incl₁ _) M ≫ φ = blockIn₂ (T.incl₂ _) (T.incl₁ _) M ≫ ψ)
    (h₂₂ : blockIn₂ (T.incl₂ _) (T.incl₂ _) M ≫ φ = blockIn₂ (T.incl₂ _) (T.incl₂ _) M ≫ ψ) :
    φ = ψ := by
  refine T.ext_map (pos i) (𝟭 D) (T.ext_map (pos j) (A.G (pos i)) ?_ ?_)
    (T.ext_map (pos j) (B.G (pos i)) ?_ ?_)
  · simpa [blockIn₂] using h₁₁
  · simpa [blockIn₂] using h₁₂
  · simpa [blockIn₂] using h₂₁
  · simpa [blockIn₂] using h₂₂

include T in
lemma ext₃ (i j l : I) {M N : D}
    {φ ψ : (S.G (pos i)).obj ((S.G (pos j)).obj ((S.G (pos l)).obj M)) ⟶ N}
    (h : ∀ a ∈ [⟨A, T.incl₁ (pos i)⟩, (⟨B, T.incl₂ (pos i)⟩ :
        (P : Action k D I) × (P.G (pos i) ⟶ S.G (pos i)))],
      ∀ b ∈ [⟨A, T.incl₁ (pos j)⟩, (⟨B, T.incl₂ (pos j)⟩ :
        (P : Action k D I) × (P.G (pos j) ⟶ S.G (pos j)))],
      ∀ c ∈ [⟨A, T.incl₁ (pos l)⟩, (⟨B, T.incl₂ (pos l)⟩ :
        (P : Action k D I) × (P.G (pos l) ⟶ S.G (pos l)))],
      blockIn₃ a.2 b.2 c.2 M ≫ φ = blockIn₃ a.2 b.2 c.2 M ≫ ψ) : φ = ψ := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, ⟨h₅, h₆⟩, h₇, h₈⟩ := h
  refine T.ext_map (pos i) (𝟭 D) (T.ext_map (pos j) (A.G (pos i))
    (T.ext_map (pos l) (A.G (pos j) ⋙ A.G (pos i)) ?_ ?_)
    (T.ext_map (pos l) (B.G (pos j) ⋙ A.G (pos i)) ?_ ?_)) (T.ext_map (pos j) (B.G (pos i))
    (T.ext_map (pos l) (A.G (pos j) ⋙ B.G (pos i)) ?_ ?_)
    (T.ext_map (pos l) (B.G (pos j) ⋙ B.G (pos i)) ?_ ?_))
  · simpa only [Functor.comp_map, Functor.id_map, blockIn₃, blockIn₂, Functor.map_comp,
      Category.assoc] using h₁
  · simpa only [Functor.comp_map, Functor.id_map, blockIn₃, blockIn₂, Functor.map_comp,
      Category.assoc] using h₂
  · simpa only [Functor.comp_map, Functor.id_map, blockIn₃, blockIn₂, Functor.map_comp,
      Category.assoc] using h₃
  · simpa only [Functor.comp_map, Functor.id_map, blockIn₃, blockIn₂, Functor.map_comp,
      Category.assoc] using h₄
  · simpa only [Functor.comp_map, Functor.id_map, blockIn₃, blockIn₂, Functor.map_comp,
      Category.assoc] using h₅
  · simpa only [Functor.comp_map, Functor.id_map, blockIn₃, blockIn₂, Functor.map_comp,
      Category.assoc] using h₆
  · simpa only [Functor.comp_map, Functor.id_map, blockIn₃, blockIn₂, Functor.map_comp,
      Category.assoc] using h₇
  · simpa only [Functor.comp_map, Functor.id_map, blockIn₃, blockIn₂, Functor.map_comp,
      Category.assoc] using h₈

include hA in
lemma braid₁₁₁ (i j l : I) (hl : i = l → i = j) (M : D) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos j)) (T.incl₁ (pos l)) M ≫ braidLeft S i j l M =
      blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos j)) (T.incl₁ (pos l)) M ≫
        braidRight S i j l M := by
  simp only [braidLeft, braidRight, T.outer₁₁_assoc, T.inner₁₁_assoc, T.outer₁₁, T.inner₁₁]
  exact hA.braid i j l hl M =≫ _ |> (by simpa only [Category.assoc] using ·)

include hA in
lemma braid_difference₁₁₁ (i j : I) (hij : i ≠ j) (M : D) :
    blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos j)) (T.incl₁ (pos i)) M ≫
        (braidLeft S i j i M - braidRight S i j i M) =
      evalDiff₃ A A A (Q i j) i j M ≫
        blockIn₃ (T.incl₁ (pos i)) (T.incl₁ (pos j)) (T.incl₁ (pos i)) M := by
  simp only [braidLeft, braidRight, Preadditive.comp_sub, T.outer₁₁_assoc, T.inner₁₁_assoc,
    T.outer₁₁, T.inner₁₁, evalDiff₃_self]
  rw [← hA.braid_difference i j hij M]
  simp only [Preadditive.sub_comp, Category.assoc]

section square

variable (i j : I) (M : D)

include hA in
lemma square₁₁ :
    blockIn₂ (T.incl₁ (pos i)) (T.incl₁ (pos j)) M ≫ S.crossApp i j M ≫ S.crossApp j i M =
      evalPair₂ A A (Q i j) i j M ≫ blockIn₂ (T.incl₁ (pos i)) (T.incl₁ (pos j)) M := by
  rw [reassoc_of% T.cross₁₁ i j M, T.cross₁₁ j i M, evalPair₂_self, ← hA.cross_square,
    Category.assoc]

include h hQ0 in
lemma square₁₂ :
    blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos j)) M ≫ S.crossApp i j M ≫ S.crossApp j i M =
      evalPair₂ A B (Q i j) i j M ≫ blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos j)) M := by
  by_cases hij : i = j
  · subst hij
    rw [reassoc_of% T.cross₁₂_self i M, hQ0, evalPair₂, MvPolynomial.support_zero,
      Finset.sum_empty, Limits.zero_comp]
    simp only [Preadditive.add_comp, Category.assoc, T.cross₁₂_self, T.cross₂₁_self,
      Preadditive.comp_add, reassoc_of% h.left.square_self, reassoc_of% h.stay_f,
      Preadditive.neg_comp]
    abel
  · rw [reassoc_of% T.cross₁₂_of_ne i j hij M, T.cross₂₁_of_ne j i (Ne.symm hij) M,
      ← h.left.square_of_ne i j hij, Category.assoc]

lemma nilHecke₁₁ (hA : A.IsQuiverHecke Q) :
    blockIn₂ (T.incl₁ (pos i)) (T.incl₁ (pos i)) M ≫ (((S.dot i).app _ ≫ S.crossApp i i M) -
        S.crossApp i i M ≫ (S.G (pos i)).map ((S.dot i).app M)) =
      blockIn₂ (T.incl₁ (pos i)) (T.incl₁ (pos i)) M ∧
    blockIn₂ (T.incl₁ (pos i)) (T.incl₁ (pos i)) M ≫ ((S.crossApp i i M ≫ (S.dot i).app _) -
        (S.G (pos i)).map ((S.dot i).app M) ≫ S.crossApp i i M) =
      blockIn₂ (T.incl₁ (pos i)) (T.incl₁ (pos i)) M := by
  have d₁ := blockIn₂_outer (T.dot₁ i) (T.incl₁ (pos i)) M
  have d₂ := blockIn₂_map (T.incl₁ (pos i)) (T.dot₁ i M)
  constructor
  · rw [Preadditive.comp_sub, reassoc_of% d₁, T.cross₁₁, reassoc_of% T.cross₁₁ i i M, d₂]
    conv_rhs => rw [← Category.id_comp (blockIn₂ _ _ M), ← hA.nilHecke_left i M,
      Preadditive.sub_comp, Category.assoc, Category.assoc]
  · rw [Preadditive.comp_sub, reassoc_of% d₂, T.cross₁₁, reassoc_of% T.cross₁₁ i i M, d₁]
    conv_rhs => rw [← Category.id_comp (blockIn₂ _ _ M), ← hA.nilHecke_right i M,
      Preadditive.sub_comp, Category.assoc, Category.assoc]

lemma dot_blockIn₁₂ :
    blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos j)) M ≫ (S.dot i).app _ =
        (A.dot i).app _ ≫ blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos j)) M ∧
      blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos j)) M ≫ (S.G (pos i)).map ((S.dot j).app M) =
        (A.G (pos i)).map ((B.dot j).app M) ≫
          blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos j)) M :=
  ⟨blockIn₂_outer (T.dot₁ i) (T.incl₂ (pos j)) M, blockIn₂_map (T.incl₁ (pos i)) (T.dot₂ j M)⟩

include h in
lemma nilHecke₁₂ :
    blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos i)) M ≫ (((S.dot i).app _ ≫ S.crossApp i i M) -
        S.crossApp i i M ≫ (S.G (pos i)).map ((S.dot i).app M)) =
      blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos i)) M ∧
    blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos i)) M ≫ ((S.crossApp i i M ≫ (S.dot i).app _) -
        (S.G (pos i)).map ((S.dot i).app M) ≫ S.crossApp i i M) =
      blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos i)) M := by
  have hc : X.r i M ≫ (A.G (pos i)).map ((B.dot i).app M) =
      (A.G (pos i)).map ((B.dot i).app M) ≫ X.r i M :=
    inv_intertwine (P := (A.G (pos i)).map ((B.dot i).app M)) (x := dotSub A B i M)
      (by simp only [Preadditive.sub_comp, Preadditive.comp_sub, ← (A.dot i).naturality])
      (h.left.stay_dotSub i M) (h.left.dotSub_stay i M)
  have e : ∀ a b : (A.G (pos i)).obj ((B.G (pos i)).obj M) ⟶
      (A.G (pos i)).obj ((B.G (pos i)).obj M), a ≫ X.r i M - X.r i M ≫ b = 𝟙 _ →
      (a ≫ X.r i M) ≫ blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos i)) M -
        (X.r i M ≫ b) ≫ blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos i)) M =
      blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos i)) M := fun a b hab => by
    rw [← Preadditive.sub_comp, hab, Category.id_comp]
  obtain ⟨d₁, d₂⟩ := T.dot_blockIn₁₂ i i M
  obtain ⟨d₁', d₂'⟩ := T.symm.dot_blockIn₁₂ i i M
  change blockIn₂ (T.incl₂ (pos i)) (T.incl₁ (pos i)) M ≫ _ =
    _ ≫ blockIn₂ (T.incl₂ (pos i)) (T.incl₁ (pos i)) M at d₁' d₂'
  constructor
  · conv_rhs => rw [← e _ _ (by rw [hc, ← Preadditive.sub_comp]; exact h.left.dotSub_stay i M)]
    rw [Preadditive.comp_sub, reassoc_of% d₁, T.cross₁₂_self, reassoc_of% T.cross₁₂_self i M]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, d₂, d₂',
      reassoc_of% h.left.dot_left i i M]
    abel
  · conv_rhs => rw [← e _ _ (by rw [hc, ← Preadditive.sub_comp]; exact h.left.dotSub_stay i M)]
    rw [Preadditive.comp_sub, reassoc_of% d₂, T.cross₁₂_self, reassoc_of% T.cross₁₂_self i M]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, d₁, d₁',
      reassoc_of% h.left.dot_right i i M]
    rw [reassoc_of% (inv_intertwine (P := (A.dot i).app ((B.G (pos i)).obj M))
      (x := dotSub A B i M) (by
        simp only [Preadditive.sub_comp, Preadditive.comp_sub, (A.dot i).naturality])
      (h.left.stay_dotSub i M) (h.left.dotSub_stay i M)), reassoc_of% hc]
    abel

include h in
lemma dotSlide₁₂ (hij : i ≠ j) :
    blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos j)) M ≫ (S.dot i).app _ ≫ S.crossApp i j M =
        blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos j)) M ≫ S.crossApp i j M ≫
          (S.G (pos j)).map ((S.dot i).app M) ∧
      blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos j)) M ≫ (S.G (pos i)).map ((S.dot j).app M) ≫
          S.crossApp i j M =
        blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (pos j)) M ≫ S.crossApp i j M ≫
          (S.dot j).app _ := by
  obtain ⟨d₁, d₂⟩ := T.dot_blockIn₁₂ i j M
  obtain ⟨d₁', d₂'⟩ := T.symm.dot_blockIn₁₂ j i M
  change blockIn₂ (T.incl₂ (pos j)) (T.incl₁ (pos i)) M ≫ _ =
    _ ≫ blockIn₂ (T.incl₂ (pos j)) (T.incl₁ (pos i)) M at d₁' d₂'
  constructor
  · rw [reassoc_of% d₁, T.cross₁₂_of_ne i j hij, reassoc_of% T.cross₁₂_of_ne i j hij M, d₂',
      reassoc_of% h.left.dot_left i j M]
  · rw [reassoc_of% d₂, T.cross₁₂_of_ne i j hij, reassoc_of% T.cross₁₂_of_ne i j hij M, d₁',
      reassoc_of% h.left.dot_right i j M]

include hA in
lemma dotSlide₁₁ (hij : i ≠ j) :
    blockIn₂ (T.incl₁ (pos i)) (T.incl₁ (pos j)) M ≫ (S.dot i).app _ ≫ S.crossApp i j M =
        blockIn₂ (T.incl₁ (pos i)) (T.incl₁ (pos j)) M ≫ S.crossApp i j M ≫
          (S.G (pos j)).map ((S.dot i).app M) ∧
      blockIn₂ (T.incl₁ (pos i)) (T.incl₁ (pos j)) M ≫ (S.G (pos i)).map ((S.dot j).app M) ≫
          S.crossApp i j M =
        blockIn₂ (T.incl₁ (pos i)) (T.incl₁ (pos j)) M ≫ S.crossApp i j M ≫
          (S.dot j).app _ := by
  constructor
  · rw [reassoc_of% blockIn₂_outer (T.dot₁ i) (T.incl₁ (pos j)) M, T.cross₁₁,
      reassoc_of% T.cross₁₁ i j M, blockIn₂_map (T.incl₁ (pos j)) (T.dot₁ i M),
      reassoc_of% hA.dotSlide_left i j hij M]
  · rw [reassoc_of% blockIn₂_map (T.incl₁ (pos i)) (T.dot₁ j M), T.cross₁₁,
      reassoc_of% T.cross₁₁ i j M, blockIn₂_outer (T.dot₁ j) (T.incl₁ (pos i)) M,
      reassoc_of% hA.dotSlide_right i j hij M]

end square

include T h hA hB hQ hQ0 in
/-- The sum satisfies the quiver Hecke relations. -/
theorem isQuiverHecke : S.IsQuiverHecke Q where
  nilHecke_left i M := T.ext₂ i i
    ((T.nilHecke₁₁ i M hA).1.trans (Category.comp_id _).symm)
    ((T.nilHecke₁₂ h i M).1.trans (Category.comp_id _).symm)
    ((T.symm.nilHecke₁₂ h.symm i M).1.trans (Category.comp_id _).symm)
    ((T.symm.nilHecke₁₁ i M hB).1.trans (Category.comp_id _).symm)
  nilHecke_right i M := T.ext₂ i i
    ((T.nilHecke₁₁ i M hA).2.trans (Category.comp_id _).symm)
    ((T.nilHecke₁₂ h i M).2.trans (Category.comp_id _).symm)
    ((T.symm.nilHecke₁₂ h.symm i M).2.trans (Category.comp_id _).symm)
    ((T.symm.nilHecke₁₁ i M hB).2.trans (Category.comp_id _).symm)
  dotSlide_left i j hij M := T.ext₂ i j (T.dotSlide₁₁ hA i j M hij).1
    (T.dotSlide₁₂ h i j M hij).1 (T.symm.dotSlide₁₂ h.symm i j M hij).1
    (T.symm.dotSlide₁₁ hB i j M hij).1
  dotSlide_right i j hij M := T.ext₂ i j (T.dotSlide₁₁ hA i j M hij).2
    (T.dotSlide₁₂ h i j M hij).2 (T.symm.dotSlide₁₂ h.symm i j M hij).2
    (T.symm.dotSlide₁₁ hB i j M hij).2
  cross_square i j M := T.ext₂ i j
    ((T.square₁₁ hA i j M).trans (blockIn₂_evalTwo _ _ (T.dot₁ i) (T.dot₁ j) _ M).symm)
    ((T.square₁₂ h hQ0 i j M).trans (blockIn₂_evalTwo _ _ (T.dot₁ i) (T.dot₂ j) _ M).symm)
    ((T.symm.square₁₂ h.symm hQ0 i j M).trans
      (blockIn₂_evalTwo _ _ (T.dot₂ i) (T.dot₁ j) _ M).symm)
    ((T.symm.square₁₁ hB i j M).trans (blockIn₂_evalTwo _ _ (T.dot₂ i) (T.dot₂ j) _ M).symm)
  braid i j l hl M := T.ext₃ i j l (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨⟨⟨T.braid₁₁₁ hA i j l hl M, T.braid₁₁₂ hA i j l M h hQ0 hl⟩,
      T.braid₁₂₁ h hA i j l M hl, T.symm.braid₂₁₁ h.symm hB i j l M hQ0 hl⟩,
      ⟨T.braid₂₁₁ h hA i j l M hQ0 hl, T.symm.braid₁₂₁ h.symm hB i j l M hl⟩,
      T.symm.braid₁₁₂ hB i j l M h.symm hQ0 hl, T.symm.braid₁₁₁ hB i j l hl M⟩)
  braid_difference i j hij M := T.ext₃ i j i (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨⟨⟨(T.braid_difference₁₁₁ hA i j hij M).trans
          (blockIn₃_evalDiff _ _ _ (T.dot₁ i) (T.dot₁ j) (T.dot₁ i) _ M).symm,
        (T.braid₁₁₂_difference h.left hA hQ i j M hij).trans
          (blockIn₃_evalDiff _ _ _ (T.dot₁ i) (T.dot₁ j) (T.dot₂ i) _ M).symm⟩,
      (T.braid₁₂₁_difference h i j M hij).trans
          (blockIn₃_evalDiff _ _ _ (T.dot₁ i) (T.dot₂ j) (T.dot₁ i) _ M).symm,
      (T.symm.braid₂₁₁_difference h.symm hB hQ i j M hij).trans
          (blockIn₃_evalDiff _ _ _ (T.dot₁ i) (T.dot₂ j) (T.dot₂ i) _ M).symm⟩,
      ⟨(T.braid₂₁₁_difference h hA hQ i j M hij).trans
          (blockIn₃_evalDiff _ _ _ (T.dot₂ i) (T.dot₁ j) (T.dot₁ i) _ M).symm,
        (T.symm.braid₁₂₁_difference h.symm i j M hij).trans
          (blockIn₃_evalDiff _ _ _ (T.dot₂ i) (T.dot₁ j) (T.dot₂ i) _ M).symm⟩,
      (T.symm.braid₁₁₂_difference h.symm.left hB hQ i j M hij).trans
          (blockIn₃_evalDiff _ _ _ (T.dot₂ i) (T.dot₂ j) (T.dot₁ i) _ M).symm,
      (T.symm.braid_difference₁₁₁ hB i j hij M).trans
          (blockIn₃_evalDiff _ _ _ (T.dot₂ i) (T.dot₂ j) (T.dot₂ i) _ M).symm⟩)

end Blocks

end Canon.TwoKacMoody.Action

end
