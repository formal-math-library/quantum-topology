import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Steps

/-!
# The comparison maps of a sum of two mixed actions

In a sum of two mixed actions the zigzag identities hold. The comparison `σ` of different colours
is diagonal on blocks. That of one colour is diagonal on the mixed blocks and, on the two blocks
that belong to one action, adds a coupling through `stay` to the comparison of that action.

## Main statements

* `Canon.TwoKacMoody.Action.Blocks.sigma₁₁_self`: the coupled block.
* `Canon.TwoKacMoody.Action.Blocks.isIso_sigma`: invertibility for different colours.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody.Action

open SignedIndex

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u} {A B S : Action k D I} {X : MixedCrossings A B}

/-- The mate of `swap₂₁`: a strand of the first action passes a downward strand of the second. -/
def MixedCrossings.mate (X : MixedCrossings A B) (i j : I) (M : D) :
    (A.G (pos i)).obj ((B.G (neg j)).obj M) ⟶ (B.G (neg j)).obj ((A.G (pos i)).obj M) :=
  B.unitApp j ((A.G (pos i)).obj ((B.G (neg j)).obj M)) ≫
    (B.G (neg j)).map (X.g j i ((B.G (neg j)).obj M)) ≫
      (B.G (neg j)).map ((A.G (pos i)).map (B.counitApp j M))

/-- The coupling of the comparisons: a counit of the first action and a unit of the second, joined
by `stay₂₁`. -/
def MixedCrossings.coupling (X : MixedCrossings A B) (i : I) (M : D) :
    (A.G (pos i)).obj ((A.G (neg i)).obj M) ⟶ (B.G (neg i)).obj ((B.G (pos i)).obj M) :=
  B.unitApp i ((A.G (pos i)).obj ((A.G (neg i)).obj M)) ≫
    (B.G (neg i)).map (X.r' i ((A.G (neg i)).obj M)) ≫
      (B.G (neg i)).map ((B.G (pos i)).map (A.counitApp i M))

namespace Blocks

variable (T : Blocks X S)

/-- The composite of `σ` with a block, in terms of blocks of three strands. -/
lemma blockIn₂_sigma {F G : D ⥤ D} (i j : I) (a : F ⟶ S.G (pos i)) (b : G ⟶ S.G (neg j))
    (M : D) :
    blockIn₂ a b M ≫ S.sigma i j M =
      A.unitApp j (F.obj (G.obj M)) ≫ (A.G (neg j)).map (blockIn₃ (T.incl₁ (pos j)) a b M ≫
          S.crossApp j i ((S.G (neg j)).obj M) ≫ (S.G (pos i)).map (S.counitApp j M)) ≫
        (T.incl₁ (neg j)).app _ +
      B.unitApp j (F.obj (G.obj M)) ≫ (B.G (neg j)).map (blockIn₃ (T.incl₂ (pos j)) a b M ≫
          S.crossApp j i ((S.G (neg j)).obj M) ≫ (S.G (pos i)).map (S.counitApp j M)) ≫
        (T.incl₂ (neg j)).app _ := by
  rw [Action.sigma, ← Functor.map_comp, unitApp_naturality_assoc, ← Functor.map_comp,
    T.unit_eq, Preadditive.add_comp, Category.assoc, Category.assoc, blockIn₂_inner,
    blockIn₂_inner]
  simp only [blockIn₃, ← Category.assoc, ← NatTrans.naturality]

@[reassoc]
lemma blockIn₃_counit₁₁ {F : D ⥤ D} (i j : I) (a : F ⟶ S.G (pos i)) (M : D) :
    blockIn₃ a (T.incl₁ (pos j)) (T.incl₁ (neg j)) M ≫ (S.G (pos i)).map (S.counitApp j M) =
      F.map (A.counitApp j M) ≫ a.app M := by
  rw [blockIn₃_inner, T.counit₁₁]

@[reassoc]
lemma blockIn₃_counit₁₂ {F : D ⥤ D} [F.Additive] (i j : I) (a : F ⟶ S.G (pos i)) (M : D) :
    blockIn₃ a (T.incl₁ (pos j)) (T.incl₂ (neg j)) M ≫ (S.G (pos i)).map (S.counitApp j M) =
      0 := by
  rw [blockIn₃_inner, T.counit₁₂, F.map_zero, Limits.zero_comp]

@[reassoc]
lemma blockIn₃_counit₂₁ {F : D ⥤ D} [F.Additive] (i j : I) (a : F ⟶ S.G (pos i)) (M : D) :
    blockIn₃ a (T.incl₂ (pos j)) (T.incl₁ (neg j)) M ≫ (S.G (pos i)).map (S.counitApp j M) =
      0 :=
  T.symm.blockIn₃_counit₁₂ i j a M

@[reassoc]
lemma blockIn₃_counit₂₂ {F : D ⥤ D} (i j : I) (a : F ⟶ S.G (pos i)) (M : D) :
    blockIn₃ a (T.incl₂ (pos j)) (T.incl₂ (neg j)) M ≫ (S.G (pos i)).map (S.counitApp j M) =
      F.map (B.counitApp j M) ≫ a.app M :=
  T.symm.blockIn₃_counit₁₁ i j a M

/-- The block of the first action for different colours. -/
lemma sigma₁₁_of_ne {i j : I} (h : i ≠ j) (M : D) :
    blockIn₂ (T.incl₁ (pos i)) (T.incl₁ (neg j)) M ≫ S.sigma i j M =
      A.sigma i j M ≫ blockIn₂ (T.incl₁ (neg j)) (T.incl₁ (pos i)) M := by
  rw [T.blockIn₂_sigma]
  simp only [T.outer₁₁_assoc, T.outer₂₁_of_ne_assoc h.symm, T.blockIn₃_counit₁₁,
    T.blockIn₃_counit₂₁, Limits.comp_zero, Functor.map_zero, Limits.zero_comp, add_zero]
  simp only [Action.sigma, blockIn₂, Functor.map_comp, Category.assoc]

/-- The mixed block. -/
lemma sigma₁₂ (i j : I) (M : D) :
    blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (neg j)) M ≫ S.sigma i j M =
      X.mate i j M ≫ blockIn₂ (T.incl₂ (neg j)) (T.incl₁ (pos i)) M := by
  rw [T.blockIn₂_sigma]
  by_cases h : j = i
  · subst h
    simp only [T.outer₁₁_assoc, T.outer₂₁_self_assoc, Preadditive.add_comp, T.blockIn₃_counit₁₂,
      T.blockIn₃_counit₂₂, Category.assoc, Limits.comp_zero, Functor.map_zero, Limits.zero_comp,
      zero_add]
    simp only [MixedCrossings.mate, blockIn₂, Functor.map_comp, Category.assoc]
  · simp only [T.outer₁₁_assoc, T.outer₂₁_of_ne_assoc h, T.blockIn₃_counit₁₂,
      T.blockIn₃_counit₂₂, Limits.comp_zero, Functor.map_zero, Limits.zero_comp, zero_add]
    simp only [MixedCrossings.mate, blockIn₂, Functor.map_comp, Category.assoc]

/-- The coupled block for one colour. -/
lemma sigma₁₁_self (i : I) (M : D) :
    blockIn₂ (T.incl₁ (pos i)) (T.incl₁ (neg i)) M ≫ S.sigma i i M =
      A.sigma i i M ≫ blockIn₂ (T.incl₁ (neg i)) (T.incl₁ (pos i)) M +
        X.coupling i M ≫ blockIn₂ (T.incl₂ (neg i)) (T.incl₂ (pos i)) M := by
  rw [T.blockIn₂_sigma]
  simp only [T.outer₁₁_assoc, T.outer₂₁_self_assoc, Preadditive.add_comp, Category.assoc,
    T.blockIn₃_counit₁₁, T.blockIn₃_counit₂₁, Limits.comp_zero, add_zero]
  simp only [Action.sigma, MixedCrossings.coupling, blockIn₂, Functor.map_comp, Category.assoc]

include T in
/-- The zigzag at an upward strand. -/
lemma zigzag_pos (i : I) (M : D)
    (hA : (A.G (pos i)).map (A.unitApp i M) ≫ A.counitApp i ((A.G (pos i)).obj M) = 𝟙 _)
    (hB : (B.G (pos i)).map (B.unitApp i M) ≫ B.counitApp i ((B.G (pos i)).obj M) = 𝟙 _) :
    (S.G (pos i)).map (S.unitApp i M) ≫ S.counitApp i ((S.G (pos i)).obj M) = 𝟙 _ := by
  have key : ∀ {A' B' : Action k D I} {X' : MixedCrossings A' B'} (T' : Blocks X' S),
      (A'.G (pos i)).map (A'.unitApp i M) ≫ A'.counitApp i ((A'.G (pos i)).obj M) = 𝟙 _ →
      (T'.incl₁ (pos i)).app M ≫ (S.G (pos i)).map (S.unitApp i M) ≫
        S.counitApp i ((S.G (pos i)).obj M) = (T'.incl₁ (pos i)).app M := by
    intro A' B' X' T' h
    rw [← reassoc_of% (T'.incl₁ (pos i)).naturality (S.unitApp i M), T'.unit_eq]
    rw [Functor.map_add, Functor.map_comp, Functor.map_comp, Preadditive.add_comp,
      Category.assoc, Category.assoc]
    have h₁ : (A'.G (pos i)).map (blockIn₂ (T'.incl₁ (neg i)) (T'.incl₁ (pos i)) M) ≫
        (T'.incl₁ (pos i)).app _ ≫ S.counitApp i ((S.G (pos i)).obj M) =
        A'.counitApp i ((A'.G (pos i)).obj M) ≫ (T'.incl₁ (pos i)).app M := by
      rw [← Category.assoc, ← blockIn₃, blockIn₃_outer, Category.assoc, T'.counit₁₁,
        counitApp_naturality]
    have h₂ : (A'.G (pos i)).map (blockIn₂ (T'.incl₂ (neg i)) (T'.incl₂ (pos i)) M) ≫
        (T'.incl₁ (pos i)).app _ ≫ S.counitApp i ((S.G (pos i)).obj M) = 0 := by
      rw [← Category.assoc, ← blockIn₃, blockIn₃_outer, Category.assoc, T'.counit₁₂,
        Limits.comp_zero]
    rw [h₁, h₂, Limits.comp_zero, add_zero, reassoc_of% h]
  refine T.ext_map (pos i) (𝟭 D) ?_ ?_
  · exact (key T hA).trans (Category.comp_id _).symm
  · exact (key T.symm hB).trans (Category.comp_id _).symm

include T in
/-- The zigzag at a downward strand. -/
lemma zigzag_neg (i : I) (M : D)
    (hA : A.unitApp i ((A.G (neg i)).obj M) ≫ (A.G (neg i)).map (A.counitApp i M) = 𝟙 _)
    (hB : B.unitApp i ((B.G (neg i)).obj M) ≫ (B.G (neg i)).map (B.counitApp i M) = 𝟙 _) :
    S.unitApp i ((S.G (neg i)).obj M) ≫ (S.G (neg i)).map (S.counitApp i M) = 𝟙 _ := by
  have key : ∀ {A' B' : Action k D I} {X' : MixedCrossings A' B'} (T' : Blocks X' S),
      A'.unitApp i ((A'.G (neg i)).obj M) ≫ (A'.G (neg i)).map (A'.counitApp i M) = 𝟙 _ →
      (T'.incl₁ (neg i)).app M ≫ S.unitApp i ((S.G (neg i)).obj M) ≫
        (S.G (neg i)).map (S.counitApp i M) = (T'.incl₁ (neg i)).app M := by
    intro A' B' X' T' h
    rw [S.unitApp_naturality_assoc, ← Functor.map_comp, T'.unit_eq, Preadditive.add_comp,
      Category.assoc, Category.assoc, blockIn₂_inner, blockIn₂_inner,
      ← reassoc_of% (T'.incl₁ (pos i)).naturality, ← reassoc_of% (T'.incl₂ (pos i)).naturality,
      ← Category.assoc ((A'.G (pos i)).map _), ← Category.assoc ((B'.G (pos i)).map _),
      ← blockIn₂, ← blockIn₂, T'.counit₁₁, T'.counit₂₁, Functor.map_zero, Limits.zero_comp,
      Limits.comp_zero, add_zero, reassoc_of% h]
  refine T.ext_map (neg i) (𝟭 D) ?_ ?_
  · exact (key T hA).trans (Category.comp_id _).symm
  · exact (key T.symm hB).trans (Category.comp_id _).symm

variable (i j : I) (M : D)

/-- The blocks of a composite of two functors exhaust it. -/
lemma total₂ (s t : SignedIndex I) :
    (blockIn₂ (T.proj₁ s) (T.proj₁ t) M ≫ blockIn₂ (T.incl₁ s) (T.incl₁ t) M +
        blockIn₂ (T.proj₁ s) (T.proj₂ t) M ≫ blockIn₂ (T.incl₁ s) (T.incl₂ t) M) +
      (blockIn₂ (T.proj₂ s) (T.proj₁ t) M ≫ blockIn₂ (T.incl₂ s) (T.incl₁ t) M +
        blockIn₂ (T.proj₂ s) (T.proj₂ t) M ≫ blockIn₂ (T.incl₂ s) (T.incl₂ t) M) = 𝟙 _ := by
  simp only [blockIn₂_comp]
  simp only [blockIn₂, NatTrans.comp_app]
  rw [← Preadditive.add_comp, ← Functor.map_add, ← Preadditive.add_comp, ← Functor.map_add,
    T.total, ← Preadditive.comp_add, T.total, CategoryTheory.Functor.map_id, Category.id_comp]

include T in
/-- For different colours the comparison is invertible if those on the blocks are. -/
theorem isIso_sigma (hij : i ≠ j) (hA : IsIso (A.sigma i j M)) (hB : IsIso (B.sigma i j M))
    (h₁₂ : IsIso (X.mate i j M)) (h₂₁ : IsIso (X.symm.mate i j M)) :
    IsIso (S.sigma i j M) := by
  have e₁₁ := T.sigma₁₁_of_ne hij M
  have e₁₂ := T.sigma₁₂ i j M
  have e₂₁ := T.symm.sigma₁₂ i j M
  have e₂₂ := T.symm.sigma₁₁_of_ne hij M
  change blockIn₂ (T.incl₂ (pos i)) (T.incl₁ (neg j)) M ≫ _ =
    _ ≫ blockIn₂ (T.incl₁ (neg j)) (T.incl₂ (pos i)) M at e₂₁
  change blockIn₂ (T.incl₂ (pos i)) (T.incl₂ (neg j)) M ≫ _ =
    _ ≫ blockIn₂ (T.incl₂ (neg j)) (T.incl₂ (pos i)) M at e₂₂
  let w : (S.G (neg j)).obj ((S.G (pos i)).obj M) ⟶ (S.G (pos i)).obj ((S.G (neg j)).obj M) :=
    (blockIn₂ (T.proj₁ (neg j)) (T.proj₁ (pos i)) M ≫ inv (A.sigma i j M) ≫
        blockIn₂ (T.incl₁ (pos i)) (T.incl₁ (neg j)) M +
      blockIn₂ (T.proj₁ (neg j)) (T.proj₂ (pos i)) M ≫ inv (X.symm.mate i j M) ≫
        blockIn₂ (T.incl₂ (pos i)) (T.incl₁ (neg j)) M) +
      (blockIn₂ (T.proj₂ (neg j)) (T.proj₁ (pos i)) M ≫ inv (X.mate i j M) ≫
        blockIn₂ (T.incl₁ (pos i)) (T.incl₂ (neg j)) M +
      blockIn₂ (T.proj₂ (neg j)) (T.proj₂ (pos i)) M ≫ inv (B.sigma i j M) ≫
        blockIn₂ (T.incl₂ (pos i)) (T.incl₂ (neg j)) M)
  have hw : w ≫ S.sigma i j M = 𝟙 _ := by
    simp only [w, Preadditive.add_comp, Category.assoc, e₁₁, e₁₂, e₂₁, e₂₂,
      IsIso.inv_hom_id_assoc]
    exact T.total₂ M (neg j) (pos i)
  have z₁ : ∀ (s : SignedIndex I) N, (T.incl₁ s ≫ T.proj₂ s).app N = 0 := T.incl_proj₁₂
  have z₂ : ∀ (s : SignedIndex I) N, (T.incl₂ s ≫ T.proj₁ s).app N = 0 := T.incl_proj₂₁
  refine ⟨w, ?_, hw⟩
  conv_rhs => rw [← T.total₂ M (pos i) (neg j)]
  conv_lhs => rw [← Category.id_comp (S.sigma i j M ≫ w), ← T.total₂ M (pos i) (neg j)]
  simp only [Preadditive.add_comp, Category.assoc, reassoc_of% e₁₁, reassoc_of% e₁₂,
    reassoc_of% e₂₁, reassoc_of% e₂₂]
  simp only [w, Preadditive.comp_add, ← Category.assoc (blockIn₂ _ _ M) (blockIn₂ _ _ M),
    blockIn₂_comp, blockIn₂_eq_zero_left (z₁ _), blockIn₂_eq_zero_left (z₂ _),
    blockIn₂_eq_zero_right _ (z₁ _ M), blockIn₂_eq_zero_right _ (z₂ _ M),
    T.incl_proj₁₁, T.incl_proj₂₂, blockIn₂_id, Limits.zero_comp, Category.id_comp, add_zero,
    zero_add, IsIso.hom_inv_id_assoc]

end Blocks

end Canon.TwoKacMoody.Action

end
