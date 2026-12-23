import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Basic

/-!
# Actions that are sums of two mixed actions

An action `S` is a sum of the mixed actions `A` and `B` when each of its functors is the sum of
those of `A` and `B`, and its dots, crossings, units and counits are given on these blocks by `A`,
`B` and the mixed crossings. The file says how a crossing acts on the blocks of two and of three
upward strands.

## Main definitions

* `Canon.TwoKacMoody.Action.Blocks`: an action as a sum of two mixed actions.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody.Action

open SignedIndex

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D]

section blockIn

variable {F F' G G' H H' : D ⥤ D}

/-- The inclusion of a block of two strands. -/
def blockIn₂ (a : F ⟶ F') (b : G ⟶ G') (M : D) : F.obj (G.obj M) ⟶ F'.obj (G'.obj M) :=
  F.map (b.app M) ≫ a.app (G'.obj M)

/-- The inclusion of a block of three strands. -/
def blockIn₃ (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (M : D) :
    F.obj (G.obj (H.obj M)) ⟶ F'.obj (G'.obj (H'.obj M)) :=
  F.map (blockIn₂ b c M) ≫ a.app (G'.obj (H'.obj M))

lemma blockIn₂_comm (a : F ⟶ F') (b : G ⟶ G') (M : D) :
    blockIn₂ a b M = a.app (G.obj M) ≫ F'.map (b.app M) :=
  a.naturality _

lemma blockIn₃_outer (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (M : D) :
    blockIn₃ a b c M = F.map (G.map (c.app M)) ≫ blockIn₂ a b (H'.obj M) := by
  simp only [blockIn₃, blockIn₂, Functor.map_comp, Category.assoc]

lemma blockIn₃_inner (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (M : D) {N : D}
    (φ : G'.obj (H'.obj M) ⟶ N) :
    blockIn₃ a b c M ≫ F'.map φ = F.map (blockIn₂ b c M ≫ φ) ≫ a.app N := by
  simp [blockIn₃, a.naturality]

lemma blockIn₂_inner (a : F ⟶ F') (b : G ⟶ G') (M : D) {N : D} (φ : G'.obj M ⟶ N) :
    blockIn₂ a b M ≫ F'.map φ = F.map (b.app M ≫ φ) ≫ a.app N := by
  simp [blockIn₂, a.naturality]

/-- A map that commutes with the outer inclusion passes through a block. -/
lemma blockIn₂_outer {a : F ⟶ F'} {φ : F ⟶ F} {φ' : F' ⟶ F'}
    (h : ∀ N, a.app N ≫ φ'.app N = φ.app N ≫ a.app N) (b : G ⟶ G') (M : D) :
    blockIn₂ a b M ≫ φ'.app (G'.obj M) = φ.app (G.obj M) ≫ blockIn₂ a b M := by
  rw [blockIn₂, Category.assoc, h, φ.naturality_assoc]

/-- A map that commutes with the inner inclusion passes through a block. -/
lemma blockIn₂_map (a : F ⟶ F') {b : G ⟶ G'} {M : D} {φ : G.obj M ⟶ G.obj M}
    {φ' : G'.obj M ⟶ G'.obj M} (h : b.app M ≫ φ' = φ ≫ b.app M) :
    blockIn₂ a b M ≫ F'.map φ' = F.map φ ≫ blockIn₂ a b M := by
  rw [blockIn₂_inner, h, F.map_comp, Category.assoc, blockIn₂]

/-- A map that commutes with the outer inclusion passes through a block of three. -/
lemma blockIn₃_map_outer {a : F ⟶ F'} {φ : F ⟶ F} {φ' : F' ⟶ F'}
    (h : ∀ N, a.app N ≫ φ'.app N = φ.app N ≫ a.app N) (b : G ⟶ G') (c : H ⟶ H') (M : D) :
    blockIn₃ a b c M ≫ φ'.app (G'.obj (H'.obj M)) =
      φ.app (G.obj (H.obj M)) ≫ blockIn₃ a b c M := by
  rw [blockIn₃, Category.assoc, h, φ.naturality_assoc]

/-- A map that commutes with the two inner inclusions passes through a block of three. -/
lemma blockIn₃_map (a : F ⟶ F') {b : G ⟶ G'} {c : H ⟶ H'} {M : D}
    {φ : G.obj (H.obj M) ⟶ G.obj (H.obj M)} {φ' : G'.obj (H'.obj M) ⟶ G'.obj (H'.obj M)}
    (h : blockIn₂ b c M ≫ φ' = φ ≫ blockIn₂ b c M) :
    blockIn₃ a b c M ≫ F'.map φ' = F.map φ ≫ blockIn₃ a b c M := by
  rw [blockIn₃_inner, h, F.map_comp, Category.assoc, blockIn₃]

/-- Blocks compose factor by factor. -/
lemma blockIn₂_comp {F'' G'' : D ⥤ D} (a : F ⟶ F') (b : G ⟶ G') (a' : F' ⟶ F'') (b' : G' ⟶ G'')
    (M : D) : blockIn₂ a b M ≫ blockIn₂ a' b' M = blockIn₂ (a ≫ a') (b ≫ b') M := by
  simp only [blockIn₂, NatTrans.comp_app, Functor.map_comp, Category.assoc, a.naturality_assoc]

lemma blockIn₂_id (M : D) : blockIn₂ (𝟙 F) (𝟙 G) M = 𝟙 (F.obj (G.obj M)) := by
  simp [blockIn₂]

lemma hcomp_app_eq_blockIn₂ (a : F ⟶ F') (b : G ⟶ G') (M : D) :
    (b ◫ a).app M = blockIn₂ a b M := by
  rw [blockIn₂_comm]
  rfl

variable [Preadditive D]

/-- A block vanishes where its outer factor does. -/
lemma blockIn₂_eq_zero_left {a : F ⟶ F'} (h : ∀ N, a.app N = 0) (b : G ⟶ G') (M : D) :
    blockIn₂ a b M = 0 := by
  rw [blockIn₂, h, Limits.comp_zero]

/-- A block vanishes where its inner factor does. -/
lemma blockIn₂_eq_zero_right [F.Additive] (a : F ⟶ F') {b : G ⟶ G'} {M : D}
    (h : b.app M = 0) : blockIn₂ a b M = 0 := by
  rw [blockIn₂, h, F.map_zero, Limits.zero_comp]

end blockIn

variable [Preadditive D] [Linear k D] {I : Type u} {A B : Action k D I}

/-- An action as a sum of two mixed actions. -/
structure Blocks (X : MixedCrossings A B) (S : Action k D I) where
  /-- The inclusion of the functor of the first action. -/
  incl₁ : ∀ s, A.G s ⟶ S.G s
  /-- The inclusion of the functor of the second action. -/
  incl₂ : ∀ s, B.G s ⟶ S.G s
  /-- The projection to the functor of the first action. -/
  proj₁ : ∀ s, S.G s ⟶ A.G s
  /-- The projection to the functor of the second action. -/
  proj₂ : ∀ s, S.G s ⟶ B.G s
  incl_proj₁₁ : ∀ s, incl₁ s ≫ proj₁ s = 𝟙 _
  incl_proj₂₂ : ∀ s, incl₂ s ≫ proj₂ s = 𝟙 _
  incl_proj₁₂ : ∀ s M, (incl₁ s).app M ≫ (proj₂ s).app M = 0
  incl_proj₂₁ : ∀ s M, (incl₂ s).app M ≫ (proj₁ s).app M = 0
  total : ∀ s M, (proj₁ s).app M ≫ (incl₁ s).app M + (proj₂ s).app M ≫ (incl₂ s).app M = 𝟙 _
  dot₁ : ∀ i M,
    (incl₁ (pos i)).app M ≫ (S.dot i).app M = (A.dot i).app M ≫ (incl₁ (pos i)).app M
  dot₂ : ∀ i M,
    (incl₂ (pos i)).app M ≫ (S.dot i).app M = (B.dot i).app M ≫ (incl₂ (pos i)).app M
  cross₁₁ : ∀ i j M, blockIn₂ (incl₁ (pos i)) (incl₁ (pos j)) M ≫ S.crossApp i j M =
    A.crossApp i j M ≫ blockIn₂ (incl₁ (pos j)) (incl₁ (pos i)) M
  cross₂₂ : ∀ i j M, blockIn₂ (incl₂ (pos i)) (incl₂ (pos j)) M ≫ S.crossApp i j M =
    B.crossApp i j M ≫ blockIn₂ (incl₂ (pos j)) (incl₂ (pos i)) M
  cross₁₂_of_ne : ∀ i j, i ≠ j → ∀ M,
    blockIn₂ (incl₁ (pos i)) (incl₂ (pos j)) M ≫ S.crossApp i j M =
      X.f i j M ≫ blockIn₂ (incl₂ (pos j)) (incl₁ (pos i)) M
  cross₂₁_of_ne : ∀ i j, i ≠ j → ∀ M,
    blockIn₂ (incl₂ (pos i)) (incl₁ (pos j)) M ≫ S.crossApp i j M =
      X.g i j M ≫ blockIn₂ (incl₁ (pos j)) (incl₂ (pos i)) M
  cross₁₂_self : ∀ i M, blockIn₂ (incl₁ (pos i)) (incl₂ (pos i)) M ≫ S.crossApp i i M =
    X.r i M ≫ blockIn₂ (incl₁ (pos i)) (incl₂ (pos i)) M +
      X.f i i M ≫ blockIn₂ (incl₂ (pos i)) (incl₁ (pos i)) M
  cross₂₁_self : ∀ i M, blockIn₂ (incl₂ (pos i)) (incl₁ (pos i)) M ≫ S.crossApp i i M =
    X.r' i M ≫ blockIn₂ (incl₂ (pos i)) (incl₁ (pos i)) M +
      X.g i i M ≫ blockIn₂ (incl₁ (pos i)) (incl₂ (pos i)) M
  unit_eq : ∀ i M, S.unitApp i M =
    A.unitApp i M ≫ blockIn₂ (incl₁ (neg i)) (incl₁ (pos i)) M +
      B.unitApp i M ≫ blockIn₂ (incl₂ (neg i)) (incl₂ (pos i)) M
  counit₁₁ : ∀ i M,
    blockIn₂ (incl₁ (pos i)) (incl₁ (neg i)) M ≫ S.counitApp i M = A.counitApp i M
  counit₂₂ : ∀ i M,
    blockIn₂ (incl₂ (pos i)) (incl₂ (neg i)) M ≫ S.counitApp i M = B.counitApp i M
  counit₁₂ : ∀ i M, blockIn₂ (incl₁ (pos i)) (incl₂ (neg i)) M ≫ S.counitApp i M = 0
  counit₂₁ : ∀ i M, blockIn₂ (incl₂ (pos i)) (incl₁ (neg i)) M ≫ S.counitApp i M = 0

namespace Blocks

variable {X : MixedCrossings A B} {S : Action k D I} (T : Blocks X S)

/-- The same sum with the two actions exchanged. -/
def symm : Blocks X.symm S where
  incl₁ := T.incl₂
  incl₂ := T.incl₁
  proj₁ := T.proj₂
  proj₂ := T.proj₁
  incl_proj₁₁ := T.incl_proj₂₂
  incl_proj₂₂ := T.incl_proj₁₁
  incl_proj₁₂ := T.incl_proj₂₁
  incl_proj₂₁ := T.incl_proj₁₂
  total s M := by rw [add_comm]; exact T.total s M
  dot₁ := T.dot₂
  dot₂ := T.dot₁
  cross₁₁ := T.cross₂₂
  cross₂₂ := T.cross₁₁
  cross₁₂_of_ne := T.cross₂₁_of_ne
  cross₂₁_of_ne := T.cross₁₂_of_ne
  cross₁₂_self := T.cross₂₁_self
  cross₂₁_self := T.cross₁₂_self
  unit_eq i M := (T.unit_eq i M).trans (add_comm _ _)
  counit₁₁ := T.counit₂₂
  counit₂₂ := T.counit₁₁
  counit₁₂ := T.counit₂₁
  counit₂₁ := T.counit₁₂

include T in
/-- Maps out of a sum under an additive functor agree when they agree on both summands. -/
lemma ext_map (s : SignedIndex I) {M N : D} (F : D ⥤ D) [F.Additive]
    {φ ψ : F.obj ((S.G s).obj M) ⟶ N}
    (h₁ : F.map ((T.incl₁ s).app M) ≫ φ = F.map ((T.incl₁ s).app M) ≫ ψ)
    (h₂ : F.map ((T.incl₂ s).app M) ≫ φ = F.map ((T.incl₂ s).app M) ≫ ψ) : φ = ψ := by
  rw [← Category.id_comp φ, ← Category.id_comp ψ, ← F.map_id, ← T.total s M, F.map_add,
    F.map_comp, F.map_comp, Preadditive.add_comp, Preadditive.add_comp, Category.assoc,
    Category.assoc, Category.assoc, Category.assoc, h₁, h₂]

end Blocks

end Canon.TwoKacMoody.Action

end
