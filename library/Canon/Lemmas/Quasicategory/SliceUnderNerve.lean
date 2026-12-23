import Canon.Lemmas.Quasicategory.SliceUnderApex
import Canon.Lemmas.SSet.HomSpaceNerveWeak

/-!
# The slice of cocones under the nerve of a functor

For a functor `F : J ⥤ D`, the slice `SSet.sliceUnder (nerveMap F)` of cocones under the nerve of
`F` is the nerve of the category `Cocone F` of cocones under `F`. An `n`-simplex of the slice is a
family of simplices of the nerve of `D`, one of dimension `m + n + 1` for each `m`-simplex `x` of
the nerve of `J`; a chain `s₀ ⟶ ⋯ ⟶ s_n` of cocones gives the family of the chains
`F x₀ ⟶ ⋯ ⟶ F x_m ⟶ s₀ ⟶ ⋯ ⟶ s_n`, whose arrows from the first block to the second are the legs
of the cocones, and every simplex of the slice is of this form for exactly one chain of cocones.
Under this isomorphism the colimit vertices of the slice are the colimit cocones of `F`.

## Main results

* `SSet.sliceUnder.coconeMap`, `SSet.sliceUnder.isIso_coconeMap`: the map from the nerve of
  `Cocone F` to the slice under the nerve of `F`, which is an isomorphism.
* `SSet.sliceUnder.exists_vertex_nerveMap`: every cocone `s` under `F` is a vertex of the slice,
  with apex `s.pt` and legs the legs of `s`, which is a colimit vertex exactly when `s` is a colimit
  cocone.
* `SSet.sliceUnder.exists_cocone_nerveMap`: every vertex of the slice comes from a cocone.
* `SSet.sliceUnder.exists_isColimitVertex_nerveMap_iff`: the apexes of the colimit vertices of
  the slice are the points of the colimit cocones of `F`.
-/

universe v u

open CategoryTheory Opposite Limits MonoidalCategory
open AugmentedSimplexCategory (inclusion tensorObjOf inl' inr' inl'_eval inr'_eval
  inl_comp_tensorHom inr_comp_tensorHom)

namespace SSet.sliceUnder

/-- The positions of the ordinal sum `[a] ⊗ [c]`: the lexicographic sum of the two blocks, those
of the first block below those of the second. -/
abbrev JoinPos (a c : ℕ) : Type :=
  Fin (a + 1) ⊕ₗ Fin (c + 1)

namespace JoinPos

variable {a c a' c' : ℕ}

/-- A position of `[a] ⊗ [c]` lies in the first block or in the second. -/
theorem cases {motive : JoinPos a c → Prop} (left : ∀ i, motive (Sum.inlₗ i))
    (right : ∀ k, motive (Sum.inrₗ k)) (p : JoinPos a c) : motive p :=
  match p with
  | Sum.inlₗ i => left i
  | Sum.inrₗ k => right k

/-- The position of a vertex of `[a] ⊗ [c] = [a + c + 1]`, as a function. -/
def posFun (a c : ℕ) (i : Fin (a + c + 1 + 1)) : JoinPos a c :=
  if h : i.1 ≤ a then Sum.inlₗ ⟨i.1, by omega⟩ else Sum.inrₗ ⟨i.1 - (a + 1), by omega⟩

/-- The vertex of `[a] ⊗ [c] = [a + c + 1]` at a position, as a function. -/
def unposFun (a c : ℕ) : JoinPos a c → Fin (a + c + 1 + 1)
  | Sum.inlₗ i => ⟨i.1, by omega⟩
  | Sum.inrₗ k => ⟨a + 1 + k.1, by omega⟩

/-- The position of the vertex at a position is that position. -/
theorem posFun_unposFun (p : JoinPos a c) : posFun a c (unposFun a c p) = p := by
  cases p using JoinPos.cases with
  | left i =>
    have h : (unposFun a c (Sum.inlₗ i)).1 ≤ a := Nat.lt_succ_iff.1 i.2
    rw [posFun, dif_pos h]
    rfl
  | right k =>
    have h : ¬ (unposFun a c (Sum.inrₗ k)).1 ≤ a := by
      change ¬ a + 1 + k.1 ≤ a
      omega
    rw [posFun, dif_neg h]
    exact congrArg Sum.inrₗ (Fin.ext (by change a + 1 + k.1 - (a + 1) = k.1; omega))

/-- The vertex at the position of a vertex is that vertex. -/
theorem unposFun_posFun (i : Fin (a + c + 1 + 1)) : unposFun a c (posFun a c i) = i := by
  by_cases hi : i.1 ≤ a
  · rw [posFun, dif_pos hi]
    rfl
  · rw [posFun, dif_neg hi]
    exact Fin.ext (by change a + 1 + (i.1 - (a + 1)) = i.1; omega)

/-- The position of a vertex of `[a] ⊗ [c] = [a + c + 1]`. -/
def pos (a c : ℕ) : Fin (a + c + 1 + 1) →o JoinPos a c where
  toFun := posFun a c
  monotone' i j hij := by
    have hij' : i.1 ≤ j.1 := hij
    by_cases hi : i.1 ≤ a <;> by_cases hj : j.1 ≤ a
    · rw [posFun, posFun, dif_pos hi, dif_pos hj]
      exact Sum.Lex.inl_le_inl_iff.2 (Fin.mk_le_mk.2 hij')
    · rw [posFun, posFun, dif_pos hi, dif_neg hj]
      exact Sum.Lex.inl_le_inr _ _
    · omega
    · rw [posFun, posFun, dif_neg hi, dif_neg hj]
      exact Sum.Lex.inr_le_inr_iff.2 (Fin.mk_le_mk.2 (by omega))

/-- The vertex of `[a] ⊗ [c] = [a + c + 1]` at a position. -/
def unpos (a c : ℕ) : JoinPos a c →o Fin (a + c + 1 + 1) where
  toFun := unposFun a c
  monotone' p q hpq := by
    cases p using JoinPos.cases with
    | left i =>
      cases q using JoinPos.cases with
      | left j =>
        have h : i ≤ j := Sum.Lex.inl_le_inl_iff.1 hpq
        exact Fin.mk_le_mk.2 h
      | right k => exact Fin.mk_le_mk.2 (by omega)
    | right k =>
      cases q using JoinPos.cases with
      | left j => exact (Sum.Lex.not_inr_le_inl hpq).elim
      | right k' =>
        have h : k ≤ k' := Sum.Lex.inr_le_inr_iff.1 hpq
        exact Fin.mk_le_mk.2 (Nat.add_le_add_left h _)

/-- The position of the vertex at a position is that position. -/
@[simp]
theorem pos_unpos (p : JoinPos a c) : pos a c (unpos a c p) = p := posFun_unposFun p

/-- The vertex at the position of a vertex is that vertex. -/
@[simp]
theorem unpos_pos (i : Fin (a + c + 1 + 1)) : unpos a c (pos a c i) = i := unposFun_posFun i

/-- The map of positions given by maps of the two blocks. -/
def map (f : Fin (a' + 1) →o Fin (a + 1)) (g : Fin (c' + 1) →o Fin (c + 1)) :
    JoinPos a' c' →o JoinPos a c where
  toFun p := match p with
    | Sum.inlₗ i => Sum.inlₗ (f i)
    | Sum.inrₗ k => Sum.inrₗ (g k)
  monotone' p q hpq := by
    cases p using JoinPos.cases <;> cases q using JoinPos.cases
    · exact Sum.Lex.inl_le_inl_iff.2 (f.monotone (Sum.Lex.inl_le_inl_iff.1 hpq))
    · exact Sum.Lex.inl_le_inr _ _
    · exact (Sum.Lex.not_inr_le_inl hpq).elim
    · exact Sum.Lex.inr_le_inr_iff.2 (g.monotone (Sum.Lex.inr_le_inr_iff.1 hpq))

/-- The first block of positions, as a monotone map. -/
def inclLeft (a c : ℕ) : Fin (a + 1) →o JoinPos a c where
  toFun := Sum.inlₗ
  monotone' _ _ h := Sum.Lex.inl_le_inl_iff.2 h

/-- The second block of positions, as a monotone map. -/
def inclRight (a c : ℕ) : Fin (c + 1) →o JoinPos a c where
  toFun := Sum.inrₗ
  monotone' _ _ h := Sum.Lex.inr_le_inr_iff.2 h

end JoinPos

section Tensor

open JoinPos

/-- The inclusion of the first block of `[m] ⊗ [n]`, on positions. -/
theorem inl'_toOrderHom (m n : SimplexCategory) (i : Fin (m.len + 1)) :
    (inl' m n).toOrderHom i = unpos m.len n.len (Sum.inlₗ i) := by
  rw [inl'_eval]
  exact Fin.ext rfl

/-- The inclusion of the second block of `[m] ⊗ [n]`, on positions. -/
theorem inr'_toOrderHom (m n : SimplexCategory) (k : Fin (n.len + 1)) :
    (inr' m n).toOrderHom k = unpos m.len n.len (Sum.inrₗ k) := by
  rw [inr'_eval]
  exact Fin.ext rfl

/-- The tensor product of two maps of `Δ`, on positions: it acts blockwise. -/
theorem tensorHom_toOrderHom_unpos {m' m n' n : SimplexCategory}
    (f₁ : WithInitial.of m' ⟶ WithInitial.of m) (f₂ : WithInitial.of n' ⟶ WithInitial.of n)
    (p : JoinPos m'.len n'.len) :
    (WithInitial.down (f₁ ⊗ₘ f₂) : tensorObjOf m' n' ⟶ tensorObjOf m n).toOrderHom
        (unpos m'.len n'.len p) =
      unpos m.len n.len (JoinPos.map (WithInitial.down f₁ : m' ⟶ m).toOrderHom
        (WithInitial.down f₂ : n' ⟶ n).toOrderHom p) := by
  cases p using JoinPos.cases with
  | left i =>
    have h := congrArg (fun f : WithInitial.of m' ⟶ WithInitial.of m ⊗ WithInitial.of n =>
      (WithInitial.down f : m' ⟶ tensorObjOf m n).toOrderHom i) (inl_comp_tensorHom f₁ f₂)
    rw [← inl'_toOrderHom]
    exact h.trans (inl'_toOrderHom m n _)
  | right k =>
    have h := congrArg (fun f : WithInitial.of n' ⟶ WithInitial.of m ⊗ WithInitial.of n =>
      (WithInitial.down f : n' ⟶ tensorObjOf m n).toOrderHom k) (inr_comp_tensorHom f₁ f₂)
    rw [← inr'_toOrderHom]
    exact h.trans (inr'_toOrderHom m n _)

end Tensor

section Nerve

variable {D : Type u} [Category.{v} D] {a c : ℕ}

open JoinPos

/-- A simplex of the nerve of dimension `a + c + 1`, read on the positions of `[a] ⊗ [c]`. -/
def split (σ : ComposableArrows D (a + c + 1)) : JoinPos a c ⥤ D :=
  (unpos a c).monotone.functor ⋙ σ

/-- The simplex of the nerve of dimension `a + c + 1` given by a functor on the positions of
`[a] ⊗ [c]`. -/
def unsplit (T : JoinPos a c ⥤ D) : ComposableArrows D (a + c + 1) :=
  (pos a c).monotone.functor ⋙ T

/-- Reading on positions the simplex given by a functor on positions gives the functor back. -/
theorem split_unsplit (T : JoinPos a c ⥤ D) : split (unsplit T) = T := by
  have h : (unpos a c).monotone.functor ⋙ (pos a c).monotone.functor = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun p ↦ pos_unpos p) fun _ _ _ ↦ Subsingleton.elim _ _
  exact congrArg (· ⋙ T) h

/-- A simplex of the nerve is given by its reading on positions. -/
theorem unsplit_split (σ : ComposableArrows D (a + c + 1)) : unsplit (split σ) = σ := by
  have h : (pos a c).monotone.functor ⋙ (unpos a c).monotone.functor = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun p ↦ unpos_pos p) fun _ _ _ ↦ Subsingleton.elim _ _
  exact congrArg (· ⋙ σ) h

/-- A simplex of the nerve is determined by its reading on positions. -/
theorem split_injective : Function.Injective (split (D := D) (a := a) (c := c)) :=
  Function.LeftInverse.injective unsplit_split

/-- A simplicial operator that acts on positions by a monotone map acts on the simplices of the
nerve, read on positions, by that map. -/
theorem split_map {m' m n' n : SimplexCategory} (φ : tensorObjOf m' n' ⟶ tensorObjOf m n)
    (γ : JoinPos m'.len n'.len →o JoinPos m.len n.len)
    (h : ∀ p, φ.toOrderHom (unpos m'.len n'.len p) = unpos m.len n.len (γ p))
    (σ : ComposableArrows D (m.len + n.len + 1)) :
    split (a := m'.len) (c := n'.len) ((nerve D).map φ.op σ) = γ.monotone.functor ⋙ split σ := by
  have h' : (unpos m'.len n'.len).monotone.functor ⋙ φ.toOrderHom.monotone.functor =
      γ.monotone.functor ⋙ (unpos m.len n.len).monotone.functor :=
    CategoryTheory.Functor.ext (fun p ↦ h p) fun _ _ _ ↦ Subsingleton.elim _ _
  exact congrArg (· ⋙ σ) h'

/-- The restriction of a simplex of the nerve to the first block of `[m] ⊗ [n]`. -/
theorem map_inl' (m n : SimplexCategory) (σ : ComposableArrows D (m.len + n.len + 1)) :
    (nerve D).map (inl' m n).op σ = (inclLeft m.len n.len).monotone.functor ⋙ split σ := by
  have h' : (inl' m n).toOrderHom.monotone.functor =
      (inclLeft m.len n.len).monotone.functor ⋙ (unpos m.len n.len).monotone.functor :=
    CategoryTheory.Functor.ext (fun i ↦ inl'_toOrderHom m n i) fun _ _ _ ↦ Subsingleton.elim _ _
  exact congrArg (· ⋙ σ) h'

/-- The restriction of a simplex of the nerve to the second block of `[m] ⊗ [n]`. -/
theorem map_inr' (m n : SimplexCategory) (σ : ComposableArrows D (m.len + n.len + 1)) :
    (nerve D).map (inr' m n).op σ = (inclRight m.len n.len).monotone.functor ⋙ split σ := by
  have h' : (inr' m n).toOrderHom.monotone.functor =
      (inclRight m.len n.len).monotone.functor ⋙ (unpos m.len n.len).monotone.functor :=
    CategoryTheory.Functor.ext (fun i ↦ inr'_toOrderHom m n i) fun _ _ _ ↦ Subsingleton.elim _ _
  exact congrArg (· ⋙ σ) h'

end Nerve

section Join

universe v₁ u₁ v₂ u₂

variable {J : Type u₁} [Category.{v₁} J] {D : Type u₂} [Category.{v₂} D] (F : J ⥤ D) {a c : ℕ}

open JoinPos

/-- The chain `F x₀ ⟶ ⋯ ⟶ F x_a ⟶ s₀ ⟶ ⋯ ⟶ s_c` of a chain `x` of the index category followed
by a chain `S` of cocones under `F`, as a functor on the positions of `[a] ⊗ [c]`: the arrows
from the first block to the second are the legs of the cocones. -/
def joinFunctor (x : Fin (a + 1) ⥤ J) (S : Fin (c + 1) ⥤ Cocone F) : JoinPos a c ⥤ D where
  obj p := match p with
    | Sum.inlₗ i => F.obj (x.obj i)
    | Sum.inrₗ k => (S.obj k).pt
  map {p q} f := match p, q, f with
    | Sum.inlₗ _, Sum.inlₗ _, f =>
      F.map (x.map (homOfLE (Sum.Lex.inl_le_inl_iff.1 (leOfHom f))))
    | Sum.inlₗ i, Sum.inrₗ k, _ => (S.obj k).ι.app (x.obj i)
    | Sum.inrₗ _, Sum.inlₗ _, f => (Sum.Lex.not_inr_le_inl (leOfHom f)).elim
    | Sum.inrₗ _, Sum.inrₗ _, f =>
      (S.map (homOfLE (Sum.Lex.inr_le_inr_iff.1 (leOfHom f)))).hom
  map_id p := by
    cases p using JoinPos.cases with
    | left i =>
      change F.map (x.map (homOfLE _)) = 𝟙 _
      rw [Subsingleton.elim (homOfLE _) (𝟙 i), x.map_id, F.map_id]
    | right k =>
      change (S.map (homOfLE _)).hom = 𝟙 _
      rw [Subsingleton.elim (homOfLE _) (𝟙 k), S.map_id]
      rfl
  map_comp {p q r} f g := by
    cases p using JoinPos.cases with
    | left i =>
      cases q using JoinPos.cases with
      | left j =>
        cases r using JoinPos.cases with
        | left l =>
          change F.map (x.map (homOfLE _)) = F.map (x.map (homOfLE _)) ≫ F.map (x.map (homOfLE _))
          rw [← F.map_comp, ← x.map_comp]
          rfl
        | right l =>
          change (S.obj l).ι.app (x.obj i) = F.map (x.map (homOfLE _)) ≫ (S.obj l).ι.app (x.obj j)
          exact ((S.obj l).w _).symm
      | right j =>
        cases r using JoinPos.cases with
        | left l => exact (Sum.Lex.not_inr_le_inl (leOfHom g)).elim
        | right l =>
          change (S.obj l).ι.app (x.obj i) = (S.obj j).ι.app (x.obj i) ≫ (S.map (homOfLE _)).hom
          exact ((S.map _).w _).symm
    | right i =>
      cases q using JoinPos.cases with
      | left j => exact (Sum.Lex.not_inr_le_inl (leOfHom f)).elim
      | right j =>
        cases r using JoinPos.cases with
        | left l => exact (Sum.Lex.not_inr_le_inl (leOfHom g)).elim
        | right l =>
          change (S.map (homOfLE _)).hom = (S.map (homOfLE _)).hom ≫ (S.map (homOfLE _)).hom
          rw [← Cocone.category_comp_hom, ← S.map_comp]
          rfl

/-- On the first block the chain of `x` and `S` is the image of `x` under `F`. -/
theorem inclLeft_joinFunctor (x : Fin (a + 1) ⥤ J) (S : Fin (c + 1) ⥤ Cocone F) :
    (JoinPos.inclLeft a c).monotone.functor ⋙ joinFunctor F x S = x ⋙ F :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i j f ↦ heq_of_eq <| by
    change F.map (x.map (homOfLE _)) = F.map (x.map f)
    rw [Subsingleton.elim (homOfLE _) f]

/-- On the second block the chain of `x` and `S` is the chain of the apexes of `S`. -/
theorem inclRight_joinFunctor (x : Fin (a + 1) ⥤ J) (S : Fin (c + 1) ⥤ Cocone F) :
    (JoinPos.inclRight a c).monotone.functor ⋙ joinFunctor F x S = S ⋙ Cocone.forget F :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i j f ↦ heq_of_eq <| by
    change (S.map (homOfLE _)).hom = (S.map f).hom
    rw [Subsingleton.elim (homOfLE _) f]

/-- The chain of `x` and `S` is natural in the two chains. -/
theorem map_joinFunctor {a' c' : ℕ} (φ : Fin (a' + 1) →o Fin (a + 1))
    (ψ : Fin (c' + 1) →o Fin (c + 1)) (x : Fin (a + 1) ⥤ J) (S : Fin (c + 1) ⥤ Cocone F) :
    (JoinPos.map φ ψ).monotone.functor ⋙ joinFunctor F x S =
      joinFunctor F (φ.monotone.functor ⋙ x) (ψ.monotone.functor ⋙ S) :=
  CategoryTheory.Functor.hext (fun p ↦ by cases p using JoinPos.cases <;> rfl) fun p q f ↦ by
    cases p using JoinPos.cases <;> cases q using JoinPos.cases
    · exact HEq.rfl
    · exact HEq.rfl
    · exact (Sum.Lex.not_inr_le_inl (leOfHom f)).elim
    · exact HEq.rfl

end Join

section Slice

open JoinPos

variable {J D : Type (max u v)} [Category.{v} J] [Category.{v} D] (F : J ⥤ D)

/-- The simplex `F x₀ ⟶ ⋯ ⟶ F x_m ⟶ s₀ ⟶ ⋯ ⟶ s_n` of the nerve of `D` given by a simplex `x`
of the nerve of the index category and a simplex `S` of the nerve of the category of cocones
under `F`. -/
def joinSimplex {m n : SimplexCategory} (x : (nerve J).obj (op m))
    (S : (nerve (Cocone F)).obj (op n)) : (nerve D).obj (op (tensorObjOf m n)) :=
  unsplit (a := m.len) (c := n.len) (joinFunctor F x S)

/-- The simplices `joinSimplex F x S` are natural in `x` and `S`: a simplicial operator that
acts blockwise on positions carries one to the other. -/
theorem joinSimplex_map {m' m n' n : SimplexCategory} (g : m' ⟶ m) (θ : n' ⟶ n)
    (φ : tensorObjOf m' n' ⟶ tensorObjOf m n)
    (hφ : ∀ p, φ.toOrderHom (unpos m'.len n'.len p) =
      unpos m.len n.len (JoinPos.map g.toOrderHom θ.toOrderHom p))
    (x : (nerve J).obj (op m)) (S : (nerve (Cocone F)).obj (op n)) :
    joinSimplex F ((nerve J).map g.op x) ((nerve (Cocone F)).map θ.op S) =
      (nerve D).map φ.op (joinSimplex F x S) :=
  split_injective (a := m'.len) (c := n'.len) ((split_unsplit _).trans
    ((map_joinFunctor F g.toOrderHom θ.toOrderHom x S).symm.trans
      ((congrArg (fun T ↦ (JoinPos.map g.toOrderHom θ.toOrderHom).monotone.functor ⋙ T)
        (split_unsplit (joinFunctor F x S)).symm).trans (split_map φ _ hφ _).symm)))

/-- The first block of `joinSimplex F x S` is the image of `x` under `F`. -/
theorem map_inl'_joinSimplex {m n : SimplexCategory} (x : (nerve J).obj (op m))
    (S : (nerve (Cocone F)).obj (op n)) :
    (nerve D).map (inl' m n).op (joinSimplex F x S) = (nerveMap F).app _ x :=
  (map_inl' m n _).trans ((congrArg (fun T ↦ (inclLeft m.len n.len).monotone.functor ⋙ T)
    (split_unsplit (joinFunctor F x S))).trans (inclLeft_joinFunctor F x S))

/-- The second block of `joinSimplex F x S` is the chain of the apexes of `S`. -/
theorem map_inr'_joinSimplex {m n : SimplexCategory} (x : (nerve J).obj (op m))
    (S : (nerve (Cocone F)).obj (op n)) :
    (nerve D).map (inr' m n).op (joinSimplex F x S) = (nerveMap (Cocone.forget F)).app _ S :=
  (map_inr' m n _).trans ((congrArg (fun T ↦ (inclRight m.len n.len).monotone.functor ⋙ T)
    (split_unsplit (joinFunctor F x S))).trans (inclRight_joinFunctor F x S))

/-- The simplex of the slice of cocones under the nerve of `F` given by a chain of cocones under
`F`: the family of the simplices `joinSimplex F x S`. -/
noncomputable def coconeSimplex (n : SimplexCategory) (S : (nerve (Cocone F)).obj (op n)) :
    (sliceUnder (nerveMap F)).obj (op n) :=
  ⟨{ app b := ↾fun σ ↦ (match b, σ with
        | ⟨.star⟩, _ => (nerveMap (Cocone.forget F)).app _ S
        | ⟨.of _⟩, x => joinSimplex F x S)
     naturality := by
       rintro ⟨b | b⟩ ⟨b' | b'⟩ f <;> ext σ
       · exact joinSimplex_map F (WithInitial.down f.unop : b' ⟶ b) (𝟙 n) _
           (tensorHom_toOrderHom_unpos f.unop (𝟙 (WithInitial.of n))) σ S
       · exact (map_inr'_joinSimplex F σ S).symm
       · exact (show PEmpty from f.unop).elim
       · obtain rfl : f = 𝟙 _ := rfl
         simp only [CategoryTheory.Functor.map_id]
         rfl }, by
    rintro ⟨b⟩ σ
    cases b with
    | star => exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    | of y => exact map_inl'_joinSimplex F σ S⟩

/-- The map from the nerve of the category of cocones under `F` to the slice of cocones under
the nerve of `F`. -/
noncomputable def coconeMap : nerve (Cocone F) ⟶ sliceUnder (nerveMap F) where
  app n := ↾fun S ↦ coconeSimplex F n.unop S
  naturality n n' θ := by
    ext S
    refine Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))
    ext σ
    obtain ⟨b⟩ := b
    cases b with
    | star => rfl
    | of m =>
      exact joinSimplex_map F (𝟙 m) θ.unop _
        (tensorHom_toOrderHom_unpos (𝟙 (WithInitial.of m)) (inclusion.map θ.unop)) σ S

section Inverse

variable {F} {n : SimplexCategory} (η : (sliceUnder (nerveMap F)).obj (op n))

/-- The chain of the apexes of a simplex of the slice: its image under the forgetful map. -/
noncomputable def apexChain : ComposableArrows D n.len :=
  (apexMap (nerveMap F)).app (op n) η

/-- The component of a simplex `η` of the slice at a simplex `x` of the nerve of the index
category, read on positions. -/
noncomputable def component {m : SimplexCategory} (x : (nerve J).obj (op m)) :
    JoinPos m.len n.len ⥤ D :=
  split (η.1.app (op (WithInitial.of m)) x)

/-- On the first block a component of a simplex of the slice is the image of `x` under `F`. -/
theorem inclLeft_component {m : SimplexCategory} (x : (nerve J).obj (op m)) :
    (inclLeft m.len n.len).monotone.functor ⋙ component η x = x ⋙ F :=
  (map_inl' m n _).symm.trans (η.2 (op (WithInitial.of m)) x)

/-- On the second block a component of a simplex of the slice is its chain of apexes. -/
theorem inclRight_component {m : SimplexCategory} (x : (nerve J).obj (op m)) :
    (inclRight m.len n.len).monotone.functor ⋙ component η x = apexChain η :=
  (map_inr' m n _).symm.trans
    ((NatTrans.naturality_apply η.1
      (WithInitial.starInitial.to (WithInitial.of m)).op x).symm.trans
      (congrArg (η.1.app (op WithInitial.star))
        (Subsingleton.elim (α := ⊤_ (Type (max u v))) _ _)))

/-- The components of a simplex of the slice are natural in the simplex of the nerve of the
index category. -/
theorem component_map {m' m : SimplexCategory} (g : m' ⟶ m) (x : (nerve J).obj (op m)) :
    component η ((nerve J).map g.op x) =
      (JoinPos.map g.toOrderHom (𝟙 n : n ⟶ n).toOrderHom).monotone.functor ⋙ component η x := by
  have h : η.1.app (op (WithInitial.of m')) ((nerve J).map g.op x) =
      (nerve D).map (WithInitial.down (inclusion.map g ⊗ₘ 𝟙 (WithInitial.of n)) :
        tensorObjOf m' n ⟶ tensorObjOf m n).op (η.1.app (op (WithInitial.of m)) x) :=
    NatTrans.naturality_apply η.1 (inclusion.map g).op x
  exact (congrArg (split (a := m'.len) (c := n.len)) h).trans
    (split_map _ _ (tensorHom_toOrderHom_unpos (inclusion.map g) (𝟙 (WithInitial.of n))) _)

/-- The objects of a component of a simplex of the slice on the first block are the images of
the objects of `x` under `F`. -/
theorem component_obj_left {m : SimplexCategory} (x : (nerve J).obj (op m))
    (i : Fin (m.len + 1)) : (component η x).obj (Sum.inlₗ i) = F.obj (x.obj i) :=
  Functor.congr_obj (inclLeft_component η x) i

/-- The objects of a component of a simplex of the slice on the second block are the apexes. -/
theorem component_obj_right {m : SimplexCategory} (x : (nerve J).obj (op m))
    (k : Fin (n.len + 1)) :
    (component η x).obj (Sum.inrₗ k) = (apexChain η).obj k :=
  Functor.congr_obj (inclRight_component η x) k

/-- The arrows of a component of a simplex of the slice within the first block are the images
of the arrows of `x` under `F`. -/
theorem component_map_left_left {m : SimplexCategory} (x : (nerve J).obj (op m))
    {i i' : Fin (m.len + 1)} (h : i ≤ i') :
    (component η x).map (homOfLE (Sum.Lex.inl_le_inl_iff.2 h)) =
      eqToHom (component_obj_left η x i) ≫ F.map (x.map (homOfLE h)) ≫
        eqToHom (component_obj_left η x i').symm :=
  Functor.congr_hom (inclLeft_component η x) (homOfLE h)

/-- The arrows of a component of a simplex of the slice within the second block are the arrows
of the chain of apexes. -/
theorem component_map_right_right {m : SimplexCategory} (x : (nerve J).obj (op m))
    {k k' : Fin (n.len + 1)} (h : k ≤ k') :
    (component η x).map (homOfLE (Sum.Lex.inr_le_inr_iff.2 h)) =
      eqToHom (component_obj_right η x k) ≫
        (apexChain η).map (homOfLE h) ≫
        eqToHom (component_obj_right η x k').symm :=
  Functor.congr_hom (inclRight_component η x) (homOfLE h)

/-- The leg at `j` of the `k`-th cocone of a simplex of the slice. -/
noncomputable def leg (j : J) (k : Fin (n.len + 1)) :
    F.obj j ⟶ (apexChain η).obj k :=
  eqToHom (component_obj_left η (ComposableArrows.mk₀ j) 0).symm ≫
    (component η (ComposableArrows.mk₀ j)).map (homOfLE (Sum.Lex.inl_le_inr 0 k)) ≫
    eqToHom (component_obj_right η (ComposableArrows.mk₀ j) k)

/-- The leg at the object of a vertex `y` of the nerve of the index category is the arrow of the
component at `y` from the first block to the second. -/
theorem leg_eq_zero (y : (nerve J).obj (op (SimplexCategory.mk 0))) (k : Fin (n.len + 1)) :
    leg η (y.obj 0) k = eqToHom (component_obj_left η y 0).symm ≫
      (component η y).map (homOfLE (Sum.Lex.inl_le_inr 0 k)) ≫
      eqToHom (component_obj_right η y k) := by
  obtain ⟨j, rfl⟩ : ∃ j, y = ComposableArrows.mk₀ j := ⟨y.obj 0, ComposableArrows.ext₀ rfl⟩
  rfl

/-- The arrows of a component of a simplex of the slice from the first block to the second are
the legs. -/
theorem leg_eq {m : SimplexCategory} (x : (nerve J).obj (op m)) (i : Fin (m.len + 1))
    (k : Fin (n.len + 1)) :
    leg η (x.obj i) k = eqToHom (component_obj_left η x i).symm ≫
      (component η x).map (homOfLE (Sum.Lex.inl_le_inr i k)) ≫
      eqToHom (component_obj_right η x k) := by
  have h := Functor.congr_hom
    (component_map η (SimplexCategory.const (SimplexCategory.mk 0) m i) x)
    (homOfLE (Sum.Lex.inl_le_inr 0 k))
  refine (leg_eq_zero η
    ((nerve J).map (SimplexCategory.const (SimplexCategory.mk 0) m i).op x) k).trans ?_
  rw [h]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rfl

/-- The legs of a simplex of the slice are compatible with the arrows of the diagram. -/
theorem map_comp_leg {m : SimplexCategory} (x : (nerve J).obj (op m)) {i i' : Fin (m.len + 1)}
    (h : i ≤ i') (k : Fin (n.len + 1)) :
    F.map (x.map (homOfLE h)) ≫ leg η (x.obj i') k = leg η (x.obj i) k := by
  have hc : (component η x).map (homOfLE (Sum.Lex.inl_le_inr i k)) =
      (component η x).map (homOfLE (Sum.Lex.inl_le_inl_iff.2 h)) ≫
        (component η x).map (homOfLE (Sum.Lex.inl_le_inr i' k)) := by
    rw [← Functor.map_comp]
    rfl
  rw [leg_eq η x i k, leg_eq η x i' k, hc, component_map_left_left η x h]
  simp

/-- The legs of a simplex of the slice are compatible with the arrows of the chain of apexes. -/
theorem leg_comp_map {m : SimplexCategory} (x : (nerve J).obj (op m)) (i : Fin (m.len + 1))
    {k k' : Fin (n.len + 1)} (h : k ≤ k') :
    leg η (x.obj i) k ≫ (apexChain η).map (homOfLE h) = leg η (x.obj i) k' := by
  have hc : (component η x).map (homOfLE (Sum.Lex.inl_le_inr i k')) =
      (component η x).map (homOfLE (Sum.Lex.inl_le_inr i k)) ≫
        (component η x).map (homOfLE (Sum.Lex.inr_le_inr_iff.2 h)) := by
    rw [← Functor.map_comp]
    rfl
  rw [leg_eq η x i k, leg_eq η x i k', hc, component_map_right_right η x h]
  simp

/-- The chain of cocones under `F` given by a simplex of the slice. -/
noncomputable def coconeChain : Fin (n.len + 1) ⥤ Cocone F where
  obj k :=
    { pt := (apexChain η).obj k
      ι :=
        { app j := leg η j k
          naturality j j' f := by
            have h := map_comp_leg η (ComposableArrows.mk₁ f) (i := 0) (i' := 1) (Fin.zero_le _) k
            exact h.trans (Category.comp_id _).symm } }
  map {k k'} g :=
    { hom := (apexChain η).map g
      w := fun j ↦ leg_comp_map η (ComposableArrows.mk₀ j) 0 (leOfHom g) }
  map_id k := CoconeMorphism.ext _ _ ((apexChain η).map_id k)
  map_comp g g' := CoconeMorphism.ext _ _ ((apexChain η).map_comp g g')

/-- The chain of cocones of a simplex of the slice gives the components of the simplex back. -/
theorem joinFunctor_coconeChain {m : SimplexCategory} (x : (nerve J).obj (op m)) :
    joinFunctor F x (coconeChain η) = component η x := by
  refine CategoryTheory.Functor.ext (fun p ↦ ?_) fun p q f ↦ ?_
  · cases p using JoinPos.cases with
    | left i => exact (component_obj_left η x i).symm
    | right k => exact (component_obj_right η x k).symm
  · cases p using JoinPos.cases with
    | left i =>
      cases q using JoinPos.cases with
      | left i' =>
        change F.map (x.map (homOfLE (Sum.Lex.inl_le_inl_iff.1 (leOfHom f)))) =
          eqToHom (component_obj_left η x i).symm ≫
            (component η x).map
              (homOfLE (Sum.Lex.inl_le_inl_iff.2 (Sum.Lex.inl_le_inl_iff.1 (leOfHom f)))) ≫
            eqToHom (component_obj_left η x i')
        rw [component_map_left_left η x (Sum.Lex.inl_le_inl_iff.1 (leOfHom f))]
        simp
      | right k => exact leg_eq η x i k
    | right k =>
      cases q using JoinPos.cases with
      | left i' => exact (Sum.Lex.not_inr_le_inl (leOfHom f)).elim
      | right k' =>
        change (apexChain η).map (homOfLE (Sum.Lex.inr_le_inr_iff.1 (leOfHom f))) =
          eqToHom (component_obj_right η x k).symm ≫
            (component η x).map
              (homOfLE (Sum.Lex.inr_le_inr_iff.2 (Sum.Lex.inr_le_inr_iff.1 (leOfHom f)))) ≫
            eqToHom (component_obj_right η x k')
        rw [component_map_right_right η x (Sum.Lex.inr_le_inr_iff.1 (leOfHom f))]
        simp

/-- Every simplex of the slice is the simplex of its chain of cocones. -/
theorem coconeSimplex_coconeChain : coconeSimplex F n (coconeChain η) = η := by
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))
  ext σ
  obtain ⟨b⟩ := b
  cases b with
  | star =>
    obtain rfl : σ = Types.terminalIso.inv PUnit.unit :=
      Subsingleton.elim (α := ⊤_ (Type (max u v))) _ _
    rfl
  | of m =>
    exact split_injective (a := m.len) (c := n.len)
      ((split_unsplit _).trans (joinFunctor_coconeChain η σ))

end Inverse

/-- Two cocones with the same point and the same legs are equal. -/
theorem cocone_ext {s s' : Cocone F} (h : s.pt = s'.pt)
    (hι : ∀ j, s.ι.app j = s'.ι.app j ≫ eqToHom h.symm) : s = s' := by
  obtain ⟨pt, ι⟩ := s
  obtain ⟨pt', ι'⟩ := s'
  obtain rfl : pt = pt' := h
  congr 1
  ext j
  simpa using hι j

/-- The morphism of cocones given by an equality of cocones is, on points, the morphism given
by the equality of the points. -/
theorem eqToHom_hom {s s' : Cocone F} (h : s = s') :
    (eqToHom h).hom = eqToHom (congrArg Cocone.pt h) := by
  subst h
  rfl

/-- A chain of cocones is determined by its simplex of the slice. -/
theorem coconeSimplex_injective (n : SimplexCategory) :
    Function.Injective (coconeSimplex F n) := by
  intro (S : Fin (n.len + 1) ⥤ Cocone F) (S' : Fin (n.len + 1) ⥤ Cocone F)
    (h : coconeSimplex F n S = coconeSimplex F n S')
  have h1 : S ⋙ Cocone.forget F = S' ⋙ Cocone.forget F :=
    congrArg (fun η : (sliceUnder (nerveMap F)).obj (op n) ↦ apexChain η) h
  have h2 : ∀ j : J, joinFunctor F (ComposableArrows.mk₀ j) S =
      joinFunctor F (ComposableArrows.mk₀ j) S' := fun j ↦
    (split_unsplit _).symm.trans ((congrArg (fun η : (sliceUnder (nerveMap F)).obj (op n) ↦
      component η (ComposableArrows.mk₀ j)) h).trans (split_unsplit _))
  refine CategoryTheory.Functor.ext (fun k ↦ cocone_ext F (Functor.congr_obj h1 k) fun j ↦ ?_)
    fun k k' g ↦ CoconeMorphism.ext _ _ ?_
  · have h3 := Functor.congr_hom (h2 j) (homOfLE (Sum.Lex.inl_le_inr (0 : Fin (0 + 1)) k))
    have h4 : ∀ h : (joinFunctor F (ComposableArrows.mk₀ j) S).obj (Sum.inlₗ 0) =
        (joinFunctor F (ComposableArrows.mk₀ j) S').obj (Sum.inlₗ 0), eqToHom h = 𝟙 (F.obj j) :=
      fun _ ↦ rfl
    rw [h4] at h3
    exact h3.trans (Category.id_comp _)
  · rw [Cocone.category_comp_hom, Cocone.category_comp_hom, eqToHom_hom, eqToHom_hom]
    exact Functor.congr_hom h1 g

/-- In each dimension the simplices of the slice of cocones under the nerve of `F` are the chains
of cocones under `F`. -/
theorem coconeMap_app_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((coconeMap F).app n) :=
  ⟨coconeSimplex_injective F n.unop, fun η ↦ ⟨coconeChain η, coconeSimplex_coconeChain η⟩⟩

/-- The slice of cocones under the nerve of `F` is the nerve of the category of cocones under
`F`. -/
theorem isIso_coconeMap : IsIso (coconeMap F) := by
  have : ∀ n, IsIso ((coconeMap F).app n) := fun n ↦
    (isIso_iff_bijective _).2 (coconeMap_app_bijective F n)
  exact NatIso.isIso_of_isIso_app _

end Slice

section Vertex

open Simplicial

variable {J D : Type (max u v)} [Category.{v} J] [Category.{v} D]

/-- The vertex of the slice given by a cocone `s` has apex `s.pt` and legs the legs of `s`, and it
is a colimit vertex exactly when `s` is a colimit cocone. -/
theorem coconeSimplex_mk₀ (F : J ⥤ D) (s : Cocone F) :
    apex (coconeSimplex F ⦋0⦌ (ComposableArrows.mk₀ s)) = nerveEquiv.symm s.pt ∧
      (∀ j : J, ((coconeSimplex F ⦋0⦌ (ComposableArrows.mk₀ s)).1.app (op (WithInitial.of ⦋0⦌))
        (nerveEquiv.symm j) : (nerve D) _⦋1⦌) = ComposableArrows.mk₁ (s.ι.app j)) ∧
      (IsColimitVertex (coconeSimplex F ⦋0⦌ (ComposableArrows.mk₀ s)) ↔
        Nonempty (IsColimit s)) := by
  refine ⟨?_, fun j ↦ ?_, ?_⟩
  · exact nerveMap_app_mk₀ (Cocone.forget F) s
  · refine ComposableArrows.ext₁ rfl rfl ?_
    change s.ι.app j = 𝟙 _ ≫ s.ι.app j ≫ 𝟙 _
    rw [Category.id_comp]
    exact (Category.comp_id _).symm
  · have := isIso_coconeMap F
    exact ((isWeakEquivalence_toUnit_homSpace_iff_of_iso (asIso (coconeMap F))
      (nerveEquiv.symm s)).trans (isWeakEquivalence_toUnit_homSpace_nerve_iff_isInitial s)).trans
      (Cocone.isColimitEquivIsInitial s).nonempty_congr.symm

/-- The vertices of the slice `N(D)_{N(F)/}` are the cocones under `F`: every cocone `s` is the
vertex with apex `s.pt` and legs the legs of `s`, and this vertex is a colimit vertex exactly when
`s` is a colimit cocone. -/
theorem exists_vertex_nerveMap (F : J ⥤ D) (s : Cocone F) :
    ∃ c : (sliceUnder (nerveMap F)) _⦋0⦌, apex c = nerveEquiv.symm s.pt ∧
      (∀ j : J, (c.1.app (op (WithInitial.of ⦋0⦌)) (nerveEquiv.symm j) : (nerve D) _⦋1⦌) =
        ComposableArrows.mk₁ (s.ι.app j)) ∧
      (IsColimitVertex c ↔ Nonempty (IsColimit s)) :=
  ⟨_, coconeSimplex_mk₀ F s⟩

/-- Every vertex of the slice `N(D)_{N(F)/}` comes from a cocone under `F`. -/
theorem exists_cocone_nerveMap (F : J ⥤ D) (c : (sliceUnder (nerveMap F)) _⦋0⦌) :
    ∃ s : Cocone F, apex c = nerveEquiv.symm s.pt ∧
      (∀ j : J, (c.1.app (op (WithInitial.of ⦋0⦌)) (nerveEquiv.symm j) : (nerve D) _⦋1⦌) =
        ComposableArrows.mk₁ (s.ι.app j)) ∧
      (IsColimitVertex c ↔ Nonempty (IsColimit s)) := by
  obtain ⟨S, rfl⟩ := (coconeMap_app_bijective F (op ⦋0⦌)).2 c
  obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective S
  exact ⟨s, coconeSimplex_mk₀ F s⟩

/-- The apexes of the colimit vertices of the slice under the nerve of a functor `F` are the
points of the colimit cocones of `F`. -/
theorem exists_isColimitVertex_nerveMap_iff (F : J ⥤ D) (x : D) :
    (∃ c : (sliceUnder (nerveMap F)) _⦋0⦌, apex c = nerveEquiv.symm x ∧ IsColimitVertex c) ↔
      ∃ s : Cocone F, s.pt = x ∧ Nonempty (IsColimit s) := by
  constructor
  · rintro ⟨c, hx, hc⟩
    obtain ⟨s, hs, -, hiff⟩ := exists_cocone_nerveMap F c
    exact ⟨s, nerveEquiv.symm.injective (hs.symm.trans hx), hiff.1 hc⟩
  · rintro ⟨s, rfl, hs⟩
    obtain ⟨c, hc, -, hiff⟩ := exists_vertex_nerveMap F s
    exact ⟨c, hc, hiff.2 hs⟩

end Vertex

end SSet.sliceUnder
