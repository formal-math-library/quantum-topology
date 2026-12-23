import Canon.InfinityCat.CompositeAlgebra
import Canon.Lemmas.PointedMorita.CutSet
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Interval.Finset.Fin

/-!
# Subdivisions by sets of cuts

A morphism `ξ` from the corolla to `K` in `Δⁿ` consists of two labels in every direction.  A finite
set of cuts subdivides it: between the two labels there is, for every label strictly between them,
one vertex for each of the cuts.  So `ξ` factors into an active morphism and a cellular one.

## Main definitions

* `FactorizationHomology.FiniteChain`: nonempty finite subsets of a linear order, with the
  enumeration `FiniteChain.enum` and the inclusions `FiniteChain.place`.
* `FactorizationHomology.cutVertices`: the vertices between two labels.
* `FactorizationHomology.cutFactorisation`: the functor from sets of cuts to factorisations.
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace FactorizationHomology

/-- The nonempty finite subsets of a linear order. -/
abbrev FiniteChain (Ω : Type) : Type :=
  {S : Finset Ω // S.Nonempty}

namespace FiniteChain

variable {Ω : Type} [LinearOrder Ω]

/-- One less than the number of members: the number of steps between them. -/
def size (S : FiniteChain Ω) : ℕ := S.1.card - 1

/-- The members of a nonempty finite set in increasing order. -/
def enum (S : FiniteChain Ω) : Fin (S.size + 1) ≃o S.1 :=
  S.1.orderIsoOfFin (by rw [size, Nat.sub_add_cancel S.2.card_pos])

theorem monotone_enum (S : FiniteChain Ω) : Monotone fun e => (S.enum e : Ω) :=
  fun _ _ h => S.enum.monotone h

theorem exists_enum_eq (S : FiniteChain Ω) {ω : Ω} (h : ω ∈ S.1) : ∃ e, (S.enum e : Ω) = ω :=
  ⟨S.enum.symm ⟨ω, h⟩, congrArg Subtype.val (S.enum.apply_symm_apply _)⟩

/-- The place of each member of a set in a larger set. -/
def place {S T : FiniteChain Ω} (h : S ≤ T) :
    Fin (S.size + 1) →o Fin (T.size + 1) where
  toFun i := T.enum.symm ⟨S.enum i, h (S.enum i).2⟩
  monotone' _ _ hij := T.enum.symm.monotone (S.enum.monotone hij)

theorem enum_place {S T : FiniteChain Ω} (h : S ≤ T) (i) : (T.enum (place h i) : Ω) = S.enum i :=
  congrArg Subtype.val (T.enum.apply_symm_apply _)

theorem place_refl (S : FiniteChain Ω) (h : S ≤ S) (i) : place h i = i :=
  S.enum.injective (Subtype.ext (enum_place h i))

theorem place_trans {S T R : FiniteChain Ω} (h : S ≤ T) (h' : T ≤ R) (i) :
    place (h.trans h') i = place h' (place h i) :=
  R.enum.injective (Subtype.ext ((enum_place _ i).trans
    ((enum_place h' _).trans (enum_place h i)).symm))

end FiniteChain

section Vertices

variable {N : ℕ} {i j : Fin (N + 1)} {κ : Finset ℕ}

/-- The vertices between the labels `i` and `j`, for a finite set `κ` of cuts: one vertex with the
label `i`, one with the label `j`, and for every label strictly between `i` and `j` one vertex for
each member of `κ`. -/
def cutVertices (i j : Fin (N + 1)) (κ : Finset ℕ) : FiniteChain (Fin (N + 1) ×ₗ ℕ) :=
  ⟨insert (toLex (i, 0)) (insert (toLex (j, 1)) ((Finset.Ioo i j ×ˢ κ).map toLex.toEmbedding)),
    Finset.insert_nonempty _ _⟩

theorem mem_cutVertices {ω : Fin (N + 1) ×ₗ ℕ} : ω ∈ (cutVertices i j κ).1 ↔
    ω = toLex (i, 0) ∨ ω = toLex (j, 1) ∨
      (i < (ofLex ω).1 ∧ (ofLex ω).1 < j) ∧ (ofLex ω).2 ∈ κ := by
  rw [cutVertices, Finset.mem_insert, Finset.mem_insert, Finset.mem_map_equiv, Finset.mem_product,
    Finset.mem_Ioo]
  rfl

theorem cutVertices_mono {κ' : Finset ℕ} (h : κ ⊆ κ') : cutVertices i j κ ≤ cutVertices i j κ' :=
  Finset.insert_subset_insert _ (Finset.insert_subset_insert _
    (Finset.map_subset_map.2 (Finset.product_subset_product_right h)))

theorem le_of_mem_cutVertices (h : i ≤ j) {ω : Fin (N + 1) ×ₗ ℕ}
    (hω : ω ∈ (cutVertices i j κ).1) : toLex (i, 0) ≤ ω ∧ ω ≤ toLex (j, 1) := by
  have hij : toLex (i, 0) ≤ toLex (j, 1) :=
    Prod.Lex.toLex_le_toLex.2 (h.lt_or_eq.imp_right fun h => ⟨h, Nat.zero_le _⟩)
  rcases mem_cutVertices.1 hω with rfl | rfl | h'
  exacts [⟨le_rfl, hij⟩, ⟨hij, le_rfl⟩,
    ⟨Prod.Lex.le_iff.2 (.inl h'.1.1), Prod.Lex.le_iff.2 (.inl h'.1.2)⟩]

/-- The first vertex. -/
theorem enum_zero (h : i ≤ j) :
    ((cutVertices i j κ).enum 0 : Fin (N + 1) ×ₗ ℕ) = toLex (i, 0) := by
  obtain ⟨e, he⟩ := (cutVertices i j κ).exists_enum_eq (mem_cutVertices.2 (.inl rfl))
  exact (((cutVertices i j κ).monotone_enum (Fin.zero_le e)).trans_eq he).antisymm
    (le_of_mem_cutVertices h (Subtype.prop _)).1

/-- The last vertex. -/
theorem enum_last (h : i ≤ j) :
    ((cutVertices i j κ).enum (Fin.last _) : Fin (N + 1) ×ₗ ℕ) = toLex (j, 1) := by
  obtain ⟨e, he⟩ := (cutVertices i j κ).exists_enum_eq (mem_cutVertices.2 (.inr (.inl rfl)))
  exact (le_of_mem_cutVertices h (Subtype.prop _)).2.antisymm
    (he.symm.trans_le ((cutVertices i j κ).monotone_enum (Fin.le_last e)))

/-- A vertex between two others belongs to a cut. -/
theorem mem_of_enum (h : i ≤ j) {e : Fin ((cutVertices i j κ).size + 1)} (h₀ : 0 < e)
    (h₁ : e < Fin.last _) : (i < (ofLex ((cutVertices i j κ).enum e : Fin (N + 1) ×ₗ ℕ)).1 ∧
      (ofLex ((cutVertices i j κ).enum e : Fin (N + 1) ×ₗ ℕ)).1 < j) ∧
        (ofLex ((cutVertices i j κ).enum e : Fin (N + 1) ×ₗ ℕ)).2 ∈ κ := by
  rcases mem_cutVertices.1 ((cutVertices i j κ).enum e).2 with h' | h' | h'
  exacts [absurd ((cutVertices i j κ).enum.injective (Subtype.ext (h'.trans (enum_zero h).symm)))
      h₀.ne', absurd ((cutVertices i j κ).enum.injective (Subtype.ext
        (h'.trans (enum_last h).symm))) h₁.ne, h']

/-- The labels of the vertices. -/
def cutLabel (i j : Fin (N + 1)) (κ : Finset ℕ) :
    Fin ((cutVertices i j κ).size + 1) →o Fin (N + 1) where
  toFun e := (ofLex ((cutVertices i j κ).enum e : Fin (N + 1) ×ₗ ℕ)).1
  monotone' _ _ h := Prod.Lex.monotone_fst _ _ ((cutVertices i j κ).enum.monotone h)

/-- If there is a cut, neighbouring vertices have neighbouring labels or the same label. -/
theorem cutLabel_succ_le (hκ : κ.Nonempty) (h : i ≤ j) (e : Fin ((cutVertices i j κ).size)) :
    (cutLabel i j κ e.succ : ℕ) ≤ cutLabel i j κ e.castSucc + 1 := by
  by_contra! hlt
  have hj : cutLabel i j κ e.succ ≤ j := ((cutLabel i j κ).monotone (Fin.le_last _)).trans_eq
    (congrArg (fun ω => (ofLex ω).1) (enum_last h))
  have hi : i ≤ cutLabel i j κ e.castSucc := (congrArg (fun ω => (ofLex ω).1)
    (enum_zero h)).symm.trans_le ((cutLabel i j κ).monotone (Fin.zero_le _))
  obtain ⟨k, hk⟩ := hκ
  let v : Fin (N + 1) := ⟨cutLabel i j κ e.castSucc + 1, hlt.trans (Fin.is_lt _)⟩
  obtain ⟨e', he'⟩ := (cutVertices i j κ).exists_enum_eq (ω := toLex (v, k)) (mem_cutVertices.2
    (.inr (.inr ⟨⟨hi.trans_lt (Nat.lt_succ_self _), Fin.lt_def.2 (hlt.trans_le hj)⟩, hk⟩)))
  have hv : cutLabel i j κ e' = v := congrArg (fun ω => (ofLex ω).1) he'
  have h₁ : e.castSucc < e' := (cutLabel i j κ).monotone.reflect_lt (hv ▸ Nat.lt_succ_self _)
  have h₂ : e' < e.succ := (cutLabel i j κ).monotone.reflect_lt (hv ▸ hlt)
  exact (h₂.trans_le (Fin.castSucc_lt_iff_succ_le.1 h₁)).false

end Vertices

section Factorisation

variable {n : ℕ} {K : Fin n → SimplexCategory} (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of K)

/-- The lower label of a morphism from the corolla, in the direction `d`. -/
abbrev lowerEnd (d : Fin n) : Fin ((K d).len + 1) := (ξ d).toOrderHom 0

/-- The upper label of a morphism from the corolla, in the direction `d`. -/
abbrev upperEnd (d : Fin n) : Fin ((K d).len + 1) := (ξ d).toOrderHom 1

theorem lowerEnd_le (d : Fin n) : lowerEnd ξ d ≤ upperEnd ξ d :=
  (ξ d).toOrderHom.monotone (Fin.zero_le _)

/-- The vertices between the labels of `ξ` in the direction `d`. -/
abbrev verticesIn (κ : CutSet.{u}) (d : Fin n) : FiniteChain (Fin ((K d).len + 1) ×ₗ ℕ) :=
  cutVertices (lowerEnd ξ d) (upperEnd ξ d) κ.cuts

/-- The shapes of the subdivisions of `ξ` by sets of cuts. -/
def cutShape : CutSet.{u} ⥤ DeltaN.{u} n where
  obj κ := DeltaN.of fun d => ⦋(verticesIn ξ κ d).size⦌
  map f := fun _ => SimplexCategory.Hom.mk (FiniteChain.place (cutVertices_mono f.down))
  map_id κ := funext fun d => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun e =>
    FiniteChain.place_refl (verticesIn ξ κ d) le_rfl e))
  map_comp f g := funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun e =>
    FiniteChain.place_trans (cutVertices_mono f.down) (cutVertices_mono g.down) e))

/-- The labels of the vertices of a subdivision. -/
def cutOver (κ : CutSet.{u}) : (cutShape ξ).obj κ ⟶ DeltaN.of K :=
  fun d => SimplexCategory.Hom.mk (cutLabel (lowerEnd ξ d) (upperEnd ξ d) κ.cuts)

/-- The functor that sends a set of cuts to the subdivision of `ξ`. -/
def cutFactorisation : CutSet.{u} ⥤ DeltaN.ActCell ξ where
  obj κ := ⟨⟨(cutShape ξ).obj κ, fun _ => SimplexCategory.diag _, cutOver ξ κ⟩,
    fun _ => ⟨rfl, rfl⟩, fun d => cutLabel_succ_le κ.nonempty (lowerEnd_le ξ d),
    funext fun d => SimplexCategory.Hom.ext_one_left _ _
      (congrArg (fun ω => (ofLex ω).1) (enum_zero (lowerEnd_le ξ d)))
      (congrArg (fun ω => (ofLex ω).1) (enum_last (lowerEnd_le ξ d)))⟩
  map {_ κ'} f := ⟨(cutShape ξ).map f, funext fun d => SimplexCategory.Hom.ext_one_left _ _
      ((verticesIn ξ κ' d).enum.injective (Subtype.ext ((FiniteChain.enum_place
        (cutVertices_mono f.down) _).trans ((enum_zero (lowerEnd_le ξ d)).trans
          (enum_zero (lowerEnd_le ξ d)).symm))))
      ((verticesIn ξ κ' d).enum.injective (Subtype.ext ((FiniteChain.enum_place
        (cutVertices_mono f.down) _).trans ((enum_last (lowerEnd_le ξ d)).trans
          (enum_last (lowerEnd_le ξ d)).symm)))),
    funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun e =>
      congrArg (fun ω => (ofLex ω).1) (FiniteChain.enum_place (cutVertices_mono f.down) e)))⟩
  map_id κ := Subtype.ext ((cutShape ξ).map_id κ)
  map_comp f g := Subtype.ext ((cutShape ξ).map_comp f g)

end Factorisation

end FactorizationHomology
