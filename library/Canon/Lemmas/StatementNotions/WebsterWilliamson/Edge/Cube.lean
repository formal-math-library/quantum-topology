import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConeFunctor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-!
# The complex of a cube

A cube in an additive category is a functor from the subsets of a finite set. The vertices with `c`
elements form the term of degree `c` of its complex, and the differential is the alternating sum of
the edges.

## Main definitions and results

* `StatementNotions.WebsterWilliamson.Edge.cubeComplex`: the complex of a cube, as a functor.
* `StatementNotions.WebsterWilliamson.Edge.toLayer`: the maps of a vertex into the complex.
* `StatementNotions.WebsterWilliamson.Edge.toLayer_cubeD`: the differential on a vertex.
-/

universe v u

open CategoryTheory Limits

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A] {m : ℕ}

/-- The vertices of a cube with `c` elements. -/
abbrev Layer (m : ℕ) (c : ℤ) : Type := {T : Finset (Fin m) // (T.card : ℤ) = c}

/-- The sign of the edge of a cube that adds `a` to `T`. -/
def edgeSign (a : Fin m) (T : Finset (Fin m)) : ℤ := (-1) ^ (T.filter (· < a)).card

theorem edgeSign_insert_of_lt {a b : Fin m} (h : a < b) {T : Finset (Fin m)} (ha : a ∉ T) :
    edgeSign b (insert a T) = -edgeSign b T := by
  rw [edgeSign, Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem (by simp [ha]),
    pow_succ, edgeSign]
  ring

theorem edgeSign_insert_of_le {a b : Fin m} (h : b ≤ a) (T : Finset (Fin m)) :
    edgeSign b (insert a T) = edgeSign b T := by
  rw [edgeSign, Finset.filter_insert, if_neg h.not_gt, edgeSign]

theorem edgeSign_mul_edgeSign_insert {a b : Fin m} {T : Finset (Fin m)} (ha : a ∉ T) (hb : b ∉ T)
    (h : a ≠ b) :
    edgeSign a T * edgeSign b (insert a T) = -(edgeSign b T * edgeSign a (insert b T)) := by
  obtain h | h := h.lt_or_gt
  · rw [edgeSign_insert_of_lt h ha, edgeSign_insert_of_le h.le]
    ring
  · rw [edgeSign_insert_of_lt h hb, edgeSign_insert_of_le h.le]
    ring

theorem card_insert_layer {c : ℤ} (T : Layer m c) {a : Fin m} (h : a ∉ T.1) :
    ((insert a T.1).card : ℤ) = c + 1 := by
  rw [Finset.card_insert_of_notMem h, Nat.cast_add, T.2, Nat.cast_one]

variable (G : Finset (Fin m) ⥤ A)

/-- A map of a cube into a term of its complex. -/
def toLayer {T S : Finset (Fin m)} (h : T ≤ S) {c : ℤ} (hS : (S.card : ℤ) = c) :
    G.obj T ⟶ ⨁ fun S : Layer m c ↦ G.obj S.1 :=
  G.map (homOfLE h) ≫ biproduct.ι (fun S : Layer m c ↦ G.obj S.1) ⟨S, hS⟩

/-- The differential of the complex of a cube. -/
def cubeD (c c' : ℤ) :
    (⨁ fun T : Layer m c ↦ G.obj T.1) ⟶ ⨁ fun T : Layer m c' ↦ G.obj T.1 :=
  biproduct.desc fun T ↦ ∑ a, if h : a ∉ T.1 ∧ c + 1 = c' then
    edgeSign a T.1 • toLayer G (Finset.subset_insert a T.1) (h.2 ▸ card_insert_layer T h.1) else 0

theorem map_toLayer {T S U : Finset (Fin m)} (h : T ≤ S) (h' : S ≤ U) {c : ℤ}
    (hU : (U.card : ℤ) = c) : G.map (homOfLE h) ≫ toLayer G h' hU = toLayer G (h.trans h') hU := by
  rw [toLayer, toLayer, ← Category.assoc, ← Functor.map_comp]
  rfl

theorem toLayer_cubeD {T S : Finset (Fin m)} (h : T ≤ S) {c c' : ℤ} (hS : (S.card : ℤ) = c)
    (hc : c + 1 = c') :
    toLayer G h hS ≫ cubeD G c c' = ∑ a, if ha : a ∉ S then
      edgeSign a S • toLayer G (h.trans (Finset.subset_insert a S))
        (hc ▸ card_insert_layer ⟨S, hS⟩ ha) else 0 := by
  rw [toLayer, Category.assoc, cubeD, biproduct.ι_desc, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∉ S
  · rw [dif_pos ⟨ha, hc⟩, dif_pos ha, Preadditive.comp_zsmul, map_toLayer]
  · rw [dif_neg fun h ↦ ha h.1, dif_neg ha, comp_zero]

theorem toLayer_congr {T S S' : Finset (Fin m)} (e : S = S') (h : T ≤ S) (h' : T ≤ S') {c : ℤ}
    (hS : (S.card : ℤ) = c) (hS' : (S'.card : ℤ) = c) : toLayer G h hS = toLayer G h' hS' := by
  subst e
  rfl

theorem toLayer_le_refl {c : ℤ} (T : Layer m c) :
    toLayer G le_rfl T.2 = biproduct.ι (fun T : Layer m c ↦ G.obj T.1) T :=
  (congrArg (· ≫ _) (G.map_id T.1)).trans (Category.id_comp _)

variable {G} in
theorem toLayer_map {H : Finset (Fin m) ⥤ A} (α : G ⟶ H) {T S : Finset (Fin m)} (h : T ≤ S) {c : ℤ}
    (hS : (S.card : ℤ) = c) :
    toLayer G h hS ≫ biproduct.map (fun S : Layer m c ↦ α.app S.1) = α.app T ≫ toLayer H h hS := by
  simp [toLayer]

theorem cubeD_comp_cubeD {c c' c'' : ℤ} (h : c + 1 = c') (h' : c' + 1 = c'') :
    cubeD G c c' ≫ cubeD G c' c'' = 0 := by
  refine biproduct.hom_ext' _ _ fun T ↦ ?_
  rw [← toLayer_le_refl, ← Category.assoc, toLayer_cubeD G le_rfl T.2 h, Preadditive.sum_comp,
    comp_zero]
  let f (p : Fin m × Fin m) : G.obj T.1 ⟶ ⨁ fun T : Layer m c'' ↦ G.obj T.1 :=
    if hp : p.1 ∉ T.1 ∧ p.2 ∉ insert p.1 T.1 then
      (edgeSign p.1 T.1 * edgeSign p.2 (insert p.1 T.1)) •
        toLayer G ((Finset.subset_insert p.1 T.1).trans (Finset.subset_insert p.2 _))
          (h' ▸ card_insert_layer ⟨_, h ▸ card_insert_layer T hp.1⟩ hp.2) else 0
  have key : ∑ p, f p = 0 := by
    refine Finset.sum_involution (fun p _ ↦ p.swap) (fun ⟨a, b⟩ _ ↦ ?_) (fun ⟨a, b⟩ _ hp e ↦ ?_)
      (fun _ _ ↦ Finset.mem_univ _) fun _ _ ↦ rfl
    · by_cases hp : a ∉ T.1 ∧ b ∉ insert a T.1
      · have hb : b ∉ T.1 := fun h ↦ hp.2 (Finset.mem_insert_of_mem h)
        have hab : a ≠ b := fun h ↦ hp.2 (h ▸ Finset.mem_insert_self _ _)
        have hp' : b ∉ T.1 ∧ a ∉ insert b T.1 := ⟨hb, by simp [hab, hp.1]⟩
        simp only [f, Prod.swap_prod_mk, dif_pos hp, dif_pos hp']
        rw [edgeSign_mul_edgeSign_insert hp.1 hb hab, neg_smul, neg_add_eq_zero]
        exact congrArg _ (toLayer_congr G (Finset.insert_comm _ _ _) _ _ _ _)
      · have hp' : ¬(b ∉ T.1 ∧ a ∉ insert b T.1) := by
          simp only [Finset.mem_insert, not_or, eq_comm] at hp ⊢
          tauto
        simp only [f, Prod.swap_prod_mk, dif_neg hp, dif_neg hp', add_zero]
    · obtain rfl : b = a := congrArg Prod.fst e
      exact hp (dif_neg fun h ↦ h.2 (Finset.mem_insert_self _ _))
  rw [← key, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∉ T.1
  · rw [dif_pos ha, Preadditive.zsmul_comp, toLayer_cubeD G _ _ h', Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : b ∉ insert a T.1
    · simp only [f, dif_pos hb, dif_pos (And.intro ha hb), smul_smul]
    · simp only [f, dif_neg hb, smul_zero, dif_neg fun h : a ∉ T.1 ∧ b ∉ insert a T.1 ↦ hb h.2]
  · rw [dif_neg ha, zero_comp]
    exact (Finset.sum_eq_zero fun b _ ↦ dif_neg fun h ↦ ha h.1).symm

/-- The complex of a cube: its term in degree `c` is the sum of the vertices with `c` elements. -/
def cubeComplex : (Finset (Fin m) ⥤ A) ⥤ CochainComplex A ℤ where
  obj G :=
    { X c := ⨁ fun T : Layer m c ↦ G.obj T.1
      d := cubeD G
      shape c c' h := biproduct.hom_ext' _ _ fun T ↦ by
        rw [cubeD, biproduct.ι_desc, comp_zero]
        exact Finset.sum_eq_zero fun a _ ↦ dif_neg fun h' ↦ h h'.2
      d_comp_d' _ _ _ h h' := cubeD_comp_cubeD G h h' }
  map α :=
    { f c := biproduct.map fun T ↦ α.app T.1
      comm' c c' h := biproduct.hom_ext' _ _ fun T ↦ by
        rw [← toLayer_le_refl, ← Category.assoc, ← Category.assoc, toLayer_map, Category.assoc,
          toLayer_cubeD _ _ _ h, toLayer_cubeD _ _ _ h, Preadditive.comp_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a ∉ T.1
        · rw [dif_pos ha, dif_pos ha, Preadditive.comp_zsmul, Preadditive.zsmul_comp, toLayer_map]
        · rw [dif_neg ha, dif_neg ha, comp_zero, zero_comp] }
  map_id G := by
    ext
    simp
  map_comp α β := by
    ext
    simp

end StatementNotions.WebsterWilliamson.Edge
