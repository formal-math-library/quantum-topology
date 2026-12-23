/-
Cocycles on diagrams of cuts.
-/
import Canon.StatementNotions.AInfinityTensorProduct

/-!
# Cocycles on diagrams of cuts

The diagram on the finite sets of cuts of an interval at two and three cuts, and the cocycles on its
maps that are given by their values at two cuts.

## Main definitions

* `PLBlob.CutDiagram.cocycleSum`: the cocycle.

## Main results

* `PLBlob.CutDiagram.glue_first`, `PLBlob.CutDiagram.glue_second`, `PLBlob.CutDiagram.glue_third`:
  forgetting one of three cuts.
* `PLBlob.CutDiagram.cocycleSum_add`: the cocycle is additive.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace PLBlob.CutDiagram

universe v u

variable {C Obj : Type} [LinearOrder C] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {H : ∀ u v : C × Obj, u.1 < v.1 → V} {E S : C × Obj → V}
  (c : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    H u v h ⊗ H v w h' ⟶ H u w (h.trans h'))
  (e : ∀ (u v : C × Obj) (h : u.1 < v.1), H u v h ⊗ E v ⟶ E u)
  (s : ∀ (u v : C × Obj) (h : u.1 < v.1), S u ⊗ H u v h ⟶ S v)

theorem pairwise₂ {u v : C × Obj} (h : u.1 < v.1) : [u, v].Pairwise (·.1 < ·.1) :=
  List.pairwise_pair.2 h

theorem pairwise₃ {u v w : C × Obj} (h : u.1 < v.1) (h' : v.1 < w.1) :
    [u, v, w].Pairwise (·.1 < ·.1) := by simp [h, h', h.trans h']

/-- Forgetting the second of three cuts. -/
theorem glue_second {u v w : C × Obj} (h : u.1 < v.1) (h' : v.1 < w.1)
    (hl : [u, w].Sublist [u, v, w]) :
    glue c e s [u, v, w] [u, w] (pairwise₃ h h') hl (List.cons_ne_nil _ _) =
      S u ◁ ((α_ _ _ _).inv ≫ c u v w h h' ▷ E w) := by
  refine (glue_keep c e s u [v, w] [w] _ ((List.Sublist.refl [w]).cons v)).trans ?_
  rw [upperMap_drop c e u v [w] [w] _ (List.Sublist.refl [w]), upperMap_refl,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

/-- Forgetting the third of three cuts. -/
theorem glue_third {u v w : C × Obj} (h : u.1 < v.1) (h' : v.1 < w.1)
    (hl : [u, v].Sublist [u, v, w]) :
    glue c e s [u, v, w] [u, v] (pairwise₃ h h') hl (List.cons_ne_nil _ _) =
      S u ◁ (H u v h ◁ e v w h') := by
  refine (glue_keep c e s u [v, w] [v] _ ((List.nil_sublist [w]).cons_cons v)).trans ?_
  rw [upperMap_keep c e u v [w] [] _ (List.nil_sublist [w]),
    upperMap_drop c e v w [] [] _ (List.nil_sublist []), upperMap_refl,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

/-- Forgetting the first of three cuts. -/
theorem glue_first {u v w : C × Obj} (h : u.1 < v.1) (h' : v.1 < w.1)
    (hl : [v, w].Sublist [u, v, w]) :
    glue c e s [u, v, w] [v, w] (pairwise₃ h h') hl (List.cons_ne_nil _ _) =
      (α_ _ _ _).inv ≫ s u v h ▷ (H v w h' ⊗ E w) := by
  refine (glue_drop c e s u v [v, w] [w] _ (List.Sublist.refl _)).trans ?_
  rw [upperMap_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

section Cocycle

omit [LinearOrder C] in
theorem pair_sublist {u v : C × Obj} {l l' : List (C × Obj)}
    (hl : (v :: l').Sublist (u :: l)) (hv : u ≠ v) : [u, v].Sublist (u :: l) :=
  (List.singleton_sublist.2 ((hl.of_cons_of_ne hv.symm).subset List.mem_cons_self)).cons_cons u

theorem fst_lt {u v : C × Obj} {l l' : List (C × Obj)} (h : (u :: l).Pairwise (·.1 < ·.1))
    (hl : (v :: l').Sublist (u :: l)) (hv : u ≠ v) : u.1 < v.1 :=
  (List.pairwise_cons.1 h).1 v ((hl.of_cons_of_ne hv.symm).subset List.mem_cons_self)

variable [Preadditive V] {T : V}
  (δ : ∀ (u v : C × Obj) (h : u.1 < v.1), pieces H E S [u, v] (pairwise₂ h) ⟶ T)

/-- The value of `δ` at the first cut and the first one that is not forgotten. -/
def cocycle : ∀ (l l' : List (C × Obj)) (h : l.Pairwise (·.1 < ·.1)) (_ : l'.Sublist l), l' ≠ [] →
    (pieces H E S l h ⟶ T)
  | _, [], _, _, hne => absurd rfl hne
  | [], v :: _, _, hl, _ => absurd (List.sublist_nil.1 hl) (List.cons_ne_nil v _)
  | u :: l, v :: _, h, hl, _ => open scoped Classical in
    if hv : u = v then 0
    else glue c e s (u :: l) [u, v] h (pair_sublist hl hv) (List.cons_ne_nil u _) ≫
      δ u v (fst_lt h hl hv)

variable (hc : ∀ (u v w x : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1) (h'' : w.1 < x.1),
    c u v w h h' ▷ _ ≫ c u w x (h.trans h') h'' =
      (α_ _ _ _).hom ≫ _ ◁ c v w x h' h'' ≫ c u v x h (h'.trans h''))
  (he : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    c u v w h h' ▷ _ ≫ e u w (h.trans h') = (α_ _ _ _).hom ≫ _ ◁ e v w h' ≫ e u v h)
  (hs : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    s u v h ▷ _ ≫ s v w h' = (α_ _ _ _).hom ≫ _ ◁ c u v w h h' ≫ s u w (h.trans h'))
  (hδ : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    glue c e s [u, v, w] [u, w] (pairwise₃ h h') (by simp) (by simp) ≫ δ u w (h.trans h') =
      glue c e s [u, v, w] [u, v] (pairwise₃ h h') (by simp) (by simp) ≫ δ u v h +
        glue c e s [u, v, w] [v, w] (pairwise₃ h h') (by simp) (by simp) ≫ δ v w h')
include hc he hs hδ

theorem cocycle_add (l l' l'' : List (C × Obj)) (h : l.Pairwise (·.1 < ·.1)) (hl : l'.Sublist l)
    (hl' : l''.Sublist l') (hne : l' ≠ []) (hne' : l'' ≠ []) :
    cocycle c e s δ l l'' h (hl'.trans hl) hne' = cocycle c e s δ l l' h hl hne +
      glue c e s l l' h hl hne ≫ cocycle c e s δ l' l'' (h.sublist hl) hl' hne' := by
  match l, l', l'', hl, hl' with
  | [], _, _, hl, _ => exact absurd (List.sublist_nil.1 hl) hne
  | _, [], _, _, _ => exact absurd rfl hne
  | _, _, [], _, _ => exact absurd rfl hne'
  | u :: l, v :: l', w :: l'', hl, hl' =>
    have hcomp := fun l'' hl' hne' =>
      glue_comp c e s hc he hs (u :: l) (v :: l') l'' h hl hl' hne hne'
    by_cases huv : u = v
    · subst huv
      rw [cocycle, cocycle, cocycle, dif_pos rfl, zero_add]
      split_ifs with hw
      · exact comp_zero.symm
      · rw [← Category.assoc, hcomp]
    by_cases hvw : v = w
    · subst hvw
      rw [cocycle, cocycle, cocycle, dif_neg huv, dif_pos rfl, comp_zero, add_zero]
    · have h1 := fst_lt h hl huv
      have h2 := fst_lt (h.sublist hl) hl' hvw
      have h3 : u ≠ w := fun e => (h1.trans h2).ne (congrArg Prod.fst e)
      have h4 : [u, v, w].Sublist (u :: l) :=
        ((pair_sublist hl' hvw).trans (hl.of_cons_of_ne (Ne.symm huv))).cons_cons u
      have k (l'') (hl') (hne) :=
        glue_comp c e s hc he hs (u :: l) [u, v, w] l'' h h4 hl' (List.cons_ne_nil _ _) hne
      rw [cocycle, cocycle, cocycle, dif_neg huv, dif_neg hvw, dif_neg h3, ← Category.assoc, hcomp,
        ← k [u, w] (by simp) (List.cons_ne_nil _ _), ← k [u, v] (by simp) (List.cons_ne_nil _ _),
        ← k [v, w] (by simp) (List.cons_ne_nil _ _), Category.assoc, Category.assoc, Category.assoc,
        ← Preadditive.comp_add, hδ u v w h1 h2]

omit hc he hs hδ

variable [∀ x : Finset C, HasCoproductsOfShape (x → Obj) V]

/-- The sum of these values over all labels. -/
def cocycleSum {x y : Finset C} (h : y ⊆ x) (hy : y.Nonempty) : ∐ summand H E S x ⟶ T :=
  Sigma.desc fun β => cocycle c e s δ _ _ (pairwise_labelled x β) (labelled_sublist h β)
    (labelled_ne_nil hy _)

theorem ι_cocycleSum {x y : Finset C} (h : y ⊆ x) (hy : y.Nonempty) (β : x → Obj) :
    Sigma.ι (summand H E S x) β ≫ cocycleSum c e s δ h hy =
      cocycle c e s δ _ _ (pairwise_labelled x β) (labelled_sublist h β) (labelled_ne_nil hy _) :=
  Sigma.ι_desc _ _

include hc he hs hδ in
theorem cocycleSum_add {x y z : Finset C} (h : y ⊆ x) (h' : z ⊆ y) (hy : y.Nonempty)
    (hz : z.Nonempty) : cocycleSum c e s δ (h'.trans h) hz =
      cocycleSum c e s δ h hy + sumGlue c e s h hy ≫ cocycleSum c e s δ h' hz :=
  Sigma.hom_ext _ _ fun β => by
    rw [Preadditive.comp_add, ← Category.assoc, ι_sumGlue, Category.assoc, ι_cocycleSum,
      ι_cocycleSum, ι_cocycleSum]
    exact cocycle_add c e s δ hc he hs hδ _ _ _ _ _ _ _ _

end Cocycle

end PLBlob.CutDiagram

end
