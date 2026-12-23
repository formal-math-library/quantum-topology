/-
The closures of two braids in the two orders have the same coloured invariant.
-/
import Canon.Lemmas.Supplements.SurgeryInvariant.BraidRelations
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix

/-!
# Conjugation of coloured closed braids

The closures of the words `u v` and `v u` are the same link: a strand of the second one runs on
through `v`.  The trace of a composite does not depend on the order, so the two closures have the
same invariant, with the colours of the components carried along.

## Main definitions

* `Supplements.turn`: the component of the closure of `u v` that a component of the closure of
  `v u` becomes.

## Main results

* `Supplements.scalarTrace_wordHom_map`: the trace of a closed braid only depends on the colours
  of its labels.
* `Supplements.colouredBraidTrace_append_comm`: the closures of `u v` and `v u` have the same
  invariant.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open ReshetikhinTuraev (Component)

universe w w' v u

noncomputable section

namespace Supplements

section Rows

variable {G : Type w'} [Group G] {ι ι' : Type} {n : ℕ} (d : ι → G)

/-- A crossing exchanges the labels of its two strands. -/
theorem snd_crossRow : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)) (_ : i + 1 < r.length) (b : ℕ),
    ((crossRow d i e r)[b]?).map Prod.snd =
      (r[if b = i then i + 1 else if b = i + 1 then i else b]?).map Prod.snd
  | 0, true, _ :: _ :: _, _, 0 => rfl
  | 0, true, _ :: _ :: _, _, 1 => rfl
  | 0, true, _ :: _ :: _, _, b + 2 => by simp [crossRow]
  | 0, false, _ :: _ :: _, _, 0 => rfl
  | 0, false, _ :: _ :: _, _, 1 => rfl
  | 0, false, _ :: _ :: _, _, b + 2 => by simp [crossRow]
  | i + 1, e, _ :: _, _, 0 => by simp [crossRow]
  | i + 1, e, a :: r, h, b + 1 => by
    have := snd_crossRow i e r (Nat.lt_of_succ_lt_succ h) b
    simp only [crossRow, List.getElem?_cons_succ, this, Nat.add_right_cancel_iff]
    split_ifs <;> simp
  | 0, _, [], h, _ => by simp at h
  | 0, _, [_], h, _ => by simp at h
  | _ + 1, _, [], h, _ => by simp at h

/-- The strands of a word keep their labels: the one that ends in the position `b` at the top has
the label of the one that starts in the position `strandPerm w b` at the bottom. -/
theorem snd_wordRow : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)) (_ : r.length = n)
    (b : Fin n), ((wordRow d w r)[b.val]?).map Prod.snd =
      (r[(Braid.strandPerm w b).val]?).map Prod.snd
  | [], _, _, _ => rfl
  | a :: w, r, h, b => by
    have hlen : a.1.val + 1 < (wordRow d w r).length := by
      rw [length_wordRow, h]
      omega
    refine (snd_crossRow d a.1 a.2 (wordRow d w r) hlen b).trans ?_
    have hb : (if b.val = a.1.val then a.1.val + 1 else if b.val = a.1.val + 1 then a.1.val else
        b.val) = (Braid.BraidGroup.adjSwap n a.1 b).val := by
      rw [Braid.BraidGroup.adjSwap, Equiv.swap_apply_def]
      simp only [Fin.ext_iff]
      split_ifs <;> simp_all
    rw [hb, snd_wordRow w r h]
    rfl

/-- The row at the top of a word that follows another one. -/
theorem wordRow_append (u v : List (Fin (n - 1) × Bool)) (r : List (G × ι)) :
    wordRow d (u ++ v) r = wordRow d u (wordRow d v r) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (crossRow d a.1.val a.2) ih

variable (f : ι' → ι)

/-- Crossings commute with a change of the labels. -/
theorem crossRow_map : ∀ (i : ℕ) (e : Bool) (r : List (G × ι')),
    (crossRow (d ∘ f) i e r).map (Prod.map id f) = crossRow d i e (r.map (Prod.map id f))
  | 0, true, _ :: _ :: _ => rfl
  | 0, false, _ :: _ :: _ => rfl
  | i + 1, e, _ :: r => congrArg (_ :: ·) (crossRow_map i e r)
  | 0, true, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [] => rfl
  | 0, false, [_] => rfl
  | _ + 1, _, [] => rfl

/-- Words commute with a change of the labels. -/
theorem wordRow_map : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι')),
    (wordRow (d ∘ f) w r).map (Prod.map id f) = wordRow d w (r.map (Prod.map id f))
  | [], _ => rfl
  | a :: w, r => (crossRow_map d f a.1 a.2 _).trans (congrArg _ (wordRow_map w r))

end Rows

section Heq

variable {C : Type u} [Category.{v} C]

/-- Composites of equal morphisms between equal objects. -/
theorem comp_heq {A A' B B' D D' : C} (hA : A = A') (hB : B = B') (hD : D = D') {f : A ⟶ B}
    {f' : A' ⟶ B'} (hf : f ≍ f') {g : B ⟶ D} {g' : B' ⟶ D'} (hg : g ≍ g') : f ≫ g ≍ f' ≫ g' := by
  subst hA hB hD
  rw [eq_of_heq hf, eq_of_heq hg]

variable [MonoidalCategory C]

/-- Equal morphisms between equal objects beside a further strand. -/
theorem whiskerLeft_heq (Z : C) {A A' B B' : C} (hA : A = A') (hB : B = B') {f : A ⟶ B}
    {f' : A' ⟶ B'} (hf : f ≍ f') : Z ◁ f ≍ Z ◁ f' := by
  subst hA hB
  rw [eq_of_heq hf]

/-- A morphism of the first two strands beside equal rows. -/
theorem row_heq {A B A' B' R R' : C} (g : A ⊗ B ⟶ A' ⊗ B') (h : R = R') :
    (α_ A B R).inv ≫ g ▷ R ≫ (α_ A' B' R).hom ≍ (α_ A B R').inv ≫ g ▷ R' ≫ (α_ A' B' R').hom := by
  subst h
  rfl

end Heq

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι ι' : Type}
  {n : ℕ} (d : ι → G) (V : ι → C) (hV : ∀ c, S.grading.component (d c) (V c)) (f : ι' → ι)

/-- The object of a row only depends on the colours of its labels. -/
theorem rowObj_map : ∀ r : List (G × ι'),
    rowObj S (V ∘ f) r = rowObj S V (r.map (Prod.map id f))
  | [] => rfl
  | a :: r => congrArg ((S.action.F a.1).obj (V (f a.2)) ⊗ ·) (rowObj_map r)

/-- The morphism of a crossing only depends on the colours of the labels. -/
theorem crossHom_map : ∀ (i : ℕ) (e : Bool) (r : List (G × ι')),
    crossHom S (d ∘ f) (V ∘ f) (fun c => hV (f c)) i e r ≍
      crossHom S d V hV i e (r.map (Prod.map id f))
  | 0, true, _ :: _ :: r => row_heq _ (rowObj_map S V f r)
  | 0, false, _ :: _ :: r => row_heq _ (rowObj_map S V f r)
  | i + 1, e, _ :: r => whiskerLeft_heq _ (rowObj_map S V f r) ((rowObj_map S V f _).trans
      (congrArg (rowObj S V) (crossRow_map d f i e r))) (crossHom_map i e r)
  | 0, true, [] => HEq.rfl
  | 0, true, [_] => HEq.rfl
  | 0, false, [] => HEq.rfl
  | 0, false, [_] => HEq.rfl
  | _ + 1, _, [] => HEq.rfl

/-- The morphism of a word only depends on the colours of the labels. -/
theorem wordHom_map : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι')),
    wordHom S (d ∘ f) (V ∘ f) (fun c => hV (f c)) w r ≍ wordHom S d V hV w (r.map (Prod.map id f))
  | [], r => by
    have : ∀ {A B : C} (_ : A = B), 𝟙 A ≍ 𝟙 B := by
      rintro A _ rfl
      rfl
    exact this (rowObj_map S V f r)
  | a :: w, r => comp_heq (rowObj_map S V f r) ((rowObj_map S V f _).trans
      (congrArg (rowObj S V) (wordRow_map d f w r))) ((rowObj_map S V f _).trans
        (congrArg (rowObj S V) (wordRow_map d f (a :: w) r))) (wordHom_map w r) (by
          have := crossHom_map S d V hV f a.1 a.2 (wordRow (d ∘ f) w r)
          rwa [wordRow_map d f w r] at this)

/-- The morphism of a word that follows another one. -/
theorem wordHom_append (u v : List (Fin (n - 1) × Bool)) (r : List (G × ι)) :
    wordHom S d V hV (u ++ v) r ≫ eqToHom (congrArg (rowObj S V) (wordRow_append d u v r)) =
      wordHom S d V hV v r ≫ wordHom S d V hV u (wordRow d v r) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have key : ∀ {r₁ r₂ : List (G × ι)} (e : r₁ = r₂),
        crossHom S d V hV a.1.val a.2 r₁ ≫
            eqToHom (congrArg (fun r => rowObj S V (crossRow d a.1.val a.2 r)) e) =
          eqToHom (congrArg (rowObj S V) e) ≫ crossHom S d V hV a.1.val a.2 r₂ := by
      rintro _ _ rfl
      simp
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (key (wordRow_append d u v r))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ih).trans (Category.assoc _ _ _))

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The trace of a closed braid does not depend on how the row of its labels is written. -/
theorem scalarTrace_wordHom_congr (w : List (Fin (n - 1) × Bool)) {r₁ r₂ : List (G × ι)}
    (e : r₁ = r₂) (h : wordRow d w r₂ = r₂) :
    PivotalCategoryB.scalarTrace k
        (wordHom S d V hV w r₁ ≫ eqToHom (congrArg (rowObj S V) (by rw [e, h]))) =
      PivotalCategoryB.scalarTrace k
        (wordHom S d V hV w r₂ ≫ eqToHom (congrArg (rowObj S V) h)) := by
  subst e
  rfl

/-- The trace of a closed braid only depends on the colours of its labels. -/
theorem scalarTrace_wordHom_map (w : List (Fin (n - 1) × Bool)) (r : List (G × ι'))
    (h : wordRow (d ∘ f) w r = r) :
    PivotalCategoryB.scalarTrace k (wordHom S (d ∘ f) (V ∘ f) (fun c => hV (f c)) w r ≫
        eqToHom (congrArg (rowObj S (V ∘ f)) h)) =
      PivotalCategoryB.scalarTrace k (wordHom S d V hV w (r.map (Prod.map id f)) ≫
        eqToHom (congrArg (rowObj S V) ((wordRow_map d f w r).symm.trans
          (congrArg (List.map (Prod.map id f)) h)))) := by
  have key : ∀ {A A' B B' : C} (hA : A = A') (hB : B = B') (e : B = A) (e' : B' = A')
      {g : A ⟶ B} {g' : A' ⟶ B'}, g ≍ g' → PivotalCategoryB.scalarTrace k (g ≫ eqToHom e) =
        PivotalCategoryB.scalarTrace k (g' ≫ eqToHom e') := by
    rintro A _ B _ rfl rfl e e' g g' h
    rw [eq_of_heq h]
  exact key (rowObj_map S V f r) ((rowObj_map S V f _).trans
    (congrArg (rowObj S V) (wordRow_map d f w r))) _ _ (wordHom_map S d V hV f w r)

/-- The closures of `u v` and of `v u` have the same trace, the second word read from the row
between the two. -/
theorem scalarTrace_wordHom_append_comm (u v : List (Fin (n - 1) × Bool)) (r : List (G × ι))
    (h : wordRow d (u ++ v) r = r) (h' : wordRow d (v ++ u) (wordRow d v r) = wordRow d v r) :
    PivotalCategoryB.scalarTrace k
        (wordHom S d V hV (u ++ v) r ≫ eqToHom (congrArg (rowObj S V) h)) =
      PivotalCategoryB.scalarTrace k (wordHom S d V hV (v ++ u) (wordRow d v r) ≫
        eqToHom (congrArg (rowObj S V) h')) := by
  have h1 : wordRow d u (wordRow d v r) = r := (wordRow_append d u v r).symm.trans h
  have key : ∀ {r₁ r₂ : List (G × ι)} (e : r₁ = r₂), wordHom S d V hV v r₁ ≫
      eqToHom (congrArg (fun r => rowObj S V (wordRow d v r)) e) =
        eqToHom (congrArg (rowObj S V) e) ≫ wordHom S d V hV v r₂ := by
    rintro _ _ rfl
    simp
  have e1 : wordHom S d V hV (u ++ v) r ≫ eqToHom (congrArg (rowObj S V) h) =
      wordHom S d V hV v r ≫ wordHom S d V hV u (wordRow d v r) ≫
        eqToHom (congrArg (rowObj S V) h1) := by
    rw [← Category.assoc, ← wordHom_append, Category.assoc, eqToHom_trans]
  have e2 : wordHom S d V hV (v ++ u) (wordRow d v r) ≫ eqToHom (congrArg (rowObj S V) h') =
      (wordHom S d V hV u (wordRow d v r) ≫ eqToHom (congrArg (rowObj S V) h1)) ≫
        wordHom S d V hV v r := by
    rw [Category.assoc, ← key h1, ← Category.assoc, ← wordHom_append, Category.assoc, eqToHom_trans]
  rw [e1, e2, PivotalCategoryB.scalarTrace_comp_comm k]

/-- The component of the closure of `u v` through a position of the closure of `v u`: the strand
runs on through `v`. -/
def turn (u v : List (Fin (n - 1) × Bool)) : Component (v ++ u) → Component (u ++ v) :=
  Quotient.map (Braid.strandPerm v) fun a b (h : (Braid.strandPerm (v ++ u)).SameCycle a b) => by
    have h1 := h.conj (g := Braid.strandPerm v)
    rw [Braid.strandPerm_append, ← mul_assoc, mul_inv_cancel_right, ← Braid.strandPerm_append] at h1
    exact h1

/-- Different components stay different. -/
theorem turn_injective (u v : List (Fin (n - 1) × Bool)) : Function.Injective (turn u v) := by
  intro a b h
  obtain ⟨a, rfl⟩ := Component.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Component.mk_surjective _ b
  have h1 := (Component.mk_eq_mk_iff (u ++ v) _ _).1 h
  rw [Braid.strandPerm_append, ← mul_inv_cancel_right (Braid.strandPerm v * Braid.strandPerm u)
    (Braid.strandPerm v), mul_assoc (Braid.strandPerm v), ← Braid.strandPerm_append,
    Equiv.Perm.sameCycle_conj] at h1
  exact (Component.mk_eq_mk_iff (v ++ u) a b).2 (by simpa using h1)

/-- **The closures of `u v` and of `v u` have the same invariant**, with the labels `t'` that the
strands have between the two words. -/
theorem colouredBraidTrace_append_comm (u v : List (Fin (n - 1) × Bool)) (t : Fin n → G)
    (d : Component (u ++ v) → G) (V : Component (u ++ v) → C)
    (hV : ∀ c, S.grading.component (d c) (V c))
    (ht : wordRow d (u ++ v) (slotRow (u ++ v) t) = slotRow (u ++ v) t) :
    ∃ (t' : Fin n → G) (ht' : wordRow (d ∘ turn u v) (v ++ u) (slotRow (v ++ u) t') =
        slotRow (v ++ u) t'),
      (slotRow (v ++ u) t').map Prod.fst = (wordRow d v (slotRow (u ++ v) t)).map Prod.fst ∧
      colouredBraidTrace S (u ++ v) t d V hV ht =
        colouredBraidTrace S (v ++ u) t' (d ∘ turn u v) (V ∘ turn u v) (fun c => hV (turn u v c))
          ht' := by
  have hlen : (slotRow (u ++ v) t).length = n := List.length_ofFn
  have hlen' : (wordRow d v (slotRow (u ++ v) t)).length = n := (length_wordRow d v _).trans hlen
  let t' : Fin n → G := fun b => ((wordRow d v (slotRow (u ++ v) t))[b.val]'(by omega)).1
  have hrow : (slotRow (v ++ u) t').map (Prod.map id (turn u v)) =
      wordRow d v (slotRow (u ++ v) t) := by
    refine List.ext_getElem (by rw [List.length_map, hlen', slotRow, List.length_ofFn])
      fun b h1 h2 => Prod.ext ?_ ?_
    · simp [slotRow, t']
    · have hb : b < n := hlen' ▸ h2
      have h3 := snd_wordRow d v (slotRow (u ++ v) t) hlen ⟨b, hb⟩
      rw [List.getElem?_eq_getElem h2,
        List.getElem?_eq_getElem (by rw [hlen]; exact Fin.is_lt _)] at h3
      refine Eq.trans ?_ (Option.some_injective _ h3).symm
      simp [slotRow]
      rfl
  have h' : wordRow d (v ++ u) (wordRow d v (slotRow (u ++ v) t)) =
      wordRow d v (slotRow (u ++ v) t) := by
    rw [wordRow_append, ← wordRow_append d u v, ht]
  have ht' : wordRow (d ∘ turn u v) (v ++ u) (slotRow (v ++ u) t') = slotRow (v ++ u) t' := by
    refine List.map_injective_iff.2 (Function.injective_id.prodMap (turn_injective u v)) ?_
    rw [wordRow_map, hrow, h']
  refine ⟨t', ht', ?_, ?_⟩
  · rw [← hrow]
    simp
  · refine (scalarTrace_wordHom_append_comm S d V hV u v _ ht h').trans ?_
    refine Eq.trans ?_ (scalarTrace_wordHom_map S d V hV (turn u v) (v ++ u) _ ht').symm
    exact (scalarTrace_wordHom_congr S d V hV (v ++ u) hrow h').symm

end Supplements
