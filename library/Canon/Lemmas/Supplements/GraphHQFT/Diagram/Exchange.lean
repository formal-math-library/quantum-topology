/-
Pages on which coupons are exchanged.
-/
import Canon.FurtherTheory.GraphHQFT.CouponBraid
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.UnitBraiding

/-!
# The order of the coupons on a page

Two coupons that stand side by side on a page may change places if no edge of the page has slots of
both.  The value of the page stays the same.  So it is determined by the rows of coupons and strands
on the two edges of the page, together with the coupons without arcs.

## Main definitions and results

* `Supplements.GraphHQFT.rel_of_filter_eq`: the order of the entries of a page is determined by
  their order on the edges, up to exchanges.
* `Supplements.GraphHQFT.RowEq`: morphisms of rows that agree.
* `Supplements.GraphHQFT.rowEq_exchange`: the exchange of two morphisms of rows.
* `Supplements.GraphHQFT.rowEq_pageHom`: the value of a page is determined by its edges.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT (rowAppendIso)

universe w w' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT

section List

variable {α : Type*} {lower upper : α → Bool}

/-- Two entries of a page are apart if no edge of the page has slots of both. -/
def Apart (lower upper : α → Bool) (a b : α) : Prop :=
  (lower a = false ∨ lower b = false) ∧ (upper a = false ∨ upper b = false)

/-- The entries of a page in front of the first one on an edge are apart from it. -/
theorem exists_append_of_filter_eq {a : α} {l l' : List α}
    (h₀ : (a :: l).filter lower = l'.filter lower) (h₁ : (a :: l).filter upper = l'.filter upper)
    (h₂ : ((a :: l).filter fun a => !lower a && !upper a).Perm
      (l'.filter fun a => !lower a && !upper a)) :
    ∃ m m', l' = m ++ a :: m' ∧ ∀ b ∈ m, Apart lower upper a b := by
  cases ha : lower a <;> cases hb : upper a
  · have h : a ∈ l' := (List.mem_filter.1 (h₂.subset (List.mem_filter.2
      ⟨List.mem_cons_self, by simp [ha, hb]⟩))).1
    obtain ⟨m, m', rfl⟩ := List.append_of_mem h
    exact ⟨m, m', rfl, fun b _ => ⟨.inl ha, .inl hb⟩⟩
  · rw [List.filter_cons_of_pos hb, eq_comm, List.filter_eq_cons_iff] at h₁
    obtain ⟨m, m', rfl, h, -⟩ := h₁
    exact ⟨m, m', rfl, fun b hb => ⟨.inl ha, .inr (by simpa using h b hb)⟩⟩
  · rw [List.filter_cons_of_pos ha, eq_comm, List.filter_eq_cons_iff] at h₀
    obtain ⟨m, m', rfl, h, -⟩ := h₀
    exact ⟨m, m', rfl, fun b hm => ⟨.inr (by simpa using h b hm), .inl hb⟩⟩
  · rw [List.filter_cons_of_pos ha, eq_comm, List.filter_eq_cons_iff] at h₀
    obtain ⟨m, m', rfl, h, -⟩ := h₀
    refine ⟨m, m', rfl, fun b hm => ⟨.inr (by simpa using h b hm), .inr ?_⟩⟩
    rw [List.filter_append, List.filter_cons_of_pos hb, List.filter_cons_of_pos hb] at h₁
    rcases h' : m.filter upper with _ | ⟨c, n⟩
    · simpa using List.filter_eq_nil_iff.1 h' b hm
    · rw [h', List.cons_append, List.cons.injEq] at h₁
      have hc := (List.mem_filter.1 (h' ▸ List.mem_cons_self : c ∈ m.filter upper)).1
      exact absurd ha (h₁.1 ▸ h c hc)

/-- Without the entry `a` the rows on an edge of two pages still agree. -/
theorem filter_eq_of_cons {p : α → Bool} {a : α} {l m m' : List α}
    (h : (a :: l).filter p = (m ++ a :: m').filter p) (h' : ∀ b ∈ m, p a = false ∨ p b = false) :
    l.filter p = (m ++ m').filter p := by
  cases ha : p a
  · simpa [List.filter_append, ha] using h
  · have hm : m.filter p = [] := List.filter_eq_nil_iff.2 fun b hb => by
      simpa [ha] using h' b hb
    simpa [List.filter_append, ha, hm] using h

variable {r : List α → List α → Prop} (hr : ∀ l, r l l)
  (ht : ∀ {l l' l''}, r l l' → r l' l'' → r l l'') (hc : ∀ {l l'} a, r l l' → r (a :: l) (a :: l'))
  (hs : ∀ {a b} l, Apart lower upper a b → r (a :: b :: l) (b :: a :: l))
include hr ht hc hs

/-- An entry may be moved over entries that are apart from it. -/
theorem rel_move {a : α} {m : List α} : ∀ l : List α, (∀ b ∈ l, Apart lower upper a b) →
    r (a :: (l ++ m)) (l ++ a :: m)
  | [], _ => hr _
  | b :: l, h => ht (hs _ (h b List.mem_cons_self))
      (hc b (rel_move l fun c hc => h c (List.mem_cons_of_mem b hc)))

/-- **The order of the entries of a page** is determined by their order on both edges, up to
exchanges of entries that are apart. -/
theorem rel_of_filter_eq : ∀ l l' : List α, l.filter lower = l'.filter lower →
    l.filter upper = l'.filter upper → (l.filter fun a => !lower a && !upper a).Perm
      (l'.filter fun a => !lower a && !upper a) → r l l'
  | [], l', h₀, h₁, h₂ => by
    obtain rfl : l' = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
      have h₀ := List.filter_eq_nil_iff.1 h₀.symm a ha
      have h₁ := List.filter_eq_nil_iff.1 h₁.symm a ha
      have h₂ := List.filter_eq_nil_iff.1 h₂.nil_eq.symm a ha
      simp_all
    exact hr _
  | a :: l, l', h₀, h₁, h₂ => by
    obtain ⟨m, m', rfl, h⟩ := exists_append_of_filter_eq h₀ h₁ h₂
    refine ht (hc a (rel_of_filter_eq l (m ++ m') (filter_eq_of_cons h₀ fun b hb => (h b hb).1)
      (filter_eq_of_cons h₁ fun b hb => (h b hb).2) ?_)) (rel_move hr ht hc hs m h)
    have h₃ := h₂.trans (List.perm_middle.filter _)
    rw [List.filter_cons, List.filter_cons] at h₃
    split_ifs at h₃
    exacts [h₃.cons_inv, h₃]

end List

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

section Unit

variable (s : 𝟙_ C ⟶ 𝟙_ C)
include S

/-- An endomorphism of the unit object acts on an object from both sides alike. -/
theorem unit_whiskerRight (Y : C) :
    s ▷ Y = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ s ≫ (ρ_ Y).hom ≫ (λ_ Y).inv := by
  have h := S.trivialBraiding_naturality_left S.grading.unit_mem S.grading.unit_mem s Y
  rw [S.trivialBraiding_unit_left] at h
  simpa using congr($h ≫ (ρ_ Y).hom ≫ (λ_ Y).inv)

/-- An endomorphism of the unit object acts on a product through each factor. -/
theorem whiskerLeft_unit (X R : C) : X ◁ ((λ_ R).inv ≫ s ▷ R ≫ (λ_ R).hom) =
    (λ_ (X ⊗ R)).inv ≫ s ▷ (X ⊗ R) ≫ (λ_ (X ⊗ R)).hom := by
  have h₁ : X ◁ ((λ_ R).inv ≫ s ▷ R ≫ (λ_ R).hom) = ((ρ_ X).inv ≫ X ◁ s ≫ (ρ_ X).hom) ▷ R := by
    monoidal
  have h₂ : (λ_ (X ⊗ R)).inv ≫ s ▷ (X ⊗ R) ≫ (λ_ (X ⊗ R)).hom =
      ((λ_ X).inv ≫ s ▷ X ≫ (λ_ X).hom) ▷ R := by
    monoidal
  rw [h₁, h₂, unit_whiskerRight S s X]
  simp

/-- An endomorphism of the unit object commutes with all morphisms. -/
theorem unit_tensorHom {X Y R R' Z W : C} (A : Z ⟶ X ⊗ R) (g : X ⟶ Y) (h : R ⟶ R')
    (B : Y ⊗ R' ⟶ W) : (λ_ Z).inv ≫ (s ⊗ₘ A ≫ (g ⊗ₘ h) ≫ B) ≫ (λ_ W).hom =
      A ≫ (g ⊗ₘ (λ_ R).inv ≫ (s ⊗ₘ h) ≫ (λ_ R').hom) ≫ B := by
  have h₁ {Z W : C} (f : Z ⟶ W) : (λ_ Z).inv ≫ (s ⊗ₘ f) ≫ (λ_ W).hom =
      ((λ_ Z).inv ≫ s ▷ Z ≫ (λ_ Z).hom) ≫ f := by
    simp [MonoidalCategory.tensorHom_def]
  have h₂ {Z W : C} (f : Z ⟶ W) : (λ_ Z).inv ≫ (s ⊗ₘ f) ≫ (λ_ W).hom =
      f ≫ (λ_ W).inv ≫ s ▷ W ≫ (λ_ W).hom := by
    rw [MonoidalCategory.tensorHom_def', leftUnitor_inv_naturality_assoc, Category.assoc]
  have h₃ : g ⊗ₘ ((λ_ R).inv ≫ s ▷ R ≫ (λ_ R).hom) ≫ h =
      X ◁ ((λ_ R).inv ≫ s ▷ R ≫ (λ_ R).hom) ≫ (g ⊗ₘ h) := by
    rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h₂, h₁, h₃, whiskerLeft_unit S s, Category.assoc (_ ≫ _ ≫ _), ← h₁, h₂, Category.assoc,
    Category.assoc]

end Unit

variable {S} {ι : Type} {V : ι → C}

/-- Morphisms of rows that agree, once equal rows are identified. -/
def RowEq {r r' q q' : List (G × ι)} (f : rowObj S V r ⟶ rowObj S V r')
    (g : rowObj S V q ⟶ rowObj S V q') : Prop :=
  ∃ (h : r = q) (h' : r' = q'),
    f = eqToHom (congrArg (rowObj S V) h) ≫ g ≫ eqToHom (congrArg (rowObj S V) h'.symm)

/-- Two morphisms of rows side by side. -/
def beside {a b r r' : List (G × ι)} (g : rowObj S V a ⟶ rowObj S V b)
    (h : rowObj S V r ⟶ rowObj S V r') : rowObj S V (a ++ r) ⟶ rowObj S V (b ++ r') :=
  (rowAppendIso S V a r).hom ≫ (g ⊗ₘ h) ≫ (rowAppendIso S V b r').inv

/-- A morphism from the unit object commutes with a morphism to it. -/
theorem beside_comm {b a' r r' : List (G × ι)} (g : 𝟙_ C ⟶ rowObj S V b)
    (g' : rowObj S V a' ⟶ 𝟙_ C) (h : rowObj S V r ⟶ rowObj S V r') :
    beside (a := []) g (beside (b := []) g' h) = beside (b := []) g' (beside (a := []) g h) := by
  change (λ_ _).inv ≫ (g ⊗ₘ (rowAppendIso S V a' r).hom ≫ (g' ⊗ₘ h) ≫ (λ_ _).hom) ≫
      (rowAppendIso S V b r').inv = (rowAppendIso S V a' r).hom ≫
        (g' ⊗ₘ (λ_ _).inv ≫ (g ⊗ₘ h) ≫ (rowAppendIso S V b r').inv) ≫ (λ_ _).hom
  rw [tensorHom_def' g, tensorHom_def g' ((λ_ _).inv ≫ _), Category.assoc, Category.assoc,
    leftUnitor_naturality, ← leftUnitor_inv_naturality_assoc,
    MonoidalCategory.tensorHom_def g', MonoidalCategory.tensorHom_def' g]
  simp

/-- An endomorphism of the unit object commutes with all morphisms of rows. -/
theorem beside_unit {a b r r' : List (G × ι)} (s : 𝟙_ C ⟶ 𝟙_ C)
    (g : rowObj S V a ⟶ rowObj S V b) (h : rowObj S V r ⟶ rowObj S V r') :
    beside (a := []) (b := []) s (beside g h) = beside g (beside (a := []) (b := []) s h) :=
  unit_tensorHom S s _ g h _

/-- Two morphisms of rows may change places if no edge has slots of both. -/
theorem rowEq_exchange {a b a' b' r r' : List (G × ι)} (g : rowObj S V a ⟶ rowObj S V b)
    (g' : rowObj S V a' ⟶ rowObj S V b') (h : rowObj S V r ⟶ rowObj S V r')
    (h₀ : a = [] ∨ a' = []) (h₁ : b = [] ∨ b' = []) :
    RowEq (beside g (beside g' h)) (beside g' (beside g h)) := by
  obtain rfl | rfl := h₀ <;> obtain rfl | rfl := h₁
  · exact ⟨rfl, rfl, by simpa using beside_unit g g' h⟩
  · exact ⟨rfl, rfl, by simpa using beside_comm g g' h⟩
  · exact ⟨rfl, rfl, by simpa using (beside_comm g' g h).symm⟩
  · exact ⟨rfl, rfl, by simpa using (beside_unit g' g h).symm⟩

/-- Every morphism between rows is equal to itself. -/
theorem RowEq.refl {r r' : List (G × ι)} (f : rowObj S V r ⟶ rowObj S V r') : RowEq f f :=
  ⟨rfl, rfl, by simp⟩

/-- Equality of morphisms between rows is transitive. -/
theorem RowEq.trans {a a' b b' c c' : List (G × ι)} {f : rowObj S V a ⟶ rowObj S V a'}
    {g : rowObj S V b ⟶ rowObj S V b'} {h : rowObj S V c ⟶ rowObj S V c'} :
    RowEq f g → RowEq g h → RowEq f h := by
  rintro ⟨rfl, rfl, hf⟩ ⟨rfl, rfl, hg⟩
  exact ⟨rfl, rfl, by simp [hf, hg]⟩

/-- Equality of morphisms between rows is compatible with a morphism to the left. -/
theorem RowEq.beside {a a' r r' q q' : List (G × ι)} (x : rowObj S V a ⟶ rowObj S V a')
    {f : rowObj S V r ⟶ rowObj S V r'} {g : rowObj S V q ⟶ rowObj S V q'} :
    RowEq f g → RowEq (beside x f) (beside x g) := by
  rintro ⟨rfl, rfl, h⟩
  exact ⟨rfl, rfl, by simp [h]⟩

section Page

variable {κ : Type*} {inputs outputs : κ → List (G × ι)}
  (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))

/-- The value of an entry of a page: a coupon or a strand that passes. -/
def entryHom : ∀ x : κ ⊕ (G × ι), rowObj S V (Sum.elim inputs (fun a => [a]) x) ⟶
    rowObj S V (Sum.elim outputs (fun a => [a]) x)
  | .inl c => f c
  | .inr _ => 𝟙 _

/-- The value of a page is that of its first entry beside that of the rest. -/
theorem pageHom_cons (x : κ ⊕ (G × ι)) (page : List (κ ⊕ (G × ι))) :
    pageHom f (x :: page) = beside (entryHom f x) (pageHom f page) := by
  rcases x with c | a
  · rfl
  · have h (X : C) {R R' : C} (g : R ⟶ R') : X ◁ g = (X ◁ (λ_ R).inv ≫ (α_ _ _ _).inv) ≫
        (𝟙 (X ⊗ 𝟙_ C) ⊗ₘ g) ≫ (α_ _ _ _).hom ≫ X ◁ (λ_ R').hom := by
      monoidal
    exact h _ _

/-- **The value of a page** is determined by the rows of boxes and strands on its two edges and the
coupons without arcs. -/
theorem rowEq_pageHom {page page' : List (κ ⊕ (G × ι))} {lower upper : κ ⊕ (G × ι) → Bool}
    (hl : ∀ x, lower x = false → Sum.elim inputs (fun a => [a]) x = [])
    (hu : ∀ x, upper x = false → Sum.elim outputs (fun a => [a]) x = [])
    (h₀ : page.filter lower = page'.filter lower) (h₁ : page.filter upper = page'.filter upper)
    (h₂ : (page.filter fun x => !lower x && !upper x).Perm
      (page'.filter fun x => !lower x && !upper x)) :
    RowEq (pageHom f page) (pageHom f page') := by
  refine rel_of_filter_eq (r := fun page page' => RowEq (pageHom f page) (pageHom f page'))
    (fun _ => .refl _) (fun h h' => h.trans h') (fun x h => ?_) (fun page h => ?_) _ _ h₀ h₁ h₂
  · rw [pageHom_cons, pageHom_cons]
    exact h.beside _
  · simp only [pageHom_cons]
    exact rowEq_exchange _ _ _ (h.1.imp (hl _) (hl _)) (h.2.imp (hu _) (hu _))

end Page

end Supplements.GraphHQFT

end
