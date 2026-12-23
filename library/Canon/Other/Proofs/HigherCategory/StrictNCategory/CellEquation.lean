import Canon.Other.Proofs.HigherCategory.StrictNCategory.Cell
import Mathlib.CategoryTheory.EqToHom

/-!
# The colimit equations between cells

The equations which a theory of higher categories imposes on colimits of cells: the empty
category is initial, boundaries of cells, gluings of cells along a common face and products of
cells are pushouts, and completeness contracts two edges of `[3]`, each to a point of its own.
-/

open CategoryTheory

namespace Canon

namespace StrictNCat

variable {n m : ℕ}

/-- The product of two strict `n`-categories. -/
abbrev prod (C D : StrictNCat n) : StrictNCat n :=
  pullback (toPoint C) (toPoint D)

/-- The map of objects of a chain that cuts it at the edge `l`. -/
def cutObjects (l : Fin m) : Fin (m + 1) →o Fin 2 where
  toFun a := if l.val < a.val then 1 else 0
  monotone' a b hab := by
    show (if l.val < a.val then (1 : Fin 2) else 0) ≤ if l.val < b.val then 1 else 0
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact absurd (h₁.trans_le hab) h₂
    · exact Fin.zero_le _
    · exact le_rfl

lemma eq_of_edgeCovers_cutObjects {l k : Fin m} {o : Fin 1}
    (h : EdgeCovers (cutObjects l) k o) : k = l := by
  obtain ⟨h₁, h₂⟩ := h
  change ((if l.val < k.val then (1 : Fin 2) else 0) : Fin 2).val ≤ o.val at h₁
  change o.val < ((if l.val < k.val + 1 then (1 : Fin 2) else 0) : Fin 2).val at h₂
  split_ifs at h₁ h₂ <;> simp at h₁ h₂ <;> omega

/-- The functor of a chain onto the suspension of its component at the edge `l`: it collapses
the objects up to `l` and those after it. -/
def cut (X : Fin m → StrictNCat n) (l : Fin m) : chain X ⟶ suspension (X l) :=
  chainMap (cutObjects l) fun _ _ h ↦ eqToHom (congrArg X (eq_of_edgeCovers_cutObjects h))

/-- The map of objects including the edge `l` in a chain. -/
def segmentObjects (l : Fin m) : Fin 2 →o Fin (m + 1) where
  toFun e := if e = 0 then l.castSucc else l.succ
  monotone' a b hab := by
    show (if a = 0 then l.castSucc else l.succ) ≤ if b = 0 then l.castSucc else l.succ
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Fin.castSucc_le_succ l
    · subst h₂
      exact absurd (le_antisymm hab (Fin.zero_le a)) h₁
    · exact le_rfl

lemma eq_of_edgeCovers_segmentObjects {l k : Fin m} {o : Fin 1}
    (h : EdgeCovers (segmentObjects l) o k) : l = k := by
  obtain ⟨h₁, h₂⟩ := h
  obtain rfl : o = 0 := Subsingleton.elim _ _
  change l.castSucc.val ≤ k.val at h₁
  change k.val < l.succ.val at h₂
  simp at h₁ h₂
  omega

/-- The inclusion of the suspension of one component into a chain. -/
def segment (X : Fin m → StrictNCat n) (l : Fin m) : suspension (X l) ⟶ chain X :=
  chainMap (segmentObjects l) fun _ _ h ↦ eqToHom (congrArg X (eq_of_edgeCovers_segmentObjects h))

/-- The map of objects joining the two ends of a chain of length two. -/
def endsObjects : Fin 2 →o Fin 3 where
  toFun e := if e = 0 then 0 else 2
  monotone' := by decide

/-- The functor of the suspension of a product to the chain of two of the factors, taking the
non-trivial cells to composable pairs. -/
def diagonal {C : StrictNCat n} (X : Fin 2 → StrictNCat n) (p : ∀ l, C ⟶ X l) :
    suspension C ⟶ chain X :=
  chainMap endsObjects fun _ l _ ↦ p l

/-- The two projections of a product, as a family. -/
def projections (A B : StrictNCat n) : ∀ l : Fin 2, prod A B ⟶ ![A, B] l :=
  Fin.cases (pullback.fst _ _) (Fin.cases (pullback.snd _ _) finZeroElim)

/-- The two projections of a product, in the opposite order. -/
def swappedProjections (A B : StrictNCat n) : ∀ l : Fin 2, prod A B ⟶ ![B, A] l :=
  Fin.cases (pullback.snd _ _) (Fin.cases (pullback.fst _ _) finZeroElim)

/-- The functor of the chain `A, B` to the product of the two suspensions, along the path which
moves in the first factor first. -/
def pathFirst (A B : StrictNCat n) : chain ![A, B] ⟶ prod (suspension A) (suspension B) :=
  pullback.lift (cut ![A, B] 0) (cut ![A, B] 1) (hom_ext fun _ ↦ rfl)

/-- The functor of the chain `B, A` to the product of the two suspensions, along the path which
moves in the second factor first. -/
def pathSecond (A B : StrictNCat n) : chain ![B, A] ⟶ prod (suspension A) (suspension B) :=
  pullback.lift (cut ![B, A] 1) (cut ![B, A] 0) (hom_ext fun _ ↦ rfl)

lemma chainCell_empty_source_eq_target (c : ChainCell fun _ : Fin 1 ↦ empty n) :
    c.source = c.target := by
  by_contra h
  have h₁ : c.source.val < c.target.val :=
    lt_of_le_of_ne c.source_le_target fun e ↦ h (Fin.ext e)
  have h₂ : (c.label 0).isSome := (c.isSome_iff 0).2
    ⟨by omega, by show 0 < c.target.val; omega⟩
  obtain ⟨a, -⟩ := Option.isSome_iff_exists.1 h₂
  exact a.elim

/-- The functor to an ordinal given by a function on objects that is monotone along every cell.
-/
def toOrdinal {C : StrictNCat (n + 1)} (f : C.Cell → Fin (m + 1))
    (hf : ∀ c, f (C.str.src 0 c) ≤ f (C.str.tgt 0 c)) : C ⟶ ordinal n m where
  toFun c := ordinalCell (f (C.str.src 0 c)) (f (C.str.tgt 0 c)) (hf c)
  map_src k c := by
    induction k using Fin.cases with
    | zero =>
      exact ordinal_ext (congrArg f (C.str.src_src_of_le le_rfl c))
        (congrArg f (C.str.tgt_src_of_le le_rfl c))
    | succ k =>
      exact ordinal_ext (congrArg f (C.str.src_src_of_lt (Fin.succ_pos k) c))
        (congrArg f (C.str.tgt_src_of_lt (Fin.succ_pos k) c))
  map_tgt k c := by
    induction k using Fin.cases with
    | zero =>
      exact ordinal_ext (congrArg f (C.str.src_tgt_of_le le_rfl c))
        (congrArg f (C.str.tgt_tgt_of_le le_rfl c))
    | succ k =>
      exact ordinal_ext (congrArg f (C.str.src_tgt_of_lt (Fin.succ_pos k) c))
        (congrArg f (C.str.tgt_tgt_of_lt (Fin.succ_pos k) c))
  map_comp k a b h := by
    induction k using Fin.cases with
    | zero =>
      exact ordinal_ext (congrArg f (C.str.src_comp 0 a b h)) (congrArg f (C.str.tgt_comp 0 a b h))
    | succ k =>
      refine ordinal_ext (congrArg f ?_) (congrArg f ?_)
      · rw [← C.str.src_src_of_lt (Fin.succ_pos k), C.str.src_comp, C.str.src_src_of_lt
          (Fin.succ_pos k)]
      · rw [← C.str.tgt_src_of_lt (Fin.succ_pos k), C.str.src_comp, C.str.tgt_src_of_lt
          (Fin.succ_pos k)]

/-- The edge `e → e + 2` of `[3]`, for `e` zero or one, as a functor from the arrow. -/
def completenessEdge (n : ℕ) (e : Fin 2) : suspension (point n) ⟶ ordinal n 3 :=
  chainMap
    { toFun := fun i ↦ ⟨e.val + 2 * i.val, by omega⟩
      monotone' := fun i j h ↦ by
        show e.val + 2 * i.val ≤ e.val + 2 * j.val
        have : i.val ≤ j.val := h
        omega }
    fun _ _ _ ↦ 𝟙 _

/-- A diagram with a cocone on `T` of one of the shapes of the colimit equations: the empty
diagram; a span `L ← B → R`; or two spans `L ← B_i → R_i` sharing `L`, a colimit of which is the
pushout of `L` and `R₀ ⊔ R₁` along `B₀ ⊔ B₁`. -/
abbrev EquationDiagram (T : StrictNCat n) : Type 1 :=
  Option ((Σ B L R : StrictNCat n, (B ⟶ L) × (B ⟶ R) × (L ⟶ T) × (R ⟶ T)) ⊕
    Σ (L : StrictNCat n) (B R : Fin 2 → StrictNCat n),
      (∀ i, B i ⟶ L) × (∀ i, B i ⟶ R i) × (L ⟶ T) × (∀ i, R i ⟶ T))

/-- The empty diagram, with its cocone on `T`. -/
@[match_pattern] abbrev EquationDiagram.empty {T : StrictNCat n} : EquationDiagram T :=
  none

/-- A span with a cocone on `T`. -/
@[match_pattern] abbrev EquationDiagram.span {T B L R : StrictNCat n} (l : B ⟶ L) (r : B ⟶ R)
    (p : L ⟶ T) (q : R ⟶ T) : EquationDiagram T :=
  some (.inl ⟨B, L, R, l, r, p, q⟩)

/-- Two spans with one common object and a cocone on `T`. -/
@[match_pattern] abbrev EquationDiagram.spans {T L : StrictNCat n} {B R : Fin 2 → StrictNCat n}
    (l : ∀ i, B i ⟶ L) (r : ∀ i, B i ⟶ R i) (p : L ⟶ T) (q : ∀ i, R i ⟶ T) : EquationDiagram T :=
  some (.inr ⟨L, B, R, l, r, p, q⟩)

/-- The colimit equations of the theory of `(∞, n)`-categories: the colimit of the images of the
diagram is to be the image of `T`, coproducts and pushouts being those of the theory. `initial`
says that the empty category is initial, and `boundary`, its suspension, that two points are a
coproduct of points from dimension two on; for cells `C_j`, `C_k` of positive dimension `gluing`
writes `C_j ∪^{C₀} C_k` as a pushout along `C₀` and `product` writes `C_j × C_k` as the union of
its two paths along their common diagonal; `completeness` says that `[3]`, with its edges `0 → 2`
and `1 → 3` contracted each to a point, is a point, that is
`(C₀ ⊔ C₀) ∪^{[0,2] ⊔ [1,3]} [3] → C₀`; `suspend` and `suspendSpans` repeat an equation one
dimension higher.


-/
inductive IsColimitEquation : ∀ {n : ℕ} (T : StrictNCat n), EquationDiagram T → Prop
  | initial (n : ℕ) : IsColimitEquation (empty (n + 1)) .empty
  | boundary (n : ℕ) :
      IsColimitEquation _ (.span (fromEmpty (point (n + 2))) (fromEmpty (point (n + 2)))
        (chainObject (fun _ : Fin 1 ↦ empty (n + 1)) 0)
        (chainObject (fun _ : Fin 1 ↦ empty (n + 1)) 1))
  | gluing {n : ℕ} (j k : Fin (n + 1)) :
      IsColimitEquation _ (.span (chainObject (fun _ : Fin 1 ↦ cell n j) 1)
        (chainObject (fun _ : Fin 1 ↦ cell n k) 0)
        (segment ![cell n j, cell n k] 0) (segment ![cell n j, cell n k] 1))
  | product {n : ℕ} (j k : Fin (n + 1)) :
      IsColimitEquation _
        (.span (diagonal ![cell n j, cell n k] (projections (cell n j) (cell n k)))
          (diagonal ![cell n k, cell n j] (swappedProjections (cell n j) (cell n k)))
          (pathFirst (cell n j) (cell n k)) (pathSecond (cell n j) (cell n k)))
  | completeness (n : ℕ) :
      IsColimitEquation (point (n + 1))
        (.spans (completenessEdge n) (fun _ ↦ toPoint _) (toPoint (ordinal n 3))
          fun _ ↦ 𝟙 (point (n + 1)))
  | suspend {n : ℕ} {B L R T : StrictNCat n} {l : B ⟶ L} {r : B ⟶ R} {p : L ⟶ T} {q : R ⟶ T} :
      IsColimitEquation T (.span l r p q) →
        IsColimitEquation (suspension T)
          (.span (suspensionMap l) (suspensionMap r) (suspensionMap p) (suspensionMap q))
  | suspendSpans {n : ℕ} {L T : StrictNCat n} {B R : Fin 2 → StrictNCat n} {l : ∀ i, B i ⟶ L}
      {r : ∀ i, B i ⟶ R i} {p : L ⟶ T} {q : ∀ i, R i ⟶ T} :
      IsColimitEquation T (.spans l r p q) →
        IsColimitEquation (suspension T)
          (.spans (fun i ↦ suspensionMap (l i)) (fun i ↦ suspensionMap (r i)) (suspensionMap p)
            fun i ↦ suspensionMap (q i))

/-- The squares among the colimit equations. -/
abbrev IsCellEquation {n : ℕ} {B L R T : StrictNCat n} (l : B ⟶ L) (r : B ⟶ R) (p : L ⟶ T)
    (q : R ⟶ T) : Prop :=
  IsColimitEquation T (.span l r p q)

end StrictNCat

end Canon
