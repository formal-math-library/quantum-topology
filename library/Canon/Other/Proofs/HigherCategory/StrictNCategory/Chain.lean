import Canon.Other.Proofs.HigherCategory.StrictNCategory
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Free chains of cells and suspension

For strict `n`-categories `X 0, …, X (m - 1)` the chain is the strict `(n + 1)`-category with
objects `0, …, m`, with `X l` from `l` to `l + 1`, freely composed: a cell from `a` to `b ≥ a`
is a family of cells of the `X l` with `a ≤ l < b`. The suspension is the chain of length one.
-/

open CategoryTheory

namespace Canon

namespace StrictNCat

variable {n m m' : ℕ}

/-- A cell of the chain of `X`: two objects `source ≤ target` and a cell of `X l` for exactly
the edges `l` between them.

-/
@[ext]
structure ChainCell (X : Fin m → StrictNCat n) where
  /-- The source object. -/
  source : Fin (m + 1)
  /-- The target object. -/
  target : Fin (m + 1)
  /-- The component at each edge between source and target. -/
  label : ∀ l : Fin m, Option (X l).Cell
  source_le_target : source ≤ target
  isSome_iff : ∀ l, (label l).isSome ↔ source.val ≤ l.val ∧ l.val < target.val

namespace ChainCell

variable {X : Fin m → StrictNCat n}

lemma label_eq_none (c : ChainCell X) (l : Fin m) (h : l.val < c.source.val ∨ c.target.val ≤ l.val) :
    c.label l = none := by
  rw [← Option.not_isSome_iff_eq_none, c.isSome_iff]
  omega

/-- The identity cell of an object. -/
def ofObject (X : Fin m → StrictNCat n) (a : Fin (m + 1)) : ChainCell X where
  source := a
  target := a
  label _ := none
  source_le_target := le_rfl
  isSome_iff l := by simp

lemma isSome_map_label (c : ChainCell X) (φ : ∀ l, (X l).Cell → (X l).Cell) (l : Fin m) :
    ((c.label l).map (φ l)).isSome ↔ c.source.val ≤ l.val ∧ l.val < c.target.val := by
  simp [c.isSome_iff]

/-- Apply maps of cells edge by edge. -/
def mapLabel (c : ChainCell X) (φ : ∀ l, (X l).Cell → (X l).Cell) : ChainCell X where
  source := c.source
  target := c.target
  label l := (c.label l).map (φ l)
  source_le_target := c.source_le_target
  isSome_iff l := c.isSome_map_label φ l

/-- Composition along a cell of positive dimension of two components, absent together. -/
def compLabel {Y : StrictNCat n} (k : Fin n) :
    ∀ u v : Option Y.Cell, u.map (Y.str.tgt k) = v.map (Y.str.src k) → Option Y.Cell
  | some a, some b, h => some (Y.str.comp k a b (Option.some.inj h))
  | none, _, _ => none
  | some _, none, _ => none

section CompLabel

variable {Y : StrictNCat n}

lemma isSome_compLabel (k : Fin n) (u v : Option Y.Cell) (h) :
    (compLabel k u v h).isSome = u.isSome := by
  cases u <;> cases v <;> first
    | (simp at h; done)
    | simp [compLabel]

lemma map_src_compLabel (k : Fin n) (u v : Option Y.Cell) (h) :
    (compLabel k u v h).map (Y.str.src k) = u.map (Y.str.src k) := by
  cases u <;> cases v <;> first
    | (simp at h; done)
    | simp [compLabel, Y.str.src_comp]

lemma map_tgt_compLabel (k : Fin n) (u v : Option Y.Cell) (h) :
    (compLabel k u v h).map (Y.str.tgt k) = v.map (Y.str.tgt k) := by
  cases u <;> cases v <;> first
    | (simp at h; done)
    | simp [compLabel, Y.str.tgt_comp]

lemma map_src_compLabel_of_lt {k j : Fin n} (hkj : k < j) (u v : Option Y.Cell) (h) (h') :
    (compLabel k u v h).map (Y.str.src j) =
      compLabel k (u.map (Y.str.src j)) (v.map (Y.str.src j)) h' := by
  cases u <;> cases v <;> first
    | (simp at h; done)
    | simp [compLabel, Y.str.src_comp_of_lt hkj]

lemma map_tgt_compLabel_of_lt {k j : Fin n} (hkj : k < j) (u v : Option Y.Cell) (h) (h') :
    (compLabel k u v h).map (Y.str.tgt j) =
      compLabel k (u.map (Y.str.tgt j)) (v.map (Y.str.tgt j)) h' := by
  cases u <;> cases v <;> first
    | (simp at h; done)
    | simp [compLabel, Y.str.tgt_comp_of_lt hkj]

lemma map_compLabel {Z : StrictNCat n} (F : Y ⟶ Z) (k : Fin n) (u v : Option Y.Cell) (h) (h') :
    (compLabel k u v h).map F.toFun = compLabel k (u.map F.toFun) (v.map F.toFun) h' := by
  cases u <;> cases v <;> first
    | (simp at h; done)
    | simp [compLabel, F.map_comp]

lemma compLabel_src_left (k : Fin n) (u : Option Y.Cell) (h) :
    compLabel k (u.map (Y.str.src k)) u h = u := by
  cases u <;> simp [compLabel, Y.str.id_comp]

lemma compLabel_tgt_right (k : Fin n) (u : Option Y.Cell) (h) :
    compLabel k u (u.map (Y.str.tgt k)) h = u := by
  cases u <;> simp [compLabel, Y.str.comp_id]

lemma compLabel_assoc (k : Fin n) (u v w : Option Y.Cell) (h₁) (h₂) (h₃) (h₄) :
    compLabel k (compLabel k u v h₁) w h₂ = compLabel k u (compLabel k v w h₃) h₄ := by
  cases u <;> cases v <;> cases w <;> first
    | (simp at h₁; done)
    | (simp at h₃; done)
    | exact congrArg some (Y.str.assoc k _ _ _ _ _)
    | rfl

lemma compLabel_or (k : Fin n) (u v u' v' : Option Y.Cell) (h₁) (h₂) (h₃) :
    (compLabel k u v h₁).or (compLabel k u' v' h₂) = compLabel k (u.or u') (v.or v') h₃ := by
  cases u <;> cases v <;> cases u' <;> cases v' <;> first
    | (simp at h₁; done)
    | (simp at h₂; done)
    | rfl

lemma compLabel_interchange {j k : Fin n} (hjk : j < k) (u v u' v' : Option Y.Cell)
    (h₁) (h₂) (h₃) (h₄) (h₅) (h₆) :
    compLabel j (compLabel k u v h₁) (compLabel k u' v' h₂) h₅ =
      compLabel k (compLabel j u u' h₃) (compLabel j v v' h₄) h₆ := by
  cases u <;> cases v <;> cases u' <;> cases v' <;> first
    | (simp at h₁; done)
    | (simp at h₂; done)
    | (simp at h₃; done)
    | exact congrArg some (Y.str.interchange hjk _ _ _ _ _ _ _ _ _ _)
    | rfl

end CompLabel

lemma isSome_or_label (c d : ChainCell X) (h : c.target = d.source) (l : Fin m) :
    ((c.label l).or (d.label l)).isSome ↔ c.source.val ≤ l.val ∧ l.val < d.target.val := by
  have h₁ : c.target.val = d.source.val := congrArg Fin.val h
  have h₂ : c.source.val ≤ c.target.val := c.source_le_target
  have h₃ : d.source.val ≤ d.target.val := d.source_le_target
  rw [Option.isSome_or, Bool.or_eq_true, c.isSome_iff, d.isSome_iff]
  omega

lemma isSome_compLabel_label (c : ChainCell X) (l : Fin m) (k : Fin n) (v : Option (X l).Cell)
    (h : (c.label l).map ((X l).str.tgt k) = v.map ((X l).str.src k)) :
    (compLabel k (c.label l) v h).isSome ↔ c.source.val ≤ l.val ∧ l.val < c.target.val :=
  (iff_of_eq (congrArg (· = true) (isSome_compLabel k _ _ _))).trans (c.isSome_iff l)

/-- The composite along an object. -/
def concat (c d : ChainCell X) (h : c.target = d.source) : ChainCell X where
  source := c.source
  target := d.target
  label l := (c.label l).or (d.label l)
  source_le_target := c.source_le_target.trans (h.le.trans d.source_le_target)
  isSome_iff l := isSome_or_label c d h l

/-- The composite along a cell of positive dimension, edge by edge. -/
def compAt (k : Fin n) (c d : ChainCell X)
    (h : c.mapLabel (fun l ↦ (X l).str.tgt k) = d.mapLabel (fun l ↦ (X l).str.src k)) :
    ChainCell X where
  source := c.source
  target := c.target
  label l := compLabel k (c.label l) (d.label l)
    (congrArg (fun e : ChainCell X ↦ e.label l) h)
  source_le_target := c.source_le_target
  isSome_iff l := isSome_compLabel_label c l k _ _

lemma concat_ofObject_left (c : ChainCell X) :
    (ofObject X c.source).concat c rfl = c := by
  ext l <;> simp [concat, ofObject]

lemma concat_ofObject_right (c : ChainCell X) :
    c.concat (ofObject X c.target) rfl = c := by
  ext l <;> simp [concat, ofObject]

end ChainCell

open ChainCell

/-- The chain of `X 0, …, X (m - 1)`: the strict `(n + 1)`-category with objects `0, …, m` in
which the hom from `a` to `b` is the product of the `X l` with `a ≤ l < b`, empty for `b < a`,
and composition along objects is concatenation.

-/
def chain (X : Fin m → StrictNCat n) : StrictNCat (n + 1) where
  Cell := ChainCell X
  str :=
    { src := Fin.cases (fun c ↦ ofObject X c.source)
        (fun k c ↦ c.mapLabel fun l ↦ (X l).str.src k)
      tgt := Fin.cases (fun c ↦ ofObject X c.target)
        (fun k c ↦ c.mapLabel fun l ↦ (X l).str.tgt k)
      comp := Fin.cases (fun c d h ↦ c.concat d (congrArg ChainCell.source h))
        (fun k c d h ↦ compAt k c d h)
      src_src_of_lt := fun {j k} h c ↦ by
        induction k using Fin.cases with
        | zero => exact absurd h (Fin.not_lt_zero j)
        | succ k =>
          induction j using Fin.cases with
          | zero => rfl
          | succ j =>
            refine ChainCell.ext rfl rfl (funext fun l ↦ ?_)
            simp [mapLabel]
            cases c.label l <;> simp [(X l).str.src_src_of_lt (Fin.succ_lt_succ_iff.1 h)]
      src_tgt_of_lt := fun {j k} h c ↦ by
        induction k using Fin.cases with
        | zero => exact absurd h (Fin.not_lt_zero j)
        | succ k =>
          induction j using Fin.cases with
          | zero => rfl
          | succ j =>
            refine ChainCell.ext rfl rfl (funext fun l ↦ ?_)
            simp [mapLabel]
            cases c.label l <;> simp [(X l).str.src_tgt_of_lt (Fin.succ_lt_succ_iff.1 h)]
      tgt_src_of_lt := fun {j k} h c ↦ by
        induction k using Fin.cases with
        | zero => exact absurd h (Fin.not_lt_zero j)
        | succ k =>
          induction j using Fin.cases with
          | zero => rfl
          | succ j =>
            refine ChainCell.ext rfl rfl (funext fun l ↦ ?_)
            simp [mapLabel]
            cases c.label l <;> simp [(X l).str.tgt_src_of_lt (Fin.succ_lt_succ_iff.1 h)]
      tgt_tgt_of_lt := fun {j k} h c ↦ by
        induction k using Fin.cases with
        | zero => exact absurd h (Fin.not_lt_zero j)
        | succ k =>
          induction j using Fin.cases with
          | zero => rfl
          | succ j =>
            refine ChainCell.ext rfl rfl (funext fun l ↦ ?_)
            simp [mapLabel]
            cases c.label l <;> simp [(X l).str.tgt_tgt_of_lt (Fin.succ_lt_succ_iff.1 h)]
      src_src_of_le := fun {j k} h c ↦ by
        induction j using Fin.cases with
        | zero => induction k using Fin.cases <;> rfl
        | succ j =>
          induction k using Fin.cases with
          | zero => exact absurd h (by simp)
          | succ k =>
            refine ChainCell.ext rfl rfl (funext fun l ↦ ?_)
            simp [mapLabel]
            cases c.label l <;> simp [(X l).str.src_src_of_le (Fin.succ_le_succ_iff.1 h)]
      tgt_src_of_le := fun {j k} h c ↦ by
        induction j using Fin.cases with
        | zero => induction k using Fin.cases <;> rfl
        | succ j =>
          induction k using Fin.cases with
          | zero => exact absurd h (by simp)
          | succ k =>
            refine ChainCell.ext rfl rfl (funext fun l ↦ ?_)
            simp [mapLabel]
            cases c.label l <;> simp [(X l).str.tgt_src_of_le (Fin.succ_le_succ_iff.1 h)]
      src_tgt_of_le := fun {j k} h c ↦ by
        induction j using Fin.cases with
        | zero => induction k using Fin.cases <;> rfl
        | succ j =>
          induction k using Fin.cases with
          | zero => exact absurd h (by simp)
          | succ k =>
            refine ChainCell.ext rfl rfl (funext fun l ↦ ?_)
            simp [mapLabel]
            cases c.label l <;> simp [(X l).str.src_tgt_of_le (Fin.succ_le_succ_iff.1 h)]
      tgt_tgt_of_le := fun {j k} h c ↦ by
        induction j using Fin.cases with
        | zero => induction k using Fin.cases <;> rfl
        | succ j =>
          induction k using Fin.cases with
          | zero => exact absurd h (by simp)
          | succ k =>
            refine ChainCell.ext rfl rfl (funext fun l ↦ ?_)
            simp [mapLabel]
            cases c.label l <;> simp [(X l).str.tgt_tgt_of_le (Fin.succ_le_succ_iff.1 h)]
      src_comp := fun k c d h ↦ by
        induction k using Fin.cases with
        | zero => rfl
        | succ k => exact ChainCell.ext rfl rfl (funext fun l ↦ map_src_compLabel k _ _ _)
      tgt_comp := fun k c d h ↦ by
        induction k using Fin.cases with
        | zero => rfl
        | succ k =>
          exact ChainCell.ext (congrArg ChainCell.source h :) (congrArg ChainCell.target h :)
            (funext fun l ↦ map_tgt_compLabel k _ _ _)
      src_comp_of_lt := fun {k j} hkj c d h ↦ by
        induction j using Fin.cases with
        | zero => exact absurd hkj (Fin.not_lt_zero k)
        | succ j =>
          induction k using Fin.cases with
          | zero => exact ChainCell.ext rfl rfl (funext fun l ↦ Option.map_or)
          | succ k =>
            exact ChainCell.ext rfl rfl
              (funext fun l ↦ map_src_compLabel_of_lt (Fin.succ_lt_succ_iff.1 hkj) _ _ _ _)
      tgt_comp_of_lt := fun {k j} hkj c d h ↦ by
        induction j using Fin.cases with
        | zero => exact absurd hkj (Fin.not_lt_zero k)
        | succ j =>
          induction k using Fin.cases with
          | zero => exact ChainCell.ext rfl rfl (funext fun l ↦ Option.map_or)
          | succ k =>
            exact ChainCell.ext rfl rfl
              (funext fun l ↦ map_tgt_compLabel_of_lt (Fin.succ_lt_succ_iff.1 hkj) _ _ _ _)
      id_comp := fun k c ↦ by
        induction k using Fin.cases with
        | zero => exact concat_ofObject_left c
        | succ k => exact ChainCell.ext rfl rfl (funext fun l ↦ compLabel_src_left k _ _)
      comp_id := fun k c ↦ by
        induction k using Fin.cases with
        | zero => exact concat_ofObject_right c
        | succ k => exact ChainCell.ext rfl rfl (funext fun l ↦ compLabel_tgt_right k _ _)
      assoc := fun k a b c hab hbc ↦ by
        induction k using Fin.cases with
        | zero => exact ChainCell.ext rfl rfl (funext fun l ↦ Option.or_assoc)
        | succ k => exact ChainCell.ext rfl rfl (funext fun l ↦ compLabel_assoc k _ _ _ _ _ _ _)
      interchange := fun {j k} hjk a b c d hab hcd hac hbd h h' ↦ by
        induction k using Fin.cases with
        | zero => exact absurd hjk (Fin.not_lt_zero j)
        | succ k =>
          induction j using Fin.cases with
          | zero =>
            exact ChainCell.ext rfl rfl
              (funext fun l ↦ compLabel_or k _ _ _ _ _ _ _)
          | succ j =>
            exact ChainCell.ext rfl rfl (funext fun l ↦
              compLabel_interchange (Fin.succ_lt_succ_iff.1 hjk) _ _ _ _ _ _ _ _ _ _) }

/-- The edge `l` of a chain of length `m` lies over the edge `l'` of one of length `m'` under a
monotone map of objects. -/
def EdgeCovers (θ : Fin (m + 1) →o Fin (m' + 1)) (l : Fin m) (l' : Fin m') : Prop :=
  (θ l.castSucc).val ≤ l'.val ∧ l'.val < (θ l.succ).val

instance (θ : Fin (m + 1) →o Fin (m' + 1)) (l : Fin m) (l' : Fin m') :
    Decidable (EdgeCovers θ l l') :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- An edge is covered by at most one edge. -/
lemma EdgeCovers.unique {θ : Fin (m + 1) →o Fin (m' + 1)} {l₁ l₂ : Fin m} {l' : Fin m'}
    (h₁ : EdgeCovers θ l₁ l') (h₂ : EdgeCovers θ l₂ l') : l₁ = l₂ := by
  by_contra hne
  wlog hlt : l₁ < l₂ generalizing l₁ l₂
  · exact this h₂ h₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have : (θ l₁.succ).val ≤ (θ l₂.castSucc).val := θ.monotone (Fin.succ_le_castSucc_iff.2 hlt)
  exact absurd (h₁.2.trans_le (this.trans h₂.1)) (lt_irrefl _)

/-- An edge between the images of two objects is covered by an edge between them. -/
lemma exists_edgeCovers (θ : Fin (m + 1) →o Fin (m' + 1)) (l' : Fin m') :
    ∀ (d : ℕ) (p q : Fin (m + 1)), q.val = p.val + d → (θ p).val ≤ l'.val → l'.val < (θ q).val →
      ∃ l : Fin m, p.val ≤ l.val ∧ l.val < q.val ∧ EdgeCovers θ l l'
  | 0, p, q, hd, hp, hq => by
    rw [show q = p from Fin.ext hd] at hq
    omega
  | d + 1, p, q, hd, hp, hq => by
    have hlt : p.val + d < m := by omega
    by_cases hm : (θ (Fin.castSucc ⟨p.val + d, hlt⟩)).val ≤ l'.val
    · refine ⟨⟨p.val + d, hlt⟩, by simp, by simp [hd], hm, ?_⟩
      rwa [show (Fin.succ ⟨p.val + d, hlt⟩ : Fin (m + 1)) = q from Fin.ext (by simp [hd]; omega)]
    · obtain ⟨l, h₁, h₂, h₃⟩ :=
        exists_edgeCovers θ l' d p (Fin.castSucc ⟨p.val + d, hlt⟩) rfl hp (not_le.1 hm)
      exact ⟨l, h₁, by simp at h₂; omega, h₃⟩

/-- The edge covering a given one, if there is one. -/
def coveringEdge (θ : Fin (m + 1) →o Fin (m' + 1)) (l' : Fin m') :
    Option {l : Fin m // EdgeCovers θ l l'} :=
  if h : ∃ l, EdgeCovers θ l l' then some ⟨Fin.find _ h, Fin.find_spec h⟩ else none

lemma coveringEdge_eq_some {θ : Fin (m + 1) →o Fin (m' + 1)} {l : Fin m} {l' : Fin m'}
    (h : EdgeCovers θ l l') : coveringEdge θ l' = some ⟨l, h⟩ := by
  rw [coveringEdge, dif_pos ⟨l, h⟩]
  exact congrArg some (Subtype.ext (EdgeCovers.unique (Fin.find_spec (⟨l, h⟩ : ∃ k, EdgeCovers θ k l')) h))

lemma coveringEdge_eq_none {θ : Fin (m + 1) →o Fin (m' + 1)} {l' : Fin m'}
    (h : ∀ l, ¬ EdgeCovers θ l l') : coveringEdge θ l' = none :=
  dif_neg fun ⟨l, hl⟩ ↦ h l hl

variable {X : Fin m → StrictNCat n} {Y : Fin m' → StrictNCat n}

lemma isSome_bind_coveringEdge (θ : Fin (m + 1) →o Fin (m' + 1))
    (h : ∀ l l', EdgeCovers θ l l' → (X l ⟶ Y l')) (c : ChainCell X) (l' : Fin m') :
    ((coveringEdge θ l').bind fun e ↦ (c.label e.1).map (h e.1 l' e.2).toFun).isSome ↔
      (θ c.source).val ≤ l'.val ∧ l'.val < (θ c.target).val := by
  by_cases hl : ∃ l, EdgeCovers θ l l'
  · obtain ⟨l, hl⟩ := hl
    rw [coveringEdge_eq_some hl, Option.bind_some, Option.isSome_map, c.isSome_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨le_trans (θ.monotone (show c.source ≤ l.castSucc from h₁)) hl.1,
        hl.2.trans_le (θ.monotone (show l.succ ≤ c.target from h₂))⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨k, k₁, k₂, hk⟩ := exists_edgeCovers θ l' _ c.source c.target
        (Nat.add_sub_cancel' (show c.source.val ≤ c.target.val from c.source_le_target)).symm
        h₁ h₂
      obtain rfl := hl.unique hk
      exact ⟨k₁, k₂⟩
  · rw [coveringEdge_eq_none (fun l e ↦ hl ⟨l, e⟩)]
    refine ⟨fun e ↦ by simp at e, fun ⟨h₁, h₂⟩ ↦ absurd ?_ hl⟩
    obtain ⟨k, -, -, hk⟩ := exists_edgeCovers θ l' _ c.source c.target
      (Nat.add_sub_cancel' (show c.source.val ≤ c.target.val from c.source_le_target)).symm h₁ h₂
    exact ⟨k, hk⟩

/-- The cell that a map of chains assigns to a cell. -/
def ChainCell.map (θ : Fin (m + 1) →o Fin (m' + 1))
    (h : ∀ l l', EdgeCovers θ l l' → (X l ⟶ Y l')) (c : ChainCell X) : ChainCell Y where
  source := θ c.source
  target := θ c.target
  label l' := (coveringEdge θ l').bind fun e ↦ (c.label e.1).map (h e.1 l' e.2).toFun
  source_le_target := θ.monotone c.source_le_target
  isSome_iff l' := isSome_bind_coveringEdge θ h c l'

/-- A functor of chains: a monotone map of objects and, for each edge over another, a functor
between what they carry. -/
def chainMap (θ : Fin (m + 1) →o Fin (m' + 1))
    (h : ∀ l l', EdgeCovers θ l l' → (X l ⟶ Y l')) : chain X ⟶ chain Y where
  toFun := ChainCell.map θ h
  map_src k c := by
    induction k using Fin.cases with
    | zero =>
      exact ChainCell.ext rfl rfl (funext fun l' ↦ by
        show (coveringEdge θ l').bind _ = none
        cases coveringEdge θ l' <;> rfl)
    | succ k =>
      refine ChainCell.ext rfl rfl (funext fun l' ↦ ?_)
      show (coveringEdge θ l').bind _ = ((coveringEdge θ l').bind _).map _
      rcases coveringEdge θ l' with _ | e
      · rfl
      · exact (Option.map_map _ _ (c.label e.1)).trans (Eq.trans
          (Option.map_congr fun x _ ↦ (h e.1 l' e.2).map_src k x) (Option.map_map _ _ _).symm)
  map_tgt k c := by
    induction k using Fin.cases with
    | zero =>
      exact ChainCell.ext rfl rfl (funext fun l' ↦ by
        show (coveringEdge θ l').bind _ = none
        cases coveringEdge θ l' <;> rfl)
    | succ k =>
      refine ChainCell.ext rfl rfl (funext fun l' ↦ ?_)
      show (coveringEdge θ l').bind _ = ((coveringEdge θ l').bind _).map _
      rcases coveringEdge θ l' with _ | e
      · rfl
      · exact (Option.map_map _ _ (c.label e.1)).trans (Eq.trans
          (Option.map_congr fun x _ ↦ (h e.1 l' e.2).map_tgt k x) (Option.map_map _ _ _).symm)
  map_comp k c d hcd := by
    induction k using Fin.cases with
    | zero =>
      refine ChainCell.ext rfl rfl (funext fun l' ↦ ?_)
      show (coveringEdge θ l').bind _ = ((coveringEdge θ l').bind _).or ((coveringEdge θ l').bind _)
      rcases coveringEdge θ l' with _ | e
      · rfl
      · exact Option.map_or
    | succ k =>
      refine ChainCell.ext rfl rfl (funext fun l' ↦ ?_)
      have key : ∀ (o : Option {l // EdgeCovers θ l l'})
          (hu : ∀ e, (c.label e).map ((X e).str.tgt k) = (d.label e).map ((X e).str.src k)) (hv),
          o.bind (fun e ↦ (compLabel k (c.label e.1) (d.label e.1) (hu e.1)).map
              (h e.1 l' e.2).toFun) =
            compLabel k (o.bind fun e ↦ (c.label e.1).map (h e.1 l' e.2).toFun)
              (o.bind fun e ↦ (d.label e.1).map (h e.1 l' e.2).toFun) hv := by
        rintro (_ | e) hu hv
        · rfl
        · exact map_compLabel (h e.1 l' e.2) k _ _ _ _
      exact key _ _ _

lemma edgeCovers_id {l l' : Fin m} : EdgeCovers OrderHom.id l l' ↔ l = l' := by
  rw [Fin.ext_iff]
  show l.val ≤ l'.val ∧ l'.val < l.val + 1 ↔ _
  omega

/-- A map of chains over the identity of objects which is the identity on each edge is the
identity. -/
lemma chainMap_id (h : ∀ l l', EdgeCovers OrderHom.id l l' → (X l ⟶ X l'))
    (hh : ∀ l e, h l l e = 𝟙 (X l)) : chainMap OrderHom.id h = 𝟙 (chain X) := by
  refine hom_ext fun c ↦ ChainCell.ext rfl rfl (funext fun l ↦ ?_)
  show (coveringEdge OrderHom.id l).bind _ = c.label l
  rw [coveringEdge_eq_some (edgeCovers_id.2 rfl), Option.bind_some, hh]
  cases c.label l <;> rfl

/-- A composite of maps of chains is the map over the composite of the maps of objects. -/
lemma chainMap_comp {m'' : ℕ} {Z : Fin m'' → StrictNCat n} (θ : Fin (m + 1) →o Fin (m' + 1))
    (φ : Fin (m' + 1) →o Fin (m'' + 1)) (h : ∀ l l', EdgeCovers θ l l' → (X l ⟶ Y l'))
    (g : ∀ l l', EdgeCovers φ l l' → (Y l ⟶ Z l'))
    (k : ∀ l l', EdgeCovers (φ.comp θ) l l' → (X l ⟶ Z l'))
    (hk : ∀ l l' l'' (e : EdgeCovers θ l l') (e' : EdgeCovers φ l' l'')
      (e'' : EdgeCovers (φ.comp θ) l l''), k l l'' e'' = h l l' e ≫ g l' l'' e') :
    chainMap θ h ≫ chainMap φ g = chainMap (φ.comp θ) k := by
  refine hom_ext fun c ↦ ChainCell.ext rfl rfl (funext fun l'' ↦ ?_)
  show (coveringEdge φ l'').bind
      (fun e ↦ ((coveringEdge θ e.1).bind fun e' ↦ (c.label e'.1).map (h e'.1 e.1 e'.2).toFun).map
        (g e.1 l'' e.2).toFun) = (coveringEdge (φ.comp θ) l'').bind _
  by_cases hc : ∃ l, EdgeCovers (φ.comp θ) l l''
  · obtain ⟨l, hl⟩ := hc
    obtain ⟨l', h₁, h₂, hl'⟩ := exists_edgeCovers φ l'' _ (θ l.castSucc) (θ l.succ)
      (Nat.add_sub_cancel' (show (θ l.castSucc).val ≤ (θ l.succ).val from
        θ.monotone (Fin.castSucc_le_succ l))).symm hl.1 hl.2
    rw [coveringEdge_eq_some hl, coveringEdge_eq_some hl', Option.bind_some, Option.bind_some,
      coveringEdge_eq_some (show EdgeCovers θ l l' from ⟨h₁, h₂⟩), Option.bind_some,
      Option.map_map, hk l l' l'' ⟨h₁, h₂⟩ hl' hl]
    rfl
  · rw [coveringEdge_eq_none (fun l e ↦ hc ⟨l, e⟩)]
    rcases coveringEdge φ l'' with _ | ⟨l', hl'⟩
    · rfl
    · show Option.map _ ((coveringEdge θ l').bind _) = none
      rw [coveringEdge_eq_none (fun l e ↦ hc ⟨l, ?_, ?_⟩)]
      · rfl
      · exact le_trans (φ.monotone (show θ l.castSucc ≤ l'.castSucc from e.1)) hl'.1
      · exact hl'.2.trans_le (φ.monotone (show l'.succ ≤ θ l.succ from e.2))

end StrictNCat

end Canon
