/-
The sign of a cut region is tied to its surfaces once it is so at the rim.
-/
import Canon.Lemmas.Manifold3.Pattern.CutRegionKept
import Canon.Lemmas.Manifold3.Pattern.CutRegionSign
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The tie from the rim

Call two parent faces of one vertex crossed when they are not adjacent and a new face touches
both: the rim crosses a cusp between them.  At an edge of kept faces the cells are parent cells,
band triangles and squares at crossings.  If a band triangle is opposite to the parent triangle
beside it, the two cells at every edge without a crossed face agree.  Round a crossed face the
readings of all corners sum to zero, so the one remaining edge, or the two crossings, agree too.

## Main results

* `Manifold3.Pattern.IsOrientation.comap`: orientations restrict.
* `Manifold3.Pattern.CutRegion.Crosses`: two kept faces with a crossing between them.
* `Manifold3.Pattern.CutRegion.IsCellular.encard_corners`: two corners at every edge.
* `Manifold3.Pattern.CutRegion.IsCellular.finite_childAdj_of_crosses`: finitely many neighbours.
* `Manifold3.Pattern.CutRegion.exists_opposite_of_changes`: the rim from the changes of label.
* `Manifold3.Pattern.CutRegion.IsCellular.isTied`: the tie from the rim.
-/

noncomputable section

open FinePattern

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

/-- A corner sign restricts to the faces in a part of the pattern. -/
theorem IsCornerSign.comap {F F' : Type} {D : SimpleGraph F} {σ τ : F → F → F → SignType}
    (h : IsCornerSign D σ τ) {f : F' → F} (hf : Function.Injective f) :
    IsCornerSign (D.comap f) (fun a b c => σ (f a) (f b) (f c))
      fun a b c => τ (f a) (f b) (f c) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have square : ∀ {a b c d}, IsSquare (D.comap f) a b c d → IsSquare D (f a) (f b) (f c) (f d) :=
    fun ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ => ⟨a₁, a₂, a₃, a₄, hf.ne a₅, hf.ne a₆, a₇, a₈⟩
  have corner : ∀ {u a b}, IsCorner (D.comap f) u a b → IsCorner D (f u) (f a) (f b) :=
    fun ⟨a₁, a₂, a₃⟩ => ⟨a₁, a₂, a₃.imp id fun ⟨c, hc⟩ => ⟨f c, square hc⟩⟩
  exact ⟨fun u a b hc => h₁ _ _ _ (corner hc),
    fun u a b b' hc hc' hne => h₂ _ _ _ _ (corner hc) (corner hc') (hf.ne hne),
    fun u a b ha hab hb => h₃ _ _ _ ha hab hb, fun a b c d hs => h₄ _ _ _ _ (square hs)⟩

/-- An orientation restricts to the faces in a part of the pattern. -/
theorem IsOrientation.comap {F F' : Type} {D : SimpleGraph F} {σ : F → F → F → SignType}
    (h : IsOrientation D σ) {f : F' → F} (hf : Function.Injective f) :
    IsOrientation (D.comap f) fun a b c => σ (f a) (f b) (f c) :=
  h.elim fun _ hτ => ⟨_, hτ.comap hf⟩

namespace CutRegion

section Sums

variable {α : Type} (N : Finset α) (f : α → α → ℤ)

/-- If all pairs are skew and all rows but one vanish, so does that one. -/
private theorem sum_row_eq_zero (a₀ : α) (h₀ : a₀ ∈ N)
    (hskew : ∀ a ∈ N, ∀ b ∈ N, f b a = -f a b)
    (hrow : ∀ a ∈ N, a ≠ a₀ → ∑ b ∈ N, f a b = 0) : ∑ b ∈ N, f a₀ b = 0 := by
  have h₁ : ∑ a ∈ N, ∑ b ∈ N, f a b = ∑ b ∈ N, f a₀ b := Finset.sum_eq_single_of_mem a₀ h₀ hrow
  have h₂ : ∑ a ∈ N, ∑ b ∈ N, f a b = -∑ a ∈ N, ∑ b ∈ N, f a b := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b hb => hskew a ha b hb
  rw [← h₁]
  omega

/-- If all rows vanish and all pairs but one are skew, so is that one. -/
private theorem skew_of_sum_rows (n m : α) (hn : n ∈ N) (hm : m ∈ N) (hnm : n ≠ m)
    (hskew : ∀ a ∈ N, ∀ b ∈ N, ¬ (a = n ∧ b = m) → ¬ (a = m ∧ b = n) → f b a = -f a b)
    (hrow : ∀ a ∈ N, ∑ b ∈ N, f a b = 0) : f n m + f m n = 0 := by
  classical
  let g a b := f a b + f b a
  have h₀ : ∑ a ∈ N, ∑ b ∈ N, g a b = 0 := by
    have : ∑ a ∈ N, ∑ b ∈ N, f b a = 0 := by rw [Finset.sum_comm]; exact Finset.sum_eq_zero hrow
    simp only [g, Finset.sum_add_distrib, Finset.sum_eq_zero hrow, this, add_zero]
  have hg : ∀ a ∈ N, ∀ b ∈ N, ¬ (a = n ∧ b = m) → ¬ (a = m ∧ b = n) → g a b = 0 :=
    fun a ha b hb h₁ h₂ => by simp [g, hskew a ha b hb h₁ h₂]
  rw [← Finset.sum_subset (s₁ := {n, m}) (by simp [Finset.insert_subset_iff, hn, hm])
    (fun a ha h => Finset.sum_eq_zero fun b hb => hg a ha b hb
      (fun e => h (by simp [e.1])) fun e => h (by simp [e.1])), Finset.sum_pair hnm] at h₀
  rw [Finset.sum_eq_single_of_mem m hm fun b hb hne => hg n hn b hb (fun e => hne e.2)
      fun e => hnm e.1,
    Finset.sum_eq_single_of_mem n hn fun b hb hne => hg m hm b hb (fun e => hnm e.1.symm)
      fun e => hne e.2] at h₀
  simp only [g] at h₀
  omega

end Sums

/-- Two signs with sum zero are opposite. -/
private theorem eq_neg_of_add_eq_zero_sign : ∀ {x y : SignType}, (x : ℤ) + y = 0 → y = -x := by
  decide

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- The rim crosses a cusp between two kept faces of one vertex. -/
def Crosses (k j : σ.Kept) : Prop :=
  k ≠ j ∧ ¬ D.Adj k.1.2 j.1.2 ∧ ∃ n : S.New, S.newFaces.childAdj.Adj (.inl k) (.inr n) ∧
    S.newFaces.childAdj.Adj (.inl j) (.inr n)

/-- Crossing has no direction. -/
theorem Crosses.symm {k j : σ.Kept} (h : S.Crosses k j) : S.Crosses j k :=
  ⟨h.1.symm, fun e => h.2.1 e.symm, h.2.2.imp fun _ e => e.symm⟩

/-- Crossed faces are at one vertex. -/
theorem Crosses.vertex_eq {k j : σ.Kept} (h : S.Crosses k j) : k.1.1 = j.1.1 := by
  obtain ⟨-, -, n, h₁, h₂⟩ := h
  exact (S.childAdj_iff_model.1 h₁).1.trans (S.childAdj_iff_model.1 h₂).1.symm

/-- A square of kept faces is one of the parent. -/
theorem isSquare_of_kept {i j k l : σ.Kept}
    (h : IsSquare S.newFaces.childAdj (.inl i) (.inl j) (.inl k) (.inl l)) :
    IsSquare D i.1.2 j.1.2 k.1.2 l.1.2 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  obtain ⟨v₁, d₁⟩ := S.newFaces.childAdj_inl_inl.1 h₁
  obtain ⟨v₂, d₂⟩ := S.newFaces.childAdj_inl_inl.1 h₂
  obtain ⟨v₃, d₃⟩ := S.newFaces.childAdj_inl_inl.1 h₃
  obtain ⟨-, d₄⟩ := S.newFaces.childAdj_inl_inl.1 h₄
  exact ⟨d₁, d₂, d₃, d₄,
    fun e => h₅ (congrArg Sum.inl (Subtype.ext (Prod.ext (v₁.trans v₂) e))),
    fun e => h₆ (congrArg Sum.inl (Subtype.ext (Prod.ext (v₂.trans v₃) e))),
    fun e => h₇ (S.newFaces.childAdj_inl_inl.2 ⟨v₁.trans v₂, e⟩),
    fun e => h₈ (S.newFaces.childAdj_inl_inl.2 ⟨v₂.trans v₃, e⟩)⟩

/-- A new face beside a kept face is no end of a hinge. -/
theorem not_isHinge_new {k : σ.Kept} {n : S.New}
    (h : S.newFaces.childAdj.Adj (.inl k) (.inr n)) (b : σ.Kept ⊕ S.New) :
    ¬ S.IsHinge (.inr n) b := by
  rintro (⟨_, _, e, -⟩ | ⟨p, q, e, -, he⟩)
  · exact Sum.inr_ne_inl e
  · have h' := (S.childAdj_iff_model.1 h).2
    rw [e] at h'
    exact S.not_touchAt_of_mem_ideal he _ h'

/-- A new face beside a kept face is a face of the region. -/
theorem exists_face_of_touch {k : σ.Kept} {n : S.New}
    (h : S.newFaces.childAdj.Adj (.inl k) (.inr n)) : ∃ p, n.1 = .inr p :=
  (S.newFaces.childAdj_inl_inr.1 h).2.imp fun _ => And.left

/-- At a new face a filled triangle has opposite readings. -/
theorem childSign_swap_filled (s : F → F → F → SignType) {n : S.New} {p : S.region.Face}
    (hn : n.1 = .inr p) {a b : σ.Kept ⊕ S.New} (ha : S.newFaces.childAdj.Adj (.inr n) a)
    (hb : S.newFaces.childAdj.Adj (.inr n) b) (hab : S.filled.Adj (S.base a) (S.base b)) :
    S.childSign s (.inr n) b a = -S.childSign s (.inr n) a b := by
  have f₁ := S.filled_adj_of_childAdj ha
  have f₂ := S.filled_adj_of_childAdj hb
  have hbase : S.base (.inr n) = .inr p := congrArg (Sum.map Sum.inr id) hn
  rw [hbase] at f₁ f₂
  rw [(S.childSign_of_adj s hb ha).1, (S.childSign_of_adj s ha hb).1, hbase,
    S.surfaceSign_swap f₁ f₂ hab, mul_neg]

/-- The two readings of a crossing are opposite. -/
theorem childSign_swap_crosses (s : F → F → F → SignType) {n : S.New} {k j : σ.Kept}
    (hk : S.newFaces.childAdj.Adj (.inl k) (.inr n))
    (hj : S.newFaces.childAdj.Adj (.inl j) (.inr n)) (hne : k ≠ j) :
    S.childSign s (.inr n) (.inl j) (.inl k) = -S.childSign s (.inr n) (.inl k) (.inl j) := by
  obtain ⟨p, hp⟩ := S.exists_face_of_touch hk
  exact S.childSign_swap_filled s hp hk.symm hj.symm
    (S.filled_adj_of_hinge hp hk.symm hj.symm (fun e => hne (Sum.inl_injective e))
      (.inl ⟨k, j, rfl, rfl⟩))

/-- A square whose kept faces at the first and third place are crossed. -/
theorem squareSign_crossing (τ s : F → F → F → SignType) {k j : σ.Kept}
    {a b : σ.Kept ⊕ S.New} (ha : S.newFaces.childAdj.Adj (.inl k) a)
    (hb : S.newFaces.childAdj.Adj (.inl k) b) :
    (∀ n, a = .inr n → S.squareSign τ s (.inl k) a (.inl j) b =
      S.childSign s (.inr n) (.inl j) (.inl k)) ∧
    (∀ i n, a = .inl i → b = .inr n → S.squareSign τ s (.inl k) a (.inl j) b =
      S.childSign s (.inr n) (.inl k) (.inl j)) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro n rfl
    simp [squareSign, S.not_isHinge_new ha]
  · rintro i n rfl rfl
    have : ¬ S.IsHinge (.inl i) (.inr n) := fun e => S.not_isHinge_new hb _ (S.isHinge_comm e)
    simp [squareSign, this]

variable {S}

/-- A square at a kept face is one of kept faces, or is beside a crossing of two of its faces. -/
theorem IsCellular.square_kept (hS : S.IsCellular) {k : σ.Kept} {a c b : σ.Kept ⊕ S.New}
    (h : IsSquare S.newFaces.childAdj (.inl k) a c b) :
    (∃ i j l : σ.Kept, a = .inl i ∧ c = .inl j ∧ b = .inl l) ∨
      (∃ (i l : σ.Kept) (n : S.New), a = .inl i ∧ c = .inr n ∧ b = .inl l ∧ S.Crosses i l) ∨
      ∃ j : σ.Kept, c = .inl j ∧ S.Crosses k j ∧ ∃ n, a = .inr n ∨ b = .inr n := by
  have crosses : ∀ {i l : σ.Kept} {n : S.New},
      S.newFaces.childAdj.Adj (.inl i) (.inr n) → S.newFaces.childAdj.Adj (.inl l) (.inr n) →
      Sum.inl i ≠ (Sum.inl l : σ.Kept ⊕ S.New) → ¬ S.newFaces.childAdj.Adj (.inl i) (.inl l) →
      S.Crosses i l :=
    fun hi hl hne hn => ⟨fun e => hne (congrArg Sum.inl e),
      fun e => hn (S.newFaces.childAdj_inl_inl.2
        ⟨(S.childAdj_iff_model.1 hi).1.trans (S.childAdj_iff_model.1 hl).1.symm, e⟩), _, hi, hl⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := id h
  rcases hS.kept_or_hinged h with ⟨_, i, j, l, -, hi, hj, hl⟩ | hh | hh
  · exact .inl ⟨i, j, l, hi, hj, hl⟩
  · obtain ⟨hab, -, n, p, hp, e | rfl⟩ := hh
    · exact absurd e Sum.inl_ne_inr
    rcases a with i | m
    · rcases b with l | m
      · exact .inr (.inl ⟨i, l, n, rfl, rfl, rfl, crosses h₂ h₃.symm h₆ h₈⟩)
      · exact absurd (S.isHinge_comm hab) (S.not_isHinge_new h₄.symm _)
    · exact absurd hab (S.not_isHinge_new h₁ _)
  · obtain ⟨hck, -, n, p, hp, hn⟩ := hh
    rcases hck with ⟨j, k', rfl, -⟩ | ⟨q, r, -, e, -⟩
    · refine .inr (.inr ⟨j, rfl, ?_, n, hn⟩)
      rcases hn with rfl | rfl
      · exact crosses h₁ h₂.symm h₅ h₇
      · exact crosses h₄.symm h₃ h₅ h₇
    · exact absurd e Sum.inl_ne_inr

/-- **Two corners lie at every edge of a child.** -/
theorem IsCellular.encard_corners (hS : S.IsCellular) {u a : σ.Kept ⊕ S.New}
    (h : S.newFaces.childAdj.Adj u a) :
    {b | IsCorner S.newFaces.childAdj u a b}.encard = 2 := by
  let Q := {e : (σ.Kept ⊕ S.New) × (σ.Kept ⊕ S.New) |
    IsSquare S.newFaces.childAdj u a e.1 e.2}
  have heq : {b | IsCorner S.newFaces.childAdj u a b} =
      {w | S.newFaces.childAdj.Adj u w ∧ S.newFaces.childAdj.Adj a w} ∪ Prod.snd '' Q := by
    ext b
    refine ⟨fun hb => hb.2.2.imp (fun e => ⟨hb.2.1, e⟩)
      fun ⟨c, hc⟩ => ⟨(c, b), hc.reverse, rfl⟩, ?_⟩
    rintro (⟨h₁, h₂⟩ | ⟨⟨c, b'⟩, hq, rfl⟩)
    · exact ⟨h, h₁, .inl h₂⟩
    · exact ⟨h, hq.2.2.2.1.symm, .inr ⟨c, (show IsSquare _ u a c b' from hq).reverse⟩⟩
  have hdisj : Disjoint {w | S.newFaces.childAdj.Adj u w ∧ S.newFaces.childAdj.Adj a w}
      (Prod.snd '' Q) := by
    rw [Set.disjoint_left]
    rintro w ⟨-, hw⟩ ⟨e, he, rfl⟩
    exact he.2.2.2.2.2.2.2 hw
  have hinj : Set.InjOn Prod.snd Q := by
    rintro ⟨c, b⟩ hq ⟨c', b'⟩ hq' (rfl : b = b')
    refine Prod.ext ?_ rfl
    exact ((hS.eq_or_eq_of_square (show IsSquare _ u a c b from hq).rotate hq'.2.1
      hq'.2.2.1.symm).resolve_right hq'.2.2.2.2.1.symm).symm
  rw [heq, Set.encard_union_eq hdisj, hinj.encard_image]
  exact hS.encard_cells h

/-- The third corner at an edge is one of two given ones. -/
theorem IsCellular.eq_or_eq_of_corner (hS : S.IsCellular) {u a b b' c : σ.Kept ⊕ S.New}
    (hb : IsCorner S.newFaces.childAdj u a b) (hb' : IsCorner S.newFaces.childAdj u a b')
    (hne : b ≠ b') (hc : IsCorner S.newFaces.childAdj u a c) : c = b ∨ c = b' := by
  obtain ⟨x, y, -, hset⟩ := Set.encard_eq_two.1 (hS.encard_corners hb.1)
  have all : ∀ {z}, IsCorner S.newFaces.childAdj u a z → z = x ∨ z = y := fun h => by
    simpa using hset.subset h
  have := all hb; have := all hb'; have := all hc
  grind

variable {τ s : F → F → F → SignType}

/-- **The two cells at an edge from a kept face to a new one are oriented alike.** -/
theorem IsCellular.cornerSign_new (hS : S.IsCellular) (hor : S.IsOriented) {k : σ.Kept}
    {n : S.New} {b b' : σ.Kept ⊕ S.New}
    (h : IsCorner S.newFaces.childAdj (.inl k) (.inr n) b)
    (h' : IsCorner S.newFaces.childAdj (.inl k) (.inr n) b') (hne : b ≠ b') :
    S.cornerSign τ s (.inl k) (.inr n) b' = -S.cornerSign τ s (.inl k) (.inr n) b := by
  obtain ⟨p, hp⟩ := S.exists_face_of_touch h.1
  have hbase : S.base (.inr n) = .inr p := congrArg (Sum.map Sum.inr id) hp
  have hv := (S.childAdj_iff_model.1 h.1).1
  -- the third vertex of the filled triangle that gives the sign
  have apex : ∀ {b}, IsCorner S.newFaces.childAdj (.inl k) (.inr n) b → ∃ z,
      S.newFaces.childAdj.Adj (.inr n) z ∧
        S.filled.Adj (S.base (.inl k)) (S.base z) ∧
        S.cornerSign τ s (.inl k) (.inr n) b = S.childSign s (.inr n) z (.inl k) ∧
        (z = b ∨ IsSquare S.newFaces.childAdj (.inl k) (.inr n) z b) := by
    intro b hb
    rcases hb.2.2 with hnb | ⟨c, hc⟩
    · refine ⟨b, hnb, S.filled_adj_of_childAdj hb.2.1, ?_, .inl rfl⟩
      rw [cornerSign_of_adj τ s hnb]
      exact (S.childSign_of_adj s hnb hb.1.symm).2.2
    · have hq : IsSquare S.newFaces.childAdj (.inl k) (.inr n) c b := hc.reverse
      rcases hS.square_kept hq with ⟨_, _, _, e, -⟩ | ⟨_, _, _, e, -⟩ | ⟨j, rfl, hkj, -⟩
      · exact absurd e Sum.inr_ne_inl
      · exact absurd e Sum.inr_ne_inl
      · refine ⟨.inl j, hq.2.1, ?_, ?_, .inr hq⟩
        · exact S.filled_adj_of_hinge hp hb.1.symm hq.2.1 (fun e => hkj.1 (Sum.inl_injective e))
            (.inl ⟨k, j, rfl, rfl⟩)
        · rw [hS.cornerSign_of_square τ s hq]
          exact (S.squareSign_crossing τ s hb.1 hb.2.1).1 n rfl
  obtain ⟨z, hz, fz, ev, hcase⟩ := apex h
  obtain ⟨z', hz', fz', ev', hcase'⟩ := apex h'
  have hzz : S.base z ≠ S.base z' := fun e => by
    obtain rfl := S.base_injective
      ((S.childAdj_iff_model.1 hz).1.symm.trans (S.childAdj_iff_model.1 hz').1) e
    rcases hcase with rfl | hq <;> rcases hcase' with rfl | hq'
    · exact hne rfl
    · exact hq'.2.2.2.2.2.2.1 h.2.1
    · exact hq.2.2.2.2.2.2.1 h'.2.1
    · exact hne ((hS.eq_or_eq_of_square hq hq'.2.2.2.1.symm hq'.2.2.1).resolve_left
        hq'.2.2.2.2.2.1.symm).symm
  have f : S.filled.Adj (.inr p) (S.base (.inl k)) := hbase ▸ S.filled_adj_of_childAdj h.1.symm
  rw [ev, ev', S.childSign_swap_filled s hp h.1.symm hz fz,
    S.childSign_swap_filled s hp h.1.symm hz' fz', neg_neg,
    (S.childSign_of_adj s h.1.symm hz).1, (S.childSign_of_adj s h.1.symm hz').1, hbase,
    hor.surfaceSign_opposite hS f (hbase ▸ S.filled_adj_of_childAdj hz) fz
      (hbase ▸ S.filled_adj_of_childAdj hz') fz' hzz, mul_neg, neg_neg]

/-- A corner of kept faces beside no crossing is a corner of the parent, with its sign. -/
theorem IsCellular.cornerSign_kept (hS : S.IsCellular)
    (htri : ∀ u a b, D.Adj u a → D.Adj a b → D.Adj b u →
      τ u a b = s u a b ∧ τ a b u = τ u a b)
    {k k' j : σ.Kept} (h : IsCorner S.newFaces.childAdj (.inl k) (.inl k') (.inl j))
    (hno : ¬ S.Crosses k' j) :
    IsCorner D k.1.2 k'.1.2 j.1.2 ∧
      S.cornerSign τ s (.inl k) (.inl k') (.inl j) = τ k.1.2 k'.1.2 j.1.2 := by
  have d₁ := (S.newFaces.childAdj_inl_inl.1 h.1).2
  have d₂ := (S.newFaces.childAdj_inl_inl.1 h.2.1).2
  rcases h.2.2 with hb | ⟨c, hc⟩
  · have d₃ := (S.newFaces.childAdj_inl_inl.1 hb).2
    rw [cornerSign_of_adj τ s hb]
    exact ⟨⟨d₁, d₂, .inl d₃⟩, (htri _ _ _ d₁ d₃ d₂.symm).1.symm⟩
  · rcases hS.square_kept hc.reverse with ⟨_, i, _, -, rfl, -⟩ | ⟨_, _, _, e, -, e', hcr⟩ |
      ⟨_, -, -, n, e | e⟩
    · rw [hS.cornerSign_of_square τ s hc.reverse]
      exact ⟨⟨d₁, d₂, .inr ⟨i.1.2, S.isSquare_of_kept hc⟩⟩, rfl⟩
    · exact absurd (Sum.inl_injective e ▸ Sum.inl_injective e' ▸ hcr) hno
    · exact absurd e Sum.inl_ne_inr
    · exact absurd e Sum.inl_ne_inr

/-- **A crossed face has finitely many neighbours in its child**: an element that fixes it fixes
its face across, and with it the crossing between them. -/
theorem IsCellular.finite_childAdj_of_crosses (hS : S.IsCellular)
    (huniq : ∀ k j j', S.Crosses k j → S.Crosses k j' → j = j') {k j : σ.Kept}
    (hkj : S.Crosses k j) : {a | S.newFaces.childAdj.Adj (.inl k) a}.Finite := by
  obtain ⟨-, -, n, hn, hn'⟩ := id hkj
  have move : ∀ (g : G) {l : σ.Kept} {m : S.New}, S.newFaces.childAdj.Adj (.inl l) (.inr m) →
      S.newFaces.childAdj.Adj (.inl (g • l)) (.inr (g • m)) := fun g {l m} h =>
    S.newFaces.childAdj_inl_inr.2
      ⟨by rw [S.newFaces.edge_smul, Prod.smul_fst, ← (S.newFaces.childAdj_inl_inr.1 h).1]; rfl,
        S.newFaces.touch_smul g (S.newFaces.childAdj_inl_inr.1 h).2⟩
  have free : ∀ g : G, g • k.1.1 = k.1.1 → g • k.1.2 = k.1.2 → g = 1 := by
    intro g h₁ h₂
    have hk : g • k = k := Subtype.ext (Prod.ext h₁ h₂)
    have hk' : ∀ {m}, S.newFaces.childAdj.Adj (.inl k) (.inr m) →
        S.newFaces.childAdj.Adj (.inl k) (.inr (g • m)) := fun h => by
      simpa only [hk] using move g h
    have hj : g • j = j := (huniq k j _ hkj ⟨fun e => hkj.1 (smul_left_cancel g (hk.trans e)),
      fun e => hkj.2.1 (by
        have := σ.isInvariant g⁻¹ (show D.Adj k.1.2 (g • j.1.2) from e)
        rwa [inv_smul_eq_iff.2 h₂.symm, inv_smul_smul] at this),
      g • n, hk' hn, move g hn'⟩).symm
    have hj' : ∀ {m}, S.newFaces.childAdj.Adj (.inl j) (.inr m) →
        S.newFaces.childAdj.Adj (.inl j) (.inr (g • m)) := fun h => by
      simpa only [hj] using move g h
    obtain ⟨x, y, -, hset⟩ := Set.encard_eq_two.1 (hS.crossed n k j hkj.1 hn hn' hkj.2.1)
    have all : ∀ {m}, S.newFaces.childAdj.Adj (.inl k) (.inr m) →
        S.newFaces.childAdj.Adj (.inl j) (.inr m) → Sum.inr m = x ∨ Sum.inr m = y := fun h h' => by
      simpa using hset.subset ⟨h, h'⟩
    have e₀ := all hn hn'
    have e₁ := all (hk' hn) (hj' hn')
    have e₂ := all (hk' (hk' hn)) (hj' (hj' hn'))
    have hsq : g • g • n = n := by
      by_contra hne
      have hn₁ : g • n ≠ n := fun e => hne (by rw [e, e])
      have hn₂ : g • g • n ≠ g • n := fun e => hn₁ (smul_left_cancel g e)
      have inj : ∀ {a b : S.New}, a ≠ b → (Sum.inr a : σ.Kept ⊕ S.New) ≠ Sum.inr b :=
        fun h e => h (Sum.inr_injective e)
      have := inj hne; have := inj hn₁; have := inj hn₂
      grind
    obtain ⟨p, hp⟩ := S.exists_face_of_touch hn
    refine σ.torsionFree g 2 two_ne_zero ?_
    rw [pow_two]
    rw [smul_smul] at hsq
    obtain ⟨a, t⟩ := n
    obtain rfl : a = Sum.inr p := hp
    exact S.eq_one_of_faceHom_eq (Sum.inr_injective (congrArg Prod.fst hsq))
  obtain ⟨E₁, hE₁⟩ := σ.finite_incidence
  obtain ⟨E₂, hE₂⟩ := S.newFaces.finite_touch
  have eq : ∀ {g h : G}, g • k.1.1 = h • k.1.1 → g • k.1.2 = h • k.1.2 → g = h := fun {g h} e e' =>
    (inv_mul_eq_one.1 (free (g⁻¹ * h) (by rw [mul_smul, ← e, inv_smul_smul])
      (by rw [mul_smul, ← e', inv_smul_smul])))
  have hA : {i : σ.Kept | S.newFaces.childAdj.Adj (.inl k) (.inl i)}.Finite := by
    have key : ∀ i : {i : σ.Kept | S.newFaces.childAdj.Adj (.inl k) (.inl i)},
        ∃ e : E₁, ∃ g : G, (g • k.1.1, g • k.1.2, g • i.1.1.2) = e.1 := fun ⟨i, hi⟩ => by
      obtain ⟨hv, hD⟩ := S.newFaces.childAdj_inl_inl.1 hi
      obtain ⟨g, hg⟩ := hE₁ k.1.1 k.1.2 i.1.2 k.2 (hv ▸ i.2) (.inr hD)
      exact ⟨⟨_, hg⟩, g, rfl⟩
    choose e g hg using key
    rw [← Set.finite_coe_iff]
    refine Finite.of_injective e fun a b hab => ?_
    have := (hg a).trans ((congrArg Subtype.val hab).trans (hg b).symm)
    simp only [Prod.mk.injEq] at this
    obtain ⟨t₁, t₂, t₃⟩ := this
    rw [eq t₁ t₂] at t₃
    exact Subtype.ext (Subtype.ext (Prod.ext
      ((S.newFaces.childAdj_inl_inl.1 a.2).1.symm.trans (S.newFaces.childAdj_inl_inl.1 b.2).1)
      (smul_left_cancel _ t₃)))
  have hB : {m : S.New | S.newFaces.childAdj.Adj (.inl k) (.inr m)}.Finite := by
    have key : ∀ m : {m : S.New | S.newFaces.childAdj.Adj (.inl k) (.inr m)},
        ∃ e : E₂, ∃ g : G, (g • k.1.2, g • m.1) = e.1 := fun ⟨m, hm⟩ => by
      obtain ⟨g, hg⟩ := hE₂ _ _ (S.newFaces.childAdj_inl_inr.1 hm).2
      exact ⟨⟨_, hg⟩, g, rfl⟩
    choose e g hg using key
    rw [← Set.finite_coe_iff]
    refine Finite.of_injective e fun a b hab => ?_
    have := (hg a).trans ((congrArg Subtype.val hab).trans (hg b).symm)
    simp only [Prod.mk.injEq] at this
    obtain ⟨t₁, t₂⟩ := this
    have hv := congrArg (fun m => (S.newFaces.edge m).1) t₂
    simp only [S.newFaces.edge_smul, Prod.smul_fst,
      ← (S.newFaces.childAdj_inl_inr.1 a.2).1, ← (S.newFaces.childAdj_inl_inr.1 b.2).1] at hv
    rw [eq hv t₁] at t₂
    exact Subtype.ext (smul_left_cancel _ t₂)
  refine ((hA.image Sum.inl).union (hB.image Sum.inr)).subset ?_
  rintro (i | m) h
  exacts [.inl ⟨i, h, rfl⟩, .inr ⟨m, h, rfl⟩]

/-- An opposite crossing read from the middle. -/
theorem squareSign_opposite (τ s : F → F → F → SignType) (a b d : σ.Kept) (n : S.New) :
    S.squareSign τ s (.inl a) (.inl b) (.inr n) (.inl d) =
      S.childSign s (.inr n) (.inl d) (.inl b) := by
  classical
  simp [squareSign, IsHinge]

/-- The reading of a corner, as a number. -/
private def reading (τ s : F → F → F → SignType) (u a b : σ.Kept ⊕ S.New) : ℤ :=
  open scoped Classical in
  if IsCorner S.newFaces.childAdj u a b then (S.cornerSign τ s u a b : ℤ) else 0

/-- The readings at one edge sum to those of its two corners. -/
private theorem IsCellular.sum_reading (hS : S.IsCellular) {u a b b' : σ.Kept ⊕ S.New}
    {N : Finset (σ.Kept ⊕ S.New)} (hN : ∀ c, S.newFaces.childAdj.Adj u c → c ∈ N)
    (hb : IsCorner S.newFaces.childAdj u a b) (hb' : IsCorner S.newFaces.childAdj u a b')
    (hne : b ≠ b') :
    ∑ c ∈ N, reading τ s u a c =
      (S.cornerSign τ s u a b : ℤ) + (S.cornerSign τ s u a b' : ℤ) := by
  classical
  have hsub : ({b, b'} : Finset (σ.Kept ⊕ S.New)) ⊆ N := by
    simp [Finset.insert_subset_iff, hN _ hb.2.1, hN _ hb'.2.1]
  rw [← Finset.sum_subset hsub fun c _ hc => show reading τ s u a c = 0 from if_neg fun h => hc
      (by simpa using hS.eq_or_eq_of_corner hb hb' hne h),
    Finset.sum_pair hne, reading, reading, if_pos hb, if_pos hb']

/-- The readings at one edge vanish once its two cells are oriented alike. -/
private theorem IsCellular.sum_reading_eq_zero (hS : S.IsCellular) {u a : σ.Kept ⊕ S.New}
    {N : Finset (σ.Kept ⊕ S.New)} (hN : ∀ c, S.newFaces.childAdj.Adj u c → c ∈ N)
    (ha : S.newFaces.childAdj.Adj u a)
    (h : ∀ b b', IsCorner S.newFaces.childAdj u a b → IsCorner S.newFaces.childAdj u a b' →
      b ≠ b' → S.cornerSign τ s u a b' = -S.cornerSign τ s u a b) :
    ∑ c ∈ N, reading τ s u a c = 0 := by
  obtain ⟨b, b', hne, hset⟩ := Set.encard_eq_two.1 (hS.encard_corners ha)
  have hb : IsCorner S.newFaces.childAdj u a b := hset.superset (Set.mem_insert b _)
  have hb' : IsCorner S.newFaces.childAdj u a b' := hset.superset (Set.mem_insert_of_mem b rfl)
  rw [hS.sum_reading hN hb hb' hne, h b b' hb hb' hne]
  cases S.cornerSign τ s u a b <;> rfl

/-- **An edge with no crossed face beside it has two cells oriented alike.** -/
theorem IsCellular.cornerSign_rim (hS : S.IsCellular)
    (hopp : ∀ u a b b', IsCorner D u a b → IsCorner D u a b' → b ≠ b' → τ u a b' = -τ u a b)
    (htri : ∀ u a b, D.Adj u a → D.Adj a b → D.Adj b u →
      τ u a b = s u a b ∧ τ a b u = τ u a b)
    (hrim : ∀ (k k' : σ.Kept) (n : S.New), S.newFaces.childAdj.Adj (.inl k) (.inl k') →
      S.newFaces.childAdj.Adj (.inl k) (.inr n) → S.newFaces.childAdj.Adj (.inl k') (.inr n) →
      ∃ j : σ.Kept, S.newFaces.childAdj.Adj (.inl k) (.inl j) ∧
        S.newFaces.childAdj.Adj (.inl k') (.inl j) ∧
        s k.1.2 k'.1.2 j.1.2 = -S.childSign s (.inl k) (.inl k') (.inr n))
    {k k' : σ.Kept} (hno : ∀ j, ¬ S.Crosses k' j)
    (hno' : ∀ j, S.Crosses k j → ¬ S.newFaces.childAdj.Adj (.inl k') (.inl j))
    {b b' : σ.Kept ⊕ S.New} (h : IsCorner S.newFaces.childAdj (.inl k) (.inl k') b)
    (h' : IsCorner S.newFaces.childAdj (.inl k) (.inl k') b') (hne : b ≠ b') :
    S.cornerSign τ s (.inl k) (.inl k') b' = -S.cornerSign τ s (.inl k) (.inl k') b := by
  have band : ∀ {n}, IsCorner S.newFaces.childAdj (.inl k) (.inl k') (.inr n) →
      S.newFaces.childAdj.Adj (.inl k') (.inr n) ∧ S.cornerSign τ s (.inl k) (.inl k') (.inr n) =
        S.childSign s (.inl k) (.inl k') (.inr n) := by
    intro n hn
    have hadj : S.newFaces.childAdj.Adj (.inl k') (.inr n) := hn.2.2.elim id fun ⟨c, hc⟩ => by
      rcases hS.square_kept hc.reverse with ⟨_, _, _, -, -, e⟩ | ⟨_, _, _, -, -, e, -⟩ |
        ⟨j, rfl, hkj, -⟩
      · exact absurd e Sum.inr_ne_inl
      · exact absurd e Sum.inr_ne_inl
      · exact absurd hc.reverse.2.1 (hno' j hkj)
    exact ⟨hadj, cornerSign_of_adj τ s hadj⟩
  -- beside a band lies a parent triangle
  have mixed : ∀ {n} {i : σ.Kept}, IsCorner S.newFaces.childAdj (.inl k) (.inl k') (.inr n) →
      IsCorner S.newFaces.childAdj (.inl k) (.inl k') (.inl i) →
      S.cornerSign τ s (.inl k) (.inl k') (.inl i) =
        -S.cornerSign τ s (.inl k) (.inl k') (.inr n) := by
    intro n i hn hi
    obtain ⟨hadj, hval⟩ := band hn
    obtain ⟨j, hj, hj', hs⟩ := hrim k k' n h.1 hn.2.1 hadj
    obtain rfl : i = j := by
      rcases hS.eq_or_eq_of_corner hn hi Sum.inr_ne_inl ⟨h.1, hj, .inl hj'⟩ with e | e
      · exact absurd e Sum.inl_ne_inr
      · exact (Sum.inl_injective e).symm
    rw [(hS.cornerSign_kept htri hi (hno i)).2, hval, (htri _ _ _
      (S.newFaces.childAdj_inl_inl.1 h.1).2 (S.newFaces.childAdj_inl_inl.1 hj').2
      (S.newFaces.childAdj_inl_inl.1 hj).2.symm).1, hs]
  rcases b with i | n <;> rcases b' with i' | n'
  · obtain ⟨hc, hv⟩ := hS.cornerSign_kept htri h (hno i)
    obtain ⟨hc', hv'⟩ := hS.cornerSign_kept htri h' (hno i')
    rw [hv, hv']
    exact hopp _ _ _ _ hc hc' fun e => hne (congrArg Sum.inl (Subtype.ext (Prod.ext
      ((S.newFaces.childAdj_inl_inl.1 h.2.1).1.symm.trans
        (S.newFaces.childAdj_inl_inl.1 h'.2.1).1) e)))
  · rw [mixed h' h, neg_neg]
  · exact mixed h h'
  · obtain ⟨hadj, -⟩ := band h
    obtain ⟨j, hj, hj', -⟩ := hrim k k' n h.1 h.2.1 hadj
    rcases hS.eq_or_eq_of_corner h h' hne ⟨h.1, hj, .inl hj'⟩ with e | e <;>
      exact absurd e Sum.inl_ne_inr

/-- **The readings of a corner at a crossed face are opposite**, unless it lies between two
crossings. -/
theorem IsCellular.cornerSign_skew (hS : S.IsCellular)
    (hτ : ∀ u a b, IsCorner D u a b → τ u a b ≠ 0 ∧ τ u b a = -τ u a b)
    (htri : ∀ u a b, D.Adj u a → D.Adj a b → D.Adj b u →
      τ u a b = s u a b ∧ τ a b u = τ u a b)
    {k : σ.Kept} (hside : ∀ i j, S.newFaces.childAdj.Adj (.inl k) (.inl i) → ¬ S.Crosses i j)
    {a b : σ.Kept ⊕ S.New} (h : IsCorner S.newFaces.childAdj (.inl k) a b)
    (hdef : ∀ x y j, a = .inr x → b = .inr y → S.Crosses k j →
      S.newFaces.childAdj.Adj (.inl j) (.inr x) → ¬ S.newFaces.childAdj.Adj (.inl j) (.inr y)) :
    S.cornerSign τ s (.inl k) b a = -S.cornerSign τ s (.inl k) a b := by
  rcases h.2.2 with hab | ⟨c, hc⟩
  · rw [cornerSign_of_adj τ s hab, cornerSign_of_adj τ s hab.symm]
    have new : ∀ {n : S.New} {x : σ.Kept ⊕ S.New},
        S.newFaces.childAdj.Adj (.inl k) (.inr n) → S.newFaces.childAdj.Adj (.inl k) x →
        S.newFaces.childAdj.Adj (.inr n) x →
        S.childSign s (.inl k) x (.inr n) = -S.childSign s (.inl k) (.inr n) x := by
      intro n x hn hx hnx
      obtain ⟨p, hp⟩ := S.exists_face_of_touch hn
      rw [(S.childSign_of_adj s hn.symm hnx).2.1, (S.childSign_of_adj s hnx hn.symm).2.2,
        S.childSign_swap_filled s hp hnx hn.symm (S.filled_adj_of_childAdj hx.symm)]
    rcases a with i | n
    · rcases b with l | m
      · have d₁ := (S.newFaces.childAdj_inl_inl.1 h.1).2
        have d₂ := (S.newFaces.childAdj_inl_inl.1 h.2.1).2
        have d₃ := (S.newFaces.childAdj_inl_inl.1 hab).2
        show s _ _ _ = -s _ _ _
        rw [← (htri _ _ _ d₁ d₃ d₂.symm).1, ← (htri _ _ _ d₂ d₃.symm d₁.symm).1]
        exact (hτ _ _ _ ⟨d₁, d₂, .inl d₃⟩).2
      · rw [new h.2.1 h.1 hab.symm, neg_neg]
    · exact new h.1 h.2.1 hab
  · have hq : IsSquare S.newFaces.childAdj (.inl k) a c b := hc.reverse
    rw [hS.cornerSign_of_square τ s hq, hS.cornerSign_of_square τ s hq.reverse.rotate]
    rcases hS.square_kept hq with ⟨i, j, l, rfl, rfl, rfl⟩ | ⟨i, l, _, rfl, -, -, hil⟩ |
      ⟨j, rfl, hkj, n, hn⟩
    · exact (hτ _ _ _ ⟨(S.newFaces.childAdj_inl_inl.1 h.1).2,
        (S.newFaces.childAdj_inl_inl.1 h.2.1).2, .inr ⟨j.1.2, S.isSquare_of_kept hc⟩⟩).2
    · exact absurd hil (hside i l h.1)
    · rcases a with i | x
      · rcases b with l | y
        · simp at hn
        · rw [(S.squareSign_crossing τ s h.1 h.2.1).2 i y rfl rfl,
            (S.squareSign_crossing τ s h.2.1 h.1).1 y rfl,
            S.childSign_swap_crosses s h.2.1 hq.2.2.1 hkj.1]
      · rcases b with l | y
        · rw [(S.squareSign_crossing τ s h.2.1 h.1).2 l x rfl rfl,
            (S.squareSign_crossing τ s h.1 h.2.1).1 x rfl,
            S.childSign_swap_crosses s h.1 hq.2.1.symm hkj.1, neg_neg]
        · exact absurd hq.2.2.1 (hdef x y j rfl rfl hkj hq.2.1.symm)

/-- **A corner at an edge of kept faces read from the other end.** -/
theorem IsCellular.exists_reverse (hS : S.IsCellular)
    (hτ : ∀ u a b, IsCorner D u a b → τ u a b ≠ 0 ∧ τ u b a = -τ u a b)
    (htri : ∀ u a b, D.Adj u a → D.Adj a b → D.Adj b u →
      τ u a b = s u a b ∧ τ a b u = τ u a b)
    (hsq : ∀ a b c d, IsSquare D a b c d → τ b c a = τ a b d)
    {k k' : σ.Kept} {b : σ.Kept ⊕ S.New}
    (h : IsCorner S.newFaces.childAdj (.inl k) (.inl k') b) :
    ∃ z, IsCorner S.newFaces.childAdj (.inl k') (.inl k) z ∧
      S.cornerSign τ s (.inl k) (.inl k') b = -S.cornerSign τ s (.inl k') (.inl k) z ∧
      (z = b ∧ S.newFaces.childAdj.Adj (.inl k) z ∨
        IsSquare S.newFaces.childAdj (.inl k) (.inl k') z b) := by
  rcases h.2.2 with hb | ⟨c, hc⟩
  · refine ⟨b, ⟨h.1.symm, hb, .inl h.2.1⟩, ?_, .inl ⟨rfl, h.2.1⟩⟩
    rw [cornerSign_of_adj τ s hb, cornerSign_of_adj τ s h.2.1]
    rcases b with j | n
    · have d₁ := (S.newFaces.childAdj_inl_inl.1 h.1).2
      have d₂ := (S.newFaces.childAdj_inl_inl.1 h.2.1).2
      have d₃ := (S.newFaces.childAdj_inl_inl.1 hb).2
      show s _ _ _ = -s _ _ _
      rw [← (htri _ _ _ d₁ d₃ d₂.symm).1, ← (htri _ _ _ d₁.symm d₂ d₃.symm).1,
        ← (htri _ _ _ d₁ d₃ d₂.symm).2]
      exact (hτ _ _ _ ⟨d₁.symm, d₃, .inl d₂⟩).2
    · obtain ⟨p, hp⟩ := S.exists_face_of_touch hb
      rw [(S.childSign_of_adj s h.2.1.symm hb.symm).2.1,
        (S.childSign_of_adj s hb.symm h.2.1.symm).2.1,
        S.childSign_swap_filled s hp h.2.1.symm hb.symm (S.filled_adj_of_childAdj h.1), neg_neg]
  · have hq : IsSquare S.newFaces.childAdj (.inl k) (.inl k') c b := hc.reverse
    refine ⟨c, ⟨h.1.symm, hq.2.1, .inr ⟨b, hq⟩⟩, ?_, .inr hq⟩
    rw [hS.cornerSign_of_square τ s hq, hS.cornerSign_of_square τ s hq.reverse]
    rcases hS.square_kept hq with ⟨i, j, l, ei, rfl, rfl⟩ | ⟨i, l, n, ei, rfl, rfl, hil⟩ |
      ⟨j, rfl, hkj, n, hn⟩
    · obtain rfl := Sum.inl_injective ei
      have hD := S.isSquare_of_kept hq
      show τ _ _ _ = -τ _ _ _
      rw [← hsq _ _ _ _ hD]
      exact (hτ _ _ _ ⟨hD.1.symm, hD.2.1, .inr ⟨l.1.2, hD⟩⟩).2
    · obtain rfl := Sum.inl_injective ei
      rw [S.squareSign_opposite, (S.squareSign_crossing τ s hq.1.symm hq.2.1).2 k n rfl rfl,
        S.childSign_swap_crosses s hq.2.1 hq.2.2.1.symm hil.1]
    · obtain rfl : b = .inr n := hn.resolve_left Sum.inl_ne_inr
      rw [(S.squareSign_crossing τ s h.1 h.2.1).2 k' n rfl rfl, S.squareSign_opposite,
        S.childSign_swap_crosses s h.2.1 hq.2.2.1 hkj.1, neg_neg]

/-- **The tie from the rim.**  A corner sign of the parent is tied to the surfaces if every
band triangle at a link in the rim is opposite to a parent triangle beside it, a crossed face has
one face across, and adjacent faces are not both crossed. -/
theorem IsCellular.isTied (hS : S.IsCellular) (hor : S.IsOriented)
    (hs : IsCornerSign D s τ)
    (hrim : ∀ (k k' : σ.Kept) (n : S.New), S.newFaces.childAdj.Adj (.inl k) (.inl k') →
      S.newFaces.childAdj.Adj (.inl k) (.inr n) → S.newFaces.childAdj.Adj (.inl k') (.inr n) →
      ∃ j : σ.Kept, S.newFaces.childAdj.Adj (.inl k) (.inl j) ∧
        S.newFaces.childAdj.Adj (.inl k') (.inl j) ∧
        s k.1.2 k'.1.2 j.1.2 = -S.childSign s (.inl k) (.inl k') (.inr n))
    (huniq : ∀ k j j', S.Crosses k j → S.Crosses k j' → j = j')
    (hpoint : ∀ k k' j j', S.newFaces.childAdj.Adj (.inl k) (.inl k') → S.Crosses k j →
      ¬ S.Crosses k' j') :
    S.IsTied τ s := by
  classical
  have hfin := fun k j => hS.finite_childAdj_of_crosses huniq (k := k) (j := j)
  obtain ⟨hτ, hopp, htri, hsq⟩ := hs
  have twoCommon : ∀ {k j : σ.Kept}, S.Crosses k j → ∀ {x y : σ.Kept ⊕ S.New}, x ≠ y →
      S.newFaces.childAdj.Adj (.inl k) x → S.newFaces.childAdj.Adj (.inl j) x →
      S.newFaces.childAdj.Adj (.inl k) y → S.newFaces.childAdj.Adj (.inl j) y →
      ∀ {z}, S.newFaces.childAdj.Adj (.inl k) z → S.newFaces.childAdj.Adj (.inl j) z →
        z = x ∨ z = y := by
    rintro k j ⟨hne, hD, n, hn, hn'⟩ x y hxy hx hx' hy hy' z hz hz'
    obtain ⟨p, q, -, hset⟩ := Set.encard_eq_two.1 (hS.crossed n k j hne hn hn' hD)
    have all : ∀ w, S.newFaces.childAdj.Adj (.inl k) w → S.newFaces.childAdj.Adj (.inl j) w →
        w = p ∨ w = q := fun w h₁ h₂ => by simpa using hset.subset ⟨h₁, h₂⟩
    have := all x hx hx'; have := all y hy hy'; have := all z hz hz'
    grind
  -- an edge of a kept face that is not crossed
  have edge : ∀ {k k' : σ.Kept}, (∀ j, ¬ S.Crosses k' j) → ∀ {b b' : σ.Kept ⊕ S.New},
      IsCorner S.newFaces.childAdj (.inl k) (.inl k') b →
      IsCorner S.newFaces.childAdj (.inl k) (.inl k') b' → b ≠ b' →
      S.cornerSign τ s (.inl k) (.inl k') b' = -S.cornerSign τ s (.inl k) (.inl k') b := by
    intro k k' hno b b' h h' hne
    by_cases hx : ∃ j, S.Crosses k j ∧ S.newFaces.childAdj.Adj (.inl k') (.inl j)
    swap
    · exact hS.cornerSign_rim hopp htri hrim hno (fun j hj e => hx ⟨j, hj, e⟩) h h' hne
    -- the cells round the crossed face
    obtain ⟨j, hkj, hk'j⟩ := hx
    obtain ⟨-, -, n, hn, hn'⟩ := id hkj
    set N := (hfin k j hkj).toFinset
    have hN : ∀ c, S.newFaces.childAdj.Adj (.inl k) c → c ∈ N := fun c hc => by simpa [N] using hc
    have hNmem : ∀ {c}, c ∈ N → S.newFaces.childAdj.Adj (.inl k) c := fun hc => by
      simpa [N] using hc
    have common := @twoCommon k j hkj (.inl k') (.inr n) Sum.inl_ne_inr h.1 hk'j.symm hn hn'
    have skew : ∀ a ∈ N, ∀ c ∈ N, reading τ s (.inl k) c a = -reading τ s (.inl k) a c := by
      intro a _ c _
      by_cases hc : IsCorner S.newFaces.childAdj (.inl k) a c
      · rw [reading, reading, if_pos hc, if_pos hc.symm, hS.cornerSign_skew hτ htri
          (fun i l hi => hpoint k i j l hi hkj) hc]
        · cases S.cornerSign τ s (.inl k) a c <;> rfl
        rintro x y j' rfl rfl hj' hx hy
        obtain rfl := huniq k j j' hkj hj'
        rcases common hc.1 hx with e | e
        · exact Sum.inr_ne_inl e
        rcases common hc.2.1 hy with e' | e'
        · exact Sum.inr_ne_inl e'
        obtain rfl := Sum.inr_injective (e.trans e'.symm)
        rcases hc.2.2 with e'' | ⟨d, hd⟩
        · exact e''.ne rfl
        · exact hd.2.2.2.2.1 rfl
      · rw [reading, reading, if_neg hc, if_neg fun e => hc e.symm, neg_zero]
    have key := sum_row_eq_zero N (reading τ s (.inl k)) (.inl k') (hN _ h.1) skew
        fun a ha hne' => by
      refine hS.sum_reading_eq_zero hN (hNmem ha) fun c c' hc hc' hcc => ?_
      rcases a with i | m
      · refine hS.cornerSign_rim hopp htri hrim (fun l => hpoint k i j l hc.1 hkj)
          (fun j' hj' e => ?_) hc hc' hcc
        obtain rfl := huniq k j j' hkj hj'
        rcases common hc.1 e.symm with e' | e'
        · exact hne' e'
        · exact Sum.inl_ne_inr e'
      · exact hS.cornerSign_new hor hc hc' hcc
    rw [hS.sum_reading hN h h' hne] at key
    exact eq_neg_of_add_eq_zero_sign key
  refine ⟨hτ, htri, hsq, ?_, ?_⟩
  · -- two crossings of one cusp
    intro n m k j hne hnm hD hn hn' hm hm'
    have hkj : S.Crosses k j := ⟨hne, hD, n, hn, hn'⟩
    set N := (hfin k j hkj).toFinset
    have hN : ∀ c, S.newFaces.childAdj.Adj (.inl k) c → c ∈ N := fun c hc => by simpa [N] using hc
    have hNmem : ∀ {c}, c ∈ N → S.newFaces.childAdj.Adj (.inl k) c := fun hc => by
      simpa [N] using hc
    have hnm' : (Sum.inr n : σ.Kept ⊕ S.New) ≠ .inr m := fun e => hnm (Sum.inr_injective e)
    have common := @twoCommon k j hkj (.inr n) (.inr m) hnm' hn hn' hm hm'
    have skew : ∀ a ∈ N, ∀ c ∈ N, ¬ (a = Sum.inr n ∧ c = Sum.inr m) →
        ¬ (a = Sum.inr m ∧ c = Sum.inr n) →
        reading τ s (.inl k) c a = -reading τ s (.inl k) a c := by
      intro a _ c _ h₁ h₂
      by_cases hc : IsCorner S.newFaces.childAdj (.inl k) a c
      · rw [reading, reading, if_pos hc, if_pos hc.symm, hS.cornerSign_skew hτ htri
          (fun i l hi => hpoint k i j l hi hkj) hc]
        · cases S.cornerSign τ s (.inl k) a c <;> rfl
        rintro x y j' rfl rfl hj' hx hy
        obtain rfl := huniq k j j' hkj hj'
        have hxy : (Sum.inr x : σ.Kept ⊕ S.New) ≠ .inr y := by
          rcases hc.2.2 with e | ⟨d, hd⟩
          exacts [e.ne, hd.2.2.2.2.1]
        rcases common hc.1 hx with e | e <;> rcases common hc.2.1 hy with e' | e'
        · exact hxy (e.trans e'.symm)
        · exact h₁ ⟨e, e'⟩
        · exact h₂ ⟨e, e'⟩
        · exact hxy (e.trans e'.symm)
      · rw [reading, reading, if_neg hc, if_neg fun e => hc e.symm, neg_zero]
    have key := skew_of_sum_rows N (reading τ s (.inl k)) _ _ (hN _ hn) (hN _ hm) hnm' skew
      fun a ha => by
        refine hS.sum_reading_eq_zero hN (hNmem ha) fun c c' hc hc' hcc => ?_
        rcases a with i | r
        · refine hS.cornerSign_rim hopp htri hrim (fun l => hpoint k i j l hc.1 hkj)
            (fun j' hj' e => ?_) hc hc' hcc
          obtain rfl := huniq k j j' hkj hj'
          rcases common hc.1 e.symm with e' | e' <;> exact Sum.inl_ne_inr e'
        · exact hS.cornerSign_new hor hc hc' hcc
    have hnadj : ¬ S.newFaces.childAdj.Adj (.inr n) (.inr m) := fun e => by
      obtain ⟨p, hp⟩ := S.exists_face_of_touch hn
      obtain ⟨q, hq⟩ := S.exists_face_of_touch hm
      have bn : S.base (.inr n) = .inr p := congrArg (Sum.map Sum.inr id) hp
      have bm : S.base (.inr m) = .inr q := congrArg (Sum.map Sum.inr id) hq
      have t₁ := (S.childAdj_iff_model.1 hn).2
      have t₂ := (S.childAdj_iff_model.1 hn').2
      have t₃ := (S.childAdj_iff_model.1 hm).2
      have t₄ := (S.childAdj_iff_model.1 hm').2
      have t₅ := (S.childAdj_iff_model.1 e).2
      rw [bn] at t₁ t₂ t₅
      rw [bm] at t₃ t₄ t₅
      exact not_touches_both S.isConvexBoundary_faceGraph.toIsInducedBoundary S.isLabelling_label
        t₅ (fun e' => hne (Subtype.ext (Prod.ext hkj.vertex_eq (Sum.inl_injective e'))))
        t₁ t₂ t₃ t₄
    have hq : IsSquare S.newFaces.childAdj (.inl k) (.inr n) (.inl j) (.inr m) :=
      ⟨hn, hn'.symm, hm', hm.symm, fun e => hne (Sum.inl_injective e), hnm',
        fun e => hD (S.newFaces.childAdj_inl_inl.1 e).2, hnadj⟩
    rw [reading, reading, if_pos ⟨hn, hm, .inr ⟨_, hq.reverse⟩⟩,
      if_pos ⟨hm, hn, .inr ⟨_, hq.reverse.rotate.reverse⟩⟩, hS.cornerSign_of_square τ s hq,
      hS.cornerSign_of_square τ s hq.reverse.rotate,
      (S.squareSign_crossing τ s hn hm).1 n rfl, (S.squareSign_crossing τ s hm hn).1 m rfl] at key
    rw [eq_neg_of_add_eq_zero_sign key, S.childSign_swap_crosses s hn hn' hne]
    simp
  · intro k k' b b' h h' hne
    by_cases hx : ∀ j, ¬ S.Crosses k' j
    · exact edge hx h h' hne
    obtain ⟨j, hj⟩ : ∃ j, S.Crosses k' j := by simpa using hx
    obtain ⟨z, hz, e, hcase⟩ := hS.exists_reverse hτ htri hsq h
    obtain ⟨z', hz', e', hcase'⟩ := hS.exists_reverse hτ htri hsq h'
    have hzz : z ≠ z' := by
      rintro rfl
      rcases hcase with ⟨rfl, ha⟩ | hq <;> rcases hcase' with ⟨rfl, ha'⟩ | hq'
      · exact hne rfl
      · exact hq'.2.2.2.2.2.2.1 ha
      · exact hq.2.2.2.2.2.2.1 ha'
      · exact hne ((hS.eq_or_eq_of_square hq hq'.2.2.2.1.symm hq'.2.2.1).resolve_left
          hq'.2.2.2.2.2.1.symm).symm
    rw [e, e', edge (fun l => hpoint k' k j l h.1.symm hj) hz hz' hzz]

/-- **The tie at the rim from the changes of label**: if at each change of label between two
adjacent faces the triangle at the first end has sign minus one and that at the second end sign
one, each band triangle there is opposite to the triangle beside it. -/
theorem exists_opposite_of_changes {τ : F → F → F → SignType} (hτ : IsCornerSign D s τ)
    (hch : ∀ w u v, S.label w = .inl u → S.label (S.region.next w) = .inl v → D.Adj u v →
      (∃ j, D.Adj u j ∧ D.Adj v j ∧ s u v j = -1 ∧ j ∈ σ.S (S.plane (S.region.bd w)).1) ∧
        ∃ j, D.Adj u j ∧ D.Adj v j ∧ s u v j = 1 ∧ j ∈ σ.S (S.plane (S.region.bd w)).2)
    (k k' : σ.Kept) (n : S.New) (hkk : S.newFaces.childAdj.Adj (.inl k) (.inl k'))
    (hn : S.newFaces.childAdj.Adj (.inl k) (.inr n))
    (hn' : S.newFaces.childAdj.Adj (.inl k') (.inr n)) :
    ∃ j : σ.Kept, S.newFaces.childAdj.Adj (.inl k) (.inl j) ∧
      S.newFaces.childAdj.Adj (.inl k') (.inl j) ∧
      s k.1.2 k'.1.2 j.1.2 = -S.childSign s (.inl k) (.inl k') (.inr n) := by
  obtain ⟨hv, hD⟩ := S.newFaces.childAdj_inl_inl.1 hkk
  obtain ⟨hk, p, hp, ht⟩ := S.newFaces.childAdj_inl_inr.1 hn
  obtain ⟨-, p', hp', ht'⟩ := S.newFaces.childAdj_inl_inr.1 hn'
  obtain rfl : p = p' := Sum.inr_injective (hp.symm.trans hp')
  have huv : (Sum.inl k.1.2 : F ⊕ L) ≠ .inl k'.1.2 := fun e => hD.ne (Sum.inl_injective e)
  obtain ⟨x, hx, hlx, hcase⟩ :=
    attach_corner S.isConvexBoundary_faceGraph.toIsInducedBoundary huv ht ht'
  obtain ⟨w, hw, hw₁, hw₂⟩ := S.exists_change_position hlx
  subst hx
  have hbase : S.base (.inr n) = .inr (S.changeFace w) :=
    congrArg (Sum.map Sum.inr id) (hp.trans (congrArg Sum.inr hw))
  have hedge : k.1.1 = (sideEdge (S.plane (S.region.bd w)) n.2).1 := by
    rw [← S.faceLevel_changeFace, ← hw]
    exact hk.trans (by
      show (sideEdge (S.surfaceLevel n.1) n.2).1 = _
      rw [hp]
      rfl)
  have hsign : S.childSign s (.inl k) (.inl k') (.inr n) = S.sideSign n *
      S.surfaceSign (.inl (.inl k.1.2)) (.inl (.inl k'.1.2)) (.inr (S.changeFace w)) := by
    rw [← hbase]
    rfl
  have hpos : S.PositiveAt (.inr (S.changeFace w)) (.inl (S.label w))
      (.inl (S.label (S.region.next w))) :=
    ⟨(((w, false), true), true), rfl, rfl, rfl⟩
  have hskew : ∀ {a b d}, D.Adj a b → D.Adj b d → D.Adj d a → s b a d = -s a b d := by
    intro a b d h₁ h₂ h₃
    obtain ⟨c₁, -, c₃, -⟩ := hτ
    rw [← (c₃ a b d h₁ h₂ h₃).1, ← (c₃ b a d h₁.symm h₃.symm h₂.symm).1,
      ← (c₃ b a d h₁.symm h₃.symm h₂.symm).2]
    exact (c₁ a b d ⟨h₁, h₃.symm, .inl h₂⟩).2
  rw [hw₁, hw₂] at hcase
  rcases hcase with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · have e : S.surfaceSign (.inl (.inl k.1.2)) (.inl (.inl k'.1.2))
        (.inr (S.changeFace w)) = 1 := by
      rw [e₁, e₂, S.surfaceSign_rotate (.inr (S.changeFace w))]
      exact S.surfaceSign_of_positive hpos
    rw [hsign, e, mul_one]
    obtain ⟨⟨j, hj, hj', hs, hjS⟩, i, hi, hi', hs', hiS⟩ := hch w _ _ e₁.symm e₂.symm hD
    rcases n with ⟨a, _ | _⟩
    · exact ⟨⟨(k.1.1, j), hedge ▸ hjS⟩, S.newFaces.childAdj_inl_inl.2 ⟨rfl, hj⟩,
        S.newFaces.childAdj_inl_inl.2 ⟨hv.symm, hj'⟩, hs.trans (by simp [sideSign])⟩
    · exact ⟨⟨(k.1.1, i), hedge ▸ hiS⟩, S.newFaces.childAdj_inl_inl.2 ⟨rfl, hi⟩,
        S.newFaces.childAdj_inl_inl.2 ⟨hv.symm, hi'⟩, hs'.trans (by simp [sideSign])⟩
  · have e : S.surfaceSign (.inl (.inl k.1.2)) (.inl (.inl k'.1.2))
        (.inr (S.changeFace w)) = -1 := by
      rw [e₁, e₂, S.surfaceSign_rotate (.inr (S.changeFace w))]
      exact S.surfaceSign_of_positive_swap
        (fun e => huv (e₂.trans ((Sum.inl_injective e).symm.trans e₁.symm))) hpos
    rw [hsign, e, mul_neg_one]
    obtain ⟨⟨j, hj, hj', hs, hjS⟩, i, hi, hi', hs', hiS⟩ := hch w _ _ e₁.symm e₂.symm hD.symm
    rcases n with ⟨a, _ | _⟩
    · exact ⟨⟨(k.1.1, j), hedge ▸ hjS⟩, S.newFaces.childAdj_inl_inl.2 ⟨rfl, hj'⟩,
        S.newFaces.childAdj_inl_inl.2 ⟨hv.symm, hj⟩,
        (hskew hD.symm hj' (hj.symm)).trans (by simp [hs, sideSign])⟩
    · exact ⟨⟨(k.1.1, i), hedge ▸ hiS⟩, S.newFaces.childAdj_inl_inl.2 ⟨rfl, hi'⟩,
        S.newFaces.childAdj_inl_inl.2 ⟨hv.symm, hi⟩,
        (hskew hD.symm hi' (hi.symm)).trans (by simp [hs', sideSign])⟩

end CutRegion

end Manifold3.Pattern

end
