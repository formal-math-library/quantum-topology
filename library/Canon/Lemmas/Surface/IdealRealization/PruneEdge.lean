/-
Pushing the image of a lifted edge out of the lifted faces that it need not meet.
-/
import Canon.Lemmas.Surface.IdealRealization.StraightenEdge

/-!
# Pruning the faces met by the image of a lifted edge

Let `side' : G × F → Fin 3 → E` label the sides of the copies `(g, f)` of a family of ideal
triangles so that the copies form a tree, let the group `G` act on the glued space `X` by
translation of the copies, and let `p : X → S` be the quotient covering map of this action; this
is the universal cover of a triangulated surface `S`, glued from the lifts of the faces.  Let `Θ`
be a homeomorphism of `X` that commutes with `G`, is the identity near the missing vertices and
preserves the boundary sides, and let `ẽ` be a side of a face `a` glued to a side of a face `b`.
The image `Θ '' ẽ` meets finitely many faces, and these form a finite subtree that contains `a`
and `b`.

This file proves that `Θ '' ẽ` can be pushed into the open square formed by `a` and `b`, by a
homeomorphism of `X` that commutes with `G`, covers a homeomorphism of `S` isotopic to the
identity, is the identity near the missing vertices and fixes every point of every side that
`Θ` preserves (`Surface.IdealRealization.exists_homeomorph_prune_edge`).  The faces are removed
one at a time: a leaf of the subtree other than `a` and `b` is entered and left by `Θ '' ẽ`
through one side, and `IsQuotientCoveringMap.exists_homeomorph_push_out` pushes the image out of
the leaf in the open square of that side, without making it meet a new face.

## Main statements

* `Surface.IdealRealization.side_smul_eq`: translations respect the gluing.
* `Surface.IdealRealization.exists_homeomorph_prune_leaf`: one face fewer.
* `Surface.IdealRealization.exists_homeomorph_prune_edge`: the image of a lifted edge is pushed
  into the open square of the edge.
-/

open Set Topology

namespace Surface

namespace IdealRealization

open IdealTriangulation DiagonalExchange

variable {F E : Type*}

/-! ### Translates of faces and sides -/

section Translate

variable {G : Type*} [Group G] {side' : G × F → Fin 3 → E} [MulAction G (IdealRealization side')]

/-- Translations respect the gluing: two sides of copies with the same label are translated to
sides with the same label. -/
theorem side_smul_eq (hs : SideLeTwo side')
    (hmk : ∀ (g : G) (p : G × F) (x : idealTriangle),
      g • mk side' p x = mk side' (g * p.1, p.2) x)
    (g : G) {p q : G × F} {k l : Fin 3} (h : side' p k = side' q l) :
    side' (g * p.1, p.2) k = side' (g * q.1, q.2) l := by
  by_cases hne : (p, k) = (q, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
    rfl
  · have h1 : mk side' p (sideMidpoint k) = mk side' q (sideMidpoint l) := by
      rw [← sideSwap_sideMidpoint k l]
      exact mk_eq_mk_of_glued (sideGlued_sideSwap hne h (sideMidpoint_add_two k))
    have h2 : mk side' (g * p.1, p.2) (sideMidpoint k) ∈ sideSet side' (g * q.1, q.2) l := by
      rw [← hmk, h1, hmk]
      exact ⟨sideMidpoint l, sideMidpoint_add_two l, rfl⟩
    obtain ⟨m, hm, hm0⟩ := (mk_mem_sideSet_iff hs).1 h2
    obtain rfl : m = k := side_unique (sideMidpoint k).2 hm0 (sideMidpoint_add_two k)
    exact hm

/-- The translate of a side of a copy is the same side of the translated copy. -/
theorem smul_mem_sideSet
    (hmk : ∀ (g : G) (p : G × F) (x : idealTriangle),
      g • mk side' p x = mk side' (g * p.1, p.2) x)
    (g : G) {c : G × F} {m : Fin 3} {z : IdealRealization side'} (hz : z ∈ sideSet side' c m) :
    g • z ∈ sideSet side' (g * c.1, c.2) m := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨x, hx, (hmk g c x).symm⟩

/-- A point whose translate by `g` lies in the face `d` lies in the face which `g` translates to
`d`. -/
theorem mem_range_mk_of_smul_mem
    (hmk : ∀ (g : G) (p : G × F) (x : idealTriangle),
      g • mk side' p x = mk side' (g * p.1, p.2) x)
    {g : G} {c d : G × F} {z : IdealRealization side'} (hz : g • z ∈ range (mk side' d))
    (hcd : (g * c.1, c.2) = d) : z ∈ range (mk side' c) := by
  obtain ⟨v, hv⟩ := hz
  refine ⟨v, ?_⟩
  have h1 : g • mk side' c v = g • z := by rw [hmk, hcd, hv]
  exact (MulAction.injective g) h1

end Translate

/-! ### Images of a side under a homeomorphism that is the identity near the missing vertices -/

section Image

variable {side : F → Fin 3 → E}

/-- The image of a side under a map that is the identity where the sum of squares exceeds `r`
lies in the union of the side and the image of the truncated face. -/
theorem image_sideSet_subset {Θ : IdealRealization side → IdealRealization side} {r : ℝ}
    (hΘr : ∀ z, r < sumSq side z → Θ z = z) (a : F) (k : Fin 3) :
    Θ '' sideSet side a k ⊆
      Θ '' (range (mk side a) ∩ {z | sumSq side z ≤ r}) ∪ sideSet side a k := by
  rintro _ ⟨y, hy, rfl⟩
  by_cases hyr : sumSq side y ≤ r
  · exact Or.inl ⟨y, ⟨sideSet_subset_range_mk side a k hy, hyr⟩, rfl⟩
  · rw [hΘr y (not_le.1 hyr)]
    exact Or.inr hy

/-- The image of a side under a homeomorphism that is the identity near the missing vertices
meets finitely many faces. -/
theorem finite_setOf_image_sideSet_inter_range_mk_nonempty (hs : SideLeTwo side)
    (Θ : IdealRealization side ≃ₜ IdealRealization side) {r : ℝ} (hr : r < 1)
    (hΘr : ∀ z, r < sumSq side z → Θ z = z) (a : F) (k : Fin 3) :
    {c : F | (Θ '' sideSet side a k ∩ range (mk side c)).Nonempty}.Finite :=
  finite_setOf_inter_range_mk_nonempty hs
    ((isCompact_range_mk_inter_sumSq_le side a hr).image Θ.continuous)
    (image_sideSet_subset hΘr a k)

/-- If the image of a side under an injective map meets a side which the map preserves, the two
sides carry the same label. -/
theorem side_eq_of_mem_image_sideSet (hs : SideLeTwo side)
    {Θ : IdealRealization side → IdealRealization side} (hΘ : Function.Injective Θ)
    {a c : F} {k m : Fin 3} (hcm : Θ '' sideSet side c m = sideSet side c m)
    {z : IdealRealization side} (hz : z ∈ Θ '' sideSet side a k) (hzc : z ∈ sideSet side c m) :
    side c m = side a k := by
  obtain ⟨y, hy, rfl⟩ := hz
  rw [← hcm] at hzc
  obtain ⟨y', hy', hyy'⟩ := hzc
  obtain rfl := hΘ hyy'
  exact side_eq_of_mem_sideSet hs hy' hy

/-- A homeomorphism that fixes every point of a set preserved by `Θ` preserves the image of the
set under `Θ`. -/
theorem image_trans_eq_of_forall_eq {X : Type*} [TopologicalSpace X] {Θ Φ : X ≃ₜ X} {s : Set X}
    (hs : Θ '' s = s) (hΦ : ∀ x ∈ s, Φ x = x) : Θ.trans Φ '' s = s := by
  have h : Θ.trans Φ '' s = Φ '' (Θ '' s) := (image_image Φ Θ s).symm
  rw [h, hs]
  exact (image_congr hΦ).trans (image_id' s)

end Image

/-! ### The open square of two faces of a tree -/

section Square

variable {side : F → Fin 3 → E} {a b : F} {k l : Fin 3}

/-- A set inside two faces of a tree glued along a side that meets no side with another label
than the common side lies in the open square of the two faces. -/
theorem subset_square_of_forall_side_eq (ht : IsTreeLabelling side) (hne : (a, k) ≠ (b, l))
    (hab : side a k = side b l) {α : Set (IdealRealization side)}
    (hα : α ⊆ range (mk side a) ∪ range (mk side b))
    (hside : ∀ z ∈ α, ∀ (c : F) (m : Fin 3), z ∈ sideSet side c m → side c m = side a k) :
    α ⊆ squareChart side a k b l '' SquareChart.inner := by
  have hne' : a ≠ b := ht.ne_of_side_eq hne hab
  have e1 : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  have e2 : ∀ k : Fin 3, k + 2 + 2 = k + 1 := by decide
  have n1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
  have n2 : ∀ k : Fin 3, k + 2 ≠ k := by decide
  intro z hz
  rcases hα hz with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · refine mk_left_mem (lt_of_le_of_ne (idealTriangle_nonneg u.2 _) fun h0 => ?_)
      (lt_of_le_of_ne (idealTriangle_nonneg u.2 _) fun h0 => ?_)
    · have h := hside _ hz a (k + 1) ⟨u, by rw [e1]; exact h0.symm, rfl⟩
      exact ht.ne_of_side_eq (fun e => n1 k (Prod.mk.inj e).2) h rfl
    · have h := hside _ hz a (k + 2) ⟨u, by rw [e2]; exact h0.symm, rfl⟩
      exact ht.ne_of_side_eq (fun e => n2 k (Prod.mk.inj e).2) h rfl
  · refine mk_right_mem hne' hab (lt_of_le_of_ne (idealTriangle_nonneg u.2 _) fun h0 => ?_)
      (lt_of_le_of_ne (idealTriangle_nonneg u.2 _) fun h0 => ?_)
    · have h := hside _ hz b (l + 1) ⟨u, by rw [e1]; exact h0.symm, rfl⟩
      exact ht.ne_of_side_eq (fun e => n1 l (Prod.mk.inj e).2) (h.trans hab) rfl
    · have h := hside _ hz b (l + 2) ⟨u, by rw [e2]; exact h0.symm, rfl⟩
      exact ht.ne_of_side_eq (fun e => n2 l (Prod.mk.inj e).2) (h.trans hab) rfl

end Square

/-! ### Translates of the open square of two faces of a tree -/

section TranslateSquare

variable {G : Type*} [Group G] {side' : G × F → Fin 3 → E} [MulAction G (IdealRealization side')]
  {p q : G × F} {k l : Fin 3}

/-- A homeomorphism that commutes with the translations maps translates to translates. -/
theorem image_image_smul_comm {Θ : IdealRealization side' → IdealRealization side'}
    (hΘG : ∀ (g : G) (x : IdealRealization side'), Θ (g • x) = g • Θ x) (g : G)
    (s : Set (IdealRealization side')) : Θ '' ((g • ·) '' s) = (g • ·) '' (Θ '' s) := by
  rw [image_image, image_image]
  exact image_congr fun x _ => hΘG g x

/-- In a tree of translates, a translation other than the identity does not map a point of a
face `p` in the open square of `p` and a neighbour `q` to a point of `p` in the open square.
The open square enters through its two properties `hU` and `hUp`, so that the statement applies
to either face of the square. -/
theorem smul_notMem_range_mk_of_mem_square (ht : IsTreeLabelling side')
    (hinj : ∀ (g h : G) (f : F) (k : Fin 3), side' (g, f) k = side' (h, f) k → g = h)
    (hmk : ∀ (g : G) (p : G × F) (x : idealTriangle),
      g • mk side' p x = mk side' (g * p.1, p.2) x)
    (hne : (p, k) ≠ (q, l)) (hpq : side' p k = side' q l) {U : Set (IdealRealization side')}
    (hU : ∀ (c : G × F) (u : idealTriangle), mk side' c u ∈ U → c = p ∨ c = q)
    (hUp : ∀ u : idealTriangle, mk side' p u ∈ U →
      0 < (u : Fin 3 → ℝ) k ∧ 0 < (u : Fin 3 → ℝ) (k + 1))
    {g : G} (hg : g ≠ 1) {x : IdealRealization side'} (hx : x ∈ U)
    (hxp : x ∈ range (mk side' p)) (hgx : g • x ∈ U) : g • x ∉ range (mk side' p) := by
  obtain ⟨u, rfl⟩ := hxp
  rw [hmk] at hgx ⊢
  have hgp : (g * p.1, p.2) ≠ p := fun h => hg (mul_eq_right.1 (congrArg Prod.fst h))
  have hq : (g * p.1, p.2) = q := (hU _ _ hgx).resolve_left hgp
  intro hmem
  rcases (mk_mem_range_mk_iff ht.sideLeTwo).1 hmem with h | ⟨m, n, hmn, hside, hu⟩
  · exact hgp h
  · rw [hq] at hside
    obtain ⟨hk, hl⟩ := ht.eq_of_side_eq_of_side_eq hne hpq hside.symm
    rw [← hl] at hu
    obtain ⟨h0, h1⟩ := hUp u hx
    have key : ∀ l k : Fin 3, l + 2 ≠ k → l + 2 ≠ k + 1 → l = k := by decide
    have hlk : l = k := key l k (fun h => h0.ne' (h ▸ hu)) (fun h => h1.ne' (h ▸ hu))
    have h2 : side' (g * p.1, p.2) k = side' (p.1, p.2) k := by
      rw [hq, ← hlk]
      exact hpq.symm.trans (by rw [hlk])
    exact hg (mul_eq_right.1 (hinj _ _ _ _ h2))

/-- In a tree of translates, a translation other than the identity that maps a point of the
open square of two faces `p` and `q` into `p` maps the face `q` onto the face `p`. -/
theorem smul_mem_range_mk_of_mem_square (ht : IsTreeLabelling side')
    (hmk : ∀ (g : G) (p : G × F) (x : idealTriangle),
      g • mk side' p x = mk side' (g * p.1, p.2) x)
    (hne : (p, k) ≠ (q, l)) (hpq : side' p k = side' q l) {g : G} (hg : g ≠ 1)
    {x : IdealRealization side'} (hx : x ∈ squareChart side' p k q l '' SquareChart.inner)
    (hgx : g • x ∈ range (mk side' p)) {y : IdealRealization side'}
    (hy : y ∈ range (mk side' q)) : g • y ∈ range (mk side' p) := by
  have hs := ht.sideLeTwo
  have hpq' : p ≠ q := ht.ne_of_side_eq hne hpq
  have hgpq : side' (g * p.1, p.2) k = side' (g * q.1, q.2) l := side_smul_eq hs hmk g hpq
  have hgne : ((g * p.1, p.2), k) ≠ ((g * q.1, q.2), l) := by
    intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h1
    exact hne (Prod.ext (Prod.ext (mul_left_cancel h3) h4) h2)
  have hgp : (g * p.1, p.2) ≠ p := fun h => hg (mul_eq_right.1 (congrArg Prod.fst h))
  -- it suffices that `g` translates `q` to `p`
  suffices hq : (g * q.1, q.2) = p by
    obtain ⟨v, rfl⟩ := hy
    rw [hmk, hq]
    exact ⟨v, rfl⟩
  have key : ∀ n k : Fin 3, n + 2 ≠ k → n + 2 ≠ k + 1 → n = k := by decide
  obtain ⟨c, u, rfl⟩ := exists_rep x
  rw [hmk] at hgx
  rcases eq_or_eq_of_mk_mem hs hpq' hpq hx with hc | hc
  · rw [hc] at hx hgx
    rcases (mk_mem_range_mk_iff hs).1 hgx with h | ⟨m, n, hmn, hside, hu⟩
    · exact absurd h hgp
    · obtain ⟨h0, h1⟩ := (mk_left_mem_iff hs hpq' hpq).1 hx
      obtain rfl : m = k := key m k (fun h => h0.ne' (h ▸ hu)) (fun h => h1.ne' (h ▸ hu))
      rcases hs ((g * q.1, q.2), l) ((g * p.1, p.2), m) (p, n) hgpq.symm hside with h | h | h
      · exact absurd h.symm hgne
      · exact absurd h hmn
      · exact (Prod.mk.inj h).1
  · rw [hc] at hx hgx
    rcases (mk_mem_range_mk_iff hs).1 hgx with h | ⟨m, n, hmn, hside, hu⟩
    · exact h
    · obtain ⟨h0, h1⟩ := (mk_right_mem_iff hs hpq' hpq).1 hx
      obtain rfl : m = l := key m l (fun h => h0.ne' (h ▸ hu)) (fun h => h1.ne' (h ▸ hu))
      rcases hs ((g * p.1, p.2), k) ((g * q.1, q.2), m) (p, n) hgpq hside with h | h | h
      · exact absurd h hgne
      · exact absurd h hmn
      · exact absurd (Prod.mk.inj h).1 hgp

end TranslateSquare

/-! ### Pruning -/

section Prune

variable {G : Type*} [Group G] {side' : G × F → Fin 3 → E} [MulAction G (IdealRealization side')]
  {S : Type*} [TopologicalSpace S] {p : IdealRealization side' → S}

/-- **One face fewer.**  In the universal cover glued from the translates of the faces, let `Θ`
be a homeomorphism commuting with the translations, equal to the identity near the missing
vertices and preserving the boundary sides, and let the side `k` of `a` be glued to the side `l`
of `b`.  If the image of this side under `Θ` meets a face other than `a` and `b`, there is a
homeomorphism `Φ` commuting with the translations, covering a homeomorphism isotopic to the
identity, equal to the identity near the missing vertices and on every side preserved by `Θ`,
such that the image under `Φ` of the image of the side meets fewer faces. -/
theorem exists_homeomorph_prune_leaf [T2Space S] (hp : IsQuotientCoveringMap p G)
    (ht : IsTreeLabelling side')
    (hinj : ∀ (g h : G) (f : F) (k : Fin 3), side' (g, f) k = side' (h, f) k → g = h)
    (hmk : ∀ (g : G) (p : G × F) (x : idealTriangle),
      g • mk side' p x = mk side' (g * p.1, p.2) x)
    {a b : G × F} {k l : Fin 3} (hne : (a, k) ≠ (b, l)) (hab : side' a k = side' b l)
    (Θ : IdealRealization side' ≃ₜ IdealRealization side')
    (hΘG : ∀ (g : G) (x : IdealRealization side'), Θ (g • x) = g • Θ x)
    {r : ℝ} (hr : r < 1) (hΘr : ∀ z, r < sumSq side' z → Θ z = z)
    (hΘb : ∀ (c : G × F) (m : Fin 3), IsBoundarySide side' c m →
      Θ '' sideSet side' c m = sideSet side' c m)
    (hthird : ∃ c, (Θ '' sideSet side' a k ∩ range (mk side' c)).Nonempty ∧ c ≠ a ∧ c ≠ b) :
    ∃ (Φ : IdealRealization side' ≃ₜ IdealRealization side') (φ : S ≃ₜ S),
      (∀ (g : G) (x : IdealRealization side'), Φ (g • x) = g • Φ x) ∧
      (∀ x, φ (p x) = p (Φ x)) ∧ (Homeomorph.refl S).IsotopicB φ ∧
      (∃ r' < 1, ∀ z, r' < sumSq side' z → Φ z = z) ∧
      (∀ (c : G × F) (m : Fin 3), Θ '' sideSet side' c m = sideSet side' c m →
        ∀ x ∈ sideSet side' c m, Φ x = x) ∧
      {c | (Φ '' (Θ '' sideSet side' a k) ∩ range (mk side' c)).Nonempty} ⊂
        {c | (Θ '' sideSet side' a k ∩ range (mk side' c)).Nonempty} := by
  have hs := ht.sideLeTwo
  have := t2Space_of_sideLeTwo hs
  -- the far part of the side lies in its image
  have hfar : ∀ z ∈ sideSet side' a k, r < sumSq side' z → z ∈ Θ '' sideSet side' a k :=
    fun z hz hzr => ⟨z, hz, hΘr z hzr⟩
  -- a side with the label of the given side belongs to `a` or `b`
  have hlab : ∀ (d : G × F) (n : Fin 3), side' d n = side' a k → d = a ∨ d = b := by
    intro d n hn
    rcases hs (d, n) (a, k) (b, l) hn hab with h | h | h
    · exact Or.inl (Prod.mk.inj h).1
    · exact absurd h hne
    · exact Or.inr (Prod.mk.inj h).1
  -- the faces other than `a` and `b` do not meet the side
  have hF1 : ∀ d : G × F, d ≠ a → d ≠ b → ∀ z ∈ sideSet side' a k, z ∉ range (mk side' d) := by
    intro d hda hdb z hz hzd
    obtain ⟨n, hn⟩ := exists_side_eq_of_mem_sideSet hs hz hzd
    rcases hlab d n hn with h | h
    · exact hda h
    · exact hdb h
  have hfin := finite_setOf_image_sideSet_inter_range_mk_nonempty hs Θ hr hΘr a k
  -- the leaf
  obtain ⟨Δ, hΔ𝒯, hΔa, hΔb, k₀, hleaf⟩ := ht.exists_leaf hfin hne hab hthird
  -- the part of the image in the leaf is compact
  have hK₀ : IsCompact (Θ '' (range (mk side' a) ∩ {z | sumSq side' z ≤ r})) :=
    (isCompact_range_mk_inter_sumSq_le side' a hr).image Θ.continuous
  have hαc : IsClosed (Θ '' sideSet side' a k) := Θ.isClosed_image.2 (isClosed_sideSet hs a k)
  have hK : IsCompact (Θ '' sideSet side' a k ∩ range (mk side' Δ)) := by
    refine hK₀.of_isClosed_subset (hαc.inter (isClosed_range_mk hs Δ)) ?_
    rintro z ⟨hzα, hzΔ⟩
    rcases image_sideSet_subset hΘr a k hzα with h | h
    · exact h
    · exact absurd hzΔ (hF1 Δ hΔa hΔb z h)
  -- the sides of the leaf met by the image
  have hF3 : ∀ (m : Fin 3), ∀ z ∈ Θ '' sideSet side' a k, z ∈ sideSet side' Δ m →
      m = k₀ ∧ ∃ (d : G × F) (n : Fin 3), (Δ, m) ≠ (d, n) ∧ side' Δ m = side' d n := by
    intro m z hzα hzm
    have hnb : ¬ IsBoundarySide side' Δ m := by
      intro hb
      rcases hlab Δ m (side_eq_of_mem_image_sideSet hs Θ.injective (hΘb Δ m hb) hzα hzm)
        with h | h
      · exact hΔa h
      · exact hΔb h
    unfold IsBoundarySide at hnb
    push Not at hnb
    obtain ⟨⟨d, n⟩, hdn, hdn'⟩ := hnb
    have hdn : side' d n = side' Δ m := hdn
    have hdne : (Δ, m) ≠ (d, n) := fun h => hdn' h.symm
    refine ⟨hleaf m d n hdne hdn.symm ⟨z, hzα, ?_⟩, d, n, hdne, hdn.symm⟩
    rw [sideSet_eq_of_side_eq hs hdn.symm] at hzm
    exact sideSet_subset_range_mk side' d n hzm
  -- the image leaves the leaf through the side `k₀`
  obtain ⟨z₀, hz₀⟩ : (Θ '' sideSet side' a k ∩ range (mk side' Δ)).Nonempty := hΔ𝒯
  obtain ⟨y₀, hy₀, hy₀r⟩ := exists_mem_sideSet_sumSq_gt side' a k hr
  have hαpre : IsPreconnected (Θ '' sideSet side' a k) :=
    (isPreconnected_sideSet side' a k).image Θ Θ.continuous.continuousOn
  obtain ⟨C, hCK, -, -, w, hwC, hwO⟩ :=
    hαpre.exists_isPreconnected_subset_of_isCompact hK inter_subset_left (isOpen_faceNhd hs Δ)
      (fun x hx => ⟨hx.1, faceNhd_subset_range_mk side' Δ hx.2⟩)
      (fun h => hF1 Δ hΔa hΔb y₀ hy₀ (h (hfar y₀ hy₀ hy₀r)).2) hz₀
  have hwα : w ∈ Θ '' sideSet side' a k := (hCK hwC).1
  obtain ⟨m₀, hwm₀⟩ := exists_mem_sideSet_of_notMem_faceNhd (hCK hwC).2 hwO
  obtain ⟨hm₀, Δ₂, l₁, hΔne, hΔab⟩ := hF3 m₀ w hwα hwm₀
  rw [hm₀] at hwm₀ hΔne hΔab
  have hΔne' : Δ ≠ Δ₂ := ht.ne_of_side_eq hΔne hΔab
  have hΔ₂𝒯 : (Θ '' sideSet side' a k ∩ range (mk side' Δ₂)).Nonempty := by
    refine ⟨w, hwα, sideSet_subset_range_mk side' Δ₂ l₁ ?_⟩
    rw [← sideSet_eq_of_side_eq hs hΔab]
    exact hwm₀
  -- the part of the image in the leaf lies in the open square of the side `k₀`
  have e1 : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  have e2 : ∀ k : Fin 3, k + 2 + 2 = k + 1 := by decide
  have n1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
  have n2 : ∀ k : Fin 3, k + 2 ≠ k := by decide
  have hKU : Θ '' sideSet side' a k ∩ range (mk side' Δ) ⊆
      squareChart side' Δ k₀ Δ₂ l₁ '' SquareChart.inner := by
    rintro _ ⟨hzα, u, rfl⟩
    refine mk_left_mem (lt_of_le_of_ne (idealTriangle_nonneg u.2 _) fun h0 => ?_)
      (lt_of_le_of_ne (idealTriangle_nonneg u.2 _) fun h0 => ?_)
    · exact n1 k₀ (hF3 (k₀ + 1) _ hzα ⟨u, by rw [e1]; exact h0.symm, rfl⟩).1
    · exact n2 k₀ (hF3 (k₀ + 2) _ hzα ⟨u, by rw [e2]; exact h0.symm, rfl⟩).1
  have hUfaces : ∀ (c : G × F) (u : idealTriangle),
      mk side' c u ∈ squareChart side' Δ k₀ Δ₂ l₁ '' SquareChart.inner → c = Δ ∨ c = Δ₂ :=
    fun c u h => eq_or_eq_of_mk_mem hs hΔne' hΔab h
  -- the translates of the image
  have hαG : ∀ g : G, g ≠ 1 →
      Disjoint ((g • ·) '' (Θ '' sideSet side' a k)) (Θ '' sideSet side' a k) := by
    intro g hg
    rw [disjoint_left]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ⟨y', hy', hyy'⟩
    have hyy'' : Θ y' = Θ (g • y) := by rw [hΘG]; exact hyy'
    rw [Θ.injective hyy''] at hy'
    have h1 := side_eq_of_mem_sideSet hs (smul_mem_sideSet hmk g hy) hy'
    exact hg (mul_eq_right.1 (hinj _ _ _ _ h1))
  have hαlf : LocallyFinite fun g : G => (g • ·) '' (Θ '' sideSet side' a k) :=
    locallyFinite_smul_image_sideSet hp hmk hs (ht.ne_of_side_eq hne hab) hab Θ hr hΘr
  have hnc : ¬ IsCompact (Θ '' sideSet side' a k) := not_isCompact_of_sideSet_subset hr hfar
  -- the push out of the leaf
  obtain ⟨Φ, φ, C₀, hΦG, hφ, hiso, hC₀, hC₀U, hΦfix, hΦα, hΦdesc⟩ :=
    hp.exists_homeomorph_push_out
      (isOpen_image_squareChart hs hΔne' hΔab SquareChart.isOpen_inner subset_rfl)
      (stripChart hs hΔne' hΔab)
      (im_stripChart_nonneg_iff hs hΔne' hΔab) (im_stripChart_nonpos_iff hs hΔne' hΔab)
      (fun g hg x hx hxΔ hgx => smul_notMem_range_mk_of_mem_square ht hinj hmk hΔne hΔab
        hUfaces (fun u h => (mk_left_mem_iff hs hΔne' hΔab).1 h) hg hx hxΔ hgx)
      (fun g hg x hx hxΔ hgx => smul_notMem_range_mk_of_mem_square ht hinj hmk (Ne.symm hΔne)
        hΔab.symm (fun c u h => (hUfaces c u h).symm)
        (fun u h => (mk_right_mem_iff hs hΔne' hΔab).1 h) hg hx hxΔ hgx)
      (fun g hg x hx hgx y hy => smul_mem_range_mk_of_mem_square ht hmk hΔne hΔab hg hx hgx hy)
      hαpre hαc hαG hαlf (fun _ _ => hnc) hK hKU
  refine ⟨Φ, φ, hΦG, hφ, hiso, exists_forall_lt_sumSq_imp_eq hmk hC₀ hΦfix, ?_, ?_, ?_⟩
  · -- the sides preserved by `Θ` do not meet the translates of the square
    intro c m hcm x hx
    refine hΦfix x fun g hg => ?_
    have h1 : g • x ∈ sideSet side' (g * c.1, c.2) m := smul_mem_sideSet hmk g hx
    have h2 : side' (g * c.1, c.2) m = side' Δ k₀ :=
      side_eq_of_mem_sideSet hs h1 (mem_sideSet_of_mem_image_inner hs hΔne' hΔab (hC₀U hg) h1)
    have h3 : Θ '' sideSet side' (g * c.1, c.2) m = sideSet side' (g * c.1, c.2) m := by
      rw [← image_smul_sideSet hmk g c m, image_image_smul_comm hΘG, hcm]
    have h4 : side' (g * c.1, c.2) m = side' a k :=
      side_eq_of_mem_image_sideSet hs Θ.injective h3 hwα
        (by rw [sideSet_eq_of_side_eq hs h2]; exact hwm₀)
    rcases hlab Δ k₀ (h2.symm.trans h4) with h | h
    · exact hΔa h
    · exact hΔb h
  · -- no new face is met
    rintro c ⟨_, ⟨x, hx, rfl⟩, hzc⟩
    rcases hΦdesc x hx with hfix | ⟨g, hgx, hgΦ, hcase⟩
    · rw [hfix] at hzc
      exact ⟨x, hx, hzc⟩
    · obtain ⟨v, hv⟩ := hzc
      have hgc : (g * c.1, c.2) = Δ ∨ (g * c.1, c.2) = Δ₂ := by
        rw [← hv, hmk] at hgΦ
        exact hUfaces _ _ hgΦ
      have hgΦc : g • Φ x ∈ range (mk side' (g * c.1, c.2)) := ⟨v, by rw [← hmk, hv]⟩
      rcases hcase with ⟨hg1, hnot⟩ | ⟨x', hx', -, hx'Δ, hx'Δ₂⟩ | ⟨hxΔ, hΦΔ⟩
      · rcases hgc with h | h
        · rw [h] at hgΦc
          exact absurd hgΦc hnot
        · have hc : c = Δ₂ := by rw [← h, hg1, one_mul]
          rw [hc]
          exact hΔ₂𝒯
      · rcases hgc with h | h
        · exact ⟨x', hx', mem_range_mk_of_smul_mem hmk hx'Δ h⟩
        · exact ⟨x', hx', mem_range_mk_of_smul_mem hmk hx'Δ₂ h⟩
      · rcases hgc with h | h
        · rw [h] at hgΦc
          exact absurd hgΦc hΦΔ
        · obtain ⟨d, u, hu⟩ := exists_rep (g • x)
          have hd : d = Δ₂ := by
            rw [← hu] at hgx hxΔ
            exact (hUfaces d u hgx).resolve_left fun hd => hxΔ ⟨u, by rw [hd]⟩
          exact ⟨x, hx, mem_range_mk_of_smul_mem hmk (by rw [← hu, hd]; exact ⟨u, rfl⟩) h⟩
  · -- the leaf is no longer met
    intro h
    obtain ⟨_, ⟨x, hx, rfl⟩, hzΔ⟩ := h ⟨z₀, hz₀⟩
    exact hΦα x hx hzΔ

/-- **The image of a lifted edge is pushed into the open square of the edge.**  In the universal
cover glued from the translates of the faces, let `Θ` be a homeomorphism commuting with the
translations, equal to the identity near the missing vertices and preserving the boundary sides,
and let the side `k` of `a` be glued to the side `l` of `b`.  Then there is a homeomorphism `Ψ`
commuting with the translations, covering a homeomorphism isotopic to the identity, equal to
the identity near the missing vertices and on every side preserved by `Θ`, that maps the image
under `Θ` of the side into the open square formed by `a` and `b`. -/
theorem exists_homeomorph_prune_edge [T2Space S] (hp : IsQuotientCoveringMap p G)
    (ht : IsTreeLabelling side')
    (hinj : ∀ (g h : G) (f : F) (k : Fin 3), side' (g, f) k = side' (h, f) k → g = h)
    (hmk : ∀ (g : G) (p : G × F) (x : idealTriangle),
      g • mk side' p x = mk side' (g * p.1, p.2) x)
    {a b : G × F} {k l : Fin 3} (hne : (a, k) ≠ (b, l)) (hab : side' a k = side' b l)
    (Θ : IdealRealization side' ≃ₜ IdealRealization side')
    (hΘG : ∀ (g : G) (x : IdealRealization side'), Θ (g • x) = g • Θ x)
    (hΘr : ∃ r < 1, ∀ z, r < sumSq side' z → Θ z = z)
    (hΘb : ∀ (c : G × F) (m : Fin 3), IsBoundarySide side' c m →
      Θ '' sideSet side' c m = sideSet side' c m) :
    ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S),
      (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
      (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
      (∃ r' < 1, ∀ z, r' < sumSq side' z → Ψ z = z) ∧
      (∀ (c : G × F) (m : Fin 3), Θ '' sideSet side' c m = sideSet side' c m →
        ∀ x ∈ sideSet side' c m, Ψ x = x) ∧
      Ψ '' (Θ '' sideSet side' a k) ⊆ squareChart side' a k b l '' SquareChart.inner := by
  have hs := ht.sideLeTwo
  -- induction on the number of faces met by the image
  have main : ∀ (n : ℕ) (Θ : IdealRealization side' ≃ₜ IdealRealization side'),
      (∀ (g : G) (x : IdealRealization side'), Θ (g • x) = g • Θ x) →
      (∃ r < 1, ∀ z, r < sumSq side' z → Θ z = z) →
      (∀ (c : G × F) (m : Fin 3), IsBoundarySide side' c m →
        Θ '' sideSet side' c m = sideSet side' c m) →
      {c | (Θ '' sideSet side' a k ∩ range (mk side' c)).Nonempty}.ncard = n →
      ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S),
        (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
        (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
        (∃ r' < 1, ∀ z, r' < sumSq side' z → Ψ z = z) ∧
        (∀ (c : G × F) (m : Fin 3), Θ '' sideSet side' c m = sideSet side' c m →
          ∀ x ∈ sideSet side' c m, Ψ x = x) ∧
        Ψ '' (Θ '' sideSet side' a k) ⊆ squareChart side' a k b l '' SquareChart.inner := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro Θ hΘG hΘr hΘb hn
      by_cases hthird : ∃ c, (Θ '' sideSet side' a k ∩ range (mk side' c)).Nonempty ∧
          c ≠ a ∧ c ≠ b
      · -- a face other than `a` and `b` is met: remove a leaf and go on
        obtain ⟨r, hr, hΘr'⟩ := hΘr
        obtain ⟨Φ, φ, hΦG, hφ, hiso, ⟨r₁, hr₁, hΦr⟩, hΦfix, hlt⟩ :=
          exists_homeomorph_prune_leaf hp ht hinj hmk hne hab Θ hΘG hr hΘr' hΘb hthird
        have hfin := finite_setOf_image_sideSet_inter_range_mk_nonempty hs Θ hr hΘr' a k
        have himg : ∀ s : Set (IdealRealization side'), Θ.trans Φ '' s = Φ '' (Θ '' s) :=
          fun s => (image_image Φ Θ s).symm
        have hcard : {c | (Θ.trans Φ '' sideSet side' a k ∩ range (mk side' c)).Nonempty}.ncard
            < n := by
          rw [himg, ← hn]
          exact ncard_lt_ncard hlt hfin
        obtain ⟨Ψ, ψ, hΨG, hψ, hiso', ⟨r₂, hr₂, hΨr⟩, hΨfix, hΨU⟩ := ih _ hcard (Θ.trans Φ)
          (fun g x => by
            show Φ (Θ (g • x)) = g • Φ (Θ x)
            rw [hΘG, hΦG])
          ⟨max r r₁, max_lt hr hr₁, fun z hz => by
            show Φ (Θ z) = z
            rw [hΘr' z ((le_max_left _ _).trans_lt hz), hΦr z ((le_max_right _ _).trans_lt hz)]⟩
          (fun c m hb => image_trans_eq_of_forall_eq (hΘb c m hb) (hΦfix c m (hΘb c m hb)))
          rfl
        refine ⟨Φ.trans Ψ, φ.trans ψ, fun g x => ?_, fun x => ?_, hiso.trans_homeomorph hiso',
          ⟨max r₁ r₂, max_lt hr₁ hr₂, fun z hz => ?_⟩, fun c m hcm x hx => ?_, ?_⟩
        · show Ψ (Φ (g • x)) = g • Ψ (Φ x)
          rw [hΦG, hΨG]
        · show ψ (φ (p x)) = p (Ψ (Φ x))
          rw [hφ, hψ]
        · show Ψ (Φ z) = z
          rw [hΦr z ((le_max_left _ _).trans_lt hz), hΨr z ((le_max_right _ _).trans_lt hz)]
        · show Ψ (Φ x) = x
          rw [hΦfix c m hcm x hx]
          exact hΨfix c m (image_trans_eq_of_forall_eq hcm (hΦfix c m hcm)) x hx
        · have h : Φ.trans Ψ '' (Θ '' sideSet side' a k) =
              Ψ '' (Θ.trans Φ '' sideSet side' a k) := by
            rw [himg]
            exact (image_image Ψ Φ _).symm
          rw [h]
          exact hΨU
      · -- only `a` and `b` are met: the image lies in the open square
        push Not at hthird
        refine ⟨Homeomorph.refl _, Homeomorph.refl _, fun _ _ => rfl, fun _ => rfl,
          Homeomorph.IsotopicB.refl _, ⟨0, zero_lt_one, fun _ _ => rfl⟩, fun _ _ _ _ _ => rfl, ?_⟩
        have hid : (Homeomorph.refl (IdealRealization side')) '' (Θ '' sideSet side' a k) =
            Θ '' sideSet side' a k := image_id _
        rw [hid]
        have hmem : ∀ c : G × F, (Θ '' sideSet side' a k ∩ range (mk side' c)).Nonempty →
            c = a ∨ c = b := by
          intro c hc
          by_cases hca : c = a
          · exact Or.inl hca
          · exact Or.inr (hthird c hc hca)
        refine subset_square_of_forall_side_eq ht hne hab (fun z hz => ?_) fun z hz c m hzc => ?_
        · obtain ⟨c, u, rfl⟩ := exists_rep z
          rcases hmem c ⟨_, hz, ⟨u, rfl⟩⟩ with h | h
          · exact Or.inl ⟨u, by rw [h]⟩
          · exact Or.inr ⟨u, by rw [h]⟩
        · by_cases hb : IsBoundarySide side' c m
          · exact side_eq_of_mem_image_sideSet hs Θ.injective (hΘb c m hb) hz hzc
          · unfold IsBoundarySide at hb
            push Not at hb
            obtain ⟨⟨d, n⟩, hdn, hdn'⟩ := hb
            have hdn : side' d n = side' c m := hdn
            have hcd : (c, m) ≠ (d, n) := fun h => hdn' h.symm
            have hcd' : c ≠ d := ht.ne_of_side_eq hcd hdn.symm
            have hc := hmem c ⟨z, hz, sideSet_subset_range_mk side' c m hzc⟩
            have hd := hmem d ⟨z, hz, sideSet_subset_range_mk side' d n
              (by rw [sideSet_eq_of_side_eq hs hdn]; exact hzc)⟩
            rcases hc with hc | hc <;> rcases hd with hd | hd
            · exact absurd (hc.trans hd.symm) hcd'
            · rw [hc, hd] at hdn
              obtain ⟨h1, -⟩ := ht.eq_of_side_eq_of_side_eq hne hab hdn.symm
              rw [hc, h1]
            · rw [hc, hd] at hdn
              obtain ⟨-, h2⟩ := ht.eq_of_side_eq_of_side_eq hne hab hdn
              rw [hc, ← h2]
              exact hab.symm
            · exact absurd (hc.trans hd.symm) hcd'
  exact main _ Θ hΘG hΘr hΘb rfl

end Prune

end IdealRealization

end Surface
