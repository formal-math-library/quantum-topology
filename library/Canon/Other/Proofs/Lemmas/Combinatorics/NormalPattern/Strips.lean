import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Surface

/-!
# Gaps and strips of a reduced pattern

In a triangle of a reduced pattern the arcs with given ends form a block of parallel arcs. A gap is
a pair of neighbouring points of an edge; two parallel arcs at the two sides of a gap bound a strip,
which leads to the gap at their other ends. A chain whose total on every block is zero is carried by
the strips: it is the sum of the two sides of the strips of its partial sums.

## Main definitions

* `Canon.TetraComplex.Pattern.gaps`: pairs of neighbours, the lower first.
* `Canon.TetraComplex.Pattern.IsStrip`, `Canon.TetraComplex.Pattern.mate`: strips and their other
  ends.
* `Canon.TetraComplex.Pattern.stripFlow`: the partial sums of a chain along the blocks.
* `Canon.TetraComplex.Pattern.sides`: the chain of the two sides of weighted strips.
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- Between points of different sides the order along a rim depends on the sides alone. -/
theorem before_congr {F : Finset V} (hF : F.card = 3) {x x₁ z z₁ : Finset V × ℤ} (hx : x.1 ⊆ F)
    (hx2 : x.1.card = 2) (hz : z.1 ⊆ F) (hz2 : z.1.card = 2) (hxz : x.1 ≠ z.1) (h₁ : x.1 = x₁.1)
    (h₂ : z.1 = z₁.1) : before F x z = before F x₁ z₁ := by
  have e : ∀ {u w : Finset V × ℤ}, u.1 = w.1 →
      (ofLex (rimKey F u)).1 = (ofLex (rimKey F w)).1 := fun h => by
    simp only [rimKey, h]
    split_ifs <;> rfl
  have hne : (ofLex (rimKey F x)).1 ≠ (ofLex (rimKey F z)).1 := fun h =>
    hxz (eq_of_rimKey_fst_eq hF hx hx2 hz hz2 h)
  have key : rimKey F x < rimKey F z ↔ rimKey F x₁ < rimKey F z₁ := by
    rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff, ← e h₁, ← e h₂]
    simp [hne]
  simp only [before, key]

/-- Along one side the rim runs up, unless the side descends. -/
theorem before_same_edge {F : Finset V} (hF : F.card = 3) {e : Finset V} (he : e ⊆ F)
    (he2 : e.card = 2) {i j : ℤ} (hij : i ≠ j) :
    before F (e, i) (e, j) = (if i < j then 1 else 0) + descent F e := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (show (F \ e).card = 1 by
    rw [Finset.card_sdiff_of_subset he, hF, he2])
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 he2
  have hr' : r ∈ F \ {p, q} := by simp [hr]
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
  obtain ⟨hrF, hrp, hrq⟩ := hr'
  have only : ∀ a ∈ F, a ∉ ({p, q} : Finset V) → a = r := fun a ha ha' => by
    simpa [hr] using Finset.mem_sdiff.2 ⟨ha, ha'⟩
  have hpF : p ∈ F := he (by simp)
  have hqF : q ∈ F := he (by simp)
  have mem : ∀ b ∈ F, b = r ∨ b = p ∨ b = q := fun b hb => by
    by_cases h : b ∈ ({p, q} : Finset V)
    · exact Or.inr (by simpa using h)
    · exact Or.inl (only b hb h)
  have hA : (∀ a ∈ F, a ∉ ({p, q} : Finset V) → ∀ b ∈ F, b ≤ a) ↔ p < r ∧ q < r := by
    refine ⟨fun h => ⟨(h r hrF (by simp [hrp, hrq]) p hpF).lt_of_ne (Ne.symm hrp),
      (h r hrF (by simp [hrp, hrq]) q hqF).lt_of_ne (Ne.symm hrq)⟩, fun h a ha ha' b hb => ?_⟩
    rw [only a ha ha']
    rcases mem b hb with rfl | rfl | rfl
    exacts [le_rfl, h.1.le, h.2.le]
  have hB : (∀ a ∈ F, a ∉ ({p, q} : Finset V) → ∀ b ∈ F, a ≤ b) ↔ r < p ∧ r < q := by
    refine ⟨fun h => ⟨(h r hrF (by simp [hrp, hrq]) p hpF).lt_of_ne hrp,
      (h r hrF (by simp [hrp, hrq]) q hqF).lt_of_ne hrq⟩, fun h a ha ha' b hb => ?_⟩
    rw [only a ha ha']
    rcases mem b hb with rfl | rfl | rfl
    exacts [le_rfl, h.1.le, h.2.le]
  simp only [before, rimKey, hA, hB, descent, hr, Finset.sum_singleton, Finset.sum_pair hpq]
  rcases (Ne.symm hrp).lt_or_gt with h₁ | h₁ <;> rcases (Ne.symm hrq).lt_or_gt with h₂ | h₂ <;>
    rcases hij.lt_or_gt with h | h <;>
    simp [h₁, h₂, h, h₁.not_gt, h₂.not_gt, h.not_gt, Prod.Lex.lt_iff,
      (show (1 : ZMod 2) + 1 = 0 from rfl)]

namespace Pattern

variable {P : K.Pattern} {F : Finset V}

/-- An arc of a reduced pattern joins different edges. -/
theorem IsReduced.partner_fst_ne (hR : P.IsReduced) {x : Finset V × ℤ} (hi : P.IsIncidence F x) :
    (P.partner F x).1 ≠ x.1 := by
  intro he
  obtain ⟨s, hs⟩ := tetsAt_nonempty hi.1
  obtain ⟨hs, hFs⟩ := Finset.mem_filter.1 hs
  have hxs : x ∈ P.ptsIn s := Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFs⟩
  have hclosed := isClosedIn_curve hs (⟨x, hxs⟩ : P.ptsIn s)
  have hy := hclosed.partner_mem x (mem_curve.2 ⟨hxs, Equiv.Perm.SameCycle.refl _ _⟩) F
    (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) hFs
  obtain ⟨hy', hxy⟩ := mem_curve.1 hy
  exact hi.partner_ne (congrArg Subtype.val (hR s hs ⟨x, hxs⟩ ⟨_, hy'⟩ hxy he.symm)).symm

/-- Two parallel arcs meet the rim in opposite senses at their two ends. -/
theorem before_partner (hR : P.IsReduced) {x y : Finset V × ℤ} (hx : P.IsIncidence F x)
    (hy : P.IsIncidence F y) (hne : x ≠ y) (he : x.1 = y.1)
    (hp : (P.partner F x).1 = (P.partner F y).1) :
    before F x y + before F (P.partner F x) (P.partner F y) = 1 := by
  have hF := card_of_mem_triangles hx.1
  have hnx := hR.partner_fst_ne hx
  have hny : y ≠ P.partner F x := fun e => hnx (by rw [← e, he])
  have hc := P.noncrossing F hx.1 x hx.2.1 hx.2.2 y hy.2.1 hy.2.2 hne.symm hny
  have e₁ : before F x (P.partner F y) = before F x (P.partner F x) :=
    before_congr hF hx.2.2 (P.card_fst hx.2.1) hy.partner.2.2 (P.card_fst hy.partner.2.1)
      (by rw [← hp]; exact hnx.symm) rfl hp.symm
  have e₂ : before F (P.partner F x) y = before F (P.partner F x) x :=
    before_congr hF hx.partner.2.2 (P.card_fst hx.partner.2.1) hy.2.2 (P.card_fst hy.2.1)
      (by rw [← he]; exact hnx) rfl he.symm
  have e₃ := before_add_before hF hx.2.2 (P.card_fst hx.2.1) hx.partner.2.2
    (P.card_fst hx.partner.2.1) hx.partner_ne.symm
  rw [e₁, e₂] at hc
  have solve : ∀ a b c d : ZMod 2, a + b + c + d = 0 → c + b = 1 → a + d = 1 := by decide
  exact solve _ _ _ _ hc e₃

/-- Along the block of arcs to one edge the other ends go up exactly when one of the two sides
descends. -/
theorem partner_lt_iff (hR : P.IsReduced) {x y : Finset V × ℤ} (hx : P.IsIncidence F x)
    (hy : P.IsIncidence F y) (he : x.1 = y.1) (hp : (P.partner F x).1 = (P.partner F y).1)
    (hlt : x.2 < y.2) :
    (P.partner F x).2 < (P.partner F y).2 ↔
      descent F x.1 + descent F (P.partner F x).1 = 1 := by
  have hF := card_of_mem_triangles hx.1
  have hne : x ≠ y := fun e => hlt.ne (e ▸ rfl)
  have h := before_partner hR hx hy hne he hp
  have hb₁ := before_same_edge hF hx.2.2 (P.card_fst hx.2.1) hlt.ne
  have hne' : (P.partner F x).2 ≠ (P.partner F y).2 := fun e =>
    hne (hx.partner_inj hy (Prod.ext hp e))
  have hb₂ := before_same_edge hF hx.partner.2.2 (P.card_fst hx.partner.2.1) hne'
  rw [show y = (x.1, y.2) from Prod.ext he.symm rfl, ← show y = (x.1, y.2) from
    Prod.ext he.symm rfl] at h
  have ey : (x.1, y.2) = y := Prod.ext he rfl
  have ep : ((P.partner F x).1, (P.partner F y).2) = P.partner F y := Prod.ext hp rfl
  simp only [Prod.mk.eta, ey, ep, if_pos hlt] at hb₁ hb₂
  rw [hb₁, hb₂] at h
  split_ifs at h with hlt'
  · exact ⟨fun _ => (by decide : ∀ a b : ZMod 2, 1 + a + (1 + b) = 1 → a + b = 1) _ _ h,
      fun _ => hlt'⟩
  · refine ⟨fun h' => absurd h' hlt', fun h' => absurd h ?_⟩
    revert h'
    generalize descent F x.1 = a, descent F (P.partner F x).1 = b
    revert a b
    decide

/-- The arcs to one edge form a block: a point between two points of a block belongs to it. -/
theorem partner_fst_eq_of_between (hR : P.IsReduced) {x y w : Finset V × ℤ}
    (hx : P.IsIncidence F x) (hy : P.IsIncidence F y) (hw : P.IsIncidence F w) (hxy : x.1 = y.1)
    (hwy : w.1 = y.1) (h₁ : x.2 < y.2) (h₂ : y.2 < w.2)
    (hp : (P.partner F x).1 = (P.partner F w).1) : (P.partner F y).1 = (P.partner F x).1 := by
  by_contra hne
  have hF := card_of_mem_triangles hx.1
  have c₂ : ∀ {z}, z ∈ P.pts → z.1.card = 2 := fun hz => P.card_fst hz
  have hnx := hR.partner_fst_ne hx
  have hny := hR.partner_fst_ne hy
  have hc₁ := P.noncrossing F hx.1 x hx.2.1 hx.2.2 y hy.2.1 hy.2.2
    (fun e => h₁.ne (e ▸ rfl)) (fun e => hnx (by rw [← e, hxy]))
  have hc₂ := P.noncrossing F hw.1 w hw.2.1 hw.2.2 y hy.2.1 hy.2.2
    (fun e => h₂.ne (e ▸ rfl)) (fun e => hR.partner_fst_ne hw (by rw [← e, hwy]))
  have e₁ : before F (P.partner F x) y = before F (P.partner F w) y :=
    before_congr hF hx.partner.2.2 (c₂ hx.partner.2.1) hy.2.2 (c₂ hy.2.1) (hxy ▸ hnx) hp rfl
  have e₂ : before F x (P.partner F y) = before F w (P.partner F y) :=
    before_congr hF hx.2.2 (c₂ hx.2.1) hy.partner.2.2 (c₂ hy.partner.2.1)
      (hxy ▸ hny.symm) (hxy.trans hwy.symm) rfl
  have e₃ : before F (P.partner F x) (P.partner F y) = before F (P.partner F w) (P.partner F y) :=
    before_congr hF hx.partner.2.2 (c₂ hx.partner.2.1) hy.partner.2.2 (c₂ hy.partner.2.1)
      (Ne.symm hne) hp rfl
  have b₁ := before_same_edge hF hy.2.2 (c₂ hy.2.1) h₁.ne
  have b₂ := before_same_edge hF hy.2.2 (c₂ hy.2.1) h₂.ne'
  rw [show (y.1, x.2) = x from Prod.ext hxy.symm rfl, show (y.1, y.2) = y from rfl,
    if_pos h₁] at b₁
  rw [show (y.1, w.2) = w from Prod.ext hwy.symm rfl, show (y.1, y.2) = y from rfl,
    if_neg h₂.not_gt] at b₂
  rw [e₁, e₂, e₃, b₁] at hc₁
  rw [b₂] at hc₂
  have solve : ∀ d p q r : ZMod 2, 1 + d + p + q + r = 0 → 0 + d + p + q + r = 0 → False := by
    decide
  exact solve _ _ _ _ hc₁ hc₂

/-- The gaps: pairs of neighbours on an edge, the lower first. -/
def gaps (P : K.Pattern) : Finset ((Finset V × ℤ) × (Finset V × ℤ)) :=
  {g ∈ P.pts ×ˢ P.pts | g.1.1 = g.2.1 ∧ g.1.2 < g.2.2 ∧
    ∀ z ∈ P.pts, z.1 = g.1.1 → z.2 ≤ g.1.2 ∨ g.2.2 ≤ z.2}

/-- A strip: the two arcs of a triangle at the sides of a gap end on one edge. -/
def IsStrip (P : K.Pattern) (F : Finset V) (g : (Finset V × ℤ) × (Finset V × ℤ)) : Prop :=
  g ∈ P.gaps ∧ P.IsIncidence F g.1 ∧ (P.partner F g.1).1 = (P.partner F g.2).1

/-- The gap at the other end of a strip. -/
def mate (P : K.Pattern) (F : Finset V) (g : (Finset V × ℤ) × (Finset V × ℤ)) :
    (Finset V × ℤ) × (Finset V × ℤ) :=
  if (P.partner F g.1).2 < (P.partner F g.2).2 then (P.partner F g.1, P.partner F g.2)
  else (P.partner F g.2, P.partner F g.1)

variable {g : (Finset V × ℤ) × (Finset V × ℤ)}

/-- The facts that make a pair a gap. -/
theorem gap_spec (h : g ∈ P.gaps) : g.1 ∈ P.pts ∧ g.2 ∈ P.pts ∧ g.1.1 = g.2.1 ∧ g.1.2 < g.2.2 ∧
    ∀ z ∈ P.pts, z.1 = g.1.1 → z.2 ≤ g.1.2 ∨ g.2.2 ≤ z.2 := by
  simp only [gaps, Finset.mem_filter, Finset.mem_product] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The two sides of a gap are neighbours. -/
theorem isAdjacent_gap (h : g ∈ P.gaps) : P.IsAdjacent g.1 g.2 := by
  obtain ⟨h₁, h₂, he, hlt, hout⟩ := gap_spec h
  refine ⟨h₁, h₂, he, fun e => hlt.ne (e ▸ rfl), fun z hz hze hza hzb => ?_⟩
  have ha : z.2 ≠ g.1.2 := fun e => hza (Prod.ext hze e)
  have hb : z.2 ≠ g.2.2 := fun e => hzb (Prod.ext (hze.trans he) e)
  rcases hout z hz hze with h | h <;> omega

/-- An incidence at one side of a gap is one at the other. -/
theorem IsStrip.incidence_snd (h : P.IsStrip F g) : P.IsIncidence F g.2 :=
  ⟨h.2.1.1, (gap_spec h.1).2.1, (gap_spec h.1).2.2.1 ▸ h.2.1.2.2⟩

/-- The other end of a strip is a gap, from which the strip leads back. -/
theorem IsStrip.mate_spec (hR : P.IsReduced) (h : P.IsStrip F g) :
    P.IsStrip F (P.mate F g) ∧ P.mate F (P.mate F g) = g := by
  obtain ⟨h₁, h₂, he, hlt, hout⟩ := gap_spec h.1
  have hi₁ := h.2.1
  have hi₂ := h.incidence_snd
  have hp := h.2.2
  have hne : (P.partner F g.1).2 ≠ (P.partner F g.2).2 := fun e =>
    hlt.ne (congrArg Prod.snd (hi₁.partner_inj hi₂ (Prod.ext hp e)))
  have no_between : ∀ z ∈ P.pts, z.1 = (P.partner F g.1).1 →
      (z.2 ≤ (P.partner F g.1).2 ∨ (P.partner F g.2).2 ≤ z.2) ∧
      (z.2 ≤ (P.partner F g.2).2 ∨ (P.partner F g.1).2 ≤ z.2) := by
    intro z hz hze
    by_contra hcon
    have hiz : P.IsIncidence F z := ⟨hi₁.1, hz, hze ▸ hi₁.partner.2.2⟩
    have hback : (P.partner F (P.partner F g.1)).1 = (P.partner F (P.partner F g.2)).1 := by
      rw [hi₁.partner_partner, hi₂.partner_partner, he]
    have key : ∀ a b : Finset V × ℤ, P.IsIncidence F a → P.IsIncidence F b → a.1 = z.1 →
        b.1 = z.1 → a.2 < z.2 → z.2 < b.2 → (P.partner F a).1 = g.1.1 →
        (P.partner F b).1 = g.1.1 →
        ∃ c, c ∈ P.pts ∧ c.1 = g.1.1 ∧ ((P.partner F a).2 < c.2 ∧ c.2 < (P.partner F b).2 ∨
          (P.partner F b).2 < c.2 ∧ c.2 < (P.partner F a).2) := by
      intro a b ha hb haz hbz l₁ l₂ pa pb
      have hmid := partner_fst_eq_of_between hR ha hiz hb haz hbz l₁ l₂ (pa.trans pb.symm)
      refine ⟨P.partner F z, hiz.partner.2.1, hmid.trans pa, ?_⟩
      have i₁ := partner_lt_iff hR ha hiz haz hmid.symm l₁
      have i₂ := partner_lt_iff hR hiz hb hbz.symm (hmid.trans (pa.trans pb.symm)) l₂
      rw [haz] at i₁
      rw [hmid] at i₂
      have n₁ : (P.partner F a).2 ≠ (P.partner F z).2 := fun e =>
        l₁.ne (congrArg Prod.snd (ha.partner_inj hiz (Prod.ext hmid.symm e)))
      have n₂ : (P.partner F z).2 ≠ (P.partner F b).2 := fun e =>
        l₂.ne (congrArg Prod.snd (hiz.partner_inj hb (Prod.ext (hmid.trans (pa.trans pb.symm)) e)))
      by_cases hd : descent F z.1 + descent F (P.partner F a).1 = 1
      · exact Or.inl ⟨i₁.2 hd, i₂.2 hd⟩
      · exact Or.inr ⟨lt_of_le_of_ne (not_lt.1 fun h => hd (i₂.1 h)) n₂.symm,
          lt_of_le_of_ne (not_lt.1 fun h => hd (i₁.1 h)) n₁.symm⟩
    have hbad : ∃ c, c ∈ P.pts ∧ c.1 = g.1.1 ∧ g.1.2 < c.2 ∧ c.2 < g.2.2 := by
      rcases lt_or_gt_of_ne hne with hl | hl
      · have hm : (P.partner F g.1).2 < z.2 ∧ z.2 < (P.partner F g.2).2 := by omega
        obtain ⟨c, hc, hce, hc'⟩ := key _ _ hi₁.partner hi₂.partner hze.symm
          (hp.symm.trans hze.symm) hm.1 hm.2 (by rw [hi₁.partner_partner])
          (by rw [hi₂.partner_partner, he])
        rw [hi₁.partner_partner, hi₂.partner_partner] at hc'
        exact ⟨c, hc, hce, by omega, by omega⟩
      · have hm : (P.partner F g.2).2 < z.2 ∧ z.2 < (P.partner F g.1).2 := by omega
        obtain ⟨c, hc, hce, hc'⟩ := key _ _ hi₂.partner hi₁.partner
          (hp.symm.trans hze.symm) hze.symm hm.1 hm.2
          (by rw [hi₂.partner_partner, he]) (by rw [hi₁.partner_partner])
        rw [hi₁.partner_partner, hi₂.partner_partner] at hc'
        exact ⟨c, hc, hce, by omega, by omega⟩
    obtain ⟨c, hc, hce, l₁, l₂⟩ := hbad
    rcases hout c hc hce with h | h <;> omega
  by_cases hl : (P.partner F g.1).2 < (P.partner F g.2).2
  · rw [show P.mate F g = (P.partner F g.1, P.partner F g.2) from if_pos hl]
    refine ⟨⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi₁.partner.2.1, hi₂.partner.2.1⟩, hp, hl,
      fun z hz hze => (no_between z hz hze).1⟩, hi₁.partner, ?_⟩, ?_⟩
    · rw [hi₁.partner_partner, hi₂.partner_partner, he]
    · simp only [mate, hi₁.partner_partner, hi₂.partner_partner, if_pos hlt]
  · rw [show P.mate F g = (P.partner F g.2, P.partner F g.1) from if_neg hl]
    have hl' : (P.partner F g.2).2 < (P.partner F g.1).2 := lt_of_le_of_ne (not_lt.1 hl) hne.symm
    refine ⟨⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi₂.partner.2.1, hi₁.partner.2.1⟩,
      hp.symm, hl', fun z hz hze => (no_between z hz (hze.trans hp.symm)).2⟩, hi₂.partner, ?_⟩, ?_⟩
    · rw [hi₁.partner_partner, hi₂.partner_partner, he]
    · simp only [mate, hi₁.partner_partner, hi₂.partner_partner, if_neg hlt.not_gt]

open Classical in
/-- The points of the block of arcs of a triangle from one edge to another. -/
noncomputable def block (P : K.Pattern) (F e e' : Finset V) : Finset (Finset V × ℤ) :=
  {x ∈ P.pts | x.1 = e ∧ (P.partner F x).1 = e'}

/-- The points of an edge up to a given one. -/
def below (P : K.Pattern) (a : Finset V × ℤ) : Finset (Finset V × ℤ) :=
  {x ∈ P.pts | x.1 = a.1 ∧ x.2 ≤ a.2}

/-- A chain has total zero on every block of every triangle in the interior. -/
def IsBalanced (P : K.Pattern) (h : Finset V → Finset V × ℤ → ZMod 2) : Prop :=
  ∀ F, ¬ K.IsBoundaryTriangle F → ∀ e e', F ∈ K.trianglesAt e →
    ∑ x ∈ P.block F e e', h F x = 0

open Classical in
/-- The partial sums of a chain along the blocks, as weights on strips in the interior. -/
noncomputable def stripFlow (P : K.Pattern) (h : Finset V → Finset V × ℤ → ZMod 2)
    (F : Finset V) (g : (Finset V × ℤ) × (Finset V × ℤ)) : ZMod 2 :=
  if P.IsStrip F g ∧ ¬ K.IsBoundaryTriangle F then ∑ x ∈ P.below g.1, h F x else 0

open Classical in
/-- The chain of the two sides of weighted strips. -/
noncomputable def sides (P : K.Pattern) :
    (Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2) →ₗ[ZMod 2]
      (Finset V → Finset V × ℤ → ZMod 2) where
  toFun z F x := ∑ g ∈ P.gaps, if g.1 = x ∨ g.2 = x then z F g else 0
  map_add' a b := by
    ext F x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp
  map_smul' r a := by
    ext F x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp

variable {h : Finset V → Finset V × ℤ → ZMod 2}

/-- A point of a block above and one below a gap put both sides of the gap in the block. -/
theorem mem_block_of_split (hR : P.IsReduced) {g : (Finset V × ℤ) × (Finset V × ℤ)}
    (hg : g ∈ P.gaps) (hF : F ∈ K.trianglesAt g.1.1) {e' : Finset V} {x w : Finset V × ℤ}
    (hx : x ∈ P.block F g.1.1 e') (hxa : x.2 ≤ g.1.2) (hw : w ∈ P.block F g.1.1 e')
    (hwa : g.1.2 < w.2) : (P.partner F g.1).1 = e' ∧ (P.partner F g.2).1 = e' := by
  obtain ⟨h₁, h₂, he, hlt, hout⟩ := gap_spec hg
  simp only [block, Finset.mem_filter] at hx hw
  obtain ⟨hF, hFe⟩ := Finset.mem_filter.1 hF
  have hix : P.IsIncidence F x := ⟨hF, hx.1, hx.2.1 ▸ hFe⟩
  have hiw : P.IsIncidence F w := ⟨hF, hw.1, hw.2.1 ▸ hFe⟩
  have hwb : g.2.2 ≤ w.2 := by
    rcases hout w hw.1 hw.2.1 with h | h
    · omega
    · exact h
  have mid : ∀ y, y ∈ P.pts → y.1 = g.1.1 → x.2 ≤ y.2 → y.2 ≤ w.2 → (P.partner F y).1 = e' := by
    intro y hy hye l₁ l₂
    rcases eq_or_lt_of_le l₁ with h | h
    · rw [show y = x from Prod.ext (hye.trans hx.2.1.symm) h.symm, hx.2.2]
    rcases eq_or_lt_of_le l₂ with h' | h'
    · rw [show y = w from Prod.ext (hye.trans hw.2.1.symm) h', hw.2.2]
    rw [partner_fst_eq_of_between hR hix ⟨hF, hy, hye ▸ hFe⟩ hiw (hx.2.1.trans hye.symm)
      (hw.2.1.trans hye.symm) h h' (hx.2.2.trans hw.2.2.symm), hx.2.2]
  exact ⟨mid _ h₁ rfl hxa hwa.le, mid _ h₂ he.symm (by omega) hwb⟩

open Classical in
/-- The partial sum up to a gap only sees the block through the gap. -/
theorem sum_below (hR : P.IsReduced) (hb : P.IsBalanced h)
    {g : (Finset V × ℤ) × (Finset V × ℤ)} (hg : g ∈ P.gaps) (hF : F ∈ K.trianglesAt g.1.1)
    (hFb : ¬ K.IsBoundaryTriangle F) :
    ∑ x ∈ P.below g.1, h F x =
      if (P.partner F g.1).1 = (P.partner F g.2).1 then
        ∑ x ∈ P.block F g.1.1 (P.partner F g.1).1 with x.2 ≤ g.1.2, h F x
      else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => (P.partner F x).1)
    (t := (P.below g.1).image fun x => (P.partner F x).1) fun x hx => Finset.mem_image_of_mem _ hx]
  have part : ∀ e', {x ∈ P.below g.1 | (P.partner F x).1 = e'} =
      {x ∈ P.block F g.1.1 e' | x.2 ≤ g.1.2} := fun e' => by
    ext x
    simp only [below, block, Finset.mem_filter]
    tauto
  have zero : ∀ e' ∈ (P.below g.1).image (fun x => (P.partner F x).1),
      ¬ ((P.partner F g.1).1 = e' ∧ (P.partner F g.2).1 = e') →
      ∑ x ∈ P.below g.1 with (P.partner F x).1 = e', h F x = 0 := by
    intro e' he' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he'
    simp only [below, Finset.mem_filter] at hx
    rw [part, Finset.filter_true_of_mem fun w hw => not_lt.1 fun hlt => hne ?_]
    · exact hb F hFb _ _ hF
    · exact mem_block_of_split hR hg hF
        (Finset.mem_filter.2 ⟨hx.1, hx.2.1, rfl⟩) hx.2.2 hw hlt
  split_ifs with hp
  · rw [Finset.sum_eq_single (P.partner F g.1).1 (fun e' he' hne => zero e' he' fun h =>
      hne h.1.symm) fun hno => absurd (Finset.mem_image.2 ⟨g.1, ?_, rfl⟩) hno, part]
    simp [below, (gap_spec hg).1]
  · exact Finset.sum_eq_zero fun e' he' => zero e' he' fun h => hp (h.1.trans h.2.symm)

/-- The partial sums agree at the two ends of a strip. -/
theorem stripFlow_mate (hR : P.IsReduced) (hh : h ∈ P.chains) (hb : P.IsBalanced h)
    {g : (Finset V × ℤ) × (Finset V × ℤ)} (hs : P.IsStrip F g) :
    P.stripFlow h F (P.mate F g) = P.stripFlow h F g := by
  classical
  by_cases hFb : K.IsBoundaryTriangle F
  · simp [stripFlow, hFb]
  obtain ⟨hm, -⟩ := hs.mate_spec hR
  have hi₁ := hs.2.1
  have hi₂ := hs.incidence_snd
  have hp := hs.2.2
  obtain ⟨h₁, h₂, he, hlt, hout⟩ := gap_spec hs.1
  simp only [stripFlow, if_pos (⟨hm, hFb⟩ : _ ∧ _), if_pos (⟨hs, hFb⟩ : _ ∧ _)]
  rw [sum_below hR hb hm.1 (Finset.mem_filter.2 ⟨hi₁.1, hm.2.1.2.2⟩) hFb, if_pos hm.2.2,
    sum_below hR hb hs.1 (Finset.mem_filter.2 ⟨hi₁.1, hi₁.2.2⟩) hFb, if_pos hp]
  set e := g.1.1
  set e' := (P.partner F g.1).1
  have hmem : ∀ {e₁ e₂ x}, e₁ ⊆ F → x ∈ P.block F e₁ e₂ →
      P.IsIncidence F x ∧ P.partner F x ∈ P.block F e₂ e₁ := fun he₁ hx => by
    simp only [block, Finset.mem_filter] at hx ⊢
    have hi : P.IsIncidence F _ := ⟨hi₁.1, hx.1, hx.2.1 ▸ he₁⟩
    exact ⟨hi, hi.partner.2.1, hx.2.2, by rw [hi.partner_partner]; exact hx.2.1⟩
  have he₁ : e ⊆ F := hi₁.2.2
  have he₂ : e' ⊆ F := hi₁.partner.2.2
  have hg₁ : g.1 ∈ P.block F e e' := Finset.mem_filter.2 ⟨h₁, rfl, rfl⟩
  have hg₂ : g.2 ∈ P.block F e e' := Finset.mem_filter.2 ⟨h₂, he.symm, hp.symm⟩
  -- a point of the block below the gap goes to one below its other end exactly if the ends go up
  have side : ∀ x ∈ P.block F e e',
      ((P.partner F x).2 ≤ (P.mate F g).1.2 ↔
        if (P.partner F g.1).2 < (P.partner F g.2).2 then x.2 ≤ g.1.2 else g.1.2 < x.2) := by
    intro x hx
    obtain ⟨hix, hx'⟩ := hmem he₁ hx
    simp only [block, Finset.mem_filter] at hx hx'
    have up : ∀ {y z}, y ∈ P.block F e e' → z ∈ P.block F e e' → y.2 < z.2 →
        ((P.partner F y).2 < (P.partner F z).2 ↔ (P.partner F g.1).2 < (P.partner F g.2).2) := by
      intro y z hy hz hyz
      have iy := (hmem he₁ hy).1
      have iz := (hmem he₁ hz).1
      simp only [block, Finset.mem_filter] at hy hz
      rw [partner_lt_iff hR iy iz (hy.2.1.trans hz.2.1.symm) (hy.2.2.trans hz.2.2.symm) hyz,
        partner_lt_iff hR hi₁ hi₂ he hp hlt, hy.2.1, hy.2.2]
    have hxB : x ∈ P.block F e e' := Finset.mem_filter.2 hx
    have inj : ∀ {z}, z ∈ P.block F e e' → x.2 ≠ z.2 →
        (P.partner F x).2 ≠ (P.partner F z).2 := fun hz hne h =>
      hne (congrArg Prod.snd (hix.partner_inj (hmem he₁ hz).1
        (Prod.ext (hx.2.2.trans (Finset.mem_filter.1 hz).2.2.symm) h)))
    have hor : x.2 ≤ g.1.2 ∨ g.2.2 ≤ x.2 := hout x hx.1 hx.2.1
    have n₁ : x.2 = g.1.2 → x = g.1 := fun h => Prod.ext hx.2.1 h
    have n₂ : x.2 = g.2.2 → x = g.2 := fun h => Prod.ext (hx.2.1.trans he) h
    have hne₁₂ : (P.partner F g.1).2 ≠ (P.partner F g.2).2 := fun e =>
      hlt.ne (congrArg Prod.snd (hi₁.partner_inj hi₂ (Prod.ext hp e)))
    by_cases hl : (P.partner F g.1).2 < (P.partner F g.2).2
    · rw [mate, if_pos hl, if_pos hl]
      dsimp only
      rcases lt_trichotomy x.2 g.1.2 with h | h | h
      · exact iff_of_true ((up hxB hg₁ h).2 hl).le h.le
      · rw [n₁ h]
        exact iff_of_true le_rfl le_rfl
      · exact iff_of_false (not_le.2 ((up hg₁ hxB h).2 hl)) (not_le.2 h)
    · rw [mate, if_neg hl, if_neg hl]
      dsimp only
      have hl' := lt_of_le_of_ne (not_lt.1 hl) hne₁₂.symm
      rcases lt_trichotomy x.2 g.2.2 with h | h | h
      · have hx₁ : x.2 ≤ g.1.2 := by omega
        refine iff_of_false (fun hle => ?_) (not_lt.2 hx₁)
        rcases eq_or_lt_of_le (not_lt.1 fun h' => hl ((up hxB hg₂ h).1 h')) with he' | he'
        · exact inj hg₂ h.ne he'.symm
        · omega
      · rw [n₂ h]
        exact iff_of_true le_rfl hlt
      · refine iff_of_true ?_ (by omega)
        exact not_lt.1 fun h' => hl ((up hg₂ hxB h).1 h')
  rw [show (P.mate F g).1.1 = e' from by unfold mate; split_ifs <;> simp [e', hp],
    show (P.partner F (P.mate F g).1).1 = e from by
      unfold mate; split_ifs <;> simp [e, hi₁.partner_partner, hi₂.partner_partner, he]]
  have hbij : ∑ x ∈ P.block F e' e with x.2 ≤ (P.mate F g).1.2, h F x =
      ∑ x ∈ P.block F e e' with (P.partner F x).2 ≤ (P.mate F g).1.2, h F x := by
    refine Finset.sum_bij' (fun x _ => P.partner F x) (fun x _ => P.partner F x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxb, hxl⟩ := Finset.mem_filter.1 hx
      obtain ⟨hi, hb'⟩ := hmem he₂ hxb
      exact Finset.mem_filter.2 ⟨hb', by rw [hi.partner_partner]; exact hxl⟩
    · intro x hx
      obtain ⟨hxb, hxl⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨(hmem he₁ hxb).2, hxl⟩
    · exact fun x hx => (hmem he₂ (Finset.mem_filter.1 hx).1).1.partner_partner
    · exact fun x hx => (hmem he₁ (Finset.mem_filter.1 hx).1).1.partner_partner
    · exact fun x hx => (hh.2 F x (hmem he₂ (Finset.mem_filter.1 hx).1).1).symm
  rw [hbij, Finset.filter_congr side]
  by_cases hl : (P.partner F g.1).2 < (P.partner F g.2).2
  · simp [hl]
  · simp only [hl, if_false]
    refine CharTwo.add_eq_zero.1 ?_
    have hsplit : P.block F e e' = {x ∈ P.block F e e' | g.1.2 < x.2} ∪
        {x ∈ P.block F e e' | x.2 ≤ g.1.2} := by
      rw [← Finset.filter_or]
      exact (Finset.filter_true_of_mem fun x _ => (le_or_gt x.2 g.1.2).symm).symm
    rw [← Finset.sum_union (Finset.disjoint_filter.2 fun x _ h => h.not_ge), ← hsplit]
    exact hb F hFb e e' (Finset.mem_filter.2 ⟨hi₁.1, he₁⟩)

/-- The partial sums meet every gap in the interior evenly. -/
theorem sum_stripFlow (hR : P.IsReduced) (hb : P.IsBalanced h)
    (hc : ∀ x ∈ P.pts, ¬ K.IsBoundaryEdge x.1 → boundary (K := K) h x = 0)
    {g : (Finset V × ℤ) × (Finset V × ℤ)} (hg : g ∈ P.gaps) (he : ¬ K.IsBoundaryEdge g.1.1) :
    ∑ F ∈ K.trianglesAt g.1.1, P.stripFlow h F g = 0 := by
  classical
  have e₁ : ∀ F ∈ K.trianglesAt g.1.1, P.stripFlow h F g = ∑ x ∈ P.below g.1, h F x := by
    intro F hF
    have hFb : ¬ K.IsBoundaryTriangle F := fun hb' => he ⟨F, hF, hb'⟩
    have hi := isIncidence_of_mem_trianglesAt (gap_spec hg).1 hF
    rw [sum_below hR hb hg hF hFb]
    unfold stripFlow
    by_cases hp : (P.partner F g.1).1 = (P.partner F g.2).1
    · rw [if_pos ⟨⟨hg, hi, hp⟩, hFb⟩, sum_below hR hb hg hF hFb]
    · rw [if_neg fun h' => hp h'.1.2.2, if_neg hp]
  rw [Finset.sum_congr rfl e₁, Finset.sum_comm]
  refine Finset.sum_eq_zero fun x hx => ?_
  simp only [below, Finset.mem_filter] at hx
  rw [← hx.2.1]
  exact hc x hx.1 (hx.2.1 ▸ he)

/-- A point is the lower side of one gap at most and the upper side of one at most. -/
theorem gap_ext {g g' : (Finset V × ℤ) × (Finset V × ℤ)} (hg : g ∈ P.gaps) (hg' : g' ∈ P.gaps)
    (h : g.1 = g'.1 ∨ g.2 = g'.2) : g = g' := by
  obtain ⟨a₁, a₂, ae, al, aout⟩ := gap_spec hg
  obtain ⟨b₁, b₂, be, bl, bout⟩ := gap_spec hg'
  rcases h with h | h
  · refine Prod.ext h (Prod.ext (ae.symm.trans ((congrArg Prod.fst h).trans be)) ?_)
    have u := aout g'.2 b₂ (be.symm.trans (congrArg Prod.fst h).symm)
    have w := bout g.2 a₂ (ae.symm.trans (congrArg Prod.fst h))
    have := congrArg Prod.snd h
    omega
  · have e : g.1.1 = g'.1.1 := ae.trans ((congrArg Prod.fst h).trans be.symm)
    refine Prod.ext (Prod.ext e ?_) h
    have u := aout g'.1 b₁ e.symm
    have w := bout g.1 a₁ e
    have := congrArg Prod.snd h
    omega

open Classical in
/-- A chain of total zero on the blocks is the sum of the sides of the strips of its partial
sums. -/
theorem sides_stripFlow (hR : P.IsReduced) (hb : P.IsBalanced h) {x : Finset V × ℤ}
    (hi : P.IsIncidence F x) (hFb : ¬ K.IsBoundaryTriangle F) :
    P.sides (P.stripFlow h) F x = h F x := by
  have hF : F ∈ K.trianglesAt x.1 := Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩
  let S : Finset V × ℤ → ZMod 2 := fun y => ∑ z ∈ P.below y, h F z
  have hS : ∀ g ∈ P.gaps, g.1.1 = x.1 → P.stripFlow h F g = S g.1 := by
    intro g hg he
    have hFg : F ∈ K.trianglesAt g.1.1 := he ▸ hF
    have hig := isIncidence_of_mem_trianglesAt (gap_spec hg).1 hFg
    simp only [S]
    rw [sum_below hR hb hg hFg hFb]
    unfold stripFlow
    by_cases hp : (P.partner F g.1).1 = (P.partner F g.2).1
    · rw [if_pos ⟨⟨hg, hig, hp⟩, hFb⟩, sum_below hR hb hg hFg hFb]
    · rw [if_neg fun h' => hp h'.1.2.2, if_neg hp]
  let up := {z ∈ P.pts | z.1 = x.1 ∧ x.2 < z.2}
  let down := {z ∈ P.pts | z.1 = x.1 ∧ z.2 < x.2}
  have above : ∑ g ∈ P.gaps with g.1 = x, P.stripFlow h F g = S x := by
    by_cases hne : up.Nonempty
    · obtain ⟨w, hw, hmin⟩ := up.exists_min_image (fun z => z.2) hne
      simp only [up, Finset.mem_filter] at hw hmin
      have hg : (x, w) ∈ P.gaps := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi.2.1, hw.1⟩,
        hw.2.1.symm, hw.2.2, fun z hz hze =>
          (le_or_gt z.2 x.2).imp_right fun hl => hmin z ⟨hz, hze, hl⟩⟩
      have hone : {g ∈ P.gaps | g.1 = x} = {(x, w)} := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h' => gap_ext h'.1 hg (Or.inl h'.2), fun h' => h' ▸ ⟨hg, rfl⟩⟩
      rw [hone, Finset.sum_singleton]
      exact hS _ hg rfl
    · have h0 : {g ∈ P.gaps | g.1 = x} = ∅ := Finset.filter_eq_empty_iff.2 fun g hg he => by
        obtain ⟨-, h₂, e, hl, -⟩ := gap_spec hg
        exact hne ⟨g.2, Finset.mem_filter.2 ⟨h₂, e.symm.trans (by rw [he]), he ▸ hl⟩⟩
      rw [h0, Finset.sum_empty]
      have hall : P.below x = {z ∈ P.pts | z.1 = x.1} := Finset.filter_congr fun z hz =>
        ⟨fun h => h.1, fun h => ⟨h, not_lt.1 fun hl => hne ⟨z, Finset.mem_filter.2 ⟨hz, h, hl⟩⟩⟩⟩
      simp only [S]
      rw [hall, ← Finset.sum_fiberwise_of_maps_to (g := fun z => (P.partner F z).1)
        (t := {z ∈ P.pts | z.1 = x.1}.image fun z => (P.partner F z).1)
        fun z hz => Finset.mem_image_of_mem _ hz]
      refine (Finset.sum_eq_zero fun e' _ => ?_).symm
      rw [Finset.filter_filter]
      exact hb F hFb x.1 e' hF
  have beneath : ∑ g ∈ P.gaps with g.2 = x, P.stripFlow h F g = S x + h F x := by
    by_cases hne : down.Nonempty
    · obtain ⟨w, hw, hmax⟩ := down.exists_max_image (fun z => z.2) hne
      simp only [down, Finset.mem_filter] at hw hmax
      have hg : (w, x) ∈ P.gaps := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hw.1, hi.2.1⟩,
        hw.2.1, hw.2.2, fun z hz hze =>
          (lt_or_ge z.2 x.2).imp_left fun hl => hmax z ⟨hz, hze.trans hw.2.1, hl⟩⟩
      have hone : {g ∈ P.gaps | g.2 = x} = {(w, x)} := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h' => gap_ext h'.1 hg (Or.inr h'.2), fun h' => h' ▸ ⟨hg, rfl⟩⟩
      rw [hone, Finset.sum_singleton]
      rw [hS _ hg hw.2.1]
      have hins : P.below x = insert x (P.below w) := by
        ext z
        simp only [below, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hz, hze, hl⟩
          rcases eq_or_lt_of_le hl with e | e
          · exact Or.inl (Prod.ext hze e)
          · exact Or.inr ⟨hz, hze.trans hw.2.1.symm, hmax z ⟨hz, hze, e⟩⟩
        · rintro (rfl | ⟨hz, hze, hl⟩)
          · exact ⟨hi.2.1, rfl, le_rfl⟩
          · exact ⟨hz, hze.trans hw.2.1, hl.trans hw.2.2.le⟩
      have hnot : x ∉ P.below w := fun h' => by
        have := (Finset.mem_filter.1 h').2.2
        omega
      simp only [S]
      rw [hins, Finset.sum_insert hnot]
      exact (by decide : ∀ a b : ZMod 2, a = b + a + b) _ _
    · have h0 : {g ∈ P.gaps | g.2 = x} = ∅ := Finset.filter_eq_empty_iff.2 fun g hg he => by
        obtain ⟨h₁, -, e, hl, -⟩ := gap_spec hg
        exact hne ⟨g.1, Finset.mem_filter.2 ⟨h₁, e.trans (by rw [he]), he ▸ hl⟩⟩
      have hone : P.below x = {x} := by
        ext z
        simp only [below, Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hz, hze, hl⟩ => ?_, fun e => ?_⟩
        rcases eq_or_lt_of_le hl with e | e
        · exact Prod.ext hze e
        · exact absurd ⟨z, Finset.mem_filter.2 ⟨hz, hze, e⟩⟩ hne
        · subst e
          exact ⟨hi.2.1, rfl, le_rfl⟩
      simp only [S]
      rw [h0, Finset.sum_empty, hone, Finset.sum_singleton]
      exact (CharTwo.add_self_eq_zero _).symm
  have hsplit : P.sides (P.stripFlow h) F x =
      ∑ g ∈ P.gaps with g.1 = x, P.stripFlow h F g +
        ∑ g ∈ P.gaps with g.2 = x, P.stripFlow h F g := by
    simp only [sides, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hne := (isAdjacent_gap hg).ne
    by_cases e : g.1 = x
    · have : g.2 ≠ x := fun e' => hne (e.trans e'.symm)
      simp [e, this]
    · simp [e]
  rw [hsplit, above, beneath]
  exact (by decide : ∀ a b : ZMod 2, a + (a + b) = b) _ _

end Pattern

end Canon.TetraComplex
