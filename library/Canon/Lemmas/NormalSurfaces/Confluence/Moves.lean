/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Band
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags
import Canon.Lemmas.NormalSurfaces.Pattern.Edges

/-!
# Moves on states

A gap of a state is a maximal run of uncoloured points between two coloured points of an edge of
one tetrahedron.  It is short when its two ends are joined on the boundary of that tetrahedron;
filling it is then a step, and so is the same move on the other side.

* `NormalSurfaces.State.IsGap`, `gapPoints`, `fillGap`, `IsShort`: gaps and short gaps.
* `NormalSurfaces.State.Step`: filling a short gap on either side.
* `NormalSurfaces.State.weight_fillGap_lt`: filling a gap leaves fewer crossings.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace Point

/-- `q` lies strictly between `p` and `r` on one edge. -/
def StrictBetween (p q r : Point N) : Prop :=
  ∃ a b, a ≠ b ∧ (∀ c, c ≠ a → c ≠ b → p.1 c = 0 ∧ q.1 c = 0 ∧ r.1 c = 0) ∧
    p.1 b < q.1 b ∧ q.1 b < r.1 b

/-- Lying strictly between is lying between and being neither end. -/
theorem strictBetween_iff {p q r : Point N} :
    StrictBetween p q r ↔ Between p q r ∧ q ≠ p ∧ q ≠ r := by
  constructor
  · rintro ⟨a, b, hab, h0, h1, h2⟩
    exact ⟨⟨a, b, hab, h0, h1.le, h2.le⟩, fun e => by subst e; omega, fun e => by subst e; omega⟩
  · rintro ⟨⟨a, b, hab, h0, h1, h2⟩, hp, hr⟩
    refine ⟨a, b, hab, h0, lt_of_le_of_ne h1 fun e => hp ?_, lt_of_le_of_ne h2 fun e => hr ?_⟩
    · exact eq_of_edge hab (fun c ha hb => (h0 c ha hb).2.1) (fun c ha hb => (h0 c ha hb).1)
        e.symm
    · exact eq_of_edge hab (fun c ha hb => (h0 c ha hb).2.1) (fun c ha hb => (h0 c ha hb).2.2) e

/-- Lying strictly between does not depend on the order of the ends. -/
theorem StrictBetween.symm {p q r : Point N} (h : StrictBetween p q r) :
    StrictBetween r q p := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := h
  have sum : ∀ x : Point N, (∀ c, c ≠ a → c ≠ b → x.1 c = 0) → x.1 a + x.1 b = N + 1 :=
    fun x hx => Point.weight_add hab hx
  have sp := sum p fun c ha hb => (h0 c ha hb).1
  have sq := sum q fun c ha hb => (h0 c ha hb).2.1
  have sr := sum r fun c ha hb => (h0 c ha hb).2.2
  exact ⟨b, a, hab.symm, fun c hb ha => ⟨(h0 c ha hb).2.2, (h0 c ha hb).2.1, (h0 c ha hb).1⟩,
    by omega, by omega⟩

/-- A bijection of the corners keeps strict betweenness. -/
theorem StrictBetween.map (σ : Equiv.Perm (Fin 4)) {p q r : Point N} (h : StrictBetween p q r) :
    StrictBetween (p.map σ) (q.map σ) (r.map σ) := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := h
  refine ⟨σ a, σ b, σ.injective.ne hab, fun c hca hcb => ?_, by simpa using h1, by simpa using h2⟩
  exact h0 _ (fun e => hca (by simp [← e])) (fun e => hcb (by simp [← e]))

/-- A face through an inner point holds the whole edge. -/
theorem StrictBetween.onFace {p q r : Point N} (h : StrictBetween p q r) {c : Fin 4}
    (hq : q.OnFace c) : p.OnFace c ∧ r.OnFace c := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := h
  have hqb : q.1 b ≠ 0 := by omega
  have hqa : q.1 a ≠ 0 := by
    intro e
    have := weight_add (p := q) hab fun c ha hb => (h0 c ha hb).2.1
    have := weight_add (p := r) hab fun c ha hb => (h0 c ha hb).2.2
    omega
  have hca : c ≠ a := fun e => hqa (e ▸ hq)
  have hcb : c ≠ b := fun e => hqb (e ▸ hq)
  exact ⟨(h0 c hca hcb).1, (h0 c hca hcb).2.2⟩

/-- A neighbour of an inner point stays on its edge, one step along it. -/
theorem Adj.onEdge {p q r x : Point N} {a b : Fin 4} (hab : a ≠ b)
    (h0 : ∀ c, c ≠ a → c ≠ b → p.1 c = 0 ∧ q.1 c = 0 ∧ r.1 c = 0) (h1 : p.1 b < q.1 b)
    (h2 : q.1 b < r.1 b) (hx : q.Adj x) :
    (∀ c, c ≠ a → c ≠ b → x.1 c = 0) ∧ p.1 b ≤ x.1 b ∧ x.1 b ≤ r.1 b := by
  have sq := weight_add (p := q) hab fun c ha hb => (h0 c ha hb).2.1
  have sr := weight_add (p := r) hab fun c ha hb => (h0 c ha hb).2.2
  obtain ⟨u, v, huv, h0', hu, hv⟩ := hx
  have hqu : q.1 u ≠ 0 := by omega
  have hu' : u = a ∨ u = b := by
    by_contra e
    simp only [not_or] at e
    exact hqu (h0 u e.1 e.2).2.1
  have hv' : v = a ∨ v = b := by
    rcases hu' with rfl | rfl
    · refine Or.inr (Classical.not_not.1 fun e => ?_)
      have := (h0' b hab.symm (Ne.symm e)).1
      omega
    · refine Or.inl (Classical.not_not.1 fun e => ?_)
      have := (h0' a hab (Ne.symm e)).1
      omega
  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;>
    first
      | exact absurd rfl huv
      | exact ⟨fun c ha hb => by first | exact (h0' c ha hb).2 | exact (h0' c hb ha).2,
          by omega, by omega⟩

/-- A neighbour of an inner point lies on each face through it. -/
theorem Adj.onFace_of_strictBetween {p q r x : Point N} (h : StrictBetween p q r) (hx : q.Adj x)
    {c : Fin 4} (hc : q.OnFace c) : x.OnFace c := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := h
  have sq := weight_add (p := q) hab fun c ha hb => (h0 c ha hb).2.1
  have sr := weight_add (p := r) hab fun c ha hb => (h0 c ha hb).2.2
  have hc' : q.1 c = 0 := hc
  refine (hx.onEdge hab h0 h1 h2).1 c (fun e => ?_) fun e => ?_ <;> subst e <;> omega

end Point

/-- Gluing two points is symmetric. -/
theorem pointGlued_symm {x y : τ × Point N} (h : PointGlued g x y) : PointGlued g y x := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨(g.partner (x.1, a)).2, ?_, ?_⟩
  · exact g.vertexMap_self (x.1, a) ▸ Point.onFace_map_iff.2 ha
  · simp [g.partner_partner, g.vertexMap_partner]

/-- An inner point of an interval carries the interval to every point glued to it. -/
theorem exists_map_of_mem_pointClass {t s : τ} {p q r x : Point N}
    (h : Point.StrictBetween p q r) (hx : x ∈ pointClass g (t, q) s) :
    ∃ σ : Equiv.Perm (Fin 4), x = q.map σ ∧ p.map σ ∈ pointClass g (t, p) s ∧
      r.map σ ∈ pointClass g (t, r) s ∧
        ∀ y, q.Adj y → y.map σ ∈ pointClass g (t, y) s := by
  have key : ∀ z, Relation.ReflTransGen (PointGlued g) (t, q) z →
      ∃ σ : Equiv.Perm (Fin 4), z.2 = q.map σ ∧ p.map σ ∈ pointClass g (t, p) z.1 ∧
        r.map σ ∈ pointClass g (t, r) z.1 ∧
          ∀ y, q.Adj y → y.map σ ∈ pointClass g (t, y) z.1 := by
    intro z hz
    induction hz with
    | refl => exact ⟨1, rfl, mem_pointClass_self _, mem_pointClass_self _,
        fun _ _ => mem_pointClass_self _⟩
    | @tail z z' _ hstep ih =>
      obtain ⟨σ, hq, hp, hr, hy⟩ := ih
      obtain ⟨a, ha, rfl⟩ := hstep
      rw [hq] at ha
      have hσa : σ (σ.symm a) = a := σ.apply_symm_apply a
      have ha' : q.OnFace (σ.symm a) := Point.onFace_map_iff.1 (hσa.symm ▸ ha)
      have step : ∀ (w : Point N), w.OnFace (σ.symm a) → w.map σ ∈ pointClass g (t, w) z.1 →
          (w.map σ).map (g.vertexMap (z.1, a)) ∈
            pointClass g (t, w) (g.partner (z.1, a)).1 := fun w hw hmem =>
        (isGlueInvariant_pointClass (g := g) (t, w) (z.1, a) _
          (show (w.map σ).OnFace a from hσa ▸ Point.onFace_map_iff.2 hw)).1 hmem
      exact ⟨g.vertexMap (z.1, a) * σ, by rw [hq]; rfl, step p (h.onFace ha').1 hp,
        step r (h.onFace ha').2 hr,
        fun y hy' => step y (hy'.onFace_of_strictBetween h ha') (hy y hy')⟩
  have hgen : Relation.ReflTransGen (PointGlued g) (t, q) (s, x) := by
    have : ∀ u v, Relation.EqvGen (PointGlued (N := N) g) u v →
        Relation.ReflTransGen (PointGlued g) u v := by
      intro u v huv
      induction huv with
      | rel u v h => exact Relation.ReflTransGen.single h
      | refl => exact Relation.ReflTransGen.refl
      | symm _ _ _ ih =>
        exact Relation.ReflTransGen.mono (fun _ _ h => pointGlued_symm h) _ _ ih.swap
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    exact this _ _ hx
  exact key (s, x) hgen

/-- Glued points have the same colour. -/
theorem State.mem_iff_of_mem_pointClass (Q : State g N) {t s : τ} {p x : Point N}
    (h : x ∈ pointClass g (t, p) s) : x ∈ Q.pts s ↔ p ∈ Q.pts t := by
  have : ∀ u v : τ × Point N, Relation.EqvGen (PointGlued g) u v →
      (v.2 ∈ Q.pts v.1 ↔ u.2 ∈ Q.pts u.1) := by
    intro u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨a, ha, rfl⟩ := h
      exact (Q.mem_map (u.1, a) u.2 ha).symm
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₂.trans h₁
  exact this _ _ h

/-- The points strictly between two points of an edge, with all points glued to them. -/
def gapPoints (g : TetrahedralGluing τ) (t : τ) (p r : Point N) (s : τ) : Set (Point N) :=
  ⋃ q, ⋃ (_ : Point.StrictBetween p q r), pointClass g (t, q) s

/-- The points of a gap respect the gluing. -/
theorem isGlueInvariant_gapPoints (t : τ) (p r : Point N) :
    IsGlueInvariant g (gapPoints g t p r) :=
  IsGlueInvariant.iUnion fun q =>
    IsGlueInvariant.iUnion fun _ => isGlueInvariant_pointClass (t, q)

namespace State

variable (Q : State g N)

/-- A gap: uncoloured points, at least one, between two coloured points of an edge. -/
structure IsGap (t : τ) (p r : Point N) : Prop where
  /-- The first end is coloured. -/
  left_mem : p ∈ Q.pts t
  /-- The second end is coloured. -/
  right_mem : r ∈ Q.pts t
  /-- Something lies between. -/
  exists_between : ∃ q, Point.StrictBetween p q r
  /-- Nothing between is coloured. -/
  notMem_of_between : ∀ q, Point.StrictBetween p q r → q ∉ Q.pts t

/-- A gap may be read from its other end. -/
theorem IsGap.symm {Q : State g N} {t : τ} {p r : Point N} (h : Q.IsGap t p r) :
    Q.IsGap t r p :=
  ⟨h.right_mem, h.left_mem, h.exists_between.imp fun _ e => e.symm,
    fun q e => h.notMem_of_between q e.symm⟩

/-- The state with a gap filled. -/
def fillGap (t : τ) (p r : Point N) : State g N :=
  Q.fill (gapPoints g t p r) (isGlueInvariant_gapPoints t p r)

/-- A short gap: its ends are joined on the boundary of the tetrahedron. -/
def IsShort (t : τ) (p r : Point N) : Prop :=
  Q.IsGap t p r ∧ Q.Conn t p r

/-- The second state arises from the first by filling a short gap. -/
def ShortFill (Q R : State g N) : Prop :=
  ∃ t p r, Q.IsShort t p r ∧ R = Q.fillGap t p r

/-- A step fills a short gap of the state or of its other side. -/
def Step (Q R : State g N) : Prop :=
  Q.ShortFill R ∨ Q.dual.ShortFill R.dual

variable {Q}

/-- The points of a gap are not coloured. -/
theorem IsGap.notMem_gapPoints {t s : τ} {p r x : Point N} (h : Q.IsGap t p r)
    (hx : x ∈ gapPoints g t p r s) : x ∉ Q.pts s := by
  simp only [gapPoints, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨q, hq, hx⟩ := hx
  exact fun e => h.notMem_of_between q hq ((Q.mem_iff_of_mem_pointClass hx).1 e)

/-- A neighbour of a point of a gap is coloured or in the gap. -/
theorem IsGap.mem_fillGap_of_adj {t s : τ} {p r x y : Point N} (h : Q.IsGap t p r)
    (hx : x ∈ gapPoints g t p r s) (hxy : x.Adj y) : y ∈ (Q.fillGap t p r).pts s := by
  simp only [gapPoints, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨q, hq, hx⟩ := hx
  obtain ⟨σ, rfl, -, -, hσ⟩ := exists_map_of_mem_pointClass hq hx
  have hy' : q.Adj (y.map σ⁻¹) := by simpa using hxy.map σ⁻¹
  have hy : y ∈ pointClass g (t, y.map σ⁻¹) s := by
    simpa [← Point.map_mul] using hσ _ hy'
  obtain ⟨a, b, hab, h0, h1, h2⟩ := id hq
  -- the neighbour lies on the edge, between the ends
  set z := y.map σ⁻¹ with hz
  obtain ⟨hz0, hzb⟩ := hy'.onEdge hab h0 h1 h2
  have hmem : z ∈ Q.pts t ∨ Point.StrictBetween p z r := by
    rcases hzb.1.lt_or_eq with h' | h'
    · rcases hzb.2.lt_or_eq with h'' | h''
      · exact Or.inr ⟨a, b, hab, fun c ha hb =>
          ⟨(h0 c ha hb).1, hz0 c ha hb, (h0 c ha hb).2.2⟩, h', h''⟩
      · rw [Point.eq_of_edge hab hz0 (fun c ha hb => (h0 c ha hb).2.2) h'']
        exact Or.inl h.right_mem
    · rw [← Point.eq_of_edge hab (fun c ha hb => (h0 c ha hb).1) hz0 h']
      exact Or.inl h.left_mem
  refine (Q.mem_fill_pts _).2 (hmem.imp (Q.mem_iff_of_mem_pointClass hy).2 fun h' => ?_)
  simp only [gapPoints, Set.mem_iUnion, exists_prop]
  exact ⟨z, h', hy⟩

/-- **Filling a gap leaves fewer crossings.** -/
theorem weight_fillGap_lt [Finite τ] {t : τ} {p r : Point N} (h : Q.IsGap t p r) :
    (Q.fillGap t p r).weight < Q.weight := by
  set R := Q.fillGap t p r
  have hmem : ∀ s x, x ∈ R.pts s ↔ x ∈ Q.pts s ∨ x ∈ gapPoints g t p r s :=
    fun s x => Q.mem_fill_pts _
  have old : ∀ φ : R.Crossing, φ.near ∈ Q.pts φ.tetrahedron := fun φ => by
    by_contra hn
    exact φ.far_notMem (h.mem_fillGap_of_adj
      (((hmem _ _).1 φ.near_mem).resolve_left hn) φ.adj)
  let F : R.Crossing → Q.Crossing := fun φ =>
    { φ with
      near_mem := old φ
      far_notMem := fun e => φ.far_notMem ((hmem _ _).2 (Or.inl e)) }
  have hF : Function.Injective F := fun φ ψ e => by
    have e' := congrArg
      (fun χ : Q.Crossing => (χ.tetrahedron, χ.face, χ.near, χ.far)) e
    simp only [F, Prod.mk.injEq] at e'
    exact Crossing.ext e'.1 e'.2.1 e'.2.2.1 e'.2.2.2
  -- the crossing at the first end is lost
  obtain ⟨q, hq⟩ := h.exists_between
  obtain ⟨a, b, hab, h0, h1, h2⟩ := hq
  have sum : ∀ x : Point N, (∀ c, c ≠ a → c ≠ b → x.1 c = 0) → x.1 a + x.1 b = N + 1 :=
    fun x hx => Point.weight_add hab hx
  have sp := sum p fun c ha hb => (h0 c ha hb).1
  have sq := sum q fun c ha hb => (h0 c ha hb).2.1
  have key : ∀ a b : Fin 4, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨c, hca, hcb⟩ := key a b hab
  let w : Fin 4 → ℕ := Function.update (Function.update p.1 a (p.1 a - 1)) b (p.1 b + 1)
  have hw : ∀ d, d ≠ a → d ≠ b → w d = 0 := fun d ha hb => by simp [w, ha, hb, (h0 d ha hb).1]
  have hwa : w a = p.1 a - 1 := by simp [w, hab]
  have hwb : w b = p.1 b + 1 := by simp [w]
  let x : Point N := ⟨w, by
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin 4))) (fun d _ hd => hw d
      (fun e => hd (by simp [e])) (fun e => hd (by simp [e]))), Finset.sum_pair hab, hwa, hwb]
    omega, a, b, hw⟩
  have hpx : p.Adj x := ⟨a, b, hab, fun d ha hb => ⟨(h0 d ha hb).1, hw d ha hb⟩,
    by change w a + 1 = _; omega, hwb.symm⟩
  have hx : Point.StrictBetween p x r := ⟨a, b, hab, fun d ha hb =>
    ⟨(h0 d ha hb).1, hw d ha hb, (h0 d ha hb).2.2⟩, by change p.1 b < w b; omega,
    by change w b < r.1 b; omega⟩
  let φ : Q.Crossing := ⟨t, c, p, x, (h0 c hca hcb).1, hw c hca hcb, hpx, h.left_mem,
    h.notMem_of_between x hx⟩
  have := Fintype.ofFinite R.Crossing
  have := Fintype.ofFinite Q.Crossing
  simp only [weight, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem F hF (b := φ) ?_
  rintro ⟨ψ, hψ⟩
  refine ψ.far_notMem ((hmem _ _).2 (Or.inr ?_))
  have e1 : ψ.tetrahedron = t := congrArg (fun χ : Q.Crossing => χ.tetrahedron) hψ
  have e2 : ψ.far = x := congrArg (fun χ : Q.Crossing => χ.far) hψ
  rw [e1, e2]
  simp only [gapPoints, Set.mem_iUnion, exists_prop]
  exact ⟨x, hx, mem_pointClass_self _⟩

/-- **A step leaves fewer crossings.** -/
theorem weight_lt_of_step [Finite τ] {Q R : State g N} (h : Q.Step R) :
    R.weight < Q.weight := by
  rcases h with ⟨t, p, r, hs, rfl⟩ | ⟨t, p, r, hs, hR⟩
  · exact weight_fillGap_lt hs.1
  · rw [← weight_dual R, hR, ← weight_dual Q]
    exact weight_fillGap_lt hs.1

end State

end NormalSurfaces
