import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.PieceSides
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageGaps
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageLift
import Canon.Other.Proofs.Lemmas.Topology.CircleLiftStrips
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Mesh
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# A stage with strips only

If a stage in a 3-manifold holds no vertex of the mesh and, read on its complex, its strips lead
from gap to gap, then some gap has neither end on the edge of the next stage. Otherwise each strip
has a side on that edge, where the map of the stage has a lift. So it has one on all strips, which
hold all arcs of the edge of the stage on the triangles; this extends over the circles and the
discs in the tetrahedra, and the inverse of the map of the mesh carries it to the edge, against
the choice of the map.

## Main results

* `Canon.Chartwise.IsStageChain.exists_gap_off_next_edge`
-/

noncomputable section

open Set Metric Geometry Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {K : SimplicialComplex ℝ E} {φ : E → N} {f : E → ℝ} {H : ℕ → E → ℝ} {s t T : Finset E} {x y : E}
  {O : Set N} {h : ℕ → N → ℝ} {g : ℕ → N → Circle} {n j : ℕ}

/-- The point is on a proper face of the simplex. -/
private def OnSide (s : Finset E) (x : E) : Prop :=
  ∃ p ∈ s, x ∈ convexHull ℝ (↑(s.erase p) : Set E)

/-- The sides of a triangle are segments between its vertices. -/
private lemma onSide_iff (hc : s.card = 3) :
    OnSide s x ↔ ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ x ∈ segment ℝ p q := by
  classical
  constructor
  · rintro ⟨v, hv, hx⟩
    obtain ⟨p, q, hne, he⟩ := Finset.card_eq_two.1
      (show (s.erase v).card = 2 by rw [Finset.card_erase_of_mem hv]; omega)
    rw [he, Finset.coe_pair, convexHull_pair] at hx
    exact ⟨p, Finset.mem_of_mem_erase (he.symm ▸ Finset.mem_insert_self p {q}), q,
      Finset.mem_of_mem_erase (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)),
      hne, hx⟩
  · rintro ⟨p, hp, q, hq, hne, hx⟩
    obtain ⟨v, hv, hvn⟩ : ∃ v ∈ s, v ∉ ({p, q} : Finset E) := by
      by_contra! hsub
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvn
    refine ⟨v, hv, convexHull_mono ?_ (by rwa [← convexHull_pair] at hx)⟩
    simp [insert_subset_iff, hp, hq, Ne.symm hvn.1, Ne.symm hvn.2]

/-- A point of two simplices is on a side of the one not in the other. -/
private lemma onSide_of_mem (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : ¬ s ⊆ t)
    (hxs : x ∈ convexHull ℝ (s : Set E)) (hxt : x ∈ convexHull ℝ (t : Set E)) : OnSide s x := by
  obtain ⟨p, hp, hpt⟩ := Finset.not_subset.1 hst
  refine ⟨p, hp, convexHull_mono (fun v hv => ?_) (K.inter_subset_convexHull hs ht ⟨hxs, hxt⟩)⟩
  exact Finset.mem_coe.2 (Finset.mem_erase.2
    ⟨fun e => hpt (e ▸ Finset.mem_coe.1 hv.2), Finset.mem_coe.1 hv.1⟩)

/-- A point of a triangle on an edge of the complex is on a side. -/
private lemma onSide_of_mem_edge {p q : E} (hs : s ∈ K.faces) (hc : s.card = 3)
    (hpq : {p, q} ∈ K.faces) (hxs : x ∈ convexHull ℝ (s : Set E)) (hx : x ∈ segment ℝ p q) :
    OnSide s x :=
  onSide_of_mem hs hpq (fun hsub => absurd (Finset.card_le_card hsub)
    (by have := Finset.card_le_two (a := p) (b := q); omega)) hxs
    (by rwa [Finset.coe_pair, convexHull_pair])

/-- A side of a triangle is an edge of the complex. -/
private lemma OnSide.exists_edge (hx : OnSide s x) (hs : s ∈ K.faces) (hc : s.card = 3) :
    ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ {p, q} ∈ K.faces ∧ x ∈ segment ℝ p q := by
  obtain ⟨p, hp, q, hq, hne, hx⟩ := (onSide_iff hc).1 hx
  exact ⟨p, hp, q, hq, hne, K.down_closed hs (Finset.insert_subset hp
    (Finset.singleton_subset_iff.2 hq)) (Finset.insert_nonempty _ _), hx⟩

/-- A point on a side is in the simplex. -/
private lemma OnSide.mem (hx : OnSide s x) : x ∈ convexHull ℝ (s : Set E) :=
  let ⟨p, _, hx⟩ := hx
  convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset p s)) hx

variable [FiniteDimensional ℝ E]

/-- A component of a trace with a point on a side is an arc with one other such point. -/
private lemma IsTransverseTo.exists_arc (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hs : s ∈ K.faces) (hc : s.card = 3) (h0 : f x = 0) (hx : OnSide s x) :
    ∃ y, y ≠ x ∧ y ∈ connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (s : Set E)) x ∧
      OnSide s y ∧ (∀ z ∈ connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (s : Set E)) x,
        OnSide s z → z = x ∨ z = y) ∧
      ∃ γ : C(I, E),
        range γ = connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (s : Set E)) x := by
  rcases hf.component hd hs hc ⟨h0, hx.mem⟩ with ⟨e, he⟩ | ⟨-, hno⟩
  · obtain ⟨r, hr⟩ := e.surjective ⟨x, mem_connectedComponentIn ⟨h0, hx.mem⟩⟩
    have hr01 : r.1 = 0 ∨ r.1 = 1 := (he r).1 (by rw [hr]; exact hx)
    let r' : Icc (0 : ℝ) 1 := ⟨1 - r.1, by rcases hr01 with h | h <;> simp [h]⟩
    have hne : r' ≠ r := fun h => by
      have := congrArg Subtype.val h
      rcases hr01 with h' | h' <;> simp [r', h'] at this
    refine ⟨e r', fun h => hne (e.injective (Subtype.ext (h.trans (congrArg Subtype.val hr).symm))),
      (e r').2, (he r').2 (by rcases hr01 with h | h <;> simp [r', h]), fun z hz hzs => ?_,
      ⟨fun u => e u, continuous_subtype_val.comp e.continuous⟩, ?_⟩
    · obtain ⟨u, hu⟩ := e.surjective ⟨z, hz⟩
      have hu01 : u.1 = 0 ∨ u.1 = 1 := (he u).1 (by rw [hu]; exact hzs)
      obtain rfl | rfl : u = r ∨ u = r' := by
        rcases hr01 with h | h <;> rcases hu01 with h' | h' <;>
          simp [Subtype.ext_iff, r', h, h']
      exacts [.inl ((congrArg Subtype.val hu).symm.trans (congrArg Subtype.val hr)),
        .inr (congrArg Subtype.val hu).symm]
    · ext z
      exact ⟨fun ⟨u, hu⟩ => hu ▸ (e u).2, fun hz => ⟨e.symm ⟨z, hz⟩, by simp⟩⟩
  · exact absurd hx fun ⟨p, hp, hxp⟩ => hno x (mem_connectedComponentIn ⟨h0, hx.mem⟩) p hp hxp

/-- A component of a trace off the sides is the range of a path. -/
private lemma IsTransverseTo.exists_circle (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hs : s ∈ K.faces) (hc : s.card = 3)
    (hx : x ∈ {z | f z = 0} ∩ convexHull ℝ (s : Set E))
    (hno : ∀ z ∈ connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (s : Set E)) x,
      ¬ OnSide s z) :
    ∃ γ : C(I, E),
      range γ = connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (s : Set E)) x := by
  rcases hf.component hd hs hc hx with ⟨e, he⟩ | ⟨⟨e⟩, -⟩
  · exact absurd ((he ⟨0, left_mem_Icc.2 zero_le_one⟩).2 (.inl rfl)) (hno _ (e _).2)
  · refine ⟨⟨fun u => e.symm (Circle.exp (2 * Real.pi * u)),
      continuous_subtype_val.comp (e.symm.continuous.comp (by fun_prop))⟩, ?_⟩
    ext z
    refine ⟨fun ⟨u, hu⟩ => hu ▸ (e.symm _).2, fun hz => ?_⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (e ⟨z, hz⟩)
    have hπ := Real.two_pi_pos
    refine ⟨⟨Int.fract (θ / (2 * Real.pi)),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_⟩
    have : Circle.exp (2 * Real.pi * Int.fract (θ / (2 * Real.pi))) = e ⟨z, hz⟩ := by
      rw [← hθ, Circle.exp_eq_exp]
      refine ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
      rw [Int.fract, mul_sub, mul_div_cancel₀ θ hπ.ne']
      push_cast
      ring
    simp [this]

omit [FiniteDimensional ℝ E] in
/-- The closed gap lies in the stage. -/
private lemma IsStageGap.subset_nonneg (hc : IsStageChain O h g n) (hj : j < n) {a b : E}
    (hg : IsStageGap K (fun i => h i ∘ φ) j a b) : segment ℝ a b ⊆ {z | 0 ≤ h j (φ z)} := by
  have hend : ∀ z, (h j (φ z) = 0 ∨ h (j + 1) (φ z) = 0) → 0 ≤ h j (φ z) := fun z hz =>
    hz.elim Eq.ge fun h0 =>
      (show 0 < h j (φ z) from hc.nested j hj (show 0 ≤ h (j + 1) (φ z) from h0.ge)).le
  rw [← insert_endpoints_openSegment]
  rintro z (rfl | rfl | hz)
  exacts [hend _ hg.2.2.1, hend _ hg.2.2.2.1, (hg.2.2.2.2 z hz).1.le]

omit [FiniteDimensional ℝ E] in
/-- The zeros in a closed gap are its ends. -/
private lemma IsStageGap.eq_or_eq {a b : E} (hg : IsStageGap K H j a b) (hx : x ∈ segment ℝ a b)
    (hz : H j x = 0 ∨ H (j + 1) x = 0) : x = a ∨ x = b := by
  rw [← insert_endpoints_openSegment] at hx
  rcases hx with rfl | rfl | hx
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd hz (not_or.2 ⟨(hg.2.2.2.2 x hx).1.ne', (hg.2.2.2.2 x hx).2.ne⟩)

/-- Two gaps with a common point are the same. -/
private lemma IsStageGap.eq_of_mem (hc : IsStageChain O h g n) (hm : IsMeshed K φ h n) (hj₀ : 1 ≤ j)
    (hj : j < n) (hv : ∀ v, {v} ∈ K.faces → ¬ (0 ≤ h j (φ v) ∧ h (j + 1) (φ v) ≤ 0)) {a b a' b' : E}
    (hg : IsStageGap K (fun i => h i ∘ φ) j a b) (hg' : IsStageGap K (fun i => h i ∘ φ) j a' b')
    (hx : x ∈ segment ℝ a b)
    (hx' : x ∈ segment ℝ a' b') : a' = a ∧ b' = b ∨ a' = b ∧ b' = a := by
  -- a common end
  have hend : ∀ {c d c' d'}, IsStageGap K (fun i => h i ∘ φ) j c d →
      IsStageGap K (fun i => h i ∘ φ) j c' d' → c = c' ∨ c = d' →
      c' = c ∧ d' = d ∨ c' = d ∧ d' = c := by
    intro c d c' d' hcd hcd' he
    obtain ⟨p, q, hne, hpq, hc', -⟩ := hcd.1
    have huniq := hc.existsUnique_gap hm hj₀ hj hv hpq hne hc' hcd.2.2.1
    rcases he with rfl | rfl
    · exact .inl ⟨rfl, huniq.unique hcd' hcd⟩
    · exact .inr ⟨huniq.unique hcd'.symm hcd, rfl⟩
  have hswap : ∀ {c d c' d' : E}, c' = d ∧ d' = c ∨ c' = c ∧ d' = d →
      c' = c ∧ d' = d ∨ c' = d ∧ d' = c := fun h => h.symm
  rw [← insert_endpoints_openSegment] at hx
  rcases hx with rfl | rfl | hxo
  · exact hend hg hg' (hg'.eq_or_eq hx' hg.2.2.1)
  · exact hswap (hend hg.symm hg' (hg'.eq_or_eq hx' hg.2.2.2.1))
  have hW := hg.2.2.2.2 x hxo
  rw [← insert_endpoints_openSegment] at hx'
  obtain hxo' : x ∈ openSegment ℝ a' b' := by
    rcases hx' with rfl | rfl | h'
    · exact absurd hg'.2.2.1 (not_or.2 ⟨hW.1.ne', hW.2.ne⟩)
    · exact absurd hg'.2.2.2.1 (not_or.2 ⟨hW.1.ne', hW.2.ne⟩)
    · exact h'
  -- both are on one edge
  obtain ⟨p, q, hne, hpq, ha, hb⟩ := hg.1
  obtain ⟨p', q', hne', hpq', ha', hb'⟩ := hg'.1
  have hxp : x ∈ segment ℝ p q := (convex_segment p q).openSegment_subset ha hb hxo
  have hxp' : x ∈ segment ℝ p' q' := (convex_segment p' q').openSegment_subset ha' hb' hxo'
  have hseg : segment ℝ p' q' = segment ℝ p q := by
    suffices ({p, q} : Finset E) = {p', q'} by
      rw [← convexHull_pair, ← convexHull_pair, ← Finset.coe_pair, ← Finset.coe_pair, this]
    refine Finset.eq_of_subset_of_card_le ?_ (by simp [hne, hne'])
    by_contra hsub
    obtain ⟨v, hv', hxv⟩ := onSide_of_mem hpq hpq' hsub
      (by rwa [Finset.coe_pair, convexHull_pair]) (by rwa [Finset.coe_pair, convexHull_pair])
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show (({p, q} : Finset E).erase v).card = 1 by
      rw [Finset.card_erase_of_mem hv', Finset.card_pair hne])
    rw [hw, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hxv
    exact hv w (K.down_closed hpq (hw ▸ Finset.erase_subset v _) (Finset.singleton_nonempty w))
      (hxv ▸ ⟨hW.1.le, hW.2.le⟩)
  rw [hseg] at ha' hb'
  rw [segment_eq_image_lineMap] at ha hb ha' hb'
  obtain ⟨r, -, rfl⟩ := ha
  obtain ⟨r', -, rfl⟩ := hb
  obtain ⟨u, -, rfl⟩ := ha'
  obtain ⟨u', -, rfl⟩ := hb'
  -- in the coordinate the two open intervals have a common point, so a common left end
  have key : ∀ {r r' u u' : ℝ},
      IsStageGap K (fun i => h i ∘ φ) j (AffineMap.lineMap p q r) (AffineMap.lineMap p q r') →
      IsStageGap K (fun i => h i ∘ φ) j (AffineMap.lineMap p q u) (AffineMap.lineMap p q u') →
      r < r' → u < u' →
      x ∈ openSegment ℝ (AffineMap.lineMap p q r) (AffineMap.lineMap p q r') →
      x ∈ openSegment ℝ (AffineMap.lineMap p q u) (AffineMap.lineMap p q u') → ¬ r < u := by
    intro r r' u u' h1 h2 hr hu hx1 hx2 hlt
    rw [openSegment_lineMap p q hr] at hx1
    rw [openSegment_lineMap p q hu] at hx2
    obtain ⟨v, hv, hvx⟩ := hx1
    obtain ⟨v', hv', hvx'⟩ := hx2
    obtain rfl : v = v' := AffineMap.lineMap_injective ℝ hne (hvx.trans hvx'.symm)
    have := h1.2.2.2.2 (AffineMap.lineMap p q u) (openSegment_lineMap p q hr ▸
      mem_image_of_mem _ ⟨hlt, hv'.1.trans hv.2⟩)
    rcases h2.2.2.1 with h0 | h0
    exacts [this.1.ne' h0, this.2.ne h0]
  have hsame : ∀ {r r' u u' : ℝ},
      IsStageGap K (fun i => h i ∘ φ) j (AffineMap.lineMap p q r) (AffineMap.lineMap p q r') →
      IsStageGap K (fun i => h i ∘ φ) j (AffineMap.lineMap p q u) (AffineMap.lineMap p q u') →
      r < r' → u < u' →
      x ∈ openSegment ℝ (AffineMap.lineMap p q r) (AffineMap.lineMap p q r') →
      x ∈ openSegment ℝ (AffineMap.lineMap p q u) (AffineMap.lineMap p q u') →
      AffineMap.lineMap p q r = AffineMap.lineMap p q u := fun h1 h2 h3 h4 h5 h6 =>
    congrArg _ (le_antisymm (not_lt.1 (key h2 h1 h4 h3 h6 h5)) (not_lt.1 (key h1 h2 h3 h4 h5 h6)))
  have hr : r ≠ r' := fun e => hg.2.1 (by rw [e])
  have hu : u ≠ u' := fun e => hg'.2.1 (by rw [e])
  have hxo₂ : x ∈ openSegment ℝ (AffineMap.lineMap p q r') (AffineMap.lineMap p q r) := by
    rwa [openSegment_symm]
  have hxo₂' : x ∈ openSegment ℝ (AffineMap.lineMap p q u') (AffineMap.lineMap p q u) := by
    rwa [openSegment_symm]
  rcases hr.lt_or_gt with h1 | h1 <;> rcases hu.lt_or_gt with h2 | h2
  · exact hend hg hg' (.inl (hsame hg hg' h1 h2 hxo hxo'))
  · exact hend hg hg' (.inr (hsame hg hg'.symm h1 h2 hxo hxo₂'))
  · exact hswap (hend hg.symm hg' (.inl (hsame hg.symm hg' h1 h2 hxo₂ hxo')))
  · exact hswap (hend hg.symm hg' (.inr (hsame hg.symm hg'.symm h1 h2 hxo₂ hxo₂')))

/-- A gap in the strip `P`, leading from the side `A` to the side `B`, which are on the next
edge. -/
private def IsSideGap (K : SimplicialComplex ℝ E) (H : ℕ → E → ℝ) (j : ℕ) (P A B : Set E)
    (e f : E) : Prop :=
  IsStageGap K H j e f ∧ segment ℝ e f ⊆ P ∧ H (j + 1) e = 0 ∧ e ∈ A ∧
    (H (j + 1) f = 0 → f ∈ B) ∧ (H (j + 1) f ≠ 0 → e ∈ B)

/-- A strip of the stage in the triangle `s`: arcs and gaps. -/
private structure IsStrip (K : SimplicialComplex ℝ E) (H : ℕ → E → ℝ) (ψ : E → Circle)
    (j : ℕ) (s : Finset E) (P A B : Set E) : Prop where
  isClosed : IsClosed P
  subset : P ⊆ convexHull ℝ (s : Set E) ∩ {z | 0 ≤ H j z}
  exists_lift : ∃ L : E → ℝ, ContinuousOn L P ∧ ∀ z ∈ P, Circle.exp (L z) = ψ z
  left : IsPreconnected A ∧ A ⊆ P ∩ {z | H (j + 1) z = 0}
  right : IsPreconnected B ∧ B ⊆ P ∩ {z | H (j + 1) z = 0}
  cases : ∀ z ∈ P, (∃ e f, IsSideGap K H j P A B e f ∧ z ∈ segment ℝ e f) ∨
    (¬ OnSide s z ∧ ∃ i, (i = j ∨ i = j + 1) ∧ H i z = 0 ∧
      connectedComponentIn ({w | H i w = 0} ∩ convexHull ℝ (s : Set E)) z ⊆ P ∧
      ∃ w ∈ connectedComponentIn ({w | H i w = 0} ∩ convexHull ℝ (s : Set E)) z, OnSide s w)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Only one of two successive edges passes through a point. -/
private lemma IsStageChain.index_eq (hc : IsStageChain O h g n) (hj : j < n) {i k : ℕ}
    (hi : i = j ∨ i = j + 1) (hk : k = j ∨ k = j + 1) (h1 : h i (φ x) = 0) (h2 : h k (φ x) = 0) :
    i = k := by
  have := hc.disjoint_edge (Nat.lt_succ_self j) hj
  rcases hi with rfl | rfl <;> rcases hk with rfl | rfl
  exacts [rfl, absurd h2 (disjoint_left.1 this h1), absurd h1 (disjoint_left.1 this h2), rfl]

omit [FiniteDimensional ℝ E] in
/-- The other end of a gap at a side is on the same side. -/
private lemma IsStageGap.onSide (hH : ∀ i ∈ Finset.Icc 1 n, IsTransverseTo K (H i)) (hj₀ : 1 ≤ j)
    (hj : j < n) (hs : s ∈ K.faces) (hc : s.card = 3) {a b : E} (hg : IsStageGap K H j a b)
    (ha : OnSide s a) : OnSide s b := by
  obtain ⟨p, hp, q, hq, hne, hpq, hap⟩ := ha.exists_edge hs hc
  obtain ⟨p', q', hne', hpq', hap', hbp'⟩ := hg.1
  obtain ⟨i, hi, h0⟩ : ∃ i ∈ Finset.Icc 1 n, H i a = 0 := by
    rcases hg.2.2.1 with h0 | h0
    exacts [⟨j, Finset.mem_Icc.2 ⟨hj₀, hj.le⟩, h0⟩, ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, hj⟩, h0⟩]
  have he := (hH i hi).pair_eq hpq hne hpq' hne' hap hap' h0
  refine (onSide_iff hc).2 ⟨p, hp, q, hq, hne, ?_⟩
  rw [← convexHull_pair, ← Finset.coe_pair, he, Finset.coe_pair, convexHull_pair]
  exact hbp'

/-- At each end on the next edge there is a strip, which holds the arc from the other end of the
gap. -/
private lemma IsStageChain.exists_strip (hc : IsStageChain O h g n)
    (hKO : φ '' K.space ⊆ O) (hm : IsMeshed K φ h n) (hj₀ : 1 ≤ j) (hj : j < n)
    (hp : IsPlainStage K (fun i => h i ∘ φ) j) (hs : s ∈ K.faces)
    (hc3 : s.card = 3) {a : E} (ha : h (j + 1) (φ a) = 0) (has : OnSide s a) :
    ∃ P A B, IsStrip K (fun i => h i ∘ φ) (g j ∘ φ) j s P A B ∧
      ∀ b, IsStageGap K (fun i => h i ∘ φ) j a b → h j (φ b) = 0 →
        connectedComponentIn ({w | h j (φ w) = 0} ∩ convexHull ℝ (s : Set E)) b ⊆ P := by
  set H : ℕ → E → ℝ := fun i => h i ∘ φ
  have htr : ∀ i, i = j ∨ i = j + 1 → IsTransverseTo K (H i) ∧ IsSmoothNear K (H i) := fun i hi =>
    ⟨hm.isTransverseTo i (Finset.mem_Icc.2 ⟨by omega, by omega⟩), hm.isSmoothNear hc (by omega)⟩
  obtain ⟨p, -, q, -, hne, hpq, hap⟩ := has.exists_edge hs hc3
  obtain ⟨b, hab, huniq⟩ := hc.existsUnique_gap hm hj₀ hj hp.1 hpq hne hap (.inr ha)
  obtain ⟨k, hk, hkb⟩ : ∃ k, (k = j ∨ k = j + 1) ∧ H k b = 0 := by
    rcases hab.2.2.2.1 with h0 | h0
    exacts [⟨j, .inl rfl, h0⟩, ⟨j + 1, .inr rfl, h0⟩]
  have hbs := hab.onSide hm.isTransverseTo hj₀ hj hs hc3 has
  obtain ⟨a', haa', ha', has', haends, γ, hγ⟩ :=
    (htr _ (.inr rfl)).1.exists_arc (htr _ (.inr rfl)).2 hs hc3 ha has
  obtain ⟨b', hbb', hb', hbs', hbends, δ, hδ⟩ := (htr k hk).1.exists_arc (htr k hk).2 hs hc3 hkb hbs
  set Ca := connectedComponentIn ({w | H (j + 1) w = 0} ∩ convexHull ℝ (s : Set E)) a
  set Cb := connectedComponentIn ({w | H k w = 0} ∩ convexHull ℝ (s : Set E)) b
  have hpart : ∀ {i : ℕ} {c c' : E}, OnSide s c → OnSide s c' → c' ≠ c →
      c' ∈ connectedComponentIn ({w | H i w = 0} ∩ convexHull ℝ (s : Set E)) c →
      ArePartners H i s c c' := fun h1 h2 h3 h4 =>
    ⟨h3.symm, h4, (onSide_iff hc3).1 h1, (onSide_iff hc3).1 h2⟩
  have hab' : IsStageGap K H j a' b' := hp.2 s hs hc3 a b hab (j + 1) k a' b' (.inr rfl) hk
    (hpart has has' haa' ha') (hpart hbs hbs' hbb' hb')
  set P := Ca ∪ segment ℝ a b ∪ Cb ∪ segment ℝ a' b'
  have hCaZ : Ca ⊆ _ := connectedComponentIn_subset _ _
  have hCbZ : Cb ⊆ _ := connectedComponentIn_subset _ _
  have haC : a ∈ Ca := mem_connectedComponentIn ⟨ha, has.mem⟩
  have hbC : b ∈ Cb := mem_connectedComponentIn ⟨hkb, hbs.mem⟩
  have hCaP : Ca ⊆ P := fun z hz => .inl (.inl (.inl hz))
  have hCbP : Cb ⊆ P := fun z hz => .inl (.inr hz)
  have habP : segment ℝ a b ⊆ P := fun z hz => .inl (.inl (.inr hz))
  have hab'P : segment ℝ a' b' ⊆ P := fun z hz => .inr hz
  have hsub : P ⊆ convexHull ℝ (s : Set E) ∩ {z | 0 ≤ H j z} := by
    have hnn : ∀ z, ∀ i, (i = j ∨ i = j + 1) → H i z = 0 → 0 ≤ H j z := by
      rintro z i (rfl | rfl) h0
      exacts [h0.ge, (show 0 < H j z from hc.nested j hj h0.ge).le]
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
    · exact fun z hz => ⟨(hCaZ hz).2, hnn z _ (.inr rfl) (hCaZ hz).1⟩
    · exact subset_inter ((convex_convexHull ℝ _).segment_subset has.mem hbs.mem)
        (hab.subset_nonneg hc hj)
    · exact fun z hz => ⟨(hCbZ hz).2, hnn z k hk (hCbZ hz).1⟩
    · exact subset_inter ((convex_convexHull ℝ _).segment_subset has'.mem hbs'.mem)
        (hab'.subset_nonneg hc hj)
  have hconn : IsConnected P := by
    refine (IsConnected.union ⟨a, haC, left_mem_segment ℝ a b⟩ ?_ ?_ |>.union ?_ ?_).union ?_ ?_
    · exact isConnected_connectedComponentIn_iff.2 ⟨ha, has.mem⟩
    · exact (convex_segment a b).isConnected ⟨a, left_mem_segment ℝ a b⟩
    · exact ⟨b, .inr (right_mem_segment ℝ a b), hbC⟩
    · exact isConnected_connectedComponentIn_iff.2 ⟨hkb, hbs.mem⟩
    · exact ⟨a', .inl (.inl ha'), left_mem_segment ℝ a' b'⟩
    · exact (convex_segment a' b').isConnected ⟨a', left_mem_segment ℝ a' b'⟩
  let line : E → E → C(I, E) := fun c d => ⟨fun u => AffineMap.lineMap c d (u : ℝ),
    AffineMap.lineMap_continuous.comp continuous_subtype_val⟩
  have hline : ∀ c d, range (line c d) = segment ℝ c d := fun c d => by
    rw [segment_eq_image_lineMap, image_eq_range]
    rfl
  have hrange : (⋃ i, range (![γ, line a b, δ, line a' b'] i)) = P := by
    ext z
    simp only [mem_iUnion, Fin.exists_fin_succ, P, mem_union, or_assoc]
    simp [hγ, hδ, hline]
  have hPc : IsClosed P :=
    hrange ▸ isClosed_iUnion_of_finite fun i => (isCompact_range (map_continuous _)).isClosed
  have hlift : ∃ L : E → ℝ, ContinuousOn L P ∧ ∀ z ∈ P, Circle.exp (L z) = g j (φ z) := by
    have hP' : ∀ i, range (![γ, line a b, δ, line a' b'] i) ⊆ P := fun i =>
      (subset_iUnion _ i).trans hrange.subset
    rw [← hrange]
    exact hc.exists_lift_iUnion_paths hj (convex_convexHull ℝ (s : Set E))
      (hm.isMesh.isSmoothComplex.continuousOn.mono (K.convexHull_subset_space hs))
      (fun z hz => hKO (mem_image_of_mem φ (K.convexHull_subset_space hs hz))) _
      (hrange.symm ▸ hconn)
      (fun i => (hP' i).trans (hsub.trans inter_subset_left))
      fun i => (hP' i).trans (hsub.trans inter_subset_right)
  obtain ⟨B, hBc, hBsub, hB, hB'⟩ : ∃ B, IsPreconnected B ∧
      B ⊆ P ∩ {z | H (j + 1) z = 0} ∧ ((H (j + 1) b = 0 → b ∈ B) ∧ (H (j + 1) b ≠ 0 → a ∈ B)) ∧
      ((H (j + 1) b' = 0 → b' ∈ B) ∧ (H (j + 1) b' ≠ 0 → a' ∈ B)) := by
    rcases hk with rfl | rfl
    · have hoff : ∀ z ∈ Cb, H (k + 1) z ≠ 0 := fun z hz h0 =>
        absurd (hc.index_eq hj (.inl rfl) (.inr rfl) (hCbZ hz).1 h0) (by omega)
      exact ⟨Ca, isPreconnected_connectedComponentIn, fun z hz => ⟨hCaP hz, (hCaZ hz).1⟩,
        ⟨fun h0 => absurd h0 (hoff b hbC), fun _ => haC⟩,
        ⟨fun h0 => absurd h0 (hoff b' hb'), fun _ => ha'⟩⟩
    · exact ⟨Cb, isPreconnected_connectedComponentIn, fun z hz => ⟨hCbP hz, (hCbZ hz).1⟩,
        ⟨fun _ => hbC, fun h0 => absurd hkb h0⟩,
        ⟨fun _ => hb', fun h0 => absurd (hCbZ hb').1 h0⟩⟩
  have hga : IsSideGap K H j P Ca B a b := ⟨hab, habP, ha, haC, hB⟩
  have hga' : IsSideGap K H j P Ca B a' b' := ⟨hab', hab'P, (hCaZ ha').1, ha', hB'⟩
  refine ⟨P, Ca, B, ⟨hPc, hsub, hlift, ⟨isPreconnected_connectedComponentIn,
    fun z hz => ⟨hCaP hz, (hCaZ hz).1⟩⟩, ⟨hBc, hBsub⟩, ?_⟩, fun c hc' hjc => ?_⟩
  · rintro z (((hz | hz) | hz) | hz)
    · by_cases hzs : OnSide s z
      · rcases haends z hz hzs with rfl | rfl
        exacts [.inl ⟨_, _, hga, left_mem_segment ℝ _ _⟩, .inl ⟨_, _, hga', left_mem_segment ℝ _ _⟩]
      · refine .inr ⟨hzs, j + 1, .inr rfl, (hCaZ hz).1, ?_⟩
        rw [← connectedComponentIn_eq hz]
        exact ⟨hCaP, a, haC, has⟩
    · exact .inl ⟨a, b, hga, hz⟩
    · by_cases hzs : OnSide s z
      · rcases hbends z hz hzs with rfl | rfl
        exacts [.inl ⟨_, _, hga, right_mem_segment ℝ _ _⟩,
          .inl ⟨_, _, hga', right_mem_segment ℝ _ _⟩]
      · refine .inr ⟨hzs, k, hk, (hCbZ hz).1, ?_⟩
        rw [← connectedComponentIn_eq hz]
        exact ⟨hCbP, b, hbC, hbs⟩
    · exact .inl ⟨a', b', hga', hz⟩
  · obtain rfl := huniq c hc'
    obtain rfl := hc.index_eq hj (.inl rfl) hk hjc hkb
    exact hCbP

omit [FiniteDimensional ℝ E] in
/-- A zero in a strip is on a side of its triangle only at the end of a gap. -/
private lemma IsStrip.exists_gap {ψ : E → Circle} {P A B : Set E}
    (hP : IsStrip K H ψ j s P A B) (hz : x ∈ P) (hs : OnSide s x) :
    ∃ e f, IsSideGap K H j P A B e f ∧ x ∈ segment ℝ e f :=
  (hP.cases x hz).resolve_right fun h' => h'.1 hs

omit [FiniteDimensional ℝ E] in
/-- A zero of the two edges in a gap of a strip is on a side of each triangle through it. -/
private lemma IsSideGap.onSide_of_zero {P A B : Set E} {e f : E}
    (hg : IsSideGap K H j P A B e f) (hx : x ∈ segment ℝ e f) (hs : s ∈ K.faces) (hc : s.card = 3)
    (hxs : x ∈ convexHull ℝ (s : Set E)) : OnSide s x := by
  obtain ⟨p, q, -, hpq, he, hf⟩ := hg.1.1
  exact onSide_of_mem_edge hs hc hpq hxs ((convex_segment p q).segment_subset he hf hx)

/-- Two strips share with each of their common points a gap and a way to it. -/
private lemma IsStrip.meet {ψ : E → Circle} {P A B P' A' B' : Set E}
    (hc : IsStageChain O h g n) (hm : IsMeshed K φ h n) (hj₀ : 1 ≤ j) (hj : j < n)
    (hv : ∀ v, {v} ∈ K.faces → ¬ (0 ≤ h j (φ v) ∧ h (j + 1) (φ v) ≤ 0)) (hs : s ∈ K.faces)
    (hs3 : s.card = 3) (ht : t ∈ K.faces) (ht3 : t.card = 3)
    (hP : IsStrip K (fun i => h i ∘ φ) ψ j s P A B)
    (hP' : IsStrip K (fun i => h i ∘ φ) ψ j t P' A' B') (hx : x ∈ P ∩ P') :
    ∃ J ⊆ P ∩ P', IsPreconnected J ∧ x ∈ J ∧
      ((J ∩ (A ∩ A')).Nonempty ∧ (J ∩ (B ∩ B')).Nonempty ∨
        (J ∩ (A ∩ B')).Nonempty ∧ (J ∩ (B ∩ A')).Nonempty) := by
  set H : ℕ → E → ℝ := fun i => h i ∘ φ
  obtain ⟨J₀, z, e, f, e', f', hJ, hJc, hxJ, hzJ, hg, hze, hg', hze'⟩ :
      ∃ J₀ z e f e' f', J₀ ⊆ P ∩ P' ∧ IsPreconnected J₀ ∧ x ∈ J₀ ∧ z ∈ J₀ ∧
        IsSideGap K H j P A B e f ∧ z ∈ segment ℝ e f ∧
        IsSideGap K H j P' A' B' e' f' ∧ z ∈ segment ℝ e' f' := by
    rcases hP.cases x hx.1 with ⟨e, f, hg, he⟩ | ⟨hside, i, hi, hi0, hiP, w, hw, hws⟩ <;>
      rcases hP'.cases x hx.2 with ⟨e', f', hg', he'⟩ | ⟨hside', k, hk, hk0, hkP, -⟩
    · exact ⟨{x}, x, e, f, e', f', singleton_subset_iff.2 hx, isPreconnected_singleton, rfl, rfl,
        hg, he, hg', he'⟩
    · exact absurd (hg.onSide_of_zero he ht ht3 (hP'.subset hx.2).1) hside'
    · exact absurd (hg'.onSide_of_zero he' hs hs3 (hP.subset hx.1).1) hside
    · obtain rfl := hc.index_eq hj hi hk hi0 hk0
      obtain rfl : s = t := by
        refine Finset.eq_of_subset_of_card_le ?_ (by omega)
        by_contra hsub
        exact hside (onSide_of_mem hs ht hsub (hP.subset hx.1).1 (hP'.subset hx.2).1)
      obtain ⟨e, f, hg, he⟩ := hP.exists_gap (hiP hw) hws
      obtain ⟨e', f', hg', he'⟩ := hP'.exists_gap (hkP hw) hws
      exact ⟨_, w, e, f, e', f', subset_inter hiP hkP, isPreconnected_connectedComponentIn,
        mem_connectedComponentIn ⟨hi0, (hP.subset hx.1).1⟩, hw, hg, he, hg', he'⟩
  have hsame := hg.1.eq_of_mem hc hm hj₀ hj hv hg'.1 hze hze'
  have hseg : segment ℝ e f ⊆ P' := by
    rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hg'.2.1, by rw [segment_symm]; exact hg'.2.1]
  have heJ : ∀ y ∈ segment ℝ e f, y ∈ J₀ ∪ segment ℝ e f := fun y hy => .inr hy
  refine ⟨J₀ ∪ segment ℝ e f, union_subset hJ (subset_inter hg.2.1 hseg),
    hJc.union z hzJ hze (convex_segment e f).isPreconnected, .inl hxJ, ?_⟩
  obtain ⟨-, -, he1, heA, hfB, heB⟩ := hg
  obtain ⟨-, -, he1', heA', hfB', heB'⟩ := hg'
  rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine .inl ⟨⟨_, heJ _ (left_mem_segment ℝ _ _), heA, heA'⟩, ?_⟩
    by_cases hf : H (j + 1) f' = 0
    exacts [⟨_, heJ _ (right_mem_segment ℝ _ _), hfB hf, hfB' hf⟩,
      ⟨_, heJ _ (left_mem_segment ℝ _ _), heB hf, heB' hf⟩]
  · exact .inr ⟨⟨_, heJ _ (left_mem_segment ℝ _ _), heA, hfB' he1⟩,
      ⟨_, heJ _ (right_mem_segment ℝ _ _), hfB he1', heA'⟩⟩

omit [DecidableEq E] in
/-- The components of the trace in a tetrahedron are finitely many and closed. -/
private lemma IsTransverseTo.finite_pieces (hf : IsTransverseTo K f)
    (hd : IsSmoothNear K f) (hT : T ∈ K.faces) :
    (connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (T : Set E)) ''
      ({z | f z = 0} ∩ convexHull ℝ (T : Set E))).Finite := by
  set Z := {z | f z = 0} ∩ convexHull ℝ (T : Set E)
  have hZ : IsCompact Z := by
    refine (T.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).of_isClosed_subset ?_ inter_subset_right
    rw [show Z = convexHull ℝ (T : Set E) ∩ f ⁻¹' {0} from inter_comm _ _]
    exact (hd.continuousOn.mono (K.convexHull_subset_space hT)).preimage_isClosed_of_isClosed
      (T.finite_toSet.isClosed_convexHull ℝ) isClosed_singleton
  obtain ⟨F, hFZ, hF⟩ := hZ.elim_nhds_subcover (fun y => {z | z ∈ Z →
    z ∈ connectedComponentIn Z y}) fun y hy =>
      hf.eventually_mem_connectedComponentIn hd hT hy
  refine (F.finite_toSet.image (connectedComponentIn Z)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hF hz)
  exact ⟨y, hy, connectedComponentIn_eq (hzy hz)⟩

/-- If a stage holds no vertex and its strips lead from gap to gap, then some gap has neither end
on the next edge. -/
theorem IsStageChain.exists_gap_off_next_edge [T2Space N]
    [IsManifold (𝓡 3) ∞ N] (hc : IsStageChain O h g n) (hKO : φ '' K.space ⊆ O)
    (hm : IsMeshed K φ h n) (hD : HasDiscPieces K (fun i => h i ∘ φ) n) (hj₀ : 1 ≤ j) (hj : j < n)
    (hp : IsPlainStage K (fun i => h i ∘ φ) j) :
    ∃ a b, IsStageGap K (fun i => h i ∘ φ) j a b ∧ h (j + 1) (φ a) ≠ 0 ∧ h (j + 1) (φ b) ≠ 0 := by
  classical
  set H : ℕ → E → ℝ := fun i => h i ∘ φ
  by_contra! hend
  have htr : ∀ i, i = j ∨ i = j + 1 → IsTransverseTo K (H i) ∧ IsSmoothNear K (H i) := fun i hi =>
    ⟨hm.isTransverseTo i (Finset.mem_Icc.2 ⟨by omega, by omega⟩), hm.isSmoothNear hc (by omega)⟩
  have hφc : ContinuousOn φ K.space := hm.isMesh.isSmoothComplex.continuousOn
  obtain ⟨θ, hθ, hθg⟩ := hc.exists_lift_succ j hj
  -- the strips
  let I₀ : Set (Finset E × E) :=
    {u | u.1 ∈ K.faces ∧ u.1.card = 3 ∧ H (j + 1) u.2 = 0 ∧ OnSide u.1 u.2}
  have hI₀ : I₀.Finite := by
    refine (hm.finite.prod ((hm.finite.inter_of_left {e | e.card = 2}).biUnion (t := fun e =>
      {z | H (j + 1) z = 0} ∩ convexHull ℝ (e : Set E)) fun e he =>
        (htr _ (.inr rfl)).1.finite_edge (htr _ (.inr rfl)).2 he.1 he.2)).subset ?_
    rintro ⟨s, a⟩ ⟨hs, hs3, ha, hsa⟩
    obtain ⟨p, -, q, -, hne, hpq, hap⟩ := hsa.exists_edge hs hs3
    exact ⟨hs, mem_iUnion₂.2 ⟨{p, q}, ⟨hpq, Finset.card_pair hne⟩, ha,
      by rwa [Finset.coe_pair, convexHull_pair]⟩⟩
  have : Finite I₀ := hI₀.to_subtype
  choose P A B hP hPj using fun u : I₀ =>
    hc.exists_strip hKO hm hj₀ hj hp u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2
  have hPK : ∀ u, P u ⊆ K.space := fun u z hz =>
    K.convexHull_subset_space u.2.1 ((hP u).subset hz).1
  obtain ⟨θ₁, hθ₁, hθ₁g⟩ := exists_circleLift_iUnion_strips (g := g j ∘ φ) (P := P) (A := A)
    (B := B) (S := {z ∈ K.space | H (j + 1) z = 0}) (θ := θ ∘ φ)
    ((hc.continuousOn j hj).comp (hφc.mono (iUnion_subset hPK)) fun z hz => by
      obtain ⟨u, hu⟩ := mem_iUnion.1 hz
      exact ((hP u).subset hu).2)
    (hθ.comp (hφc.mono fun z hz => hz.1) fun z hz => (show h (j + 1) (φ z) = 0 from hz.2).ge)
    (fun z hz => hθg (φ z) (show h (j + 1) (φ z) = 0 from hz.2).ge)
    (fun u => (hP u).isClosed) (fun u => (hP u).exists_lift)
    (fun u => (hP u).left.1) (fun u => (hP u).right.1)
    (fun u z hz => ⟨((hP u).left.2 hz).1, hPK u ((hP u).left.2 hz).1, ((hP u).left.2 hz).2⟩)
    (fun u z hz => ⟨((hP u).right.2 hz).1, hPK u ((hP u).right.2 hz).1, ((hP u).right.2 hz).2⟩)
    fun u v z hz =>
      (hP u).meet hc hm hj₀ hj hp.1 u.2.1 u.2.2.1 v.2.1 v.2.2.1 (hP v) hz
  -- the circles
  let Z : Finset E → Set E := fun s => {z | H j z = 0} ∩ convexHull ℝ (s : Set E)
  let 𝒞 : Set (Set E) := ⋃ s ∈ {s ∈ K.faces | s.card = 3},
    {C ∈ connectedComponentIn (Z s) '' Z s | ∀ z ∈ C, ¬ OnSide s z}
  have h𝒞 : 𝒞.Finite := (hm.finite.subset fun s hs => hs.1).biUnion fun s hs =>
    ((htr j (.inl rfl)).1.finite_components (htr j (.inl rfl)).2 hs.1 hs.2).subset fun C hC => hC.1
  have : Finite 𝒞 := h𝒞.to_subtype
  have hcirc : ∀ C : 𝒞, ∃ s ∈ K.faces, s.card = 3 ∧ ∃ z ∈ Z s,
      connectedComponentIn (Z s) z = C ∧ (∀ w ∈ (C : Set E), ¬ OnSide s w) ∧
      ∃ γ : C(I, E), range γ = C := fun C => by
    obtain ⟨s, hs, ⟨z, hz, hzC⟩, hno⟩ := mem_iUnion₂.1 C.2
    refine ⟨s, hs.1, hs.2, z, hz, hzC, hno, ?_⟩
    rw [← hzC]
    exact (htr j (.inl rfl)).1.exists_circle (htr j (.inl rfl)).2 hs.1 hs.2 hz (hzC ▸ hno)
  have hcirc2 : ∀ C : 𝒞, ∃ s ∈ K.faces, s.card = 3 ∧ ∀ y ∈ (C : Set E),
      y ∈ Z s ∧ ¬ OnSide s y ∧ connectedComponentIn (Z s) y = C := fun C => by
    obtain ⟨s, hs, hs3, z, hz, hzC, hno, -⟩ := hcirc C
    refine ⟨s, hs, hs3, fun y hy => ?_⟩
    have hy' : y ∈ connectedComponentIn (Z s) z := hzC.symm ▸ hy
    exact ⟨connectedComponentIn_subset _ _ hy', hno y hy, (connectedComponentIn_eq hy').symm.trans
      hzC⟩
  set U₀ := ⋃ u, P u
  have hU₀ : IsClosed U₀ := isClosed_iUnion_of_finite fun u => (hP u).isClosed
  have hdisj : ∀ C : 𝒞, (C : Set E) ∩ U₀ = ∅ := fun C => by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨s, hs, hs3, hC⟩ := hcirc2 C
    obtain ⟨hyZ, hyno, hyC⟩ := hC y hy.1
    obtain ⟨u, hu⟩ := mem_iUnion.1 hy.2
    rcases (hP u).cases y hu with ⟨e, f, hg, he⟩ | ⟨hside, i, hi, hi0, -, w, hw, hws⟩
    · exact hyno (hg.onSide_of_zero he hs hs3 hyZ.2)
    · obtain rfl := hc.index_eq hj (.inl rfl) hi hyZ.1 hi0
      have : s = u.1.1 := by
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [u.2.2.1, hs3])
        by_contra hsub
        exact hyno (onSide_of_mem hs u.2.1 hsub hyZ.2 ((hP u).subset hu).1)
      subst this
      exact (hC w (hyC ▸ hw)).2.1 hws
  obtain ⟨θ₂, hθ₂, hθ₂g, -⟩ := exists_circleLift_union_cells (ι := 𝒞) hU₀ hθ₁ hθ₁g
    (Q := Subtype.val) (fun C => by
      obtain ⟨s, -, -, z, -, -, -, γ, hγ⟩ := hcirc C
      exact hγ ▸ (isCompact_range γ.continuous).isClosed)
    (fun C => by
      obtain ⟨s, hs, -, z, hz, hzC, -, γ, hγ⟩ := hcirc C
      have hun : (⋃ _ : Unit, range γ) = (C : Set E) := by rw [iUnion_const, hγ]
      have hsub : range γ ⊆ Z s := by
        rw [hγ, ← hzC]
        exact connectedComponentIn_subset _ _
      rw [← hun]
      exact hc.exists_lift_iUnion_paths hj (convex_convexHull ℝ (s : Set E))
        (hφc.mono (K.convexHull_subset_space hs))
        (fun z hz => hKO (mem_image_of_mem φ (K.convexHull_subset_space hs hz)))
        (fun _ : Unit => γ)
        (by rw [hun, ← hzC]; exact isConnected_connectedComponentIn_iff.2 hz)
        (fun _ => hsub.trans inter_subset_right) fun _ y hy => (hsub hy).1.ge)
    (fun C => by simp [hdisj C, isPreconnected_empty])
    fun C C' hne y hy => by
      refine absurd (Subtype.ext ?_) hne
      obtain ⟨s, hs, hs3, hC⟩ := hcirc2 C
      obtain ⟨s', hs', hs3', hC'⟩ := hcirc2 C'
      obtain ⟨⟨-, hys⟩, hyno, hyC⟩ := hC y hy.1
      obtain ⟨⟨-, hys'⟩, -, hyC'⟩ := hC' y hy.2
      have : s = s' := by
        refine Finset.eq_of_subset_of_card_le ?_ (by omega)
        by_contra hsub
        exact hyno (onSide_of_mem hs hs' hsub hys hys')
      subst this
      exact hyC.symm.trans hyC'
  set U := U₀ ∪ ⋃ C : 𝒞, (C : Set E)
  have hU : IsClosed U := hU₀.union (isClosed_iUnion_of_finite fun C => by
    obtain ⟨s, -, -, z, -, -, -, γ, hγ⟩ := hcirc C
    exact hγ ▸ (isCompact_range γ.continuous).isClosed)
  -- `U` holds the trace on every triangle and is in the triangles
  have hcover : ∀ s ∈ K.faces, s.card = 3 → Z s ⊆ U := by
    intro s hs hs3 z hz
    by_cases hside : ∃ w ∈ connectedComponentIn (Z s) z, OnSide s w
    · obtain ⟨w, hw, hws⟩ := hside
      have hw0 : H j w = 0 := (connectedComponentIn_subset _ _ hw).1
      obtain ⟨p, -, q, -, hne, hpq, hwp⟩ := hws.exists_edge hs hs3
      obtain ⟨b, hwb, -⟩ : ∃! b, IsStageGap K H j w b :=
        hc.existsUnique_gap hm hj₀ hj hp.1 hpq hne hwp (.inl hw0)
      have hb : H (j + 1) b = 0 := hend w b hwb fun h0 =>
        absurd (hc.index_eq hj (.inl rfl) (.inr rfl) hw0 h0) (by omega)
      refine .inl (mem_iUnion.2 ⟨⟨(s, b), hs, hs3, hb,
        hwb.onSide hm.isTransverseTo hj₀ hj hs hs3 hws⟩, ?_⟩)
      refine hPj _ w hwb.symm hw0 ?_
      show z ∈ connectedComponentIn (Z s) w
      rw [← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hz
    · push Not at hside
      exact .inr (mem_iUnion.2 ⟨⟨_, mem_iUnion₂.2 ⟨s, ⟨hs, hs3⟩, mem_image_of_mem _ hz, hside⟩⟩,
        mem_connectedComponentIn hz⟩)
  have hskel : ∀ z ∈ U, ∃ s ∈ K.faces, s.card = 3 ∧ z ∈ convexHull ℝ (s : Set E) := by
    rintro z (hz | hz) <;> obtain ⟨u, hu⟩ := mem_iUnion.1 hz
    · exact ⟨u.1.1, u.2.1, u.2.2.1, ((hP u).subset hu).1⟩
    · obtain ⟨s, hs, hs3, hC⟩ := hcirc2 u
      exact ⟨s, hs, hs3, (hC z hu).1.2⟩
  have hsideU : ∀ {T : Finset E} {z : E}, T ∈ K.faces → T.card = 4 → H j z = 0 → OnSide T z →
      z ∈ U := fun {T z} hT h4 h0 ⟨p, hp, hz⟩ =>
    hcover (T.erase p) (K.down_closed hT (Finset.erase_subset p T)
      (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hp]; omega)))
      (by rw [Finset.card_erase_of_mem hp]; omega) ⟨h0, hz⟩
  -- the discs
  let 𝒬 : Set (Set E) := ⋃ T ∈ {T ∈ K.faces | T.card = 4}, connectedComponentIn (Z T) '' Z T
  have h𝒬 : 𝒬.Finite := (hm.finite.subset fun T hT => hT.1).biUnion fun T hT =>
    (htr j (.inl rfl)).1.finite_pieces (htr j (.inl rfl)).2 hT.1
  have : Finite 𝒬 := h𝒬.to_subtype
  have hdisc : ∀ Q : 𝒬, ∃ T ∈ K.faces, T.card = 4 ∧ ∃ z ∈ Z T,
      connectedComponentIn (Z T) z = Q := fun Q => by
    obtain ⟨T, hT, z, hz, hzQ⟩ := mem_iUnion₂.1 Q.2
    exact ⟨T, hT.1, hT.2, z, hz, hzQ⟩
  obtain ⟨θ₃, hθ₃, hθ₃g, -⟩ := exists_circleLift_union_cells (ι := 𝒬) hU hθ₂ hθ₂g
    (Q := Subtype.val) (fun Q => by
      obtain ⟨T, hT, h4, z, hz, hzQ⟩ := hdisc Q
      obtain ⟨e, -⟩ := hD j (Finset.mem_Icc.2 ⟨hj₀, hj.le⟩) T hT h4 z hz
      have : CompactSpace (closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      rw [← hzQ]
      exact (isCompact_iff_compactSpace.2 e.compactSpace).isClosed)
    (fun Q => by
      obtain ⟨T, hT, h4, z, hz, hzQ⟩ := hdisc Q
      obtain ⟨e, -⟩ := hD j (Finset.mem_Icc.2 ⟨hj₀, hj.le⟩) T hT h4 z hz
      have hcv : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall 0 1
      have : PathConnectedSpace (closedBall (0 : ℂ) 1) :=
        isPathConnected_iff_pathConnectedSpace.1 (hcv.isPathConnected ⟨0, by simp⟩)
      have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) := hcv.locallyPathConnectedSpace
      have := e.surjective.pathConnectedSpace e.continuous
      have := e.isQuotientMap.locallyPathConnectedSpace
      rw [← hzQ]
      exact hc.exists_lift_of_convex hj (convex_convexHull ℝ (T : Set E))
        (hφc.mono (K.convexHull_subset_space hT))
        (fun z hz => hKO (mem_image_of_mem φ (K.convexHull_subset_space hT hz)))
        ((connectedComponentIn_subset _ _).trans inter_subset_right)
        fun y hy => (connectedComponentIn_subset _ _ hy).1.ge)
    (fun Q => by
      obtain ⟨T, hT, h4, z, hz, hzQ⟩ := hdisc Q
      obtain ⟨e, he⟩ := hD j (Finset.mem_Icc.2 ⟨hj₀, hj.le⟩) T hT h4 z hz
      have hsph : (sphere (0 : ℂ) 1) ⊆ closedBall 0 1 := sphere_subset_closedBall
      have hrim : (Q : Set E) ∩ U =
          range fun w : sphere (0 : ℂ) 1 => (e ⟨w, hsph w.2⟩ : E) := by
        ext y
        constructor
        · rintro ⟨hy, hyU⟩
          rw [← hzQ] at hy
          obtain ⟨w, hw⟩ := e.surjective ⟨y, hy⟩
          obtain ⟨s, hs, hs3, hys⟩ := hskel y hyU
          have hyT := (connectedComponentIn_subset _ _ hy).2
          have hfr : ∃ v ∈ T, y ∈ convexHull ℝ ((T : Set E) \ {v}) := by
            simpa only [OnSide, Finset.coe_erase] using onSide_of_mem hT hs
              (fun hsub => absurd (Finset.card_le_card hsub) (by omega)) hyT hys
          refine ⟨⟨w, mem_sphere_zero_iff_norm.2 ((he w).1
            (by rw [hw]; exact hfr))⟩, ?_⟩
          exact congrArg Subtype.val hw
        · rintro ⟨w, rfl⟩
          have hmem := (e ⟨w, hsph w.2⟩).2
          have hZ := connectedComponentIn_subset _ _ hmem
          exact ⟨hzQ ▸ hmem, hsideU hT h4 hZ.1 (by
            simpa only [OnSide, Finset.coe_erase] using (he _).2 (mem_sphere_zero_iff_norm.1 w.2))⟩
      rw [hrim]
      have : PreconnectedSpace (sphere (0 : ℂ) 1) := isPreconnected_iff_preconnectedSpace.1
        (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1)
      exact isPreconnected_range (by fun_prop))
    fun Q Q' hne y hy => by
      obtain ⟨T, hT, h4, z, hz, hzQ⟩ := hdisc Q
      obtain ⟨T', hT', h4', z', hz', hzQ'⟩ := hdisc Q'
      obtain ⟨hyQ, hyQ'⟩ := hy
      rw [← hzQ] at hyQ
      rw [← hzQ'] at hyQ'
      obtain ⟨h0, hyT⟩ := connectedComponentIn_subset _ _ hyQ
      by_cases hsub : T ⊆ T'
      · obtain rfl := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact absurd (Subtype.ext (hzQ.symm.trans ((connectedComponentIn_eq hyQ).trans
          ((connectedComponentIn_eq hyQ').symm.trans hzQ')))) hne
      · exact hsideU hT h4 h0 (onSide_of_mem hT hT' hsub hyT
          (connectedComponentIn_subset _ _ hyQ').2)
  -- the edge lies over the discs, and the inverse of the map carries the lift to it
  set π := Function.invFunOn φ K.space
  have hzK : ∀ x : N, h j x = 0 → x ∈ φ '' K.space := fun x hx =>
    interior_subset (hm.subset_interior hc hj.le hx.ge)
  have hall : MapsTo π {x : N | h j x = 0} (U ∪ ⋃ Q : 𝒬, (Q : Set E)) := fun x hx => by
    obtain ⟨T, hT, h4, z, hz, rfl⟩ := hm.isMesh.isSmoothComplex.exists_mem_tetrahedron
      (hm.subset_interior hc hj.le (show h j x = 0 from hx).ge)
    rw [show π (φ z) = z from
      hm.isMesh.injOn.leftInvOn_invFunOn (K.convexHull_subset_space hT hz)]
    exact .inr (mem_iUnion.2 ⟨⟨_, mem_iUnion₂.2 ⟨T, ⟨hT, h4⟩, mem_image_of_mem _ ⟨hx, hz⟩⟩⟩,
      mem_connectedComponentIn ⟨hx, hz⟩⟩)
  refine hc.not_exists_lift_edge j hj ⟨θ₃ ∘ π, hθ₃.comp ((continuousOn_invFunOn
    hm.isMesh.isSmoothComplex.isCompact_space hφc hm.isMesh.injOn).mono hzK) hall,
    fun x hx => ?_⟩
  exact (hθ₃g _ (hall hx)).trans (congrArg (g j) (Function.invFunOn_eq (hzK x hx)))

end Canon.Chartwise

end
