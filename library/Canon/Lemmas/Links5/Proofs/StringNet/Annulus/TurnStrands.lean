/-
Straight strands with outward legs, and these legs turned.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Turn
import Canon.Lemmas.Published5.StringNet.DiscMove
import Canon.Lemmas.Published5.StringNet.StripSpace
import Canon.Published5.StringNet.Identity

/-!
# Turned strands

Every strand that runs through the annulus gets a vertex halfway, from which both halves run out of
the annulus. When the upper half is turned inwards, the strand is a zigzag, and so it has the class
of a vertical strand.

## Main definitions

* `Links5.StringNet.strandGraph`: the strands with their vertices.

## Main results

* `Links5.StringNet.mk_turnedGraph_strandGraph`: turned, they are the identity.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open FurtherNotions.StringNetUnion Published5.StringNet
open scoped Manifold

noncomputable section

namespace Links5.StringNet

universe w s v u

/-! ### Turns -/

section Turns

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Two turns in a row are a strand. -/
theorem vGlue_turnOn (X : C) :
    vGlue (b := [(X, false)]) (r₁ := []) (X := [((Xᘁ : C), false)]) (l₁ := []) (r₂ := [])
      (t := [(X, true)]) (l₂ := []) rfl (turnOn ((Xᘁ : C), true)) (turnOn (X, false)) =
      turnOn (X, false) := by
  have key := linePairing.unbend_bend (X := [((Xᘁ : C), false)]) (V := [(X, true)]) rfl
    (turnOn (X, false))
  rw [Autonomous.castIso_refl] at key
  refine Eq.trans ?_ (key.trans (Category.comp_id _))
  rw [turnOn_eq_cup]
  rfl

/-- A rectangle upside down. -/
theorem patch_halfTurn (a b s t : ℝ) :
    patch b a t s = (patch a b s t ∘ quarterTurn) ∘ quarterTurn := funext fun z => by
  simp only [Function.comp_apply, rectMap_apply, quarterTurn_apply]
  congr 2 <;> ring

/-- A strand read upside down. -/
theorem isParallel_of_halfTurn {G : GraphData C Cylinder} {a b s t : ℝ} {X : C}
    (H : IsSquareValue G (patch b a t s) [(X, false)] [] [(X, true)] [] (turnOn (X, false))) :
    IsParallel G (patch a b s t) [(X, true)] := by
  have hX : turnOn (X, false) = linePairing.cup [(X, true)] := by
    rw [cup_singleton, ← turnOn_opposite (X, true) rfl]
    exact (Category.comp_id _).symm
  rw [patch_halfTurn] at H
  refine isSquareValue_congr H.quarter.quarter rfl rfl rfl rfl (heq_of_eq ?_)
  refine (congrArg (linePairing.turn _ _ _ _)
    (eq_of_heq (turn_nil_right (U := [(X, false), (X, true)]) rfl (turnOn (X, false))))).trans ?_
  rw [hX]
  exact linePairing.idv_flip (X, true) rfl rfl rfl

end Turns

/-- Two legs that meet are joined to one edge. -/
theorem exists_joined_edge {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
    {σ : SurfaceOrientation S} {U : Set S} {G₁ G₂ : ColouredGraph C σ U} (h : MeetAtLegs G₁ G₂)
    {e₁ e₂} (he : G₁.edge e₁ 1 = G₂.edge e₂ 0) :
    ∃ e, h.join.colour e = G₁.colour e₁ ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      h.join.edge e (r / 2) = G₁.edge e₁ r ∧ h.join.edge e ((1 + r) / 2) = G₂.edge e₂ r := by
  classical
  have key : ∀ (b : Bool) {r : ℝ}, r ∈ Icc (0 : ℝ) 1 →
      h.isJoint.drawing.edge (.inr ⟨(e₁, e₂), he⟩) (cond b (r / 2) ((1 + r) / 2)) =
        (twoGraphs G₁ G₂ b).edge (legOf G₁ G₂ b ⟨(e₁, e₂), he⟩) r := fun b r hr => by
    rw [← h.isJoint.edge_place b _ hr, h.isJoint.place_eq, placeTime_eq]
  have he : ∀ r, h.join.edge (Fintype.equivFin _ (Sum.inr ⟨(e₁, e₂), he⟩)) r =
      h.isJoint.drawing.edge (.inr ⟨(e₁, e₂), he⟩) r := fun r =>
    congrFun (congrArg h.isJoint.drawing.edge (Equiv.symm_apply_apply (Fintype.equivFin _) _)) r
  refine ⟨_, ?_, fun r hr => ⟨(he _).trans (key true hr), (he _).trans (key false hr)⟩⟩
  exact congrArg h.isJoint.drawing.colour (Equiv.symm_apply_apply (Fintype.equivFin _) _)

/-- The value of a vertex of a drawing. -/
theorem hasValue_drawing {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] {S : Type s} {V E : Type} [Fintype V] [Fintype E] (D : Drawing C S V E)
    (w : V) {h : ℂ → S} {Q : Set ℂ} {m : ℂ} {L : List (Leg C)}
    (e : ((D.halfEdges w).map fun a => (D.colour a.1, a.2)) = L.map Leg.colour)
    (hs : D.toData.IsStar h Q (Fintype.equivFin V w) m (L.map Leg.point)) :
    HasValue D.toData h Q L (D.vertexColour w ≫ castLine e) := by
  obtain ⟨i, rfl⟩ := (Fintype.equivFin V).symm.surjective w
  rw [Equiv.apply_symm_apply] at hs
  have := HasValue.vertex (G := D.toData) (L := L) i m
    (by simpa [GraphData.ends, Function.comp_def] using e) hs
  simpa [castLine] using this

section Column

variable {C : Type u} {a b s t : ℝ} {P : List (ℝ × C)} {x : ℝ × C}

/-- The points of a rectangle that is read upside down. -/
theorem patch_flip_apply (hab : a < b) (hst : s < t) (x y : ℝ) :
    patch b a t s ⟨(b - x) / (b - a), (t - y) / (t - s)⟩ = proj ⟨x, y⟩ := by
  have h₁ : b - a ≠ 0 := by linarith
  have h₂ : t - s ≠ 0 := by linarith
  rw [patch_apply]
  congr 2
  · field_simp
    ring
  · field_simp
    ring

/-- Over a rectangle with one of the points of `P` there is only this point. -/
theorem eq_of_proj_mem_patch (hab : a < b) (hst : s < t) (hx : IsPart P a b [x]) {p : ℝ × C}
    (hp : p ∈ P) {y : ℝ} (h : proj ⟨p.1, y⟩ ∈ patch b a t s '' unitSquare) :
    p = x ∧ y ∈ Icc s t := by
  obtain ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, e⟩ := h
  rw [patch_apply] at e
  obtain ⟨⟨n, hn⟩, him⟩ := proj_eq_iff.1 e
  simp only at hn him
  have hm : p.1 + n ∈ Icc a b := ⟨by nlinarith, by nlinarith⟩
  exact ⟨List.mem_singleton.1 (hx.of_mem p hp n hm).2, by rw [← him]; constructor <;> nlinarith⟩

/-- The points of a vertical line are below or above a given one. -/
theorem mem_segment_union (hst : s < t) {x m y : ℝ} (hm : m ∈ Icc s t) (hy : y ∈ Icc s t) :
    (⟨x, (t - y) / (t - s)⟩ : ℂ) ∈
      segment ℝ (⟨x, (t - m) / (t - s)⟩ : ℂ) ⟨x, 0⟩ ∪ segment ℝ ⟨x, (t - m) / (t - s)⟩ ⟨x, 1⟩ := by
  have hts : 0 < t - s := by linarith
  have key : ∀ {u v w : ℝ}, w ∈ segment ℝ u v → (⟨x, w⟩ : ℂ) ∈ segment ℝ (⟨x, u⟩ : ℂ) ⟨x, v⟩ := by
    rintro u v _ ⟨p, q, hp, hq, hpq, rfl⟩
    exact ⟨p, q, hp, hq, hpq, Complex.ext (by simp [← add_mul, hpq]) (by simp)⟩
  rcases le_total m y with h | h
  · refine .inl (key ?_)
    rw [segment_symm, segment_eq_Icc (div_nonneg (by linarith [hm.2]) hts.le)]
    exact ⟨div_nonneg (by linarith [hy.2]) hts.le,
      div_le_div_of_nonneg_right (by linarith) hts.le⟩
  · refine .inr (key ?_)
    rw [segment_eq_Icc ((div_le_one hts).2 (by linarith [hm.1]))]
    exact ⟨div_le_div_of_nonneg_right (by linarith) hts.le, (div_le_one hts).2 (by linarith [hy.1])⟩

/-- The points of a boundary value in one rectangle. -/
theorem exists_isPart (V : CircleValue C) :
    ∃ a b : ℝ, a < b ∧ b < a + 1 ∧ IsPart V.points a b V.points := by
  obtain ⟨b, ⟨hb0, hb1⟩, hb⟩ : ∃ b ∈ Ioo (0 : ℝ) 1, ∀ x ∈ V.points, x.1 < b :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT one_pos)
      ((Filter.eventually_all_finite V.points.finite_toSet).2 fun x hx =>
        Filter.mem_of_superset (Ioo_mem_nhdsLT (V.mem x hx).2) fun _ h => h.1)).exists
  refine ⟨(b - 1) / 2, b, by linarith, by linarith, V.pairwise, fun x hx =>
    ⟨hx, by linarith [(V.mem x hx).1], hb x hx⟩, fun p hp m hm => ⟨?_, hp⟩⟩
  have h1 : (-1 : ℝ) < m := by linarith [hm.1, hb p hp]
  have h2 : (m : ℝ) < 1 := by linarith [hm.2, (V.mem p hp).1]
  norm_cast at h1 h2
  omega

/-- The first of several points in a rectangle of its own. -/
theorem exists_isPart_cons {Q : List (ℝ × C)} (h : IsPart P a b (x :: Q)) :
    ∃ c, a < c ∧ c < b ∧ IsPart P a c [x] ∧ IsPart P c b Q := by
  obtain ⟨ho, hQ, hP⟩ := h
  obtain ⟨hxQ, hoQ⟩ := List.pairwise_cons.1 ho
  obtain ⟨hxP, hxa, hxb⟩ := hQ x List.mem_cons_self
  obtain ⟨c, ⟨hxc, hcb⟩, hcQ⟩ : ∃ c ∈ Ioo x.1 b, ∀ y ∈ Q, c < y.1 :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hxb)
      ((Filter.eventually_all_finite Q.finite_toSet).2 fun y hy =>
        Filter.mem_of_superset (Ioo_mem_nhdsGT (hxQ y hy)) fun _ h => h.2)).exists
  refine ⟨c, hxa.trans hxc, hcb, ⟨List.pairwise_singleton _ _, by simp [hxP, hxa, hxc],
    fun p hp m hm => ?_⟩, hoQ, fun y hy => ⟨(hQ y (List.mem_cons_of_mem _ hy)).1, hcQ y hy,
      (hQ y (List.mem_cons_of_mem _ hy)).2.2⟩, fun p hp m hm => ?_⟩
  · obtain ⟨rfl, hp'⟩ := hP p hp m ⟨hm.1, hm.2.trans hcb.le⟩
    refine ⟨rfl, List.mem_singleton.2 ((List.mem_cons.1 hp').resolve_right fun h => ?_)⟩
    simpa using (hcQ p h).trans_le' hm.2
  · obtain ⟨rfl, hp'⟩ := hP p hp m ⟨(hxa.trans hxc).le.trans hm.1, hm.2⟩
    refine ⟨rfl, (List.mem_cons.1 hp').resolve_left ?_⟩
    rintro rfl
    simpa using hxc.trans_le hm.1

end Column

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-! ### Vertical strands with a vertex -/

section Node

variable {P : List (ℝ × C)} {a b s t l m u : ℝ}

/-- The points of vertical strands with a vertex. -/
theorem exists_of_mem_nodeDrawing {d : Bool} {y : Cylinder}
    (hy : y ∈ (nodeDrawing d P l m u).toData.support) : ∃ p ∈ P, ∃ h, y = proj ⟨p.1, h⟩ := by
  rcases hy with ⟨v, rfl⟩ | hy
  · obtain ⟨v | v, rfl⟩ := (Fintype.equivFin _).surjective v
    · exact ⟨_, List.getElem_mem v.2, m, by simp [nodeDrawing]⟩
    · exact ⟨_, List.getElem_mem v.1.2, cond v.2 u l, by simp [nodeDrawing]⟩
  · obtain ⟨e, r, -, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨e, rfl⟩ := (Fintype.equivFin _).surjective e
    simp only [Equiv.symm_apply_apply]
    exact ⟨_, List.getElem_mem e.1.2, _, rfl⟩

/-- The heights of the vertices. -/
theorem height_vertex_nodeDrawing (d : Bool) (P : List (ℝ × C)) (l m u : ℝ)
    (v : Fin (nodeDrawing d P l m u).toData.numVertices) :
    ((nodeDrawing d P l m u).toData.vertex v).2 ∈ ({l, m, u} : Set ℝ) := by
  obtain ⟨v, rfl⟩ := (Fintype.equivFin _).surjective v
  simp only [Equiv.symm_apply_apply]
  rcases v with v | ⟨v, _ | _⟩
  exacts [.inr (.inl rfl), .inl rfl, .inr (.inr rfl)]

/-- The half-edges at the vertex of a strand run along the strand. -/
theorem germ_nodeDrawing (d : Bool) (l m u : ℝ) (e : Fin P.length × Bool) (r : ℝ) :
    (nodeDrawing d P l m u).toData.germ (Fintype.equivFin _ e, d) r =
      proj ⟨P[e.1].1, AffineMap.lineMap m (cond e.2 u l) r⟩ := by
  simp only [GraphData.germ, Equiv.symm_apply_apply, nodeDrawing]
  cases d
  · simp only [cond_false, AffineMap.lineMap_apply_one_sub]
  · rfl

/-- The vertex of a strand alone in a rectangle. -/
theorem isStar_nodeDrawing (d : Bool) (hP : P.Pairwise fun x y => x.1 < y.1)
    (hl : l < s) (hs : s < m) (ht : m < t) (hu : t < u) (hab : a < b) (i : Fin P.length)
    (hi : IsPart P a b [P[i]]) : (nodeDrawing d P l m u).toData.IsStar (patch b a t s) unitSquare
      (Fintype.equivFin (Fin P.length ⊕ Fin P.length × Bool) (.inl i))
      ⟨(b - P[i].1) / (b - a), (t - m) / (t - s)⟩
      [⟨(b - P[i].1) / (b - a), 0⟩, ⟨(b - P[i].1) / (b - a), 1⟩] := by
  obtain ⟨-, hia, hib⟩ := hi.mem _ (List.mem_singleton_self _)
  have hba : 0 < b - a := by linarith
  have hst : s < t := hs.trans ht
  have hts : 0 < t - s := by linarith
  have h0 : 0 < (b - P[i].1) / (b - a) := div_pos (by linarith) hba
  have h1 : (b - P[i].1) / (b - a) < 1 := (div_lt_one hba).2 (by linarith)
  have h2 : 0 < (t - m) / (t - s) := div_pos (by linarith) hts
  have h3 : (t - m) / (t - s) < 1 := (div_lt_one hts).2 (by linarith)
  have hfr : ∀ y : ℝ, (y = 0 ∨ y = 1) → (⟨(b - P[i].1) / (b - a), y⟩ : ℂ) ∈ frontier unitSquare :=
    fun y hy => by
      refine ⟨subset_closure ⟨⟨h0.le, h1.le⟩, ?_⟩, ?_⟩
      · rcases hy with rfl | rfl <;> simp
      · rw [interior_unitSquare]
        rintro ⟨-, h4, h5⟩
        rcases hy with rfl | rfl <;> simp at h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [interior_unitSquare]
    exact ⟨⟨h0, h1⟩, h2, h3⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hfr 0 (.inl rfl), hfr 1 (.inr rfl)⟩
  · simp [nodeDrawing]
  · rw [patch_flip_apply hab hst]
    simp [nodeDrawing]
  · have key : ∀ β : Bool, ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧
        ContinuousOn ψ (Icc 0 1) ∧ MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ r ∈ Icc (0 : ℝ) 1,
          (nodeDrawing d P l m u).toData.germ (Fintype.equivFin _ (i, β), d) (ψ r) =
            patch b a t s ((1 - r : ℝ) * ⟨(b - P[i].1) / (b - a), (t - m) / (t - s)⟩ +
              (r : ℝ) * ⟨(b - P[i].1) / (b - a), cond β 0 1⟩) := fun β => by
      obtain ⟨q, ⟨hq0, hq1⟩, hq⟩ : ∃ q ∈ Ioo (0 : ℝ) 1, q * (cond β u l - m) = cond β t s - m := by
        cases β
        · refine ⟨(m - s) / (m - l), ⟨div_pos (by linarith) (by linarith),
            (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
          have : m - l ≠ 0 := by linarith
          simp only [cond_false]
          field_simp
          ring
        · refine ⟨(t - m) / (u - m), ⟨div_pos (by linarith) (by linarith),
            (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
          have : u - m ≠ 0 := by linarith
          simp only [cond_true]
          field_simp
      refine ⟨fun r => r * q, zero_mul q, fun x _ y _ h => mul_lt_mul_of_pos_right h hq0,
        by fun_prop, fun r hr => ⟨mul_nonneg hr.1 hq0.le, mul_le_one₀ hr.2 hq0.le hq1.le⟩,
        fun r _ => ?_⟩
      rw [germ_nodeDrawing, ← patch_flip_apply hab hst]
      congr 1
      apply Complex.ext
      · simp
        ring
      · cases β <;> simp [AffineMap.lineMap_apply] at hq ⊢
        all_goals field_simp; linear_combination -r * hq
    intro n e z he hz
    have h0 : (nodeDrawing d P l m u).toData.halfEdges (Fintype.equivFin _ (.inl i)) =
        [(Fintype.equivFin _ (i, true), d), (Fintype.equivFin _ (i, false), d)] := by
      simp [nodeDrawing]
    rw [h0] at he
    rcases n with _ | _ | n
    · obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj hz
      exact key true
    · obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj hz
      exact key false
    · simp at hz
  · intro w hw
    obtain ⟨w, rfl⟩ := (Fintype.equivFin _).surjective w
    simp only [Equiv.symm_apply_apply] at hw
    rcases w with j | e
    · obtain ⟨hj, -⟩ := eq_of_proj_mem_patch hab hst hi (List.getElem_mem j.2) hw
      have hne := List.pairwise_iff_getElem.1 hP
      rcases lt_trichotomy j i with h | rfl | h
      · exact absurd (hne _ _ j.2 i.2 h) (by simp [hj])
      · rfl
      · exact absurd (hne _ _ i.2 j.2 h) (by simp [hj])
    · obtain ⟨-, h4, h5⟩ := eq_of_proj_mem_patch hab hst hi (List.getElem_mem e.1.2) hw
      rcases e with ⟨j, _ | _⟩ <;> simp at h4 h5 <;> linarith
  · intro e r hr he
    obtain ⟨e, rfl⟩ := (Fintype.equivFin _).surjective e
    simp only [Equiv.symm_apply_apply, nodeDrawing] at he ⊢
    obtain ⟨hj, hy⟩ := eq_of_proj_mem_patch hab hst hi (List.getElem_mem e.1.2) he
    rw [show P[e.1] = P[i] from hj, ← patch_flip_apply hab hst]
    exact (mem_segment_union (x := (b - P[i].1) / (b - a)) hst ⟨hs.le, ht.le⟩ hy).elim
      (fun h => ⟨_, List.mem_cons_self, mem_image_of_mem _ h⟩)
      fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, mem_image_of_mem _ h⟩

/-- **The value of the vertex of a strand** in a rectangle that is read upside down. -/
theorem isSquareValue_nodeDrawing (d : Bool) (hP : P.Pairwise fun x y => x.1 < y.1)
    (hl : l < s) (hs : s < m) (ht : m < t) (hu : t < u) (hab : a < b) (i : Fin P.length)
    (hi : IsPart P a b [P[i]]) : IsSquareValue (nodeDrawing d P l m u).toData (patch b a t s)
      [((nodeDrawing d P l m u).colour (i, true), d)] []
      [((nodeDrawing d P l m u).colour (i, false), d)] []
      ((nodeDrawing d P l m u).vertexColour (.inl i)) := by
  obtain ⟨-, hia, hib⟩ := hi.mem _ (List.mem_singleton_self _)
  have hba : 0 < b - a := by linarith
  have hI : (b - P[i].1) / (b - a) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hba, (div_lt_one hba).2 (by linarith)⟩
  exact ⟨[⟨⟨(b - P[i].1) / (b - a), 0⟩, _, d⟩], [], [⟨⟨(b - P[i].1) / (b - a), 1⟩, _, d⟩], [],
    ⟨List.pairwise_singleton _ _, .nil, List.pairwise_singleton _ _, .nil, by simpa using hI,
      by simp, by simpa using hI, by simp⟩, rfl, rfl, rfl, rfl,
    hasValue_drawing (nodeDrawing d P l m u) (.inl i) rfl
      (isStar_nodeDrawing d hP hl hs ht hu hab i hi)⟩

end Node

/-! ### The turned strands -/

/-- The legs of vertical strands with a vertex halfway. -/
theorem strandGraph_agree (V : CircleValue C) :
    ∃ K ⊆ {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1}, IsCompact K ∧
      (nodeDrawing true V.points (-1) (1 / 2) 2).toData.AgreeOutside
        (Published5.StringNet.strands (outLegs V V)) K := by
  have hm : (-1 : ℝ) < 1 / 2 := by norm_num
  have hm' : (1 / 2 : ℝ) < 2 := by norm_num
  obtain ⟨G, hG⟩ := exists_nodeGraph true V hm hm'
  have a₁ := pillars_above (P := dualPoints V) (Q := []) (Q' := V.points) (a := 1 / 2) (b := 2)
    (c := 0) (d := 0) (a' := 3 / 4) (b' := 2) (c' := 1 / 4) (d' := -1) (m := 3 / 4) (by norm_num)
    (.inr ⟨rfl, by norm_num, le_rfl⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a₂ := pillars_below (P := []) (Q := V.points) (P' := dualPoints V) (a := 1) (b := 1)
    (c := 1 / 2) (d := -1) (a' := 3 / 4) (b' := 2) (c' := 1 / 4) (d' := -1) (m := 1 / 4)
    (by norm_num) (.inr ⟨rfl, by norm_num, le_rfl⟩) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [← outLegs_eq, pillars, List.map_nil] at a₁ a₂
  rw [List.append_nil, dualPoints, List.map_map] at a₁
  have s₁ : {x : Cylinder | x.2 ≤ 1 / 2} ⊆ {x | x.2 ≤ 3 / 4} := fun x (hx : x.2 ≤ 1 / 2) =>
    show x.2 ≤ 3 / 4 by linarith
  have s₂ : {x : Cylinder | 1 / 2 ≤ x.2} ⊆ {x | 1 / 4 ≤ x.2} := fun x (hx : 1 / 2 ≤ x.2) =>
    show 1 / 4 ≤ x.2 by linarith
  have b₁ := AgreeOutside.trans (agreeOutside_mono s₁
    (nodeDrawing_agree_upper true V.points hm hm')) a₁
  have b₂ := AgreeOutside.trans (agreeOutside_mono s₂
    (nodeDrawing_agree_lower true V.points hm hm')) a₂
  have h₁ : IsClosed {x : Cylinder | x.2 ≤ 3 / 4} := isClosed_le continuous_snd continuous_const
  have h₂ : IsClosed {x : Cylinder | 1 / 4 ≤ x.2} := isClosed_le continuous_const continuous_snd
  have hd : Disjoint {x : Cylinder | x.2 ≤ 3 / 4}ᶜ {x | 1 / 4 ≤ x.2}ᶜ :=
    disjoint_left.2 fun x (hx : ¬x.2 ≤ 3 / 4) (hx' : ¬1 / 4 ≤ x.2) => by linarith
  have hL : ∀ p ∈ outLegs V V, Continuous p.1 := fun p hp => by
    rcases List.mem_append.1 hp with h | h <;> obtain ⟨x, -, rfl⟩ := List.mem_map.1 h <;>
      exact continuous_proj.comp AffineMap.lineMap_continuous
  exact ⟨{x | x.2 ≤ 3 / 4} ∩ {x | 1 / 4 ≤ x.2}, fun x hx => ⟨lt_of_lt_of_le (by norm_num) hx.2,
    lt_of_le_of_lt hx.1 (by norm_num)⟩, (isCompact_annulus (1 / 4) (3 / 4)).of_isClosed_subset
      (h₁.inter h₂) fun x hx => ⟨hx.2, hx.1⟩,
        occursOutside_of_disjoint (hG ▸ continuousOn_graph_edge G) h₁ h₂ hd b₁.1 b₂.1,
          occursOutside_of_disjoint (fun e => (hL _ (List.getElem_mem e.2)).continuousOn) h₁ h₂ hd
            b₁.2 b₂.2⟩

/-- Vertical strands through the annulus, each with a vertex halfway from which both halves run out
of the annulus. -/
def strandGraph (V : CircleValue C) : OutGraph V V where
  toColouredGraph := graphOf (nodeDrawing true V.points (-1) (1 / 2) 2).toData
    (exists_nodeGraph true V (by norm_num) (by norm_num))
  agree := strandGraph_agree V

section Turned

variable {V : CircleValue C} {x : ℝ × C} {a b s t : ℝ}

/-- The turned strands are over the points of the boundary value. -/
theorem exists_of_mem_turned {y : Cylinder} (hy : y ∈ (turnedGraph (strandGraph V)).support) :
    ∃ p ∈ V.points, ∃ h, y = proj ⟨p.1, h⟩ := by
  rcases (meetAtLegs_turn (strandGraph V)).support_join_subset hy with hy | hy
  · rw [lowerOut, support_mapData] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨p, hp, h, rfl⟩ := exists_of_mem_nodeDrawing hz
    exact ⟨p, hp, squeezeDown h, rfl⟩
  · exact exists_of_mem_nodeDrawing hy

/-- The lower vertex of a turned strand. -/
theorem isSquareValue_turned_lower (hab : a < b) (hs : 0 < s) (hs' : s < 1 / 8)
    (hx : IsPart V.points a b [x]) : IsSquareValue (turnedGraph (strandGraph V)).toGraphData
      (patch b a (3 / 16) s) [((x.2ᘁ : C), true)] [] [(x.2, true)] [] (turnOn (x.2, false)) := by
  obtain ⟨hxV, -⟩ := hx.mem x (List.mem_singleton_self x)
  obtain ⟨i, rfl⟩ := List.get_of_mem hxV
  have H := isSquareValue_nodeDrawing true V.pairwise (l := -1) (s := 4 * s) (m := 1 / 2)
    (t := 3 / 4) (u := 2) (by linarith) (by linarith) (by norm_num) (by norm_num) hab i hx
  refine isSquareValue_of_mapData isSurfaceAut_squeezeDown (strandGraph V).toColouredGraph
    (turnedGraph (strandGraph V)).toColouredGraph (K := {x | 1 / 2 ≤ x.2})
    (isClosed_le continuous_const continuous_snd)
    (agreeOutside_of_local _ (lowerOut (strandGraph V)) fun x hx =>
      turnedGraph_near_lower _ (not_le.1 hx)) (fun z hz => ?_) ?_ H
  · rw [Function.comp_apply, patch_apply, patch_apply]
    refine Prod.ext rfl ?_
    change min (3 / 4 + (4 * s - 3 / 4) * z.im) ((3 / 4 + (4 * s - 3 / 4) * z.im) / 4) =
      3 / 16 + (s - 3 / 16) * z.im
    rw [min_eq_right (by nlinarith [hz.2.1, hz.2.2])]
    ring
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ h
    rw [patch_apply] at h
    have h : 1 / 2 ≤ 3 / 16 + (s - 3 / 16) * z.im := h
    nlinarith [hz.2.1, hz.2.2]

/-- The upper vertex of a turned strand. -/
theorem isSquareValue_turned_upper (hab : a < b) (ht : 3 / 4 < t) (ht' : t < 2)
    (hx : IsPart V.points a b [x]) : IsSquareValue (turnedGraph (strandGraph V)).toGraphData
      (patch b a t (5 / 8)) [(x.2, false)] [] [((x.2ᘁ : C), false)] []
        (turnOn ((x.2ᘁ : C), true)) := by
  obtain ⟨hxV, -⟩ := hx.mem x (List.mem_singleton_self x)
  obtain ⟨i, rfl⟩ := List.get_of_mem hxV
  have H := isSquareValue_nodeDrawing false V.pairwise (l := 1 / 2) (s := 5 / 8) (m := 3 / 4)
    (t := t) (u := 2) (by norm_num) (by norm_num) ht ht' hab i hx
  refine IsSquareValue.of_agreeOutside (G := turnGraph V)
    (turnedGraph (strandGraph V)).toColouredGraph (K := {x | x.2 ≤ 1 / 2})
    (isClosed_le continuous_snd continuous_const)
    (agreeOutside_of_local _ _ fun x hx =>
      (turnedGraph_near_upper (strandGraph V) (not_le.1 hx)).symm) ?_ H
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ h
  rw [patch_apply] at h
  have h : t + (5 / 8 - t) * z.im ≤ 1 / 2 := h
  nlinarith [hz.2.1, hz.2.2]

/-- The edge between the two vertices of a turned strand. -/
theorem isParallel_turned_middle (hab : a < b) (hx : IsPart V.points a b [x]) :
    IsParallel (turnedGraph (strandGraph V)).toGraphData (patch b a (5 / 8) (3 / 16))
      [((x.2ᘁ : C), true)] := by
  obtain ⟨hxV, hxa, hxb⟩ := hx.mem x (List.mem_singleton_self x)
  obtain ⟨i, rfl⟩ := List.get_of_mem hxV
  have h₁ : ∀ r ∈ Icc (0 : ℝ) 1, (lowerOut (strandGraph V)).edge (Fintype.equivFin _ (i, true)) r =
      proj ⟨V.points[i].1, 1 / 8 + 3 / 8 * r⟩ := fun r hr => by
    change heightMap squeezeDown ((nodeDrawing true V.points (-1) (1 / 2) 2).edge
      ((Fintype.equivFin _).symm (Fintype.equivFin _ (i, true))) r) = _
    rw [Equiv.symm_apply_apply]
    refine Prod.ext rfl ?_
    change min (AffineMap.lineMap (1 / 2 : ℝ) 2 r) (AffineMap.lineMap (1 / 2 : ℝ) 2 r / 4) =
      1 / 8 + 3 / 8 * r
    have e : AffineMap.lineMap (1 / 2 : ℝ) 2 r = 1 / 2 + 3 / 2 * r := by
      simp [AffineMap.lineMap_apply]
      ring
    rw [e, min_eq_right (by linarith [hr.1])]
    ring
  have h₂ : ∀ r, (turnGraph V).edge (Fintype.equivFin _ (i, false)) r =
      proj ⟨V.points[i].1, 1 / 2 + 1 / 4 * r⟩ := fun r => by
    change (nodeDrawing false V.points (1 / 2) (3 / 4) 2).edge
      ((Fintype.equivFin _).symm (Fintype.equivFin _ (i, false))) r = _
    rw [Equiv.symm_apply_apply]
    refine Prod.ext rfl ?_
    change AffineMap.lineMap (1 / 2 : ℝ) (3 / 4) r = 1 / 2 + 1 / 4 * r
    simp [AffineMap.lineMap_apply]
    ring
  obtain ⟨e, hc, he⟩ := exists_joined_edge (meetAtLegs_turn (strandGraph V))
    (e₁ := Fintype.equivFin _ (i, true)) (e₂ := Fintype.equivFin _ (i, false)) (by
      rw [h₁ 1 ⟨zero_le_one, le_rfl⟩, h₂]
      norm_num)
  have hba : 0 < b - a := by linarith
  have h35 : (3 / 16 : ℝ) < 5 / 8 := by norm_num
  have hI : (b - V.points[i].1) / (b - a) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 hxb) hba, (div_lt_one hba).2 (sub_lt_sub_left hxa b)⟩
  have hs : BordismPresentation.StringNets.IsStrand (turnedGraph (strandGraph V)).toGraphData
      (patch b a (5 / 8) (3 / 16)) unitSquare ⟨(b - V.points[i].1) / (b - a), 1⟩
      ⟨(b - V.points[i].1) / (b - a), 2 / 7⟩ ⟨(b - V.points[i].1) / (b - a), 0⟩
      (V.points[i].2ᘁ : C) := by
    refine ⟨?_, ?_, ?_, ⟨e, fun r => (1 / 6 + 5 / 6 * r) / 2, fun r => (1 + r / 2) / 2, ?_,
      by norm_num, fun _ _ _ _ h => by simp only; linarith, by fun_prop,
      fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      fun _ _ _ _ h => by simp only; linarith, by fun_prop,
      fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩, fun r hr => ⟨?_, ?_⟩⟩, ?_, ?_⟩
    · rw [interior_unitSquare]
      exact ⟨hI, by norm_num, by norm_num⟩
    · refine ⟨subset_closure ⟨Ioo_subset_Icc_self hI, zero_le_one, le_rfl⟩, ?_⟩
      rw [interior_unitSquare]
      exact fun h => lt_irrefl _ h.2.2
    · refine ⟨subset_closure ⟨Ioo_subset_Icc_self hI, le_rfl, zero_le_one⟩, ?_⟩
      rw [interior_unitSquare]
      exact fun h => lt_irrefl _ h.2.1
    · refine hc.trans ?_
      change (nodeDrawing true V.points (-1) (1 / 2) 2).colour
        ((Fintype.equivFin _).symm (Fintype.equivFin _ (i, true))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · have h := (he (1 / 6 + 5 / 6 * r) ⟨by linarith [hr.1], by linarith [hr.2]⟩).1
      rw [h₁ _ ⟨by linarith [hr.1], by linarith [hr.2]⟩, ← patch_flip_apply hab h35] at h
      refine h.trans (congrArg _ ?_)
      apply Complex.ext <;> simp <;> ring
    · have h := (he (r / 2) ⟨by linarith [hr.1], by linarith [hr.2]⟩).2
      rw [h₂, ← patch_flip_apply hab h35] at h
      refine h.trans (congrArg _ ?_)
      apply Complex.ext <;> simp <;> ring
    · rintro y ⟨hy, hyQ⟩
      obtain ⟨p, hp, h, rfl⟩ := exists_of_mem_turned hy
      obtain ⟨rfl, hh⟩ := eq_of_proj_mem_patch hab h35 hx hp hyQ
      rw [← patch_flip_apply hab h35]
      refine mem_image_of_mem _ ?_
      have := mem_segment_union h35 (x := (b - V.points[i].1) / (b - a)) (m := 1 / 2)
        ⟨by norm_num, by norm_num⟩ hh
      rwa [union_comm, segment_symm ℝ _ (⟨_, 1⟩ : ℂ),
        show (5 / 8 - 1 / 2 : ℝ) / (5 / 8 - 3 / 16) = 2 / 7 by norm_num] at this
    · rw [disjoint_left]
      rintro _ ⟨v, rfl⟩ ⟨z, ⟨-, h0, h1⟩, h⟩
      have h : 5 / 8 + (3 / 16 - 5 / 8) * z.im = ((turnedGraph (strandGraph V)).vertex v).2 :=
        congrArg Prod.snd ((patch_apply b a _ _ z).symm.trans h)
      rcases lt_or_gt_of_ne (turnedGraph_vertex_ne _ v) with hlt | hlt
      · obtain ⟨w, hw⟩ := (turnedGraph_near_lower _ hlt).mem_range ⟨v, rfl⟩
        have hw : squeezeDown ((nodeDrawing true V.points (-1) (1 / 2) 2).toData.vertex w).2 = _ :=
          congrArg Prod.snd hw
        rw [← h, squeezeDown_apply] at hw
        rcases height_vertex_nodeDrawing true V.points (-1) (1 / 2) 2 w with e | e | e <;>
          rw [e] at hw <;> norm_num at hw <;> nlinarith
      · obtain ⟨w, hw⟩ := (turnedGraph_near_upper _ hlt).mem_range ⟨v, rfl⟩
        have hw : ((nodeDrawing false V.points (1 / 2) (3 / 4) 2).toData.vertex w).2 = _ :=
          congrArg Prod.snd hw
        rw [← h] at hw hlt
        rcases height_vertex_nodeDrawing false V.points (1 / 2) (3 / 4) 2 w with e | e | e <;>
          rw [e] at hw <;> nlinarith
  refine IsParallel.of_turnOn (a := (_, true)) hI hI ?_
  rw [turnOn_eq_cup]
  exact hs.hasValue

/-- **A turned strand** is a strand. -/
theorem isParallel_turned_single (hab : a < b) (hb : b < a + 1) (hs : 0 < s) (hs' : s < 1 / 8)
    (ht : 3 / 4 < t) (ht' : t < 2) (hx : IsPart V.points a b [x]) :
    IsParallel (turnedGraph (strandGraph V)).toGraphData (patch a b s t) [(x.2, true)] := by
  have hd : ∀ {s t : ℝ}, s < t → IsEmbeddedDisc orientation univ (patch b a t s) := fun hst =>
    patch_halfTurn a b _ _ ▸ isEmbeddedDisc_quarterTurn (isEmbeddedDisc_quarterTurn
      (isEmbeddedDisc_patch hab hb hst fun _ _ _ _ => trivial))
  have hp : ∀ {s p t : ℝ}, s < p → p < t → (p - t) / (s - t) ∈ Ioo (0 : ℝ) 1 := fun h h' =>
    ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
      (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
  obtain ⟨e₁, H₁⟩ := IsSquareValue.vcomp_rectMap (turnedGraph (strandGraph V)).toColouredGraph
    (hd (show 3 / 16 < t by linarith)) (p := 5 / 8) (hp (by norm_num) (by linarith))
    (isSquareValue_turned_upper hab ht ht' hx) (isParallel_turned_middle hab hx)
  have H₂ := isSquareValue_congr H₁ rfl rfl rfl rfl (vGlue_parallel_right e₁ _ _)
  obtain ⟨e₂, H₃⟩ := IsSquareValue.vcomp_rectMap (turnedGraph (strandGraph V)).toColouredGraph
    (hd (show s < t by linarith)) (p := 3 / 16) (hp (by linarith) (by linarith))
    H₂ (isSquareValue_turned_lower hab hs hs' hx)
  exact isParallel_of_halfTurn (vGlue_turnOn x.2 ▸ H₃)

/-- **The turned strands** are strands. -/
theorem isParallel_turned (hs : 0 < s) (hs' : s < 1 / 8) (ht : 3 / 4 < t) (ht' : t < 2) :
    ∀ {Q : List (ℝ × C)} {a b : ℝ}, a < b → b < a + 1 → IsPart V.points a b Q →
      IsParallel (turnedGraph (strandGraph V)).toGraphData (patch a b s t) (downLine Q)
  | [], a, b, hab, hb, hQ => by
    refine ⟨[], [], [], [], ⟨.nil, .nil, .nil, .nil, by simp, by simp, by simp, by simp⟩, rfl, rfl,
      rfl, rfl, hasValue_congr (.empty (disjoint_left.2 ?_)) rfl _ _ ?_⟩
    · rintro _ hy ⟨z, ⟨⟨h0, h1⟩, -⟩, rfl⟩
      obtain ⟨p, hp, h, e⟩ := exists_of_mem_turned hy
      rw [patch_apply] at e
      obtain ⟨⟨n, hn⟩, -⟩ := proj_eq_iff.1 e
      simp only at hn
      refine List.not_mem_nil (hQ.of_mem p hp n ?_).2
      constructor <;> nlinarith
    · exact (comp_castLine_heq (linePairing.cup (oppositeLine [])) _).symm
  | x :: Q, a, b, hab, hb, hQ => by
    obtain ⟨c, hac, hcb, h₁, h₂⟩ := exists_isPart_cons hQ
    obtain ⟨⟨h0, h1⟩, e₁, e₂⟩ := exists_patch_ratio s t hac hcb
    exact IsParallel.hcomp (T₁ := [(x.2, true)]) (turnedGraph (strandGraph V)).toColouredGraph
      (isEmbeddedDisc_patch (U := univ) hab hb (by linarith) fun _ _ _ _ => trivial) h0 h1
      (e₁ ▸ isParallel_turned_single hac (by linarith) hs hs' ht ht' h₁)
      (e₂ ▸ isParallel_turned hs hs' ht ht' hcb (by linarith) h₂)

end Turned

/-- **The turned strands are the identity.** -/
theorem mk_turnedGraph_strandGraph (k : Type w) [Field k] [Linear k C] (hC : IsUnitCentral C)
    (V : CircleValue C) :
    SpaceWithLegs.mk k (turnedGraph (strandGraph V)) = SpaceWithLegs.mk k (identityGraph V) := by
  obtain ⟨a, b, hab, hb, hV⟩ := exists_isPart V
  obtain ⟨ε₁, h₁, h₁', a₁⟩ := exists_agreeOutside (turnedGraph (strandGraph V))
  obtain ⟨ε₂, h₂, h₂', a₂⟩ := exists_agreeOutside (identityGraph V)
  obtain ⟨s, hs, hsε⟩ := exists_between (lt_min h₁ h₂)
  obtain ⟨hs₁, hs₂⟩ := lt_min_iff.1 hsε
  have hd : IsEmbeddedDisc orientation {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1}
      (patch a b s (1 - s)) := isEmbeddedDisc_patch hab hb (by linarith) fun x _ y hy =>
    ⟨show 0 < y by linarith [hy.1], show y < 1 by linarith [hy.2]⟩
  let G : Bool → ColouredGraph C orientation univ := fun i =>
    cond i (turnedGraph (strandGraph V)).toColouredGraph (identityGraph V).toColouredGraph
  let H : Set Cylinder := {x | x.2 ∈ Icc (min ε₁ ε₂) (1 - min ε₁ ε₂)}
  have hG : ∀ i, IsParallel (G i).toGraphData (patch a b s (1 - s)) (downLine V.points)
    | true => isParallel_turned hs (by linarith) (by linarith) (by linarith) hab hb hV
    | false => (isStraight_vertical (G := (identityGraph V).toColouredGraph)
      (strands_map_vertical 2 (-1) V.points) (by linarith) (by linarith) (by linarith)).isParallel _
        (by linarith) hab hb hV
  have hH : ∀ i, (G i).AgreeOutside (Published5.StringNet.strands (annulusLegs V V)) H
    | true => agreeOutside_mono (fun x hx => ⟨(min_le_left _ _).trans hx.1,
        hx.2.trans (sub_le_sub_left (min_le_left _ _) 1)⟩) a₁
    | false => agreeOutside_mono (fun x hx => ⟨(min_le_right _ _).trans hx.1,
        hx.2.trans (sub_le_sub_left (min_le_right _ _) 1)⟩) a₂
  have hag : ∀ i j, (G i).AgreeOutside (G j).toGraphData (H ∩ ⋃ i, (G i).support) := fun i j =>
    AgreeOutside.of_support (AgreeOutside.trans (hH i) ⟨(hH j).2, (hH j).1⟩)
      (fun x hx => ⟨hx.2, mem_iUnion.2 ⟨i, hx.1⟩⟩) fun x hx => ⟨hx.2, mem_iUnion.2 ⟨j, hx.1⟩⟩
  have hsupp : ∀ i, ∀ y ∈ (G i).support, ∃ p ∈ V.points, ∃ h, y = proj ⟨p.1, h⟩
    | true, y, hy => exists_of_mem_turned hy
    | false, y, hy => by
      obtain ⟨q, hq, r, -, rfl⟩ := exists_of_mem_support_strands hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact ⟨p, hp, _, congrArg proj (Complex.ext (by simp [lineMap_re]) rfl)⟩
  have hK : H ∩ ⋃ i, (G i).support ⊆ patch a b s (1 - s) '' openUnitSquare := by
    rintro y ⟨⟨h1, h2⟩, hy⟩
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    obtain ⟨p, hp, h, rfl⟩ := hsupp i y hy
    exact proj_mem_patch (hV.mem p hp).2 ⟨hsε.trans_le h1, h2.trans_lt (sub_lt_sub_left hsε 1)⟩
  obtain ⟨L, e, hL⟩ := exists_common_legs hC (hd.mono (subset_univ _)) G
    ((isClosed_Icc.preimage continuous_snd).inter
      (isClosed_iUnion_of_finite fun i => isClosed_support (G i))) (disjoint_frontier hd hK) hag hG
        true
  exact SpaceWithLegs.mk_eq_of_hasValue hd (hL true) (hL false)
    (agreeOutside_mono (hK.trans (image_mono openUnitSquare_subset)) (hag true false))

end Links5.StringNet

end
