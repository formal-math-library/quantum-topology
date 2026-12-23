/-
The links of the vertices of a gluing of 3-cells by the permutations of its darts.
-/
import Canon.Lemmas.CombinatorialMap.GenusZeroRefinement
import Canon.Lemmas.CombinatorialMap.Orientation
import Canon.Lemmas.Graph.PlaneFrontier
import Canon.Lemmas.Perm.CycleEmbedding
import Canon.Lemmas.TuraevViro.CellMoves.Darts
import Canon.Lemmas.TuraevViro.VertexLink

/-!
# The links of a gluing by its darts

The darts of the 3-cells of a gluing are the darts inside of a `TuraevViro.DartComplex`, whose darts
outside close up the free 2-cells.

## Main definitions

* `TuraevViro.CellGluing.HasDarts`: the gluing has given darts.
* `TuraevViro.DartComplex.linkAround`, `TuraevViro.DartComplex.linkTurn`: the link of a vertex.

## Main results

* `TuraevViro.CellGluing.HasDarts.isGenusZero_link_iff`: the link of a vertex is a sphere, or on the
  boundary a disc, if the link with the darts outside has genus zero.
-/

namespace TuraevViro.CellGluing

open Function Equiv CombinatorialMapB

variable {X : Type*} {A : DartComplex X} (G : CellGluing)

/-- The gluing `G` has the darts `A`: the darts of its 3-cells are by `κ` those inside, and a 2-cell
is free when its other side is outside. -/
structure HasDarts (A : DartComplex X) (κ : (Σ p, G.Dart p) → X) : Prop where
  injective : Injective κ
  range_eq : Set.range κ = A.outerᶜ
  flip_apply : ∀ x, κ (G.flip x) = A.flip (κ x)
  step_apply : ∀ x, κ (G.step x) = A.step (κ x)
  isInterior_iff : ∀ x, G.IsInterior x ↔ A.glue (κ x) ∉ A.outer
  glue_apply : ∀ x, G.IsInterior x → κ (G.glue x) = A.glue (κ x)

namespace HasDarts

variable {G} {κ : (Σ p, G.Dart p) → X} (h : G.HasDarts A κ)
include h

theorem exists_eq {x : X} (hx : x ∉ A.outer) : ∃ d, κ d = x := by
  rwa [← Set.mem_compl_iff, ← h.range_eq] at hx

theorem notMem_outer (d : Σ p, G.Dart p) : κ d ∉ A.outer := by
  rw [← Set.mem_compl_iff, ← h.range_eq]
  exact ⟨d, rfl⟩

theorem rot_apply (d : Σ p, G.Dart p) : κ (G.rot d) = A.rot (κ d) := by
  obtain ⟨d, rfl⟩ := G.step.surjective d
  rw [G.rot_step, h.step_apply, A.rot_step, h.flip_apply]

theorem opposite_apply {d : Σ p, G.Dart p} (hd : G.IsInterior d) :
    κ (G.opposite d) = A.turn (κ d) := by
  rw [opposite, Perm.mul_apply, h.step_apply, h.glue_apply d hd, DartComplex.turn, Perm.mul_apply]

theorem around_apply {d : Σ p, G.Dart p} (hd : G.IsInterior d) :
    κ (G.flip (G.glue d)) = A.around (κ d) := by
  rw [h.flip_apply, h.glue_apply d hd, DartComplex.around, Perm.mul_apply]

omit h in
theorem around_notMem {x : X} (hx : x ∈ A.outer) : A.around x ∉ A.outer := by
  rw [DartComplex.around, Perm.mul_apply, A.flip_mem_iff]
  exact A.glue_notMem x hx

variable [Finite X] (hA : ∀ x ∈ A.outer, ∀ y ∈ A.outer, A.around.SameCycle x y → x = y)
include hA

/-- The oriented edge along which a dart runs; a dart outside runs along the edge of the next one
around it. -/
theorem exists_direction : ∃ g : X → G.OrientedEdge, (∀ d, g (κ d) = Quot.mk _ d) ∧
    ∀ x, g (A.around x) = g x := by
  have key : ∀ x, ∃ e : G.OrientedEdge, ∀ d, κ d = x ∨ x ∈ A.outer ∧ κ d = A.around x →
      e = Quot.mk _ d := fun x => by
    by_cases hx : x ∈ A.outer
    · obtain ⟨d, hd⟩ := h.exists_eq (around_notMem hx)
      refine ⟨Quot.mk _ d, ?_⟩
      rintro d' (rfl | ⟨-, hd'⟩)
      · exact absurd hx (h.notMem_outer d')
      · rw [h.injective (hd.trans hd'.symm)]
    · obtain ⟨d, rfl⟩ := h.exists_eq hx
      refine ⟨Quot.mk _ d, ?_⟩
      rintro d' (hd' | ⟨hd', -⟩)
      · rw [h.injective hd']
      · exact absurd hd' hx
  choose g hg using key
  have hgκ : ∀ d, g (κ d) = Quot.mk _ d := fun d => hg _ d (.inl rfl)
  have hg₁ : ∀ x ∈ A.outer, g (A.around x) = g x := fun x hx => by
    obtain ⟨d, hd⟩ := h.exists_eq (around_notMem hx)
    rw [hg x d (.inr ⟨hx, hd⟩), ← hd, hgκ]
  have hg₂ : ∀ d, G.IsInterior d → g (A.around (κ d)) = g (κ d) := fun d hd => by
    rw [← h.around_apply hd, hgκ, hgκ]
    exact (Quot.sound ⟨hd, rfl⟩).symm
  refine ⟨g, hgκ, fun x => ?_⟩
  by_cases hx : x ∈ A.outer
  · exact hg₁ x hx
  obtain ⟨d, rfl⟩ := h.exists_eq hx
  by_cases hd : G.IsInterior d
  · exact hg₂ d hd
  refine apply_eq_of_forall_ne A.around fun y hxy hy => ?_
  by_cases hy' : y ∈ A.outer
  · exact hg₁ y hy'
  obtain ⟨d', rfl⟩ := h.exists_eq hy'
  refine hg₂ d' ?_
  by_contra hd'
  rw [h.isInterior_iff, not_not] at hd hd'
  refine hy (A.around.injective (hA _ ?_ _ ?_ ?_)).symm
  · rwa [DartComplex.around, Perm.mul_apply, A.flip_mem_iff]
  · rwa [DartComplex.around, Perm.mul_apply, A.flip_mem_iff]
  · rwa [Perm.sameCycle_apply_left, Perm.sameCycle_apply_right]

omit [Finite X] hA in
theorem sameCycle_around {d d' : Σ p, G.Dart p}
    (hd : (Quot.mk _ d : G.OrientedEdge) = Quot.mk _ d') : A.around.SameCycle (κ d) (κ d') := by
  replace hd := Quot.eqvGen_exact hd
  induction hd with
  | rel x y hxy =>
    obtain ⟨hx, rfl⟩ := hxy
    rw [h.around_apply hx, Perm.sameCycle_apply_right]
  | refl => exact .refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

omit [Finite X] hA in
/-- Beyond a free 2-cell lies the outside. -/
theorem turn_mem_outer_iff {d : Σ p, G.Dart p} : A.turn (κ d) ∈ A.outer ↔ ¬ G.IsInterior d := by
  rw [h.isInterior_iff, not_not, DartComplex.turn, Perm.mul_apply, A.step_mem_iff]

omit [Finite X] hA in
theorem exists_turn_eq {x : X} (hx : x ∈ A.outer) : ∃ d, κ d = A.turn x ∧ ¬ G.IsInterior d := by
  obtain ⟨d, hd⟩ := h.exists_eq (x := A.turn x) (by
    rw [DartComplex.turn, Perm.mul_apply, A.step_mem_iff]
    exact A.glue_notMem x hx)
  exact ⟨d, hd, by rwa [← h.turn_mem_outer_iff, hd, A.turn_turn]⟩

/-- Two darts start at one vertex of the glued space if they do so in the complex. -/
theorem vertexOf_eq_iff {d d' : Σ p, G.Dart p} :
    G.vertexOf d = G.vertexOf d' ↔ A.vertex (κ d) = A.vertex (κ d') := by
  constructor
  · intro hd
    replace hd := G.eqvGen_of_vertexOf_eq hd
    induction hd with
    | rel x y hxy =>
      rcases hxy with rfl | ⟨hx, rfl⟩
      · rw [h.rot_apply, A.vertex_rot]
      · rw [h.opposite_apply hx, A.vertex_turn]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · intro hd
    obtain ⟨g, hg, hgr⟩ := h.exists_direction hA
    have hv : ∀ x y, G.SameDirection x y → G.vertexOf x = G.vertexOf y := by
      rintro x _ ⟨hx, rfl⟩
      exact Quot.sound ⟨x, hx, rfl, rfl⟩
    have hrot : ∀ x, G.vertexOf (G.rot x) = G.vertexOf x := fun x =>
      congrArg (Quot.mk _) (G.vert_rot x)
    have hout : ∀ x ∈ A.outer, Quot.lift G.vertexOf hv (g (A.turn x)) =
        Quot.lift G.vertexOf hv (g x) := fun x hx => by
      obtain ⟨d, hd, -⟩ := h.exists_turn_eq hx
      rw [← hgr x, ← A.turn_turn x, A.around_turn, A.turn_turn, ← hd, ← h.rot_apply, hg, hg]
      exact (hrot d).symm
    have := DartComplex.apply_eq_of_vertex_eq (φ := fun x => Quot.lift G.vertexOf hv (g x))
      (fun x => ?_) (fun x => by rw [hgr]) hd
    · simpa only [hg] using this
    · by_cases hx : x ∈ A.outer
      · exact hout x hx
      obtain ⟨d, rfl⟩ := h.exists_eq hx
      by_cases hd : G.IsInterior d
      · rw [← h.opposite_apply hd, hg, hg]
        exact G.vertexOf_opposite hd
      · rw [← hout _ (h.turn_mem_outer_iff.2 hd), A.turn_turn]

/-- A vertex lies on the boundary when the outside comes to it. -/
theorem isBoundaryVertex_iff {d : Σ p, G.Dart p} : G.IsBoundaryVertex (G.vertexOf d) ↔
    ∃ x ∈ A.outer, A.vertex x = A.vertex (κ d) := by
  constructor
  · rintro ⟨d', hd', hv⟩
    refine ⟨_, h.turn_mem_outer_iff.2 hd', ?_⟩
    rwa [A.vertex_turn, ← h.vertexOf_eq_iff hA]
  · rintro ⟨x, hx, hv⟩
    obtain ⟨d', hd', hi⟩ := h.exists_turn_eq hx
    exact ⟨d', hi, (h.vertexOf_eq_iff hA).2 (by rw [hd', A.vertex_turn, hv])⟩

variable (A) in
/-- Around a vertex, on the darts that start there. -/
def _root_.TuraevViro.DartComplex.linkAround (v : A.Vertex) : Perm {x // A.vertex x = v} :=
  A.around.subtypePerm fun x => by rw [A.vertex_around]

variable (A) in
/-- Across the 2-cells at a vertex, on the darts that start there. -/
def _root_.TuraevViro.DartComplex.linkTurn (v : A.Vertex) : Perm {x // A.vertex x = v} :=
  A.turn.subtypePerm fun x => by rw [A.vertex_turn]

/-- **The link of a vertex is a sphere or a disc** when the closed link is a sphere. -/
theorem isGenusZero_link_iff
    (hs : ∀ x ∈ A.outer, ∀ y ∈ A.outer, A.vertex x = A.vertex y → A.rot.SameCycle x y)
    (d : Σ p, G.Dart p) :
    IsGenusZero (A.linkAround (A.vertex (κ d))) (A.linkTurn (A.vertex (κ d))) ↔
      (G.IsBoundaryVertex (G.vertexOf d) → G.twiceLinkEulerChar (G.vertexOf d) = 2) ∧
      (¬ G.IsBoundaryVertex (G.vertexOf d) → G.twiceLinkEulerChar (G.vertexOf d) = 4) := by
  classical
  set v := G.vertexOf d with hv
  set σ := A.linkAround (A.vertex (κ d)) with hσ
  set α := A.linkTurn (A.vertex (κ d)) with hα
  have := Fintype.ofFinite {x // A.vertex x = A.vertex (κ d)}
  have hα₁ : ∀ x, α (α x) = x := fun x => Subtype.ext (A.turn_turn x.1)
  have hα₂ : ∀ x, α x ≠ x := fun x hx => A.turn_ne x.1 (congrArg Subtype.val hx)
  have hκ : ∀ {d' : Σ p, G.Dart p}, A.vertex (κ d') = A.vertex (κ d) ↔ G.vertexOf d' = v :=
    (h.vertexOf_eq_iff hA).symm
  have hcard := card_eq_two_mul_numOrbits hα₁ hα₂
  have := fun p => Finite.of_surjective _ (G.sphere p).vert_surjective
  have hσα : ∀ x, ((σ * α) x).1 = A.rot x.1 := fun x => A.around_turn x.1
  have hV : numOrbits {σ} = Nat.card (Quot.mk G.SameDirection '' {e | G.vertexOf e = v}) := by
    obtain ⟨g, hg, hgr⟩ := h.exists_direction hA
    have key : ∀ x : {x // A.vertex x = A.vertex (κ d)}, ∃ e, A.around.SameCycle x.1 (κ e) ∧
        g x.1 = Quot.mk _ e ∧ G.vertexOf e = v := fun x => by
      by_cases hx : x.1 ∈ A.outer
      · obtain ⟨e, he⟩ := h.exists_eq (around_notMem hx)
        exact ⟨e, by rw [he, Perm.sameCycle_apply_right], by rw [← hg, he, hgr],
          hκ.1 (by rw [he, A.vertex_around, x.2])⟩
      · obtain ⟨e, he⟩ := h.exists_eq hx
        exact ⟨e, he ▸ .refl _ _, by rw [← hg, he], hκ.1 (by rw [he, x.2])⟩
    refine numOrbits_singleton_eq_card_of_classifier σ (fun x => ⟨g x.1, ?_⟩)
      (fun x => Subtype.ext (hgr x.1)) ?_ fun x y hxy => ?_
    · obtain ⟨e, -, he, he'⟩ := key x
      exact ⟨e, he', he.symm⟩
    · rintro ⟨_, e, he, rfl⟩
      exact ⟨⟨κ e, hκ.2 he⟩, Subtype.ext (hg e)⟩
    · obtain ⟨e, he, he', -⟩ := key x
      obtain ⟨e₁, he₁, he₁', -⟩ := key y
      rw [hσ, DartComplex.linkAround, Perm.sameCycle_subtypePerm]
      exact he.trans ((h.sameCycle_around (he' ▸ he₁' ▸ congrArg Subtype.val hxy)).trans he₁.symm)
  have hF : numOrbits {σ * α} = Nat.card ({w : Σ p, G.Vertex p // Quot.mk G.SameVertex w = v} ⊕
      {_u : Unit // G.IsBoundaryVertex v}) := by
    have hw : ∀ {x : {x // A.vertex x = A.vertex (κ d)}} {e}, κ e = x.1 →
        Quot.mk G.SameVertex (G.vert e) = v := fun {x} {e} he => hκ.1 (by rw [he, x.2])
    let c : {x // A.vertex x = A.vertex (κ d)} →
        {w : Σ p, G.Vertex p // Quot.mk G.SameVertex w = v} ⊕ {_u : Unit // G.IsBoundaryVertex v} :=
      fun x => if hx : x.1 ∈ A.outer then .inr ⟨(), (h.isBoundaryVertex_iff hA).2 ⟨_, hx, x.2⟩⟩
        else .inl ⟨_, hw (h.exists_eq hx).choose_spec⟩
    have hc₁ : ∀ x, x.1 ∈ A.outer → ∃ u, c x = .inr u := fun x hx => ⟨_, dif_pos hx⟩
    have hc₂ : ∀ x e, (he : κ e = x.1) → c x = .inl ⟨G.vert e, hw he⟩ := fun x e he => by
      have hx : x.1 ∉ A.outer := he ▸ h.notMem_outer e
      refine (dif_neg hx).trans (congrArg Sum.inl (Subtype.ext (congrArg G.vert ?_)))
      exact h.injective ((h.exists_eq hx).choose_spec.trans he.symm)
    refine numOrbits_singleton_eq_card_of_classifier (σ * α) c (fun x => ?_) ?_ fun x y hxy => ?_
    · by_cases hx : x.1 ∈ A.outer
      · obtain ⟨u, hu⟩ := hc₁ x hx
        obtain ⟨u', hu'⟩ := hc₁ ((σ * α) x) (by rwa [hσα, A.rot_mem_outer_iff])
        rw [hu, hu', Subsingleton.elim u u']
      · obtain ⟨e, he⟩ := h.exists_eq hx
        rw [hc₂ x e he, hc₂ _ (G.rot e) (by rw [h.rot_apply, he, hσα])]
        exact congrArg Sum.inl (Subtype.ext (G.vert_rot e))
    · rintro (⟨⟨p, w⟩, hw'⟩ | ⟨u, hu⟩)
      · obtain ⟨e, rfl⟩ := (G.sphere p).vert_surjective w
        exact ⟨⟨κ ⟨p, e⟩, hκ.2 hw'⟩, hc₂ _ ⟨p, e⟩ rfl⟩
      · obtain ⟨x, hx, hx'⟩ := (h.isBoundaryVertex_iff hA).1 hu
        obtain ⟨u', hu'⟩ := hc₁ ⟨x, hx'⟩ hx
        exact ⟨⟨x, hx'⟩, hu'.trans (congrArg Sum.inr (Subsingleton.elim _ _))⟩
    · rw [← Perm.sameCycle_iff_of_embedding (f := A.rot) (fun x => (hσα x).symm)
        Subtype.val_injective]
      by_cases hx : x.1 ∈ A.outer
      · obtain ⟨u, hu⟩ := hc₁ x hx
        by_cases hy : y.1 ∈ A.outer
        · exact hs _ hx _ hy (x.2.trans y.2.symm)
        · obtain ⟨e, he⟩ := h.exists_eq hy
          rw [hu, hc₂ y e he] at hxy
          exact absurd hxy Sum.inr_ne_inl
      · obtain ⟨e, he⟩ := h.exists_eq hx
        rw [hc₂ x e he] at hxy
        by_cases hy : y.1 ∈ A.outer
        · obtain ⟨u, hu⟩ := hc₁ y hy
          rw [hu] at hxy
          exact absurd hxy Sum.inl_ne_inr
        · obtain ⟨e', he'⟩ := h.exists_eq hy
          rw [hc₂ y e' he'] at hxy
          rw [← he, ← he']
          exact (Perm.sameCycle_iff_of_embedding (fun x => (h.rot_apply x).symm) h.injective e e').2
            ((G.vert_eq_iff e e').1 (congrArg Subtype.val (Sum.inl_injective hxy)))
  have hc : numOrbits {σ, α} = 1 := by
    rw [numOrbits_pair, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => ?_⟩, ⟨Quotient.mk _ ⟨κ d, rfl⟩⟩⟩
    induction x using Quotient.ind with | _ x
    induction y using Quotient.ind with | _ y
    let r := Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α
    have key : ∀ {τ : Perm {x // A.vertex x = A.vertex (κ d)}} {τ' : Perm X},
        (∀ z, A.vertex (τ' z) = A.vertex z) → (∀ z, (τ z).1 = τ' z.1) →
        Perm.SameCycle.setoid τ ≤ r → ∀ z, (∃ hz, r x ⟨τ' z, hz⟩) = ∃ hz, r x ⟨z, hz⟩ :=
      fun {τ τ'} hv' hτ hle z => propext <| by
        have h₁ : ∀ hz hz', r ⟨z, hz⟩ ⟨τ' z, hz'⟩ := fun hz hz' => hle <| by
          rw [← show τ ⟨z, hz⟩ = ⟨τ' z, hz'⟩ from Subtype.ext (hτ _)]
          exact Perm.sameCycle_apply_right.2 (.refl _ _)
        exact ⟨fun ⟨hz, hr⟩ => ⟨hv' z ▸ hz, r.trans' hr (r.symm' (h₁ _ _))⟩,
          fun ⟨hz, hr⟩ => ⟨(hv' z).trans hz, r.trans' hr (h₁ _ _)⟩⟩
    exact Quotient.sound ((DartComplex.apply_eq_of_vertex_eq (φ := fun z => ∃ hz, r x ⟨z, hz⟩)
      (key A.vertex_turn (fun _ => rfl) le_sup_right)
      (key A.vertex_around (fun _ => rfl) le_sup_left) (x.2.trans y.2.symm)).mp
        ⟨x.2, r.refl' _⟩).2
  have hX : Nat.card {x // A.vertex x = A.vertex (κ d)} =
      {e | G.vertexOf e = v ∧ G.IsInterior e}.ncard +
        2 * {e | G.vertexOf e = v ∧ ¬ G.IsInterior e}.ncard := by
    have h₁ := Set.ncard_inter_add_ncard_sdiff_eq_ncard {e | G.vertexOf e = v} {e | G.IsInterior e}
    have h₂ : Nat.card ({e : Σ p, G.Dart p // G.vertexOf e = v} ⊕
        {e : Σ p, G.Dart p // G.vertexOf e = v ∧ ¬ G.IsInterior e}) =
          Nat.card {x // A.vertex x = A.vertex (κ d)} := by
      refine Nat.card_congr (Equiv.ofBijective (Sum.elim (fun e => ⟨κ e.1, hκ.2 e.2⟩) fun e =>
        ⟨A.turn (κ e.1), by rw [A.vertex_turn, hκ.2 e.2.1]⟩) ⟨?_, fun x => ?_⟩)
      · rintro (e | e) (e' | e') he
        · exact congrArg Sum.inl (Subtype.ext (h.injective (congrArg Subtype.val he)))
        · have he : κ e.1 = A.turn (κ e'.1) := congrArg Subtype.val he
          exact absurd (he ▸ h.turn_mem_outer_iff.2 e'.2.2) (h.notMem_outer e.1)
        · have he : A.turn (κ e.1) = κ e'.1 := congrArg Subtype.val he
          exact absurd (he ▸ h.turn_mem_outer_iff.2 e.2.2) (h.notMem_outer e'.1)
        · exact congrArg Sum.inr (Subtype.ext (h.injective (A.turn.injective
            (congrArg Subtype.val he))))
      · by_cases hx : x.1 ∈ A.outer
        · obtain ⟨e, he, he'⟩ := h.exists_turn_eq hx
          exact ⟨.inr ⟨e, hκ.1 (by rw [he, A.vertex_turn, x.2]), he'⟩,
            Subtype.ext (by simp only [Sum.elim_inr, he, A.turn_turn])⟩
        · obtain ⟨e, he⟩ := h.exists_eq hx
          exact ⟨.inl ⟨e, hκ.1 (by rw [he, x.2])⟩, Subtype.ext he⟩
    have h₃ : Nat.card {e : Σ p, G.Dart p // G.vertexOf e = v} = {e | G.vertexOf e = v}.ncard := rfl
    have h₄ : Nat.card {e : Σ p, G.Dart p // G.vertexOf e = v ∧ ¬ G.IsInterior e} =
      {e | G.vertexOf e = v ∧ ¬ G.IsInterior e}.ncard := rfl
    rw [← h₂, Nat.card_sum, h₃, h₄, ← h₁, two_mul, ← add_assoc]
    rfl
  have hB : Nat.card {_u : Unit // G.IsBoundaryVertex v} =
      if G.IsBoundaryVertex v then 1 else 0 := by
    split_ifs with hb
    · exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨⟨(), hb⟩⟩⟩
    · exact @Nat.card_of_isEmpty _ ⟨fun u => hb u.2⟩
  rw [isGenusZero_iff_euler _ _ hα₁ hα₂, hc, hV, hF, CellGluing.twiceLinkEulerChar]
  rw [Nat.card_eq_fintype_card, hcard] at hX
  rw [Nat.card_sum, hB]
  have h₁ := Nat.card_coe_set_eq (Quot.mk G.SameDirection '' {e | G.vertexOf e = v})
  have h₂ := Nat.card_coe_set_eq {w : Σ p, G.Vertex p | Quot.mk G.SameVertex w = v}
  change Nat.card {w : Σ p, G.Vertex p // Quot.mk G.SameVertex w = v} = _ at h₂
  by_cases hb : G.IsBoundaryVertex v
  · simp only [hb, if_true, true_imp_iff, not_true_eq_false, false_imp_iff, and_true]
    omega
  · simp only [hb, if_false, false_imp_iff, not_false_eq_true, true_imp_iff, true_and]
    omega

end HasDarts

end TuraevViro.CellGluing
