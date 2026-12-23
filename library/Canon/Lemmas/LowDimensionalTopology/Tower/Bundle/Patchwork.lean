/-
Charted pieces glued along their boundaries, carried onto few triangles.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.RingGlue
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.StretchMap
import Canon.Lemmas.LowDimensionalTopology.Tower.Glue

/-!
# Patchworks

Families of triangles with convex charts are glued by a map of their vertices along their boundary
lists.  Each is carried onto a disc with a ring over its corners, the boundary by the places on the
stretches; the discs fit together, as a point on two boundaries has one place.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.IsPatchwork`, `patchFaces`, `patchTriangles`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.IsPatchwork.exists_discMaps`, `exists_patchMap`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {W G N : Type*} [DecidableEq W] [DecidableEq G] [DecidableEq N] {π : W → G}
  {K : N → Set (Finset W)} {l : N → List W} {P : Set G}

/-- A face of a triangle over the images in another one is within a side. -/
def IsSidePart (π : W → G) (l : List W) (σ σ' : Finset W) : Prop :=
  ∃ z ∈ closedEdges l, ∀ a ∈ σ, π a ∈ σ'.image π → a ∈ z

/-- Charted families glued along their lists. -/
structure IsPatchwork (π : W → G) (K : N → Set (Finset W)) (l : N → List W) (P : Set G)
    [Fintype W] : Prop where
  glued : IsGluedLists π l P
  chart : ∀ t, IsPolygonChart (K t) (l t) ∅
  edge : ∀ t, ∀ s ∈ closedEdges (l t), ∃ σ ∈ K t, s ⊆ σ
  inj : ∀ t, ∀ σ ∈ K t, InjOn π σ
  meet : ∀ t t', ∀ σ ∈ K t, ∀ σ' ∈ K t',
    (t = t' ∧ ∀ a ∈ σ, ∀ a' ∈ σ', π a = π a' → a = a') ∨
      (IsSidePart π (l t) σ σ' ∧ IsSidePart π (l t') σ' σ)

/-- The glued triangles. -/
def patchFaces (π : W → G) (K : N → Set (Finset W)) : Set (Finset G) :=
  {s | ∃ t, ∃ σ ∈ K t, s = σ.image π}

/-- The triangles of the discs in the common complex. -/
def patchTriangles [Fintype N] (π : W → G) (l : N → List W) (P : Set G) :
    Finset (Finset ((N × Option W) ⊕ G)) :=
  Finset.univ.biUnion fun t =>
    (ringTriangles (corners π l P t)).image fun ρ => ρ.image (ringEmb π t)

/-- The weights on a simplex form a closed set. -/
theorem isClosed_weightsOn {U : Type*} [Fintype U] (σ : Finset U) : IsClosed (weightsOn σ) := by
  have hs : weightsOn σ = trianglesSpace ({σ} : Set (Finset U)) := by simp [trianglesSpace]
  exact hs ▸ (isCompact_trianglesSpace _).isClosed

variable [Fintype W] [Fintype G] [Fintype N] {pos : G → G → ℝ} {place : N → W → W → ℝ}

omit [Fintype G] [Fintype N] in
/-- Boundary weights in the complex. -/
theorem push_ringEmb_elim (t : N) (y : W → ℝ) :
    pushWeights (ringEmb π t) (Sum.elim (0 : Option W → ℝ) y) =
      Sum.elim (0 : N × Option W → ℝ) (pushWeights π y) := by
  funext v
  rcases v with ⟨t', o⟩ | g
  · by_cases h : t' = t
    · subst h; simp [push_ringEmb_inl]
    · simp [push_ringEmb_inl_ne h]
  · simp only [pushWeights_eval, Sum.elim_inr, Fintype.sum_sum_type, Sum.elim_inl]
    simp [ringEmb]

omit [DecidableEq N] [Fintype N] in
/-- The weights of a list on a side are supported by its members. -/
theorem mem_list_of_edges {t : N} {x : W → ℝ} (hx : x ∈ trianglesSpace (closedEdges (l t)))
    {w : W} (hw : x w ≠ 0) : w ∈ l t := by
  obtain ⟨e, he, hxe⟩ := mem_trianglesSpace_closedEdges.1 hx
  obtain ⟨h1, h2⟩ := mem_of_mem_closedSides he
  by_contra hwl
  refine hw (hxe.2.2 w ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun e' => hwl (e' ▸ h1), fun e' => hwl (e' ▸ h2)⟩

omit [DecidableEq N] [Fintype N] in
/-- Places lie over the places of the images. -/
theorem push_placeMap (h : IsGluedLists π l P) (hp : IsPlacing π l P pos place) {t : N}
    {x : W → ℝ} (hx : x ∈ trianglesSpace (closedEdges (l t))) :
    pushWeights π (Fintype.linearCombination ℝ (place t) x) =
      Fintype.linearCombination ℝ pos (pushWeights π x) := by
  simp only [pushWeights, Fintype.linearCombination_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : x w = 0
  · simp [hw]
  congr 1
  simpa [Fintype.linearCombination_apply] using h.push_place hp (mem_list_of_edges hx hw)

omit [DecidableEq N] [Fintype N] in
/-- The images of weights on a side are weights on the image of the side. -/
theorem push_mem_geoSides {t : N} {x : W → ℝ} (hx : x ∈ trianglesSpace (closedEdges (l t))) :
    pushWeights π x ∈ trianglesSpace (geoSides π l) := by
  obtain ⟨e, he, hxe⟩ := mem_trianglesSpace_closedEdges.1 hx
  refine mem_iUnion₂.2 ⟨_, ⟨t, e.1, e.2, ⟨e, he, rfl⟩, rfl⟩, ?_⟩
  simpa [Finset.image_insert] using pushWeights_mem π hxe

namespace IsPatchwork

omit [DecidableEq N] [Fintype N] in
/-- **The discs.** -/
theorem exists_discMaps (h : IsPatchwork π K l P) (hp : IsPlacing π l P pos place) :
    ∃ (f : N → (W → ℝ) → Option W ⊕ W → ℝ) (g : N → (Option W ⊕ W → ℝ) → W → ℝ) (L : N → ℕ),
      ∀ t, L t ≤ ((K t).ncard + 1) * ((l t).length + 1) * (3 * (corners π l P t).length + 1) ∧
      BijOn (f t) (trianglesSpace (K t)) (trianglesSpace ↑(ringTriangles (corners π l P t))) ∧
      InvOn (g t) (f t) (trianglesSpace (K t))
        (trianglesSpace ↑(ringTriangles (corners π l P t))) ∧
      ContinuousOn (f t) (trianglesSpace (K t)) ∧
      ContinuousOn (g t) (trianglesSpace ↑(ringTriangles (corners π l P t))) ∧
      LowDimensionalTopology.Tower.HasPiecesOn (L t) (f t) (trianglesSpace (K t)) ∧
      LowDimensionalTopology.Tower.HasPiecesOn (L t) (g t)
        (trianglesSpace ↑(ringTriangles (corners π l P t))) ∧
      EqOn (f t) (fun x => Sum.elim (0 : Option W → ℝ) (Fintype.linearCombination ℝ (place t) x))
        (trianglesSpace (closedEdges (l t))) := by
  have hex := fun t => exists_disc (h.chart t) (h.glued.nodup t) (h.glued.three_le t)
    (IsGluedLists.nodup_corners h.glued.nodup t) (h.glued.three_le_corners t)
    (Fintype.linearCombination ℝ (place t)) (h.glued.bijOn_place hp t)
  choose f g L hL using hex
  exact ⟨f, g, L, hL⟩

/-- **The discs fit together.** -/
theorem exists_patchMap (h : IsPatchwork π K l P) (hp : IsPlacing π l P pos place)
    {f : N → (W → ℝ) → Option W ⊕ W → ℝ} {g : N → (Option W ⊕ W → ℝ) → W → ℝ} {L : N → ℕ}
    (hbij : ∀ t, BijOn (f t) (trianglesSpace (K t))
      (trianglesSpace ↑(ringTriangles (corners π l P t))))
    (hinv : ∀ t, InvOn (g t) (f t) (trianglesSpace (K t))
      (trianglesSpace ↑(ringTriangles (corners π l P t))))
    (hfc : ∀ t, ContinuousOn (f t) (trianglesSpace (K t)))
    (hgc : ∀ t, ContinuousOn (g t) (trianglesSpace ↑(ringTriangles (corners π l P t))))
    (hfp : ∀ t, LowDimensionalTopology.Tower.HasPiecesOn (L t) (f t) (trianglesSpace (K t)))
    (hgp : ∀ t, LowDimensionalTopology.Tower.HasPiecesOn (L t) (g t)
      (trianglesSpace ↑(ringTriangles (corners π l P t))))
    (hbd : ∀ t, EqOn (f t)
      (fun x => Sum.elim (0 : Option W → ℝ) (Fintype.linearCombination ℝ (place t) x))
      (trianglesSpace (closedEdges (l t)))) :
    ∃ (F : (G → ℝ) → (N × Option W) ⊕ G → ℝ) (Fi : ((N × Option W) ⊕ G → ℝ) → G → ℝ) (C : ℕ),
      C ≤ (∑ t, ((K t).ncard + (ringTriangles (corners π l P t)).card)) * (∑ t, L t) ∧
      BijOn F (trianglesSpace (patchFaces π K)) (trianglesSpace ↑(patchTriangles π l P)) ∧
      InvOn Fi F (trianglesSpace (patchFaces π K)) (trianglesSpace ↑(patchTriangles π l P)) ∧
      ContinuousOn F (trianglesSpace (patchFaces π K)) ∧
      ContinuousOn Fi (trianglesSpace ↑(patchTriangles π l P)) ∧
      LowDimensionalTopology.Tower.HasPiecesOn C F (trianglesSpace (patchFaces π K)) ∧
      LowDimensionalTopology.Tower.HasPiecesOn C Fi (trianglesSpace ↑(patchTriangles π l P)) ∧
      ∀ t, ∀ x ∈ trianglesSpace (K t),
        F (pushWeights π x) = pushWeights (ringEmb π t) (f t x) := by
  classical
  have hg := h.glued
  have hne : ∀ t, ∀ e ∈ sidesFrom (corners π l P t ++ (corners π l P t).take 1),
      π e.1 ≠ π e.2 := fun t e he => hg.corners_ne ⟨e, he, rfl⟩
  have hK : ∀ t x, x ∈ trianglesSpace (closedEdges (l t)) → x ∈ trianglesSpace (K t) :=
    fun t x hx => by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
      obtain ⟨σ, hσ, hsσ⟩ := h.edge t s hs
      exact IsPolygonChart.weightsOn_subset hsσ hσ hxs
  -- weights on the boundary
  have hbdry : ∀ t x, x ∈ trianglesSpace (closedEdges (l t)) →
      pushWeights (ringEmb π t) (f t x) = Sum.elim (0 : N × Option W → ℝ)
        (Fintype.linearCombination ℝ pos (pushWeights π x)) := fun t x hx => by
    rw [hbd t hx, push_ringEmb_elim, push_placeMap hg hp hx]
  have hinner : ∀ t x, x ∈ trianglesSpace (K t) → (∀ o, f t x (.inl o) = 0) →
      x ∈ trianglesSpace (closedEdges (l t)) := fun t x hx h0 => by
    obtain ⟨y, hy, hxy⟩ := exists_closedEdges_of_inner_eq_zero ((hbij t).mapsTo hx) h0
    obtain ⟨x', hx', rfl⟩ := (hg.bijOn_place hp t).surjOn hy
    have he : f t x' = f t x := by rw [hbd t hx', hxy]
    exact (hbij t).injOn (hK t x' hx') hx he ▸ hx'
  -- one place for one point
  have hwell : ∀ t t', ∀ x ∈ trianglesSpace (K t), ∀ x' ∈ trianglesSpace (K t'),
      pushWeights π x = pushWeights π x' →
        pushWeights (ringEmb π t) (f t x) = pushWeights (ringEmb π t') (f t' x') := by
    intro t t' x hx x' hx' hxx'
    obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 hx
    obtain ⟨σ', hσ', hxσ'⟩ := mem_iUnion₂.1 hx'
    have himg : ∀ {x x' : W → ℝ} {σ' : Finset W}, (∀ u, 0 ≤ x u) → x' ∈ weightsOn σ' →
        pushWeights π x = pushWeights π x' → ∀ a, x a ≠ 0 → π a ∈ σ'.image π := by
      intro x x' σ' hx hx' he a ha
      obtain ⟨b, hb, hxb⟩ := exists_of_pushWeights_ne_zero π
        (he ▸ pushWeights_ne_zero π hx ha)
      exact Finset.mem_image.2 ⟨b, by by_contra g; exact hxb (hx'.2.2 b g), hb⟩
    rcases h.meet t t' σ hσ σ' hσ' with ⟨rfl, hsame⟩ | ⟨⟨z, hz, hzin⟩, z', hz', hzin'⟩
    · -- the same lifts
      suffices x = x' by rw [this]
      have e : ∀ {x x' : W → ℝ} {σ σ' : Finset W}, x ∈ weightsOn σ → x' ∈ weightsOn σ' →
          InjOn π σ' → (∀ a ∈ σ, ∀ a' ∈ σ', π a = π a' → a = a') →
            pushWeights π x = pushWeights π x' → ∀ a, x a ≠ 0 → x a = x' a := by
        intro x x' σ σ' hx hx' hinj' hsame he a ha
        have haσ : a ∈ σ := by by_contra g; exact ha (hx.2.2 a g)
        obtain ⟨a', ha', hxa'⟩ := exists_of_pushWeights_ne_zero π
          (he ▸ pushWeights_ne_zero π hx.1 ha)
        have ha'σ : a' ∈ σ' := by by_contra g; exact hxa' (hx'.2.2 a' g)
        obtain rfl := hsame a haσ a' ha'σ ha'.symm
        have h1 := congrFun he (π a)
        rw [pushWeights_eval, pushWeights_eval, Finset.sum_eq_single a, Finset.sum_eq_single a,
          if_pos rfl, if_pos rfl] at h1
        · exact h1
        · intro b _ hb
          by_cases hb' : b ∈ σ'
          · rw [if_neg fun e => hb (hinj' hb' ha'σ e)]
          · simp [hx'.2.2 b hb']
        · simp
        · intro b _ hb
          by_cases hb' : b ∈ σ
          · rw [if_neg fun e => hb (hsame b hb' a ha'σ e)]
          · simp [hx.2.2 b hb']
        · simp
      funext a
      by_cases ha : x a = 0
      · by_cases ha' : x' a = 0
        · rw [ha, ha']
        · exact (e hxσ' hxσ (h.inj t σ hσ) (fun a ha b hb e' => (hsame b hb a ha e'.symm).symm)
            hxx'.symm a ha').symm
      · exact e hxσ hxσ' (h.inj t σ' hσ') hsame hxx' a ha
    · -- both on the boundary
      have hb : ∀ {t : N} {x x' : W → ℝ} {σ σ' z : Finset W}, x ∈ weightsOn σ →
          x' ∈ weightsOn σ' → z ∈ closedEdges (l t) → (∀ a ∈ σ, π a ∈ σ'.image π → a ∈ z) →
            pushWeights π x = pushWeights π x' → x ∈ trianglesSpace (closedEdges (l t)) :=
        fun {t x x' σ σ' z} hx hx' hz hzin he => mem_iUnion₂.2 ⟨z, hz, hx.1, hx.2.1, fun a ha => by
          by_contra hne
          exact ha (hzin a (by by_contra g; exact hne (hx.2.2 a g)) (himg hx.1 hx' he a hne))⟩
      rw [hbdry t x (hb hxσ hxσ' hz hzin hxx'),
        hbdry t' x' (hb hxσ' hxσ hz' hzin' hxx'.symm), hxx']
  -- one point for one place
  have hback : ∀ t t', ∀ x ∈ trianglesSpace (K t), ∀ x' ∈ trianglesSpace (K t'),
      pushWeights (ringEmb π t) (f t x) = pushWeights (ringEmb π t') (f t' x') →
        pushWeights π x = pushWeights π x' := by
    intro t t' x hx x' hx' he
    by_cases hin : ∃ o, f t x (.inl o) ≠ 0
    · obtain ⟨o, ho⟩ := hin
      have h1 := congrFun he (.inl (t, o))
      rw [push_ringEmb_inl] at h1
      obtain rfl : t' = t := by
        by_contra hne'
        rw [push_ringEmb_inl_ne (fun e => hne' e.symm)] at h1
        exact ho h1
      rw [(hbij t').injOn hx hx' (eq_of_push_ringEmb (IsGluedLists.nodup_corners hg.nodup t')
        (hne t') ((hbij t').mapsTo hx) ((hbij t').mapsTo hx') ⟨o, ho⟩ he)]
    · push Not at hin
      have hin' : ∀ o, f t' x' (.inl o) = 0 := fun o => by
        have h1 := congrFun he (.inl (t', o))
        rw [push_ringEmb_inl] at h1
        rw [← h1]
        by_cases ht : t' = t
        · subst ht; rw [push_ringEmb_inl, hin]
        · exact push_ringEmb_inl_ne ht _ _
      have hxb := hinner t x hx hin
      have hxb' := hinner t' x' hx' hin'
      rw [hbdry t x hxb, hbdry t' x' hxb'] at he
      refine hg.injOn_pos hp (push_mem_geoSides hxb) (push_mem_geoSides hxb') ?_
      exact funext fun g => congrFun he (.inr g)
  -- the map
  let F : (G → ℝ) → (N × Option W) ⊕ G → ℝ := fun y =>
    if hy : ∃ p : N × (W → ℝ), p.2 ∈ trianglesSpace (K p.1) ∧ pushWeights π p.2 = y then
      pushWeights (ringEmb π hy.choose.1) (f hy.choose.1 hy.choose.2) else 0
  have hF : ∀ t, ∀ x ∈ trianglesSpace (K t),
      F (pushWeights π x) = pushWeights (ringEmb π t) (f t x) := fun t x hx => by
    have hy : ∃ p : N × (W → ℝ), p.2 ∈ trianglesSpace (K p.1) ∧
        pushWeights π p.2 = pushWeights π x := ⟨(t, x), hx, rfl⟩
    simp only [F, dif_pos hy]
    exact hwell _ _ _ hy.choose_spec.1 _ hx hy.choose_spec.2
  let Fi := Function.invFunOn F (trianglesSpace (patchFaces π K))
  have hlift : ∀ t, ∀ σ ∈ K t, ∀ y ∈ weightsOn (σ.image π),
      liftWeights π σ y ∈ trianglesSpace (K t) ∧ pushWeights π (liftWeights π σ y) = y :=
    fun t σ hσ y hy => ⟨mem_iUnion₂.2 ⟨σ, hσ, liftWeights_mem (h.inj t σ hσ) hy⟩,
      push_liftWeights (h.inj t σ hσ) hy.2.2⟩
  have hrep : ∀ y ∈ trianglesSpace (patchFaces π K),
      ∃ t, ∃ x ∈ trianglesSpace (K t), pushWeights π x = y := fun y hy => by
    obtain ⟨_, ⟨t, σ, hσ, rfl⟩, hys⟩ := mem_iUnion₂.1 hy
    exact ⟨t, _, hlift t σ hσ y hys⟩
  have hpush : ∀ t, ∀ x ∈ trianglesSpace (K t),
      pushWeights π x ∈ trianglesSpace (patchFaces π K) := fun t x hx => by
    obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨_, ⟨t, σ, hσ, rfl⟩, pushWeights_mem π hxσ⟩
  have hring : ∀ t, ∀ ρ ∈ ringTriangles (corners π l P t), ∀ y ∈ weightsOn (ρ.image (ringEmb π t)),
      liftWeights (ringEmb π t) ρ y ∈ trianglesSpace ↑(ringTriangles (corners π l P t)) ∧
        pushWeights (ringEmb π t) (liftWeights (ringEmb π t) ρ y) = y :=
    fun t ρ hρ y hy => ⟨mem_iUnion₂.2 ⟨ρ, hρ, liftWeights_mem (injOn_ringEmb (hne t) t hρ) hy⟩,
      push_liftWeights (injOn_ringEmb (hne t) t hρ) hy.2.2⟩
  have hFbij : BijOn F (trianglesSpace (patchFaces π K))
      (trianglesSpace ↑(patchTriangles π l P)) := by
    refine ⟨fun y hy => ?_, fun y hy y' hy' he => ?_, fun v hv => ?_⟩
    · obtain ⟨t, x, hx, rfl⟩ := hrep y hy
      rw [hF t x hx]
      obtain ⟨ρ, hρ, hxρ⟩ := mem_iUnion₂.1 ((hbij t).mapsTo hx)
      refine mem_iUnion₂.2 ⟨_, ?_, pushWeights_mem _ hxρ⟩
      exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_image_of_mem _ hρ⟩
    · obtain ⟨t, x, hx, rfl⟩ := hrep y hy
      obtain ⟨t', x', hx', rfl⟩ := hrep y' hy'
      rw [hF t x hx, hF t' x' hx'] at he
      exact hback t t' x hx x' hx' he
    · obtain ⟨μ, hμ, hvμ⟩ := mem_iUnion₂.1 hv
      obtain ⟨t, -, hμ⟩ := Finset.mem_biUnion.1 hμ
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hμ
      obtain ⟨h1, h2⟩ := hring t ρ hρ v hvμ
      obtain ⟨x, hx, hfx⟩ := (hbij t).surjOn h1
      exact ⟨_, hpush t x hx, by rw [hF t x hx, hfx, h2]⟩
  have hFinv : InvOn Fi F (trianglesSpace (patchFaces π K))
      (trianglesSpace ↑(patchTriangles π l P)) := hFbij.invOn_invFunOn
  have hFi : ∀ t, ∀ ρ ∈ ringTriangles (corners π l P t), EqOn Fi
      (fun v => pushWeights π (g t (liftWeights (ringEmb π t) ρ v)))
      (weightsOn (ρ.image (ringEmb π t))) := fun t ρ hρ v hv => by
    obtain ⟨h1, h2⟩ := hring t ρ hρ v hv
    have hx := ((hbij t).symm (hinv t).symm).mapsTo h1
    conv_lhs => rw [← h2, ← (hinv t).2 h1, ← hF t _ hx]
    exact hFinv.1 (hpush t _ hx)
  have hFeq : ∀ t, ∀ σ ∈ K t, EqOn F
      (fun y => pushWeights (ringEmb π t) (f t (liftWeights π σ y))) (weightsOn (σ.image π)) :=
    fun t σ hσ y hy => by
      obtain ⟨h1, h2⟩ := hlift t σ hσ y hy
      conv_lhs => rw [← h2]
      exact hF t _ h1
  -- closed pieces
  let I := Σ t, {σ : Finset W // σ ∈ K t}
  let J := Σ t, {ρ : Finset (Option W ⊕ W) // ρ ∈ ringTriangles (corners π l P t)}
  have hX : trianglesSpace (patchFaces π K) = ⋃ i : I, weightsOn (i.2.1.image π) := by
    refine subset_antisymm (fun y hy => ?_) (iUnion_subset fun i y hy =>
      mem_iUnion₂.2 ⟨_, ⟨i.1, i.2.1, i.2.2, rfl⟩, hy⟩)
    obtain ⟨_, ⟨t, σ, hσ, rfl⟩, hys⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion.2 ⟨⟨t, σ, hσ⟩, hys⟩
  have hY : trianglesSpace (↑(patchTriangles π l P) : Set (Finset ((N × Option W) ⊕ G))) =
      ⋃ j : J, weightsOn (j.2.1.image (ringEmb π j.1)) := by
    refine subset_antisymm (fun y hy => ?_) (iUnion_subset fun j y hy => mem_iUnion₂.2 ⟨_,
      Finset.mem_biUnion.2 ⟨j.1, Finset.mem_univ _, Finset.mem_image_of_mem _ j.2.2⟩, hy⟩)
    obtain ⟨μ, hμ, hys⟩ := mem_iUnion₂.1 hy
    obtain ⟨t, -, hμ⟩ := Finset.mem_biUnion.1 hμ
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hμ
    exact mem_iUnion.2 ⟨⟨t, ρ, hρ⟩, hys⟩
  have hLsum : ∀ t, 1 * (L t * 1) ≤ ∑ t, L t := fun t => by
    simpa using Finset.single_le_sum (f := L) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  set S := ∑ t, ((K t).ncard + (ringTriangles (corners π l P t)).card) with hS
  have hIcard : Nat.card I ≤ S := by
    rw [Nat.card_sigma]
    exact Finset.sum_le_sum fun t _ => le_add_right (le_of_eq (Nat.card_coe_set_eq (K t)))
  have hJcard : Nat.card J ≤ S := by
    rw [Nat.card_sigma]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact le_add_left le_rfl
  refine ⟨F, Fi, S * ∑ t, L t, le_rfl, hFbij, hFinv, ?_, ?_, ?_, ?_, hF⟩
  · rw [hX]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun i => isClosed_weightsOn _)
      fun i => ?_
    refine ContinuousOn.congr ?_ (hFeq i.1 i.2.1 i.2.2)
    exact (pushWeights (ringEmb π i.1)).continuous_of_finiteDimensional.comp_continuousOn
      ((hfc i.1).comp (liftWeights π i.2.1).continuous_of_finiteDimensional.continuousOn
        fun y hy => (hlift i.1 i.2.1 i.2.2 y hy).1)
  · rw [hY]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun j => isClosed_weightsOn _)
      fun j => ?_
    refine ContinuousOn.congr ?_ (hFi j.1 j.2.1 j.2.2)
    exact (pushWeights π).continuous_of_finiteDimensional.comp_continuousOn
      ((hgc j.1).comp
        (liftWeights (ringEmb π j.1) j.2.1).continuous_of_finiteDimensional.continuousOn
        fun y hy => (hring j.1 j.2.1 j.2.2 y hy).1)
  · rw [hX, ← iUnion_congr_of_surjective (Finite.equivFin I).symm (Equiv.surjective _) fun _ => rfl]
    refine (HasPiecesOn.iUnion (K := ∑ t, L t) fun k => ?_).mono (Nat.mul_le_mul_right _ hIcard)
    set i := (Finite.equivFin I).symm k
    exact ((((hasPiecesOn_affine (pushWeights (ringEmb π i.1)).toAffineMap univ).comp
      ((hfp i.1).comp (hasPiecesOn_affine (liftWeights π i.2.1).toAffineMap _)
        fun y hy => (hlift i.1 i.2.1 i.2.2 y hy).1) (mapsTo_univ _ _)).congr
          fun y hy => (hFeq i.1 i.2.1 i.2.2 hy).symm)).mono (hLsum i.1)
  · rw [hY, ← iUnion_congr_of_surjective (Finite.equivFin J).symm (Equiv.surjective _) fun _ => rfl]
    refine (HasPiecesOn.iUnion (K := ∑ t, L t) fun k => ?_).mono (Nat.mul_le_mul_right _ hJcard)
    set j := (Finite.equivFin J).symm k
    exact ((((hasPiecesOn_affine (pushWeights π).toAffineMap univ).comp
      ((hgp j.1).comp (hasPiecesOn_affine (liftWeights (ringEmb π j.1) j.2.1).toAffineMap _)
        fun y hy => (hring j.1 j.2.1 j.2.2 y hy).1) (mapsTo_univ _ _)).congr
          fun y hy => (hFi j.1 j.2.1 j.2.2 hy).symm)).mono (hLsum j.1)

end IsPatchwork

end LowDimensionalTopology.Tower.Bundle
