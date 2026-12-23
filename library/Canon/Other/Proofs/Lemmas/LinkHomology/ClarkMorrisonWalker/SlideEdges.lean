import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StateReverse
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.VerticalEdges

/-!
# The normalised surfaces of a third move commute with the saddles off the triangle

The surface of the normalised component is vertical at each crossing off the triangle, and the
signs of the edges there are the same before and after the slide. So it commutes exactly with the
saddles there, and upside down as well.

## Main results

* `Canon.ClarkMorrisonWalker.Triangle.IsStandard.edgeMap_comp_normal`,
  `Canon.ClarkMorrisonWalker.Triangle.IsStandard.normal_reverse_comp_edgeMap`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology Sum CategoryTheory

variable {D D' : LinkDiagram} {B B₁ : Finset (Fin D.numCrossings)}
  {B' B₁' : Finset (Fin D'.numCrossings)}

section keys

theorem markKey_crossingMate (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (o : StateMark D B ⊕ StateMark D' B') :
    markKey (crossingMate σ B B' o) = Sum.elim
      (fun c => if IsDisorientedAt D' B' (σ c) then (inr (σ c), (markKey o).2)
        else (inl c, !(markKey o).2))
      (fun c => if IsDisorientedAt D B (σ.symm c) then (inl (σ.symm c), (markKey o).2)
        else (inr c, !(markKey o).2)) (markKey o).1 := by
  rcases o with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩
  · by_cases h : IsDisorientedAt D' B' (σ c)
    · simp [crossingMate, markKey, h]
    · simp [crossingMate, markKey, h]
  · by_cases h : IsDisorientedAt D B (σ.symm c)
    · simp [crossingMate, markKey, h]
    · simp [crossingMate, markKey, h]

theorem markKey_swap (o : StateMark D B ⊕ StateMark D' B') :
    markKey o.swap = Prod.map Sum.swap id (markKey o) := by
  rcases o with o | o <;> rfl

/-- A change that is vertical at a crossing is one with the ends exchanged. -/
theorem IsVerticalChange.swap {x : Fin D.numCrossings} {y : Fin D'.numCrossings}
    {join : EndPoint D D' → EndPoint D D' → Prop}
    {mate₀ : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    {mate₁ : StateMark D B₁ ⊕ StateMark D' B₁' → StateMark D B₁ ⊕ StateMark D' B₁'}
    (h : IsVerticalChange x y join mate₀ mate₁) :
    IsVerticalChange y x (fun z z' => join z'.swap z.swap) (fun o => (mate₀ o.swap).swap)
      fun o => (mate₁ o.swap).swap where
  pairing₀ := h.pairing₀.swap
  pairing₁ := h.pairing₁.swap
  isPositive_eq := h.isPositive_eq.symm
  not_lower := h.not_upper
  not_upper := h.not_lower
  lower := h.upper
  upper := h.lower
  lower_iff := h.upper_iff
  upper_iff := h.lower_iff
  join_slot k := h.join_slot k
  mate_vertical t := congrArg Sum.swap (h.mate_vertical_symm t)
  mate_eq o o₁ e := by
    have e' : markKey o.swap = markKey o₁.swap := by rw [markKey_swap, markKey_swap, e]
    rw [markKey_swap, markKey_swap, h.mate_eq _ _ e']

end keys

namespace Triangle

/-- What the triangles of third moves share: the corners come last and the order is kept, the two
signs on the sliding strand are exchanged and the others kept, and off the triangle the slots go
straight up and are outer. -/
structure IsStandard (T : Triangle D D') : Prop where
  /-- The corners on the sliding strand differ. -/
  corner_ne : T.a ≠ T.b
  /-- The order is kept. -/
  strictMono : StrictMono T.position
  /-- The corners on the sliding strand come after the crossings off the triangle. -/
  lt_corner : ∀ x, x ∉ T.corners → x < T.a ∧ x < T.b
  /-- The signs are kept, those on the sliding strand with their crossings. -/
  isPositive_eq : ∀ c, D'.isPositive (T.position (Equiv.swap T.a T.b c)) = D.isPositive c
  /-- The slots off the triangle go straight up. -/
  slide_eq : ∀ x k, x ∉ T.corners → T.slide (inl (x, k)) = inl (T.position x, k)
  /-- They are outer. -/
  isOuterPoint : ∀ x k, x ∉ T.corners → IsOuterPoint T.sides (inl (x, k))

variable {T : Triangle D D'}

theorem seamPosition_of_not_mem {x : Fin D.numCrossings} (hx : x ∉ T.corners) :
    T.seamPosition x = T.position x := by
  simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  unfold seamPosition
  split <;> simp [Equiv.swap_apply_of_ne_of_ne, hx.1, hx.2.1, hx.2.2]

namespace IsStandard

variable (h : T.IsStandard)
include h

theorem isPositive_of_not_mem {x : Fin D.numCrossings} (hx : x ∉ T.corners) :
    D'.isPositive (T.position x) = D.isPositive x := by
  simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  have := h.isPositive_eq x
  rwa [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2.1] at this

theorem isPositive_ab : D'.isPositive (T.position T.a) = D.isPositive T.b ∧
    D'.isPositive (T.position T.b) = D.isPositive T.a := by
  have ha := h.isPositive_eq T.a
  have hb := h.isPositive_eq T.b
  rw [Equiv.swap_apply_left] at ha
  rw [Equiv.swap_apply_right] at hb
  exact ⟨hb, ha⟩

/-- The normalised surfaces at two states that differ at a crossing off the triangle. -/
theorem isVerticalChange {x : Fin D.numCrossings} (hx : x ∉ T.corners)
    (h₀ : ¬IsDisorientedAt D B x) (h₁ : IsDisorientedAt D B₁ x)
    (hiff : ∀ c, c ≠ x → (c ∈ B ↔ c ∈ B₁)) :
    IsVerticalChange x (T.position x) T.slideOuter (T.normalMate B (B.image T.position))
      (T.normalMate B₁ (B₁.image T.position)) := by
  have hpos := h.isPositive_of_not_mem hx
  have hdis : ∀ A : Finset (Fin D.numCrossings),
      IsDisorientedAt D' (A.image T.position) (T.position x) ↔ IsDisorientedAt D A x :=
    fun A => by
    simp only [IsDisorientedAt, hpos, T.position.injective.mem_finset_image]
  have hl : ∀ c, c ≠ x → (IsDisorientedAt D B c ↔ IsDisorientedAt D B₁ c) :=
    fun c hc => by
    simp only [IsDisorientedAt, hiff c hc]
  have hu : ∀ c, c ≠ T.position x → (IsDisorientedAt D' (B.image T.position) c ↔
      IsDisorientedAt D' (B₁.image T.position) c) := by
    intro c hc
    obtain ⟨d, rfl⟩ := T.position.surjective c
    simp only [IsDisorientedAt, T.position.injective.mem_finset_image,
      hiff d fun e => hc (congrArg _ e)]
  have hσ := seamPosition_of_not_mem hx
  simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  refine ⟨T.isSeamPairing_normalMate _ _, T.isSeamPairing_normalMate _ _, hpos, h₀,
    fun e => h₀ ((hdis B).1 e), h₁, (hdis B₁).2 h₁, hl, hu, fun k => ?_, fun t => ?_, ?_⟩
  · exact ⟨inl (x, k), h.isOuterPoint x k (by simp [corners, hx]), rfl,
      congrArg inr (h.slide_eq x k (by simp [corners, hx])).symm⟩
  · -- the seams at the crossing
    unfold normalMate
    split
    · show (if x = T.a ∨ x = T.b ∨ x = T.c then _ else
        crossingMate T.position B₁ _ (inl (⟨x, h₁⟩, t))) = _
      rw [if_neg (by tauto)]
      exact dif_pos ((hdis B₁).2 h₁)
    · refine (dif_pos (show IsDisorientedAt D' _ (T.seamPosition x) by
        rw [hσ]; exact (hdis B₁).2 h₁)).trans ?_
      simp [hσ]
  -- the seams elsewhere
  have hσne : ∀ σ : Fin D.numCrossings ≃ Fin D'.numCrossings, σ x = T.position x →
      ∀ c : Fin D.numCrossings, c ≠ x → σ c ≠ T.position x := fun σ e c hc e' =>
    hc (σ.injective (e'.trans e.symm))
  have hσne' : ∀ σ : Fin D.numCrossings ≃ Fin D'.numCrossings, σ x = T.position x →
      ∀ c, c ≠ T.position x → σ.symm c ≠ x := fun σ e c hc e' =>
    hc ((σ.symm_apply_eq.1 e').trans e)
  have hcross : ∀ σ : Fin D.numCrossings ≃ Fin D'.numCrossings, σ x = T.position x →
      ∀ o o₁, markKey o = markKey o₁ →
        markKey (crossingMate σ B (B.image T.position) o) =
          markKey (crossingMate σ B₁ (B₁.image T.position) o₁) := by
    intro σ hσx o o₁ e
    rw [markKey_crossingMate, markKey_crossingMate, ← e]
    rcases o with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩
    · exact if_congr (hu _ (hσne σ hσx c fun e => h₀ (e ▸ hc))) rfl rfl
    · exact if_congr (hl _ (hσne' σ hσx c fun e => h₀ ((hdis B).1 (e ▸ hc)))) rfl rfl
  intro o o₁ e
  unfold normalMate
  split
  swap
  · exact hcross _ hσ o o₁ e
  have he := hcross T.position rfl o o₁ e
  rcases o with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩ <;>
    rcases o₁ with ⟨⟨c₁, hc₁⟩, t₁⟩ | ⟨⟨c₁, hc₁⟩, t₁⟩ <;>
    simp only [markKey, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, false_and] at e <;> obtain ⟨rfl, rfl⟩ := e
  · by_cases hK : c = T.a ∨ c = T.b ∨ c = T.c
    · have hne : Equiv.swap T.b T.c c ≠ x := by
        intro e
        rw [Equiv.swap_apply_def] at e
        split_ifs at e <;> subst e <;> tauto
      by_cases hd : IsDisorientedAt D B (Equiv.swap T.b T.c c)
      · simp [cyclicMate, hK, hd, (hl _ hne).1 hd, markKey]
      · simp [cyclicMate, hK, hd, mt (hl _ hne).2 hd, markKey]
    · simpa only [cyclicMate, Sum.elim_inl, if_neg hK] using he
  · by_cases hK : c = T.position T.a ∨ c = T.position T.b ∨ c = T.position T.c
    · have hne : Equiv.swap (T.position T.a) (T.position T.c) c ≠ T.position x := by
        intro e
        rw [Equiv.swap_apply_def] at e
        split_ifs at e with h₂ h₃
        · exact hx.2.2 (T.position.injective e).symm
        · exact hx.1 (T.position.injective e).symm
        · subst e; rcases hK with e | e | e
          exacts [hx.1 (T.position.injective e), hx.2.1 (T.position.injective e),
            hx.2.2 (T.position.injective e)]
      by_cases hd : IsDisorientedAt D' (B.image T.position)
          (Equiv.swap (T.position T.a) (T.position T.c) c)
      · simp [cyclicMate, hK, hd, (hu _ hne).1 hd, markKey]
      · simp [cyclicMate, hK, hd, mt (hu _ hne).2 hd, markKey]
    · simpa only [cyclicMate, Sum.elim_inr, if_neg hK] using he

/-- The edges off the triangle have the same signs before and after the slide. -/
theorem edgeSign_eq {x : Fin D.numCrossings} (hx : x ∉ T.corners) (hxB : x ∉ B) :
    edgeSign D' (B.image T.position) ((insert x B).image T.position) =
      edgeSign D B (insert x B) := by
  have hsdiff : insert x B \ B = {x} := by
    ext c; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hc => hc.1.resolve_right hc.2, fun e => ⟨.inl e, e ▸ hxB⟩⟩
  have hsdiff' : (insert x B).image T.position \ B.image T.position = {T.position x} := by
    rw [← Finset.image_sdiff _ _ T.position.injective, hsdiff, Finset.image_singleton]
  let g : Fin D.numCrossings → ℤ := fun c =>
    if x < c ∧ IsDisorientedAt D B c then -1 else 1
  let g' : Fin D.numCrossings → ℤ := fun c =>
    if x < c ∧ IsDisorientedAt D' (B.image T.position) (T.position c) then -1 else 1
  have hpow : ∀ p : Fin D.numCrossings → Prop, ∀ _ : DecidablePred p,
      (-1 : ℤ) ^ (Finset.univ.filter p).card = ∏ c, if p c then -1 else 1 := fun p _ => by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hlhs : edgeSign D' (B.image T.position) ((insert x B).image T.position) = ∏ c, g' c := by
    rw [edgeSign, laterDisoriented, hsdiff', Finset.sum_singleton, ← hpow _ inferInstance]
    refine congrArg _ (Finset.card_equiv T.position.symm fun c => ?_)
    obtain ⟨d, rfl⟩ := T.position.surjective c
    simp [h.strictMono.lt_iff_lt]
  have hrhs : edgeSign D B (insert x B) = ∏ c, g c := by
    rw [edgeSign, laterDisoriented, hsdiff, Finset.sum_singleton, ← hpow _ inferInstance]
  rw [hlhs, hrhs, ← Finset.prod_sdiff (Finset.subset_univ {T.a, T.b}),
    ← Finset.prod_sdiff (Finset.subset_univ {T.a, T.b}) (f := g), Finset.prod_pair h.corner_ne,
    Finset.prod_pair h.corner_ne]
  refine congrArg₂ _ (Finset.prod_congr rfl fun c hc => ?_) ?_
  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hc
    have := h.isPositive_eq c
    rw [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2] at this
    simp only [g, g', IsDisorientedAt, T.position.injective.mem_finset_image, this]
    exact if_congr Iff.rfl rfl rfl
  · obtain ⟨ha, hb⟩ := h.isPositive_ab
    obtain ⟨hla, hlb⟩ := h.lt_corner x hx
    simp only [g, g', IsDisorientedAt, T.position.injective.mem_finset_image, ha, hb, hla, hlb,
      true_and]
    cases decide (T.a ∈ B) <;> cases decide (T.b ∈ B) <;> cases D.isPositive T.a <;>
      cases D.isPositive T.b <;> simp

variable {R : Type} [CommRing R] {ω : Rˣ}

theorem edgeMap_pair {x : Fin D.numCrossings} (hx : x ∉ T.corners) (hxB : x ∉ B) :
    edgeMap ω D B (insert x B) = (edgeSign D B (insert x B) : R) •
        stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) B (insert x B)) (samePoint D) ∧
      edgeMap ω D' (B.image T.position) ((insert x B).image T.position) =
        (edgeSign D B (insert x B) : R) • stateHom R ω
          (isSeamPairing_crossingMate (Equiv.refl _) (B.image T.position)
            ((insert x B).image T.position)) (samePoint D') :=
  ⟨if_pos ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hxB⟩,
    (if_pos (⟨Finset.image_subset_image (Finset.subset_insert _ _), by
      rw [Finset.card_image_of_injective _ T.position.injective,
        Finset.card_image_of_injective _ T.position.injective,
        Finset.card_insert_of_notMem hxB]⟩ : IsEdge _ _)).trans
      (congrArg (fun s : ℤ => (s : R) • _) (h.edgeSign_eq hx hxB))⟩

/-- The normalised surface commutes with the saddles off the triangle. -/
theorem edgeMap_comp_normal {x : Fin D.numCrossings} (hx : x ∉ T.corners) (hxB : x ∉ B)
    (hchi : (stateSurface (T.isSeamPairing_normalMate B (B.image T.position))
        T.slideOuter).eulerChar =
      (stateSurface (T.isSeamPairing_normalMate (insert x B) ((insert x B).image T.position))
        T.slideOuter).eulerChar) :
    edgeMap ω D B (insert x B) ≫
        stateHom R ω (T.isSeamPairing_normalMate (insert x B) ((insert x B).image T.position))
          T.slideOuter =
      stateHom R ω (T.isSeamPairing_normalMate B (B.image T.position)) T.slideOuter ≫
        edgeMap ω D' (B.image T.position) ((insert x B).image T.position) := by
  obtain ⟨e, e'⟩ := h.edgeMap_pair (R := R) (ω := ω) hx hxB
  rw [e, e', Linear.smul_comp, Linear.comp_smul]
  refine congrArg (_ • ·) ?_
  cases hs : D.isPositive x
  · exact ((h.isVerticalChange hx (B := insert x B) (B₁ := B) (by simp [IsDisorientedAt, hs])
      (by simp [IsDisorientedAt, hs, hxB]) fun c hc => by simp [hc]).stateHom_comp_edge_symm
        hchi.symm).symm
  · exact ((h.isVerticalChange hx (B := B) (B₁ := insert x B)
      (by simp [IsDisorientedAt, hs, hxB])
      (by simp [IsDisorientedAt, hs]) fun c hc => by simp [hc]).stateHom_comp_edge hchi).symm

/-- Upside down it commutes with them too. -/
theorem normal_reverse_comp_edgeMap {x : Fin D.numCrossings} (hx : x ∉ T.corners) (hxB : x ∉ B)
    (hchi : (stateSurface (T.isSeamPairing_normalMate B (B.image T.position))
        T.slideOuter).eulerChar =
      (stateSurface (T.isSeamPairing_normalMate (insert x B) ((insert x B).image T.position))
        T.slideOuter).eulerChar) (hf hf₁) :
    (UndottedDisorientedCob.ofSurface
        (stateSurface (T.isSeamPairing_normalMate B (B.image T.position)) T.slideOuter).reverse hf :
          StateHom R ω (B.image T.position) B) ≫ edgeMap ω D B (insert x B) =
      edgeMap ω D' (B.image T.position) ((insert x B).image T.position) ≫
        UndottedDisorientedCob.ofSurface (stateSurface (T.isSeamPairing_normalMate (insert x B)
          ((insert x B).image T.position)) T.slideOuter).reverse hf₁ := by
  obtain ⟨e, e'⟩ := h.edgeMap_pair (R := R) (ω := ω) hx hxB
  rw [e, e', Linear.smul_comp, Linear.comp_smul, ofSurface_reverse_stateSurface,
    ofSurface_reverse_stateSurface]
  refine congrArg (_ • ·) ?_
  have hχ : ∀ (A : Finset (Fin D.numCrossings)),
      (stateSurface (T.isSeamPairing_normalMate A (A.image T.position)).swap
        fun z z' => T.slideOuter z'.swap z.swap).eulerChar =
      (stateSurface (T.isSeamPairing_normalMate A (A.image T.position)) T.slideOuter).eulerChar :=
    fun A => eulerChar_stateSurface_swap _ _
  cases hs : D.isPositive x
  · exact ((h.isVerticalChange hx (B := insert x B) (B₁ := B) (by simp [IsDisorientedAt, hs])
      (by simp [IsDisorientedAt, hs, hxB]) fun c hc => by simp [hc]).swap.stateHom_comp_edge_symm
        ((hχ _).trans (hchi.symm.trans (hχ _).symm)))
  · exact ((h.isVerticalChange hx (B := B) (B₁ := insert x B)
      (by simp [IsDisorientedAt, hs, hxB])
      (by simp [IsDisorientedAt, hs]) fun c hc => by simp [hc]).swap.stateHom_comp_edge
        ((hχ _).trans (hchi.trans (hχ _).symm)))

end IsStandard

end Triangle

end Canon.ClarkMorrisonWalker
