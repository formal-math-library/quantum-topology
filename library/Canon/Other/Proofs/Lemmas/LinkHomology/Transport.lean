import Canon.Other.Proofs.Lemmas.LinkHomology.SupportedChains

/-!
# Transporting labelled circles between states

A map of points between two diagrams that respects the circles of two states carries labellings of
one state to labellings of the other. When this happens at both ends of a cube edge, with the
crossing of the edge mapped slot by slot, the coefficients of the edge agree.
-/

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

variable {D D' : UnorientedDiagram} {R : Type*} [CommRing R]

theorem markedCircle_surjective (B : Finset (Fin D.numCrossings)) (C : D.Circle B) :
    ∃ p, markedCircle p B = C := D.circleOf_surjective B C

theorem markedCircle_inl_eq_iff (B : Finset (Fin D.numCrossings))
    {x y : Fin D.numCrossings × Fin 4} :
    markedCircle (.inl x) B = markedCircle (.inl y) B ↔ D.stateSetoid B x y :=
  D.circleThrough_eq_iff B

theorem markedCircle_inr_ne_inl (B : Finset (Fin D.numCrossings)) (i : Fin D.numFreeCircles)
    (x : Fin D.numCrossings × Fin 4) :
    markedCircle (.inr i) B ≠ markedCircle (.inl x) B := Sum.inr_ne_inl

theorem markedCircle_inr_eq_iff (B : Finset (Fin D.numCrossings)) {i : Fin D.numFreeCircles}
    {q : MarkedPoint D} : markedCircle (.inr i) B = markedCircle q B ↔ q = .inr i := by
  rcases q with x | j
  · simp [markedCircle, circleThrough]
  · simp [markedCircle, eq_comm]

/-- Generators with one state and the same label at every point are equal. -/
theorem generator_ext {g g' : KhovanovGenerator D} (hs : g.state = g'.state)
    (h : ∀ p, g.label (markedCircle p g.state) = g'.label (markedCircle p g'.state)) : g = g' := by
  obtain ⟨B, l⟩ := g
  obtain ⟨B', l'⟩ := g'
  obtain rfl : B = B' := hs
  congr 1
  funext C
  obtain ⟨p, rfl⟩ := markedCircle_surjective B C
  exact h p

/-- A function of points that is constant on the circles of a state is a labelling. -/
theorem exists_generator (B : Finset (Fin D.numCrossings)) (w : MarkedPoint D → KhovanovLabel)
    (hw : ∀ p q, markedCircle p B = markedCircle q B → w p = w q) :
    ∃ g : KhovanovGenerator D, g.state = B ∧ ∀ p, g.label (markedCircle p g.state) = w p :=
  ⟨⟨B, fun C => w (markedCircle_surjective B C).choose⟩, rfl,
    fun p => hw _ p (markedCircle_surjective B _).choose_spec⟩

theorem agreeAwayFrom_iff (c : Fin D.numCrossings) (g k : KhovanovGenerator D) :
    AgreeAwayFrom c g k ↔ ∀ p, markedCircle p g.state ≠ markedCircle (.inl (c, 0)) g.state →
      markedCircle p g.state ≠ markedCircle (.inl (c, 2)) g.state →
      g.label (markedCircle p g.state) = k.label (markedCircle p k.state) := by
  constructor
  · rintro ⟨hx, hi⟩ (x | i) h₀ h₂
    exacts [hx x h₀ h₂, hi i]
  · exact fun H => ⟨fun x h₀ h₂ => H (.inl x) h₀ h₂,
      fun i => H (.inr i) (markedCircle_inr_ne_inl _ _ _) (markedCircle_inr_ne_inl _ _ _)⟩

/-- A map of points respects the circles of two states: two points share a circle exactly if
their images do. -/
def CirclesAgree (φ : MarkedPoint D → MarkedPoint D') (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) : Prop :=
  ∀ p q, markedCircle (φ p) B' = markedCircle (φ q) B' ↔ markedCircle p B = markedCircle q B

/-- Cube edges with corresponding circles and labels at both ends have the same coefficient, if
the slots `0` and `2` of the one crossing go to the circles of those of the other, in this order
or, for an edge that merges where it does not split, in the other. A circle of the larger diagram
that no point is mapped to must keep its label along the edge. -/
theorem edgeCoeff_transport_circles {h t : R} {φ : MarkedPoint D → MarkedPoint D'}
    {c : Fin D.numCrossings} {c' : Fin D'.numCrossings} {g k : KhovanovGenerator D}
    {g' k' : KhovanovGenerator D'} (hg : CirclesAgree φ g.state g'.state)
    (hk : CirclesAgree φ k.state k'.state)
    (hgl : ∀ p, g'.label (markedCircle (φ p) g'.state) = g.label (markedCircle p g.state))
    (hkl : ∀ p, k'.label (markedCircle (φ p) k'.state) = k.label (markedCircle p k.state))
    {i j : Fin 4} (hij : i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0 ∧
      (D.circleThrough g.state (c, 0) ≠ D.circleThrough g.state (c, 2) →
        D.circleThrough k.state (c, 0) = D.circleThrough k.state (c, 2)))
    (hg₀ : markedCircle (φ (.inl (c, 0))) g'.state = markedCircle (.inl (c', i)) g'.state)
    (hg₂ : markedCircle (φ (.inl (c, 2))) g'.state = markedCircle (.inl (c', j)) g'.state)
    (hk₀ : markedCircle (φ (.inl (c, 0))) k'.state = markedCircle (.inl (c', i)) k'.state)
    (hk₂ : markedCircle (φ (.inl (c, 2))) k'.state = markedCircle (.inl (c', j)) k'.state)
    (hcover : ∀ q, (∃ p, markedCircle q g'.state = markedCircle (φ p) g'.state ∧
        markedCircle q k'.state = markedCircle (φ p) k'.state) ∨
      g'.label (markedCircle q g'.state) = k'.label (markedCircle q k'.state)) :
    edgeCoeff h t c' g' k' = edgeCoeff h t c g k := by
  have hG : D'.circleThrough g'.state (c', i) = D'.circleThrough g'.state (c', j) ↔
      D.circleThrough g.state (c, 0) = D.circleThrough g.state (c, 2) := by
    have := hg (.inl (c, 0)) (.inl (c, 2))
    rwa [hg₀, hg₂] at this
  have hK : D'.circleThrough k'.state (c', i) = D'.circleThrough k'.state (c', j) ↔
      D.circleThrough k.state (c, 0) = D.circleThrough k.state (c, 2) := by
    have := hk (.inl (c, 0)) (.inl (c, 2))
    rwa [hk₀, hk₂] at this
  have lg₀ : g'.label (D'.circleThrough g'.state (c', i)) =
      g.label (D.circleThrough g.state (c, 0)) := (congrArg g'.label hg₀).symm.trans (hgl _)
  have lg₂ : g'.label (D'.circleThrough g'.state (c', j)) =
      g.label (D.circleThrough g.state (c, 2)) := (congrArg g'.label hg₂).symm.trans (hgl _)
  have lk₀ : k'.label (D'.circleThrough k'.state (c', i)) =
      k.label (D.circleThrough k.state (c, 0)) := (congrArg k'.label hk₀).symm.trans (hkl _)
  have lk₂ : k'.label (D'.circleThrough k'.state (c', j)) =
      k.label (D.circleThrough k.state (c, 2)) := (congrArg k'.label hk₂).symm.trans (hkl _)
  have hagree : AgreeAwayFrom c' g' k' ↔ AgreeAwayFrom c g k := by
    rw [agreeAwayFrom_iff, agreeAwayFrom_iff]
    constructor
    · intro H p h₀ h₂
      have h₀' : markedCircle (φ p) g'.state ≠ markedCircle (.inl (c', i)) g'.state :=
        fun e => h₀ ((hg p (.inl (c, 0))).1 (e.trans hg₀.symm))
      have h₂' : markedCircle (φ p) g'.state ≠ markedCircle (.inl (c', j)) g'.state :=
        fun e => h₂ ((hg p (.inl (c, 2))).1 (e.trans hg₂.symm))
      have := H (φ p) (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> assumption)
        (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> assumption)
      rwa [hgl, hkl] at this
    · intro H q h₀ h₂
      rcases hcover q with ⟨p, hpg, hpk⟩ | hq
      · have h₀' : markedCircle q g'.state ≠ markedCircle (.inl (c', i)) g'.state := by
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> assumption
        have h₂' : markedCircle q g'.state ≠ markedCircle (.inl (c', j)) g'.state := by
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> assumption
        rw [hpg, hpk, hgl, hkl]
        exact H p (fun e => h₀' (hpg.trans (((hg _ _).2 e).trans hg₀)))
          (fun e => h₂' (hpg.trans (((hg _ _).2 e).trans hg₂)))
      · exact hq
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hmerge⟩
  · have lk : k'.label (D'.circleThrough k'.state (c', 0)) =
        k.label (D.circleThrough k.state (c, 0)) := lk₀
    simp only [edgeCoeff, hagree, ne_eq, hG, hK, lg₀, lg₂, lk₀, lk₂]
  · have hmul : ∀ u v w, frobeniusMul h t u v w = frobeniusMul h t v u w := by
      intro u v w
      cases u <;> cases v <;> cases w <;> simp [frobeniusMul]
    have hcomul : ∀ u v w, frobeniusComul h t u v w = frobeniusComul h t u w v := by
      intro u v w
      cases u <;> cases v <;> cases w <;> simp [frobeniusComul]
    rw [eq_comm] at hG hK
    simp only [edgeCoeff, hagree, ne_eq, hG, hK, lg₀, lg₂, lk₀, lk₂]
    by_cases hA : AgreeAwayFrom c g k
    swap
    · simp only [if_neg hA]
    by_cases h1 : D.circleThrough g.state (c, 0) = D.circleThrough g.state (c, 2)
    · simp only [if_pos hA, h1, not_true_eq_false, if_false]
      by_cases h2 : D.circleThrough k.state (c, 0) = D.circleThrough k.state (c, 2)
      · simp [h2]
      · simp only [h2, not_false_eq_true, if_true]
        exact hcomul _ _ _
    · simp only [if_pos hA, h1, not_false_eq_true, if_true]
      rw [hmerge h1]
      exact hmul _ _ _

/-- Cube edges with corresponding circles and labels at both ends have the same coefficient, if
the crossing of the edge is mapped slot by slot. -/
theorem edgeCoeff_transport {h t : R} {φ : MarkedPoint D → MarkedPoint D'}
    {c : Fin D.numCrossings} {c' : Fin D'.numCrossings} {g k : KhovanovGenerator D}
    {g' k' : KhovanovGenerator D'} (hg : CirclesAgree φ g.state g'.state)
    (hk : CirclesAgree φ k.state k'.state)
    (hgl : ∀ p, g'.label (markedCircle (φ p) g'.state) = g.label (markedCircle p g.state))
    (hkl : ∀ p, k'.label (markedCircle (φ p) k'.state) = k.label (markedCircle p k.state))
    (hc : ∀ s, φ (.inl (c, s)) = .inl (c', s))
    (hcover : ∀ q, (∃ p, markedCircle q g'.state = markedCircle (φ p) g'.state ∧
        markedCircle q k'.state = markedCircle (φ p) k'.state) ∨
      g'.label (markedCircle q g'.state) = k'.label (markedCircle q k'.state)) :
    edgeCoeff h t c' g' k' = edgeCoeff h t c g k :=
  edgeCoeff_transport_circles hg hk hgl hkl (Or.inl ⟨rfl, rfl⟩) (by rw [hc]) (by rw [hc])
    (by rw [hc]) (by rw [hc]) hcover

variable {S E : Finset (Fin D.numCrossings)} {S' F : Finset (Fin D'.numCrossings)}
  {e : Fin D.numCrossings → Fin D'.numCrossings} {φ : MarkedPoint D → MarkedPoint D'}

theorem eq_of_inter_sdiff {n : ℕ} {B B' S F G : Finset (Fin n)} (h₁ : B ∩ S = F)
    (h₂ : B \ S = G) (h₁' : B' ∩ S = F) (h₂' : B' \ S = G) : B = B' := by
  rw [← Finset.sdiff_union_inter B S, h₁, h₂, ← h₁', ← h₂', Finset.sdiff_union_inter]

/-- Where the map of points identifies the circles, transfer sends a generator to the generator
with the corresponding labels. -/
theorem exists_transferChains_single (g : KhovanovGenerator D) (hE : g.state ∩ S = E)
    {B' : Finset (Fin D'.numCrossings)} (hF : B' ∩ S' = F)
    (hB' : B' \ S' = (g.state \ S).image e)
    (hback : ∀ p q, markedCircle (φ p) B' = markedCircle (φ q) B' →
      markedCircle p g.state = markedCircle q g.state)
    (hcover : ∀ q, ∃ p, markedCircle q B' = markedCircle (φ p) B') :
    ∃ g' : KhovanovGenerator D', g'.state = B' ∧
      (∀ p, g'.label (markedCircle (φ p) g'.state) = g.label (markedCircle p g.state)) ∧
      transferChains R S E S' F e φ (Pi.single g 1) = Pi.single g' 1 := by
  choose π hπ using hcover
  obtain ⟨g', hs, hl⟩ := exists_generator B' (fun q => g.label (markedCircle (π q) g.state))
    fun p q hpq => congrArg g.label (hback _ _ (by rw [← hπ, ← hπ, hpq]))
  have hlab : ∀ p, g'.label (markedCircle (φ p) g'.state) = g.label (markedCircle p g.state) :=
    fun p => (hl (φ p)).trans (congrArg g.label (hback _ _ (hπ (φ p)).symm))
  refine ⟨g', hs, hlab, mulVecLin_ite_single fun k => ⟨fun ⟨_, h₁, h₂, hk⟩ => ?_, ?_⟩⟩
  · have hks : k.state = B' := eq_of_inter_sdiff h₁ h₂ hF hB'
    refine generator_ext (hks.trans hs.symm) fun q => ?_
    have hkq : k.label (markedCircle q k.state) = k.label (markedCircle (φ (π q)) k.state) := by
      obtain ⟨B, l⟩ := k
      obtain rfl : B = B' := hks
      exact congrArg l (hπ q)
    rw [hkq, hk, hl]
  · rintro rfl
    exact ⟨hE, hs ▸ hF, hs ▸ hB', hlab⟩

variable {F₁ F₂ : Finset (Fin D.numCrossings)} {ℓ : KhovanovLabel} {p₀ : MarkedPoint D}

/-- Where a resolution has one circle more, tensoring with a label on it sends a generator to the
generator with that label there and the old labels elsewhere. -/
theorem exists_adjoinCircle_single (g : KhovanovGenerator D) (hE : g.state ∩ S = F₁)
    {B' : Finset (Fin D.numCrossings)} (hF : B' ∩ S = F₂) (hB' : B' \ S = g.state \ S)
    (hout : ∀ p q, markedCircle p B' ≠ markedCircle p₀ B' →
      markedCircle p B' = markedCircle q B' →
      markedCircle p g.state = markedCircle q g.state) :
    ∃ g' : KhovanovGenerator D, g'.state = B' ∧
      g'.label (markedCircle p₀ g'.state) = ℓ ∧
      (∀ q, markedCircle q g'.state ≠ markedCircle p₀ g'.state →
        g'.label (markedCircle q g'.state) = g.label (markedCircle q g.state)) ∧
      adjoinCircle R D S F₁ F₂ p₀ ℓ (Pi.single g 1) = Pi.single g' 1 := by
  obtain ⟨g', hs, hl⟩ := exists_generator B' (fun q =>
      if markedCircle q B' = markedCircle p₀ B' then ℓ else g.label (markedCircle q g.state))
    fun p q hpq => by
      by_cases hp : markedCircle p B' = markedCircle p₀ B'
      · rw [if_pos hp, if_pos (hpq.symm.trans hp)]
      · rw [if_neg hp, if_neg fun hq => hp (hpq.trans hq)]
        exact congrArg g.label (hout p q hp hpq)
  obtain ⟨B, l⟩ := g'
  obtain rfl : B = B' := hs
  have hsmall : l (markedCircle p₀ B) = ℓ := (hl p₀).trans (if_pos rfl)
  have hlarge : ∀ q, markedCircle q B ≠ markedCircle p₀ B →
      l (markedCircle q B) = g.label (markedCircle q g.state) :=
    fun q hq => (hl q).trans (if_neg hq)
  refine ⟨⟨B, l⟩, rfl, hsmall, hlarge,
    mulVecLin_ite_single fun k => ⟨fun ⟨_, h₁, h₂, h₃, h₄⟩ => ?_, ?_⟩⟩
  · obtain ⟨B₂, l₂⟩ := k
    obtain rfl : B₂ = B := eq_of_inter_sdiff h₁ h₂ hF hB'
    refine generator_ext rfl fun q => ?_
    by_cases hq : markedCircle q B₂ = markedCircle p₀ B₂
    · exact (congrArg l₂ hq).trans (h₃.trans (hsmall.symm.trans (congrArg l hq.symm)))
    · exact (h₄ q hq).trans (hlarge q hq).symm
  · rintro rfl
    exact ⟨hE, hF, hB', hsmall, hlarge⟩

end Canon.LinkHomology
