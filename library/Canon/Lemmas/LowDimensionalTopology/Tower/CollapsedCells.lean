/-
The map that closes the bands of a cut complex.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.MiddleCells
import Canon.Lemmas.LowDimensionalTopology.Tower.PlacedOrder

/-!
# Closing the bands

The points of a cut complex are weights on nested faces of its cells.  Sending the centre of each
face to the centre of its corners moved onto the discs is linear in the weights.  It keeps the
faces of the old complex, is onto, is one to one off the discs and takes exactly two points to
each point of a disc.

## Main results

* `LowDimensionalTopology.Tower.surjOn_collapseMap`, `LowDimensionalTopology.Tower.injOn_collapseMap`,
  `LowDimensionalTopology.Tower.ncard_collapseMap_preimage`: the collapse cuts along the discs.
* `LowDimensionalTopology.Tower.collapseMap_mem_disc_iff_forall`: its part over the discs is a subcomplex.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N} {x : τ × Fin 10 → ℕ}

/-- The placed points whose level at some disc differs from its own by a number in `R`. -/
def placedBand (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) (R : Set ℝ) : Set (Fin N → ℝ) :=
  ⋃ t, (fun y : stdSimplex ℝ (Fin 4) => placeMap V t y) '' flatBand x t R

/-- The weights of nested faces of the cells of the cut complex. -/
abbrev cutWeights (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) {A : Type*} [Fintype A]
    (f : A → Finset (Fin N → ℝ)) : Set (A → ℝ) :=
  chainSpace positionSides positionPoint (fun p : Σ t : τ, Position x t => placeMap V p.1) f

/-- A cell family cut down to one of its cells. -/
theorem isCellFamily_single {P W E : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [AddCommGroup E] [Module ℝ E] {I J : P → Type*}
    {T : ∀ p, J p → Finset (I p)} {H : ∀ p, I p → W → ℝ} {S : P → Set W} {v : ∀ p, J p → W}
    {e : P → W →ₗ[ℝ] E} {K : Set E} (h : IsCellFamily T H S v e K) (p : P) :
    IsCellFamily (fun q : {q // q = p} => T q.1) (fun q => H q.1) (fun q => S q.1)
      (fun q => v q.1) (fun q => e q.1) K where
  model q := h.model q.1
  corner_injective q := h.corner_injective q.1
  map_injective q := h.map_injective q.1
  corners q := h.corners q.1
  meet q r := h.meet q.1 r.1

/-- Weights on the faces of a cell, summed against values that depend on the faces alone. -/
theorem sum_cellWeights {P W E : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [AddCommGroup E] [Module ℝ E] [DecidableEq E] {I J : P → Type*} [∀ p, Fintype (J p)]
    [∀ p, Fintype (I p)] [∀ p, DecidableEq (I p)]
    {T : ∀ p, J p → Finset (I p)} {H : ∀ p, I p → W → ℝ} {U : P → Set W} {v : ∀ p, J p → W}
    {e : P → W →ₗ[ℝ] E} {K : Set E} (h : IsCellFamily T H U v e K)
    {A : Type*} [Fintype A] {f : A → Finset E} {y : A → ℝ} {p : P}
    (hp : ∀ a, y a ≠ 0 → IsFaceOf T v e p (f a)) (g : Finset E → E) (m : Finset (I p) → E)
    (hm : ∀ S, m S = g (Retriangulate.faceSet T v e p S)) :
    ∑ S, h.cellWeights f p y S • m S = ∑ a, y a • g (f a) := by
  classical
  simp only [IsCellFamily.cellWeights, Finset.sum_filter, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : y a = 0
  · simp [ha]
  obtain ⟨S, hS, hSa⟩ := hp a ha
  rw [Finset.sum_eq_single S (fun S' _ hne => ?_) (by simp), if_pos ⟨hS, hSa.symm⟩, hm, hSa]
  by_cases hp' : (∃ j, S' ⊆ T p j) ∧ f a = Retriangulate.faceSet T v e p S'
  · exact absurd (h.eq_of_faceSet_eq hp'.1 hS (hp'.2.symm.trans hSa.symm)) hne
  · rw [if_neg hp', zero_smul]

/-- If a point of nested faces lies in a cell, so do the faces. -/
theorem isFaceOf_of_chainPoint_mem {P W E : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    [AddCommGroup E] [Module ℝ E] [DecidableEq E] {I J : P → Type*} [∀ p, Fintype (J p)]
    [∀ p, Fintype (I p)] [∀ p, DecidableEq (I p)]
    {T : ∀ p, J p → Finset (I p)} {H : ∀ p, I p → W → ℝ} {S : P → Set W} {v : ∀ p, J p → W}
    {e : P → W →ₗ[ℝ] E} {K : Set E} (h : IsCellFamily T H S v e K)
    {A : Type*} [Fintype A] {f : A → Finset E} (hf : Injective f)
    (hfull : ∀ p C, IsFaceOf T v e p C → ∃ a, f a = C) {y : A → ℝ}
    (hy : y ∈ chainSpace T v e f) {p : P} (hp : chainPoint f y ∈ cell H S e p) :
    ∀ a, y a ≠ 0 → IsFaceOf T v e p (f a) := by
  have h' := isCellFamily_single h p
  obtain ⟨y', hy', he⟩ := (h'.image_chainPoint (f := f) fun q C hC => hfull q.1 C hC).superset
    (mem_iUnion.2 ⟨⟨p, rfl⟩, hp⟩)
  have hy'' : y' ∈ chainSpace T v e f :=
    ⟨hy'.1, fun a ha => (hy'.2.1 a ha).elim fun q hq => ⟨q.1, hq⟩, hy'.2.2⟩
  rw [← h.injOn_chainPoint hf hy'' hy he]
  intro a ha
  obtain ⟨⟨q, rfl⟩, hq⟩ := hy'.2.1 a ha
  exact hq

variable (h : IsLabelledNumbers V x)

/-- The marks of the cut complex moved onto the discs. -/
def collapseMark (z : Fin N → ℝ) : Fin N → ℝ :=
  open Classical in
  if hz : ∃ (c : Σ t : τ, Position x t) (j : CutCorner (positionCuts c.2)),
      placeMap V c.1 (positionPoint c j) = z
  then placeMap V hz.choose.1 (middlePoint h.numbers hz.choose.2 hz.choose_spec.choose) else z

include h

/-- At an end of an edge nothing moves; inside it the moved point is next to the point. -/
theorem middlePoint_spec (c : Σ t : τ, Position x t) (j : CutCorner (positionCuts c.2))
    {b : Fin 4} (hb : positionPoint c j b ≠ 0) :
    (∀ a, a ≠ b → positionPoint c j a = 0) ∧ middlePoint h.numbers c.2 j = positionPoint c j ∨
      ∃ a, a ≠ b ∧ positionPoint c j a ≠ 0 ∧ 0 < edgeGaps x c.1 a b ∧
        (∀ e, e ≠ a → e ≠ b → positionPoint c j e = 0) ∧
        ∃ n : ℕ, middlePoint h.numbers c.2 j b * edgeGaps x c.1 a b = n ∧
          |positionPoint c j b * edgeGaps x c.1 a b - n| ≤ 1 / 4 := by
  rcases j with ⟨a, ha⟩ | ⟨⟨q, a', b'⟩, hq⟩
  · have hab : a = b := by
      by_contra hne
      exact hb (Pi.single_eq_of_ne (Ne.symm hne) _)
    subst hab
    exact Or.inl ⟨fun e he => Pi.single_eq_of_ne he _, rfl⟩
  · obtain ⟨n, hN, hn, hnear⟩ := middlePoint_eq h.numbers c.2 q a' b' hq
    have hab : a' ≠ b' := by rintro rfl; linarith [hq.1, hq.2.1]
    have hd : 0 < positionCuts c.2 q b' - positionCuts c.2 q a' := by linarith [hq.1, hq.2.1]
    obtain ⟨h1, h2, h3⟩ := edgeZero_apply (l := positionCuts c.2 q) hab
    have ha0 : positionPoint c (.inr ⟨(q, a', b'), hq⟩) a' ≠ 0 := by
      show edgeZero (positionCuts c.2 q) a' b' a' ≠ 0
      rw [h1]
      exact (div_pos hq.2.1 hd).ne'
    have hb0 : positionPoint c (.inr ⟨(q, a', b'), hq⟩) b' ≠ 0 := by
      show edgeZero (positionCuts c.2 q) a' b' b' ≠ 0
      rw [h2]
      exact (div_pos (by linarith [hq.1]) hd).ne'
    have hsum : ∀ w : Fin 4 → ℝ, (∀ e, e ≠ a' → e ≠ b' → w e = 0) → ∑ e, w e = 1 →
        w a' = 1 - w b' := fun w hw h1 => by
      have hz : ∑ e, w e = w a' + w b' := by
        rw [← Finset.sum_pair hab]
        refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
        exact hw e he.1 he.2
      linarith
    right
    by_cases hbb : b = b'
    · subst hbb
      exact ⟨a', hab, ha0, hN, h3, n, hn, hnear⟩
    obtain rfl : b = a' := by_contra fun hne => hb (h3 b hne hbb)
    refine ⟨b', hab.symm, hb0, by rwa [edgeGaps_comm], fun e he he' => h3 e he' he, ?_⟩
    have hnle : n ≤ edgeGaps x c.1 b b' := by
      have h0 : middlePoint h.numbers c.2 (.inr ⟨(q, b, b'), hq⟩) b' ≤ 1 :=
        (edgeZero_mem_stdSimplex ((sign_middleCuts h.numbers c.2 q b).2.1 hq.1)
          ((sign_middleCuts h.numbers c.2 q b').1.1 hq.2.1)).1 |> fun hm =>
            hm.2 ▸ Finset.single_le_sum (f := edgeZero (middleCuts c.2 q) b b')
              (fun e _ => hm.1 e) (Finset.mem_univ b')
      exact_mod_cast hn ▸ mul_le_of_le_one_left (Nat.cast_nonneg _) h0
    refine ⟨edgeGaps x c.1 b b' - n, ?_⟩
    rw [edgeGaps_comm c.1 b' b, Nat.cast_sub hnle,
      hsum (middlePoint h.numbers c.2 (.inr ⟨(q, b, b'), hq⟩))
        (edgeZero_apply (l := middleCuts c.2 q) hab).2.2
        ((isCornerModel_middle h.numbers c.2).corner_mem _),
      hsum (positionPoint c (.inr ⟨(q, b, b'), hq⟩)) h3 (cutPoint_mem _), sub_mul,
      sub_mul, one_mul, hn]
    refine ⟨rfl, ?_⟩
    rw [abs_sub_comm]
    convert hnear using 2
    ring

/-- **The moved mark does not depend on the cell.** -/
theorem placeMap_middlePoint_eq {c c' : Σ t : τ, Position x t}
    {j : CutCorner (positionCuts c.2)} {j' : CutCorner (positionCuts c'.2)}
    (he : placeMap V c.1 (positionPoint c j) = placeMap V c'.1 (positionPoint c' j')) :
    placeMap V c.1 (middlePoint h.numbers c.2 j) =
      placeMap V c'.1 (middlePoint h.numbers c'.2 j') := by
  have hV := h.label_injective
  have hzero : ∀ (c : Σ t : τ, Position x t) (j : CutCorner (positionCuts c.2)) (b : Fin 4),
      positionPoint c j b = 0 → middlePoint h.numbers c.2 j b = 0 := by
    rintro c (a | ⟨⟨q, a, b'⟩, hq⟩) b h0
    · exact h0
    · have hab : a ≠ b' := by rintro rfl; linarith [hq.1, hq.2.1]
      have hd : 0 < positionCuts c.2 q b' - positionCuts c.2 q a := by linarith [hq.1, hq.2.1]
      obtain ⟨h1, h2, -⟩ := edgeZero_apply (l := positionCuts c.2 q) hab
      refine (edgeZero_apply (l := middleCuts c.2 q) hab).2.2 b ?_ ?_ <;> rintro rfl
      · exact (div_pos hq.2.1 hd).ne' (h1.symm.trans h0)
      · exact (div_pos (by linarith [hq.1]) hd).ne' (h2.symm.trans h0)
  have key : ∀ (c c' : Σ t : τ, Position x t) (j : CutCorner (positionCuts c.2))
      (j' : CutCorner (positionCuts c'.2)),
      placeMap V c.1 (positionPoint c j) = placeMap V c'.1 (positionPoint c' j') →
      ∀ b, positionPoint c j b ≠ 0 → placeMap V c.1 (middlePoint h.numbers c.2 j) (V c.1 b) =
        placeMap V c'.1 (middlePoint h.numbers c'.2 j') (V c.1 b) := by
    intro c c' j j' he b hb
    obtain ⟨b', hb', hbv⟩ := exists_label_of_ne_zero hV he hb
    rw [placeMap_apply_label hV, ← hb', placeMap_apply_label hV]
    have hb'0 : positionPoint c' j' b' ≠ 0 := hbv ▸ hb
    rcases middlePoint_spec h c j hb with ⟨hone, hm⟩ | ⟨a, hab, ha, hN, hz, n, hn, hnear⟩ <;>
      rcases middlePoint_spec h c' j' hb'0 with ⟨hone', hm'⟩ |
        ⟨a', hab', ha', hN', hz', n', hn', hnear'⟩
    · rw [hm, hm', hbv]
    · obtain ⟨e, he', hev⟩ := exists_label_of_ne_zero hV he.symm ha'
      have : e = b := by_contra fun hne => ha' (hev ▸ hone e hne)
      subst this
      exact absurd (hV _ (he'.symm.trans hb'.symm)) hab'
    · obtain ⟨e, he', hev⟩ := exists_label_of_ne_zero hV he ha
      have : e = b' := by_contra fun hne => ha (hev ▸ hone' e hne)
      subst this
      exact absurd (hV _ (he'.symm.trans hb')) hab
    · obtain ⟨e, he', hev⟩ := exists_label_of_ne_zero hV he ha
      obtain rfl : e = a' := by
        by_contra hne
        have heb : e = b' := by_contra fun hne' => ha (hev ▸ hz' e hne hne')
        subst heb
        exact hab (hV _ (he'.symm.trans hb'))
      rw [h.edgeGaps_eq c'.1 c.1 e b' a b he' hb'] at hn' hnear' hN'
      rw [hbv] at hnear'
      obtain rfl : n = n' := by
        have h1 := abs_le.1 hnear
        have h2 := abs_le.1 hnear'
        have e1 : (n : ℝ) < n' + 1 := by linarith
        have e2 : (n' : ℝ) < n + 1 := by linarith
        norm_cast at e1 e2
        omega
      exact mul_right_cancel₀ (Nat.cast_ne_zero.2 hN.ne') (hn.trans hn'.symm)
  funext v
  by_cases hex : ∃ b, V c.1 b = v ∧ positionPoint c j b ≠ 0
  · obtain ⟨b, rfl, hb⟩ := hex
    exact key c c' j j' he b hb
  by_cases hex' : ∃ b, V c'.1 b = v ∧ positionPoint c' j' b ≠ 0
  · obtain ⟨b, rfl, hb⟩ := hex'
    exact (key c' c j' j he.symm b hb).symm
  push Not at hex hex'
  have hz : ∀ (c : Σ t : τ, Position x t) (j : CutCorner (positionCuts c.2)),
      (∀ b, V c.1 b = v → positionPoint c j b = 0) →
        placeMap V c.1 (middlePoint h.numbers c.2 j) v = 0 := fun c j hc => by
    by_cases hv : ∃ b, V c.1 b = v
    · obtain ⟨b, rfl⟩ := hv
      rw [placeMap_apply_label hV, hzero c j b (hc b rfl)]
    · push Not at hv
      exact placeMap_apply_of_notMem _ _ hv
  rw [hz c j hex, hz c' j' hex']

/-- The moved mark of a corner. -/
theorem collapseMark_corner (c : Σ t : τ, Position x t) (j : CutCorner (positionCuts c.2)) :
    collapseMark h (placeMap V c.1 (positionPoint c j)) =
      placeMap V c.1 (middlePoint h.numbers c.2 j) := by
  have hz : ∃ (c' : Σ t : τ, Position x t) (j' : CutCorner (positionCuts c'.2)),
      placeMap V c'.1 (positionPoint c' j') = placeMap V c.1 (positionPoint c j) := ⟨c, j, rfl⟩
  rw [collapseMark, dif_pos hz]
  exact placeMap_middlePoint_eq h hz.choose_spec.choose_spec

/-- Different corners have different moved places. -/
theorem middlePoint_injective (c : Σ t : τ, Position x t) :
    Injective (middlePoint h.numbers c.2) := by
  intro j j' e
  have hm := isCornerModel_middle h.numbers c.2
  have hT : cutSides (positionCuts c.2) j = cutSides (positionCuts c.2) j' := Finset.ext fun i =>
    ⟨fun hi => by_contra fun hn => (hm.corner_pos j' i hn).ne' (e ▸ hm.corner_zero j i hi),
      fun hi => by_contra fun hn => (hm.corner_pos j i hn).ne' (e.symm ▸ hm.corner_zero j' i hi)⟩
  refine h.isCellFamily.corner_injective c (funext fun b => ?_)
  have h₀ : ∀ i ∈ cutSides (positionCuts c.2) j,
      cutForm (positionCuts c.2) i (positionPoint c j) =
        cutForm (positionCuts c.2) i (positionPoint c j') := fun i hi => by
    rw [(cutForm_cutPoint j i).1 hi, (cutForm_cutPoint j' i).1 (hT ▸ hi)]
  have hs : ∑ b, positionPoint c j b = ∑ b, positionPoint c j' b :=
    (show ∑ b, positionPoint c j b = 1 from cutPoint_mem j).trans
      (show ∑ b, positionPoint c j' b = 1 from cutPoint_mem j').symm
  rcases j with ⟨a, ha⟩ | ⟨⟨q, a, a'⟩, hq⟩
  · have hoff : ∀ e, e ≠ a → positionPoint c (.inl ⟨a, ha⟩) e = positionPoint c j' e :=
      fun e he => h₀ (.inl e) (by simp [cutSides, he])
    rcases eq_or_ne b a with rfl | hb
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ b),
        Finset.sum_congr rfl fun e he => hoff e (Finset.ne_of_mem_erase he)] at hs
      exact add_right_cancel hs
    · exact hoff b hb
  · have haa : a ≠ a' := by rintro rfl; linarith [hq.1, hq.2.1]
    set d := positionPoint c (.inr ⟨(q, a, a'), hq⟩) - positionPoint c j'
    have hoff : ∀ e, e ≠ a → e ≠ a' → d e = 0 := fun e h1 h2 =>
      sub_eq_zero.2 (h₀ (.inl e) (by simp [cutSides, h1, h2]))
    have hsum : ∀ m : Fin 4 → ℝ, ∑ e, d e * m e = d a * m a + d a' * m a' := fun m => by
      rw [← Finset.sum_pair (f := fun e => d e * m e) haa]
      refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      simp [hoff e he.1 he.2]
    have e1 := hsum 1
    have e2 := hsum (positionCuts c.2 q)
    simp only [Pi.one_apply, mul_one, d, Pi.sub_apply, Finset.sum_sub_distrib, hs, sub_self] at e1
    have hq0 : ∑ e, d e * positionCuts c.2 q e = 0 := by
      simp only [d, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 (h₀ (.inr q) (by simp [cutSides]))
    rw [hq0] at e2
    have hda : d a = 0 := by
      have hda' : d a' = -d a := by simp only [d, Pi.sub_apply]; linarith
      rw [hda'] at e2
      have : d a * (positionCuts c.2 q a - positionCuts c.2 q a') = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by linarith [hq.1, hq.2.1])
    refine sub_eq_zero.1 (show d b = 0 from ?_)
    rcases eq_or_ne b a with rfl | hb
    · exact hda
    rcases eq_or_ne b a' with rfl | hb'
    · simp only [d, Pi.sub_apply] at hda ⊢; linarith
    · exact hoff b hb hb'

variable {A : Type*} [Fintype A] {f : A → Finset (Fin N → ℝ)}

omit h in
/-- The linear map that takes a face to the centre of its moved corners. -/
def collapseMap (h : IsLabelledNumbers V x) (f : A → Finset (Fin N → ℝ)) :
    (A → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  open Classical in ∑ a, (LinearMap.proj a).smulRight (centreOf ((f a).image (collapseMark h)))

/-- The moved centre of a face is the centre of its moved marks. -/
theorem placeMap_faceCentre_middle (c : Σ t : τ, Position x t)
    (S : Finset (Fin 4 ⊕ PositionSide c.2)) :
    placeMap V c.1 (faceCentre (positionSides c) (middlePoint h.numbers c.2) S) =
      centreOf ((Retriangulate.faceSet positionSides positionPoint
        (fun p => placeMap V p.1) c S).image (collapseMark h)) := by
  classical
  have hinj : InjOn (fun j => placeMap V c.1 (middlePoint h.numbers c.2 j))
      (faceCorners (positionSides c) S : Set (CutCorner (positionCuts c.2))) :=
    ((placeMap_injective h.label_injective c.1).comp (middlePoint_injective h c)).injOn
  rw [Retriangulate.faceSet, Finset.image_image,
    show (collapseMark h ∘ fun j => placeMap V c.1 (positionPoint c j)) =
      fun j => placeMap V c.1 (middlePoint h.numbers c.2 j) from
      funext fun j => collapseMark_corner h c j,
    centreOf, Finset.card_image_of_injOn hinj, Finset.sum_image hinj, faceCentre, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

/-- The collapse on weights. -/
theorem collapseMap_apply (y : A → ℝ) :
    collapseMap h f y = ∑ a, y a • centreOf ((f a).image (collapseMark h)) := by
  simp [collapseMap]

/-- In a cell the collapse is the flag point of the moved corners. -/
theorem collapseMap_eq {y : A → ℝ} {c : Σ t : τ, Position x t}
    (hc : ∀ a, y a ≠ 0 →
      IsFaceOf positionSides positionPoint (fun p => placeMap V p.1) c (f a)) :
    collapseMap h f y = placeMap V c.1 (flagPoint (positionSides c) (middlePoint h.numbers c.2)
      (h.isCellFamily.cellWeights f c y)) := by
  classical
  rw [collapseMap_apply, flagPoint, map_sum]
  refine (sum_cellWeights h.isCellFamily hc (fun C => centreOf (C.image (collapseMark h))) _
    fun S => ?_).symm.trans (Finset.sum_congr rfl fun S _ => (map_smul _ _ _).symm)
  exact placeMap_faceCentre_middle h c S

omit h in
/-- Weights on the labels of a tetrahedron lie in it. -/
theorem mem_placeMap_image_of_zero (hV : ∀ t, Injective (V t)) (u : τ)
    {z : Fin N → ℝ} (h0 : ∀ i, 0 ≤ z i) (h1 : ∑ i, z i = 1)
    (hu : ∀ i, (∀ b, V u b ≠ i) → z i = 0) :
    ∃ y ∈ stdSimplex ℝ (Fin 4), placeMap V u y = z := by
  refine ⟨fun b => z (V u b), ⟨fun b => h0 _, ?_⟩, funext fun i => ?_⟩
  · rw [← h1]
    refine (Finset.sum_map Finset.univ ⟨V u, hV u⟩ z).symm.trans ?_
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hu i fun b e => hi ?_
    exact Finset.mem_map.2 ⟨b, Finset.mem_univ b, e⟩
  · by_cases hb : ∃ b, V u b = i
    · obtain ⟨b, rfl⟩ := hb
      exact placeMap_apply_label hV u _ b
    · push Not at hb
      rw [placeMap_apply_of_notMem _ _ hb, hu i hb]

/-- A band at a placed point is read in the tetrahedron of the point. -/
theorem mem_flatBand_of_mem_placedBand {R : Set ℝ} (hneg : ∀ r ∈ R, -r ∈ R)
    (hsmall : ∀ r ∈ R, |r| < 1 / 2) (u : τ) (w : stdSimplex ℝ (Fin 4))
    (hw : placeMap V u w ∈ placedBand V x R) : w ∈ flatBand x u R := by
  obtain ⟨t, y, hy, e⟩ := mem_iUnion.1 hw
  exact (h.mem_flatBand_iff hneg hsmall e).2 hy

variable {y : A → ℝ}

/-- A point in a cell and the point it is taken to have one flag. -/
theorem exists_flag_collapse (hy : y ∈ cutWeights V x f) {c : Σ t : τ, Position x t}
    (hc : ∀ a, y a ≠ 0 →
      IsFaceOf positionSides positionPoint (fun p => placeMap V p.1) c (f a)) :
    ∃ l ∈ flags (positionSides c),
      chainPoint f y = placeMap V c.1 (flagPoint (positionSides c) (positionPoint c) l) ∧
      collapseMap h f y =
        placeMap V c.1 (flagPoint (positionSides c) (middlePoint h.numbers c.2) l) :=
  ⟨_, (h.isCellFamily.cellWeights_spec hy hc).1, (h.isCellFamily.cellWeights_spec hy hc).2.symm,
    collapseMap_eq h hc⟩

/-- The point of a flag in the cell and in the region. -/
theorem flagPoint_mem_cutBody (c : Σ t : τ, Position x t)
    {l : Finset (Fin 4 ⊕ PositionSide c.2) → ℝ} (hl : l ∈ flags (positionSides c)) :
    flagPoint (positionSides c) (middlePoint h.numbers c.2) l ∈ cutBody (middleCuts c.2) ∧
      flagPoint (positionSides c) (positionPoint c) l ∈ cutBody (positionCuts c.2) :=
  ⟨⟨(isCornerModel_middle h.numbers c.2).flagPoint_mem hl,
    (isCornerModel_middle h.numbers c.2).form_flagPoint_nonneg hl⟩,
    (h.isCellFamily.model c).flagPoint_mem hl, (h.isCellFamily.model c).form_flagPoint_nonneg hl⟩

/-- The same forms vanish at a point and at the point it is taken to. -/
theorem form_flagPoint_middle_iff (c : Σ t : τ, Position x t)
    {l : Finset (Fin 4 ⊕ PositionSide c.2) → ℝ} (hl : l ∈ flags (positionSides c))
    (i : Fin 4 ⊕ PositionSide c.2) :
    cutForm (middleCuts c.2) i (flagPoint (positionSides c) (middlePoint h.numbers c.2) l) = 0 ↔
      cutForm (positionCuts c.2) i (flagPoint (positionSides c) (positionPoint c) l) = 0 :=
  ((isCornerModel_middle h.numbers c.2).form_flagPoint_eq_zero hl).trans
    ((h.isCellFamily.model c).form_flagPoint_eq_zero hl).symm

/-- The collapse keeps the coordinates that vanish. -/
theorem collapseMap_eq_zero_iff (hy : y ∈ cutWeights V x f) (i : Fin N) :
    collapseMap h f y i = 0 ↔ chainPoint f y i = 0 := by
  obtain ⟨c, hc⟩ := h.isCellFamily.exists_cell_of_mem_chainSpace hy
  obtain ⟨l, hl, e₀, e₁⟩ := exists_flag_collapse h hy hc
  rw [e₀, e₁]
  by_cases hb : ∃ b, V c.1 b = i
  · obtain ⟨b, rfl⟩ := hb
    rw [placeMap_apply_label h.label_injective, placeMap_apply_label h.label_injective]
    exact form_flagPoint_middle_iff h c hl (.inl b)
  · push Not at hb
    simp [placeMap_apply_of_notMem _ _ hb]

/-- The collapse maps into the old complex. -/
theorem collapseMap_mem (hy : y ∈ cutWeights V x f) :
    collapseMap h f y ∈ ⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4) := by
  obtain ⟨c, hc⟩ := h.isCellFamily.exists_cell_of_mem_chainSpace hy
  obtain ⟨l, hl, -, e₁⟩ := exists_flag_collapse h hy hc
  exact mem_iUnion.2 ⟨c.1, _, mem_stdSimplex_of_mem_cutBody (flagPoint_mem_cutBody h c hl).1,
    e₁.symm⟩

/-- A point of a region is on a disc if a moved plane passes through it. -/
theorem mem_placedBand_zero_iff (c : Σ t : τ, Position x t) {w : Fin 4 → ℝ}
    (hw : w ∈ cutBody (middleCuts c.2)) :
    placeMap V c.1 w ∈ placedBand V x {0} ↔
      ∃ q, cutForm (middleCuts c.2) (.inr q) w = 0 := by
  set y : stdSimplex ℝ (Fin 4) := ⟨w, mem_stdSimplex_of_mem_cutBody hw⟩
  constructor
  · intro hd
    exact exists_side_of_disc (y := y) hw
      (mem_flatBand_of_mem_placedBand h (by simp) (by simp) c.1 y hd)
  · rintro ⟨q, hq⟩
    exact mem_iUnion.2 ⟨c.1, y, mem_disc_of_side (y := y) hq, rfl⟩

/-- A point of a cell is on the edge of a band if one of its planes passes through it. -/
theorem mem_placedBand_edge_iff (c : Σ t : τ, Position x t) {w : Fin 4 → ℝ}
    (hw : w ∈ cutBody (positionCuts c.2)) :
    placeMap V c.1 w ∈ placedBand V x {r | |r| ≤ 1 / 4} ↔
      ∃ q, cutForm (positionCuts c.2) (.inr q) w = 0 := by
  set y : stdSimplex ℝ (Fin 4) := ⟨w, mem_stdSimplex_of_mem_cutBody hw⟩
  obtain ⟨-, -, h3, h4⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  constructor
  · intro hd
    exact exists_side_of_mem_flatBand (y := y) hw
      (mem_flatBand_of_mem_placedBand h h3 h4 c.1 y hd)
  · rintro ⟨q, hq⟩
    exact mem_iUnion.2 ⟨c.1, y, mem_flatBand_of_side (y := y) hq, rfl⟩

/-- The collapse meets the discs exactly on the edges of the bands. -/
theorem collapseMap_mem_disc_iff (hy : y ∈ cutWeights V x f) :
    collapseMap h f y ∈ placedBand V x {0} ↔
      chainPoint f y ∈ placedBand V x {r | |r| ≤ 1 / 4} := by
  obtain ⟨c, hc⟩ := h.isCellFamily.exists_cell_of_mem_chainSpace hy
  obtain ⟨l, hl, e₀, e₁⟩ := exists_flag_collapse h hy hc
  obtain ⟨hm, hb⟩ := flagPoint_mem_cutBody h c hl
  rw [e₀, e₁, mem_placedBand_zero_iff h c hm, mem_placedBand_edge_iff h c hb]
  exact exists_congr fun q => form_flagPoint_middle_iff h c hl (.inr q)

/-- **Whether a point is taken into the discs is read from the vertices at it.** -/
theorem collapseMap_mem_disc_iff_forall [DecidableEq A] (hy : y ∈ cutWeights V x f) :
    collapseMap h f y ∈ placedBand V x {0} ↔
      ∀ a, y a ≠ 0 → collapseMap h f (Pi.single a 1) ∈ placedBand V x {0} := by
  classical
  have hfam := h.isCellFamily
  obtain ⟨c, hc⟩ := hfam.exists_cell_of_mem_chainSpace hy
  obtain ⟨hl, -⟩ := hfam.cellWeights_spec hy hc
  have hM := isCornerModel_middle h.numbers c.2
  have hvert : ∀ a (S : Finset (Fin 4 ⊕ PositionSide c.2)), (∃ j, S ⊆ positionSides c j) →
      Retriangulate.faceSet positionSides positionPoint (fun p => placeMap V p.1) c S = f a →
      collapseMap h f (Pi.single a 1) =
        placeMap V c.1 (faceCentre (positionSides c) (middlePoint h.numbers c.2) S) := by
    intro a S hS hSa
    rw [placeMap_faceCentre_middle, hSa, collapseMap_apply,
      Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
        (fun ha => absurd (Finset.mem_univ a) ha), Pi.single_eq_same, one_smul]
  rw [collapseMap_eq h hc, mem_placedBand_zero_iff h c (flagPoint_mem_cutBody h c hl).1]
  constructor
  · rintro ⟨q, hq⟩ a ha
    obtain ⟨S, hS, hSa⟩ := hc a ha
    have hlS : hfam.cellWeights f c y S ≠ 0 :=
      (lt_of_lt_of_le ((hy.1.1 a).lt_of_ne' ha) (Finset.single_le_sum (f := y)
        (fun b _ => hy.1.1 b) (Finset.mem_filter.2 ⟨Finset.mem_univ a, hS, hSa.symm⟩))).ne'
    rw [hvert a S hS hSa,
      mem_placedBand_zero_iff h c ⟨hM.faceCentre_mem hS, hM.form_faceCentre_nonneg hS⟩]
    exact ⟨q, (hM.form_faceCentre_eq_zero hS).2 ((hM.form_flagPoint_eq_zero hl).1 hq S hlS)⟩
  · intro hall
    obtain ⟨S₀, h₀, hmin⟩ := exists_min_face hl
    obtain ⟨a, haS, hay⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₀
    obtain ⟨-, hS₀, hfa⟩ := Finset.mem_filter.1 haS
    have hd := hall a hay
    rw [hvert a S₀ hS₀ hfa.symm,
      mem_placedBand_zero_iff h c ⟨hM.faceCentre_mem hS₀, hM.form_faceCentre_nonneg hS₀⟩] at hd
    obtain ⟨q, hq⟩ := hd
    refine ⟨q, (hM.form_flagPoint_eq_zero hl).2 fun S hS => ?_⟩
    exact hmin S hS ((hM.form_faceCentre_eq_zero hS₀).1 hq)

variable (hf : Injective f)
  (hfull : ∀ c C, IsFaceOf positionSides positionPoint
    (fun p : Σ t : τ, Position x t => placeMap V p.1) c C → ∃ a, f a = C)
include hf hfull

/-- A tetrahedron that holds the image holds the point, in a region over the image. -/
theorem exists_position_collapse (hy : y ∈ cutWeights V x f) {u : τ} {w : Fin 4 → ℝ}
    (hw : collapseMap h f y = placeMap V u w) :
    ∃ p : Position x u, ∃ l ∈ flags (positionSides ⟨u, p⟩),
      chainPoint f y = placeMap V u (flagPoint (positionSides ⟨u, p⟩) (positionPoint ⟨u, p⟩) l) ∧
      w = flagPoint (positionSides ⟨u, p⟩) (middlePoint h.numbers p) l := by
  have hV := h.label_injective
  obtain ⟨c, hc⟩ := h.isCellFamily.exists_cell_of_mem_chainSpace hy
  obtain ⟨l, hl, e₀, -⟩ := exists_flag_collapse h hy hc
  have hcell := (flagPoint_mem_cutBody h c hl).2
  have hs := mem_stdSimplex_of_mem_cutBody hcell
  have hz : chainPoint f y ∈ stdSimplex ℝ (Fin N) := e₀ ▸ placeMap_mem_stdSimplex c.1 hs
  obtain ⟨w', hw', hwe⟩ := mem_placeMap_image_of_zero hV u hz.1 hz.2 fun i hi =>
    (collapseMap_eq_zero_iff h hy i).1 (by rw [hw, placeMap_apply_of_notMem _ _ hi])
  generalize flagPoint (positionSides c) (positionPoint c) l = w₀ at hcell hs e₀
  set y₁ : stdSimplex ℝ (Fin 4) := ⟨w', hw'⟩
  set y₀ : stdSimplex ℝ (Fin 4) := ⟨w₀, hs⟩
  have he : placeMap V c.1 y₀ = placeMap V u y₁ := e₀.symm.trans hwe.symm
  obtain ⟨p, hp⟩ := exists_position (x := x) (t := u) (y := y₁)
    (h.notMem_flatBand_of_mem_cell (t := c.1) (p := c.2) (y := y₀) hcell he)
  have hmem : chainPoint f y ∈ cell positionForm (fun _ => sumOne) (fun p => placeMap V p.1)
      (⟨u, p⟩ : Σ t, Position x t) := ⟨w', hp, hwe⟩
  obtain ⟨l', hl', e₀', e₁'⟩ := exists_flag_collapse h hy
    (isFaceOf_of_chainPoint_mem h.isCellFamily hf hfull hy hmem)
  exact ⟨p, l', hl', e₀', placeMap_injective hV u (hw.symm.trans e₁')⟩

/-- Every point of a region comes from a point of its cell. -/
theorem exists_collapseMap_eq (c : Σ t : τ, Position x t) {w : Fin 4 → ℝ}
    (hw : w ∈ cutBody (middleCuts c.2)) :
    ∃ y ∈ cutWeights V x f, ∃ l ∈ flags (positionSides c),
      chainPoint f y = placeMap V c.1 (flagPoint (positionSides c) (positionPoint c) l) ∧
      flagPoint (positionSides c) (middlePoint h.numbers c.2) l = w ∧
      collapseMap h f y = placeMap V c.1 w := by
  have hfam := h.isCellFamily
  obtain ⟨l, hl, rfl⟩ := (isCornerModel_middle h.numbers c.2).bijOn_flagPoint.surjOn hw
  have hmem : placeMap V c.1 (flagPoint (positionSides c) (positionPoint c) l) ∈
      cell positionForm (fun _ => sumOne) (fun p => placeMap V p.1) c :=
    ⟨_, (flagPoint_mem_cutBody h c hl).2, rfl⟩
  obtain ⟨y, hy, hye⟩ := (hfam.image_chainPoint hfull).superset (mem_iUnion.2 ⟨c, hmem⟩)
  obtain ⟨l', hl', e₀, e₁⟩ := exists_flag_collapse h hy
    (isFaceOf_of_chainPoint_mem hfam hf hfull hy (hye ▸ hmem))
  obtain rfl : l' = l := (hfam.model c).injOn_flagPoint hl' hl
    (placeMap_injective h.label_injective c.1 (e₀.symm.trans hye))
  exact ⟨y, hy, l', hl', hye, rfl, e₁⟩

/-- The collapse covers the old complex. -/
theorem surjOn_collapseMap :
    SurjOn (collapseMap h f) (cutWeights V x f) (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)) := by
  rintro z hz
  obtain ⟨u, w, hw, rfl⟩ := mem_iUnion.1 hz
  obtain ⟨p, hp⟩ := exists_position_middle (x := x) (t := u) ⟨w, hw⟩
  obtain ⟨y, hy, -, -, -, -, e⟩ := exists_collapseMap_eq h hf hfull ⟨u, p⟩ hp
  exact ⟨y, hy, e⟩

omit hfull in
/-- Two points with one image in one region are one point. -/
theorem eq_of_flagPoint_middle {y y' : A → ℝ} (hy : y ∈ cutWeights V x f)
    (hy' : y' ∈ cutWeights V x f) {c : Σ t : τ, Position x t}
    {l l' : Finset (Fin 4 ⊕ PositionSide c.2) → ℝ} (hl : l ∈ flags (positionSides c))
    (hl' : l' ∈ flags (positionSides c))
    (e₀ : chainPoint f y = placeMap V c.1 (flagPoint (positionSides c) (positionPoint c) l))
    (e₀' : chainPoint f y' = placeMap V c.1 (flagPoint (positionSides c) (positionPoint c) l'))
    (e : flagPoint (positionSides c) (middlePoint h.numbers c.2) l =
      flagPoint (positionSides c) (middlePoint h.numbers c.2) l') : y = y' := by
  obtain rfl := (isCornerModel_middle h.numbers c.2).injOn_flagPoint hl hl' e
  exact h.isCellFamily.injOn_chainPoint hf hy hy' (e₀.trans e₀'.symm)

/-- **Off the discs the collapse is one to one.** -/
theorem injOn_collapseMap :
    InjOn (collapseMap h f) (cutWeights V x f \ collapseMap h f ⁻¹' placedBand V x {0}) := by
  rintro y₁ ⟨hy₁, hn₁⟩ y₂ ⟨hy₂, -⟩ e
  obtain ⟨u, w, hw, hwe⟩ := mem_iUnion.1 (collapseMap_mem h hy₁)
  obtain ⟨p₁, l₁, hl₁, a₁, b₁⟩ := exists_position_collapse h hf hfull hy₁ hwe.symm
  obtain ⟨p₂, l₂, hl₂, a₂, b₂⟩ :=
    exists_position_collapse h hf hfull hy₂ (e.symm.trans hwe.symm)
  obtain rfl : p₁ = p₂ := eq_position_of_notMem (y := ⟨w, hw⟩)
    (b₁.symm ▸ (flagPoint_mem_cutBody h ⟨u, p₁⟩ hl₁).1 :)
    (b₂.symm ▸ (flagPoint_mem_cutBody h ⟨u, p₂⟩ hl₂).1 :)
    fun hd => hn₁ (mem_iUnion.2 ⟨u, ⟨w, hw⟩, hd, hwe⟩)
  exact eq_of_flagPoint_middle h hf hy₁ hy₂ hl₁ hl₂ a₁ a₂ (b₁.symm.trans b₂)

/-- **Exactly two points are taken to each point of a disc.** -/
theorem ncard_collapseMap_preimage {z : Fin N → ℝ} (hz : z ∈ placedBand V x {0}) :
    (cutWeights V x f ∩ collapseMap h f ⁻¹' {z}).ncard = 2 := by
  obtain ⟨u, w, hw, rfl⟩ := mem_iUnion.1 hz
  obtain ⟨p, p', ⟨k, hk⟩, hp, hp', hall⟩ := exists_two_positions h.numbers hw
  obtain ⟨y, hy, l, hl, a, hlw, e⟩ := exists_collapseMap_eq h hf hfull ⟨u, p⟩ hp
  obtain ⟨y', hy', l', hl', a', hlw', e'⟩ := exists_collapseMap_eq h hf hfull ⟨u, p'⟩ hp'
  refine Set.ncard_eq_two.2 ⟨y, y', fun hyy => ?_, Subset.antisymm ?_ ?_⟩
  · have hpt := placeMap_injective h.label_injective u
      (a.symm.trans ((congrArg _ hyy).trans a'))
    have hb := (flagPoint_mem_cutBody h ⟨u, p⟩ hl).2
    have hb' := (flagPoint_mem_cutBody h ⟨u, p'⟩ hl').2
    have hlt : (p k : ℕ) < x (u, k.castLE (by norm_num)) := by have := (p' k).isLt; omega
    have h1 := hb.2 (.inr ⟨(k, false), hlt⟩)
    have h2 := hb'.2 (.inr ⟨(k, true), show 0 < (p' k : ℕ) by omega⟩)
    rw [cutForm_positionCuts _ _ hb.1, if_neg Bool.false_ne_true] at h1
    rw [cutForm_positionCuts _ _ hb'.1, if_pos rfl, ← hpt] at h2
    have hk' : ((p' k : ℕ) : ℝ) = (p k : ℕ) + 1 := by exact_mod_cast hk.symm
    simp only at h1 h2
    linarith
  · rintro y'' ⟨hy'', he''⟩
    obtain ⟨p'', l'', hl'', a'', b''⟩ := exists_position_collapse h hf hfull hy'' he''
    rcases hall p'' (b''.symm ▸ (flagPoint_mem_cutBody h ⟨u, p''⟩ hl'').1 :) with rfl | rfl
    · exact Or.inl (eq_of_flagPoint_middle h hf hy'' hy hl'' hl a'' a
        (b''.symm.trans hlw.symm))
    · exact Or.inr (eq_of_flagPoint_middle h hf hy'' hy' hl'' hl' a'' a'
        (b''.symm.trans hlw'.symm))
  · rintro y'' (rfl | rfl)
    exacts [⟨hy, e⟩, ⟨hy', e'⟩]

end LowDimensionalTopology.Tower
