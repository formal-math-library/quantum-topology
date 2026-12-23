import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CompositeScalars
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SpannedSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Homogeneous

/-!
# Only zero kills steps followed by edges

Where two is no zero divisor, only zero kills the value of two successive edges of a cube, and of
a relabelling, birth, death or saddle followed by an edge.

## Main results

* `LinkHomology.eq_zero_of_smul_edgeEntry_comp`;
* `LinkHomology.eq_zero_of_smul_pointSurface_comp_edgeEntry`;
* `MovieStep.degree_relabelSurface`, `MovieStep.negativeDegree_relabel` and the same for a birth,
  a death and a saddle.
-/

noncomputable section

open scoped Classical

namespace Canon

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

/-- Off some atoms without links, the negative degree of linked circles is at least the degree. -/
theorem BarNatan.Cobordism.le_negativeDegree_spanned {S T : Smoothing 0}
    (L : S.Circle → T.Circle → Prop) (handles : Atom S T → ℕ) (s : Finset (Atom S T))
    (hs : ∀ a ∉ s, ∃ b ≠ a, b ∈ Cobordism.linkClass L a) :
    (Cobordism.spanned L handles).degree - s.card ≤
      (Cobordism.spanned L handles).negativeDegree := by
  set W := Finset.univ.image (Cobordism.linkClass L)
  have hpart : ∀ a, Cobordism.linkClass L a ∈ W := fun a =>
    Finset.mem_image_of_mem _ (Finset.mem_univ a)
  let d : Finset (Atom S T) → ℤ := fun K =>
    2 - 2 * ((∑ a ∈ K, handles a : ℕ) : ℤ) - K.card
  have hterm : ∀ K ∈ W,
      d K - min (d K) 0 ≤ ((s.filter fun a => Cobordism.linkClass L a = K).card : ℤ) := by
    intro K hK
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK
    have ha := (Cobordism.mem_linkClass L).2 (.refl a)
    rcases (Nat.lt_or_ge (Cobordism.linkClass L a).card 2) with h | h
    · have hsingle : ∀ b ∈ Cobordism.linkClass L a, b = a := fun b hb =>
        Finset.card_le_one.1 (by omega) b hb a ha
      have : a ∈ s := by_contra fun h' =>
        (hs a h').elim fun b hb => hb.1 (hsingle b hb.2)
      have hone : 0 < (s.filter fun b => Cobordism.linkClass L b = Cobordism.linkClass L a).card :=
        Finset.card_pos.2 ⟨a, by simp [this]⟩
      have := Finset.card_pos.2 ⟨a, ha⟩
      simp only [d]
      omega
    · simp only [d]
      omega
  have hsum := Finset.sum_le_sum hterm
  rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise fun a _ => hpart a] at hsum
  have e₁ : (Cobordism.spanned L handles).degree = ∑ K ∈ W, d K := by
    rw [(Cobordism.isUndotted_spanned L handles).degree_eq, Cobordism.spanned, Multiset.map_map]
    rfl
  have e₂ : (Cobordism.spanned L handles).negativeDegree = ∑ K ∈ W, min (d K) 0 := by
    rw [Cobordism.negativeDegree, Cobordism.spanned, Multiset.map_map]
    rfl
  rw [Finset.sum_sub_distrib] at hsum
  omega

namespace LinkHomology

variable {k : Type*} [CommRing k] {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}

/-- The surface of some links, without handles. -/
abbrev linkSurface (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings))
    (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop) :
    Cobordism (stateSmoothing hD B) (stateSmoothing hD' B') :=
  Cobordism.spanned
    (fun C C' => ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C')
    (Sum.elim (fun _ => 0) (Sum.elim
      (fun C' => ((∅ : Finset (MarkedPoint D'.toUnorientedDiagram)).filter
        fun q => closedCircleOf hD' B' q = C').card) fun _ => 0))

/-- Each component of an edge has a circle of the target. -/
theorem exists_target_mem_stateSaddle {B B' : Finset (Fin D.numCrossings)} (h : B ⋖ B')
    {P : ComponentData (Atom (stateSmoothing hD B) (stateSmoothing hD B'))}
    (hP : P ∈ (stateSaddle hD h).components) : ∃ C, inr (inl C) ∈ P.boundary := by
  rw [← spanned_components_stateSaddle hD h] at hP
  obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hP
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK
  rcases a with C | C | i
  · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ⟨closedCircleOf hD B' p, (Cobordism.mem_linkClass _).2
      (.rel _ _ ⟨_, _, rfl, rfl, p, p, rfl, rfl, rfl⟩)⟩
  · exact ⟨C, (Cobordism.mem_linkClass _).2 (.refl _)⟩
  · exact i.elim0

/-- Where two is no zero divisor, only zero kills the value of linked circles followed by an
edge. -/
theorem eq_zero_of_smul_pointSurface_comp_edgeEntry (h2 : ∀ c : k, 2 * c = 0 → c = 0)
    {B : Finset (Fin D.numCrossings)} {B' C : Finset (Fin D'.numCrossings)} (h : B' ⋖ C)
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (hneg : -1 ≤ (linkSurface (hD := hD) (hD' := hD') B B' R).negativeDegree) {c : k}
    (hc : localValue k _ _ (c • (pointSurface k hD hD' B B' R ≫ edgeEntry k hD' B' C)).1 = 0) :
    c = 0 := by
  have hc' := (congrArg (fun z => localValue k _ _ z.1) ((congrArg (c • ·)
    (pointSurface_comp_edgeEntry (k := k) (hD := hD) (hD' := hD') (B := B) h R ∅)).trans
      (smul_smul _ _ _))).symm.trans hc
  refine (IsUnit.mul_left_eq_zero (isUnit_one.neg.pow _)).1 (eq_zero_of_smul_comp h2
    (Cobordism.isUndotted_spanned _ _) (isUndotted_stateSaddle hD' h) hneg
    (negativeDegree_stateSaddle hD' h).ge (fun P hP => ?_)
    (fun P hP => exists_target_mem_stateSaddle h hP) hc')
  obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hP
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK
  exact ⟨a, (Cobordism.mem_linkClass _).2 (.refl a)⟩

/-- Where two is no zero divisor, only zero kills the value of two successive edges. -/
theorem eq_zero_of_smul_edgeEntry_comp (h2 : ∀ c : k, 2 * c = 0 → c = 0)
    {A B C : Finset (Fin D.numCrossings)} (h : A ⋖ B) (h' : B ⋖ C) {c : k}
    (hc : localValue k _ _ (c • (edgeEntry k hD A B ≫ edgeEntry k hD B C)).1 = 0) : c = 0 := by
  obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
  have e := (edgeEntry_eq hD h (a := a) (Finset.insert_sdiff_cancel ha)).trans
    (congrArg (_ • ·) (pointSurface_eq_stateSaddle k hD h).symm)
  have hc' := (congrArg (fun z => localValue k _ _ z.1) ((congrArg (fun z =>
    c • (z ≫ edgeEntry k hD (insert a A) C)) e).trans ((congrArg (c • ·)
      (Linear.smul_comp _ _ _ _ _ _)).trans (smul_smul _ _ _)))).symm.trans hc
  refine (IsUnit.mul_left_eq_zero (isUnit_one.neg.pow _)).1
    (eq_zero_of_smul_pointSurface_comp_edgeEntry h2 h' ?_ hc')
  rw [← negativeDegree_stateSaddle hD h, Cobordism.negativeDegree,
    ← spanned_components_stateSaddle hD h, Cobordism.negativeDegree]
  exact le_of_eq rfl

namespace MovieStep

/-- The formal surface of a relabelling has degree zero. -/
theorem degree_relabelSurface (M : D.Relabelling D') (B : Finset (Fin D.numCrossings)) :
    (linkSurface (hD := hD) (hD' := hD') B (B.image M.crossing)
      fun p q => q = M.point p).degree = 0 := by
  have hε := relabelCircle_closedCircleOf hD hD' M B
  refine (congrArg Cobordism.degree (Cobordism.spanned_eq_relabel _
    (relabelCircle hD hD' M B) (relabel_matching hD hD' M B) (fun C X => ⟨?_, ?_⟩) _
    fun a => ?_)).trans (Cobordism.degree_relabel _ _)
  · rintro ⟨p, _, rfl, rfl, rfl⟩
    exact hε p
  · rintro rfl
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ⟨p, _, rfl, rfl, (hε p).symm⟩
  · rcases a with C | C | i
    · rfl
    · show (Finset.filter (fun q => closedCircleOf hD' (B.image M.crossing) q = C)
        (∅ : Finset (MarkedPoint D'.toUnorientedDiagram))).card = 0
      exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun q hq =>
        Finset.notMem_empty q (Finset.mem_filter.1 hq).1)
    · exact i.elim0

/-- A relabelling has no negative degree. -/
theorem negativeDegree_relabel (M : D.Relabelling D') (B : Finset (Fin D.numCrossings)) :
    0 ≤ (linkSurface (hD := hD) (hD' := hD') B (B.image M.crossing)
      fun p q => q = M.point p).negativeDegree := by
  have hε := relabelCircle_closedCircleOf hD hD' M B
  refine le_trans ?_ (Cobordism.le_negativeDegree_spanned _ _ (∅ : Finset _) fun a _ => ?_)
  · rw [Finset.card_empty, Nat.cast_zero, sub_zero]
    exact le_of_eq (degree_relabelSurface M B).symm
  rcases a with C | C | i
  · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ⟨inr (inl (closedCircleOf hD' (B.image M.crossing) (M.point p))), inr_ne_inl,
      (Cobordism.mem_linkClass _).2 (.rel _ _ ⟨_, _, rfl, rfl, p, _, rfl, rfl, rfl⟩)⟩
  · obtain ⟨C₀, rfl⟩ := (relabelCircle hD hD' M B).surjective C
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C₀
    exact ⟨inl (closedCircleOf hD B p), inl_ne_inr, (Cobordism.mem_linkClass _).2
      (.symm _ _ (.rel _ _ ⟨_, _, rfl, rfl, p, _, rfl, rfl, (hε p).symm⟩))⟩
  · exact i.elim0

variable {hE : (ofLinkDiagram D.addCircle).IsPlanar}

/-- The formal surface of a birth has degree one. -/
theorem degree_birthSurface (B : Finset (Fin D.numCrossings)) :
    (linkSurface (D' := D.addCircle) (hD := hD) (hD' := hE) B B
      fun p q => q = keptPoint D p).degree = 1 := by
  refine (congrArg Cobordism.degree (spanned_birth hD hE B)).trans ?_
  rw [Cobordism.degree_comp, degree_cupOn, Cobordism.degree_relabel]
  rfl

/-- A birth has no negative degree. -/
theorem negativeDegree_birth (B : Finset (Fin D.numCrossings)) :
    0 ≤ (linkSurface (D' := D.addCircle) (hD := hD) (hD' := hE) B B
      fun p q => q = keptPoint D p).negativeDegree := by
  refine le_trans ?_ (Cobordism.le_negativeDegree_spanned _ _
    ({inr (inl (closedCircleOf hE B (inr (Fin.last D.numFreeCircles))))} : Finset _) fun a ha => ?_)
  · rw [degree_birthSurface B, Finset.card_singleton]
    rfl
  rcases a with C | C | i
  · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ⟨inr (inl (closedCircleOf hE B (keptPoint D p))), inr_ne_inl,
      (Cobordism.mem_linkClass _).2 (.rel _ _ ⟨_, _, rfl, rfl, p, _, rfl, rfl, rfl⟩)⟩
  · obtain ⟨q, rfl⟩ := closedCircleOf_surjective hE C
    obtain ⟨e, rfl⟩ := pointWithNew_surjective D q
    rcases e with p | _
    · exact ⟨inl (closedCircleOf hD B p), inl_ne_inr, (Cobordism.mem_linkClass _).2
        (.symm _ _ (.rel _ _ ⟨_, _, rfl, rfl, p, _, rfl, rfl, rfl⟩))⟩
    · exact absurd (Finset.mem_singleton_self _) ha
  · exact i.elim0

/-- The formal surface of a death has degree one. -/
theorem degree_deathSurface (B : Finset (Fin D.numCrossings)) :
    (linkSurface (D := D.addCircle) (D' := D) (hD := hE) (hD' := hD) B B
      fun p q => p = keptPoint D q).degree = 1 := by
  refine (congrArg Cobordism.degree (spanned_death hD hE B)).trans ?_
  rw [Cobordism.degree_comp, degree_capOff, Cobordism.degree_relabel]
  rfl

/-- A death has no negative degree. -/
theorem negativeDegree_death (B : Finset (Fin D.numCrossings)) :
    0 ≤ (linkSurface (D := D.addCircle) (D' := D) (hD := hE) (hD' := hD) B B
      fun p q => p = keptPoint D q).negativeDegree := by
  refine le_trans ?_ (Cobordism.le_negativeDegree_spanned _ _
    ({inl (closedCircleOf hE B (inr (Fin.last D.numFreeCircles)))} : Finset _) fun a ha => ?_)
  · rw [degree_deathSurface B, Finset.card_singleton]
    rfl
  rcases a with C | C | i
  · obtain ⟨q, rfl⟩ := closedCircleOf_surjective hE C
    obtain ⟨e, rfl⟩ := pointWithNew_surjective D q
    rcases e with p | _
    · exact ⟨inr (inl (closedCircleOf hD B p)), inr_ne_inl, (Cobordism.mem_linkClass _).2
        (.rel _ _ ⟨_, _, rfl, rfl, _, p, rfl, rfl, rfl⟩)⟩
    · exact absurd (Finset.mem_singleton_self _) ha
  · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ⟨inl (closedCircleOf hE B (keptPoint D p)), inl_ne_inr, (Cobordism.mem_linkClass _).2
      (.symm _ _ (.rel _ _ ⟨_, _, rfl, rfl, _, p, rfl, rfl, rfl⟩))⟩
  · exact i.elim0

/-- The formal surface of a saddle has degree minus one. -/
theorem degree_saddleSurface (band : D.SaddleBand) {hS : (ofLinkDiagram (D.saddle band)).IsPlanar}
    (B : Finset (Fin D.numCrossings)) :
    (linkSurface (D' := D.saddle band) (hD := hD) (hD' := hS) B B
      fun p q => q = band.point p ∨ ((p = band.ends.1 ∨ p = band.ends.2) ∧
        (q = band.newEnds.1 ∨ q = band.newEnds.2))).degree = -1 :=
  (isSiteSurface_saddleSurface band hS B
    ((closedCircleOf_surjective hD).comp (pointBefore_surjective band))
    ((closedCircleOf_surjective hS).comp (pointAfter_surjective band))).degree_eq_neg_one
      (Cobordism.isUndotted_spanned _ _)

/-- A saddle has negative degree at most one. -/
theorem negativeDegree_saddle (band : D.SaddleBand)
    {hS : (ofLinkDiagram (D.saddle band)).IsPlanar} (B : Finset (Fin D.numCrossings)) :
    -1 ≤ (linkSurface (D' := D.saddle band) (hD := hD) (hD' := hS) B B
      fun p q => q = band.point p ∨ ((p = band.ends.1 ∨ p = band.ends.2) ∧
        (q = band.newEnds.1 ∨ q = band.newEnds.2))).negativeDegree := by
  refine le_trans ?_ (Cobordism.le_negativeDegree_spanned _ _ (∅ : Finset _) fun a _ => ?_)
  · rw [Finset.card_empty, Nat.cast_zero, sub_zero]
    exact le_of_eq (degree_saddleSurface band B).symm
  rcases a with C | C | i
  · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ⟨inr (inl (closedCircleOf hS B (band.point p))), inr_ne_inl,
      (Cobordism.mem_linkClass _).2 (.rel _ _ ⟨_, _, rfl, rfl, p, _, .inl rfl, rfl, rfl⟩)⟩
  · obtain ⟨q, rfl⟩ := closedCircleOf_surjective hS C
    obtain ⟨e, rfl⟩ := pointAfter_surjective band q
    refine ⟨inl (closedCircleOf hD B (pointBefore band e)), inl_ne_inr,
      (Cobordism.mem_linkClass _).2 (.symm _ _ (.rel _ _ ⟨_, _, rfl, rfl, _, _, ?_, rfl, rfl⟩))⟩
    rcases e with p | (_ | _)
    exacts [.inl rfl, .inr ⟨.inl rfl, .inl rfl⟩, .inr ⟨.inr rfl, .inr rfl⟩]
  · exact i.elim0

end MovieStep

end LinkHomology

end Canon

end
