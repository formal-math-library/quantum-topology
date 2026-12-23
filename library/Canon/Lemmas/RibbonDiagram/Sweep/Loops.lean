import Canon.Lemmas.RibbonDiagram.Sweep.Planar
import Canon.Lemmas.RibbonDiagram.Sweep.Code

/-!
# The loop of a curl as base arc

The state sums of the potential function relative to the loop of a curl are the state sum
relative to the arc that arrives at the curl, and the loop lies on the component of that arc.
-/

universe u

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R] {D : PD} {c : D.Crossing}

/-- The faces at a curl, a crossing `c` whose darts `1` and `2` are the two ends of one arc: the
dart `2` is alone on its face, the darts `1` and `3` see one face, and this is the face seen by
the other end of the arc of the dart `0`. -/
theorem sameFace_curl (he : D.edge (c, 2) = (c, 1)) :
    (∀ e, SameFace D (c, 2) e ↔ (c, 2) = e) ∧ SameFace D (c, 1) (c, 3) ∧
      SameFace D (D.edge (c, 0)) (c, 1) := by
  have he' : D.edge (c, 1) = (c, 2) := by rw [← he, D.edge_edge]
  refine ⟨fun e => ⟨fun h => Equiv.Perm.SameCycle.eq_of_left h ?_,
    fun h => h ▸ Equiv.Perm.SameCycle.refl _ _⟩, ⟨1, ?_⟩, ⟨1, ?_⟩⟩
  · change D.rot (D.edge (c, 2)) = (c, 2)
    rw [he]
    rfl
  · rw [zpow_one]
    change D.rot (D.edge (c, 1)) = (c, 3)
    rw [he']
    rfl
  · rw [zpow_one]
    change D.rot (D.edge (D.edge (c, 0))) = (c, 1)
    rw [D.edge_edge]
    rfl

/-- The states relative to the two ends of the loop of a curl are the same. -/
theorem isPotentialState_curl_iff (he : D.edge (c, 2) = (c, 1)) (f : D.Crossing → ZMod 4) :
    IsPotentialState D (c, 2) f ↔ IsPotentialState D (c, 1) f := by
  have he' : D.edge (c, 1) = (c, 2) := by rw [← he, D.edge_edge]
  unfold IsPotentialState
  rw [he, he']
  exact and_congr (forall_congr' fun _ => and_comm)
    (and_congr Iff.rfl (forall_congr' fun _ => or_left_comm))

/-- A state relative to the arc that arrives at a curl uses the corner inside the loop. -/
theorem IsPotentialState.apply_curl_eq_two (he : D.edge (c, 2) = (c, 1))
    {f : D.Crossing → ZMod 4} (hf : IsPotentialState D (c, 0) f) : f c = 2 := by
  obtain ⟨hfix, -, -⟩ := sameFace_curl he
  rcases hf.2.2 (c, 2) with h | h | ⟨c', h⟩
  · have h2 : (2 : ZMod 4) = 0 := congrArg Prod.snd ((hfix _).mp h)
    exact absurd h2 (by decide)
  · have h2 : D.edge (c, 2) = (c, 0) := by rw [(hfix _).mp h, D.edge_edge]
    have h3 : (1 : ZMod 4) = 0 := congrArg Prod.snd (he.symm.trans h2)
    exact absurd h3 (by decide)
  · have h2 : (c, (2 : ZMod 4)) = (c', f c') := (hfix _).mp h
    obtain rfl : c = c' := congrArg Prod.fst h2
    exact (congrArg Prod.snd h2).symm

/-- A state relative to the loop of a curl uses the corner on the left of the arc that arrives
at the curl. -/
theorem IsPotentialState.apply_curl_eq_zero (he : D.edge (c, 2) = (c, 1))
    {g : D.Crossing → ZMod 4} (hg : IsPotentialState D (c, 1) g) : g c = 0 := by
  obtain ⟨-, h13, -⟩ := sameFace_curl he
  have he' : D.edge (c, 1) = (c, 2) := by rw [← he, D.edge_edge]
  have h := hg.1 c
  rw [he'] at h
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases key (g c) with h0 | h0 | h0 | h0
  · exact h0
  · rw [h0] at h
    exact absurd (Equiv.Perm.SameCycle.refl _ _) h.1
  · rw [h0] at h
    exact absurd (Equiv.Perm.SameCycle.refl _ _) h.2
  · rw [h0] at h
    exact absurd (Equiv.Perm.SameCycle.symm h13) h.1

/-- A state relative to the arc that arrives at a curl gives a state relative to the loop when
the two sides of this arc are different faces: at the curl, the corner on the left of the arc
is used instead of the corner inside the loop. -/
theorem IsPotentialState.update_curl_zero (he : D.edge (c, 2) = (c, 1))
    (hc : ¬ SameFace D (c, 0) (c, 1)) {f : D.Crossing → ZMod 4}
    (hf : IsPotentialState D (c, 0) f) :
    IsPotentialState D (c, 1) (Function.update f c 0) := by
  obtain ⟨hfix, -, h01⟩ := sameFace_curl he
  have he' : D.edge (c, 1) = (c, 2) := by rw [← he, D.edge_edge]
  have hfc := hf.apply_curl_eq_two he
  obtain ⟨hf1, hf2, hf3⟩ := hf
  unfold IsPotentialState
  rw [he']
  refine ⟨fun c' => ?_, fun c' c'' h => ?_, fun d => ?_⟩
  · by_cases hc' : c' = c
    · subst hc'
      rw [Function.update_self]
      refine ⟨hc, fun h => ?_⟩
      have h2 : (2 : ZMod 4) = 0 := congrArg Prod.snd ((hfix _).mp (Equiv.Perm.SameCycle.symm h))
      exact absurd h2 (by decide)
    · rw [Function.update_of_ne hc']
      refine ⟨fun h => (hf1 c').2 (Equiv.Perm.SameCycle.trans h
        (Equiv.Perm.SameCycle.symm h01)), fun h => hc' ?_⟩
      exact (congrArg Prod.fst ((hfix _).mp (Equiv.Perm.SameCycle.symm h))).symm
  · by_cases hc' : c' = c <;> by_cases hc'' : c'' = c
    · rw [hc', hc'']
    · subst hc'
      rw [Function.update_self, Function.update_of_ne hc''] at h
      exact absurd (Equiv.Perm.SameCycle.symm h) (hf1 c'').1
    · subst hc''
      rw [Function.update_self, Function.update_of_ne hc'] at h
      exact absurd h (hf1 c').1
    · rw [Function.update_of_ne hc', Function.update_of_ne hc''] at h
      exact hf2 c' c'' h
  · rcases hf3 d with h | h | ⟨c', h⟩
    · exact Or.inr (Or.inr ⟨c, by rwa [Function.update_self]⟩)
    · exact Or.inl (Equiv.Perm.SameCycle.trans h h01)
    · by_cases hc' : c' = c
      · subst hc'
        rw [hfc] at h
        exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨c', by rwa [Function.update_of_ne hc']⟩)

/-- A state relative to the loop of a curl gives a state relative to the arc that arrives at
the curl: at the curl, the corner inside the loop is used instead of the corner on the left of
the arc. -/
theorem IsPotentialState.update_curl_two (he : D.edge (c, 2) = (c, 1))
    {g : D.Crossing → ZMod 4} (hg : IsPotentialState D (c, 1) g) :
    IsPotentialState D (c, 0) (Function.update g c 2) := by
  obtain ⟨hfix, -, h01⟩ := sameFace_curl he
  have he' : D.edge (c, 1) = (c, 2) := by rw [← he, D.edge_edge]
  have hgc := hg.apply_curl_eq_zero he
  obtain ⟨hg1, hg2, hg3⟩ := hg
  rw [he'] at hg1 hg3
  have h20 : (c, (2 : ZMod 4)) ≠ D.edge (c, 0) := fun h => by
    have h2 : D.edge (c, 2) = (c, 0) := by rw [h, D.edge_edge]
    have h3 : (1 : ZMod 4) = 0 := congrArg Prod.snd (he.symm.trans h2)
    exact absurd h3 (by decide)
  refine ⟨fun c' => ?_, fun c' c'' h => ?_, fun d => ?_⟩
  · by_cases hc' : c' = c
    · subst hc'
      rw [Function.update_self]
      refine ⟨fun h => ?_, fun h => h20 ((hfix _).mp h)⟩
      have h2 : (2 : ZMod 4) = 0 := congrArg Prod.snd ((hfix _).mp h)
      exact absurd h2 (by decide)
    · rw [Function.update_of_ne hc']
      refine ⟨fun h => hc' (hg2 c' c ?_),
        fun h => (hg1 c').1 (Equiv.Perm.SameCycle.trans h h01)⟩
      rwa [hgc]
  · by_cases hc' : c' = c <;> by_cases hc'' : c'' = c
    · rw [hc', hc'']
    · subst hc'
      rw [Function.update_self, Function.update_of_ne hc''] at h
      exact absurd (congrArg Prod.fst ((hfix _).mp h)).symm hc''
    · subst hc''
      rw [Function.update_self, Function.update_of_ne hc'] at h
      exact absurd (congrArg Prod.fst ((hfix _).mp (Equiv.Perm.SameCycle.symm h))).symm hc'
    · rw [Function.update_of_ne hc', Function.update_of_ne hc''] at h
      exact hg2 c' c'' h
  · rcases hg3 d with h | h | ⟨c', h⟩
    · exact Or.inr (Or.inl (Equiv.Perm.SameCycle.trans h (Equiv.Perm.SameCycle.symm h01)))
    · exact Or.inr (Or.inr ⟨c, by rwa [Function.update_self]⟩)
    · by_cases hc' : c' = c
      · subst hc'
        rw [hgc] at h
        exact Or.inl h
      · exact Or.inr (Or.inr ⟨c', by rwa [Function.update_of_ne hc']⟩)

/-- At a curl whose two strands carry one variable, the corner on the left of the arc that
arrives and the corner inside the loop have weight `1`. -/
theorem potentialWeight_curl (o : D.Orientation) (x : D.Dart → Rˣ)
    (he : D.edge (c, 2) = (c, 1)) (hx : x (c, 0) = x (c, 1)) :
    potentialWeight D o x (c, 0) = 1 ∧ potentialWeight D o x (c, 2) = 1 := by
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h1 : o.out (c, 1) = o.out (c, 0) := by
    have h := o.out_edge (c, 2)
    rw [he, h2, Bool.not_not] at h
    exact h
  have h3 : o.out (c, 3) = !o.out (c, 0) := by
    have h := o.out_opp (c, 1)
    rw [h1] at h
    exact h
  have huv : x (c, if D.oddOver c then 1 else 0) = x (c, if D.oddOver c then 0 else 1) := by
    cases D.oddOver c <;> simp [hx]
  have h31 : o.out (c, 0 - 1) = !o.out (c, 0) := h3
  have h21 : o.out (c, 2 - 1) = o.out (c, 0) := h1
  constructor
  · simp only [potentialWeight, h31, huv]
    cases o.out (c, 0) <;> simp
  · simp only [potentialWeight, h21, h2, huv]
    cases o.out (c, 0) <;> simp

/-- The state sums relative to the two ends of the loop of a curl are the state sum relative
to the arc that arrives at the curl, when the two sides of this arc are different faces and
the two strands of the curl carry one variable. -/
theorem potentialSum_curl (o : D.Orientation) (x : D.Dart → Rˣ) (he : D.edge (c, 2) = (c, 1))
    (hc : ¬ SameFace D (c, 0) (c, 1)) (hx : x (c, 0) = x (c, 1)) :
    potentialSum D o x (Sum.inl (c, 1)) = potentialSum D o x (Sum.inl (c, 0)) ∧
      potentialSum D o x (Sum.inl (c, 2)) = potentialSum D o x (Sum.inl (c, 0)) := by
  have h1 : potentialSum D o x (Sum.inl (c, 1)) = potentialSum D o x (Sum.inl (c, 0)) := by
    simp only [potentialSum]
    congr 1
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun g => Function.update g c 2) (fun f => Function.update f c 0)
      (fun g hg => ?_) (fun f hf => ?_) (fun g hg => ?_) (fun f hf => ?_) (fun g hg => ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hg).2.update_curl_two he⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hf).2.update_curl_zero he hc⟩
    · rw [Function.update_idem, ← (Finset.mem_filter.mp hg).2.apply_curl_eq_zero he,
        Function.update_eq_self]
    · rw [Function.update_idem, ← (Finset.mem_filter.mp hf).2.apply_curl_eq_two he,
        Function.update_eq_self]
    · refine Finset.prod_congr rfl fun c' _ => ?_
      by_cases hc' : c' = c
      · subst hc'
        rw [Function.update_self, (Finset.mem_filter.mp hg).2.apply_curl_eq_zero he,
          (potentialWeight_curl o x he hx).1, (potentialWeight_curl o x he hx).2]
      · rw [Function.update_of_ne hc']
  refine ⟨h1, ?_⟩
  rw [← h1]
  simp only [potentialSum, isPotentialState_curl_iff he]

end LinkPoly

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

variable {R : Type*} [CommRing R] {es : List (SweepEvent C)} {s : LinkState C}

/-- The state sums relative to the loop of a curl are the state sum relative to the arc that
arrives at the curl. -/
theorem potentialSum_loop
    (hfit : AllFit (es ++ [SweepEvent.cap 0]) emptyPicture)
    (hdraw : drawAll (es ++ [SweepEvent.cap 0]) emptyPicture = ([], s))
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (h₃ : ∀ d, s.out (s.edge d) = !s.out d)
    (x : Fin s.crossings.length × ZMod 4 → Rˣ) (c : Fin s.crossings.length)
    (hc : s.rawArc (c, 1) = s.rawArc (c, 2)) (hx : x (c, 0) = x (c, 1)) :
    LinkPoly.potentialSum (s.diagram h₁ h₂ hχ) (s.orientation h₁ h₂ hχ h₃) x (Sum.inl (c, 1)) =
        LinkPoly.potentialSum (s.diagram h₁ h₂ hχ) (s.orientation h₁ h₂ hχ h₃) x
          (Sum.inl (c, 0)) ∧
      LinkPoly.potentialSum (s.diagram h₁ h₂ hχ) (s.orientation h₁ h₂ hχ h₃) x
          (Sum.inl (c, 2)) =
        LinkPoly.potentialSum (s.diagram h₁ h₂ hχ) (s.orientation h₁ h₂ hχ h₃) x
          (Sum.inl (c, 0)) := by
  have hreach : Reach ([], s)
      (regionRun (es ++ [SweepEvent.cap 0]) emptyPicture RegionState.init) := by
    have h := reach_drawAll Reach.init (es ++ [SweepEvent.cap 0]) hfit
    rwa [hdraw] at h
  have hp : Paired s 0 := hreach.paired
  have harc : s.arcAt (c, 1) = s.arcAt (c, 2) := by rw [s.arcAt_eq, s.arcAt_eq, hc]
  have hne : s.out (c, 1) ≠ s.out (c, 2) := fun h => by
    have h2 : (1 : ZMod 4) = 2 := congrArg Prod.snd (dart_eq_of_paired hp harc h)
    exact absurd h2 (by decide)
  obtain ⟨-, h4, h5⟩ := edge_spec hp (c, 2)
  have he : s.edge (c, 2) = (c, 1) := by
    refine dart_eq_of_paired hp (h4.trans harc.symm) ?_
    rw [h5]
    cases h : s.out (c, 1) <;> cases h' : s.out (c, 2) <;> simp_all
  have hLR : ¬ LinkPoly.SameFace (s.diagram h₁ h₂ hχ) (c, 0) (c, 1) := fun hsf =>
    hreach.kappa_ne_kappa_edge (c, 0)
      ((hreach.kappa_eq_of_sameFace h₁ h₂ hχ hsf).trans (hreach.kappa_edge (c, 0)).symm)
  exact LinkPoly.potentialSum_curl (s.orientation h₁ h₂ hχ h₃) x he hLR hx

end RibbonDiagramB
