/-
Tests for colourings of foams.
-/
import Canon.LinkPoly.FoamEvaluation.Colouring
import Canon.LinkPoly.FoamEvaluation.Witnesses.Foams
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleColourings
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleLocal
import Canon.Lemmas.LinkPoly.FoamEvaluation.TwoThetaFoams
import Canon.Lemmas.LinkPoly.FoamEvaluation.Transposition
import Canon.Lemmas.LinkPoly.FoamEvaluation.Assembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.BeltCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeClass
import Mathlib.Data.Fintype.Card

/-!
# Tests for colourings of foams

* The sphere of thickness `1` has one colouring for each pigment, the theta foam of thicknesses
  `1`, `1`, `2` two by two pigments and none by one pigment.
* A colouring gives a facet as many pigments as its thickness and shares them out at bindings
  without overlap; one pigment on all three discs of the theta foam is no colouring.
* The monochrome surfaces of a colouring of the theta foam are the two spheres through the thick
  disc, the bichrome surface is the sphere of the two thin discs.
* In a closed foam the surfaces have even Euler characteristics, related as in Lemma 2.5.
* The bichrome surface is the symmetric difference of the monochrome ones.  In a closed foam each
  of these surfaces has exactly two sides along each of its edges, directed against each other in
  the orientations that the source gives it.
* The permutations of the pigments act on the colourings and carry surfaces and circle counts
  along; a pair of pigments can be exchanged on the whole of its bichrome surface.
* A binding is positive for exactly one order of its two pigments.
* Its one circle is positive when the second pigment is on the disc just before the thick one in
  the cyclic order.  A sphere has no circle.
* In the septum foam a circle runs through both singular points and counts once.
* The thin facets along a circle may carry further pigments.
* Two theta foams side by side have two circles, each counted by its own sign.
* The two circles of the belt foam count as two, though other bindings join them.
* On a closed foam all bindings along one circle have the same sign.
-/

namespace GlFoam.ColouringTest

open Triangulation Witness

/-- The sphere has one colouring for each pigment. -/
theorem sphere_card (N : ℕ) : Fintype.card (Colouring N unitSphere) = N := by
  rw [Fintype.card_eq_sum_ones, sum_sphereColourings]
  simp

/-- The theta foam has two colourings by two pigments. -/
theorem theta_card : Fintype.card (Colouring 2 unitTheta) = 2 := by
  rw [Fintype.card_eq_sum_ones, sum_thetaColourings]

/-- The theta foam has no colouring by one pigment. -/
theorem theta_none : IsEmpty (Colouring 1 unitTheta) := by
  refine ⟨fun c => ?_⟩
  have h : (c.1 (facetOf thetaVertex 6)).card = 2 := c.2.1 (facetOf thetaVertex 6)
  have := (c.1 (facetOf thetaVertex 6)).card_le_univ
  rw [h, Fintype.card_fin] at this
  exact absurd this (by decide)

/-- A facet carries as many pigments as its thickness. -/
theorem card_pigments {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α} (c : Colouring N F)
    (t : Fin F.numTriangles) : (c.pigments t).card = F.thickness (F.facet t) :=
  c.2.1 _

/-- The two thin facets at a binding have no pigment in common. -/
theorem thin_disjoint {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α} (c : Colouring N F)
    {s : Fin F.numTriangles × Fin 3} (hs : IsThick F.vertex F.prev s) :
    Disjoint (c.pigments (F.prev s).1) (c.pigments (F.prev (F.prev s)).1) := by
  have hf : F.thickness (F.facet s.1) =
      F.thickness (F.facet (F.prev s).1) + F.thickness (F.facet (F.prev (F.prev s)).1) :=
    F.flow s hs
  refine Finset.card_union_eq_card_add_card.1 ?_
  rw [card_pigments, card_pigments, ← hf]
  exact (congrArg Finset.card (c.2.2 s hs)).trans (c.2.1 _)

/-- No colouring has one pigment on all three discs of the theta foam. -/
theorem no_colouring_one_pigment (c : Colouring 2 unitTheta) :
    ¬ ∀ t : Fin 9, c.pigments t = {0} := by
  intro h
  have h' : (c.pigments (6 : Fin 9)).card = 2 := c.2.1 (facetOf thetaVertex 6)
  rw [h 6] at h'
  exact absurd h' (by decide)

/-- The monochrome surfaces of a colouring of the theta foam and its bichrome surface. -/
theorem theta_surfaces :
    (thetaColour 0).monochrome 0 = ({0, 1, 2, 6, 7, 8} : Finset (Fin 9)) ∧
      (thetaColour 0).monochrome 1 = ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)) ∧
      (thetaColour 0).bichrome 0 1 = ({0, 1, 2, 3, 4, 5} : Finset (Fin 9)) ∧
      (thetaColour 0).bichrome 1 1 = ∅ := by
  have key : ∀ (p : Finset (Fin 2) → Prop) [DecidablePred p] (A : Finset (Fin 9)),
      (∀ t, t ∈ A ↔ p (thetaSet 0 (0 + 1) (thetaSheet t))) →
        (Finset.univ.filter fun t : Fin 9 => p (thetaSet 0 (0 + 1) (thetaSheet t))) = A := by
    intro p _ A h
    ext t
    simp [h t]
  exact ⟨key (fun S => 0 ∈ S) _ (by decide +kernel), key (fun S => 1 ∈ S) _ (by decide +kernel),
    key (fun S => ¬ (0 ∈ S ↔ 1 ∈ S)) _ (by decide +kernel),
    key (fun S => ¬ ((1 : Fin 2) ∈ S ↔ 1 ∈ S)) ∅ fun t => by simp⟩

/-- A pigment that is absent has no monochrome surface and the pairs without it none through it. -/
theorem sphere_surfaces :
    (sphereColour (0 : Fin 3)).monochrome 0 = Finset.univ ∧
      (sphereColour (0 : Fin 3)).monochrome 1 = ∅ ∧
      (sphereColour (0 : Fin 3)).bichrome 1 0 = Finset.univ ∧
      (sphereColour (0 : Fin 3)).bichrome 1 2 = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Without circles there are no positive ones. -/
theorem count_of_no_circle {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α} (c : Colouring N F)
    (i j : Fin N) (hs : ∀ s, ¬ c.IsCircleSide i j s) :
    c.positiveCircleCount i j = 0 := by
  refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)
  rintro C ⟨⟨s, h', -⟩, -⟩
  exact hs s h'

/-- A sphere has no circle. -/
theorem sphere_no_circle (i j : Fin 3) :
    (sphereColour (0 : Fin 3)).positiveCircleCount i j = 0 :=
  count_of_no_circle _ i j fun s hs =>
    (by decide +kernel : ∀ s, ¬ IsBinding sphereVertex s) s hs.1.1

/-- All thick sides of the theta foam lie on one circle. -/
theorem theta_one_circle (i : Fin 2) (a b : Fin 2) (hab : a ≠ b) :
    ∀ s, (thetaColour i).IsCircleSide a b s →
      ((thetaColour i).circleGraph a b).connectedComponentMk (tail thetaVertex s) =
        ((thetaColour i).circleGraph a b).connectedComponentMk 0 := by
  have mem : ∀ s : Fin 9 × Fin 3, IsThick thetaVertex thetaNext s →
      (thetaColour i).IsCircleSide a b s := by
    intro s hs
    refine ⟨hs, ?_⟩
    revert hs hab
    show a ≠ b → IsThick thetaVertex thetaNext s →
      (a ∈ thetaSet i (i + 1) (thetaSheet (thetaNext s).1) ∧
          b ∈ thetaSet i (i + 1) (thetaSheet (thetaNext (thetaNext s)).1)) ∨
        (b ∈ thetaSet i (i + 1) (thetaSheet (thetaNext s).1) ∧
          a ∈ thetaSet i (i + 1) (thetaSheet (thetaNext (thetaNext s)).1))
    revert s a b i
    decide +kernel
  have adj : ∀ s : Fin 9 × Fin 3, IsThick thetaVertex thetaNext s →
      ((thetaColour i).circleGraph a b).Adj (tail thetaVertex s) (head thetaVertex s) := by
    intro s hs
    refine (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨s, mem s hs, rfl⟩, ?_⟩
    revert hs
    revert s
    decide +kernel
  intro s hs
  have h6 := adj (6, 0) (by decide +kernel)
  have h8 := adj (8, 0) (by decide +kernel)
  obtain e | e | e : tail thetaVertex s = 0 ∨ tail thetaVertex s = 1 ∨ tail thetaVertex s = 2 := by
    exact (by decide +kernel : ∀ s : Fin 9 × Fin 3, IsThick thetaVertex thetaNext s →
      tail thetaVertex s = 0 ∨ tail thetaVertex s = 1 ∨ tail thetaVertex s = 2) s hs.1
  · rw [e]
  · rw [e]
    exact SimpleGraph.ConnectedComponent.sound h6.reachable
  · rw [e]
    exact (SimpleGraph.ConnectedComponent.sound h8.reachable).symm

/-- The circle of the theta foam is positive for one order of the pigments only. -/
theorem theta_count (i a b : Fin 2) (hab : a ≠ b) :
    (thetaColour i).positiveCircleCount a b = if a = i then 0 else 1 := by
  have pos : ∀ s : Fin 9 × Fin 3, IsThick thetaVertex thetaNext s →
      ((thetaColour i).IsPositiveSide a b s ↔ a ≠ i) := by
    intro s hs
    revert hs hab
    show a ≠ b → IsThick thetaVertex thetaNext s →
      ((b ∈ thetaSet i (i + 1) (thetaSheet (thetaNext s).1) ∧
          a ∈ thetaSet i (i + 1) (thetaSheet (thetaNext (thetaNext s)).1)) ↔ a ≠ i)
    revert s a b i
    decide +kernel
  have side : (thetaColour i).IsCircleSide a b ((6 : Fin 9), (0 : Fin 3)) := by
    refine ⟨show IsThick thetaVertex thetaNext (6, 0) by decide +kernel, ?_⟩
    revert hab
    show a ≠ b →
      (a ∈ thetaSet i (i + 1) (thetaSheet (thetaNext (6, 0)).1) ∧
          b ∈ thetaSet i (i + 1) (thetaSheet (thetaNext (thetaNext (6, 0))).1)) ∨
        (b ∈ thetaSet i (i + 1) (thetaSheet (thetaNext (6, 0)).1) ∧
          a ∈ thetaSet i (i + 1) (thetaSheet (thetaNext (thetaNext (6, 0))).1))
    clear pos
    revert a b i
    decide +kernel
  split_ifs with hi
  · refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)
    rintro C ⟨⟨s, hs, rfl⟩, hC⟩
    exact (pos s hs.1).1 (hC s hs rfl) hi
  · rw [Colouring.positiveCircleCount, Set.ncard_eq_one]
    refine ⟨((thetaColour i).circleGraph a b).connectedComponentMk 0,
      Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨_, side, theta_one_circle i a b hab _ side⟩,
        fun s hs _ => (pos s hs.1).2 hi⟩, ?_⟩⟩
    rintro C ⟨⟨s, hs, rfl⟩, -⟩
    exact theta_one_circle i a b hab s hs

/-- In the first colouring the circle is negative for the first pigment and the second and
positive for the exchanged pair, in the other colouring the other way round. -/
theorem theta_values :
    (thetaColour 0).positiveCircleCount 0 1 = 0 ∧
      (thetaColour 0).positiveCircleCount 1 0 = 1 ∧
      (thetaColour 1).positiveCircleCount 0 1 = 1 ∧
      (thetaColour 1).positiveCircleCount 1 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [theta_count _ _ _ (by decide)] <;> rfl

/-- The pigments of the three discs of a theta foam of thicknesses `1`, `2`, `3`. -/
def wideSet : Fin 3 → Finset (Fin 3) := ![{0}, {1, 2}, {0, 1, 2}]

/-- The theta foam with one pigment on the first disc and two on the second. -/
def wideColour : Colouring 3 (theta 1 2 Nat.one_pos Nat.two_pos) :=
  ⟨Quot.lift (fun t => wideSet (thetaSheet t)) fun t t' h => congrArg wideSet ((by decide +kernel :
      ∀ t t', RegularAdj thetaVertex t t' → thetaSheet t = thetaSheet t') t t' h),
    by
      rintro ⟨t⟩
      revert t
      show ∀ t : Fin 9, (wideSet (thetaSheet t)).card = thetaLabel 1 2 (thetaSheet t)
      decide +kernel,
    by
      show ∀ s : Fin 9 × Fin 3, IsThick thetaVertex thetaNext s →
        wideSet (thetaSheet (thetaNext s).1) ∪ wideSet (thetaSheet (thetaNext (thetaNext s)).1) =
          wideSet (thetaSheet s.1)
      decide +kernel⟩

/-- The thin facets along a circle may carry further pigments: in this colouring the circle of the
first and the last pigment lies between `{0}` and `{1, 2}`. -/
theorem wide_count :
    wideColour.positiveCircleCount 0 2 = 0 ∧ wideColour.positiveCircleCount 2 0 = 1 := by
  have pos : ∀ s : Fin 9 × Fin 3, IsThick thetaVertex thetaNext s →
      wideColour.IsPositiveSide 2 0 s ∧ ¬ wideColour.IsPositiveSide 0 2 s :=
    (by decide +kernel : ∀ s : Fin 9 × Fin 3, IsThick thetaVertex thetaNext s →
      ((0 : Fin 3) ∈ wideSet (thetaSheet (thetaNext s).1) ∧
        (2 : Fin 3) ∈ wideSet (thetaSheet (thetaNext (thetaNext s)).1)) ∧
      ¬ ((2 : Fin 3) ∈ wideSet (thetaSheet (thetaNext s).1) ∧
        (0 : Fin 3) ∈ wideSet (thetaSheet (thetaNext (thetaNext s)).1)))
  have side : ∀ s, IsThick thetaVertex thetaNext s → wideColour.IsCircleSide 2 0 s := fun s hs =>
    ⟨hs, Or.inr (pos s hs).1⟩
  have one : ∀ s, IsThick thetaVertex thetaNext s →
      (wideColour.circleGraph 2 0).connectedComponentMk (tail thetaVertex s) =
        (wideColour.circleGraph 2 0).connectedComponentMk 0 := by
    have adj : ∀ s : Fin 9 × Fin 3, IsThick thetaVertex thetaNext s →
        (wideColour.circleGraph 2 0).Adj (tail thetaVertex s) (head thetaVertex s) := fun s hs =>
      (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨s, side s hs, rfl⟩, by revert s; decide +kernel⟩
    intro s hs
    have h6 := adj (6, 0) (by decide +kernel)
    have h8 := adj (8, 0) (by decide +kernel)
    obtain e | e | e := (by decide +kernel : ∀ s : Fin 9 × Fin 3, IsThick thetaVertex thetaNext s →
      tail thetaVertex s = 0 ∨ tail thetaVertex s = 1 ∨ tail thetaVertex s = 2) s hs
    · rw [e]
    · rw [e]
      exact SimpleGraph.ConnectedComponent.sound h6.reachable
    · rw [e]
      exact (SimpleGraph.ConnectedComponent.sound h8.reachable).symm
  constructor
  · refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)
    rintro C ⟨⟨s, hs, rfl⟩, hC⟩
    exact (pos s hs.1).2 (hC s hs rfl)
  · rw [Colouring.positiveCircleCount, Set.ncard_eq_one]
    have h6 : IsThick thetaVertex thetaNext (6, 0) := by decide +kernel
    refine ⟨(wideColour.circleGraph 2 0).connectedComponentMk 0, Set.eq_singleton_iff_unique_mem.2
      ⟨⟨⟨_, side _ h6, one _ h6⟩, fun s hs _ => (pos s hs.1).1⟩, ?_⟩⟩
    rintro C ⟨⟨s, hs, rfl⟩, -⟩
    exact one s hs.1

/-- On a closed foam all bindings along one circle have the same sign. -/
theorem circle_uniform_sign {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α} (hF : F.IsClosed)
    (c : Colouring N F) (i j : Fin N) {s s' : Fin F.numTriangles × Fin 3}
    (hs : c.IsCircleSide i j s) (hs' : c.IsCircleSide i j s')
    (he : (c.circleGraph i j).connectedComponentMk (tail F.vertex s) =
      (c.circleGraph i j).connectedComponentMk (tail F.vertex s')) :
    c.IsPositiveSide i j s ↔ c.IsPositiveSide i j s' := by
  let P := fun v => ∀ u, c.IsCircleSide i j u → tail F.vertex u = v ∨ head F.vertex u = v →
    (c.IsPositiveSide i j u ↔ c.IsPositiveSide i j s)
  have spread : ∀ v u, c.IsCircleSide i j u → tail F.vertex u = v ∨ head F.vertex u = v →
      (c.IsPositiveSide i j u ↔ c.IsPositiveSide i j s) → P v := by
    intro v u hu huv hsign w hw hwv
    refine Iff.trans ?_ hsign
    rcases hwv with hwv | hwv <;> rcases huv with huv | huv
    · obtain ⟨o, ho, he⟩ := c.exists_circleSide_succ hF hw
      exact (c.isPositiveSide_succ_iff hF hw ho he).trans
        (c.isPositiveSide_succ_iff hF hu ho (he.trans (hwv.trans huv.symm))).symm
    · exact c.isPositiveSide_succ_iff hF hw hu (huv.trans hwv.symm)
    · exact (c.isPositiveSide_succ_iff hF hu hw (hwv.trans huv.symm)).symm
    · obtain ⟨o, ho, he⟩ := c.exists_circleSide_pred hF hw
      exact (c.isPositiveSide_succ_iff hF ho hw he.symm).symm.trans
        (c.isPositiveSide_succ_iff hF ho hu
          (huv.trans (hwv.symm.trans he.symm)))
  have key : ∀ v, (c.circleGraph i j).Reachable (tail F.vertex s) v → P v := by
    intro v hv
    rw [SimpleGraph.reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => exact spread _ s hs (Or.inl rfl) Iff.rfl
    | @tail v w _ hadj ih =>
      obtain ⟨⟨u, hu, he⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hadj
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact spread w u hu (Or.inr h2) (ih u hu (Or.inl h1))
      · exact spread w u hu (Or.inl h1) (ih u hu (Or.inr h2))
  exact (key _ (SimpleGraph.ConnectedComponent.exact he) s' hs' (Or.inl rfl)).symm

/-- The bichrome surface is the symmetric difference of the monochrome ones, is the same for both
orders of the pigments and is empty for a pigment and itself. -/
theorem bichrome_symmDiff {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α} (c : Colouring N F)
    (i j : Fin N) :
    c.bichrome i j = c.monochrome i \ c.monochrome j ∪ c.monochrome j \ c.monochrome i ∧
      c.bichrome j i = c.bichrome i j ∧ c.bichrome i i = ∅ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext t <;>
    simp [Colouring.bichrome, Colouring.monochrome] <;> tauto

/-- In a closed foam every side in a monochrome or bichrome surface has exactly one partner along
its edge in that surface, and the two are directed against each other in the orientation that
keeps the facets of the first pigment and reverses those of the second. -/
theorem surfaces_closed_oriented {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α} (hF : F.IsClosed)
    (c : Colouring N F) (i j : Fin N) :
    (∀ s, s.1 ∈ c.monochrome i → ∃ s', s' ≠ s ∧ s'.1 ∈ c.monochrome i ∧
        edge F.vertex s' = edge F.vertex s ∧ tail F.vertex s' = head F.vertex s ∧
        ∀ r, edge F.vertex r = edge F.vertex s → r.1 ∈ c.monochrome i → r = s ∨ r = s') ∧
      ∀ s, s.1 ∈ c.bichrome i j → ∃ s', s' ≠ s ∧ s'.1 ∈ c.bichrome i j ∧
        edge F.vertex s' = edge F.vertex s ∧
        ((tail F.vertex s' = head F.vertex s) ↔ (i ∈ c.pigments s.1 ↔ i ∈ c.pigments s'.1)) ∧
        ∀ r, edge F.vertex r = edge F.vertex s → r.1 ∈ c.bichrome i j → r = s ∨ r = s' := by
  constructor
  · intro s hs
    have h0 : ∀ t, c.indicator i t ≠ 0 ↔ t ∈ c.monochrome i := fun t => by
      simp [Colouring.indicator, Colouring.monochrome]
    obtain ⟨s', h1, h2, h3, h4, -, h5⟩ :=
      (c.isUnitCycle_indicator i).exists_partner hF ((h0 _).2 hs)
    refine ⟨s', h1, (h0 _).1 h2, h3, ?_, fun r e hr => h5 r e ((h0 _).2 hr)⟩
    have p : ∀ t, t ∈ c.monochrome i → 0 < c.indicator i t := fun t ht => by
      simp_all [Colouring.indicator, Colouring.monochrome]
    simpa [Foam.dirTail, Foam.dirHead, p _ hs, p _ ((h0 _).1 h2)] using h4
  · intro s hs
    let w := fun t => c.indicator i t - c.indicator j t
    have h0 : ∀ t, w t ≠ 0 ↔ t ∈ c.bichrome i j := fun t => by
      by_cases hi : i ∈ c.pigments t <;> by_cases hj : j ∈ c.pigments t <;>
        simp [w, Colouring.indicator, Colouring.bichrome, hi, hj]
    have p : ∀ t, t ∈ c.bichrome i j → (0 < w t ↔ i ∈ c.pigments t) := fun t ht => by
      by_cases hi : i ∈ c.pigments t <;> by_cases hj : j ∈ c.pigments t <;>
        simp_all [w, Colouring.indicator, Colouring.bichrome]
    obtain ⟨s', h1, h2, h3, h4, -, h5⟩ := (c.isUnitCycle_sub i j).exists_partner hF ((h0 _).2 hs)
    refine ⟨s', h1, (h0 _).1 h2, h3, ?_, fun r e hr => h5 r e ((h0 _).2 hr)⟩
    change (if 0 < w s'.1 then tail F.vertex s' else head F.vertex s') =
      if 0 < w s.1 then head F.vertex s else tail F.vertex s at h4
    simp only [p _ hs, p _ ((h0 _).1 h2)] at h4
    have hne := Foam.tail_ne_head s
    have hne' := Foam.tail_ne_head s'
    rcases Foam.ends_of_edge_eq h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · by_cases a : i ∈ c.pigments s.1 <;> by_cases b : i ∈ c.pigments s'.1 <;>
        simp_all [eq_comm]
    · by_cases a : i ∈ c.pigments s.1 <;> by_cases b : i ∈ c.pigments s'.1 <;>
        simp_all [eq_comm]

/-- In a closed foam the monochrome and bichrome surfaces have even Euler characteristics, as
closed oriented surfaces do, and that of the bichrome surface is the sum of those of the two
monochrome ones less twice that of their common part. -/
theorem surfaces_eulerChar_even {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α} (hF : F.IsClosed)
    (c : Colouring N F) (i j : Fin N) :
    Even (eulerChar F.vertex (c.monochrome i)) ∧ Even (eulerChar F.vertex (c.bichrome i j)) ∧
      eulerChar F.vertex (c.bichrome i j) =
        eulerChar F.vertex (c.monochrome i) + eulerChar F.vertex (c.monochrome j) -
          2 * eulerChar F.vertex (c.monochrome i ∩ c.monochrome j) := by
  have e : c.common i j = c.monochrome i ∩ c.monochrome j := by
    ext t
    simp [Colouring.common, Colouring.monochrome]
  rw [← e]
  exact ⟨c.even_eulerChar_monochrome hF i, c.even_eulerChar_bichrome hF i j,
    c.eulerChar_bichrome hF (c.circlesLocal hF i j)⟩

/-- Every permutation of the pigments permutes the colourings, carrying the surfaces and the
counts of positive circles along. -/
theorem pigment_action {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}
    (π : Equiv.Perm (Fin N)) :
    ∃ e : Colouring N F ≃ Colouring N F, ∀ (c : Colouring N F) (i j : Fin N),
      (e c).monochrome (π i) = c.monochrome i ∧ (e c).bichrome (π i) (π j) = c.bichrome i j ∧
      (e c).positiveCircleCount (π i) (π j) = c.positiveCircleCount i j := by
  refine ⟨Colouring.permuteEquiv π, fun c i j => ?_⟩
  refine ⟨(c.monochrome_permute π _).trans ?_, (c.bichrome_permute π _ _).trans ?_,
    (c.positiveCircleCount_permute π _ _).trans ?_⟩ <;> simp

/-- A Kempe move: the pigments of a pair can be exchanged on the whole of their bichrome
surface, leaving all other pigments alone. -/
theorem kempe_whole {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α} (c : Colouring N F)
    (a b : Fin N) :
    ∃ d : Colouring N F, (∀ t, (a ∈ d.pigments t ↔ ¬ (a ∈ c.pigments t ↔ t ∈ c.bichrome a b)) ∧
        (b ∈ d.pigments t ↔ ¬ (b ∈ c.pigments t ↔ t ∈ c.bichrome a b)) ∧
        ∀ k, k ≠ a → k ≠ b → (k ∈ d.pigments t ↔ k ∈ c.pigments t)) ∧
      d.bichrome a b = c.bichrome a b := by
  have hA : c.IsKempeClosed a b (c.bichrome a b) := ⟨subset_rfl, fun _ _ _ hu _ _ _ => hu⟩
  exact ⟨c.kempe hA, fun t => ⟨Colouring.mem_pigments_kempe_left hA t,
    Colouring.mem_pigments_kempe_right hA t,
    fun k ha hb => Colouring.mem_pigments_kempe_of_ne hA ha hb t⟩, Colouring.bichrome_kempe hA⟩

/-- A binding on a circle of two pigments is positive for exactly one of their orders, so the
negative circles of `(i, j)` are the positive ones of `(j, i)`. -/
theorem negative_iff_positive_swap {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}
    (c : Colouring N F) (i j : Fin N) {s : Fin F.numTriangles × Fin 3}
    (hs : c.IsCircleSide i j s) : ¬ c.IsPositiveSide i j s ↔ c.IsPositiveSide j i s :=
  (c.isPositiveSide_swap_iff_not hs).symm

/-- The source's definition back: with `succ` the cyclic order, a binding is positive when the
facet that follows the thick one carries `i` and the one after it `j`, so that the order is `i`,
`j`, `{i, j}`. -/
theorem positive_eq_source {α : Type} [DecidableEq α] {N : ℕ} {F : Foam α}
    (c : Colouring N F) (i j : Fin N) (succ : Equiv.Perm (Fin F.numTriangles × Fin 3))
    (hsucc : ∀ x, succ (F.prev x) = x) {s : Fin F.numTriangles × Fin 3}
    (hs : IsThick F.vertex F.prev s) :
    c.IsPositiveSide i j s ↔ i ∈ c.pigments (succ s).1 ∧ j ∈ c.pigments (succ (succ s)).1 := by
  have h1 : succ s = F.prev (F.prev s) := by
    conv_lhs => rw [← (F.prev_of_binding s hs.1).2.2]
    exact hsucc _
  have h2 : succ (succ s) = F.prev s := by rw [h1]; exact hsucc _
  rw [h2, h1]
  simp [Colouring.IsPositiveSide, and_comm]

/-- Pigments on the fourteen triangles of the septum foam. -/
def septumSet : Fin 14 → Finset (Fin 3) :=
  ![{0, 1, 2}, {0, 1}, {2}, {0, 1, 2}, {0, 1}, {2}, {0, 1, 2}, {0}, {1, 2}, {0, 1, 2}, {0},
    {1, 2}, {1}, {1}]

/-- A colouring of the septum foam by three pigments. -/
def septumColour : Colouring 3 septumFoam :=
  ⟨Quot.lift septumSet ((by decide +kernel : ∀ t t', RegularAdj septumVertex t t' →
      septumSet t = septumSet t')),
    by
      rintro ⟨t⟩
      revert t
      show ∀ t : Fin 14, (septumSet t).card = septumLabel t
      decide +kernel,
    by
      show ∀ s : Fin 14 × Fin 3, IsThick septumVertex septumNext s →
        septumSet (septumNext s).1 ∪ septumSet (septumNext (septumNext s)).1 = septumSet s.1
      decide +kernel⟩

/-- A circle may run through several bindings: that of the first two pigments in the colouring of
the septum foam passes both singular points, and it counts once, positive for the first order. -/
theorem septum_count :
    septumColour.positiveCircleCount 0 1 = 1 ∧
      septumColour.positiveCircleCount 1 0 = 0 := by
  let P := fun s : Fin 14 × Fin 3 => IsThick septumVertex septumNext s ∧
    (((0 : Fin 3) ∈ septumSet (septumNext s).1 ∧
        (1 : Fin 3) ∈ septumSet (septumNext (septumNext s)).1) ∨
      ((1 : Fin 3) ∈ septumSet (septumNext s).1 ∧
        (0 : Fin 3) ∈ septumSet (septumNext (septumNext s)).1))
  have sides : ∀ s, septumColour.IsCircleSide 0 1 s →
      (tail septumVertex s = 1 ∨ tail septumVertex s = 3 ∨ tail septumVertex s = 4 ∨
          tail septumVertex s = 5) ∧
        (1 : Fin 3) ∈ septumSet (septumNext s).1 ∧
        (0 : Fin 3) ∈ septumSet (septumNext (septumNext s)).1 ∧
        (0 : Fin 3) ∉ septumSet (septumNext s).1 :=
    (by decide +kernel : ∀ s, P s →
      (tail septumVertex s = 1 ∨ tail septumVertex s = 3 ∨ tail septumVertex s = 4 ∨
          tail septumVertex s = 5) ∧
        (1 : Fin 3) ∈ septumSet (septumNext s).1 ∧
        (0 : Fin 3) ∈ septumSet (septumNext (septumNext s)).1 ∧
        (0 : Fin 3) ∉ septumSet (septumNext s).1)
  have exist : ∀ a b : Fin 7, (a, b) ∈ ([(1, 5), (5, 3), (3, 4)] : List (Fin 7 × Fin 7)) →
      ∃ s, septumColour.IsCircleSide 0 1 s ∧ edge septumVertex s = s(a, b) :=
    (by decide +kernel : ∀ a b : Fin 7,
      (a, b) ∈ ([(1, 5), (5, 3), (3, 4)] : List (Fin 7 × Fin 7)) →
        ∃ s, P s ∧ edge septumVertex s = s(a, b))
  have adj : ∀ a b : Fin 7, (a, b) ∈ ([(1, 5), (5, 3), (3, 4)] : List (Fin 7 × Fin 7)) →
      (septumColour.circleGraph 0 1).Adj a b := fun a b h =>
    (SimpleGraph.fromEdgeSet_adj _).2
      ⟨exist a b h, (by decide : ∀ a b : Fin 7,
        (a, b) ∈ ([(1, 5), (5, 3), (3, 4)] : List (Fin 7 × Fin 7)) → a ≠ b) a b h⟩
  have one : ∀ s, septumColour.IsCircleSide 0 1 s →
      (septumColour.circleGraph 0 1).connectedComponentMk (tail septumVertex s) =
        (septumColour.circleGraph 0 1).connectedComponentMk 1 := by
    intro s hs
    have h15 := (adj 1 5 (by decide)).reachable
    have h13 := h15.trans (adj 5 3 (by decide)).reachable
    have h14 := h13.trans (adj 3 4 (by decide)).reachable
    refine SimpleGraph.ConnectedComponent.sound ?_
    obtain e | e | e | e := (sides s hs).1 <;> rw [e]
    · exact h13.symm
    · exact h14.symm
    · exact h15.symm
  obtain ⟨s₀, hs₀, -⟩ := exist 1 5 (by decide)
  constructor
  · rw [Colouring.positiveCircleCount, Set.ncard_eq_one]
    refine ⟨(septumColour.circleGraph 0 1).connectedComponentMk 1,
      Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨s₀, hs₀, one s₀ hs₀⟩,
        fun s hs _ => ⟨(sides s hs).2.1, (sides s hs).2.2.1⟩⟩, ?_⟩⟩
    rintro C ⟨⟨s, hs, rfl⟩, -⟩
    exact one s hs
  · refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)
    rintro C ⟨⟨s, hs, rfl⟩, hC⟩
    exact (sides s ((septumColour.isCircleSide_swap s).1 hs)).2.2.2 (hC s hs rfl).1

/-- Circles are counted one by one, each by its own sign: of the two circles of two theta foams
side by side two are positive, or one, or none. -/
theorem two_circles :
    (twoThetaColour 1 1).positiveCircleCount 0 1 = 2 ∧
      (twoThetaColour 0 1).positiveCircleCount 0 1 = 1 ∧
      (twoThetaColour 0 0).positiveCircleCount 0 1 = 0 := by
  simp [twoThetaColour_positiveCircleCount]

/-- Circles that other bindings join still count one by one: with one pigment for each of three
spheres that coincide in part, the first two pigments have two positive circles, the borders of the
belt along which the first two spheres coincide, though a binding along which both pigments stay on
the same side runs across the belt from one to the other (`GlFoam.Witness.belt_joined`). -/
theorem belt_count : ∃ c : Colouring 3 beltFoam,
    (∀ t : Fin 18, c.pigments t = beltSet t) ∧
      c.positiveCircleCount 0 1 = 2 ∧ c.positiveCircleCount 1 0 = 0 :=
  ⟨beltColour, fun _ => rfl, beltColour_positiveCircleCount⟩

end GlFoam.ColouringTest
