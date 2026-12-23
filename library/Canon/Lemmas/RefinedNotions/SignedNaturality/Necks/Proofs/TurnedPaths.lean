/-
Signed numbers of the discs of a long neck for the families in the other order.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.TurnedSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.TurnedCharacters
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.Bigons
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReversedNecks

/-!
# Long necks for the families in the other order

The reversed path of a long neck is one for the two families in the other order.  Paths near it have
the same signed numbers of discs as this path, and the discs between different crossings cancel,
since the half turn carries the discs to those of the families in their order.

## Main results

* `RefinedNotions.SignedNecks.eventually_forall_levelCount_eq_reverse`: the numbers near the path.
* `RefinedNotions.SignedNecks.eventually_classTwist_discs_reverse_eq_zero`: different crossings.
-/

open Set Metric SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab FarFloer.Signs
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles RefinedNotions.SignedNaturality
open FurtherProofs.FloerNaturality (swapGenerator tendsto_reverse_nearPaths)
open FloerTheory (isTamedPath_revPath)
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Degeneration (Cls Disc)
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff NNReal

noncomputable section

namespace RefinedNotions.SignedNecks

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hs : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.IsThinTriple) (hk : D.k = 1) (hρ : ρ ≤ 2 * T.radius) {i j : Fin 3} (hij : i < j) {N : ℕ}
  (hN : HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
  (hV : ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)
include h hs hT hk hρ hij hN hV

/-- **The signed counts near the reversed path** of a long neck are those of this path, between all
generators over selected ones, for every system of orientations and all weights of the classes. -/
theorem eventually_forall_levelCount_eq_reverse :
    ∀ᶠ P in nearPaths Δ' hij.ne' fun s => J' i j (1 - s), ∀ x ∈ V i j, ∀ y ∈ V i j,
      ∀ (p q : AngleTorus) (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
        (hq : q ∈ range (T.circle i) ∩ range (T.circle j)), 0 ≤ T.discIndex i j p q →
      ∀ (o : CoherentOrientation
          {L | IsTamedPath (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
            (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)) L}
          (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
          (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)))
        (w : Cls ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
          (overGenerator hc hdis T.isTorusSystem (swapGenerator y) hq.symm)
          (overGenerator hc hdis T.isTorusSystem (swapGenerator x) hp.symm) → ℤ)
        (Q : Cls ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
          (overGenerator hc hdis T.isTorusSystem (swapGenerator y) hq.symm)
          (overGenerator hc hdis T.isTorusSystem (swapGenerator x) hp.symm) → ℤ → Prop) (n : ℤ),
        levelCount (fun t : Disc _ _ P _ _ => w t.1.1 * o.diskSign P t.1.1 t.2.1)
            (fun t => Q t.1.1) n =
          levelCount (fun t : Disc _ _ (fun s => J' i j (1 - s)) _ _ =>
            w t.1.1 * o.diskSign (fun s => J' i j (1 - s)) t.1.1 t.2.1) (fun t => Q t.1.1) n := by
  have hA := areCrossing_curve (modelMultiDiagram D c hc hdis T.isTorusSystem)
  have hmem : ∀ᶠ P in nearPaths Δ' hij.ne (J' i j), (Δ'.pairData i j hij.ne).IsPath P :=
    @eventually_mem_nhdsWithin _ (_) _ _
  filter_upwards [(tendsto_reverse_nearPaths Δ' hij.ne (J' i j)).eventually
    ((eventually_forall_levelCount_eq h hs hT.hasSimpleDiscs hT.hasOldDiscs hk hρ hij hN
      (hT.neg_one_le_discIndex i j) hV).and hmem)] with P ⟨hP, hP'⟩ x hx y hy p q hp hq h0 o w Q n
  obtain ⟨R, hR⟩ : ∃ R : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn,
      (fun s => P (1 - s)) = R := ⟨_, rfl⟩
  rw [hR] at hP hP'
  obtain rfl : P = fun s => R (1 - s) :=
    hR ▸ funext fun s => congrArg P (sub_sub_cancel 1 s).symm
  have hF := extendsLocally_discFrames (hA.isSmoothFamily j) (hA.isSmoothFamily i)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).transverse j i hij.ne')
  have key := fun {P} hP => levelCount_reverse (P := P) (hA.isSmoothFamily i).1
    (hA.isSmoothFamily j).1 (hA.crosses i j hij) (x := overGenerator hc hdis T.isTorusSystem x hp)
    (x' := overGenerator hc hdis T.isTorusSystem y hq) o hF hP w Q n
  exact (key (isTamedPath_of_isPath hP')).trans ((hP x hx y hy p q hp hq h0
    (turnedOrientation o hF (fun _ h => h) fun _ h => isTamedPath_revPath h)
    (fun φ => w (Duality.classEquiv φ) * _) (fun φ => Q (Duality.classEquiv φ)) n).trans
      (key (isTamedPath_of_isPath (A := Δ'.pairData i j hij.ne) (h.path i j hij))).symm)

/-- **The discs between different crossings cancel** for all paths near the reversed path of a long
neck, with the absolute signs twisted by maps to the circle that are trivial on the circles of the
torus. -/
theorem eventually_classTwist_discs_reverse_eq_zero :
    ∀ᶠ P in nearPaths Δ' hij.ne' fun s => J' i j (1 - s), ∀ {W : C(D.Surface, Circle)}
      {W' : C((modelMultiDiagram D c hc hdis T.isTorusSystem).Surface, Circle)},
      (∀ x ∈ circleUnion D, W' (oldMap c x) = W x) →
      (∀ i, ∀ y ∈ range (T.circle i), W' (newMap c y) = 1) →
      ∀ {A : Set (Fin D.d → Circle → D.Surface)}
        {A' : Set (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → Circle →
          (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)},
        (∀ i, D.curve i ∈ A ↔ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i ∈ A') →
        ∀ (m : Fin D.k) {p q : AngleTorus} (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
          (hq : q ∈ range (T.circle i) ∩ range (T.circle j)), p ≠ q → 0 ≤ T.discIndex i j p q →
          ∀ {x y : D.Generator i j}, x ∈ V i j → y ∈ V i j →
            ((absoluteRule _ _).twist (classTwist W' A')).discs
              (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P
              (overGenerator hc hdis T.isTorusSystem (swapGenerator y) hq.symm)
              (overGenerator hc hdis T.isTorusSystem (swapGenerator x) hp.symm) = 0 := by
  have hmem : ∀ᶠ P in nearPaths Δ' hij.ne (J' i j), (Δ'.pairData i j hij.ne).IsPath P :=
    @eventually_mem_nhdsWithin _ (_) _ _
  obtain ⟨μ, ν, hs'⟩ := exists_disc_turnDisc (modelMultiDiagram D c hc hdis T.isTorusSystem) hij.ne
  filter_upwards [(tendsto_reverse_nearPaths Δ' hij.ne (J' i j)).eventually
    ((eventually_classTwist_discs_eq_zero h hs hT hk hρ hij hN hV).and hmem)] with P ⟨hP, hP'⟩
    W W' hW hW' A A' hA m p q hp hq hpq h0 x y hx hy
  obtain ⟨R, hR⟩ : ∃ R : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn,
      (fun s => P (1 - s)) = R := ⟨_, rfl⟩
  replace hP := hP hW hW' hA m hp hq hpq h0 hx hy
  rw [hR] at hP hP'
  obtain rfl : P = fun s => R (1 - s) :=
    hR ▸ funext fun s => congrArg P (sub_sub_cancel 1 s).symm
  have key := SignRule.discCount_reverse (P := R)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve i)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).isCurveFamily_curve j)
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).transverse i j hij.ne)
    (x := overGenerator hc hdis T.isTorusSystem x hp)
    (x' := overGenerator hc hdis T.isTorusSystem y hq)
    ((absoluteRule _ _).twist (classTwist W' A')) (fun t => (congrArg₂ (fun (u : ℤˣ) (v : ℤ) =>
      u * v) (disc_classTwist_classEquiv t.1.1) (hs' (isTamedPath_of_isPath hP') t)).trans
        (mul_left_comm _ _ _)) ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m)
  exact key.trans ((congrArg _ hP).trans (mul_zero _))

end RefinedNotions.SignedNecks
