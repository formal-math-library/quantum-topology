/-
The signed numbers of the discs near a long neck for the families in the other order.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.Proofs.DiscCounts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.TurnedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.NeckTops

/-!
# Signed numbers of discs near the reversed path of a long neck

Near the reversed path of a long neck all paths have the signed numbers of discs of the triple
between generators with one crossing of the torus, for the two families in the other order and up to
the signs of these generators.

## Main results

* `RefinedNotions.SignedNecks.eventually_discs_neck_reverse`: one crossing.
* `RefinedNotions.SignedNecks.eventually_hasCountsAbove_reverse`: circles that cross once.
-/

open HeegaardFloer hiding levelCount
open FurtherProofs.FloerNaturality hiding HasCountsAbove
open Set Metric SymmetricProductSpace FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles RefinedNotions.SignedNaturality
open RefinedNotions.SignedNaturality.SignRule
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Degeneration (Disc)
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

/-- **The signed numbers of discs with one crossing** for all paths near the reversed path of a long
neck, and for the characters of maps to the circle that are the same on the circles of the surface
and trivial on those of the torus. -/
theorem eventually_discs_neck_reverse :
    ∀ᶠ P in nearPaths Δ' hij.ne' fun s => J' i j (1 - s), ∀ {W : C(D.Surface, Circle)}
      {W' : C((modelMultiDiagram D c hc hdis T.isTorusSystem).Surface, Circle)},
      (∀ x ∈ circleUnion D, W' (oldMap c x) = W x) →
      (∀ i, ∀ y ∈ range (T.circle i), W' (newMap c y) = 1) →
      ∀ {A : Set (Fin D.d → Circle → D.Surface)}
        {A' : Set (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → Circle →
          (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)},
        (∀ i, D.curve i ∈ A ↔ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i ∈ A') →
        ∀ (m : Fin D.k) {p : AngleTorus} (hp : p ∈ range (T.circle i) ∩ range (T.circle j)),
          ∀ x ∈ V i j, ∀ y ∈ V i j, ((absoluteRule _ _).twist (classTwist W' A')).discs
              (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P
              (overGenerator hc hdis T.isTorusSystem (swapGenerator y) hp.symm)
              (overGenerator hc hdis T.isTorusSystem (swapGenerator x) hp.symm) =
            neckSign T p (swapGenerator y) * neckSign T p (swapGenerator x) *
              ((absoluteRule _ _).twist (classTwist W A)).discs m (fun s => J i j (1 - s))
                (swapGenerator y) (swapGenerator x) := by
  filter_upwards [eventually_forall_levelCount_eq_reverse h hs hT hk hρ hij hN hV] with P hP W W' hW
    hW' A A' hA m p hp x hx y hy
  refine Eq.trans ?_ (discs_neck_reverse h hs hT.hasSimpleDiscs hT.hasOldDiscs hk hρ hij
    (x' := overGenerator hc hdis T.isTorusSystem x hp)
    (y' := overGenerator hc hdis T.isTorusSystem y hp) rfl rfl hx hy hT.range_circle_subset hW hW'
    hA m)
  have hd : ∀ (Q : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn), (fun t : Disc
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i) Q
      (overGenerator hc hdis T.isTorusSystem (swapGenerator y) hp.symm)
      (overGenerator hc hdis T.isTorusSystem (swapGenerator x) hp.symm) =>
      ((absoluteRule _ _).twist (classTwist W' A')).disc t) = fun t =>
        (classTwist W' A').disc t.1.1 * (multiOrientation (modelMultiDiagram D c hc hdis
          T.isTorusSystem) hij.ne').diskSign Q t.1.1 t.2.1 := fun Q =>
    funext fun t => congrArg (((classTwist W' A').disc t.1.1 : ℤ) * ·)
      (absoluteRule_disc_curve hij.ne' t)
  unfold SignRule.discs SignRule.discCount
  exact (congrArg (levelCount · _ 0) (hd P)).trans ((hP x hx y hy p p hp hp
    (hT.discIndex_self i j p).ge (multiOrientation (modelMultiDiagram D c hc hdis T.isTorusSystem)
      hij.ne') (fun φ => (classTwist W' A').disc φ) (IsClassMultiplicity
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m)) 0).trans
          (congrArg (levelCount · _ 0) (hd fun s => J' i j (1 - s))).symm)

/-- **The signed numbers of discs** for all paths near the reversed path of a long neck whose last
family is the third one. -/
theorem eventually_hasCountsAbove_reverse (hj : j = 2) :
    ∀ᶠ P in nearPaths Δ' hij.ne' fun s => J' i j (1 - s), ∀ {W : C(D.Surface, Circle)}
      {W' : C((modelMultiDiagram D c hc hdis T.isTorusSystem).Surface, Circle)},
      (∀ x ∈ circleUnion D, W' (oldMap c x) = W x) →
      (∀ i, ∀ y ∈ range (T.circle i), W' (newMap c y) = 1) →
      ∀ {A : Set (Fin D.d → Circle → D.Surface)}
        {A' : Set (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → Circle →
          (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)},
        (∀ i, D.curve i ∈ A ↔ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i ∈ A') →
        ∀ m : Fin D.k, HasCountsAbove hc hdis T ((absoluteRule _ _).twist (classTwist W A))
          ((absoluteRule _ _).twist (classTwist W' A')) m (swapSet (V i j)) (neckSign T)
          (fun s => J i j (1 - s)) P := by
  filter_upwards [eventually_discs_neck_reverse h hs hT hk hρ hij hN hV] with P hP W W' hW hW' A A'
    hA m
  refine ⟨fun {p} hp => ⟨1, fun x hx y hy => ?_⟩, fun hp hq hpq => absurd ?_ hpq⟩
  · exact (hP hW hW' hA m hp.symm _ hy _ hx).trans (one_mul _).symm
  · subst hj
    exact hT.crossing_eq hij.ne hp.symm hq.symm

end RefinedNotions.SignedNecks
