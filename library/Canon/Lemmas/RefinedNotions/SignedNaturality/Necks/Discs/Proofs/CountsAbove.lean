/-
The signed numbers of the discs near a long neck, for marked rules.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteLaws
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.Proofs.DiscCounts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.Bigons
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.RegularNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.NeckTops

/-!
# Signed numbers of discs near a long neck

Near the path of a long neck all paths have the signed numbers of discs of the triple between
generators with one crossing of the torus, up to the signs of these generators, and none between
different crossings.

## Main results

* `RefinedNotions.SignedNecks.eventually_discs_neck`: one crossing.
* `RefinedNotions.SignedNecks.eventually_hasCountsAbove`: all crossings.
-/

open HeegaardFloer hiding levelCount
open FurtherProofs.FloerNaturality hiding HasCountsAbove
open Set Metric Filter SymmetricProductSpace HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FarFloer.Signs RefinedNotions.SignedNaturality RefinedNotions.SignedNaturality.SignRule
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Degeneration (Disc)
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace RefinedNotions.SignedNecks

/-- The parities of two points whose parities differ have one product. -/
theorem paritySign_mul_eq {d : ℕ} (r : ℝ) {a b : Fin d → ℝ} (h : endParity b = endParity a + 1) :
    paritySign r a * paritySign r b = (-1) ^ ((⌊r / Real.pi⌋ : ℤ) : ZMod 2).val := by
  simp only [paritySign, h]
  generalize ((⌊r / Real.pi⌋ : ℤ) : ZMod 2) = s
  generalize endParity a = e
  revert s e
  decide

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

/-- **The signed numbers of discs with one crossing** for all paths near that of a long neck, and
for the characters of maps to the circle that are the same on the circles of the surface and trivial
on those of the torus. -/
theorem eventually_discs_neck :
    ∀ᶠ P in nearPaths Δ' hij.ne (J' i j), ∀ {W : C(D.Surface, Circle)}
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
              (overGenerator hc hdis T.isTorusSystem x hp)
              (overGenerator hc hdis T.isTorusSystem y hp) =
            neckSign T p x * neckSign T p y *
              ((absoluteRule _ _).twist (classTwist W A)).discs m (J i j) x y := by
  filter_upwards [eventually_forall_levelCount_eq h hs hT.hasSimpleDiscs hT.hasOldDiscs hk hρ hij hN
    (hT.neg_one_le_discIndex i j) hV] with P hP W W' hW hW' A A' hA m p hp x hx y hy
  refine Eq.trans ?_ (discs_neck h hs hT.hasSimpleDiscs hT.hasOldDiscs hk hρ hij
    (x' := overGenerator hc hdis T.isTorusSystem x hp)
    (y' := overGenerator hc hdis T.isTorusSystem y hp) rfl rfl hx hy hT.range_circle_subset hW hW'
    hA m)
  have hd : ∀ (Q : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn), (fun t : Disc
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) Q
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hp) =>
      ((absoluteRule _ _).twist (classTwist W' A')).disc t) = fun t =>
        (classTwist W' A').disc t.1.1 * (multiOrientation (modelMultiDiagram D c hc hdis
          T.isTorusSystem) hij.ne).diskSign Q t.1.1 t.2.1 := fun Q =>
    funext fun t => congrArg (((classTwist W' A').disc t.1.1 : ℤ) * ·)
      (absoluteRule_disc_curve hij.ne t)
  unfold SignRule.discs SignRule.discCount
  exact (congrArg (levelCount · _ 0) (hd P)).trans ((hP x hx y hy p p hp hp
    (hT.discIndex_self i j p).ge (multiOrientation (modelMultiDiagram D c hc hdis T.isTorusSystem)
      hij.ne) (fun φ => (classTwist W' A').disc φ) (IsClassMultiplicity
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m)) 0).trans
          (congrArg (levelCount · _ 0) (hd (J' i j))).symm)

/-- **The signed numbers of discs** for all paths near that of a long neck. -/
theorem eventually_hasCountsAbove :
    ∀ᶠ P in nearPaths Δ' hij.ne (J' i j), ∀ {W : C(D.Surface, Circle)}
      {W' : C((modelMultiDiagram D c hc hdis T.isTorusSystem).Surface, Circle)},
      (∀ x ∈ circleUnion D, W' (oldMap c x) = W x) →
      (∀ i, ∀ y ∈ range (T.circle i), W' (newMap c y) = 1) →
      ∀ {A : Set (Fin D.d → Circle → D.Surface)}
        {A' : Set (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → Circle →
          (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)},
        (∀ i, D.curve i ∈ A ↔ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i ∈ A') →
        ∀ m : Fin D.k, HasCountsAbove hc hdis T ((absoluteRule _ _).twist (classTwist W A))
          ((absoluteRule _ _).twist (classTwist W' A')) m (V i j) (addedSign T i j) (J i j) P := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  filter_upwards [eventually_discs_neck h hs hT hk hρ hij hN hV,
    eventually_classTwist_discs_eq_zero h hs hT hk hρ hij hN hV] with P h1 h2 W W' hW hW' A A' hA m
  refine ⟨fun {p} hp => ?_, fun hp hq hpq h0 _ _ hx hy => h2 hW hW' hA m hp hq hpq h0 hx hy⟩
  set r := crossAngle T 0 1 (AngleTorus.proj (-(Real.pi / 2 : ℝ)))
  refine ⟨if i = 1 then (-1) ^ ((⌊r / Real.pi⌋ : ℤ) : ZMod 2).val else 1, fun x hx y hy =>
    (h1 hW hW' hA m hp x hx y hy).trans ?_⟩
  by_cases h0 : ((absoluteRule _ _).twist (classTwist W A)).discs m (J i j) x y = 0
  · rw [h0]
    simp
  have h3 := paritySign_mul_eq r (parity_discs _ (S.regular_path i j hij) h0)
  unfold addedSign
  split_ifs
  · rw [← h3]
    generalize paritySign r (crossingFrame (D.curve i) (D.curve j) x.1).1 = u
    generalize paritySign r (crossingFrame (D.curve i) (D.curve j) y.1).1 = v
    have hu := Int.units_coe_mul_self u
    have hv := Int.units_coe_mul_self v
    push_cast
    linear_combination -(neckSign T p x * neckSign T p y *
      ((absoluteRule _ _).twist (classTwist W A)).discs m (J i j) x y) * (hu + u * u * hv)
  · simp

end RefinedNotions.SignedNecks
