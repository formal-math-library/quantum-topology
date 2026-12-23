/-
Regular families near a long neck with the signed triangles of the surface.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.Proofs.DiscSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NearbyTriangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NeckCounts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.PairCharacters

/-!
# Signed triangles near a long neck

Each generator of a pair of families gets a sign when a crossing of two circles of the torus is
added to it.  Near a long neck there are regular families whose signed numbers of triangles over the
upper crossing of the two thin circles are those of the surface, up to these signs and one more.

## Main definitions

* `RefinedNotions.SignedNaturality.addedSign`: the sign of a generator.

## Main results

* `RefinedNotions.SignedNaturality.exists_unit_eventually_exists_isRegularFamily`: the families.
-/

open Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open RefinedNotions.SignedNecks
open FloerTheory.TorusTwist (pointDiffeo)
open scoped Manifold ContDiff ENNReal NNReal Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : MultiDiagram 3} {i j : Fin 3}

/-- The sign of the generator `x` when the crossing `p` of two circles of the torus is added to it.
For the second and third families it contains the parity of `x` if the upper crossing of the first
two circles is odd. -/
def addedSign (T : MarkedCircles) (i j : Fin 3) (p : AngleTorus) (x : D.Generator i j) : ℤˣ :=
  neckSign T p x * if i = 1 then paritySign (crossAngle T 0 1 (AngleTorus.proj (-(π / 2 : ℝ))))
    (crossingFrame (D.curve i) (D.curve j) x.1).1 else 1

/-- These are the signs of the three corners of a triangle over the upper crossing. -/
theorem factorSign_eq (T : MarkedCircles) (q r : AngleTorus) (x : D.Generator 0 1)
    (y : D.Generator 1 2) (v : D.Generator 0 2) :
    factorSign D.d (pointDiffeo.symm (AngleTorus.proj (-(π / 2 : ℝ)))) (pointDiffeo.symm q)
        (pointDiffeo.symm r) (circleTriple T (i := 0) (j := 1) (l := 2) (by decide) (by decide)
          (by decide)) (crossingFrame (D.curve 0) (D.curve 1) x.1).1
        (crossingFrame (D.curve 1) (D.curve 2) y.1).1
        (crossingFrame (D.curve 0) (D.curve 2) v.1).1 =
      addedSign T 0 1 (AngleTorus.proj (-(π / 2 : ℝ))) x * addedSign T 1 2 q y *
        addedSign T 0 2 r v := by
  rw [addedSign, addedSign, addedSign, if_neg (by decide), if_pos rfl, if_neg (by decide), mul_one,
    mul_one]
  rfl

variable {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {c : BoundaryCoordinates D.Surface 1} {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- **Regular families near a long neck** with the signed numbers of triangles of the surface, for
regular paths near those of the neck and the characters of maps to the circle that are the same on
the circles of the surface and trivial on those of the torus. -/
theorem exists_unit_eventually_exists_isRegularFamily
    (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
    (hs : HasSplitTriangles S hc hdis K' Θ) (hd : HasSplitDiscs S hc hdis J' Θ)
    (hT : T.IsThinTriple) (hk : D.k = 1) (hρ : ρ < 2 * T.radius) {N : ℕ}
    (hN : HasLowTriangleBound D V N)
    (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)
    [Fact (1 ≤ (3 : ℝ≥0∞))] {q r : AngleTorus} (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
    (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2)) :
    ∃ κ : ℤˣ, ∀ (W : C(D.Surface, Circle))
      (W' : C((modelMultiDiagram D c hc hdis T.isTorusSystem).Surface, Circle))
      (A : Set (Fin D.d → Circle → D.Surface))
      (A' : Set (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → Circle →
        (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)),
      (∀ x ∈ circleUnion D, W' (oldMap c x) = W x) →
      (∀ i, ∀ y ∈ range (T.circle i), W' (newMap c y) = 1) →
      (∀ i, D.curve i ∈ A ↔ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i ∈ A') →
      ∀ F : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn → Prop,
      (∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1),
        Δ'.IsRegularPath 3 0 1 (by decide) P → F P) →
      ∀ᶠ P in nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2) ×ˢ
          nearPaths Δ' (i := 0) (j := 2) (by decide) (J' 0 2),
        Δ'.IsRegularPath 3 1 2 (by decide) P.1 → Δ'.IsRegularPath 3 0 2 (by decide) P.2 →
        ∃ P₀ L, Δ'.IsRegularPath 3 0 1 (by decide) P₀ ∧ F P₀ ∧
          Δ'.IsRegularFamily 3 (trianglePaths 0 2 P₀ P.1 P.2) 0 1 2 L ∧
          ∀ x ∈ V 0 1, ∀ y ∈ V 1 2, ∀ v ∈ V 0 2, ∀ m : Fin D.k,
            ((absoluteRule _ _).twist (classTwist W' A')).triangles
                (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L
                (overGenerator hc hdis T.isTorusSystem x hT.crossing_mem)
                (overGenerator hc hdis T.isTorusSystem y hq)
                (overGenerator hc hdis T.isTorusSystem v hr) =
              κ * (addedSign T 0 1 (AngleTorus.proj (-(π / 2 : ℝ))) x * addedSign T 1 2 q y *
                addedSign T 0 2 r v) *
                ((absoluteRule _ _).twist (classTwist W A)).triangles m K x y v := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  obtain ⟨κ, hκ⟩ := exists_triangles_neck h hT hρ hk hs hq hr
  refine ⟨κ, fun W W' A A' hW hW' hA F hF => ?_⟩
  filter_upwards [eventually_exists_isRegularFamily h hs hd hT.hasSimpleDiscs hT.hasRegularTriangles
    hT.range_circle_subset hT.hasOldTriangles hT.hasOldDiscs hk hρ hN hT.neg_one_le_discIndex hV
    (classTwist W' A') hF] with P hP hP₁ hP₂
  obtain ⟨P₀, L, hP₀, hF₀, hL, hcount⟩ := hP hP₁ hP₂
  refine ⟨P₀, L, hP₀, hF₀, hL, fun x hx y hy v hv m => ?_⟩
  exact (hcount _ ⟨x, hx, y, hy, v, hv, _, q, r, hT.crossing_mem, hq, hr, (hT.triangles_eq hq hr).2,
    rfl⟩ m).trans ((hκ _ _ x hx y hy v hv (fun e t t' htt' =>
      triangle_classTwist_eq_of_pair h hW hW' hA htt') m).trans
        (by rw [factorSign_eq]; push_cast; rfl))

end RefinedNotions.SignedNaturality
