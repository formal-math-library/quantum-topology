/-
The signed numbers of triangles of a long neck.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassCharacter
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NeckSign
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.PairCounts

/-!
# Signed numbers of triangles of a long neck

At corners over the upper crossing of the two thin circles the rigid triangles of a long neck are
the pairs of the rigid triangles of the surface and the triangle of the torus.  So their signed
numbers are those of the surface, up to one sign and the signs of the three corners.

## Main results

* `RefinedNotions.SignedNecks.exists_triangles_neck`: the signed numbers of triangles that avoid the
  basepoint.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Stab
open FurtherProofs.NeckTriangles RefinedNotions.SignedNaturality
open FloerTheory.TorusTwist (pointDiffeo)
open scoped Manifold ContDiff ENNReal NNReal Real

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

/-- **The signed number of triangles of a long neck** that avoid the basepoint, at corners over the
upper crossing of the two thin circles, for characters of classes that agree on pairs. -/
theorem exists_triangles_neck [NeZero D.d]
    (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hT : T.IsThinTriple)
    (hρ : ρ < 2 * T.radius) (hk : D.k = 1) (hs : HasSplitTriangles S hc hdis K' Θ)
    {q s : AngleTorus} (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
    (hr : s ∈ range (T.circle 0) ∩ range (T.circle 2)) :
    ∃ κ : ℤˣ, ∀ (τ : ClassCharacter D.Surface D.d)
      (τ' : ClassCharacter (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
        (modelMultiDiagram D c hc hdis T.isTorusSystem).d),
      ∀ x ∈ V 0 1, ∀ y ∈ V 1 2, ∀ v ∈ V 0 2,
      (∀ (e : C(closedBall (0 : ℂ) 1, AngleTorus))
        (t : Weighted.Triangle (D.curve 0) (D.curve 1) (D.curve 2) K x y v)
        (t' : Weighted.Triangle ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) K'
          (overGenerator hc hdis T.isTorusSystem x hT.crossing_mem)
          (overGenerator hc hdis T.isTorusSystem y hq)
          (overGenerator hc hdis T.isTorusSystem v hr)),
        IsPairDisc Θ t.2.1 e t'.2.1 → τ'.triangle t'.1.1 = τ.triangle t.1.1) →
      ∀ m : Fin D.k, ((absoluteRule _ _).twist τ').triangles
          (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m K'
          (overGenerator hc hdis T.isTorusSystem x hT.crossing_mem)
          (overGenerator hc hdis T.isTorusSystem y hq)
          (overGenerator hc hdis T.isTorusSystem v hr) =
        κ * factorSign D.d (pointDiffeo.symm (AngleTorus.proj (-(π / 2 : ℝ))))
            (pointDiffeo.symm q) (pointDiffeo.symm s) (circleTriple T (i := 0) (j := 1) (l := 2)
              (by decide) (by decide) (by decide)) (crossingFrame (D.curve 0) (D.curve 1) x.1).1
            (crossingFrame (D.curve 1) (D.curve 2) y.1).1
            (crossingFrame (D.curve 0) (D.curve 2) v.1).1 *
          ((absoluteRule _ _).twist τ).triangles m K x y v := by
  obtain ⟨hone, hi⟩ := hT.triangles_eq hq hr
  obtain ⟨e, he⟩ := ncard_eq_one.1 hone
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hem : e ∈ T.triangles _ q s := he ▸ mem_singleton e
  obtain ⟨κ, hκ⟩ := exists_absoluteRule_pair h hT.range_circle_subset hρ (i := 0) (j := 1) (l := 2)
    (by decide) (by decide) (by decide)
    (w := ⟨fun z => pointDiffeo.symm (e z), pointDiffeo.symm.continuous.comp e.continuous⟩)
    (fun _ => rfl) (isTorusFactor hT hem fun _ => rfl)
  obtain ⟨hreg, τ₀, -, hK⟩ := S.regular_family
  obtain ⟨τ₁, -, hK'⟩ := h.family
  refine ⟨κ, fun τ τ' x hx y hy v hv hτ m => ?_⟩
  have hcr {i : Fin 3} {a : AngleTorus} (ha : a ∈ range (T.circle i)) : a ∈ crossNbhd 1 :=
    hT.range_circle_subset i ha
  have hp := hT.crossing_mem
  refine triangles_eq_mul_of_pairs h hs hT.hasOldTriangles hk hρ.le hT.range_circle_subset hx hy hv
    hp hq hr hi he (fun t t' ht => ?_) m
  exact (congrArg₂ (· * ·) (congrArg Units.val (hτ e t t' ht)) (hκ (h.isNeckFamily
    ⟨⟨_, q, s, hi.le, hem.1⟩, hem.2⟩) (P := ![J 0 1, J 1 2, J 0 2])
    (P' := ![J' 0 1, J' 1 2, J' 0 2])
    (fun k => by fin_cases k <;> exact (S.regular_path _ _ (by decide)).path)
    (fun k => by fin_cases k <;> exact h.path _ _ (by decide)) hK hK' x y v _ _ _
    (h.apply_of_mem_torus x.2.1 (hcr hp.1)).2.symm (h.apply_of_mem_torus y.2.1 (hcr hq.1)).2.symm
    (h.apply_of_mem_torus v.2.1 (hcr hr.1)).2.symm t t' (hreg _ _ _ t.1.1 t.2.1 t.2.2) ht)).trans
      (mul_left_comm _ _ _)

end RefinedNotions.SignedNecks

end
