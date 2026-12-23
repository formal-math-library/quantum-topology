/-
The signed number of the triangles of a long neck, from the signs of pairs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.SignRule
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.Triangles
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelGenerators

/-!
# Signed numbers of the triangles of a long neck

Let three crossings of the torus have one triangle, of index zero.  The triangles of a long neck
over them are its pairs with the triangles of the surface.  So when the sign of a pair is that of
its first part up to one factor, the same is true of the signed numbers of triangles that avoid the
basepoint.

## Main results

* `RefinedNotions.SignedNaturality.triangles_eq_mul_of_pairs`: the signed numbers.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherProofs.NeckTriangles
open scoped Manifold ContDiff NNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

section Levels

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {K : D.FamilyOn} {a : D.Surface}
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {n : ℤ}

/-- Rigid triangles are equal when they are the same maps. -/
theorem rigidTriangle_ext {t t' : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v}
    (h : t.2.1 = t'.2.1) : t = t' := by
  obtain ⟨ψ, u, hu⟩ := t
  obtain ⟨ψ', u', hu'⟩ := t'
  obtain rfl : u = u' := h
  obtain rfl : ψ = ψ' := Subtype.ext (hu.2.1.symm.trans hu'.2.1)
  rfl

/-- The rigid triangles of multiplicity `n` at a point, as maps. -/
theorem mem_levelTriangles_iff_exists (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hi : ∀ k, a ∉ range (D.curve i k)) (hj : ∀ k, a ∉ range (D.curve j k))
    (hl : ∀ k, a ∉ range (D.curve l k))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} :
    u ∈ levelTriangles K a x y v 0 n ↔
      ∃ t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v,
        IsTriangleMultiplicity a t.1.1 n ∧ t.2.1 = u := by
  refine ⟨fun ⟨ψ, hμ, hn, hu⟩ => ⟨⟨⟨ψ, (hμ 0).2 rfl⟩, u, hu⟩, (hn n).2 rfl, rfl⟩, ?_⟩
  rintro ⟨⟨⟨ψ, hψ⟩, u, hu⟩, ht, rfl⟩
  exact ⟨ψ, fun μ => ⟨fun h => (existsUnique_index hij hjl hil ψ).unique h hψ, fun h => h ▸ hψ⟩,
    fun k => ⟨fun h => isTriangleMultiplicity_unique (fun k => ⟨hi k, hj k, hl k⟩) h ht,
      fun h => h ▸ ht⟩, hu⟩

end Levels

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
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

/-- **The signed number of the triangles of a long neck** over crossings with one triangle `e` of
index zero, when the signs of the pairs with `e` are `s` times those of their first parts. -/
theorem triangles_eq_mul_of_pairs (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
    (hs : HasSplitTriangles S hc hdis K' Θ) {b : ℕ → ℕ} (hold : T.HasOldTriangles b) (hk : D.k = 1)
    (hρ : ρ ≤ 2 * T.radius) (hcross : ∀ i, range (T.circle i) ⊆ crossNbhd 1) {x : D.Generator 0 1}
    (hx : x ∈ V 0 1) {y : D.Generator 1 2} (hy : y ∈ V 1 2) {v : D.Generator 0 2} (hv : v ∈ V 0 2)
    {p q r : AngleTorus} (hp : p ∈ range (T.circle 0) ∩ range (T.circle 1))
    (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
    (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2)) (h0 : T.triangleIndex p q r = 0)
    {e : C(closedBall (0 : ℂ) 1, AngleTorus)} (he : T.triangles p q r = {e})
    {σ : SignRule D.Surface D.d} {σ' : SignRule (modelMultiDiagram D c hc hdis
      T.isTorusSystem).Surface (modelMultiDiagram D c hc hdis T.isTorusSystem).d} {s : ℤ}
    (hsign : ∀ (t : Weighted.Triangle (D.curve 0) (D.curve 1) (D.curve 2) K x y v)
      (t' : Weighted.Triangle ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) K'
        (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq)
        (overGenerator hc hdis T.isTorusSystem v hr)),
      IsPairDisc Θ t.2.1 e t'.2.1 → σ'.triangle t' = s * σ.triangle t) (m : Fin D.k) :
    σ'.triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m K'
        (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq)
        (overGenerator hc hdis T.isTorusSystem v hr) = s * σ.triangles m K x y v := by
  have hoff := D.notMem_circle (D.w_notMem_familySet m)
  have hoff' := (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle
    (oldMap_notMem_circleUnion T.isTorusSystem (h.mem_oldMap_source (S.w_notMem m))
      (D.w_notMem_familySet m))
  have hemem : e ∈ T.triangles p q r := he ▸ mem_singleton e
  have hiff := fun {u u'} (hu : IsPairDisc Θ u e u') =>
    (mem_levelTriangles_iff_exists (D := modelMultiDiagram D c hc hdis T.isTorusSystem) (K := K')
      (a := oldMap c (D.w m)) (x := overGenerator hc hdis T.isTorusSystem x hp)
      (y := overGenerator hc hdis T.isTorusSystem y hq)
      (v := overGenerator hc hdis T.isTorusSystem v hr) (n := 0) (u := u') (by decide) (by decide)
      (by decide) (hoff' 0) (hoff' 1) (hoff' 2)).symm.trans
    ((h0 ▸ h.mem_levelTriangles_iff hold hk hu (μ := 0) rfl rfl rfl (S.w_notMem m)
      (D.w_notMem_familySet m) hρ (hcross 0 hp.1) (hcross 1 hq.1) (hcross 0 hr.1) h0.le).trans
      ((and_iff_left hemem).trans (mem_levelTriangles_iff_exists (x := x) (y := y) (v := v)
        (by decide) (by decide) (by decide) (hoff 0) (hoff 1) (hoff 2))))
  -- each triangle of the surface is the first part of one of the neck
  have hex : ∀ t : {t : Weighted.Triangle (D.curve 0) (D.curve 1) (D.curve 2) K x y v //
      IsTriangleMultiplicity (D.w m) t.1.1 0},
      ∃ t' : Weighted.Triangle ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) K'
        (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq)
        (overGenerator hc hdis T.isTorusSystem v hr),
        IsTriangleMultiplicity ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) t'.1.1 0 ∧
          IsPairDisc Θ t.1.2.1 e t'.2.1 := fun t => by
    obtain ⟨u', hu'⟩ := exists_isPairDisc_image (hs.mem_source t.1.2.1 ⟨x, hx, y, hy, v, hv, t.1.1.1,
      0, t.1.1.2, le_rfl, t.1.2.2⟩ e ⟨⟨p, q, r, h0.le, hemem.1⟩, hemem.2⟩)
    obtain ⟨t', ht', rfl⟩ := (hiff hu').2 ⟨t.1, t.2, rfl⟩
    exact ⟨t', ht', hu'⟩
  choose F hF hpair using hex
  refine (finsum_eq_of_bijective (fun t => ⟨F t, hF t⟩) ⟨fun t t' htt => ?_, fun t' => ?_⟩
    fun t => (hsign t.1 (F t) (hpair t)).symm).symm.trans (smul_finsum s _).symm
  · have htt : F t = F t' := congrArg Subtype.val htt
    exact Subtype.ext (rigidTriangle_ext ((hpair t).eq_of_isPairDisc (htt ▸ hpair t')).1)
  · obtain ⟨-, u, e', -, hue, -, -, he'⟩ := h.exists_pair hold hk rfl rfl rfl hs hx hy hv hρ
      (hcross 0 hp.1) (hcross 1 hq.1) (hcross 0 hr.1) h0.le t'.1.1.2 h0.ge t'.1.2.2
    obtain rfl : e' = e := mem_singleton_iff.1 (he ▸ he')
    obtain ⟨t, ht, rfl⟩ := (hiff hue).1 ⟨t'.1, t'.2, rfl⟩
    exact ⟨⟨t, ht⟩, Subtype.ext (rigidTriangle_ext (D := modelMultiDiagram D c hc hdis
      T.isTorusSystem) (ContinuousMap.ext fun z =>
        ((hpair ⟨t, ht⟩).apply z).trans (hue.apply z).symm))⟩

end RefinedNotions.SignedNaturality
