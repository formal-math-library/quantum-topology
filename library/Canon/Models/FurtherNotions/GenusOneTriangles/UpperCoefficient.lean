/-
The coefficients of the triangle map of the finger of the longitude.
-/
import Canon.Models.FurtherNotions.GenusOneTriangles.LowerClasses

/-!
# The coefficients of the finger of the longitude

For every family over the triangle whose triangles are regular, the coefficient of the triangle map
from the crossing of the meridian and the longitude to that of the meridian and the finger is one at
level difference zero and zero at all others.

## Main results

* `FurtherNotions.GenusOneTriangles.seesDiscs_upper`: points that see the discs of the triple diagram.
* `FurtherNotions.GenusOneTriangles.triangleLevelCount_upper`: the coefficients.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle FloerTheory.CliffordMoves
open FurtherNotions.UnbrokenTriangles

noncomputable section

namespace FurtherNotions.GenusOneTriangles

variable (hd : 0 < upperBase.genus + 1 - 1)
  (he : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (finger i))
  (hdis : Pairwise fun i j => Disjoint (range (finger i)) (range (finger j)))
  (hl : ∀ i j s t, upperBase.lower i s = finger j t →
    ((starRingEnd ℂ) (velocity (upperBase.lower i) s) * velocity (finger j) t).im ≠ 0)
  (hu : ∀ i j s t, upperBase.upper i s = finger j t →
    ((starRingEnd ℂ) (velocity (upperBase.upper i) s) * velocity (finger j) t).im ≠ 0)
  (h3 : ∀ i j l, range (upperBase.lower i) ∩ range (upperBase.upper j) ∩ range (finger l) = ∅)
  (hz : upperBase.basepoint ∉ ⋃ i, range (finger i))
  (hcomp : ∀ p ∉ ⋃ i, range (finger i),
    upperBase.basepoint ∈ connectedComponentIn (⋃ i, range (finger i))ᶜ p)

/-- **The marked points see the discs** of the triple diagram with the finger of the longitude. -/
theorem seesDiscs_upper :
    SeesDiscs (AnalyticBridge.tripleOf (D := upperBase) hd he hdis hl hu h3 hz hcomp) 0 1 2
      markedPoints := by
  have h0 : point ∈ markedPoints := Or.inl rfl
  refine ⟨?_, fun s hs h => ?_, ?_, meetsEveryRegion_finger, ?_⟩
  · rintro _ ⟨_, rfl⟩
    exact h0
  · obtain ⟨a, ha⟩ := mem_iUnion.1 h
    obtain ⟨k, hk⟩ := mem_iUnion.1 ha
    obtain ⟨h1, h2, h4⟩ := notMem_of_mem_markedPoints hs k
    match a with
    | 0 => exact h1 hk
    | 1 => exact h2 hk
    | 2 => exact h4 hk
  · exact meetsEveryRegion_of_isPreconnected isPreconnected_compl_standard h0
      (fun k => (notMem_of_mem_markedPoints h0 k).1) fun k => (notMem_of_mem_markedPoints h0 k).2.1
  · exact meetsEveryRegion_of_isPreconnected isPreconnected_compl_finger h0
      (fun k => (notMem_of_mem_markedPoints h0 k).1) fun k => (notMem_of_mem_markedPoints h0 k).2.2

/-- **The coefficients** of the triangle map of the finger of the longitude: for every family whose
triangles are regular the one from the crossing `x` to `v` is one at level difference zero and zero
at all others. -/
theorem triangleLevelCount_upper
    (Δ : MultiAnalyticData (AnalyticBridge.tripleOf (D := upperBase) hd he hdis hl hu h3 hz hcomp))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {J : Fin 3 → upperBase.StructurePath}
    (hJ : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m))
    {T : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin (upperBase.genus + 1 - 1) → ℂ) upperBase.SymProduct}
    (hK : IsTriangleFamily (S := upperBase.Surface) (range ∘ upperBase.lower)
      (range ∘ upperBase.upper) (range ∘ finger) Δ.marked Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2)
      T K)
    (hreg : HasRegularTriangles (S := upperBase.Surface) (range ∘ upperBase.lower)
      (range ∘ upperBase.upper) (range ∘ finger) p K) (n : ℤ) :
    triangleLevelCount (S := upperBase.Surface) (range ∘ upperBase.lower) (range ∘ upperBase.upper)
      (range ∘ finger) point K xCorner thetaCorner vCorner n = if n = 0 then 1 else 0 := by
  have hpoint : ∀ ψ : FingerClass, IsTriangleMultiplicity point ψ 0 := fun ψ => by
    obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
    exact isTriangleMultiplicity_point hu
  split_ifs with hn
  · subst hn
    obtain ⟨u, k, hk, ⟨Λ⟩, hm⟩ := exists_unique_triangle_finger
    have hk0 : ∀ s ∈ markedPoints, IsTriangleMultiplicity s k 0 := fun q hq =>
      hm q (notMem_curvedTriangle hq)
    have hu0 : u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) k := (hk k u).2 ⟨rfl, rfl⟩
    obtain ⟨hx, hy, hv⟩ := hu0.1.vertices_mem
    refine triangleLevelCount_eq_one_of_immersed Δ (i := 0) (j := 1) (l := 2) (by decide)
      (by decide) (by decide) (seesDiscs_upper hd he hdis hl hu h3 hz hcomp)
      (x := ⟨xCorner, hx⟩) (y := ⟨thetaCorner, hy⟩) (v := ⟨vCorner, hv⟩) (k := k) hk0
      (u := u) (Set.ext fun w => (hk k w).trans (and_iff_right rfl)) Λ hp hp' hJ hK
      (hreg _ _ _ k) ((seesDiscs_upper hd he hdis hl hu h3 hz hcomp).notMem _ (Or.inl rfl))
      (hpoint k) fun ψ _ _ hψ => (eq_of_multiplicities_nonneg hψ fun s hs m hm =>
        (isTriangleMultiplicity_unique (notMem_of_mem_markedPoints hs) (hk0 s hs) hm).le).1
  · refine (congrArg (fun s : Set _ => (s.ncard : ZMod 2))
      (Set.eq_empty_of_forall_notMem ?_)).trans (by simp)
    rintro u ⟨ψ, -, hm, -⟩
    exact hn ((hm 0).1 (hpoint ψ)).symm

end FurtherNotions.GenusOneTriangles

end
