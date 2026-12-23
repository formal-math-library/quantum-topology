/-
The classes of Whitney triangles of the finger of the meridian.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.CliffordMoves
import Canon.Lemmas.FloerTheory.TriangleStepTests.Witnesses.FingerTriangle.LowerCount
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticTriple
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.ImmersedCount
import Canon.Models.FurtherNotions.GenusOneTriangles.FingerTriangles
import Canon.Models.FurtherNotions.GenusOneTriangles.Regions

/-!
# The classes of triangles of the finger of the meridian

The exchange of the two angles carries the classes of triangles of the finger of the longitude to
those of the finger of the meridian, with their multiplicities at the exchanged points.  So the
basepoint has multiplicity zero in each of them and one class alone has no negative multiplicity.

## Main results

* `FurtherNotions.GenusOneTriangles.swapClass`: the bijection of classes.
* `FurtherNotions.GenusOneTriangles.isTriangleMultiplicity_swap_point`,
  `FurtherNotions.GenusOneTriangles.eq_of_lower_multiplicities_nonneg`: the multiplicities.
* `FurtherNotions.GenusOneTriangles.seesDiscs_lower`: points that see the discs of the triple diagram.
* `FurtherNotions.GenusOneTriangles.triangleLevelCount_lower`: the coefficients of the triangle map for
  all regular families.
-/

open scoped Manifold ContDiff Real Topology ENNReal
open Set Metric Filter HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle FloerTheory.CliffordMoves
open FurtherNotions.UnbrokenTriangles

noncomputable section

namespace FurtherNotions.GenusOneTriangles

/-- The classes of triangles of the finger of the meridian. -/
abbrev LowerFingerClass := TriangleClass (torus (range ∘ finger')) (torus (range ∘ lowerCircle))
  (torus (range ∘ upperCircle)) lowerThetaCorner xCorner lowerVCorner

/-- The exchange of the angles on classes of triangles. -/
def swapClass : FingerClass ≃ LowerFingerClass :=
  triangleClassEquiv (symHomeomorph swap.toHomeomorph 1)
    isConjugateTriangleCurves_swap.image_torus_eq.1
    isConjugateTriangleCurves_swap.image_torus_eq.2.1
    isConjugateTriangleCurves_swap.image_torus_eq.2.2 (symHomeomorph_single _)
    (symHomeomorph_single _) (symHomeomorph_single _)

/-- It carries multiplicities along. -/
theorem isTriangleMultiplicity_swapClass {p : AngleTorus} {ψ : FingerClass} {n : ℤ}
    (h : IsTriangleMultiplicity p ψ n) : IsTriangleMultiplicity (swap p) (swapClass ψ) n :=
  isTriangleMultiplicity_conj isAntiBiholomorphic_swap _ _ _ _ _ _ rfl h

/-- **The basepoint has multiplicity zero** in every class. -/
theorem isTriangleMultiplicity_swap_point (ψ : LowerFingerClass) :
    IsTriangleMultiplicity (swap point) ψ 0 := by
  obtain ⟨ψ, rfl⟩ := swapClass.surjective ψ
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  exact isTriangleMultiplicity_swapClass (isTriangleMultiplicity_point hu)

/-- **One class alone has no negative multiplicity** at these points, and it vanishes there. -/
theorem eq_of_lower_multiplicities_nonneg {ψ ψ' : LowerFingerClass}
    (h : ∀ p ∈ swap '' markedPoints, ∀ m, IsTriangleMultiplicity p ψ m → 0 ≤ m)
    (h' : ∀ p ∈ swap '' markedPoints, ∀ m, IsTriangleMultiplicity p ψ' m → 0 ≤ m) :
    ψ = ψ' ∧ ∀ p ∈ swap '' markedPoints, IsTriangleMultiplicity p ψ 0 := by
  obtain ⟨ψ, rfl⟩ := swapClass.surjective ψ
  obtain ⟨ψ', rfl⟩ := swapClass.surjective ψ'
  obtain ⟨rfl, h0⟩ := eq_of_multiplicities_nonneg
    (fun p hp m hm => h _ (mem_image_of_mem _ hp) m (isTriangleMultiplicity_swapClass hm))
    (fun p hp m hm => h' _ (mem_image_of_mem _ hp) m (isTriangleMultiplicity_swapClass hm))
  exact ⟨rfl, forall_mem_image.2 fun p hp => isTriangleMultiplicity_swapClass (h0 p hp)⟩

/-- The points are off the curved triangle. -/
theorem notMem_curvedTriangle {p : AngleTorus} (hp : p ∈ markedPoints) :
    p ∉ AngleTorus.proj '' curvedTriangle := by
  have hπ := Real.pi_gt_three
  rintro ⟨w, ⟨b1, b2, a1, a2⟩, hw⟩
  have hc := Real.neg_one_le_cos w.im
  rcases hp with rfl | rfl | rfl
  · have := eq_of_exp_eq (a := w.re) (b := 0) (by rw [abs_lt]; constructor <;> linarith)
      ((congrArg Prod.fst hw).trans Circle.exp_zero.symm)
    linarith
  · have := eq_of_exp_eq (a := w.im) (b := 5 * π / 4) (by rw [abs_lt]; constructor <;> linarith)
      (congrArg Prod.snd hw)
    linarith
  · have := eq_of_exp_eq (a := w.im) (b := 0) (by rw [abs_lt]; constructor <;> linarith)
      (congrArg Prod.snd hw)
    linarith

/-- The exchanged points are off the circles. -/
theorem notMem_of_mem_swap_markedPoints {p : AngleTorus} (hp : p ∈ swap '' markedPoints)
    (k : Fin 1) :
    p ∉ range (lowerCircle k) ∧ p ∉ range (upperCircle k) ∧ p ∉ range (finger' k) := by
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨h1, h2, h3⟩ := notMem_of_mem_markedPoints hq k
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    exact h2 ⟨s, swap.injective hs⟩
  · rintro ⟨s, hs⟩
    exact h1 ⟨s, swap.injective hs⟩
  · rintro ⟨s, hs⟩
    exact h3 ⟨s, swap.injective hs⟩

/-- The exchanged points meet every region of the meridian and its finger. -/
theorem meetsEveryRegion_finger' :
    MeetsEveryRegion (range ∘ finger') (range ∘ lowerCircle) (swap '' markedPoints) := by
  have hF : ∀ r : AngleTorus, r ∉ ⋃ k, (range ∘ upperCircle) k ∪ (range ∘ finger) k ↔
      swap r ∉ ⋃ k, (range ∘ finger') k ∪ (range ∘ lowerCircle) k := fun r => by
    refine not_congr (mem_iUnion.trans ((exists_congr fun k => ?_).trans mem_iUnion.symm))
    refine or_comm.trans (or_congr ?_ ?_) <;> refine exists_congr fun s => ?_
    · exact swap.injective.eq_iff.symm
    · exact swap.injective.eq_iff.symm
  intro x hx
  obtain ⟨y, rfl⟩ := swap.surjective x
  obtain ⟨q, hq, hqy⟩ := meetsEveryRegion_finger y ((hF y).2 hx)
  refine ⟨swap q, mem_image_of_mem _ hq, (isPreconnected_connectedComponentIn.image swap
    swap.continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem _
      (mem_connectedComponentIn ((hF y).2 hx))) ?_ (mem_image_of_mem _ hqy)⟩
  rintro _ ⟨r, hr, rfl⟩
  exact (hF r).1 (connectedComponentIn_subset _ _ hr)

section Triple

variable (hd : 0 < lowerBase.genus + 1 - 1)
  (he : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (finger' i))
  (hdis : Pairwise fun i j => Disjoint (range (finger' i)) (range (finger' j)))
  (hl : ∀ i j s t, lowerBase.lower i s = finger' j t →
    ((starRingEnd ℂ) (velocity (lowerBase.lower i) s) * velocity (finger' j) t).im ≠ 0)
  (hu : ∀ i j s t, lowerBase.upper i s = finger' j t →
    ((starRingEnd ℂ) (velocity (lowerBase.upper i) s) * velocity (finger' j) t).im ≠ 0)
  (h3 : ∀ i j l, range (lowerBase.lower i) ∩ range (lowerBase.upper j) ∩ range (finger' l) = ∅)
  (hz : lowerBase.basepoint ∉ ⋃ i, range (finger' i))
  (hcomp : ∀ p ∉ ⋃ i, range (finger' i),
    lowerBase.basepoint ∈ connectedComponentIn (⋃ i, range (finger' i))ᶜ p)

/-- **The exchanged points see the discs** of the triple diagram with the finger of the meridian. -/
theorem seesDiscs_lower :
    SeesDiscs (AnalyticBridge.tripleOf (D := lowerBase) hd he hdis hl hu h3 hz hcomp) 2 0 1
      (swap '' markedPoints) := by
  have h0 : swap point ∈ swap '' markedPoints := mem_image_of_mem _ (Or.inl rfl)
  have hoff := fun k => notMem_of_mem_swap_markedPoints h0 k
  refine ⟨?_, fun s hs h => ?_, meetsEveryRegion_finger', ?_, ?_⟩
  · rintro _ ⟨_, rfl⟩
    exact h0
  · obtain ⟨a, ha⟩ := mem_iUnion.1 h
    obtain ⟨k, hk⟩ := mem_iUnion.1 ha
    obtain ⟨h1, h2, h4⟩ := notMem_of_mem_swap_markedPoints hs k
    match a with
    | 0 => exact h1 hk
    | 1 => exact h2 hk
    | 2 => exact h4 hk
  · exact meetsEveryRegion_of_isPreconnected isPreconnected_compl_standard h0
      (fun k => (hoff k).1) fun k => (hoff k).2.1
  · exact meetsEveryRegion_of_isPreconnected isPreconnected_compl_finger' h0
      (fun k => (hoff k).2.2) fun k => (hoff k).2.1

/-- **The coefficients** of the triangle map of the finger of the meridian: for every family whose
triangles are regular the one from the crossing `x` to `v` is one at level difference zero and zero
at all others. -/
theorem triangleLevelCount_lower
    (Δ : MultiAnalyticData (AnalyticBridge.tripleOf (D := lowerBase) hd he hdis hl hu h3 hz hcomp))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {J : Fin 3 → lowerBase.StructurePath}
    (hJ : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m))
    {T : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin (lowerBase.genus + 1 - 1) → ℂ) lowerBase.SymProduct}
    (hK : IsTriangleFamily (S := lowerBase.Surface) (range ∘ finger') (range ∘ lowerBase.lower)
      (range ∘ lowerBase.upper) Δ.marked Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T K)
    (hreg : HasRegularTriangles (S := lowerBase.Surface) (range ∘ finger') (range ∘ lowerBase.lower)
      (range ∘ lowerBase.upper) p K) (n : ℤ) :
    triangleLevelCount (S := lowerBase.Surface) (range ∘ finger') (range ∘ lowerBase.lower)
      (range ∘ lowerBase.upper) (swap point) K lowerThetaCorner xCorner lowerVCorner n =
        if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    obtain ⟨u, k, hk, ⟨Λ⟩, hm⟩ := exists_unique_triangle_finger'
    have hk0 : ∀ s ∈ swap '' markedPoints, IsTriangleMultiplicity s k 0 :=
      forall_mem_image.2 fun q hq => hm q (notMem_curvedTriangle hq)
    have hu0 : u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) k := (hk k u).2 ⟨rfl, rfl⟩
    obtain ⟨hx, hy, hv⟩ := hu0.1.vertices_mem
    refine triangleLevelCount_eq_one_of_immersed Δ (i := 2) (j := 0) (l := 1) (by decide)
      (by decide) (by decide) (seesDiscs_lower hd he hdis hl hu h3 hz hcomp)
      (x := ⟨lowerThetaCorner, hx⟩) (y := ⟨xCorner, hy⟩) (v := ⟨lowerVCorner, hv⟩) (k := k) hk0
      (u := u) (Set.ext fun w => (hk k w).trans (and_iff_right rfl)) Λ hp hp' hJ hK
      (hreg _ _ _ k) ((seesDiscs_lower hd he hdis hl hu h3 hz hcomp).notMem _
        (mem_image_of_mem _ (Or.inl rfl))) (isTriangleMultiplicity_swap_point k) fun ψ _ _ hψ =>
        (eq_of_lower_multiplicities_nonneg hψ fun s hs m hm =>
          (isTriangleMultiplicity_unique (fun j => ?_) (hk0 s hs) hm).le).1
    obtain ⟨h1, h2, h4⟩ := notMem_of_mem_swap_markedPoints hs j
    exact ⟨h4, h1, h2⟩
  · refine (congrArg (fun s : Set _ => (s.ncard : ZMod 2))
      (Set.eq_empty_of_forall_notMem ?_)).trans (by simp)
    rintro u ⟨ψ, -, hm, -⟩
    exact hn ((hm 0).1 (isTriangleMultiplicity_swap_point ψ)).symm

end Triple

end FurtherNotions.GenusOneTriangles

end
