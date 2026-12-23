/-
The product of two transverse diagrams as a combination of simple diagrams near them.
-/
import Canon.Lemmas.Export.Skein.StateSumValue
import Canon.Lemmas.FurtherProofs.ClosedPositivity.CrossingDiagram
import Canon.Lemmas.FurtherProofs.ClosedPositivity.ExistsMap
import Canon.Lemmas.Skein.ClosedDomain.TrivialComponents
import Canon.Lemmas.Surface.CompactCurves

/-!
# Products of transverse diagrams

The product of the classes of two transverse systems of curves of an oriented surface is a
combination of the classes of the simple diagrams which arise when every crossing is smoothed.  The
smoothings change the curves only near the crossings.  So on a closed set without crossings these
simple diagrams have no points off the two systems.

## Main result

* `Skein.curveClass_mul_curveClass_mem_span`: the product as a combination of simple diagrams.
-/

open scoped Manifold ContDiff Topology
open Set Surface Function Skein.Fibred FurtherProofs.ClosedPositivity

noncomputable section

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The class of disjoint smooth simple closed curves is a multiple of the class of a simple diagram
formed by some of them. -/
theorem curveClass_iUnion_mem_span (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R]
    (A : Rˣ) {n : ℕ} {c : Fin n → Set F} (hc : ∀ i, IsSmoothSimpleClosedCurve (c i))
    (hd : Pairwise (Disjoint on c)) {P : Set F → Prop} (hP : ∀ Γ ⊆ ⋃ i, c i, P Γ) :
    curveClass o R A (⋃ i, c i) ∈
      Submodule.span R (curveClass o R A '' {Γ | IsSmoothMulticurve Γ ∧ P Γ}) := by
  rw [curveClass_iUnion_eq_pow_smul o R A hc hd]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨?_, hP _ ?_⟩, rfl⟩)
  · obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin {i | ¬ BoundsSmoothDisk (c i)}
    refine ⟨k, fun j => c (e.symm j), fun j => ⟨hc _, (e.symm j).2⟩, fun i j hij =>
      hd fun h => hij (e.symm.injective (Subtype.ext h)), ?_⟩
    rw [e.symm.surjective.iUnion_comp fun i => c i, iUnion_coe_set]
  · exact iUnion₂_subset fun i _ => subset_iUnion c i

/-- **Products of transverse diagrams.**  The product of the classes of two transverse systems of
curves is a combination of the classes of simple diagrams which, on a given closed set without
common points of the two systems, have no points off the two systems. -/
theorem curveClass_mul_curveClass_mem_span {m n : ℕ} {x : Fin m → ℝ → F} {y : Fin n → ℝ → F}
    (h : IsTransversePair x y) (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R]
    (A : Rˣ) {Z : Set F} (hZ : IsClosed Z) (hd : ∀ i s j t, x i s = y j t → x i s ∉ Z) :
    (curveClass o R A (⋃ i, range (x i)) * curveClass o R A (⋃ j, range (y j)) :
      SkeinAlgebra o R A) ∈ Submodule.span R (curveClass o R A '' {Γ | IsSmoothMulticurve Γ ∧
        Γ ∩ Z ⊆ (⋃ i, range (x i)) ∪ ⋃ j, range (y j)}) := by
  classical
  obtain ⟨k, ⟨M⟩⟩ := h.exists_crossingMap o
  obtain ⟨D, hD, hDc⟩ := M.exists_isShadowDiagram h
  -- charts at the crossings, off the closed set
  set s := (SurfaceDiagram.finite_crossings D).toFinset
  have hs : ∀ p ∈ s, Zᶜ ∈ 𝓝 p := fun p hp => by
    obtain ⟨c, rfl⟩ := hDc ((Finite.mem_toFinset _).1 hp)
    exact hZ.isOpen_compl.mem_nhds (hd _ _ _ _ (M.meet c))
  obtain ⟨e, he, hed⟩ := Export.exists_pairwiseDisjoint_crossingCharts (D := D) (s := s)
    (Finite.coe_toFinset _).subset hs
  -- the smoothings and their curves
  have hres : ∀ S : Finset F, ∃ D' : SurfaceDiagram (∅ : Set F), Export.IsResolution D D' e s
      (fun p => if p ∈ S then SurfaceDiagram.smoothingA else SurfaceDiagram.smoothingB) ∧
        D'.crossings = D.crossings \ s := fun S =>
    Export.exists_isResolution (fun p _ => by
      split_ifs
      exacts [SurfaceDiagram.isPicture_smoothingA, SurfaceDiagram.isPicture_smoothingB])
      (fun p hp => (he p hp).1) hed
  choose D' hD' hD'c using hres
  have harc : ∀ S, ∀ p ∈ (D' S).carrier, SurfaceDiagram.IsArcAt (D' S).carrier p := fun S p hp => by
    rcases (D' S).local_model p hp with h | h | h
    · exact h
    · have h1 := (hD'c S).subset h
      exact (h1.2 ((Finite.coe_toFinset _).superset h1.1)).elim
    · obtain ⟨-, b, hb, -⟩ := (D' S).end_mem p hp (SurfaceDiagram.isBoundaryPoint_of_isEndAt h)
      exact (notMem_empty b hb).elim
  choose N c hc hcd hcu using fun S =>
    exists_eq_iUnion_of_isArcAt (D' S).isCompact_carrier (harc S)
  choose γ hγ hγr using fun S => exists_isCurveSystem_of_pairwise_disjoint (hc S) (hcd S)
  -- the state sum
  obtain ⟨L, hL, hmul⟩ := h.exists_stack o R A
  obtain ⟨Φ, hinj, hΦ, hΦ'⟩ := exists_linearMap_liftBands o R A
  have key : (curveClass o R A (⋃ i, range (x i)) * curveClass o R A (⋃ j, range (y j)) :
      SkeinAlgebra o R A) = ∑ S ∈ s.powerset, ((A ^ (2 * (S.card : ℤ) - s.card) : Rˣ) : R) •
        curveClass o R A (⋃ i, c S i) := hinj (by
    rw [hmul, hΦ h.isDiagram (fun _ => contDiff_const) (fun _ _ => rfl) h.isGap hL hD, map_sum,
      Export.loopSkein_mk_eq_stateSum _ R A (fun p hp => (he p hp).1) hed D' fun S _ => hD' S]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_smul, ← iUnion_congr (hγr S), hΦ' (hγ S) ((hcu S).trans (iUnion_congr (hγr S)).symm)])
  rw [key]
  refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _
    (curveClass_iUnion_mem_span o R A (hc S) (hcd S) fun Γ hΓ p hp => ?_)
  have hpD := (((hD' S).2 p fun q hq hpq => (he q hq).2 hpq hp.2).1).1 ((hcu S).superset (hΓ hp.1))
  rw [hD.1] at hpD
  obtain ⟨i, t, rfl⟩ := hpD
  induction i using Fin.addCases with
  | left i => exact .inl (mem_iUnion.2 ⟨i, t, by simp [stackedCore]⟩)
  | right j => exact .inr (mem_iUnion.2 ⟨j, t, by simp [stackedCore]⟩)

end Skein
