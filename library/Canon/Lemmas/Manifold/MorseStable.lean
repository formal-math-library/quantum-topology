/-
Morse perturbations that keep a stable property.
-/
import Canon.Lemmas.BordismPresentation.Generation.MorseGeneric

/-!
# Morse perturbations that keep a stable property

A smooth function can be made Morse on a compact set by small changes, each by a linear form in a
chart.  Hence every property of functions that is stable under such changes can be kept.

## Main result

* `Manifold.exists_forall_nondegenerate_of_stable`
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Morse perturbations with a stable property.**  Let `P` be a property of functions that is
stable under small changes by linear forms in smooth maps that vanish on the closed set `S`.  A
smooth function with this property and with no degenerate critical point on the compact set `Z` can
be replaced by one with no degenerate critical point on `Z ∪ C`, for any compact set `C` disjoint
from `S`. -/
theorem exists_forall_nondegenerate_of_stable {P : (M → ℝ) → Prop} {S : Set M} (hS : IsClosed S)
    (hP : ∀ g, ContMDiff I 𝓘(ℝ, ℝ) ∞ g → P g → ∀ Λ : M → E, ContMDiff I 𝓘(ℝ, E) ∞ Λ →
      HasCompactSupport Λ → (∀ x ∈ S, Λ x = 0) →
        ∀ᶠ a in 𝓝 (0 : E →L[ℝ] ℝ), P fun x => g x + a (Λ x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hPf : P f) {Z : Set M} (hZ : IsCompact Z)
    (hnd : ∀ x ∈ Z, IsCriticalPoint I f x → IsNondegenerateCriticalPointB I f x)
    {C : Set M} (hC : IsCompact C) (hCS : Disjoint C S) :
    ∃ g, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ P g ∧
      ∀ x ∈ Z ∪ C, IsCriticalPoint I g x → IsNondegenerateCriticalPointB I g x := by
  suffices h : ∀ f, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → P f → ∀ Z, IsCompact Z →
      (∀ x ∈ Z, IsCriticalPoint I f x → IsNondegenerateCriticalPointB I f x) →
        ∃ g Z', ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ P g ∧ IsCompact Z' ∧ Z ∪ C ⊆ Z' ∧
          ∀ x ∈ Z', IsCriticalPoint I g x → IsNondegenerateCriticalPointB I g x by
    obtain ⟨g, Z', hg, hPg, -, hsub, hgnd⟩ := h f hf hPf Z hZ hnd
    exact ⟨g, hg, hPg, fun x hx => hgnd x (hsub hx)⟩
  clear hnd hZ hPf hf
  refine hC.induction_on (p := fun C => ∀ f, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → P f → ∀ Z, IsCompact Z →
      (∀ x ∈ Z, IsCriticalPoint I f x → IsNondegenerateCriticalPointB I f x) →
        ∃ g Z', ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ P g ∧ IsCompact Z' ∧ Z ∪ C ⊆ Z' ∧
          ∀ x ∈ Z', IsCriticalPoint I g x → IsNondegenerateCriticalPointB I g x) ?_ ?_ ?_ ?_
  · exact fun f hf hPf Z hZ hnd => ⟨f, Z, hf, hPf, hZ, by simp, hnd⟩
  · intro s t hst ht f hf hPf Z hZ hnd
    obtain ⟨g, Z', hg, hPg, hZ', hsub, hgnd⟩ := ht f hf hPf Z hZ hnd
    exact ⟨g, Z', hg, hPg, hZ', (union_subset_union_right Z hst).trans hsub, hgnd⟩
  · intro s t hs ht f hf hPf Z hZ hnd
    obtain ⟨g, Z', hg, hPg, hZ', hsub, hgnd⟩ := hs f hf hPf Z hZ hnd
    obtain ⟨g', Z'', hg', hPg', hZ'', hsub', hgnd'⟩ := ht g hg hPg Z' hZ' hgnd
    exact ⟨g', Z'', hg', hPg', hZ'', by
      rw [← union_assoc]
      exact (union_subset_union_left t hsub).trans hsub', hgnd'⟩
  · intro x hx
    -- a bump function away from `S`
    obtain ⟨χ, hχ⟩ := (SmoothBumpFunction.nhds_basis_support (I := I)
      (hS.isOpen_compl.mem_nhds (disjoint_left.1 hCS hx))).ex_mem
    let Λ : M → E := fun y => χ y • extChartAt I x y
    have hΛ : ContMDiff I 𝓘(ℝ, E) ∞ Λ := χ.contMDiff_smul contMDiffOn_extChartAt
    have hΛS : ∀ y ∈ S, Λ y = 0 := fun y hy => by
      have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hχ h hy
      simp [Λ, h0]
    -- the chart is the identity, read in itself, near `x`
    obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.1 (inter_mem (extChartAt_source_mem_nhds (I := I) x)
      χ.eventuallyEq_one)
    have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
    obtain ⟨K, hK, hKN, hKc⟩ := local_compact_nhds (hNo.mem_nhds hxN)
    have hU : IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' N) :=
      (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hNo
    have hΛU : ∀ y ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' N,
        Λ ((extChartAt I x).symm y) = y := fun y hy => by
      have h1 : χ ((extChartAt I x).symm y) = 1 := (hN hy.2).2
      simp only [Λ, h1, one_smul, (extChartAt I x).right_inv hy.1]
    refine ⟨K, mem_nhdsWithin_of_mem_nhds hK, fun f hf hPf Z hZ hnd => ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (hP f hf hPf Λ hΛ χ.hasCompactSupport.smul_right hΛS)
    obtain ⟨a, ha, hand⟩ := BordismPresentation.exists_norm_lt_forall_nondegenerate hf hΛ hZ
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hnd x hU inter_subset_left hΛU hδ
    refine ⟨fun y => f y + a (Λ y), Z ∪ K, hf.add (a.contMDiff.comp hΛ),
      hball a (mem_ball_zero_iff.2 ha), hZ.union hKc, subset_rfl, fun y hy => hand y ?_⟩
    refine hy.imp id fun hy => ⟨extChartAt I x y, ⟨?_, ?_⟩, ?_⟩
    · exact (extChartAt I x).map_source (hN (hKN hy)).1
    · rw [mem_preimage, (extChartAt I x).left_inv (hN (hKN hy)).1]
      exact hKN hy
    · exact (extChartAt I x).left_inv (hN (hKN hy)).1

end Manifold
