/-
The variation of the logarithm of the series along a family, from the rate on the diagonal.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.DiagonalRate
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceFormsShape
import Canon.Lemmas.Manifold3.KKT.Stokes.FamilyVariation

/-!
# The variation of the logarithm along a family

The one block of all vertices is, in a piece, present exactly if all the places of the piece
agree, and it is then unique.  So a sum over the full blocks of the pieces is a sum over the
constant pieces, and the logarithm of the series of the slices of a family varies by the time
integral of these faces.

## Main results

* `Manifold3.KKT.BlockMap.IsFullFace.eq`: the full block is unique.
* `Manifold3.KKT.hasLogVariation_of_fullFace`

This file contains lemmas and auxiliary definitions only.
-/

open Set MeasureTheory Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Interval Classical

noncomputable section

namespace Manifold3.KKT

open Jacobi.Diagram (IsIntegralOverConfigurations configurationDensity)

namespace BlockMap

variable {m : ℕ} {ι : Type*} {cl : Option (Fin m) → ι} {f g : BlockMap cl}

/-- The first member of the full block is the first vertex. -/
theorem IsFullFace.first_some (hf : f.IsFullFace) (u : Fin m) :
    f.first (some u) = some ⟨0, u.pos⟩ := by
  obtain ⟨v, hv⟩ := hf
  have h := f.least (some ⟨0, u.pos⟩)
  rw [hv] at h
  rw [hv u, show v = ⟨0, u.pos⟩ from Fin.ext (by simpa [pointOrder] using h)]

/-- There is one full block. -/
theorem IsFullFace.eq (hf : f.IsFullFace) (hg : g.IsFullFace) : f = g :=
  BlockMap.ext (funext fun a => by
    cases a with
    | none => rw [f.first_none, g.first_none]
    | some u => rw [hf.first_some, hg.first_some])

/-- With more than one vertex the full block is not trivial. -/
theorem IsFullFace.nontrivial (hf : f.IsFullFace) (hm : 2 ≤ m) : f.Nontrivial :=
  ⟨some ⟨1, hm⟩, by rw [hf.first_some]; simp⟩

/-- The vertices of the full block are in one cluster. -/
theorem IsFullFace.cluster_eq_first (hf : f.IsFullFace) (u : Fin m) :
    cl (some u) = cl (some ⟨0, u.pos⟩) := by
  rw [← f.cluster (some u), hf.first_some]

/-- If the vertices are in one cluster there is a full block. -/
theorem exists_isFullFace [NeZero m] (h : ∀ u, cl (some u) = cl (some 0)) :
    ∃ f : BlockMap cl, f.IsFullFace :=
  ⟨⟨Option.map fun _ => 0, fun a => by cases a <;> rfl,
      fun a => by cases a with | none => rfl | some u => exact (h u).symm,
      fun a => by cases a <;> simp [pointOrder]⟩, 0, fun _ => rfl⟩

/-- A sum over the full blocks is the value on the full block, if there is one. -/
theorem sum_isFullFace [NeZero m] [Fintype (BlockMap cl)] (hm : 2 ≤ m) (F : BlockMap cl → ℝ)
    (X : ℝ) (hF : ∀ f : BlockMap cl, f.IsFullFace → F f = X) :
    ∑ f : BlockMap cl with f.Nontrivial ∧ f.IsFullFace, F f =
      if ∀ u, cl (some u) = cl (some 0) then X else 0 := by
  split_ifs with h
  · obtain ⟨f, hf⟩ := exists_isFullFace h
    rw [show (Finset.univ.filter fun f : BlockMap cl => f.Nontrivial ∧ f.IsFullFace) = {f} from
      Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [hf, hf.nontrivial hm],
        fun g hg => (Finset.mem_filter.1 hg).2.2.eq hf⟩, Finset.sum_singleton, hF f hf]
  · exact Finset.sum_eq_zero fun f hf => absurd (fun u => (Finset.mem_filter.1 hf).2.2.cluster_eq_first u) h

end BlockMap

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : E3 → M} {r : ℝ} {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {η η' : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The variation from the full faces.**  If for every degree and every partition into pieces the
full faces add up to `c`, the logarithm varies by minus the time integral of `c`. -/
theorem hasLogVariation_of_fullFace (hΩ : IsFamily o e r τ B Ω)
    (h0 : ∀ x y : M, x ≠ y → slice Ω 0 (x, y) = η (x, y))
    (h1 : ∀ x y : M, x ≠ y → slice Ω 1 (x, y) = η' (x, y))
    {c : ℝ → ∀ n, Diagram (Fin (2 * n)) Empty → ℝ}
    (hfull : ∀ (n : ℕ) {N : ℕ} (z : Fin N → Fin (2 * (n + 1)) → M) (ε : Fin N → ℝ)
      (ρ : Fin N → (Fin (2 * (n + 1)) → M) → ℝ), (∀ k, IsRadius e r (z k) (ε k) ∧ ε k ≤ 1 / 2) →
      (∀ x, ∑ k, ρ k x = 1) → (∀ k, IsSmoothOnTuples (ρ k) ∧ Continuous (ρ k)) →
      (∀ k, IsPieceSupported e (z k) (ε k) (ρ k)) →
      ∀ t ∈ [[(0 : ℝ), 1]], ∀ D ∈ connectedGraphs (2 * (n + 1)),
        ∀ X : Fin N → ℝ, (∀ k, ∀ f : BlockMap (place e (z k)), f.IsFullFace →
          f.graphFace (pieceWeight e (z k) (ε k) (ρ k)) (f.faceForms e (z k) τ B Ω) t D = X k) →
        ∑ k, pieceSign o e (z k) *
          (if ∀ u, place e (z k) (some u) = place e (z k) (some 0) then X k else 0) =
            c t (n + 1) D) :
    HasLogVariation o η η' fun t n D => -(c t n D) := by
  intro Z Z' hZ hZ' φ d
  obtain ⟨he, hr0, hr, -⟩ := hΩ.frame
  obtain ⟨sa, hsa, ha⟩ := dual_component_log_slice hZ h0 φ d
  obtain ⟨sb, hsb, hb⟩ := dual_component_log_slice hZ' h1 φ d
  have hS : ∀ D : Diagram (Fin (2 * d)) Empty,
      D ∈ Vacuum.connected (2 * d) ↔ D ∈ connectedGraphs (2 * d) := fun D =>
    Vacuum.mem_connected.trans mem_connectedGraphs.symm
  have hrate : ∀ t, φ (GradedCompletion.component (Space.degreePart ℝ) d
      (rateSeries fun n D => -(c t n D))) = (Diagram.namingCount d : ℝ)⁻¹ *
        ∑ D ∈ Vacuum.connected (2 * d), -(c t d D) * φ (Space.of ℝ (2 * d) D) := fun t => by
    simp only [rateSeries, GradedCompletion.component_apply, PowerSeries.coeff_mk, gradedPart,
      map_smul, map_sum, smul_eq_mul]
    rw [Finset.ext hS]
  simp only [hrate, intervalIntegral.integral_const_mul]
  rw [ha, hb, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ ?_
  simp only [← sub_mul]
  rcases d with _ | n
  · have hnone : Vacuum.connected (2 * 0) = ∅ := Vacuum.connected_zero
    simp [hnone]
  obtain ⟨N, z, ε, ρ, hε, -, hρ1, hρs, hρK⟩ :=
    exists_pieces (2 * (n + 1)) he hr0 (δ := 1 / 2) (by norm_num)
  have : ∀ k, Fintype (BlockMap (place e (z k))) := fun k => Fintype.ofFinite _
  have hγ : ∀ k, ∀ f : BlockMap (place e (z k)), f.Nontrivial →
      IsFaceLimit Ω e (z k) (ε k) [[(0 : ℝ), 1]] f (f.faceForms e (z k) τ B Ω) := fun k f _ =>
    ⟨f.hasFaceShape_faceForms hΩ (hε k).1 (fun a b => Iff.rfl)
        (fun x hx => mem_closedBall_of_mem_pieceBox hx) _,
      fun D hD => f.hasScaledLimit_faceForms hΩ (hε k).1
        (fun a b => Iff.rfl) (fun x hx => mem_closedBall_of_mem_pieceBox hx) hD isCompact_uIcc⟩
  have hmain := dual_sum_variation_eq_full (z := z) (ε := ε) (ρ := ρ) hΩ (fun k => (hε k).1)
    (fun k => (hε k).2) hρ1 (fun k => (hρs k).1) hρK hγ (S := Vacuum.connected (2 * (n + 1)))
    (fun D => Vacuum.mem_connected) φ hsa hsb
  rw [hmain]
  have hint : ∀ k, IntervalIntegrable (fun t => ∑ D ∈ Vacuum.connected (2 * (n + 1)),
      (∑ f : BlockMap (place e (z k)) with f.Nontrivial ∧ f.IsFullFace,
        f.graphFace (pieceWeight e (z k) (ε k) (ρ k)) (f.faceForms e (z k) τ B Ω) t D) *
          φ (Space.of ℝ (2 * (n + 1)) D)) volume 0 1 := fun k => by
    rw [← Finset.sum_fn]
    refine IntervalIntegrable.sum _ fun D hD => IntervalIntegrable.mul_const ?_ _
    rw [← Finset.sum_fn]
    exact IntervalIntegrable.sum _ fun f hf => (integrable_pieceFace hΩ (fun k => (hε k).1)
      (fun k => (hε k).2) (fun k => (hρs k).1) hρK hγ (Vacuum.mem_connected.1 hD).1 k
        (Finset.mem_filter.1 hf).2.1).2
  simp only [neg_mul, Finset.sum_neg_distrib, intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun k _ => (hint k).const_mul _]
  refine congrArg Neg.neg (intervalIntegral.integral_congr fun t ht => ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D hD => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  refine congrArg (· * _) ?_
  let X : Fin N → ℝ := fun k =>
    if h : ∃ f : BlockMap (place e (z k)), f.IsFullFace then
      h.choose.graphFace (pieceWeight e (z k) (ε k) (ρ k)) (h.choose.faceForms e (z k) τ B Ω) t D
    else 0
  have hX : ∀ k, ∀ f : BlockMap (place e (z k)), f.IsFullFace →
      f.graphFace (pieceWeight e (z k) (ε k) (ρ k)) (f.faceForms e (z k) τ B Ω) t D = X k :=
    fun k f hf => by
      have h : ∃ f : BlockMap (place e (z k)), f.IsFullFace := ⟨f, hf⟩
      simp only [X, dif_pos h]
      rw [h.choose_spec.eq hf]
  rw [← hfull n z ε ρ hε hρ1 hρs hρK t ht D ((hS D).1 hD) X hX]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [BlockMap.sum_isFullFace (by omega) _ (X k) (hX k)]

end Manifold3.KKT

end
