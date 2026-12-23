import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.Flow.CollarClock
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Manifold.ProductOrientation

/-!
# The collar of a parametrised regular level

A regular zero level of a function on a compact manifold, parametrised by a closed manifold,
has a collar indexed by all times on which the function has the sign of the time. A parametrisation
which is positive when followed by the gradient makes the collar preserve orientations.

## Main results

* `Canon.exists_levelCollar`, `Canon.exists_levelCollar_subset`: the collar of a parametrised
  level;
* `Canon.isOrientationPreserving_levelCollar`: its orientation.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

theorem collarHeight_eq_zero_iff {δ t : ℝ} (hδ : δ ≠ 0) : collarHeight δ t = 0 ↔ t = 0 :=
  ⟨fun h => by rw [← collarTime_collarHeight hδ t, h]; simp [collarTime],
    fun h => h ▸ collarHeight_zero δ⟩

theorem collarHeight_pos {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) : 0 < collarHeight δ t := by
  have : 0 < Real.arctan t := by simpa using Real.arctan_strictMono ht
  unfold collarHeight
  positivity

theorem collarHeight_neg {δ t : ℝ} : collarHeight δ (-t) = -collarHeight δ t := by
  simp [collarHeight]

theorem collarHeight_nonneg_iff {δ t : ℝ} (hδ : 0 < δ) : 0 ≤ collarHeight δ t ↔ 0 ≤ t := by
  refine ⟨fun h => not_lt.1 fun ht => ?_, fun h => h.eq_or_lt.elim
    (fun e => by simp [← e, collarHeight_zero]) fun ht => (collarHeight_pos hδ ht).le⟩
  have := collarHeight_pos hδ (neg_pos.2 ht)
  rw [collarHeight_neg] at this
  linarith

theorem collarHeight_nonpos_iff {δ t : ℝ} (hδ : 0 < δ) : collarHeight δ t ≤ 0 ↔ t ≤ 0 := by
  rw [← neg_nonneg, ← collarHeight_neg, collarHeight_nonneg_iff hδ, neg_nonneg]

theorem hasDerivAt_collarHeight_zero (δ : ℝ) :
    HasDerivAt (collarHeight δ) (δ * (2 / Real.pi)) 0 := by
  unfold collarHeight
  refine (((Real.hasDerivAt_arctan 0).const_mul _).const_mul δ).congr_deriv ?_
  simp

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] {f : M → ℝ} {e : S → M}

omit [CompactSpace M] in
/-- A parametrised compact regular zero level has, in any open set around it, a collar on which
the height is that of a flow collar. -/
theorem exists_levelCollar_subset {U : Set M} (hU : IsOpen U) (hCU : f ⁻¹' {0} ⊆ U)
    (hC : IsCompact (f ⁻¹' {0})) (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (he : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ e) (hinj : Injective e)
    (hd : ∀ y, Injective (differential (𝓡 n) (𝓡 (n + 1)) e y)) (hrange : range e = f ⁻¹' {0})
    (hreg : ∀ y, differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f (e y) ≠ 0) :
    ∃ δ > 0, ∃ c : S × ℝ → M, IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) ∞ c ∧
      Injective c ∧ (∀ y, c (y, 0) = e y) ∧ (∀ q, c q ∈ U) ∧
      ∀ q, f (c q) = collarHeight δ q.2 := by
  have hreg' : ∀ x ∈ f ⁻¹' {0},
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) f x ≠ 0 := fun x hx => by
    obtain ⟨y, rfl⟩ := hrange.ge hx
    exact hreg y
  obtain ⟨Φ, X, δ, Ω, hc, hCΩ, hΩU, hδ⟩ :=
    exists_isFlowCollar hU hf.contMDiffOn hC hCU hreg' fun x hx => hx
  have hmem : ∀ y, e y ∈ range hc.levelPoint := fun y => by
    have hy : e y ∈ f ⁻¹' {0} := hrange ▸ mem_range_self y
    exact hc.range_levelPoint.ge ⟨hCΩ hy, hy⟩
  choose g hg using hmem
  have hgs : ContMDiff (𝓡 n) (𝓡 n) ∞ g := fun y =>
    hc.contMDiffAt_of_levelPoint (by rw [show hc.levelPoint ∘ g = e from funext hg]; exact he y)
  have hgi : Injective g := fun y z h => hinj (by rw [← hg, ← hg, h])
  have hgd : ∀ y, Bijective (mfderiv (𝓡 n) (𝓡 n) g y) := fun y => by
    have hcomp := mfderiv_comp (f := g) y
      ((hc.contMDiff_levelPoint _).mdifferentiableAt (by simp))
      ((hgs y).mdifferentiableAt (by simp))
    rw [show hc.levelPoint ∘ g = e from funext hg] at hcomp
    have hi : Injective (mfderiv (𝓡 n) (𝓡 n) g y) := fun v w hvw => hd y (by
      show mfderiv (𝓡 n) (𝓡 (n + 1)) e y v = mfderiv (𝓡 n) (𝓡 (n + 1)) e y w
      rw [hcomp]
      show mfderiv (𝓡 n) (𝓡 (n + 1)) hc.levelPoint (g y) (mfderiv (𝓡 n) (𝓡 n) g y v) =
        mfderiv (𝓡 n) (𝓡 (n + 1)) hc.levelPoint (g y) (mfderiv (𝓡 n) (𝓡 n) g y w)
      rw [hvw])
    let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (mfderiv (𝓡 n) (𝓡 n) g y).toLinearMap
    exact ⟨hi, LinearMap.surjective_of_injective (f := L) hi⟩
  refine ⟨δ, hδ, fun q => hc.collar (g q.1, q.2),
    fun q => ((isLocalDiffeomorph_of_bijective_mfderiv hgs hgd q.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph q.2)).comp _ _
      (hc.isLocalDiffeomorph_collar (g q.1, q.2)),
    fun p q h => ?_, fun y => ?_, fun q => hΩU (hc.range_collar.le (mem_range_self _)),
    fun q => hc.height_collar _⟩
  · have h' := hc.injective_collar h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (hgi h'.1) h'.2
  · exact (hc.collar_zero _).trans (hg y)

/-- A parametrised regular zero level has a collar on which the height is that of a flow
collar. -/
theorem exists_levelCollar (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (he : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ e) (hinj : Injective e)
    (hd : ∀ y, Injective (differential (𝓡 n) (𝓡 (n + 1)) e y)) (hrange : range e = f ⁻¹' {0})
    (hreg : ∀ y, differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f (e y) ≠ 0) :
    ∃ δ > 0, ∃ c : S × ℝ → M, IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) ∞ c ∧
      Injective c ∧ (∀ y, c (y, 0) = e y) ∧ ∀ q, f (c q) = collarHeight δ q.2 :=
  have ⟨δ, hδ, c, hc, hi, h0, _, hh⟩ := exists_levelCollar_subset isOpen_univ (subset_univ _)
    (isClosed_singleton.preimage hf.continuous).isCompact hf he hinj hd hrange hreg
  ⟨δ, hδ, c, hc, hi, h0, hh⟩

omit [T2Space M] [CompactSpace M] in
/-- The collar of a level preserves orientations if the level followed by a direction of ascent is
positive. -/
theorem isOrientationPreserving_levelCollar {c : S × ℝ → M} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hc : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) ∞ c)
    (hce : ∀ y, c (y, 0) = e y) (hh : ∀ q, f (c q) = collarHeight δ q.2)
    {oS : ManifoldOrientation (𝓡 n) S} {oM : ManifoldOrientation (𝓡 (n + 1)) M}
    (hout : ∀ y v, 0 < differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f (e y) v →
      PreservesOrientation
        ((differential (𝓡 n) (𝓡 (n + 1)) e y).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
        (prodOrientation (oS.orient y) realOrientation) (oM.orient (e y))) :
    IsOrientationPreserving (oS.prod ManifoldOrientation.real) oM c := fun q => by
  have hline : IsPreconnected (({q.1} : Set S) ×ˢ (univ : Set ℝ)) :=
    isPreconnected_singleton.prod isPreconnected_univ
  refine PreservesOrientationAt.of_isPreconnected (x := (q.1, (0 : ℝ))) hline
    (fun p _ => (hc p).contMDiffAt.of_le (by simp))
    (fun p _ => bijective_differential (hc p) (by simp)) ⟨rfl, mem_univ _⟩ ?_ ⟨rfl, mem_univ _⟩
  set y := q.1
  have hcd : MDifferentiableAt ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) c (y, 0) :=
    (hc _).mdifferentiableAt (by simp)
  have hi : HasMFDerivAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ)) (fun z : S => (z, (0 : ℝ))) y
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0) :=
    (hasMFDerivAt_id y).prodMk (hasMFDerivAt_const (0 : ℝ) y)
  have hj : HasMFDerivAt 𝓘(ℝ) ((𝓡 n).prod 𝓘(ℝ)) (fun t : ℝ => (y, t)) 0
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const y (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
  have he : differential (𝓡 n) (𝓡 (n + 1)) e y =
      (differential ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) c (y, 0)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod 0) := by
    rw [show e = c ∘ fun z : S => (z, (0 : ℝ)) from funext fun z => (hce z).symm]
    exact (hcd.hasMFDerivAt.comp y hi).mfderiv
  have hv := (hcd.hasMFDerivAt.comp (0 : ℝ) hj)
  set v : EuclideanSpace ℝ (Fin (n + 1)) :=
    differential ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) c (y, 0) ((0, 1) :
      EuclideanSpace ℝ (Fin n) × ℝ)
  have hpos : 0 < differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f (e y) v := by
    have h1 := ((hf _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) hv
    have h2 : HasDerivAt (f ∘ c ∘ fun t : ℝ => (y, t)) (δ * (2 / Real.pi)) 0 := by
      rw [show f ∘ c ∘ (fun t : ℝ => (y, t)) = collarHeight δ from funext fun t => hh (y, t)]
      exact hasDerivAt_collarHeight_zero δ
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2.hasFDerivAt.hasMFDerivAt)
      (1 : TangentSpace 𝓘(ℝ) (0 : ℝ))
    rw [← hce y]
    refine lt_of_lt_of_eq (show (0 : ℝ) < δ * (2 / Real.pi) by positivity) ?_
    exact (h3.trans (one_smul ℝ _)).symm
  show PreservesOrientation _ (prodOrientation (oS.orient y) realOrientation) (oM.orient _)
  rw [hce y]
  convert hout y v hpos using 1
  refine congrArg ContinuousLinearMap.toLinearMap (ContinuousLinearMap.ext fun p => ?_)
  obtain ⟨a, t⟩ := p
  rw [ContinuousLinearMap.coprod_apply, he]
  simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply,
    ContinuousLinearMap.toSpanSingleton_apply, v, ← map_smul, ← map_add]
  congr 1
  simp

end Canon

end
