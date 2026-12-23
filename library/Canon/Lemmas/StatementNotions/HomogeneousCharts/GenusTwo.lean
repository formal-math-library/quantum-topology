/-
The moduli space of rank two and genus two is a smooth manifold.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Moduli
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherNotions.HexagonFamily.Family
import Canon.Lemmas.StatementNotions.HomogeneousCharts.Projective

/-!
# The moduli space of rank two and genus two as a smooth manifold

The moduli space of flat `SU(2)`-connections on a closed surface of genus two has reducible points,
but its homogeneous coordinates make it a smooth manifold, complex projective space of dimension
three.  On the irreducible locus this is the smooth structure of the representations.

## Main results

* `StatementNotions.exists_isLocalDiffeomorph_val_genusTwo`: the smooth structure.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace StatementNotions

/-- **The moduli space of rank two and genus two is a smooth manifold**, with the smooth structure
of the irreducible locus there. -/
theorem exists_isLocalDiffeomorph_val_genusTwo (Q : QuantumModuli 2 2 0) :
    letI := Q.charted
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim 2 2))) (SpecialUnitaryModuli 2 2 0),
      IsManifold (𝓡 (moduliDim 2 2)) ∞ (SpecialUnitaryModuli 2 2 0) ∧
      IsLocalDiffeomorph (𝓡 (moduliDim 2 2)) (𝓡 (moduliDim 2 2)) ∞
        (Subtype.val : irreducibleModuli 2 2 0 → SpecialUnitaryModuli 2 2 0) := by
  let := Q.charted
  have := Q.isManifold
  have := nonempty_irrTotal Q
  obtain ⟨F⟩ := (hasProjectiveFrames_genusTwo Q).nonempty _
    (FurtherNotions.HexagonFamily.isTeichmullerPoint_family (0, 0))
  choose A hA using fun χ =>
    F.exists_twistMatrix rfl (nonempty_bundleLift_isTwist_genusTwo (Q := Q) χ).some
  have hfib : ∀ p q : Q.Total, Q.proj q = Q.proj p → ∃ a : ℂ, F.toFun q = a • F.toFun p :=
    fun p q h => by
      obtain ⟨c, rfl⟩ := (Q.proj_eq_iff _ _).1 h
      exact ⟨_, F.toFun_smul rfl c q⟩
  have L : (Fin 3 → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (moduliDim 2 2)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [moduliDim, Module.finrank_pi_fintype, Complex.finrank_real_complex])
  obtain ⟨hM, hsm, hr⟩ := exists_chartedSpace_of_coordinates L (isOpenQuotientMap_proj Q)
    F.continuous_toFun F.ne_zero (F.exists_eq_smul rfl) (fun p q a h => F.proj_eq_of_smul hA h) hfib
  refine ⟨hM, hsm, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := surjective_projIrr Q x
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (F.ne_zero p.1)
  obtain ⟨r, hrp, hrl⟩ := hr i
  have hrZ : ∀ q : IrrTotal Q, r (Q.projIrr q).1 = L (ratios i (F.restrict q)) := fun q => hrp q.1
  -- in the chart the inclusion is smooth near the point
  have hsmooth : ∀ q : IrrTotal Q, F.toFun q.1 i ≠ 0 →
      ContMDiffAt (𝓡 (moduliDim 2 2)) (𝓡 (moduliDim 2 2)) ∞ (r ∘ Subtype.val) (Q.projIrr q) := by
    intro q hq
    obtain ⟨σ, hσq, hσ, hσπ⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
      Q.contMDiff_proj (Q.surjective_mfderiv_proj q)
    have hσq : σ (Q.projIrr q) = q := hσq
    have h1 : ContMDiffAt (𝓡 (moduliDim 2 2 + 1)) (𝓡 (moduliDim 2 2)) ∞
        (fun q => L (ratios i (F.restrict q))) (σ (Q.projIrr q)) := by
      rw [hσq]
      exact ContMDiffAt.comp (g := L ∘ ratios i) q
        (L.contDiff.contDiffAt.comp _ (contDiffAt_ratios hq)).contMDiffAt (F.contMDiff_restrict q)
    refine (h1.comp (Q.projIrr q) hσ.self_of_nhds).congr_of_eventuallyEq (hσπ.mono fun x hx => ?_)
    have hx : Q.projIrr (σ x) = x := hx
    conv_lhs => rw [← hx]
    exact hrZ (σ x)
  have hnear : ∀ᶠ y in 𝓝 (Q.projIrr p), ContMDiffAt (𝓡 (moduliDim 2 2)) (𝓡 (moduliDim 2 2)) ∞
      (r ∘ Subtype.val) y := by
    have h1 : IsOpen (Q.proj '' {q | F.toFun q i ≠ 0}) := (isOpenQuotientMap_proj Q).isOpenMap _
      (isOpen_ne_fun ((continuous_apply i).comp F.continuous_toFun) continuous_const)
    filter_upwards [(h1.preimage continuous_subtype_val).mem_nhds ⟨p.1, hi, rfl⟩] with y hy
    obtain ⟨q, hq, hqy⟩ := hy
    have h2 : y = Q.projIrr ⟨q, hqy ▸ y.2⟩ := Subtype.ext hqy.symm
    rw [h2]
    exact hsmooth _ hq
  -- and its differential is bijective
  have hinj : Function.Injective (mfderiv (𝓡 (moduliDim 2 2)) (𝓡 (moduliDim 2 2))
      (r ∘ Subtype.val) (Q.projIrr p)) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    obtain ⟨v, rfl⟩ := Q.surjective_mfderiv_proj p u
    have h1 := ((hsmooth p hi).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (Q.contMDiff_proj.mdifferentiable (by simp) p).hasMFDerivAt
    have h2 := ((L.hasFDerivAt.comp _ ((contDiffAt_ratios hi).differentiableAt
      (by simp)).hasFDerivAt).hasMFDerivAt).comp p
        (F.contMDiff_restrict.mdifferentiable (by simp) p).hasMFDerivAt
    rw [show (r ∘ Subtype.val) ∘ Q.projIrr = (L ∘ ratios i) ∘ F.restrict from funext hrZ] at h1
    have h3 := congrArg (fun B : EuclideanSpace ℝ (Fin (moduliDim 2 2 + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim 2 2)) => B v) (hasMFDerivAt_unique h1 h2)
    have h4 : L (fderiv ℝ (ratios i) (F.restrict p) (F.differential p v)) = 0 := h3.symm.trans hu
    exact F.dproj_eq_zero_of_smul hA (eq_smul_of_fderiv_ratios_eq_zero hi
      (L.map_eq_zero_iff.1 h4))
  refine IsLocalDiffeomorphAt.of_comp_left continuous_subtype_val.continuousAt (hrl p.1 hi)
    (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint hnear ⟨hinj, ?_⟩)
  have hbij : ∀ D : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim 2 2)), Function.Injective D → Function.Surjective D :=
    fun D hD => (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hD
  exact hbij _ hinj

end StatementNotions

end
