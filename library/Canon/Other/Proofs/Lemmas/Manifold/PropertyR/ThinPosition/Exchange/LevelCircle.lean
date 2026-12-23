import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.DiscUnknot
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.LevelChart
import Canon.Other.Proofs.Lemmas.Topology.Plane.EmbeddingExtension
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A circle in a level is an unknot

A level of the height on the three-sphere, other than the poles, is a round sphere, thickened by
the concentric ones. A circle in it misses a point, so by the Jordan–Schoenflies theorem it is
the rim of a thick disc whose middle plane lies in the sphere, hence an unknot.

## Main results

* `Canon.ThinPosition.isUnknotInSphere_range_of_height_eq`
-/

noncomputable section

open Set Metric Function Topology Module
open scoped ContDiff Real

namespace Canon.ThinPosition

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- No circle fills a sphere of dimension two. -/
theorem exists_notMem_range_circle {δ : Circle → sphere (0 : E3) 1} (hc : Continuous δ)
    (hi : Injective δ) : ∃ q, q ∉ range δ := by
  by_contra! hall
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let e := Equiv.ofBijective δ ⟨hi, fun q => hall q⟩
  let h := hc.homeoOfEquivCompactToT2 (f := e)
  set σ := (stereographic' 2 (δ 1)).symm
  have hσ : IsOpenEmbedding σ := σ.isOpenEmbedding (by simp [σ])
  let c := Complex.orthonormalBasisOneI.repr
  obtain ⟨u, hu⟩ := surjective_of_injective_circle
    (h := fun u : Circle => h.symm (σ (c (u : ℂ))))
    (h.symm.continuous.comp (hσ.continuous.comp (c.continuous.comp continuous_subtype_val)))
    (fun u v huv => Subtype.ext (c.injective (hσ.injective (h.symm.injective huv))))
    (h.symm (σ (c 0)))
  have h0 : (u : ℂ) = 0 := c.injective (hσ.injective (h.symm.injective hu))
  exact Circle.coe_ne_zero u h0

/-- An embedded circle in a level of the height, not a pole, is an unknot. -/
theorem isUnknotInSphere_range_of_height_eq {γ : Circle → SphereThree} (hγ : Continuous γ)
    (hi : Injective γ) {r : ℝ} (hlo : -1 < r) (hhi : r < 1) (hr : ∀ u, (γ u).1 3 = r) :
    IsUnknotInSphere (range γ) := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set R : ℝ := √((1 + r) / (1 - r))
  have hR2 : R ^ 2 = (1 + r) / (1 - r) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hR : 0 < R := Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
  have hlevel : ∀ p : E3, (toSphereThree p).1 3 = r ↔ ‖p‖ = R := fun p => by
    have hp : (0 : ℝ) < ‖p‖ ^ 2 + 1 := by positivity
    rw [height_toSphereThree, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_div_iff hp.ne',
      ← pow_left_inj₀ (norm_nonneg p) hR.le two_ne_zero, hR2, eq_div_iff (by linarith : 1 - r ≠ 0)]
    constructor <;> intro h <;> linarith
  -- the circle on the unit sphere, missing a point
  have hne : ∀ u, γ u ∈ range toSphereThree := fun u => by
    rw [range_toSphereThree]
    exact fun h => hhi.ne ((hr u).symm.trans ((SphereThree.eq_northPole_iff _).1 h))
  choose g hg using hne
  have hgc : Continuous g := isOpenEmbedding_toSphereThree.isEmbedding.continuous_iff.2 (by
    simpa [Function.comp_def, hg] using hγ)
  have hgn : ∀ u, ‖g u‖ = R := fun u => (hlevel _).1 (hg u ▸ hr u)
  let δ : Circle → sphere (0 : E3) 1 := fun u =>
    ⟨R⁻¹ • g u, by simp [norm_smul, hgn, abs_of_pos hR, hR.ne']⟩
  have hδi : Injective δ := fun u v h => hi (by
    rw [← hg, ← hg, smul_right_injective E3 (inv_ne_zero hR.ne') (congrArg Subtype.val h)])
  obtain ⟨q, hq⟩ := exists_notMem_range_circle (δ := δ)
    ((hgc.const_smul R⁻¹).subtype_mk _) hδi
  set σ := (stereographic' 2 q).symm
  have hσ : IsOpenEmbedding σ := σ.isOpenEmbedding (by simp [σ])
  let c := Complex.orthonormalBasisOneI.repr
  let P : ℂ → sphere (0 : E3) 1 := fun z => σ (c z)
  have hP : IsOpenEmbedding P := hσ.comp c.toHomeomorph.isOpenEmbedding
  have hδP : ∀ u, δ u ∈ range P := fun u => by
    refine ⟨c.symm (stereographic' 2 q (δ u)), ?_⟩
    show σ (c (c.symm _)) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (stereographic' 2 q).left_inv (by
      rw [stereographic'_source]; exact fun h => hq ⟨u, h⟩)
  choose k hk using hδP
  have hδc : Continuous δ := (hgc.const_smul R⁻¹).subtype_mk _
  have hkc : Continuous k := hP.isEmbedding.continuous_iff.2 (by
    simpa [Function.comp_def, hk] using hδc)
  obtain ⟨F, hFc, hFi, hFs, -⟩ := exists_jordan_disc hkc
    fun u v h => hδi (by rw [← hk u, ← hk v, h])
  obtain ⟨j, hj, hjF⟩ := exists_isOpenEmbedding_eqOn_closedBall hFc hFi
  -- the thick disc, by concentric spheres
  let T : ℂ × ℝ → E3 := fun x => (R * Real.exp x.2) • (P (j x.1)).1
  have hT : IsOpenEmbedding T := by
    have hexp : IsOpenEmbedding fun s : ℝ => (Real.expOrderIso s : Ioi (0 : ℝ)) :=
      Real.expOrderIso.toHomeomorph.isOpenEmbedding
    have hne : IsOpenEmbedding (Subtype.val : ({0}ᶜ : Set E3) → E3) :=
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal
    convert (Homeomorph.smulOfNeZero R hR.ne').isOpenEmbedding.comp (hne.comp
      ((homeomorphUnitSphereProd E3).symm.isOpenEmbedding.comp
        ((hP.comp hj).prodMap hexp))) using 1
    funext x
    simp [T, P, mul_smul]
  have hTn : ∀ x, ‖T x‖ = R * Real.exp x.2 := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_eq_of_mem_sphere, mul_one]
  set d : ℂ × ℝ → SphereThree := toSphereThree ∘ T
  have hd : IsOpenEmbedding d := isOpenEmbedding_toSphereThree.comp hT
  have hrange : range γ = (fun z => d (z, 0)) '' sphere 0 1 := by
    have hmid : ∀ z ∈ sphere (0 : ℂ) 1, ∀ u, F z = k u → d (z, 0) = γ u := fun z hz u hze => by
      show toSphereThree ((R * Real.exp 0) • (P (j z)).1) = _
      rw [hjF (sphere_subset_closedBall hz), hze, hk, Real.exp_zero, mul_one,
        show (δ u).1 = R⁻¹ • g u from rfl, smul_inv_smul₀ hR.ne', hg]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      obtain ⟨z, hz, hze⟩ := hFs.symm.subset (mem_range_self (f := k) u)
      exact ⟨z, hz, hmid z hz u hze⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u, hu⟩ := hFs.subset (mem_image_of_mem F hz)
      exact ⟨u, (hmid z hz u hu.symm).symm⟩
  -- a small smooth disc of the sphere in the middle plane
  have hn0 : ‖T (0, 0)‖ = R := by simp [hTn]
  have hreg : fderiv ℝ (fun p : E3 => ‖p‖ ^ 2) (T (0, 0)) ≠ 0 := fun h => by
    rw [fderiv_norm_sq_apply] at h
    have := congrArg (fun L : E3 →L[ℝ] ℝ => L (T (0, 0))) h
    simp [hn0] at this
    nlinarith
  obtain ⟨ψ, -, hψ, hψi, hψ', hψm⟩ := exists_immersedDisc_in_level hT.isOpen_range
    (contDiff_norm_sq ℝ).contDiffOn ⟨(0, 0), rfl⟩ hreg
  rw [hrange]
  refine isUnknotInSphere_thickDisc_rim hd hψ hψi hψ' fun v hv => ?_
  obtain ⟨⟨x, hx⟩, hxn⟩ := hψm hv
  refine ⟨x.1, ?_⟩
  have : ‖T x‖ ^ 2 = R ^ 2 := by rw [hx, ← hn0]; exact hxn
  rw [hTn, pow_left_inj₀ (by positivity) hR.le two_ne_zero, mul_right_eq_self₀] at this
  have h2 : x.2 = 0 := Real.exp_eq_one_iff _ |>.1 (this.resolve_right hR.ne')
  show toSphereThree (T (x.1, 0)) = _
  rw [← hx, ← h2]

end Canon.ThinPosition
