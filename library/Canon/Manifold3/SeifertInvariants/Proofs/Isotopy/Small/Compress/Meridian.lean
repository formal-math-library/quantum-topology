/-
Loops next to an exceptional fibre.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Compress.Orbifold

/-!
# Loops next to an exceptional fibre

A loop in the open tube of the exterior presentation that misses the fibre runs on the boundary
torus up to homotopy in the complement; if it also stays over an arc of the fibre, it is a power
of the meridian.

## Main results

* `Manifold3.SeifertFibration.exists_torusClass_of_mapsTo_openTube`
* `Manifold3.SeifertFibration.exists_meridian_pow_of_mapsTo_arc`
-/

open Set Function Topology Metric FundamentalGroup NormalSurfaces.SeifertClass
open scoped Manifold

noncomputable section

universe u

namespace Manifold3.SeifertFibration

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {I : SeifertSymbol} {K : Set M}

omit [IsManifold (𝓡 3) 1 M] in
/-- The open tube meets the fibre in its core only. -/
theorem openTube_mem_core_iff (T : S.FibredTube) (a : ℂ × Circle) :
    T.openTube a ∈ T.core ↔ a.1 = 0 := by
  constructor
  · rintro ⟨b, hb, hba⟩
    have h : T.openTube (0, b.2) = T.openTube a := hba ▸ congrArg T.toFun
      (Prod.ext (Subtype.ext ((discMap_zero 0 1).trans (Eq.symm hb))) rfl)
    exact (congrArg Prod.fst (T.isTube_openTube.isOpenEmbedding.injective h)).symm
  · intro h
    exact ⟨_, show discMap 0 1 a.1 = 0 by rw [h, discMap_zero], rfl⟩

/-- **A loop in the open tube off the fibre is a loop of the torus.** -/
theorem exists_torusClass_of_mapsTo_openTube (P : ExteriorPresentation o S I K)
    (c : C(Circle, ↥Kᶜ)) (hc : ∀ z, (c z : M) ∈ range P.tube.openTube) :
    ∃ (v : FundamentalGroup (Circle × Circle) (1, 1)) (c₂ : C(Circle, Circle × Circle)),
      RepresentsLoop v c₂ ∧ (∀ z, ∃ a, P.tube.openTube (a, (c₂ z).2) = c z) ∧
        RepresentsLoop (FundamentalGroup.map (boundaryMap P.tube P.boundary_mem) (1, 1) v) c := by
  set T := P.tube
  have hto : IsOpenEmbedding T.openTube := T.isTube_openTube.isOpenEmbedding
  let a : C(Circle, ℂ × Circle) := ⟨fun z => hto.isEmbedding.toHomeomorph.symm ⟨c z, hc z⟩,
    hto.isEmbedding.toHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp c.continuous).subtype_mk _)⟩
  have ha : ∀ z, T.openTube (a z) = c z := fun z =>
    congrArg Subtype.val (hto.isEmbedding.toHomeomorph.apply_symm_apply ⟨c z, hc z⟩)
  have ha0 : ∀ z, (a z).1 ≠ 0 := fun z hz =>
    (c z).2 (by
      have h := (openTube_mem_core_iff T (a z)).2 hz
      rwa [ha z, P.core_eq] at h)
  set p : Circle → ℂ := fun z => discMap 0 1 (a z).1 with hp
  have hp0 : ∀ z, p z ≠ 0 := fun z h => ha0 z
    ((isOpenEmbedding_discMap (0 : ℂ) one_pos).injective (h.trans (discMap_zero 0 1).symm))
  have hp1 : ∀ z, ‖p z‖ ≤ 1 := fun z =>
    (mem_ball_zero_iff.1 (discMap_mem_ball 0 one_pos (a z).1)).le
  have hpc : Continuous p :=
    (isOpenEmbedding_discMap (0 : ℂ) one_pos).continuous.comp (continuous_fst.comp a.continuous)
  let c₂ : C(Circle, Circle × Circle) := ⟨fun z => (⟨(‖p z‖⁻¹ : ℝ) * p z,
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_mul, Complex.norm_real, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hp0 z))])⟩, (a z).2),
    (Continuous.subtype_mk ((Complex.continuous_ofReal.comp
      (hpc.norm.inv₀ fun z => norm_ne_zero_iff.2 (hp0 z))).mul hpc) _).prodMk
      (continuous_snd.comp a.continuous)⟩
  let s : unitInterval → Circle → ℝ := fun t z => (1 - (t : ℝ)) + t * ‖p z‖⁻¹
  have hs : ∀ t z, 0 < s t z ∧ s t z * ‖p z‖ ≤ 1 := fun t z => by
    have h := norm_pos_iff.2 (hp0 z)
    refine ⟨?_, ?_⟩
    · rcases t.2.1.eq_or_lt with e | e
      · simp [s, ← e]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 t.2.2) (mul_pos e (inv_pos.2 h))
    · simp only [s, add_mul, mul_assoc, inv_mul_cancel₀ h.ne', mul_one]
      nlinarith [hp1 z, t.2.2]
  have hball : ∀ t z, ((s t z : ℝ) : ℂ) * p z ∈ closedBall (0 : ℂ) 1 := fun t z => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs t z).1.le]
    exact (hs t z).2
  have hmem : ∀ t z, T.toFun (⟨_, hball t z⟩, (a z).2) ∈ Kᶜ := fun t z h => by
    rw [← P.core_eq] at h
    obtain ⟨b, hb, hbe⟩ := h
    rw [T.isClosedEmbedding.injective hbe] at hb
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hs t z).1.ne') (hp0 z) hb
  have hsc : Continuous fun q : unitInterval × Circle => ((s q.1 q.2 : ℝ) : ℂ) * p q.2 :=
    (Complex.continuous_ofReal.comp ((continuous_const.sub (by fun_prop)).add
      (Continuous.mul (by fun_prop) ((hpc.norm.inv₀ fun z => norm_ne_zero_iff.2 (hp0 z)).comp
        continuous_snd)))).mul (hpc.comp continuous_snd)
  have hhom : c.Homotopic ((boundaryMap T P.boundary_mem).comp c₂) := by
    refine ⟨{
      toFun := fun q => ⟨_, hmem q.1 q.2⟩
      continuous_toFun := Continuous.subtype_mk (T.isClosedEmbedding.continuous.comp
        ((hsc.subtype_mk _).prodMk ((continuous_snd.comp a.continuous).comp continuous_snd))) _
      map_zero_left := fun z => Subtype.ext ?_
      map_one_left := fun z => Subtype.ext ?_ }⟩
    · show T.toFun _ = c z
      rw [← ha z]
      exact congrArg T.toFun (Prod.ext (Subtype.ext (by simp [s, p, FibredTube.discCoord])) rfl)
    · exact congrArg T.toFun (Prod.ext (Subtype.ext (by simp [s, c₂])) rfl)
  have : PathConnectedSpace (Circle × Circle) := FundamentalGroup.pathConnectedSpace_torus
  obtain ⟨v, hv⟩ := exists_representsLoop ((1, 1) : Circle × Circle) c₂
  exact ⟨v, c₂, hv, fun z => ⟨(a z).1, ha z⟩,
    (hv.map (boundaryMap T P.boundary_mem)).of_homotopic hhom.symm⟩

/-- **A loop over an arc of the fibre is a power of the meridian.** -/
theorem exists_meridian_pow_of_mapsTo_arc (P : ExteriorPresentation o S I K)
    (c : C(Circle, ↥Kᶜ)) (hc : ∀ z, (c z : M) ∈ P.tube.openTube '' {a | a.2 ≠ (-1 : Circle)}) :
    ∃ n : ℤ, RepresentsLoop (peripheralMeridian P.x P.y P.h P.tube.α P.β I.b ^ n) c := by
  obtain ⟨v, c₂, hv, hc₂, hvc⟩ := exists_torusClass_of_mapsTo_openTube P c
    fun z => image_subset_range _ _ (hc z)
  have harc : ∀ z, (c₂ z).2 ≠ -1 := fun z => by
    obtain ⟨a, ha⟩ := hc₂ z
    obtain ⟨b, hb, hbe⟩ := hc z
    have := P.tube.isTube_openTube.isOpenEmbedding.injective (hbe.trans ha.symm)
    rw [this] at hb
    exact hb
  obtain ⟨m, k, rfl⟩ := exists_eq_torusClass (1, 1) v
  have hk : k = 0 := by
    have h1 := hv.map (ContinuousMap.snd : C(Circle × Circle, Circle))
    have hdeg : Circle.degree ((ContinuousMap.snd : C(Circle × Circle, Circle)).comp c₂) = 0 := by
      refine Circle.degree_eq_zero_iff_nullhomotopic.2 ⟨1, ⟨{
        toFun := fun q => Circle.exp ((1 - (q.1 : ℝ)) * Complex.arg ((c₂ q.2).2 : ℂ))
        continuous_toFun := ?_
        map_zero_left := fun z => by simp
        map_one_left := fun z => by simp }⟩⟩
      refine Circle.exp.continuous.comp (Continuous.mul (by fun_prop) ?_)
      refine continuous_iff_continuousAt.2 fun q => (Complex.continuousAt_arg ?_).comp
        (f := fun q : unitInterval × Circle => ((c₂ q.2).2 : ℂ)) (by fun_prop)
      rw [Complex.mem_slitPlane_iff]
      by_contra hcon
      push Not at hcon
      refine harc q.2 (Subtype.ext (Complex.ext ?_ ?_))
      · have hn := Circle.norm_coe (c₂ q.2).2
        rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply, hcon.2] at hn
        show ((c₂ q.2).2 : ℂ).re = (-1 : ℂ).re
        simp only [Complex.neg_re, Complex.one_re]
        nlinarith [hcon.1]
      · show ((c₂ q.2).2 : ℂ).im = (-1 : ℂ).im
        simpa using hcon.2
    rw [Circle.representsLoop_iff, hdeg] at h1
    have h2 := (Torus.representsLoop_iff _ _).1 hv
    exact Multiplicative.ofAdd.injective ((congrArg Prod.snd
      (torusEquiv_torusClass (1, 1) m k)).symm.trans h1)
  subst hk
  refine ⟨(P.sign : ℤ) * m, ?_⟩
  rw [zpow_mul, ← P.map_meridian, ← map_zpow, torusClass_zpow, mul_one, mul_zero]
  exact hvc

end Manifold3.SeifertFibration

end
