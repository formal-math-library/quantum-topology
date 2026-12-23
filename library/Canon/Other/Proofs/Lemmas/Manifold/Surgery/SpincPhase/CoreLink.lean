import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SqueezeDerivative

/-!
# The new cores of one presentation seen in another

New cores off the cores and the added point of a second gluing give a link in its space. They are
run against their meridian discs in the sense of a charge, and then their tubes are positive.

## Main definitions

* `Canon.Link.IsSurgeryGluing.coresLink`

## Main results

* `Canon.Link.IsSurgeryGluing.tripleProduct_coreMap_pos`
* `Canon.Link.IsSurgeryGluing.exists_coresTube`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

open SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma continuous_tripleProduct {X : Type*} [TopologicalSpace X] {a b c : X → E3}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun x => tripleProduct (a x) (b x) (c x) := by
  simp only [tripleProduct, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  fun_prop

/-- An injective linear map from the coordinates of a tube has independent columns. -/
lemma tripleProduct_columns_ne_zero (D : ℝ × ℂ →L[ℝ] E3) (hD : Injective D) :
    tripleProduct (D (1, 0)) (D (0, 1)) (D (0, Complex.I)) ≠ 0 := by
  intro h
  obtain ⟨g, hg0, hg⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hg0
  have e : D (g 0, ⟨g 1, g 2⟩) = 0 := by
    rw [show ((g 0, ⟨g 1, g 2⟩) : ℝ × ℂ) =
      g 0 • (1, 0) + g 1 • (0, 1) + g 2 • (0, Complex.I) by
        simp [Complex.ext_iff], map_add, map_add, map_smul, map_smul, map_smul]
    ext j
    have := congrFun hg j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at this ⊢
    linear_combination this
  have h0 := hD (e.trans (map_zero D).symm)
  fin_cases i
  · exact hi (congrArg Prod.fst h0)
  · exact hi (congrArg (fun q : ℝ × ℂ => q.2.re) h0)
  · exact hi (congrArg (fun q : ℝ × ℂ => q.2.im) h0)

namespace Link.IsOpenTubeFamily

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → E3}

/-- The sign of a tube is that of its differential everywhere. -/
theorem tubeSign_mul_tripleProduct_pos (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents)
    (p : ℝ × ℂ) : (tubeSign (τ i) = 1 ∨ tubeSign (τ i) = -1) ∧
      0 < tubeSign (τ i) * tripleProduct (fderiv ℝ (τ i) p (1, 0)) (fderiv ℝ (τ i) p (0, 1))
        (fderiv ℝ (τ i) p (0, Complex.I)) := by
  set T := fun p => tripleProduct (fderiv ℝ (τ i) p (1, 0)) (fderiv ℝ (τ i) p (0, 1))
    (fderiv ℝ (τ i) p (0, Complex.I)) with hT
  have hD := (hτ.smooth i).continuous_fderiv (by simp)
  have hc : Continuous T := continuous_tripleProduct (hD.clm_apply continuous_const)
    (hD.clm_apply continuous_const) (hD.clm_apply continuous_const)
  have hne : ∀ p, T p ≠ 0 := fun p =>
    tripleProduct_columns_ne_zero _ (hτ.deriv_bijective i p).1
  have hs : tubeSign (τ i) = Real.sign (T (0, 0)) := rfl
  have hrange := isPreconnected_range hc
  rcases (hne (0, 0)).lt_or_gt with h | h
  · refine ⟨.inr (hs.trans (Real.sign_of_neg h)), ?_⟩
    rw [hs, Real.sign_of_neg h, neg_one_mul, neg_pos]
    refine lt_of_not_ge fun hp => ?_
    obtain ⟨q, hq⟩ := hrange.Icc_subset (mem_range_self (0, 0)) (mem_range_self p) ⟨h.le, hp⟩
    exact hne q hq
  · refine ⟨.inl (hs.trans (Real.sign_of_pos h)), ?_⟩
    rw [hs, Real.sign_of_pos h, one_mul]
    refine lt_of_not_ge fun hp => ?_
    obtain ⟨q, hq⟩ := hrange.Icc_subset (mem_range_self p) (mem_range_self (0, 0)) ⟨hp, h.le⟩
    exact hne q hq

/-- The circle of a disc of a tube, run in the sense of the tube, is a positive meridian. -/
theorem exists_isMeridianLoop_tubeSign (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) :
    ∃ γ : C(Circle, ↥L.imageᶜ),
      IsMeridianLoop (standardOrientation 3) L.image (L.curve i) univ γ ∧
        ∀ w : Circle, (γ w : E3) = τ i (0, ⟨(w : ℂ).re, tubeSign (τ i) * (w : ℂ).im⟩) := by
  obtain ⟨hs, hpos⟩ := hτ.tubeSign_mul_tripleProduct_pos i (0, 0)
  set s := tubeSign (τ i)
  refine hτ.isMeridianLoop_tube i (by rcases hs with h | h <;> simp [h]) ?_
  set f := fun x : E3 => τ i (Real.arctan (x 2) / (2 * π), ⟨x 0, s * x 1⟩) with hf
  have hcd : ContDiff ℝ ∞ fun x : E3 =>
      ((Real.arctan (x 2) / (2 * π), ⟨x 0, s * x 1⟩) : ℝ × ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    have h := contDiff_euclidean.1 (contDiff_id : ContDiff ℝ ∞ (id : E3 → E3))
    exact ((Real.contDiff_arctan.comp (h 2)).div_const _).prodMk
      ((Complex.ofRealCLM.contDiff.comp (h 0)).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (h 1))).mul contDiff_const))
  have hfd : DifferentiableAt ℝ f 0 :=
    ((hτ.smooth i).comp hcd).differentiable (by simp) _
  have key : ∀ (j : Fin 3) (k : ℝ → ℝ × ℂ) (k' : ℝ × ℂ), k 0 = (0, 0) →
      HasDerivAt k k' 0 → (∀ t : ℝ, f (t • EuclideanSpace.single j 1) = τ i (k t)) →
        fderiv ℝ f 0 (EuclideanSpace.single j 1) = fderiv ℝ (τ i) (0, 0) k' := by
    intro j k k' hk0 hk he
    have h1 : HasDerivAt (fun t : ℝ => f (t • EuclideanSpace.single j 1))
        (fderiv ℝ f 0 (EuclideanSpace.single j 1)) 0 := by
      have := (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ) : E3)
      simp only [one_smul] at this
      exact hfd.hasFDerivAt.comp_hasDerivAt_of_eq 0 this (by simp)
    have h2 : HasDerivAt (fun t => τ i (k t)) (fderiv ℝ (τ i) (0, 0) k') 0 :=
      ((hτ.smooth i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hk hk0.symm
    exact h1.unique ((funext he).symm ▸ h2)
  have e0 := key 0 (fun t => (0, (t : ℂ))) (0, 1) rfl
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp) fun t => by
      show τ i _ = τ i _
      exact congrArg (τ i) (Prod.ext (by simp) (Complex.ext (by simp) (by simp)))
  have e1 := key 1 (fun t => (0, ((s * t : ℝ) : ℂ) * Complex.I)) (0, (s : ℂ) * Complex.I)
    (by simp) ((hasDerivAt_const _ _).prodMk (by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul s).ofReal_comp.mul_const Complex.I)))
    fun t => by
      show τ i _ = τ i _
      exact congrArg (τ i) (Prod.ext (by simp) (Complex.ext (by simp) (by simp)))
  have e2 := key 2 (fun t => (Real.arctan t / (2 * π), 0)) ((2 * π)⁻¹, 0) (by simp)
    (((Real.hasDerivAt_arctan 0).div_const (2 * π)).prodMk (hasDerivAt_const _ _) |>.congr_deriv
      (by simp [div_eq_mul_inv]))
    fun t => by
      show τ i _ = τ i _
      exact congrArg (τ i) (Prod.ext (by simp) (Complex.ext (by simp) (by simp)))
  have hb : tripleProduct (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1) = 1 := by
    simp [tripleProduct, Matrix.det_fin_three]
  have h := CircleSurgery.tripleProduct_map (fderiv ℝ f 0).toLinearMap
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  simp only [ContinuousLinearMap.coe_coe, e0, e1, e2, hb, mul_one] at h
  rw [← h, show ((0 : ℝ), (s : ℂ) * Complex.I) = s • ((0 : ℝ), Complex.I) by
      simp [Complex.real_smul],
    show ((2 * π)⁻¹, (0 : ℂ)) = (2 * π)⁻¹ • ((1 : ℝ), (0 : ℂ)) by simp, map_smul, map_smul]
  have e : ∀ a b c : E3, ∀ x y : ℝ,
      tripleProduct b (x • c) (y • a) = x * y * tripleProduct a b c := fun a b c x y => by
    simp [tripleProduct, Matrix.det_fin_three]; ring
  rw [e, mul_comm s, mul_assoc]
  exact mul_pos (inv_pos.2 Real.two_pi_pos) hpos

end Link.IsOpenTubeFamily

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace Link.IsSurgeryGluing

variable {L L' : Link} {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {τ' : Fin L'.numComponents → ℝ × ℂ → E3}
  {ψ' : SphereThree → M} {σ' : Fin L'.numComponents → ℝ × ℂ → M}

/-- A new solid torus of the second gluing in the coordinates of the first, its core run against
the sense of the old meridians. -/
def coreMap (g : L.IsSurgeryGluing o τ ψ σ) (_g' : L'.IsSurgeryGluing o τ' ψ' σ')
    (i : Fin L'.numComponents) (p : ℝ × ℂ) : E3 :=
  g.exteriorCoord (σ' i (-tubeSign (τ' i) * p.1, p.2))

lemma contDiffAt_coreMap (g : L.IsSurgeryGluing o τ ψ σ) (g' : L'.IsSurgeryGluing o τ' ψ' σ')
    {i : Fin L'.numComponents} {p : ℝ × ℂ}
    (hp : σ' i (-tubeSign (τ' i) * p.1, p.2) ∈ exteriorDomain ψ σ) :
    ContDiffAt ℝ ∞ (g.coreMap g' i) p ∧ Bijective (fderiv ℝ (g.coreMap g' i) p) := by
  have hs : -tubeSign (τ' i) ≠ 0 := by
    rcases (g'.tubes.tubeSign_mul_tripleProduct_pos i (0, 0)).1 with h | h <;> simp [h]
  let e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 _ hs)).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℂ)
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (g.coreMap g' i) p :=
    ((e.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (g'.solid_localDiffeomorph i (e p))).comp _ _
      (g.exteriorCoord_spec hp).2.2.1
  refine ⟨contMDiffAt_iff_contDiffAt.1 hloc.contMDiffAt, ?_⟩
  have hb := bijective_differential hloc (by simp)
  rwa [show differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (g.coreMap g' i) p = fderiv ℝ (g.coreMap g' i) p from
    mfderiv_eq_fderiv] at hb

/-- The tubes of the cores so run are positive. -/
theorem tripleProduct_coreMap_pos (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o τ' ψ' σ') {i : Fin L'.numComponents}
    (h : σ' i (0, 0) ∈ exteriorDomain ψ σ) :
    0 < tripleProduct (fderiv ℝ (g.coreMap g' i) (0, 0) (1, 0))
      (fderiv ℝ (g.coreMap g' i) (0, 0) (0, 1))
      (fderiv ℝ (g.coreMap g' i) (0, 0) (0, Complex.I)) := by
  set G := fun p => g.exteriorCoord (σ' i p) with hG
  set s := tubeSign (τ' i) with hsdef
  set T := g.coreMap g' i
  have hopen : IsOpen {p : ℝ × ℂ | σ' i (-s * p.1, p.2) ∈ exteriorDomain ψ σ} :=
    g.isOpen_exteriorDomain.preimage (continuous_iff_continuousAt.2 fun p =>
      (g'.solid_localDiffeomorph i _).contMDiffAt.continuousAt.comp'
        (by fun_prop : ContinuousAt (fun p : ℝ × ℂ => (-s * p.1, p.2)) p))
  have h0 : ((0 : ℝ), (0 : ℂ)) ∈ {p : ℝ × ℂ | σ' i (-s * p.1, p.2) ∈ exteriorDomain ψ σ} := by
    simpa using h
  have hT0 := g.contDiffAt_coreMap g' (i := i) (p := (0, 0)) (by simpa [hsdef] using h)
  have hne := tripleProduct_columns_ne_zero _ hT0.2.1
  -- near the core the sign is known
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 ≤ tripleProduct (fderiv ℝ T (0, (r : ℂ)) (1, 0))
      (fderiv ℝ T (0, (r : ℂ)) (0, 1)) (fderiv ℝ T (0, (r : ℂ)) (0, Complex.I)) := by
    have hev : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), σ' i (-s * 0, (r : ℂ)) ∈ exteriorDomain ψ σ :=
      (((continuous_const (y := (0 : ℝ))).prodMk Complex.continuous_ofReal).tendsto' 0 (0, 0)
        (by simp)).eventually (hopen.mem_nhds h0)
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hr0
    replace hr0 : (0 : ℝ) < r := hr0
    set y := τ' i (0, (r : ℂ)) with hy
    have hyL : y ∉ L'.image :=
      g'.tubes.apply_notMem_image 0 (Complex.ofReal_ne_zero.2 hr0.ne')
    have hgl : ∀ a b x : ℝ, 0 < x →
        σ' i (a, (x : ℂ) * unitPoint b) = ψ' (toSphereThree (τ' i (b, (x : ℂ) * unitPoint a))) :=
      fun a b x hx => g'.gluing i a b x hx
    have hu0 : unitPoint 0 = 1 := by simp [unitPoint]
    have hr' : σ' i (0, (r : ℂ)) ∈ exteriorDomain ψ σ := by simpa using hr
    have hym : ψ' (toSphereThree y) ∈ exteriorDomain ψ σ := by
      have := hgl 0 0 r hr0
      rw [hu0, mul_one] at this
      rwa [hy, ← this]
    obtain ⟨hθd, hθ⟩ := g'.det_fderiv_transition_pos g hyL hym
    set θ := g.exteriorCoord ∘ ψ' ∘ toSphereThree
    set A := fderiv ℝ θ y
    set D := fderiv ℝ (τ' i) (0, (r : ℂ))
    have hGd : DifferentiableAt ℝ G (0, (r : ℂ)) := mdifferentiableAt_iff_differentiableAt.1
      (((g'.solid_localDiffeomorph i _).comp _ _
        (g.exteriorCoord_spec hr').2.2.1).mdifferentiableAt (by simp))
    set B := fderiv ℝ G (0, (r : ℂ))
    have key : ∀ (k m : ℝ → ℝ × ℂ) (t : ℝ) (k' m' : ℝ × ℂ), k t = (0, (r : ℂ)) →
        m t = (0, (r : ℂ)) → HasDerivAt k k' t → HasDerivAt m m' t →
        (∀ᶠ x in 𝓝 t, σ' i (k x) = ψ' (toSphereThree (τ' i (m x)))) → B k' = A (D m') := by
      intro k m t k' m' hk hm hk' hm' he
      refine (hGd.hasFDerivAt.comp_hasDerivAt_of_eq t hk' hk.symm).unique ?_
      refine (hθd.hasFDerivAt.comp_hasDerivAt_of_eq t
        (((g'.tubes.smooth i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq t hm'
          hm.symm) (by simp [hy, hm])).congr_of_eventuallyEq (he.mono fun x hx => ?_)
      show G (k x) = _
      simp only [hG, hx]
      rfl
    have hunit : HasDerivAt (fun x : ℝ => (r : ℂ) * unitPoint x)
        ((r * (2 * π) : ℝ) * Complex.I) 0 := by
      have h1 : (fun x : ℝ => (r : ℂ) * unitPoint x) =
          fun x : ℝ => (r : ℂ) * Complex.exp ((x : ℂ) * (2 * π * Complex.I)) := funext fun x => by
        rw [unitPoint, Circle.coe_exp]; push_cast; ring_nf
      rw [h1]
      exact ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (2 * π * Complex.I)).cexp).const_mul
        (r : ℂ)).congr_deriv (by simp; ring)
    have k1 := key (fun x => (x, (r : ℂ))) (fun x => (0, (r : ℂ) * unitPoint x)) 0 (1, 0)
      (0, ((r * (2 * π) : ℝ) : ℂ) * Complex.I) rfl (by simp [hu0])
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
      ((hasDerivAt_const _ _).prodMk hunit) (Eventually.of_forall fun x => by
        simpa [hu0] using hgl x 0 r hr0)
    have k2 := key (fun x => (0, (x : ℂ))) (fun x => (0, (x : ℂ))) r (0, 1) (0, 1) rfl rfl
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id r).ofReal_comp)
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id r).ofReal_comp)
      ((eventually_gt_nhds hr0).mono fun x hx => by simpa [hu0] using hgl 0 0 x hx)
    have k3 := key (fun x => (0, (r : ℂ) * unitPoint x)) (fun x => (x, (r : ℂ))) 0
      (0, ((r * (2 * π) : ℝ) : ℂ) * Complex.I) (1, 0) (by simp [hu0]) rfl
      ((hasDerivAt_const _ _).prodMk hunit)
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)) (Eventually.of_forall fun x => by
        simpa [hu0] using hgl 0 x r hr0)
    have hsm : ∀ c : ℝ, ((0 : ℝ), (c : ℂ) * Complex.I) = c • ((0 : ℝ), Complex.I) := fun c => by
      simp [Complex.real_smul]
    rw [hsm, map_smul, map_smul] at k1
    rw [hsm, map_smul] at k3
    -- the map with the core reversed
    have hTG : ∀ u : ℝ × ℂ, fderiv ℝ T (0, (r : ℂ)) u = B (-s * u.1, u.2) := fun u => by
      have hlin : HasFDerivAt (fun p : ℝ × ℂ => (-s * p.1, p.2))
          (((-s) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ))
          (0, (r : ℂ)) :=
        (((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt).const_mul (-s)).prodMk
          (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt
      have h2 : HasFDerivAt (G ∘ fun p : ℝ × ℂ => (-s * p.1, p.2))
          (B.comp (((-s) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)))
          (0, (r : ℂ)) := by
        refine HasFDerivAt.comp _ ?_ hlin
        simpa using hGd.hasFDerivAt
      rw [show T = G ∘ fun p : ℝ × ℂ => (-s * p.1, p.2) from rfl, h2.fderiv]
      rfl
    have hc : 0 < r * (2 * π) := mul_pos hr0 Real.two_pi_pos
    have e1 : fderiv ℝ T (0, (r : ℂ)) (1, 0) = (-s * (r * (2 * π))) • A (D (0, Complex.I)) := by
      rw [hTG, show ((-s * ((1 : ℝ), (0 : ℂ)).1, ((1 : ℝ), (0 : ℂ)).2) : ℝ × ℂ) =
        (-s) • ((1 : ℝ), (0 : ℂ)) by simp, map_smul, k1, smul_smul]
    have e2 : fderiv ℝ T (0, (r : ℂ)) (0, 1) = A (D (0, 1)) := by rw [hTG, ← k2]; simp
    have e3 : fderiv ℝ T (0, (r : ℂ)) (0, Complex.I) = (r * (2 * π))⁻¹ • A (D (1, 0)) := by
      rw [hTG, ← k3, inv_smul_smul₀ hc.ne']; simp
    obtain ⟨-, hτpos⟩ := g'.tubes.tubeSign_mul_tripleProduct_pos i (0, (r : ℂ))
    have hm := CircleSurgery.tripleProduct_map A.toLinearMap (D (1, 0)) (D (0, 1))
      (D (0, Complex.I))
    simp only [ContinuousLinearMap.coe_coe] at hm
    have e : ∀ a b c : E3, ∀ x y : ℝ,
        tripleProduct (x • c) b (y • a) = -(x * y * tripleProduct a b c) := fun a b c x y => by
      simp [tripleProduct, Matrix.det_fin_three]; ring
    rw [e1, e2, e3, e, hm, mul_assoc (-s), mul_inv_cancel₀ hc.ne', mul_one, neg_mul, neg_neg,
      mul_left_comm]
    exact (mul_pos hθ hτpos).le
  have hcont : ContinuousAt (fun r : ℝ => tripleProduct (fderiv ℝ T (0, (r : ℂ)) (1, 0))
      (fderiv ℝ T (0, (r : ℂ)) (0, 1)) (fderiv ℝ T (0, (r : ℂ)) (0, Complex.I))) 0 := by
    have hf : ContinuousAt (fun r : ℝ => fderiv ℝ T (0, (r : ℂ))) 0 :=
      (hT0.1.continuousAt_fderiv (by simp)).comp_of_eq (by fun_prop) (by simp)
    exact (continuous_tripleProduct continuous_fst (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)).continuousAt.comp
        (f := fun r : ℝ => (fderiv ℝ T (0, (r : ℂ)) (1, 0), fderiv ℝ T (0, (r : ℂ)) (0, 1),
          fderiv ℝ T (0, (r : ℂ)) (0, Complex.I)))
        ((hf.clm_apply continuousAt_const).prodMk ((hf.clm_apply continuousAt_const).prodMk
          (hf.clm_apply continuousAt_const)))
  have hle := ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hpos
  simp only [Complex.ofReal_zero] at hle
  exact hle.lt_of_ne' hne

/-- The new cores of the second gluing as a link in the space of the first. -/
def coresLink (g : L.IsSurgeryGluing o τ ψ σ) (g' : L'.IsSurgeryGluing o τ' ψ' σ')
    (hd : ∀ i t, σ' i (t, 0) ∈ exteriorDomain ψ σ) : Link where
  numComponents := L'.numComponents
  curve i t := g.coreMap g' i (t, 0)
  smooth i := contDiff_iff_contDiffAt.2 fun t => by
    show ContDiffAt ℝ ∞ (g.coreMap g' i ∘ fun t : ℝ => (t, (0 : ℂ))) t
    exact (g.contDiffAt_coreMap g' (p := (t, 0)) (hd i _)).1.comp t
      (contDiff_id.prodMk contDiff_const).contDiffAt
  periodic i t := by
    show g.exteriorCoord (σ' i (-tubeSign (τ' i) * (t + 1), 0)) =
      g.exteriorCoord (σ' i (-tubeSign (τ' i) * t, 0))
    rcases (g'.tubes.tubeSign_mul_tripleProduct_pos i (0, 0)).1 with h | h
    · rw [h, show -(1 : ℝ) * t = -1 * (t + 1) + 1 by ring, g'.solid_periodic]
    · rw [h, show - -(1 : ℝ) * (t + 1) = - -1 * t + 1 by ring, g'.solid_periodic]
  deriv_ne_zero i t := by
    have hc := g.contDiffAt_coreMap g' (p := (t, 0)) (hd i (-tubeSign (τ' i) * t))
    have h := (hc.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
    rw [show (fun t => g.coreMap g' i (t, 0)) =
      g.coreMap g' i ∘ fun y => (id y, (0 : ℂ)) from rfl, h.deriv]
    intro e
    have := congrArg Prod.fst (hc.2.1 (e.trans (map_zero _).symm))
    simp at this
  eq_imp i j s t e := by
    have hi := g.exteriorCoord_spec (hd i (-tubeSign (τ' i) * s))
    have hj := g.exteriorCoord_spec (hd j (-tubeSign (τ' j) * t))
    obtain ⟨rfl, k, hk⟩ := g'.core_eq_imp i j _ _
      (hi.2.1.symm.trans ((congrArg (fun x => ψ (toSphereThree x)) e).trans hj.2.1))
    refine ⟨rfl, ?_⟩
    rcases (g'.tubes.tubeSign_mul_tripleProduct_pos i (0, 0)).1 with h | h <;>
      simp only [h] at hk
    · exact ⟨-k, by push_cast; linarith⟩
    · exact ⟨k, by linarith⟩

/-- Thin tubes round the cores of the second gluing avoiding a closed set missed by the cores. -/
theorem exists_coresTube (g : L.IsSurgeryGluing o τ ψ σ) (g' : L'.IsSurgeryGluing o τ' ψ' σ')
    (hd : ∀ i t, σ' i (t, 0) ∈ exteriorDomain ψ σ) {A : Set M} (hA : IsClosed A)
    (hAd : ∀ i t, σ' i (t, 0) ∉ A) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (∀ i t (z : ℂ), ‖z‖ ≤ δ → σ' i (t, z) ∈ exteriorDomain ψ σ ∧ σ' i (t, z) ∉ A) ∧
      (g.coresLink g' hd).IsOpenTubeFamily fun i p => g.coreMap g' i (p.1, squeeze δ p.2) := by
  have hS := g'.isSurgeryExchange.target_tubes
  have hev : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t ∈ Icc (0 : ℝ) 1,
      σ' i (t, z) ∈ exteriorDomain ψ σ ∧ σ' i (t, z) ∉ A := fun i => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hm : ContinuousAt (fun q : ℂ × ℝ => σ' i (q.2, q.1)) ((0 : ℂ), t) :=
      (g'.solid_localDiffeomorph i _).contMDiffAt.continuousAt.comp'
        (by fun_prop : ContinuousAt (fun q : ℂ × ℝ => (q.2, q.1)) ((0 : ℂ), t))
    exact hm.eventually_mem ((g.isOpen_exteriorDomain.inter hA.isOpen_compl).mem_nhds
      ⟨hd i t, hAd i t⟩)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hev)
  refine ⟨min (δ₀ / 2) (1 / 2), lt_min (half_pos hδ₀) one_half_pos,
    (min_le_right _ _).trans_lt one_half_lt_one, ?_⟩
  set δ := min (δ₀ / 2) (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hδ₀) one_half_pos
  have hin : ∀ i t (z : ℂ), ‖z‖ ≤ δ → σ' i (t, z) ∈ exteriorDomain ψ σ ∧ σ' i (t, z) ∉ A := by
    intro i t z hz
    rw [hS.congr_apply (i := i) (j := i) (p := (t, z)) (q := (Int.fract t, z))
      ⟨rfl, rfl, -⌊t⌋, by simp only [Int.fract]; push_cast; ring⟩]
    refine hball (by
      rw [dist_zero_right]
      exact (hz.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀)) i _
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  refine ⟨hin, ?_⟩
  have hmem : ∀ i (p : ℝ × ℂ), σ' i (-tubeSign (τ' i) * p.1, squeeze δ p.2) ∈ exteriorDomain ψ σ :=
    fun i p => (hin i _ _ (norm_squeeze_lt hδ p.2).le).1
  have hsq : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, squeeze δ p.2) :=
    contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)
  exact
    { smooth := fun i => contDiff_iff_contDiffAt.2 fun p => by
        show ContDiffAt ℝ ∞ (g.coreMap g' i ∘ fun p : ℝ × ℂ => (p.1, squeeze δ p.2)) p
        exact (g.contDiffAt_coreMap g' (p := (p.1, squeeze δ p.2)) (hmem i p)).1.comp p
          hsq.contDiffAt
      periodic := fun i t z => by
        show g.exteriorCoord (σ' i (-tubeSign (τ' i) * (t + 1), squeeze δ z)) =
          g.exteriorCoord (σ' i (-tubeSign (τ' i) * t, squeeze δ z))
        rcases (g'.tubes.tubeSign_mul_tripleProduct_pos i (0, 0)).1 with h | h
        · rw [h, show -(1 : ℝ) * t = -1 * (t + 1) + 1 by ring]
          exact congrArg g.exteriorCoord (g'.solid_periodic i _ _).symm
        · rw [h, show - -(1 : ℝ) * (t + 1) = - -1 * t + 1 by ring]
          exact congrArg g.exteriorCoord (g'.solid_periodic i _ _)
      deriv_bijective := fun i p => by
        have hc := g.contDiffAt_coreMap g' (p := (p.1, squeeze δ p.2)) (hmem i p)
        have hb := bijective_differential (isLocalDiffeomorphAt_squeeze hδ p) (by simp)
        rw [show differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) p =
          fderiv ℝ (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) p from mfderiv_eq_fderiv] at hb
        rw [show fderiv ℝ (fun q : ℝ × ℂ => g.coreMap g' i (q.1, squeeze δ q.2)) p =
          (fderiv ℝ (g.coreMap g' i) (p.1, squeeze δ p.2)).comp
            (fderiv ℝ (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) p) from
          fderiv_comp p (g := g.coreMap g' i) (hc.1.differentiableAt (by simp))
            (hsq.differentiable (by simp) p)]
        exact hc.2.comp hb
      eq_imp := fun i j p q e => by
        have hi := g.exteriorCoord_spec (hmem i p)
        have hj := g.exteriorCoord_spec (hmem j q)
        obtain ⟨rfl, hz, k, hk⟩ := hS.eq_imp i j _ _
          (hi.2.1.symm.trans ((congrArg (fun x => ψ (toSphereThree x)) e).trans hj.2.1))
        refine ⟨rfl, squeeze_injective hz, ?_⟩
        rcases (g'.tubes.tubeSign_mul_tripleProduct_pos i (0, 0)).1 with h | h <;>
          simp only [h] at hk
        · exact ⟨-k, by push_cast; linarith⟩
        · exact ⟨k, by linarith⟩
      core := fun i t => by simp [coresLink, squeeze_zero] }

end Link.IsSurgeryGluing

end Canon

end
