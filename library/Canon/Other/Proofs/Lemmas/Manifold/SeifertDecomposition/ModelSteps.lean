import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ChainTubes
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.DiscChart
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ExteriorOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlamDunk

/-!
# The solid tori of the model as smooth tubes

With the discs squeezed into the disc of radius two, the maps that place a chain or a handle in
the solid torus of a block, and that solid torus in space, are injective local diffeomorphisms of
the open solid torus. The solid torus of a block and the tubes of a chain in it are positively
oriented.

## Main definitions

* `Canon.squeezeTorus`: the squeeze of the discs.

## Main results

* `Canon.IsBlockPlacing.isOrientedTube_blockTube`, `Canon.isOrientedTube_comp_chainTube`;
* `Canon.chainTube_squeezeTorus_eq`;
* `Canon.SeifertHandle.isLocalDiffeomorph_handleTube_squeezeTorus`.
-/

noncomputable section

open Set Metric Complex Function Topology
open scoped ComplexConjugate Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

/-- The squeeze of the discs into the disc of radius two, fixing the unit discs. -/
def squeezeTorus (q : Circle × ℂ) : Circle × ℂ := (q.1, discSqueeze 2 q.2)

theorem norm_squeezeTorus_snd_lt (q : Circle × ℂ) : ‖(squeezeTorus q).2‖ < 2 :=
  norm_discSqueeze_lt two_pos _

theorem squeezeTorus_of_le {q : Circle × ℂ} (h : ‖q.2‖ ≤ 1) : squeezeTorus q = q :=
  Prod.ext rfl (discSqueeze_eq_self two_pos (by simpa using h))

theorem injective_squeezeTorus : Injective squeezeTorus := fun _ _ e =>
  Prod.ext (congrArg Prod.fst e :) (injective_discSqueeze two_pos (congrArg Prod.snd e :))

theorem isLocalDiffeomorph_squeezeTorus :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ squeezeTorus := fun p =>
  SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _)
    (isLocalDiffeomorph_discSqueeze two_pos p.2)

/-- The affine change `w ↦ a + b w` of the plane. -/
private def planeAffine (a b : ℂ) (hb : b ≠ 0) : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun w := a + b * w
  invFun w := b⁻¹ * (w - a)
  left_inv w := by simp [hb]
  right_inv w := by simp [hb]
  contMDiff_toFun := (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  contMDiff_invFun := (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff

private theorem planeAffine_apply (a b : ℂ) (hb : b ≠ 0) (w : ℂ) :
    planeAffine a b hb w = a + b * w := rfl

private theorem squeezeTorus_eventuallyEq :
    ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
      squeezeTorus (solidTorusCoord v) = solidTorusCoord v := by
  filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) one_pos] with v hv
  refine squeezeTorus_of_le ?_
  have h : ‖(⟨v 1, v 2⟩ : ℂ)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0)]
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h).trans (mem_closedBall_zero_iff.1 hv)

/-- An injective local diffeomorphism of the open solid torus whose coordinate map preserves
orientations at the origin is an oriented tube. -/
private theorem isOrientedTube_of_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {τ : Circle × ℂ → M}
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
    (h0 : PreservesOrientationAt (standardOrientation 3) o (τ ∘ solidTorusCoord) 0) :
    IsOrientedTube o (coreCircle τ) τ := by
  have h : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (τ ∘ solidTorusCoord) := fun v =>
    (TubeGluing.isLocalDiffeomorph_solidTorusCoord v).comp _ _ (hl _)
  exact .of_preservesOrientationAt
    (IsLocalHomeomorph.isOpenEmbedding_of_injective hl.isLocalHomeomorph hi) hl rfl fun v =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => ((h y).contMDiffAt).of_le (by simp))
      (fun y _ => bijective_differential (h y) (by simp)) (mem_univ 0) h0 (mem_univ v)

/-! ### The solid torus of a block -/

/-- The chart of the exterior is a local diffeomorphism on its domain. -/
theorem isLocalDiffeomorphAt_exteriorChart {p : Circle × ℂ} (hp : p ∈ chartDomain) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ exteriorChart p := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, Circle.exp t = p.1 := ⟨_, Circle.exp_arg p.1⟩
  have hv : solidTorusCoord !₂[t, p.2.re, p.2.im] = p :=
    Prod.ext (by simpa [solidTorusCoord] using ht) (by apply Complex.ext <;> simp [solidTorusCoord])
  exact hv ▸ (TubeGluing.isLocalDiffeomorph_solidTorusCoord _).of_comp_right
    (isLocalDiffeomorphAt_exteriorChart_coord 
      (show solidTorusCoord _ ∈ chartDomain from hv.symm ▸ hp))

namespace IsBlockPlacing

variable {ι : Type*} {y : ι → ℂ} {ρ : ℝ}

theorem squeezeTorus_mem_chartDomain (hy : IsBlockPlacing y ρ) (i : ι) (q : Circle × ℂ) :
    (q.1, y i + ρ * (squeezeTorus q).2) ∈ chartDomain :=
  hy.mem_chartDomain i _ (norm_squeezeTorus_snd_lt q).le

/-- In the sphere the first coordinate of a point of a block is the point of the disc. -/
theorem firstCoord_blockTube (hy : IsBlockPlacing y ρ) (i : ι) {q : Circle × ℂ}
    (hq : ‖q.2‖ ≤ 2) :
    SphereThree.firstCoord (toSphereThree (blockTube (y i) ρ q)) = y i + ρ * q.2 :=
  firstCoord_exteriorChart (hy.mem_chartDomain i q.1 hq)

theorem mem_closedBall (hy : IsBlockPlacing y ρ) (i : ι) {x : ℂ} (hx : ‖x‖ ≤ 2) :
    y i + ρ * x ∈ closedBall (y i) (2 * ρ) := by
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hy.pos.le, mul_comm]
  exact mul_le_mul_of_nonneg_right hx hy.pos.le

/-- The solid tori of different blocks are disjoint, and each is embedded. -/
theorem eq_of_blockTube_eq (hy : IsBlockPlacing y ρ) {i j : ι} {p q : Circle × ℂ}
    (hp : ‖p.2‖ ≤ 2) (hq : ‖q.2‖ ≤ 2) (e : blockTube (y i) ρ p = blockTube (y j) ρ q) :
    i = j ∧ p = q := by
  have h := injOn_exteriorChart (hy.mem_chartDomain i p.1 hp) (hy.mem_chartDomain j q.1 hq) e
  simp only [Prod.mk.injEq] at h
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (hy.disjoint hij) (hy.mem_closedBall i hp) (h.2 ▸ hy.mem_closedBall j hq)
  exact ⟨rfl, Prod.ext h.1 (mul_left_cancel₀ (ofReal_ne_zero.2 hy.pos.ne') (add_left_cancel h.2))⟩

theorem injective_blockTube_squeezeTorus (hy : IsBlockPlacing y ρ) (i : ι) :
    Injective (blockTube (y i) ρ ∘ squeezeTorus) := fun _ _ e =>
  injective_squeezeTorus (hy.eq_of_blockTube_eq (norm_squeezeTorus_snd_lt _).le
    (norm_squeezeTorus_snd_lt _).le e).2

theorem isLocalDiffeomorph_blockTube_squeezeTorus (hy : IsBlockPlacing y ρ) (i : ι) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (blockTube (y i) ρ ∘ squeezeTorus) := fun p =>
  ((isLocalDiffeomorph_squeezeTorus p).comp _ _
    (SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _)
      ((planeAffine (y i) ρ (ofReal_ne_zero.2 hy.pos.ne')).isLocalDiffeomorph _))).comp _ _
    (isLocalDiffeomorphAt_exteriorChart (hy.squeezeTorus_mem_chartDomain i p))

/-- In the sphere the solid torus of a block is a positively oriented tube. -/
theorem isOrientedTube_blockTube (hy : IsBlockPlacing y ρ) (i : ι) :
    IsOrientedTube (ManifoldOrientation.sphere 3)
      (coreCircle (toSphereThree ∘ blockTube (y i) ρ ∘ squeezeTorus))
      (toSphereThree ∘ blockTube (y i) ρ ∘ squeezeTorus) := by
  refine isOrientedTube_of_zero (fun p =>
    (hy.isLocalDiffeomorph_blockTube_squeezeTorus i p).comp _ _
    (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _))
    (toSphereThree_injective.comp (hy.injective_blockTube_squeezeTorus i)) ?_
  let A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    !₂[0, (y i).re, (y i).im] + BorromeanTubes.diagonal ρ v
  have hA : ∀ v, solidTorusCoord (A v) =
      ((solidTorusCoord v).1, y i + ρ * (solidTorusCoord v).2) := fun v => by
    refine Prod.ext ?_ ?_
    · simp [A, solidTorusCoord, BorromeanTubes.diagonal]
    · apply Complex.ext <;> simp [A, solidTorusCoord, BorromeanTubes.diagonal]
  have he : (toSphereThree ∘ blockTube (y i) ρ ∘ squeezeTorus) ∘ solidTorusCoord =ᶠ[𝓝 0]
      (toSphereThree ∘ exteriorChart ∘ solidTorusCoord) ∘ A := by
    filter_upwards [squeezeTorus_eventuallyEq] with v hv
    simp only [comp_apply, hv, hA, blockTube]
  have hd : HasFDerivAt A (BorromeanTubes.diagonal ρ) 0 :=
    ((BorromeanTubes.diagonal ρ).hasFDerivAt).const_add _
  have hmem : A 0 ∈ chartCoordDomain := by
    show solidTorusCoord (A 0) ∈ chartDomain
    rw [hA]
    exact hy.mem_chartDomain i _ (by simp [solidTorusCoord, show (⟨0, 0⟩ : ℂ) = 0 from rfl])
  have hE := (isLocalDiffeomorphAt_exteriorChart_coord hmem).mdifferentiableAt (by simp)
  have hA' : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) A 0 := by
    unfold PreservesOrientationAt
    rw [show differential (𝓡 3) (𝓡 3) A 0 = BorromeanTubes.diagonal ρ from
      hd.hasMFDerivAt.mfderiv]
    exact (preservesOrientation_self_iff_det_pos _ _).2 (by
      rw [BorromeanTubes.det_diagonal]; exact pow_pos hy.pos 2)
  refine PreservesOrientationAt.congr ?_ he
  exact (((preservesOrientationAt_toSphereThree _).comp
    (preservesOrientationAt_exteriorChart_coord hmem)
    ((contMDiff_toSphereThree _).mdifferentiableAt (by simp)) hE).comp hA'
    (((contMDiff_toSphereThree _).mdifferentiableAt (by simp)).comp _ hE)
    hd.differentiableAt.mdifferentiableAt :)

end IsBlockPlacing

/-! ### Chains -/

theorem injective_meridianTube_squeezeTorus : Injective (meridianTube ∘ squeezeTorus) :=
  fun p q e => injective_squeezeTorus
    (injOn_meridianTube (norm_squeezeTorus_snd_lt p).le (norm_squeezeTorus_snd_lt q).le e)

theorem isLocalDiffeomorph_meridianTube_squeezeTorus :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (meridianTube ∘ squeezeTorus) := fun p => by
  have hc : ∀ w : ℂ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w => 1 / 2 + conj w / 8) w :=
    fun w => ((Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph w).comp _ _
      ((planeAffine (1 / 2) 8⁻¹ (by norm_num)).isLocalDiffeomorph _)).congr_of_eventuallyEq
        (.of_forall fun v => by simp [planeAffine_apply, div_eq_inv_mul])
  exact ((isLocalDiffeomorph_squeezeTorus p).comp _ _
    (SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _) (hc _))).comp
    _ _
    (isLocalDiffeomorphAt_exchangeCircles
      (half_add_conj_mem_offCore (norm_squeezeTorus_snd_lt p).le))

/-- A member of a chain lies in the tube of the meridian circle as the one before in the core. -/
theorem chainTube_succ_squeezeTorus (k : ℕ) :
    chainTube (k + 1) ∘ squeezeTorus =
      (meridianTube ∘ squeezeTorus) ∘ chainTube k ∘ squeezeTorus := by
  funext q
  simp only [chainTube_succ, comp_apply, squeezeTorus_of_le
    (norm_chainTube_snd_lt k (norm_squeezeTorus_snd_lt q).le).le]

theorem injective_chainTube_squeezeTorus : ∀ k : ℕ, Injective (chainTube k ∘ squeezeTorus)
  | 0 => fun p q e => injective_squeezeTorus (Prod.ext (congrArg Prod.fst e :)
      ((div_left_inj' (show (8 : ℂ) ≠ 0 by norm_num)).1 (congrArg Prod.snd e :)))
  | k + 1 => chainTube_succ_squeezeTorus k ▸
      injective_meridianTube_squeezeTorus.comp (injective_chainTube_squeezeTorus k)

theorem isLocalDiffeomorph_chainTube_squeezeTorus : ∀ k : ℕ,
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (chainTube k ∘ squeezeTorus)
  | 0 => fun p => (isLocalDiffeomorph_squeezeTorus p).comp _ _
      (SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _)
        (h := fun w : ℂ => w / 8) (((planeAffine 0 8⁻¹ (by norm_num)).isLocalDiffeomorph _)
          |>.congr_of_eventuallyEq
            (.of_forall fun v => by simp [planeAffine_apply, div_eq_inv_mul])))
  | k + 1 => chainTube_succ_squeezeTorus k ▸ fun p =>
      (isLocalDiffeomorph_chainTube_squeezeTorus k p).comp _ _
        (isLocalDiffeomorph_meridianTube_squeezeTorus _)

/-- The members of a chain are disjoint. -/
theorem chainTube_squeezeTorus_eq : ∀ {j k : ℕ} {p q : Circle × ℂ},
    chainTube j (squeezeTorus p) = chainTube k (squeezeTorus q) → j = k ∧ p = q := by
  have key : ∀ (k : ℕ) (p q : Circle × ℂ),
      chainTube 0 (squeezeTorus p) ≠ chainTube (k + 1) (squeezeTorus q) := fun k p q e => by
    have h0 : ‖(chainTube 0 (squeezeTorus p)).2‖ < 3 / 8 := by
      simp only [chainTube, iterate_zero, id_comp, coreTube, norm_div, Complex.norm_ofNat]
      linarith [norm_squeezeTorus_snd_lt p]
    rw [e, chainTube_succ] at h0
    exact (three_eighths_le_norm_closedMeridianTube ((chainTube k (squeezeTorus q)).1,
      ⟨(chainTube k (squeezeTorus q)).2, mem_closedBall_zero_iff.2
        (norm_chainTube_snd_lt k (norm_squeezeTorus_snd_lt q).le).le⟩)).not_gt h0
  intro j
  induction j with
  | zero =>
    intro k p q e
    cases k with
    | zero => exact ⟨rfl, injective_chainTube_squeezeTorus 0 e⟩
    | succ k => exact (key k p q e).elim
  | succ j ih =>
    intro k p q e
    cases k with
    | zero => exact (key j q p e.symm).elim
    | succ k =>
      have e' := congrFun (chainTube_succ_squeezeTorus j) p
      have e'' := congrFun (chainTube_succ_squeezeTorus k) q
      obtain ⟨rfl, h⟩ := ih (injective_meridianTube_squeezeTorus (e'.symm.trans (e.trans e'')))
      exact ⟨rfl, h⟩

/-- The lift of the meridian step to coordinates. -/
private def meridianLift (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  BorromeanTubes.diagonal (1 / 2) (SlamDunk.exchangeLift (BorromeanTubes.diagonal (1 / 4)
    !₂[v 0, (discSqueeze 2 ⟨v 1, v 2⟩).re, (discSqueeze 2 ⟨v 1, v 2⟩).im]))

private theorem meridianTube_solidTorusCoord (v : EuclideanSpace ℝ (Fin 3)) :
    meridianTube (squeezeTorus (solidTorusCoord v)) = solidTorusCoord (meridianLift v) := by
  set w := discSqueeze 2 (⟨v 1, v 2⟩ : ℂ)
  have hw : ‖w‖ < 2 := norm_discSqueeze_lt two_pos _
  set x := 1 + conj (⟨w.re / 4, w.im / 4⟩ : ℂ) with hx
  have hxw : (1 / 2 : ℂ) + conj w / 8 = ((1 / 2 : ℝ) : ℂ) * x := by
    apply Complex.ext <;> simp [hx] <;> ring
  have hne : x ≠ 0 := fun h => by
    have h4 := norm_half_add_conj_ge hw.le
    rw [hxw, h, mul_zero, norm_zero] at h4
    norm_num at h4
  show exchangeCircles (Circle.exp (v 0), 1 / 2 + conj w / 8) = _
  rw [hxw, exchangeCircles_mul_pos (by norm_num)]
  have hexp : Real.exp (Complex.log x).re = ‖x‖ := by
    rw [Complex.log_re, Real.exp_log (norm_pos_iff.2 hne)]
  have hu : SlamDunk.exchangeLift (BorromeanTubes.diagonal (1 / 4) !₂[v 0, w.re, w.im]) =
      !₂[x.arg, ‖x‖ * Real.cos (v 0), ‖x‖ * Real.sin (v 0)] := by
    have h4 : (1 + conj (⟨(4⁻¹ : ℝ) * w.re, (4⁻¹ : ℝ) * w.im⟩ : ℂ)) = x := by
      rw [hx]; congr 2; apply Complex.ext <;> simp <;> ring
    simp [SlamDunk.exchangeLift, BorromeanTubes.diagonal, h4, hexp, Complex.log_im]
  rw [meridianLift, show discSqueeze 2 (⟨v 1, v 2⟩ : ℂ) = w from rfl, hu]
  refine Prod.ext ?_ ?_
  · simp [exchangeCircles, solidTorusCoord, BorromeanTubes.diagonal]
  · apply Complex.ext <;>
      simp [exchangeCircles, solidTorusCoord, BorromeanTubes.diagonal, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private theorem hasFDerivAt_meridianLift :
    HasFDerivAt meridianLift ((BorromeanTubes.diagonal (1 / 2)).comp
      (SlamDunk.exchangeDeriv.comp (BorromeanTubes.diagonal (1 / 4)))) 0 := by
  refine HasFDerivAt.congr_of_eventuallyEq (f := fun v => BorromeanTubes.diagonal (1 / 2)
    (SlamDunk.exchangeLift (BorromeanTubes.diagonal (1 / 4) v))) ?_ ?_
  · exact (BorromeanTubes.diagonal (1 / 2)).hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 3))
      ((by simpa using SlamDunk.hasFDerivAt_exchangeLift :
        HasFDerivAt SlamDunk.exchangeLift SlamDunk.exchangeDeriv
          (BorromeanTubes.diagonal (1 / 4) 0)).comp 0 (BorromeanTubes.diagonal (1 / 4)).hasFDerivAt)
  · filter_upwards [squeezeTorus_eventuallyEq] with v hv
    rw [meridianLift, show discSqueeze 2 (⟨v 1, v 2⟩ : ℂ) = ⟨v 1, v 2⟩ from congrArg Prod.snd hv]
    congr 3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

/-- A tube composed with a member of a chain is an oriented tube. -/
theorem isOrientedTube_comp_chainTube {K : Set M} {Φ : Circle × ℂ → M}
    (hΦ : IsOrientedTube o K Φ) (k : ℕ) :
    IsOrientedTube o (coreCircle (Φ ∘ chainTube k ∘ squeezeTorus))
      (Φ ∘ chainTube k ∘ squeezeTorus) := by
  induction k generalizing Φ K with
  | zero =>
    refine SlamDunk.isOrientedTube_comp hΦ (isLocalDiffeomorph_chainTube_squeezeTorus 0)
      (injective_chainTube_squeezeTorus 0) (L := fun v =>
        !₂[v 0, (discSqueeze 2 ⟨v 1, v 2⟩).re / 8, (discSqueeze 2 ⟨v 1, v 2⟩).im / 8])
      (L' := BorromeanTubes.diagonal (1 / 8)) (fun v => ?_) ?_ (by
        rw [BorromeanTubes.det_diagonal]; norm_num)
    · refine Prod.ext (by simp [chainTube, coreTube, squeezeTorus, solidTorusCoord]) ?_
      apply Complex.ext <;>
        simp [chainTube, coreTube, squeezeTorus, solidTorusCoord]
    · refine (BorromeanTubes.diagonal (1 / 8)).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [squeezeTorus_eventuallyEq] with v hv
      rw [show discSqueeze 2 (⟨v 1, v 2⟩ : ℂ) = ⟨v 1, v 2⟩ from congrArg Prod.snd hv]
      ext i; fin_cases i <;> simp [BorromeanTubes.diagonal] <;> ring
  | succ k ih =>
    have h := ih (SlamDunk.isOrientedTube_comp hΦ isLocalDiffeomorph_meridianTube_squeezeTorus
      injective_meridianTube_squeezeTorus meridianTube_solidTorusCoord hasFDerivAt_meridianLift (by
        rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
          LinearMap.det_comp, LinearMap.det_comp, BorromeanTubes.det_diagonal,
          BorromeanTubes.det_diagonal, SlamDunk.det_exchangeDeriv]
        norm_num))
    rwa [chainTube_succ_squeezeTorus, ← comp_assoc]

/-! ### Handles -/

namespace SeifertHandle

/-- The first tube of a handle on the cover. -/
private def handleLift (r : ℝ) (q : ℝ × ℂ) : ℝ × ℂ :=
  (3 * Real.pi / 4 * ((1 + r * q.2.re) * Real.sin q.1),
    4⁻¹ * ⟨(1 + r * q.2.re) * Real.cos q.1, r * q.2.im⟩)

private theorem handleTube_cover (r : ℝ) (q : ℝ × ℂ) :
    handleTube r 0 (SolidTorus.cover q) = SolidTorus.cover (handleLift r q) := by
  refine Prod.ext ?_ ?_
  · simp [handleTube, placing_apply, tube, firstTube, SolidTorus.cover, handleLift, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im]
  · apply Complex.ext <;> simp [handleTube, placing_apply, tube, firstTube, SolidTorus.cover,
      handleLift, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

private theorem isLocalDiffeomorphAt_handleLift {r : ℝ} (hr : r ≠ 0) {q : ℝ × ℂ}
    (hq : 0 < 1 + r * q.2.re) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (handleLift r) q := by
  have hs : ContDiff ℝ ∞ (handleLift r) :=
    (contDiff_const.mul ((contDiff_const.add (contDiff_const.mul
      (reCLM.contDiff.comp contDiff_snd))).mul (Real.contDiff_sin.comp contDiff_fst))).prodMk
      (contDiff_const.mul (equivRealProdCLM.symm.contDiff.comp (((contDiff_const.add
        (contDiff_const.mul (reCLM.contDiff.comp contDiff_snd))).mul
          (Real.contDiff_cos.comp contDiff_fst)).prodMk
            (contDiff_const.mul (imCLM.contDiff.comp contDiff_snd)))))
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hs.contMDiff.contMDiffOn
    (mem_univ q) ?_
  have hu : HasFDerivAt (fun p : ℝ × ℂ => 1 + r * p.2.re)
      (r • reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) q :=
    (((reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt (x := q)).const_mul r).const_add 1
  have hv : HasFDerivAt (fun p : ℝ × ℂ => r * p.2.im)
      (r • imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) q :=
    ((imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt (x := q)).const_mul r
  have hz : HasFDerivAt (fun p : ℝ × ℂ => 4⁻¹ *
      (⟨(1 + r * p.2.re) * Real.cos p.1, r * p.2.im⟩ : ℂ)) _ q :=
    ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp q
      ((hu.mul hasFDerivAt_fst.cos).prodMk hv)).const_mul (4⁻¹ : ℂ)
  have hd := (((hu.mul hasFDerivAt_fst.sin).const_mul (3 * Real.pi / 4)).prodMk hz)
  have hinj : Injective (fderiv ℝ (handleLift r) q) := by
    rw [(hd.congr_of_eventuallyEq (f₁ := handleLift r) .rfl).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e := Prod.ext_iff.1 hv
    obtain ⟨h1, h⟩ := e
    have h2 := congrArg Complex.re h
    have h3 := congrArg Complex.im h
    simp [hr] at h1 h2 h3
    have hpi : 3 * Real.pi / 4 ≠ 0 := by positivity
    replace h1 : (1 + r * q.2.re) * (Real.cos q.1 * v.1) + Real.sin q.1 * (r * v.2.re) = 0 :=
      mul_left_cancel₀ hpi (by linear_combination h1)
    replace h2 : (1 + r * q.2.re) * -(Real.sin q.1 * v.1) + Real.cos q.1 * (r * v.2.re) = 0 := by
      linear_combination h2
    have e1 : v.1 = 0 := by
      have : (1 + r * q.2.re) * v.1 * (Real.sin q.1 ^ 2 + Real.cos q.1 ^ 2) = 0 := by
        linear_combination (Real.cos q.1) * h1 - (Real.sin q.1) * h2
      rw [Real.sin_sq_add_cos_sq, mul_one] at this
      exact (mul_eq_zero.1 this).resolve_left hq.ne'
    have e2 : v.2.re = 0 := by
      have : r * v.2.re * (Real.sin q.1 ^ 2 + Real.cos q.1 ^ 2) = 0 := by
        linear_combination (Real.sin q.1) * h1 + (Real.cos q.1) * h2
      rw [Real.sin_sq_add_cos_sq, mul_one] at this
      exact (mul_eq_zero.1 this).resolve_left hr
    exact Prod.ext e1 (Complex.ext e2 h3)
  rw [mfderiv_eq_fderiv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (handleLift r) q).toLinearMap)).1 hinj⟩

/-- The exchange of the ellipses placed in the solid torus. -/
private def placedExchange :
    (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun q := (Circle.exp Real.pi * q.1⁻¹, I * conj q.2)
  invFun q := (Circle.exp Real.pi * q.1⁻¹, I * conj q.2)
  left_inv q := Prod.ext (by simp [mul_inv_rev]) (by simp [← mul_assoc])
  right_inv q := Prod.ext (by simp [mul_inv_rev]) (by simp [← mul_assoc])
  contMDiff_toFun := (contMDiff_const.mul contMDiff_fst.inv).prodMk
    ((contDiff_const.mul Complex.conjCLE.contDiff).contMDiff.comp contMDiff_snd)
  contMDiff_invFun := (contMDiff_const.mul contMDiff_fst.inv).prodMk
    ((contDiff_const.mul Complex.conjCLE.contDiff).contMDiff.comp contMDiff_snd)

private theorem placedExchange_apply (q : Circle × ℂ) :
    placedExchange q = (Circle.exp Real.pi * q.1⁻¹, I * conj q.2) := rfl

private theorem handleTube_one (r : ℝ) :
    handleTube r 1 = placedExchange ∘ handleTube r 0 := by
  funext q
  refine Prod.ext (by simp [handleTube, placing_apply, tube, exchange, placedExchange_apply]) ?_
  apply Complex.ext <;>
    simp [handleTube, placing_apply, tube, exchange, placedExchange_apply]

variable {r : ℝ}

private theorem radius_mul_lt (hr : 0 < r) (hr' : r ≤ 1 / 20) (q : Circle × ℂ) :
    ‖(r : ℂ) * (squeezeTorus q).2‖ < 1 / 10 := by
  rw [norm_radius_mul hr.le]
  nlinarith [norm_squeezeTorus_snd_lt q, norm_nonneg (squeezeTorus q).2]

theorem isLocalDiffeomorph_handleTube_squeezeTorus (hr : 0 < r) (hr' : r ≤ 1 / 20) (a : Fin 2) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (handleTube r a ∘ squeezeTorus) := fun p => by
  have h0 : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (handleTube r 0)
      (squeezeTorus p) := by
    obtain ⟨q, hq⟩ : ∃ q, SolidTorus.cover q = squeezeTorus p :=
      ⟨((squeezeTorus p).1 : ℂ).arg |> fun t => (t, (squeezeTorus p).2),
        Prod.ext (Circle.exp_arg _) rfl⟩
    have hpos : 0 < 1 + r * q.2.re := by
      have h := abs_le.1 (Complex.abs_re_le_norm q.2)
      have h2 : ‖q.2‖ < 2 := by
        rw [show q.2 = (squeezeTorus p).2 from congrArg Prod.snd hq]
        exact norm_squeezeTorus_snd_lt p
      nlinarith
    rw [← hq]
    refine (SolidTorus.isLocalDiffeomorph_cover q).of_comp_right ?_
    rw [show handleTube r 0 ∘ SolidTorus.cover = SolidTorus.cover ∘ handleLift r from
      funext (handleTube_cover r)]
    exact (isLocalDiffeomorphAt_handleLift hr.ne' hpos).comp _ _
      (SolidTorus.isLocalDiffeomorph_cover _)
  refine (isLocalDiffeomorph_squeezeTorus p).comp _ _ ?_
  fin_cases a
  · exact h0
  · exact handleTube_one r ▸ h0.comp _ _ (placedExchange.isLocalDiffeomorph _)

/-- The tubes of a handle are embedded and disjoint. -/
theorem handleTube_squeezeTorus_eq (hr : 0 < r) (hr' : r ≤ 1 / 20) {a b : Fin 2}
    {p q : Circle × ℂ} (e : handleTube r a (squeezeTorus p) = handleTube r b (squeezeTorus q)) :
    a = b ∧ p = q := by
  have e' := placing.injective e
  have hp := radius_mul_lt hr hr' p
  have hq := radius_mul_lt hr hr' q
  have hab : a = b := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact (tube_zero_ne_tube_one hp.le hq.le e').elim
    · exact (tube_zero_ne_tube_one hq.le hp.le e'.symm).elim
    · rfl
  subst hab
  have h := injOn_tube a ⟨mem_univ _, mem_ball_zero_iff.2 (hp.trans (by norm_num))⟩
    ⟨mem_univ _, mem_ball_zero_iff.2 (hq.trans (by norm_num))⟩ e'
  simp only [Prod.mk.injEq] at h
  exact ⟨rfl, injective_squeezeTorus (Prod.ext h.1
    (mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') h.2))⟩

end SeifertHandle

end Canon

end
