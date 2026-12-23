/-
Groups acting freely and cocompactly on the upper half-plane by holomorphic maps are surface
groups.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Lemmas.Surface.OrientedSurfaceGroup
import Canon.Lemmas.GarsideBaxter.Fuchsian.Cocompact
import Canon.Lemmas.Teichmuller.Fuchsian
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Topology.Homotopy.Lifting

/-!
# Closed surface groups from actions on the plane

A group that acts on the upper half-plane by holomorphic maps, freely and properly discontinuously,
with a compact set meeting every orbit, is the fundamental group of the orbit space, a closed
surface oriented by the complex structure.  If the group is not commutative the genus of this
surface is at least two.

## Main results

* `SurfaceSubgroups.isSurfaceGroup_of_smul_upperHalfPlane`: the group is a surface group.
* `SurfaceSubgroups.isSurfaceGroup_of_cocompact`: the same for a torsion-free discrete cocompact
  group in `PSL(2, ℝ)`.
* `SurfaceSubgroups.exists_not_commute_of_cocompact`, `SurfaceSubgroups.isSurfaceGroup_of_fuchsian`:
  such a group is never commutative, as its elements would have bounded displacement, so it is a
  surface group without further hypothesis.
* `SurfaceSubgroups.exists_isCompact_smul_mem_of_finiteIndex`: cocompactness passes to subgroups
  of finite index.
-/

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff UpperHalfPlane MatrixGroups

noncomputable section

namespace SurfaceSubgroups

/-- The coordinates `(re, im)` of the complex plane. -/
private def planeCoord : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The upper half of the coordinate plane. -/
private def upperPlane : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨planeCoord.symm ⁻¹' {z : ℂ | 0 < z.im},
    (isOpen_lt continuous_const Complex.continuous_im).preimage planeCoord.symm.continuous⟩

/-- The upper half-plane in real coordinates. -/
private def toUpperPlane : ℍ ≃ₜ upperPlane where
  toFun z := ⟨planeCoord z, by
    show 0 < (planeCoord.symm (planeCoord z)).im
    rw [planeCoord.symm_apply_apply]; exact z.im_pos⟩
  invFun u := ⟨planeCoord.symm u, u.2⟩
  left_inv z := UpperHalfPlane.ext (planeCoord.symm_apply_apply _)
  right_inv u := Subtype.ext (planeCoord.apply_symm_apply _)
  continuous_toFun :=
    Continuous.subtype_mk (planeCoord.continuous.comp UpperHalfPlane.continuous_coe) fun z => by
      show 0 < (planeCoord.symm (planeCoord z)).im
      rw [planeCoord.symm_apply_apply]; exact z.im_pos
  continuous_invFun := (UpperHalfPlane.isEmbedding_coe.continuous_iff).2
    (planeCoord.symm.continuous.comp continuous_subtype_val)

/-- The real differential of a holomorphic map with non-zero derivative has positive
determinant. -/
private theorem det_restrictScalars_pos {c : ℂ} (hc : c ≠ 0) :
    0 < LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ :
      ℂ →ₗ[ℝ] ℂ) := by
  have : ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →ₗ[ℝ] ℂ) =
      ((c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ) := by
    ext; simp [mul_comm]
  rw [this, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  simpa using Complex.normSq_pos.2 hc

/-- The surface group of genus at most one is commutative. -/
private theorem commute_surfaceGroup_of_le_one {g : ℕ} (hg : g ≤ 1) (a b : SurfaceGroup g) :
    Commute a b := by
  have ha : a ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin g ⊕ Fin g → SurfaceGroup g)) :=
    PresentedGroup.closure_range_of _ ▸ Subgroup.mem_top a
  have hb : b ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin g ⊕ Fin g → SurfaceGroup g)) :=
    PresentedGroup.closure_range_of _ ▸ Subgroup.mem_top b
  have hgen : ∀ i j : Fin g ⊕ Fin g,
      Commute (PresentedGroup.of i : SurfaceGroup g) (PresentedGroup.of j) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hg with rfl | rfl
    · exact fun i => i.elim finZeroElim finZeroElim
    · have hr : Commute (PresentedGroup.of (Sum.inl 0) : SurfaceGroup 1)
          (PresentedGroup.of (Sum.inr 0)) := by
        rw [← commutatorElement_eq_one_iff_commute]
        have h : PresentedGroup.mk {SurfaceGroup.relator 1} (SurfaceGroup.relator 1) = 1 :=
          PresentedGroup.one_of_mem (Set.mem_singleton _)
        rw [← h, PresentedGroup.of, PresentedGroup.of, ← map_commutatorElement]
        simp [SurfaceGroup.relator]
      rintro (i | i) (j | j) <;> obtain rfl : i = 0 := Fin.eq_zero i <;>
        obtain rfl : j = 0 := Fin.eq_zero j
      exacts [Commute.refl _, hr, hr.symm, Commute.refl _]
  refine Subgroup.closure_induction₂ (p := fun x y _ _ => Commute x y) ?_
    (fun _ _ => Commute.one_left _) (fun _ _ => Commute.one_right _)
    (fun _ _ _ _ _ _ h h' => h.mul_left h') (fun _ _ _ _ _ _ h h' => h.mul_right h')
    (fun _ _ _ _ h => h.inv_left) (fun _ _ _ _ h => h.inv_right) ha hb
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  exact hgen i j

/-- **Plane groups are surface groups.**  A non-commutative group acting on the upper half-plane
by holomorphic maps, freely, properly discontinuously and with a compact set meeting every
orbit, is a surface group. -/
theorem isSurfaceGroup_of_smul_upperHalfPlane {G : Type} [Group G] [MulAction G ℍ]
    [ContinuousConstSMul G ℍ] [ProperlyDiscontinuousSMul G ℍ] [IsCancelSMul G ℍ]
    (hhol : ∀ g : G, DifferentiableOn ℂ (fun z => ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ))
      UpperHalfPlane.upperHalfPlaneSet)
    {K : Set ℍ} (hK : IsCompact K) (hKG : ∀ z : ℍ, ∃ g : G, g • z ∈ K)
    {a b : G} (hab : ¬ Commute a b) : IsSurfaceGroup G := by
  classical
  -- transport the action to the coordinate half-plane
  let : MulAction G upperPlane :=
    { smul g u := toUpperPlane (g • toUpperPlane.symm u)
      one_smul u := by
        show toUpperPlane ((1 : G) • toUpperPlane.symm u) = u
        simp
      mul_smul g h u := by
        show toUpperPlane ((g * h) • toUpperPlane.symm u) =
          toUpperPlane (g • toUpperPlane.symm (toUpperPlane (h • toUpperPlane.symm u)))
        simp [mul_smul] }
  have hsmul : ∀ (g : G) (u : upperPlane), g • u = toUpperPlane (g • toUpperPlane.symm u) :=
    fun _ _ => rfl
  have : ContinuousConstSMul G upperPlane := ⟨fun g =>
    toUpperPlane.continuous.comp ((continuous_const_smul g).comp toUpperPlane.symm.continuous)⟩
  have : IsCancelSMul G upperPlane := ⟨fun g h u hgh =>
    IsCancelSMul.right_cancel g h (toUpperPlane.symm u) (toUpperPlane.injective hgh)⟩
  have : ProperlyDiscontinuousSMul G upperPlane := ⟨fun {C C'} hC hC' => by
    refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
      (hC.image toUpperPlane.symm.continuous) (hC'.image toUpperPlane.symm.continuous)).subset
      fun g hg => ?_
    obtain ⟨_, ⟨u, hu, rfl⟩, hu'⟩ := hg
    refine ⟨g • toUpperPlane.symm u, ⟨_, mem_image_of_mem _ hu, rfl⟩, _, hu', ?_⟩
    simp [hsmul]⟩
  have : LocallyCompactSpace upperPlane := upperPlane.2.locallyCompactSpace
  -- the action is smooth and preserves the orientation
  let o : Manifold.Orientation (𝓡 2) upperPlane :=
    (Manifold.Orientation.euclidean 2).restrictOpens upperPlane
  let F : G → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun g x =>
    planeCoord ((g • UpperHalfPlane.ofComplex (planeCoord.symm x) : ℍ) : ℂ)
  have hF : ∀ (g : G) (u : upperPlane), ((g • u : upperPlane) : EuclideanSpace ℝ (Fin 2)) =
      F g u := fun g u => by
    simp only [F]
    rw [hsmul, UpperHalfPlane.ofComplex_apply_of_im_pos u.2]
    rfl
  have hreal : ∀ g : G, ContDiffOn ℝ ∞ (F g) upperPlane := fun g => by
    have h := ((hhol g).contDiffOn UpperHalfPlane.isOpen_upperHalfPlaneSet (n := ∞)).restrict_scalars ℝ
    exact planeCoord.contDiff.comp_contDiffOn
      (h.comp planeCoord.symm.contDiff.contDiffOn fun x hx => hx)
  have hval : ∀ g : G,
      ContMDiff (𝓡 2) (𝓡 2) ∞ fun u : upperPlane => ((g • u : upperPlane) : EuclideanSpace ℝ (Fin 2)) :=
    fun g u => by
    simp only [hF g]
    exact ((hreal g).contDiffAt (upperPlane.2.mem_nhds u.2)).contMDiffAt.comp u
      (contMDiff_subtype_val u)
  have hsm : ∀ g : G, ContMDiff (𝓡 2) (𝓡 2) ∞ (g • · : upperPlane → upperPlane) := fun g u =>
    contMDiffAt_iff_target.2 ⟨(continuous_const_smul g).continuousAt,
      ((contMDiffAt_extChartAt (x := ((g • u : upperPlane) : EuclideanSpace ℝ (Fin 2)))).comp u
        (hval g u) :)⟩
  have hor : ∀ g : G, o.Preserves o (g • · : upperPlane → upperPlane) := by
    intro g u
    set w : ℂ := planeCoord.symm u with hw
    have hwpos : 0 < w.im := u.2
    let f : G → ℂ → ℂ := fun k z => ((k • UpperHalfPlane.ofComplex z : ℍ) : ℂ)
    have hd : ∀ (k : G) (z : ℂ), 0 < z.im → DifferentiableAt ℂ (f k) z := fun k z hz =>
      (hhol k).differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
    have hne : deriv (f g) w ≠ 0 := by
      intro h0
      have hcomp : f g⁻¹ ∘ f g =ᶠ[𝓝 w] id := by
        filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hwpos] with z hz
        simp [f, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      have h := ((hd g⁻¹ (f g w) (UpperHalfPlane.im_pos _)).hasDerivAt.comp w
        (hd g w hwpos).hasDerivAt).congr_of_eventuallyEq hcomp.symm
      rw [h0, mul_zero] at h
      exact zero_ne_one (h.unique (hasDerivAt_id w))
    have hfd : HasFDerivAt (F g)
        ((planeCoord : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          (((ContinuousLinearMap.toSpanSingleton ℂ (deriv (f g) w)).restrictScalars ℝ).comp
            (planeCoord.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) (u : EuclideanSpace ℝ (Fin 2)) := by
      refine planeCoord.hasFDerivAt.comp _ (HasFDerivAt.comp (g := f g) _ ?_
        planeCoord.symm.hasFDerivAt)
      rw [← hw]
      exact (hd g w hwpos).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos
      (D := (planeCoord : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          (((ContinuousLinearMap.toSpanSingleton ℂ (deriv (f g) w)).restrictScalars ℝ).comp
            (planeCoord.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) (show o.toFun u = (Manifold.Orientation.euclidean 2).toFun (u : EuclideanSpace ℝ (Fin 2))
        from rfl) rfl ?_ ?_
    · have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) (g • · : upperPlane → upperPlane) u :=
        (hsm g u).mdifferentiableAt (by simp)
      have h2 := mfderiv_comp u
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) h1
      rw [Manifold.mfderiv_opens_subtype_val] at h2
      refine Eq.trans ?_ (h2.symm.trans ?_)
      · rfl
      have h3 : (Subtype.val ∘ (g • · : upperPlane → upperPlane)) = F g ∘ Subtype.val :=
        funext (hF g)
      rw [h3]
      refine (mfderiv_comp u hfd.differentiableAt.mdifferentiableAt
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)).trans ?_
      rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv, hfd.fderiv]
      rfl
    · have := det_restrictScalars_pos hne
      rwa [← LinearMap.det_conj _ planeCoord.toLinearEquiv] at this
  -- the orbit space is a closed oriented surface
  let Q := MulAction.orbitRel.Quotient G upperPlane
  let π : upperPlane → Q := Quotient.mk (MulAction.orbitRel G upperPlane)
  have : IsManifold (𝓡 2) ∞ Q := MulAction.isManifold_orbitRelQuotient hsm
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π := MulAction.isLocalDiffeomorph_quotientMk hsm
  have hcov : IsQuotientCoveringMap π G :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have : CompactSpace Q := by
    refine ⟨?_⟩
    have h : π '' (toUpperPlane '' K) = univ := eq_univ_of_forall fun q => by
      obtain ⟨u, rfl⟩ := hcov.surjective q
      obtain ⟨g, hg⟩ := hKG (toUpperPlane.symm u)
      exact ⟨g • u, ⟨_, hg, rfl⟩, hcov.map_smul g⟩
    exact h ▸ (hK.image toUpperPlane.continuous).image hcov.continuous
  obtain ⟨oQ, -, -⟩ := Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph
    (by simp) o hloc hcov.surjective fun x y h => by
      obtain ⟨g, hg⟩ := hcov.apply_eq_iff_mem_orbit.1 h.symm
      exact ⟨(g • ·), hg, .of_forall fun w => hcov.map_smul g,
        (hsm g x).mdifferentiableAt (by simp), hor g x⟩
  -- the orbit space has the group as fundamental group
  have : ContractibleSpace upperPlane := by
    refine Convex.contractibleSpace (E := EuclideanSpace ℝ (Fin 2))
      ((convex_halfSpace_im_gt 0).linear_preimage planeCoord.symm.toLinearEquiv.toLinearMap) ?_
    exact ⟨_, (toUpperPlane UpperHalfPlane.I).2⟩
  let u₀ : upperPlane := toUpperPlane UpperHalfPlane.I
  let e₁ : FundamentalGroup Q (π u₀) ≃* Gᵐᵒᵖ := hcov.fundamentalGroupEquiv ⟨u₀, rfl⟩
  obtain ⟨γ, -, ⟨e₂⟩⟩ := Surface.exists_fundamentalGroup_mulOpposite_mulEquiv oQ (π u₀)
  let e : G ≃* SurfaceGroup γ :=
    ((MulEquiv.opOp G).trans (MulEquiv.op e₁.symm)).trans e₂
  refine ⟨γ, ?_, ⟨e⟩⟩
  by_contra hγ
  refine hab ?_
  exact e.injective (by simpa using (commute_surfaceGroup_of_le_one (by omega) (e a) (e b)).eq)

/-- **Cocompact Fuchsian groups are surface groups.**  A group that is not commutative, has no
non-trivial element of finite order and embeds discretely in `PSL(2, ℝ)` so that a compact set of
the upper half-plane meets every orbit is a surface group. -/
theorem isSurfaceGroup_of_cocompact {G : Type} [Group G] (ρ : G →* PSL(2, ℝ))
    (hρ : Function.Injective ρ) (hd : DiscreteTopology ρ.range)
    (htf : ∀ g : G, IsOfFinOrder g → g = 1) {K : Set ℍ} (hK : IsCompact K)
    (hKG : ∀ z : ℍ, ∃ (g : G) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ g ∧ M • z ∈ K)
    {a b : G} (hab : ¬ Commute a b) : IsSurfaceGroup G := by
  let Γ := ρ.range.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))
  have : DiscreteTopology Γ := GarsideBaxter.Fuchsian.discreteTopology_comap_mk ρ.range
  let : MulAction G ℍ := MulAction.compHom ℍ (Matrix.ProjectiveSpecialLinearGroup.toPGL.comp ρ)
  have hsmul : ∀ (g : G) (M : SL(2, ℝ)) (w : ℍ), (M : PSL(2, ℝ)) = ρ g → g • w = M • w := by
    intro g M w hM
    show Matrix.ProjectiveSpecialLinearGroup.toPGL (ρ g) • w = _
    rw [← hM]
    exact UpperHalfPlane.pglMk_smul _ w
  have hlift : ∀ g : G, ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) = ρ g := fun g =>
    QuotientGroup.mk_surjective (ρ g)
  choose L hL using hlift
  have : ContinuousConstSMul G ℍ := ⟨fun g => by
    simpa only [hsmul g (L g) _ (hL g)] using continuous_const_smul (L g)⟩
  have : ProperlyDiscontinuousSMul G ℍ := ⟨fun {C C'} hC hC' => by
    let l : G → Γ := fun g => ⟨L g, g, (hL g).symm⟩
    refine Finite.of_finite_image (f := l)
      ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hC hC').subset ?_)
      fun a _ b _ hab => hρ ((hL a).symm.trans
        ((congrArg (fun m : Γ => (m.1 : PSL(2, ℝ))) hab).trans (hL b)))
    rintro _ ⟨g, ⟨w, ⟨u, hu, rfl⟩, hw⟩, rfl⟩
    exact ⟨g • u, ⟨u, hu, (hsmul g (L g) u (hL g)).symm⟩, hw⟩⟩
  have : IsCancelSMul G ℍ := isCancelSMul_iff_eq_one_of_smul_eq.2 fun g w hgw => by
    obtain ⟨n, hn, hpow⟩ := Teichmuller.exists_pow_eq_one_of_fix Γ (L g) ⟨g, (hL g).symm⟩ w
      ((hsmul g (L g) w (hL g)).symm.trans hgw)
    refine htf g (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, hρ ?_⟩)
    rw [map_pow, ← hL, map_one, ← QuotientGroup.mk_pow, hpow, QuotientGroup.mk_one]
  refine isSurfaceGroup_of_smul_upperHalfPlane (fun g => ?_) hK (fun z => ?_) hab
  · intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    simp only [hsmul g (L g) _ (hL g)]
    exact ((⟨z, hz⟩ : ℍ).analyticAt_smul
      (g := Matrix.SpecialLinearGroup.toGL (L g)) (by simp)).differentiableAt
  · obtain ⟨g, M, hM, hz⟩ := hKG z
    exact ⟨g, (hsmul g M z hM).symm ▸ hz⟩

/-- A compact set meeting all orbits of a group of continuous maps gives one for each subgroup of
finite index. -/
theorem exists_isCompact_smul_mem_of_finiteIndex {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (H : Subgroup G) [H.FiniteIndex] {K : Set X}
    (hK : IsCompact K) (hKG : ∀ x : X, ∃ g : G, g • x ∈ K) :
    ∃ L : Set X, IsCompact L ∧ ∀ x : X, ∃ h ∈ H, h • x ∈ L := by
  refine ⟨⋃ q : G ⧸ H, (q.out⁻¹ • ·) '' K,
    isCompact_iUnion fun q => hK.image (continuous_const_smul q.out⁻¹), fun x => ?_⟩
  obtain ⟨g, hg⟩ := hKG x
  let q : G ⧸ H := (g : G)
  obtain ⟨h, hq⟩ := QuotientGroup.mk_out_eq_mul H g
  refine ⟨(h : G)⁻¹, inv_mem h.2, mem_iUnion.2 ⟨q, g • x, hg, ?_⟩⟩
  simp [q, hq, mul_smul]

/-- An isometry of the half-plane of bounded displacement is the identity. -/
theorem eq_one_or_neg_one_of_dist_smul_le (M : SL(2, ℝ)) {C : ℝ}
    (hC : ∀ z : ℍ, dist z (M • z) ≤ C) : (M : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∨
      (M : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  set a := M 0 0 with ha
  set b := M 0 1 with hb
  set c := M 1 0 with hc
  set d := M 1 1 with hd
  have hdet : a * d - b * c = 1 := by
    rw [ha, hb, hc, hd, ← Matrix.det_fin_two]; exact M.2
  -- the boundary polynomial vanishes on the real axis
  have hpoly : ∀ x : ℝ, c * x ^ 2 + (d - a) * x - b = 0 := by
    intro x
    have hlim : Filter.Tendsto (fun y : ℝ => (c * (x ^ 2 - y ^ 2) + (d - a) * x - b) ^ 2)
        (𝓝[>] 0) (𝓝 ((c * x ^ 2 + (d - a) * x - b) ^ 2)) := by
      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : Continuous fun y : ℝ => (c * (x ^ 2 - y ^ 2) + (d - a) * x - b) ^ 2 := by fun_prop
      simpa using this.tendsto 0
    have hbd : Filter.Tendsto (fun y : ℝ => 2 * (Real.cosh C - 1) * y ^ 2) (𝓝[>] 0) (𝓝 0) := by
      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : Continuous fun y : ℝ => 2 * (Real.cosh C - 1) * y ^ 2 := by fun_prop
      simpa using this.tendsto 0
    refine sq_eq_zero_iff.1 (le_antisymm (le_of_tendsto_of_tendsto hlim hbd ?_) (sq_nonneg _))
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    let z : ℍ := ⟨⟨x, y⟩, hy⟩
    have hcosh : Real.cosh (dist z (M • z)) ≤ Real.cosh C :=
      Real.cosh_le_cosh.2 (by rw [abs_of_nonneg dist_nonneg]
                              exact (hC z).trans (le_abs_self C))
    rw [UpperHalfPlane.cosh_dist] at hcosh
    have hden : (c : ℂ) * z + d ≠ 0 := UpperHalfPlane.denom_ne_zero
      (Matrix.SpecialLinearGroup.toGL M) z
    have hcoe : ((M • z : ℍ) : ℂ) = ((a : ℂ) * z + b) / ((c : ℂ) * z + d) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [ha, hb, hc, hd]
    have him : (M • z).im = y / Complex.normSq ((c : ℂ) * z + d) := by
      show ((M : GL (Fin 2) ℝ) • z).im = _
      rw [UpperHalfPlane.im_smul_eq_div_normSq]
      simp [UpperHalfPlane.denom, z, hc, hd]
    have hdist : dist (z : ℂ) ((M • z : ℍ) : ℂ) ^ 2 / (2 * z.im * (M • z).im) =
        Complex.normSq ((c : ℂ) * z ^ 2 + ((d : ℂ) - a) * z - b) / (2 * y ^ 2) := by
      have hn : Complex.normSq ((c : ℂ) * z + d) ≠ 0 := (Complex.normSq_pos.2 hden).ne'
      have e : (z : ℂ) - ((a : ℂ) * z + b) / ((c : ℂ) * z + d) =
          ((c : ℂ) * z ^ 2 + ((d : ℂ) - a) * z - b) / ((c : ℂ) * z + d) := by
        rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]; ring
      rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, hcoe, him, e, map_div₀,
        show z.im = y from rfl]
      field_simp
    rw [hdist] at hcosh
    have hle : Complex.normSq ((c : ℂ) * z ^ 2 + ((d : ℂ) - a) * z - b) ≤
        2 * (Real.cosh C - 1) * y ^ 2 := by
      have h := (div_le_iff₀ (by positivity : 0 < 2 * y ^ 2)).1 (le_sub_iff_add_le'.2 hcosh)
      linarith
    refine le_trans ?_ hle
    have hre : ((c : ℂ) * z ^ 2 + ((d : ℂ) - a) * z - b).re =
        c * (x ^ 2 - y ^ 2) + (d - a) * x - b := by
      simp [z, sq]
    rw [← hre, Complex.normSq_apply, sq]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  have hb0 : b = 0 := by linarith [hpoly 0]
  have hc0 : c = 0 := by linarith [hpoly 1, hpoly (-1)]
  have hda : d = a := by linarith [hpoly 1]
  rcases sq_eq_one_iff.1 (show a ^ 2 = 1 by rw [hb0, hda] at hdet; linarith [sq a]) with h1 | h1
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [← ha, ← hb, ← hc, ← hd, hb0, hc0, hda, h1]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [← ha, ← hb, ← hc, ← hd, hb0, hc0, hda, h1]

/-- A cocompact group of the half-plane is not commutative: otherwise every element would have
bounded displacement. -/
theorem exists_not_commute_of_cocompact {G : Type*} [Group G] (ρ : G →* PSL(2, ℝ))
    (hρ : Function.Injective ρ) {K : Set ℍ} (hK : IsCompact K)
    (hKG : ∀ z : ℍ, ∃ (g : G) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ g ∧ M • z ∈ K) :
    ∃ a b : G, ¬ Commute a b := by
  by_contra! h
  have hact : ∀ (M N : SL(2, ℝ)), (M : PSL(2, ℝ)) = N → ∀ z : ℍ, M • z = N • z := fun M N he z => by
    show (M : GL (Fin 2) ℝ) • z = (N : GL (Fin 2) ℝ) • z
    rw [← UpperHalfPlane.pglMk_smul, ← UpperHalfPlane.pglMk_smul]
    exact congrArg (fun q => Matrix.ProjectiveSpecialLinearGroup.toPGL q • z) he
  have hall : ∀ a : G, a = 1 := by
    intro a
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ a)
    obtain ⟨C, hC⟩ := (hK.bddAbove_image
      ((continuous_id.dist (continuous_const_smul A)).continuousOn))
    have hbd : ∀ z : ℍ, dist z (A • z) ≤ C := by
      intro z
      obtain ⟨g, M, hM, hz⟩ := hKG z
      have hcomm : M • (A • z) = A • (M • z) := by
        rw [← mul_smul, ← mul_smul]
        refine hact _ _ ?_ z
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hM, hA, ← map_mul, ← map_mul, (h g a).eq]
      have h' : dist (M • z) (A • (M • z)) ≤ C := hC ⟨M • z, hz, rfl⟩
      rwa [← hcomm, dist_smul] at h'
    refine hρ ?_
    rw [map_one, ← hA, QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
    rcases eq_one_or_neg_one_of_dist_smul_le A hbd with hA' | hA'
    · exact ⟨1, by simp, by rw [hA']; simp [Matrix.scalar_apply]⟩
    · refine ⟨-1, by simp, ?_⟩
      rw [hA']; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  -- a trivial group has no compact set meeting all orbits
  have huniv : K = univ := eq_univ_of_forall fun z => by
    obtain ⟨g, M, hM, hz⟩ := hKG z
    rwa [hact M 1 (by rw [hM, hall g, map_one, QuotientGroup.mk_one]) z, one_smul] at hz
  obtain ⟨C, hC⟩ := hK.bddAbove_image UpperHalfPlane.continuous_im.continuousOn
  have := hC ⟨⟨⟨0, max C 0 + 1⟩, by positivity⟩, huniv ▸ mem_univ _, rfl⟩
  simp at this
  linarith [le_max_left C 0]

/-- **Cocompact Fuchsian groups are surface groups.**  A group without non-trivial elements of
finite order that embeds discretely and cocompactly in `PSL(2, ℝ)` is a surface group. -/
theorem isSurfaceGroup_of_fuchsian {G : Type} [Group G] (ρ : G →* PSL(2, ℝ))
    (hρ : Function.Injective ρ) (hd : DiscreteTopology ρ.range)
    (htf : ∀ g : G, IsOfFinOrder g → g = 1) {K : Set ℍ} (hK : IsCompact K)
    (hKG : ∀ z : ℍ, ∃ (g : G) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ g ∧ M • z ∈ K) :
    IsSurfaceGroup G :=
  let ⟨_, _, hab⟩ := exists_not_commute_of_cocompact ρ hρ hK hKG
  isSurfaceGroup_of_cocompact ρ hρ hd htf hK hKG hab

end SurfaceSubgroups
