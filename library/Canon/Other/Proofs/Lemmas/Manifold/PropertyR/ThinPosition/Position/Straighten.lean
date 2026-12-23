import Canon.Other.Proofs.Lemmas.Manifold.Flow
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Pushing a collared surface off itself, straight in a tube

A collared compact surface in a closed three-manifold that meets the tube about a circle in the
discs over finitely many points of the circle is pushed off itself by a flow which, in a
neighbourhood of the circle, moves the discs along the circle and nothing else.

## Main results

* `Canon.contMDiffOn_velocity`: velocities of a smooth family of curves form a smooth field.
* `Canon.PropertyR.exists_straight_flow`: the flow.
-/

noncomputable section

open Set Function Filter Topology Metric Bundle
open scoped Manifold ContDiff

namespace Canon

section Velocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- The initial velocities of a smooth family of curves, one starting at each point of an open
set, form a smooth field there. -/
theorem contMDiffOn_velocity {Θ : ℝ × M → N} (hΘ : ContMDiff (𝓘(ℝ).prod I) J ∞ Θ) {p : N → M}
    {U : Set N} (hp : ContMDiffOn J I ∞ p U) (hΘp : ∀ x ∈ U, Θ (0, p x) = x) :
    ContMDiffOn J J.tangent ∞
      (fun x => (⟨x, mfderiv 𝓘(ℝ) J (fun t => Θ (t, p x)) 0 (1 : ℝ)⟩ : TangentBundle J N)) U := by
  have hsec : ContMDiff I (𝓘(ℝ).prod I).tangent ∞ fun q : M =>
      (⟨((0 : ℝ), q), ((1 : ℝ), (0 : E))⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M)) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (I' := I) (M := ℝ) (M' := M) (n := ∞)).comp
      ((contMDiff_const (c := (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ))).prodMk
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)))
  refine ((((hΘ.contMDiff_tangentMap (m := ∞) (by simp)).comp hsec).comp_contMDiffOn hp)).congr
    fun x hx => ?_
  refine TotalSpace.ext (hΘp x hx).symm (heq_of_eq ?_)
  have h := ((hΘ.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
    ((hasMFDerivAt_id (I := 𝓘(ℝ)) (0 : ℝ)).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := I) (p x) (0 : ℝ)))).mfderiv
  exact DFunLike.congr_fun h (1 : ℝ)

omit [IsManifold J ∞ N] in
/-- The derivative of a function along a curve. -/
theorem hasDerivAt_mfderiv_curve {f : N → ℝ} {γ : ℝ → N} {t : ℝ}
    (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ) J γ t) :
    HasDerivAt (fun s => f (γ s))
      (mfderiv J 𝓘(ℝ, ℝ) f (γ t) (mfderiv 𝓘(ℝ) J γ t (1 : ℝ)) : ℝ) t := by
  have h := (hf.hasMFDerivAt.comp t hγ.hasMFDerivAt).hasFDerivAt
  let A : ℝ →L[ℝ] ℝ := (mfderiv J 𝓘(ℝ, ℝ) f (γ t)).comp (mfderiv 𝓘(ℝ) J γ t)
  have h' : HasFDerivAt (fun s => f (γ s)) A t := h
  exact h'.hasDerivAt

end Velocity

namespace PropertyR

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Q]
  [IsManifold (𝓡 2) ∞ Q] [CompactSpace Q] [Nonempty Q]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The inverse of an injective local diffeomorphism is smooth on its range. -/
theorem contMDiffOn_invFun_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [Nonempty M] {f : M → N} (hf : IsLocalDiffeomorph I (𝓡 3) ∞ f)
    (hi : Injective f) : ContMDiffOn (𝓡 3) I ∞ (invFun f) (range f) := by
  rintro _ ⟨q, rfl⟩
  refine (((hf q).localInverse_contMDiffAt).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(hf q).localInverse_eventuallyEq_right] with y hy
  exact hi ((invFun_eq (f := f) (b := y) ⟨_, hy⟩).trans hy.symm)

/-- A collared compact surface meeting a tube in the discs over finitely many points of its core
is moved off itself, for small times and with positive speed in the collar, by a flow that in the
tube of radius one moves the discs along the core only. -/
theorem exists_straight_flow {σ : Circle × ℂ → N}
    (hσ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ) (hσi : Injective σ)
    {c : Q × ℝ → N} (hc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c) (hci : Injective c)
    (Z : Finset Circle) (hQ : ∀ z w, σ (z, w) ∈ range (fun y => c (y, 0)) ↔ z ∈ Z) :
    ∃ (φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (ζ : ℝ → Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × N => φ p.1 p.2) ∧ (∀ x, φ 0 x = x) ∧
      (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun p : ℝ × Circle => ζ p.1 p.2) ∧
      (∀ z, ζ 0 z = z) ∧
      (∀ t z w, ‖w‖ ≤ 1 → φ t (σ (z, w)) = σ (ζ t z, w)) ∧
      (∀ y, 0 < deriv (fun t => (invFun c (φ t (c (y, 0)))).2) 0) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        Disjoint (φ t '' range (fun y => c (y, 0))) (range (fun y => c (y, 0))) := by
  classical
  -- the height of the collar
  set S : N → ℝ := fun x => (invFun c x).2
  have hSc : ∀ q, S (c q) = q.2 := fun q => congrArg Prod.snd (leftInverse_invFun hci q)
  have hcR : IsOpen (range c) := hc.isOpen_range
  have hS : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ S (range c) :=
    contMDiff_snd.comp_contMDiffOn (contMDiffOn_invFun_range hc hci)
  have hSd : ∀ x ∈ range c, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) S x := fun x hx =>
    (hS.contMDiffAt (hcR.mem_nhds hx)).mdifferentiableAt (by simp)
  -- the tube, its angle unrolled
  set L : ℝ × ℂ → N := fun q => σ (Circle.exp q.1, q.2)
  have hL : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ L := fun q => by
    have h := ((TQFT.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) q).comp (g := σ) _ _ (hσ _)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  have hLQ : ∀ s, Circle.exp s ∈ Z → ∀ w, ∃ y, c (y, 0) = L (s, w) := fun s hs w => by
    obtain ⟨y, hy⟩ := (hQ (Circle.exp s) w).2 hs
    exact ⟨y, hy⟩
  -- the speed in the collar of the turning of the tube
  set A : ℝ → ℂ → ℝ := fun s w => fderiv ℝ (S ∘ L) (s, w) (1, 0)
  have hSL : ∀ s, Circle.exp s ∈ Z → ∀ w, ContDiffAt ℝ ∞ (S ∘ L) (s, w) := fun s hs w => by
    obtain ⟨y, hy⟩ := hLQ s hs w
    exact ((hS.contMDiffAt (hcR.mem_nhds ⟨(y, 0), hy⟩)).comp (s, w)
      (hL.contMDiff (s, w))).contDiffAt
  have hAd : ∀ s, Circle.exp s ∈ Z → ∀ (w : ℂ) (r : ℝ),
      HasDerivAt (fun t => S (L (s + t * r, w))) (r * A s w) 0 := fun s hs w r => by
    have h1 : HasDerivAt (fun t : ℝ => ((s + t * r, w) : ℝ × ℂ)) (r, (0 : ℂ)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const r).const_add s).prodMk (hasDerivAt_const (0 : ℝ) w)
        |>.congr_deriv (by simp)
    have h2 := ((hSL s hs w).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1
      (by simp)
    refine h2.congr_deriv ?_
    rw [show ((r, 0) : ℝ × ℂ) = r • ((1 : ℝ), (0 : ℂ)) by simp, map_smul, smul_eq_mul]
  have hA0 : ∀ s, Circle.exp s ∈ Z → ∀ w, A s w ≠ 0 := by
    intro s hs w h0
    obtain ⟨y, hy⟩ := hLQ s hs w
    have hflat : ∀ v, fderiv ℝ (S ∘ L) (s, w) (0, v) = 0 := fun v => by
      have h1 : HasDerivAt (fun t : ℝ => ((s, w + t • v) : ℝ × ℂ)) (0, v) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) s).prodMk
          (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w)
      have h2 := ((hSL s hs w).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1
        (by simp)
      have h3 : ((S ∘ L) ∘ fun t : ℝ => ((s, w + t • v) : ℝ × ℂ)) = fun _ => (0 : ℝ) := by
        funext t
        obtain ⟨y', hy'⟩ := hLQ s hs (w + t • v)
        simp only [comp_apply, ← hy', hSc]
      rw [h3] at h2
      exact h2.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hzero : fderiv ℝ (S ∘ L) (s, w) = 0 := by
      ext q <;> simp [A] at h0 ⊢ <;> simp [h0, hflat]
    -- a curve across the surface, read in the tube
    set γ : ℝ → ℝ × ℂ := fun t => (hL (s, w)).localInverse (c (y, t))
    have hγ0 : γ 0 = (s, w) := by
      simp only [γ, hy]
      exact (hL (s, w)).localInverse_left_inv (hL (s, w)).localInverse_mem_target
    have hcy : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t : ℝ => c (y, t) :=
      hc.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have hγd : DifferentiableAt ℝ γ 0 := by
      refine (ContMDiffAt.comp (0 : ℝ) (g := (hL (s, w)).localInverse) (n := ∞) ?_
        hcy.contMDiffAt).contDiffAt.differentiableAt (by simp)
      show ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ _ (c (y, 0))
      rw [hy]
      exact (hL (s, w)).localInverse_contMDiffAt
    have h1 := ((hSL s hs w).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hγd.hasDerivAt hγ0.symm
    rw [hzero] at h1
    have h2 : (fun t : ℝ => t) =ᶠ[𝓝 0] (S ∘ L) ∘ γ := by
      have h := (hL (s, w)).localInverse_eventuallyEq_right
      rw [← hy] at h
      filter_upwards [(hcy.continuous.tendsto 0).eventually h] with t ht
      simp only [comp_apply, id_eq] at ht
      simp only [comp_apply, γ, ht, hSc]
    exact one_ne_zero ((hasDerivAt_id (0 : ℝ)).unique (h1.congr_of_eventuallyEq h2))
  have hAsign : ∀ s, Circle.exp s ∈ Z → ∀ w, 0 < A s 0 * A s w := by
    intro s hs w
    by_contra hneg
    have hAc : Continuous (A s) := continuous_iff_continuousAt.2 fun v => by
      have h := (((hSL s hs v).fderiv_right (m := 0) (by simp)).continuousAt.comp
        (f := fun v' : ℂ => ((s, v') : ℝ × ℂ)) (by fun_prop))
      exact h.clm_apply continuousAt_const
    have h0 : (0 : ℝ) ∈ uIcc (A s 0) (A s w) := by
      rcases mul_nonpos_iff.1 (not_lt.1 hneg) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc.2 (Or.inr ⟨h2, h1⟩)
      · exact mem_uIcc.2 (Or.inl ⟨h1, h2⟩)
    obtain ⟨v, hv⟩ := (isPreconnected_range hAc).ordConnected.uIcc_subset (mem_range_self 0)
      (mem_range_self w) h0
    exact hA0 s hs v hv
  -- one sign for each point of the core
  let P : Circle → Prop := fun z => 0 < A (Complex.arg (z : ℂ)) 0
  have hdisj : Disjoint (↑(Z.filter fun z => ¬ P z) : Set Circle) ↑(Z.filter P) :=
    Finset.disjoint_coe.2 (Finset.disjoint_filter_filter_not Z Z P).symm
  obtain ⟨g₀, hg₁, hg₀, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 1) (n := (⊤ : ℕ∞))
    (Finset.finite_toSet _).isClosed (Finset.finite_toSet _).isClosed hdisj
  let g : Circle → ℝ := fun z => 2 * g₀ z - 1
  have hgc : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g :=
    ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp g₀.contMDiff
  have hgA : ∀ z ∈ Z, ∀ w, 0 < g z * A (Complex.arg (z : ℂ)) w := by
    intro z hz w
    have hs : Circle.exp (Complex.arg (z : ℂ)) ∈ Z := by rwa [Circle.exp_arg]
    have h := hAsign _ hs w
    by_cases hP : P z
    · have : g z = 1 := by
        have := hg₀ (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hz, hP⟩))
        simp only [Pi.one_apply] at this
        simp only [g, this]; norm_num
      rw [this, one_mul]
      exact pos_of_mul_pos_right h (le_of_lt hP)
    · have : g z = -1 := by
        have := hg₁ (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hz, hP⟩))
        simp only [Pi.zero_apply] at this
        simp only [g, this]; norm_num
      rw [this, neg_one_mul]
      exact neg_pos.2 (neg_of_mul_pos_right h (not_lt.1 hP))
  -- the two fields
  let Θ₀ : ℝ × Circle → Circle := fun q => q.2 * Circle.exp (q.1 * g q.2)
  have hΘ₀ : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) ∞ Θ₀ :=
    contMDiff_snd.mul (contMDiff_circleExp.comp
      ((contMDiff_fst : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ Prod.fst).mul
        (hgc.comp contMDiff_snd)))
  have hX := contMDiffOn_univ.1 (contMDiffOn_velocity (U := univ) hΘ₀ contMDiffOn_id
    fun z _ => by simp [Θ₀])
  let Θ₁ : ℝ × (Circle × ℂ) → N := fun q => σ (Θ₀ (q.1, q.2.1), q.2.2)
  have hΘ₁ : ContMDiff (𝓘(ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞ Θ₁ :=
    hσ.contMDiff.comp ((hΘ₀.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd))
  have hA₁ := contMDiffOn_velocity hΘ₁ (contMDiffOn_invFun_range hσ hσi)
    (U := range σ) fun x hx => by
    simp [Θ₁, Θ₀, invFun_eq hx]
  let Θ₂ : ℝ × (Q × ℝ) → N := fun q => c (q.2.1, q.2.2 + q.1)
  have hΘ₂ : ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞ Θ₂ :=
    hc.contMDiff.comp ((contMDiff_fst.comp contMDiff_snd).prodMk
      ((contMDiff_snd.comp contMDiff_snd).add contMDiff_fst))
  have hA₂ := contMDiffOn_velocity hΘ₂ (contMDiffOn_invFun_range hc hci)
    (U := range c) fun x hx => by
    simp [Θ₂, invFun_eq hx]
  -- the cutoffs
  have hcut : ∀ B O B' : Set N, IsCompact B → IsOpen O → IsCompact B' → B ⊆ O → O ⊆ B' →
      ∃ μ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ μ ∧ (∀ x, μ x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ B, μ x = 1) ∧ tsupport μ ⊆ B' := by
    intro B O B' hB hO hB' hBO hOB
    obtain ⟨μ, hμ0, hμ1, hμ⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
      hO.isClosed_compl hB.isClosed (disjoint_compl_left.mono_right hBO)
    refine ⟨μ, μ.contMDiff, hμ, fun x hx => hμ1 hx, closure_minimal (fun x hx => ?_) hB'.isClosed⟩
    by_contra h
    exact hx (hμ0 fun hxO => h (hOB hxO))
  have hσc := hσ.contMDiff.continuous
  have hcc := hc.contMDiff.continuous
  obtain ⟨l, hl, hl01, hl1, hlsupp⟩ := hcut (σ '' (univ ×ˢ closedBall 0 1))
    (σ '' (univ ×ˢ ball 0 2)) (σ '' (univ ×ˢ closedBall 0 2))
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hσc)
    (hσ.isOpenMap _ (isOpen_univ.prod isOpen_ball))
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hσc)
    (image_mono (prod_mono Subset.rfl (closedBall_subset_ball one_lt_two)))
    (image_mono (prod_mono Subset.rfl ball_subset_closedBall))
  obtain ⟨m, hm, hm01, hm1, hmsupp⟩ := hcut (c '' (univ ×ˢ {0}))
    (c '' (univ ×ˢ ball 0 1)) (c '' (univ ×ˢ closedBall 0 1))
    ((isCompact_univ.prod isCompact_singleton).image hcc)
    (hc.isOpenMap _ (isOpen_univ.prod isOpen_ball))
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hcc)
    (image_mono (prod_mono Subset.rfl (singleton_subset_iff.2 (mem_ball_self one_pos))))
    (image_mono (prod_mono Subset.rfl ball_subset_closedBall))
  let vel : (ℝ → N) → EuclideanSpace ℝ (Fin 3) := fun γ => mfderiv 𝓘(ℝ) (𝓡 3) γ 0 (1 : ℝ)
  let A₁ : (x : N) → TangentSpace (𝓡 3) x := fun x => vel fun t => Θ₁ (t, invFun σ x)
  let A₂ : (x : N) → TangentSpace (𝓡 3) x := fun x => vel fun t => Θ₂ (t, invFun c x)
  let k : N → ℝ := fun x => (1 - l x) * m x
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := (contMDiff_const.sub hl).mul hm
  let V : (x : N) → TangentSpace (𝓡 3) x := l • A₁ + k • A₂
  have hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x ↦ (⟨x, V x⟩ : TangentBundle (𝓡 3) N)) :=
    (ContMDiffOn.smul_section_of_tsupport hl.contMDiffOn hσ.isOpen_range
        (hlsupp.trans (image_subset_range _ _)) hA₁).add_section
      (ContMDiffOn.smul_section_of_tsupport hk.contMDiffOn hcR
        ((tsupport_mul_subset_right).trans (hmsupp.trans (image_subset_range _ _))) hA₂)
  obtain ⟨φ, hφ, hφ0, hφadd, hφV⟩ := exists_diffeomorph_flow hV
  obtain ⟨ζ, hζ, hζ0, -, hζX⟩ := exists_diffeomorph_flow hX
  -- the flow in the tube
  have htube : ∀ t z w, ‖w‖ ≤ 1 → φ t (σ (z, w)) = σ (ζ t z, w) := by
    intro t z w hw
    have hint : IsMIntegralCurve (fun s => σ (ζ s z, w)) V := by
      intro s
      set z' := ζ s z
      have hι : ContMDiff (𝓡 1) (𝓡 3) ∞ fun u => σ (u, w) :=
        hσ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
      have hw' : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw
      have hl' : l (σ (z', w)) = 1 := hl1 _ ⟨(z', w), ⟨mem_univ _, hw'⟩, rfl⟩
      have hΘz : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun r => Θ₀ (r, z') :=
        hΘ₀.comp (contMDiff_id.prodMk contMDiff_const)
      have hV' : V (σ (z', w)) = mfderiv (𝓡 1) (𝓡 3) (fun u => σ (u, w)) z'
          (mfderiv 𝓘(ℝ) (𝓡 1) (fun r => Θ₀ (r, z')) 0 (1 : ℝ)) := by
        have e : V (σ (z', w)) = A₁ (σ (z', w)) := by simp [V, k, hl']
        have e' : (fun t => Θ₁ (t, invFun σ (σ (z', w)))) =
            (fun u => σ (u, w)) ∘ fun r => Θ₀ (r, z') :=
          funext fun t => by simp only [Θ₁, comp_apply, leftInverse_invFun hσi (z', w)]
        have hz' : Θ₀ (0, z') = z' := by simp [Θ₀]
        have h := mfderiv_comp (0 : ℝ) (g := fun u => σ (u, w))
          (hι.mdifferentiableAt (by simp) (x := Θ₀ (0, z')))
          (hΘz.mdifferentiableAt (by simp) (x := (0 : ℝ)))
        rw [hz'] at h
        exact e.trans ((congrArg vel e').trans (DFunLike.congr_fun h (1 : ℝ)))
      refine ((hι.mdifferentiableAt (by simp)).hasMFDerivAt.comp s (hζX z s)).congr_mfderiv ?_
      refine ContinuousLinearMap.ext_ring ?_
      show mfderiv (𝓡 1) (𝓡 3) (fun u => σ (u, w)) z' ((1 : ℝ) •
        mfderiv 𝓘(ℝ) (𝓡 1) (fun r => Θ₀ (r, z')) 0 (1 : ℝ)) = (1 : ℝ) • V (σ (z', w))
      rw [one_smul, one_smul, hV']
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hV.of_le (by simp)) (hφV (σ (z, w))) hint (by simp [hφ0, hζ0])) t
  -- positive speed on the surface
  let dS : N → EuclideanSpace ℝ (Fin 3) → ℝ := fun x v => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) S x v
  let D : N → ℝ := fun x => dS x (V x)
  have hspeed : ∀ γ : ℝ → N, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ → γ 0 ∈ range c →
      HasDerivAt (fun t => S (γ t)) (dS (γ 0) (vel γ)) 0 := fun γ hγ h =>
    hasDerivAt_mfderiv_curve (hSd _ h) (hγ.mdifferentiableAt (by simp))
  have hD₂ : ∀ y, dS (c (y, 0)) (A₂ (c (y, 0))) = 1 := fun y => by
    have e' : (fun t => Θ₂ (t, invFun c (c (y, 0)))) = fun t => c (y, t) :=
      funext fun t => by simp only [Θ₂, leftInverse_invFun hci (y, (0 : ℝ)), zero_add]
    have h := hspeed (fun t => c (y, t))
      (hc.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) ⟨_, rfl⟩
    simp only [hSc] at h
    show dS (c (y, 0)) (vel _) = 1
    rw [e']
    exact h.unique (hasDerivAt_id _)
  have hD₁ : ∀ y, c (y, 0) ∈ range σ → 0 < dS (c (y, 0)) (A₁ (c (y, 0))) := by
    rintro y ⟨⟨z, w⟩, hzw⟩
    have hz : z ∈ Z := (hQ z w).1 ⟨y, hzw.symm⟩
    set s := Complex.arg (z : ℂ)
    have hzs : Circle.exp s = z := Circle.exp_arg z
    have h0 : Θ₁ (0, (z, w)) = c (y, 0) := by simp [Θ₁, Θ₀, hzw]
    have h := hspeed (fun t => Θ₁ (t, (z, w)))
      (hΘ₁.comp (contMDiff_id.prodMk contMDiff_const)) (h0 ▸ ⟨_, rfl⟩)
    have h' : HasDerivAt (fun t => S (Θ₁ (t, (z, w)))) (g z * A s w) 0 :=
      (hAd s (hzs.symm ▸ hz) w (g z)).congr_of_eventuallyEq (.of_forall fun t => by
        simp [Θ₁, Θ₀, L, Circle.exp_add, hzs])
    have e : dS (Θ₁ (0, (z, w))) (vel fun t => Θ₁ (t, (z, w))) = g z * A s w := h.unique h'
    rw [h0] at e
    show 0 < dS (c (y, 0)) (vel fun t => Θ₁ (t, invFun σ (c (y, 0))))
    rw [← hzw, leftInverse_invFun hσi (z, w), hzw, e]
    exact hgA z hz w
  have hDpos : ∀ y, 0 < D (c (y, 0)) := fun y => by
    have hk' : k (c (y, 0)) = 1 - l (c (y, 0)) := by
      simp [k, hm1 _ ⟨(y, 0), ⟨mem_univ _, rfl⟩, rfl⟩]
    have e : D (c (y, 0)) = l (c (y, 0)) * dS (c (y, 0)) (A₁ (c (y, 0))) +
        k (c (y, 0)) * dS (c (y, 0)) (A₂ (c (y, 0))) := by
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) S (c (y, 0))
        (l (c (y, 0)) • A₁ (c (y, 0)) + k (c (y, 0)) • A₂ (c (y, 0))) = _
      rw [map_add, map_smul, map_smul]
      rfl
    rw [e, hD₂, hk', mul_one]
    obtain ⟨h1, h2⟩ := hl01 (c (y, 0))
    rcases h1.eq_or_lt with h | h
    · rw [← h]; simp
    · have := hD₁ y (image_subset_range _ _ (hlsupp (subset_tsupport _ h.ne')))
      nlinarith [mul_pos h this]
  have hDc : ContinuousOn D (range c) := by
    have h1 := (hS.contMDiffOn_tangentMapWithin (m := 0) (by simp) hcR.uniqueMDiffOn).continuousOn
    have h2 := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp_continuousOn
      (h1.comp (hV.continuous.continuousOn) fun x hx => hx)).snd
    refine h2.congr fun x hx => ?_
    show dS x (V x) = mfderivWithin (𝓡 3) 𝓘(ℝ, ℝ) S (range c) x (V x)
    rw [mfderivWithin_of_isOpen hcR hx]
  have hderiv : ∀ x t, φ t x ∈ range c → HasDerivAt (fun r => S (φ r x)) (D (φ t x)) t := by
    intro x t ht
    have h := hasDerivAt_mfderiv_curve (f := S) (γ := fun r => φ r x) (hSd _ ht)
      (hφV x t).mdifferentiableAt
    rw [(hφV x t).mfderiv] at h
    refine h.congr_deriv (congrArg (dS (φ t x)) ?_)
    exact one_smul ℝ _
  refine ⟨φ, ζ, hφ, hφ0, hφadd, hζ, hζ0, htube, fun y => ?_, ?_⟩
  · have h := hderiv (c (y, 0)) 0 (by rw [hφ0]; exact ⟨_, rfl⟩)
    rw [hφ0] at h
    exact h.deriv ▸ hDpos y
  -- for small times the surface is disjoint from its image
  have hO : IsOpen (range c ∩ D ⁻¹' Ioi 0) := hDc.isOpen_inter_preimage hcR isOpen_Ioi
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set Q), φ t (c (y, 0)) ∈ range c ∩ D ⁻¹' Ioi 0 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    refine (hφ.continuous.comp (continuous_fst.prodMk (hc.contMDiff.continuous.comp
      (continuous_snd.prodMk continuous_const)))).continuousAt.preimage_mem_nhds ?_
    rw [comp_apply, comp_apply, hφ0]
    exact hO.mem_nhds ⟨⟨_, rfl⟩, hDpos y⟩
  obtain ⟨δ, hδ, hδd⟩ := Metric.eventually_nhds_iff.1 hev
  refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun t ht ht0 => ?_⟩)
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩ ⟨y', hy'⟩
  have hin : ∀ r ∈ Ioo (-δ) δ, φ r (c (y, 0)) ∈ range c ∩ D ⁻¹' Ioi 0 := fun r hr =>
    hδd (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 hr) y (mem_univ _)
  have hmono : StrictMonoOn (fun r => S (φ r (c (y, 0)))) (Ioo (-δ) δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun r hr => (hderiv _ r (hin r hr).1).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [interior_Ioo] at hr
    rw [(hderiv _ r (hin r hr).1).deriv]
    exact (hin r hr).2
  have htI : t ∈ Ioo (-δ) δ := abs_lt.1 (by rwa [Real.dist_eq, sub_zero] at ht)
  exact ht0 (hmono.injOn htI ⟨by linarith, hδ⟩ (by
    show S (φ t (c (y, 0))) = S (φ 0 (c (y, 0)))
    rw [← hy', hφ0, hSc, hSc]))

end PropertyR

end Canon

end
