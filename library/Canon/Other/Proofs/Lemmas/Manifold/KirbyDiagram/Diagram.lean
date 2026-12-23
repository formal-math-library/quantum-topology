import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowSurgery
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowTubes
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.EmbeddingOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.JoinTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Manifold.KirbyDiagram

/-!
# The diagram of a dotted ball with boxes

A ball of a flow less the pushed discs of an unlink, with boxes of two-handles whose feet lie in
its section, is the interior of a handlebody. The feet, framed by the boxes, are the undotted
components of the diagram, and the orbits through the section and through the circles in the
cocores exhibit the surgery on the whole diagram.

## Main definitions

* `Canon.FlowHandle.footTube`: the feet of a box, in the coordinates of space.
* `Canon.FlowHandle.footSolid`: the solid torus of orbit points about a circle in the cocore.

## Main results

* `Canon.FlowHandle.IsFlowTubes.exists_handlebody`
-/

noncomputable section

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology Real

namespace Canon.FlowHandle

/-- Only integers apart have parameters the same point of the circle. -/
theorem exists_int_of_unitPoint_eq {s t : ℝ} (h : unitPoint s = unitPoint t) :
    ∃ k : ℤ, t = s + k := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext h : Circle.exp (2 * π * s) =
    Circle.exp (2 * π * t))
  refine ⟨-m, ?_⟩
  push_cast
  nlinarith [Real.two_pi_pos]

theorem norm_mul_unitPoint_of_nonneg {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖(r : ℂ) * unitPoint t‖ = r := by
  rw [norm_mul, norm_unitPoint, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- The squeeze into the unit disc has injective derivative. -/
theorem eq_zero_of_fderiv_squeeze {δ : ℝ} (hδ : 0 < δ) {z v : ℂ}
    (h : fderiv ℝ (squeeze δ) z v = 0) : v = 0 := by
  have hb := bijective_differential (isLocalDiffeomorphAt_squeeze hδ ((0 : ℝ), z)) (by simp)
  have hd : differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q : ℝ × ℂ => (q.1, squeeze δ q.2))
      ((0 : ℝ), z) = fderiv ℝ (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) ((0 : ℝ), z) :=
    mfderiv_eq_fderiv
  have hs : DifferentiableAt ℝ (squeeze δ) z :=
    (OpenPartialHomeomorph.contDiff_univBall (n := ⊤) (c := (0 : ℂ)) (r := δ)).differentiable
      (by simp) z
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => (q.1, squeeze δ q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ (squeeze δ) z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) ((0 : ℝ), z) :=
    hasFDerivAt_fst.prodMk (hs.hasFDerivAt.comp ((0 : ℝ), z) hasFDerivAt_snd)
  rw [hd, h1.fderiv] at hb
  refine congrArg Prod.snd (hb.1 (a₁ := ((0 : ℝ), v)) (a₂ := 0) ?_)
  rw [map_zero]
  exact Prod.ext rfl h

/-- The feet of a box, in the coordinates of space. -/
def footTube (foot : ℂ × ℂ → SphereThree) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  ofSphereThree (foot (unitPoint p.1, p.2))

theorem toSphereThree_footTube {foot : ℂ × ℂ → SphereThree}
    (hpole : ∀ u w, ‖u‖ = 1 → ‖w‖ < 2 → ∃ y, toSphereThree y = foot (u, w))
    {p : ℝ × ℂ} (hp : ‖p.2‖ < 2) :
    toSphereThree (footTube foot p) = foot (unitPoint p.1, p.2) := by
  obtain ⟨y, hy⟩ := hpole _ _ (norm_unitPoint p.1) hp
  exact toSphereThree_ofSphereThree (hy ▸ toSphereThree_ne_northPole y)

/-- The point of the model box at the place `p` of the solid torus about the circle of radius one
in the cocore. -/
def solidPoint (p : ℝ × ℂ) : ℂ × ℂ := (p.2, (√(1 + ‖p.2‖ ^ 2))⁻¹ • unitPoint p.1)

theorem solidPoint_mem_boxOrbits (p : ℝ × ℂ) : solidPoint p ∈ boxOrbits := by
  show ‖p.2‖ * ‖(√(1 + ‖p.2‖ ^ 2))⁻¹ • unitPoint p.1‖ < 1
  rw [norm_smul, norm_unitPoint, mul_one, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← div_eq_mul_inv, div_lt_one (by positivity)]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

theorem solidPoint_zero (t : ℝ) : solidPoint (t, 0) = (0, unitPoint t) := by
  simp [solidPoint]

/-- The linear flow through the solid torus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_boxFlow_solidPoint :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      fun q : ℝ × ℝ × ℂ => boxFlow q.1 (solidPoint q.2) := by
  intro q
  set b : ℂ → ℝ := fun z => (√(1 + ‖z‖ ^ 2))⁻¹ with hbdef
  have hb0 : ∀ z : ℂ, 0 < b z := fun z => inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hb : ContDiff ℝ ∞ b := ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt
    fun z => (by positivity : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0)).inv
      fun z => (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2)).ne'
  set L : ℝ × ℝ × ℂ → ℂ × ℂ := fun q => boxFlow q.1 (solidPoint q.2) with hLdef
  have hL : ContDiff ℝ ∞ L := by
    have e : L = fun q : ℝ × ℝ × ℂ =>
        (Real.exp (-q.1) • q.2.2, Real.exp q.1 • b q.2.2 • unitPoint q.2.1) := rfl
    rw [e]
    exact (contDiff_fst.neg.exp.smul (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_fst.exp.smul ((hb.comp (contDiff_snd.comp contDiff_snd)).smul
        (contDiff_unitPoint.comp (contDiff_fst.comp contDiff_snd))))
  -- three invariants of the image recover the parameters
  set K : ℂ × ℂ → ℂ × ℝ × ℂ := fun x => (‖x.2‖ • x.1, Real.log ‖x.2‖, ‖x.2‖⁻¹ • x.2)
  set N : ℝ × ℝ × ℂ → ℂ × ℝ × ℂ := fun q =>
    (squeeze 1 q.2.2, q.1 + Real.log (b q.2.2), unitPoint q.2.1)
  have hKL : K ∘ L = N := by
    funext q
    have hn : ‖(L q).2‖ = Real.exp q.1 * b q.2.2 := by
      simp only [hLdef, boxFlow_apply, solidPoint]
      rw [norm_smul, norm_smul, norm_unitPoint, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (hb0 _).le]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show ‖(L q).2‖ • (L q).1 = squeeze 1 q.2.2
      rw [hn, squeeze_eq one_pos, one_mul]
      simp only [hLdef, boxFlow_apply, solidPoint, smul_smul]
      rw [mul_comm (Real.exp q.1), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        mul_one]
    · show Real.log ‖(L q).2‖ = _
      rw [hn, Real.log_mul (Real.exp_pos _).ne' (hb0 _).ne', Real.log_exp]
    · show ‖(L q).2‖⁻¹ • (L q).2 = unitPoint q.2.1
      rw [hn]
      simp only [hLdef, boxFlow_apply, solidPoint]
      rw [smul_smul (Real.exp q.1), inv_smul_smul₀ (mul_ne_zero (Real.exp_pos _).ne' (hb0 _).ne')]
  have hne : (L q).2 ≠ 0 :=
    smul_ne_zero (Real.exp_pos _).ne' (smul_ne_zero (hb0 _).ne' fun h =>
      by simpa [h] using norm_unitPoint q.2.1)
  have hn' : DifferentiableAt ℝ (fun x : ℂ × ℂ => ‖x.2‖) (L q) :=
    differentiableAt_snd.norm ℝ hne
  have hK : DifferentiableAt ℝ K (L q) :=
    (hn'.smul differentiableAt_fst).prodMk ((hn'.log (norm_ne_zero_iff.2 hne)).prodMk
      ((hn'.inv (norm_ne_zero_iff.2 hne)).smul differentiableAt_snd))
  have hinj : Injective (fderiv ℝ L q) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hN : fderiv ℝ N q v = 0 := by
      rw [← hKL, fderiv_comp q hK (hL.differentiable (by simp) q)]
      simp [hv]
    have hz : HasFDerivAt (fun q : ℝ × ℝ × ℂ => q.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) q :=
      hasFDerivAt_snd.comp q hasFDerivAt_snd
    have ht : HasFDerivAt (fun q : ℝ × ℝ × ℂ => q.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) q :=
      hasFDerivAt_fst.comp q hasFDerivAt_snd
    have h1 := ((OpenPartialHomeomorph.contDiff_univBall (n := ⊤) (c := (0 : ℂ))
      (r := (1 : ℝ))).differentiable (by simp) q.2.2).hasFDerivAt.comp q hz
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).add (((hb.differentiable (by simp)
      q.2.2).log (hb0 _).ne').hasFDerivAt.comp q hz)
    have h3 := (hasDerivAt_unitPoint q.2.1).hasFDerivAt.comp q ht
    have h4 : HasFDerivAt N _ q := h1.prodMk (h2.prodMk h3)
    rw [h4.fderiv] at hN
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply] at hN
    obtain ⟨e1, e2, e3⟩ := hN
    have hv3 : v.2.2 = 0 := eq_zero_of_fderiv_squeeze one_pos e1
    have hv2 : v.2.1 = 0 := by
      refine (smul_eq_zero.1 e3).resolve_right fun h0 => ?_
      simp [Real.pi_ne_zero, Complex.I_ne_zero] at h0
      simpa [h0] using norm_unitPoint q.2.1
    rw [hv3, map_zero, add_zero] at e2
    exact Prod.ext e2 (Prod.ext hv2 hv3)
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hL.contMDiff.contMDiffOn
    (mem_univ q) ?_
  rw [mfderiv_eq_fderiv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ L q).toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The solid torus of orbit points about the circle of radius one in the cocore of a box. -/
def footSolid (φ : ℝ → M → M) (c : ℂ × ℂ → M) (p : ℝ × ℂ) : M :=
  boxExtend φ c (solidPoint p)

variable [IsManifold (𝓡 4) ∞ M] {V : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {Z : Set SphereThree} {B : Set (EuclideanSpace ℝ (Fin 4))}
  {Ψ : EuclideanSpace ℝ (Fin 4) → M} {κ : SphereThree → M} {J : Type*} {c : J → ℂ × ℂ → M}
  {foot : J → ℂ × ℂ → SphereThree}

namespace IsFlowTubes

variable (T : IsFlowTubes φ Z B Ψ κ c foot)
  (hpole : ∀ j u w, ‖u‖ = 1 → ‖w‖ < 2 → ∃ y, toSphereThree y = foot j (u, w))
include T hpole

omit [IsManifold (𝓡 4) ∞ M] in
theorem footTube_eq_imp {i j : J} {p q : ℝ × ℂ} (hp : ‖p.2‖ < 2) (hq : ‖q.2‖ < 2)
    (e : footTube (foot i) p = footTube (foot j) q) :
    i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
  have e' := congrArg (fun y => κ (toSphereThree y)) e
  simp only [toSphereThree_footTube (hpole _) hp, toSphereThree_footTube (hpole _) hq] at e'
  rw [T.section_foot i _ _ (norm_unitPoint _) hp, T.section_foot j _ _ (norm_unitPoint _) hq] at e'
  have hd : (unitPoint p.1, p.2) ∈ boxDomain :=
    ⟨(norm_unitPoint p.1).trans_lt one_lt_two, hp⟩
  have hd' : (unitPoint q.1, q.2) ∈ boxDomain :=
    ⟨(norm_unitPoint q.1).trans_lt one_lt_two, hq⟩
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (T.disjoint hij) ⟨_, hd, rfl⟩ ⟨_, hd', e'.symm⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((T.isFlowBox i).injOn hd hd' e')
  exact ⟨rfl, h2, exists_int_of_unitPoint_eq h1⟩

variable (hφ : IsFlowOf φ V) (h : IsFlowBall φ Z B Ψ κ)
include hφ h

/-- The feet are smooth, with invertible derivative. -/
theorem contDiffAt_footTube (j : J) {p : ℝ × ℂ} (hp : ‖p.2‖ < 2) :
    ContDiffAt ℝ ∞ (footTube (foot j)) p ∧ Injective (fderiv ℝ (footTube (foot j)) p) := by
  set ι : ℝ × ℂ → ℂ × ℂ := fun q => (unitPoint q.1, q.2)
  have hι : ContDiff ℝ ∞ ι := (contDiff_unitPoint.comp contDiff_fst).prodMk contDiff_snd
  have hev : ∀ᶠ q : ℝ × ℂ in 𝓝 p, ‖q.2‖ < 2 :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp
  have hd : ι p ∈ boxDomain := ⟨(norm_unitPoint p.1).trans_lt one_lt_two, hp⟩
  have hc := (T.isFlowBox j).isLocalDiffeomorphAt _ hd
  have hg : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (c j ∘ ι) p :=
    hc.contMDiffAt.comp p hι.contMDiff.contMDiffAt
  have hne : ∀ q : ℝ × ℂ, ‖q.2‖ < 2 → foot j (ι q) ≠ SphereThree.northPole := fun q hq he => by
    obtain ⟨y, hy⟩ := hpole j _ _ (norm_unitPoint q.1) hq
    exact toSphereThree_ne_northPole y (hy.trans he)
  have hsec : ∀ q : ℝ × ℂ, ‖q.2‖ < 2 →
      ((0 : ℝ), foot j (ι q)) ∈ univ ×ˢ Zᶜ ∧ orbitMap φ κ (0, foot j (ι q)) = c j (ι q) :=
    fun q hq => ⟨⟨mem_univ _, T.foot_notMem j _ _ (norm_unitPoint q.1) hq⟩,
      (hφ.map_zero _).trans (T.section_foot j _ _ (norm_unitPoint q.1) hq)⟩
  have : Nonempty (ℝ × SphereThree) := ⟨(0, foot j (ι p))⟩
  let O := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (f := orbitMap φ κ)
    (U := univ ×ˢ Zᶜ) (fun q : (univ ×ˢ Zᶜ : Set (ℝ × SphereThree)) =>
      h.isLocalDiffeomorphAt_orbit q.1.2 q.2.2 q.1.1) h.injOn_orbit
    (isOpen_univ.prod h.isClosed.isOpen_compl)
  have hO : ContMDiffAt (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (invFunOn (orbitMap φ κ) (univ ×ˢ Zᶜ)) (c j (ι p)) :=
    O.contMDiffOn_invFun.contMDiffAt (O.open_target.mem_nhds ⟨_, hsec p hp⟩)
  have hfoot : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun q => foot j (ι q)) p := by
    refine (contMDiffAt_snd.comp p (hO.comp p hg)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q hq
    obtain ⟨hm, he⟩ := hsec q hq
    exact (congrArg Prod.snd ((congrArg _ he.symm).trans
      (h.injOn_orbit.leftInvOn_invFunOn hm))).symm
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (footTube (foot j)) p :=
    (contMDiffOn_ofSphereThree.contMDiffAt (isOpen_compl_singleton.mem_nhds (hne p hp))).comp p
      hfoot
  have hsm' : ContDiffAt ℝ ∞ (footTube (foot j)) p := contMDiffAt_iff_contDiffAt.1 hsm
  refine ⟨hsm', (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  have hκ : MDifferentiableAt (𝓡 3) (𝓡 4) (κ ∘ toSphereThree) (footTube (foot j) p) := by
    refine ((h.contMDiffAt_section hφ.map_zero ?_).comp _
      contMDiff_toSphereThree.contMDiffAt).mdifferentiableAt (by simp)
    rw [toSphereThree_footTube (hpole j) hp]
    exact T.foot_notMem j _ _ (norm_unitPoint p.1) hp
  have he : (κ ∘ toSphereThree) ∘ footTube (foot j) =ᶠ[𝓝 p] c j ∘ ι := by
    filter_upwards [hev] with q hq
    show κ (toSphereThree (footTube (foot j) q)) = _
    rw [toSphereThree_footTube (hpole j) hq]
    exact T.section_foot j _ _ (norm_unitPoint q.1) hq
  have h1 : differential 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (c j ∘ ι) p v = 0 := by
    rw [differential, ← he.mfderiv_eq, mfderiv_comp p hκ (hsm.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    exact (congrArg (mfderiv (𝓡 3) (𝓡 4) (κ ∘ toSphereThree) (footTube (foot j) p)) hv).trans
      (map_zero _)
  rw [differential_comp (hc.contMDiffAt.mdifferentiableAt (by simp))
    (hι.contMDiff.contMDiffAt.mdifferentiableAt (by simp))] at h1
  have h2 : differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ × ℂ) ι p v = 0 :=
    (bijective_differential hc (by simp)).1 (h1.trans (map_zero _).symm)
  have h3 : HasFDerivAt ι (((ContinuousLinearMap.toSpanSingleton ℝ
      (2 * π * Complex.I * unitPoint p.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    ((hasDerivAt_unitPoint p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd
  rw [differential, mfderiv_eq_fderiv, h3.fderiv] at h2
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, Prod.mk_eq_zero,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.toSpanSingleton_apply] at h2
  refine Prod.ext ((smul_eq_zero.1 h2.1).resolve_right fun h0 => ?_) h2.2
  simp [Real.pi_ne_zero, Complex.I_ne_zero] at h0
  simpa [h0] using norm_unitPoint p.1

end IsFlowTubes

/-- The feet squeezed into the unit discs are tubes about their middle circles. -/
theorem IsFlowTubes.exists_footLink (hφ : IsFlowOf φ V) (h : IsFlowBall φ Z B Ψ κ) {n : ℕ}
    {c : Fin n → ℂ × ℂ → M} {foot : Fin n → ℂ × ℂ → SphereThree}
    (T : IsFlowTubes φ Z B Ψ κ c foot)
    (hpole : ∀ j u w, ‖u‖ = 1 → ‖w‖ < 2 → ∃ y, toSphereThree y = foot j (u, w)) :
    ∃ (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (hs : ∀ j, ContDiff ℝ ∞ (γ j))
      (hp : ∀ j, Periodic (γ j) 1) (hd : ∀ j t, deriv (γ j) t ≠ 0)
      (he : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k),
      (⟨n, γ, hs, hp, hd, he⟩ : Link).IsOpenTubeFamily
        fun j p => footTube (foot j) (p.1, squeeze 1 p.2) := by
  have hsm : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℂ => footTube (foot j) (p.1, squeeze 1 p.2) :=
    fun j => contDiff_iff_contDiffAt.2 fun p =>
      (T.contDiffAt_footTube hpole hφ h j (p := (p.1, squeeze 1 p.2))
        ((norm_squeeze_lt one_pos _).trans one_lt_two)).1.comp
          (f := fun p : ℝ × ℂ => (p.1, squeeze 1 p.2)) p
          (contDiff_fst.prodMk
            (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)).contDiffAt
  have hinj : ∀ j (p : ℝ × ℂ),
      Injective (fderiv ℝ (fun p : ℝ × ℂ => footTube (foot j) (p.1, squeeze 1 p.2)) p) := by
    intro j p
    obtain ⟨h1, h2⟩ := T.contDiffAt_footTube hpole hφ h j (p := (p.1, squeeze 1 p.2))
      ((norm_squeeze_lt one_pos _).trans one_lt_two)
    have hb := bijective_differential (isLocalDiffeomorphAt_squeeze one_pos p) (by simp)
    rw [differential, mfderiv_eq_fderiv] at hb
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, squeeze 1 q.2) :=
      contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)
    rw [show (fun p : ℝ × ℂ => footTube (foot j) (p.1, squeeze 1 p.2)) =
      footTube (foot j) ∘ fun q : ℝ × ℂ => (q.1, squeeze 1 q.2) from rfl,
      fderiv_comp p (h1.differentiableAt (by simp)) (hs.differentiable (by simp) p)]
    exact h2.comp hb.1
  have hper : ∀ j (t : ℝ) (w : ℂ), footTube (foot j) (t + 1, w) = footTube (foot j) (t, w) :=
    fun j t w => by simp [footTube, unitPoint_add_one]
  have heq : ∀ i j (p q : ℝ × ℂ), footTube (foot i) (p.1, squeeze 1 p.2) =
      footTube (foot j) (q.1, squeeze 1 q.2) → i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
    intro i j p q e
    obtain ⟨h1, h2, h3⟩ := T.footTube_eq_imp hpole
      ((norm_squeeze_lt one_pos _).trans one_lt_two)
      ((norm_squeeze_lt one_pos _).trans one_lt_two) e
    exact ⟨h1, squeeze_injective h2, h3⟩
  refine ⟨fun j t => footTube (foot j) (t, squeeze 1 0),
    fun j => (hsm j).comp (contDiff_id.prodMk contDiff_const),
    fun j t => hper j t _, fun j t hz => ?_, fun i j s t e => ?_,
    ⟨hsm, fun j t z => hper j t _, fun j p => ⟨hinj j p,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [Complex.finrank_real_complex])).1 (hinj j p)⟩, heq, fun _ _ => rfl⟩⟩
  · have hd := (((hsm j).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))).deriv
    have := hinj j (t, 0) (hd.symm.trans (hz.trans (map_zero _).symm))
    exact one_ne_zero (congrArg Prod.fst this)
  · obtain ⟨h1, -, h3⟩ := heq i j (s, 0) (t, 0) e
    exact ⟨h1, h3⟩

/-- On a link whose components are those in `Z` and the middle circles of the feet, the orbits
through the section and the cores are those through the section over the complement of `Z` and the
cores in `A`, less those into the boxes along the middle circles, and those out of the boxes
along the cocores. -/
theorem IsFlowTubes.surgeryOrbits_feet (hφ : IsFlowOf φ V) (h : IsFlowBall φ Z B Ψ κ)
    (T : IsFlowTubes φ Z B Ψ κ c foot) {L : Link} {s : Fin L.numComponents → ℝ × ℂ → M}
    {A : Set M} (hL : ∀ p, p ∈ L.sphereImage ↔ p ∈ Z ∨ ∃ j t, foot j (unitPoint t, 0) = p)
    (hs : (⋃ i, range fun t => s i (t, 0)) = A ∪ ⋃ j, range fun t => c j (0, unitPoint t))
    (hA : ∀ x ∈ A, ∀ a, φ a x ∉ κ '' Zᶜ) :
    surgeryOrbits φ L κ s = (orbitSet φ (κ '' Zᶜ ∪ A) \
      ⋃ j, orbitSet φ {x | ∃ u, u ≠ 0 ∧ ‖u‖ < 2 ∧ c j (u, 0) = x}) ∪
      ⋃ j, orbitSet φ {x | ∃ y, y ≠ 0 ∧ ‖y‖ < 2 ∧ c j (0, y) = x} := by
  have hside : ∀ j t, κ (foot j (unitPoint t, 0)) = c j (unitPoint t, 0) := fun j t =>
    T.section_foot j _ _ (norm_unitPoint t) (by simp)
  have hcir : ∀ u : ℂ, u ≠ 0 → ∃ t, unitPoint t = ‖u‖⁻¹ • u := fun u hu =>
    ⟨_, by
      have h0 := norm_mul_unitPoint_arg (‖u‖⁻¹ • u)
      have h1 : ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm hu
      rwa [h1, Complex.ofReal_one, one_mul] at h0⟩
  have hin : ∀ j u, u ≠ 0 → ‖u‖ < 2 →
      ∃ t a, c j (u, 0) = φ a (κ (foot j (unitPoint t, 0))) := fun j u hu h2 => by
    obtain ⟨t, ht⟩ := hcir u hu
    have h0 := (T.box_eq_orbit (j := j) (q := (u, 0)) ⟨h2, by simp⟩ hu (by simp)).2
    rw [smul_zero, ← ht] at h0
    exact ⟨t, _, h0⟩
  have hout : ∀ j y, y ≠ 0 → ‖y‖ < 2 → ∃ t a, c j (0, y) = φ a (c j (0, unitPoint t)) := by
    intro j y hy h2
    obtain ⟨t, ht⟩ := hcir y hy
    have e : boxFlow (Real.log ‖y‖) ((0 : ℂ), unitPoint t) = (0, y) := by
      simp [ht, Real.exp_log (norm_pos_iff.2 hy), hy]
    refine ⟨t, Real.log ‖y‖, ?_⟩
    rw [(T.isFlowBox j).flow_eq _ ⟨by simp, (norm_unitPoint t).trans_lt one_lt_two⟩ _
      (e.symm ▸ ⟨by simp, h2⟩), e]
  ext x
  simp only [surgeryOrbits, hs]
  constructor
  · rintro ⟨z, hz, a, rfl⟩
    rcases hz with ⟨p, hp, rfl⟩ | hz | hz
    · have hpZ : p ∉ Z := fun hm => hp ((hL p).2 (.inl hm))
      refine .inl ⟨⟨_, .inl ⟨p, hpZ, rfl⟩, a, rfl⟩, fun hm => ?_⟩
      obtain ⟨j, z, ⟨u, hu, h2, rfl⟩, b, hb⟩ := mem_iUnion.1 hm
      obtain ⟨t, d, hd⟩ := hin j u hu h2
      rw [hd, ← hφ.map_add] at hb
      exact hp ((hL p).2 (.inr ⟨j, t, congrArg Prod.snd (h.injOn_orbit
        (mk_mem_prod (mem_univ _) (T.foot_notMem j _ _ (norm_unitPoint t) (by simp)))
        (mk_mem_prod (mem_univ _) hpZ) hb)⟩))
    · refine .inl ⟨⟨z, .inr hz, a, rfl⟩, fun hm => ?_⟩
      obtain ⟨j, w, ⟨u, hu, h2, rfl⟩, b, hb⟩ := mem_iUnion.1 hm
      obtain ⟨t, d, hd⟩ := hin j u hu h2
      rw [hd, ← hφ.map_add] at hb
      refine hA z hz (-(b + d) + a)
        ⟨_, T.foot_notMem j _ 0 (norm_unitPoint t) (by simp), ?_⟩
      rw [hφ.map_add, ← hb, hφ.neg_apply]
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hz
      exact .inr (mem_iUnion.2 ⟨j, _, ⟨unitPoint t, fun h0 => by
        simpa [h0] using norm_unitPoint t, (norm_unitPoint t).trans_lt one_lt_two, rfl⟩, a, rfl⟩)
  · rintro (⟨⟨z, hz, a, rfl⟩, hfeet⟩ | hm)
    · rcases hz with ⟨p, hp, rfl⟩ | hz
      · refine ⟨_, .inl ⟨p, fun hm => ?_, rfl⟩, a, rfl⟩
        obtain hm | ⟨j, t, rfl⟩ := (hL p).1 hm
        · exact hp hm
        · exact hfeet (mem_iUnion.2 ⟨j, _, ⟨unitPoint t, fun h0 => by
            simpa [h0] using norm_unitPoint t, (norm_unitPoint t).trans_lt one_lt_two,
            (hside j t).symm⟩, a, rfl⟩)
      · exact ⟨z, .inr (.inl hz), a, rfl⟩
    · obtain ⟨j, z, ⟨y, hy, h2, rfl⟩, a, rfl⟩ := mem_iUnion.1 hm
      obtain ⟨t, d, hd⟩ := hout j y hy h2
      exact ⟨_, .inr (.inr (mem_iUnion.2 ⟨j, t, rfl⟩)), a + d, by rw [hφ.map_add, hd]⟩

/-- A ball of a flow less the pushed discs of a zero-framed link, whose orbits exhibit surgery on
it, with tubes of boxes on it, is the interior of a handlebody: the link is dotted and the feet of
the boxes are the other components. The ball and the handles fill the ball, the orbits after it
and the cocores, and the orbits exhibit surgery on the whole diagram: those of the surgery on the
dotted part, less the ones into the boxes, and the ones out of them. -/
theorem IsFlowTubes.exists_handlebody (hφ : IsFlowOf φ V) {o : ManifoldOrientation (𝓡 4) M}
    {U : SpatialFramedLink} {Δ : Fin U.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
    {τ : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {s : Fin U.numComponents → ℝ × ℂ → M} (hframe : ∀ i, U.framingNumber i = 0)
    (hΔ : U.toLink.IsSpanningDiscs Finset.univ Δ)
    (hτ : U.toLink.HasTubeFramings τ U.framingNumber)
    (h : IsFlowBall φ U.toLink.sphereImage (U.toLink.dottedBall Finset.univ Δ) Ψ κ)
    (hpos : ∀ x ∈ U.toLink.dottedBall Finset.univ Δ,
      PreservesOrientationAt (standardOrientation 4) o Ψ x)
    (hs : IsFlowSurgery φ U.toLink τ κ s)
    {n : ℕ} {c : Fin n → ℂ × ℂ → M} {foot : Fin n → ℂ × ℂ → SphereThree}
    (T : IsFlowTubes φ U.toLink.sphereImage (U.toLink.dottedBall Finset.univ Δ) Ψ κ c foot)
    (hpole : ∀ j u w, ‖u‖ = 1 → ‖w‖ < 2 → ∃ y, toSphereThree y = foot j (u, w))
    (hcore : ∀ i t j y, ‖y‖ < 2 → ∀ a, φ a (c j (0, y)) ≠ s i (t, 0)) :
    ∃ (F : SpatialFramedLink) (S : Finset (Fin F.numComponents))
      (τ' : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (Δ' : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : EuclideanSpace ℝ (Fin 4) → M) (σ : {i // i ∉ S} → ℂ × ℂ → M)
      (s' : Fin F.numComponents → ℝ × ℂ → M),
      (∀ i ∈ S, F.framingNumber i = 0) ∧ S.card = U.numComponents ∧
      (∃ e : SphereThree → ℝ, (∀ q ∉ U.toLink.sphereImage, e q ∈ Icc (0 : ℝ) 1) ∧
        ψ = stretchedBall φ κ Ψ e) ∧
      (∃ g : {i // i ∉ S} → Fin n, Surjective g ∧ ∀ i, σ i = handle φ (c (g i))) ∧
      F.IsHandlebodyEmbedding S o τ' Δ' ψ σ ∧
      ψ '' F.toLink.dottedBall S Δ' ∪ ⋃ i, range (σ i) =
        Ψ '' U.toLink.dottedBall Finset.univ Δ ∪
          {x | ∃ p ∉ U.toLink.sphereImage, ∃ t ≥ 0, φ t (κ p) = x} ∪
          {x | ∃ j y, boxExtend φ (c j) (0, y) = x} ∧
      U.toLink.sphereImage ⊆ F.toLink.sphereImage ∧
      IsFlowSurgery φ F.toLink τ' κ s' ∧
      surgeryOrbits φ F.toLink κ s' = (surgeryOrbits φ U.toLink κ s \
        ⋃ j, orbitSet φ {x | ∃ u, u ≠ 0 ∧ ‖u‖ < 2 ∧ c j (u, 0) = x}) ∪
        ⋃ j, orbitSet φ {x | ∃ y, y ≠ 0 ∧ ‖y‖ < 2 ∧ c j (0, y) = x} := by
  classical
  -- the feet as a framed link with tubes
  obtain ⟨γ, hγs, hγp, hγd, hγe, fam⟩ := IsFlowTubes.exists_footLink hφ h T hpole
  set τf : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun j p => footTube (foot j) (p.1, squeeze 1 p.2)
  let G : SpatialFramedLink :=
    { toLink := ⟨n, γ, hγs, hγp, hγd, hγe⟩
      framing := fun j => Link.tubeVector τf j
      isFraming := fun j => fam.isFraming_tubeVector j }
  have hG : G.toLink.HasTubeFramings τf G.framingNumber :=
    Link.hasTubeFramings_of_hasPushOffLinking fam fun j => G.hasPushOffLinking_framingNumber j
  have hlt : ∀ z : ℂ, ‖squeeze 1 z‖ < 2 := fun z => (norm_squeeze_lt one_pos _).trans one_lt_two
  have hto : ∀ j p, toSphereThree (τf j p) = foot j (unitPoint p.1, squeeze 1 p.2) :=
    fun j p => toSphereThree_footTube (hpole j) (hlt p.2)
  -- thin tubes about the dotted components miss the feet
  set C : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ j, footTube (foot j) '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun j =>
    ((isCompact_Icc.prod (isCompact_closedBall 0 1)).image_of_continuousOn fun p hp =>
      (T.contDiffAt_footTube hpole hφ h j ((mem_closedBall_zero_iff.1 hp.2).trans_lt
        one_lt_two)).1.continuousAt.continuousWithinAt).isClosed
  have hfC : ∀ j p, τf j p ∈ C := fun j p => by
    refine mem_iUnion.2 ⟨j, (Int.fract p.1, squeeze 1 p.2), ⟨⟨Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 (norm_squeeze_lt one_pos _).le⟩, ?_⟩
    have hper : Periodic (fun t => footTube (foot j) (t, squeeze 1 p.2)) 1 :=
      fun t => by simp [footTube, unitPoint_add_one]
    simpa [τf, Int.self_sub_floor] using hper.sub_int_mul_eq ⌊p.1⌋ (x := p.1)
  have hoff : ∀ i t, U.curve i t ∉ C := by
    intro i t hmem
    obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 hmem
    have hq2 : ‖q.2‖ < 2 := (mem_closedBall_zero_iff.1 hq.2).trans_lt one_lt_two
    refine T.foot_notMem j _ q.2 (norm_unitPoint q.1) hq2 ?_
    rw [← toSphereThree_footTube (hpole j) hq2, he]
    exact mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  choose δ hδ hthin using fun i => hτ.1.exists_thin i hC (hoff i)
  set τd : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun i p => τ i (p.1, squeeze (δ i) p.2)
  have hsep : ∀ i j p q, τd i p ≠ τf j q := fun i j p q e => by
    have hm : τd i p ∈ C := e ▸ hfC j q
    exact hthin i p.1 (squeeze (δ i) p.2) (norm_squeeze_lt (hδ i) _) hm
  have hap : U.IsApart G := fun i j u t e => hsep i j (u, 0) (t, 0) (by
    show τ i (u, squeeze (δ i) 0) = τf j (t, 0)
    rw [squeeze_zero, hτ.1.core, fam.core j t]
    exact e)
  set F := U.join G hap
  have hF : F.toLink.HasTubeFramings (Fin.append τd τf) F.framingNumber :=
    SpatialFramedLink.hasTubeFramings_join hap (hτ.shrink hδ) hG hsep
  set S : Finset (Fin (U.numComponents + n)) :=
    Finset.univ.map (Fin.castAddEmb (n := U.numComponents) n) with hS
  have hSmem : ∀ i : Fin (U.numComponents + n), i ∈ S ↔ ∃ k, Fin.castAdd n k = i := fun i =>
    ⟨fun hi => (Finset.mem_map.1 hi).imp fun k hk => hk.2,
      fun ⟨k, hk⟩ => Finset.mem_map.2 ⟨k, Finset.mem_univ k, hk⟩⟩
  have hnot : ∀ i : {i : Fin (U.numComponents + n) // i ∉ S},
      ∃ j, Fin.natAdd U.numComponents j = i.1 := by
    rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left k => exact absurd ((hSmem _).2 ⟨k, rfl⟩) hi
    | right j => exact ⟨j, rfl⟩
  set Δ' : Fin (U.numComponents + n) → ℂ → EuclideanSpace ℝ (Fin 3) :=
    Fin.append Δ (fun (_ : Fin n) (_ : ℂ) => 0)
  have hcurve : ∀ k, F.curve (Fin.castAdd n k) = U.curve k := fun k => Fin.append_left ..
  have hdisc : ∀ k, Δ' (Fin.castAdd n k) = Δ k := fun k => Fin.append_left ..
  have hball : F.toLink.dottedBall S Δ' = U.toLink.dottedBall Finset.univ Δ := by
    refine congrArg (ball (0 : EuclideanSpace ℝ (Fin 4)) 1 \ ·) (Set.ext fun x => ?_)
    constructor
    · rintro (⟨i, hi, t, r, hr, hx⟩ | ⟨i, hi, z, hz, hx⟩)
      · obtain ⟨k, rfl⟩ := (hSmem i).1 hi
        rw [hcurve] at hx
        exact .inl ⟨k, Finset.mem_univ k, t, r, hr, hx⟩
      · obtain ⟨k, rfl⟩ := (hSmem i).1 hi
        rw [hdisc] at hx
        exact .inr ⟨k, Finset.mem_univ k, z, hz, hx⟩
    · rintro (⟨k, -, t, r, hr, hx⟩ | ⟨k, -, z, hz, hx⟩)
      · exact .inl ⟨Fin.castAdd n k, (hSmem _).2 ⟨k, rfl⟩, t, r, hr, by rw [hcurve]; exact hx⟩
      · exact .inr ⟨Fin.castAdd n k, (hSmem _).2 ⟨k, rfl⟩, z, hz, by rw [hdisc]; exact hx⟩
  set e := totalWeight c κ
  set ψ := stretchedBall φ κ Ψ e
  set σ : {i : Fin (U.numComponents + n) // i ∉ S} → ℂ × ℂ → M :=
    fun i => Fin.append (fun k _ => s k (0, 0)) (fun j => handle φ (c j)) i.1 with hσdef
  have hσ : ∀ (i : {i : Fin (U.numComponents + n) // i ∉ S}) (j : Fin n),
      Fin.natAdd U.numComponents j = i.1 → σ i = handle φ (c j) := fun i j hj => by
    simp [hσdef, ← hj]
  have hes := fun p hp => T.contMDiffAt_totalWeight hφ h (p := p) hp
  have he01 := fun p hp => T.totalWeight_mem_Icc hφ h (p := p) hp
  have hsub : U.toLink.sphereImage ⊆ F.toLink.sphereImage := by
    refine image_mono fun x hx => ?_
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨Fin.castAdd n i, t, congrFun (hcurve i) t⟩
  have hsub' : F.toLink.sphereImageᶜ ⊆ U.toLink.sphereImageᶜ := compl_subset_compl.2 hsub
  set s' : Fin (U.numComponents + n) → ℝ × ℂ → M :=
    Fin.append (fun i p => s i (p.1, squeeze (δ i) p.2)) (fun j => footSolid φ (c j))
  set τ' : Fin (U.numComponents + n) → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := Fin.append τd τf
  have hτl : ∀ k, τ' (Fin.castAdd n k) = τd k := fun k => Fin.append_left ..
  have hτr : ∀ j, τ' (Fin.natAdd U.numComponents j) = τf j := fun j => Fin.append_right ..
  have hsl : ∀ k, s' (Fin.castAdd n k) = fun p => s k (p.1, squeeze (δ k) p.2) :=
    fun k => Fin.append_left ..
  have hsr : ∀ j, s' (Fin.natAdd U.numComponents j) = footSolid φ (c j) :=
    fun j => Fin.append_right ..
  have hcases : ∀ i : Fin (U.numComponents + n),
      (∃ k, Fin.castAdd n k = i) ∨ ∃ j, Fin.natAdd U.numComponents j = i :=
    fun i => Fin.addCases (fun k => .inl ⟨k, rfl⟩) (fun j => .inr ⟨j, rfl⟩) i
  choose g hg using id hnot
  have hgS : Surjective g := fun j => by
    have hj : Fin.natAdd U.numComponents j ∉ S := fun hm => by
      obtain ⟨k, hk⟩ := (hSmem _).1 hm
      have := congrArg Fin.val hk
      simp at this
      omega
    exact ⟨⟨_, hj⟩, Fin.natAdd_injective _ _ (hg ⟨_, hj⟩)⟩
  refine ⟨F, S, τ', Δ', ψ, σ, s', fun i hi => ?_,
    (Finset.card_map _).trans ((Finset.card_univ).trans (Fintype.card_fin _)),
    ⟨e, he01, rfl⟩, ⟨g, hgS, fun i => hσ i (g i) (hg i)⟩, ?_, ?_, hsub, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := (hSmem i).1 hi
    exact (SpatialFramedLink.framingNumber_join_left hap k).trans (hframe k)
  · refine ⟨hF, ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi j hj z hz w hw he => ?_⟩,
      ?_, ?_, ?_, fun i p => ?_, fun i t z r hr => ?_, fun i i' p q he => ?_, fun i p hp => ?_⟩
    · obtain ⟨k, rfl⟩ := (hSmem i).1 hi
      rw [hdisc]
      exact hΔ.smooth k (Finset.mem_univ k)
    · obtain ⟨k, rfl⟩ := (hSmem i).1 hi
      rw [hdisc]
      exact hΔ.immersive k (Finset.mem_univ k)
    · obtain ⟨k, rfl⟩ := (hSmem i).1 hi
      rw [hdisc, hcurve]
      exact hΔ.boundary k (Finset.mem_univ k)
    · obtain ⟨k, rfl⟩ := (hSmem i).1 hi
      obtain ⟨l, rfl⟩ := (hSmem j).1 hj
      rw [hdisc, hdisc] at he
      obtain ⟨rfl, hzw⟩ := hΔ.eq_imp k (Finset.mem_univ k) l (Finset.mem_univ l) z hz w hw he
      exact ⟨rfl, hzw⟩
    · exact hball ▸ fun x hx => h.isLocalDiffeomorphAt_stretchedBall hes he01 hx
    · exact hball ▸ h.injOn_stretchedBall he01
    · exact hball ▸ fun x hx => isPositiveFrame_of_preservesOrientationAt_standard
        (h.preservesOrientationAt_stretchedBall hes he01 hpos hx)
    · obtain ⟨j, hj⟩ := hnot i
      rw [hσ i j hj]
      exact (T.isFlowBox j).isLocalDiffeomorphAt_handle hφ p
    · obtain ⟨j, hj⟩ := hnot i
      have hr0 : (0 : ℝ) < r := one_pos.trans hr
      have hn := norm_mul_unitPoint_of_nonneg hr0.le t
      have hu : r⁻¹ • ((r : ℂ) * unitPoint t) = unitPoint t := by
        rw [← Complex.real_smul, inv_smul_smul₀ hr0.ne']
      rw [hσ i j hj, T.handle_of_one_lt hφ (Ψ := Ψ) j (by rwa [hn]) z, hn, hu, ← hj, hτr, hto,
        squeeze_eq one_pos, one_mul]
    · obtain ⟨j, hj⟩ := hnot i
      obtain ⟨j', hj'⟩ := hnot i'
      rw [hσ i j hj, hσ i' j' hj'] at he
      obtain ⟨rfl, rfl⟩ := T.handle_injective hφ h he
      exact ⟨Subtype.ext (hj.symm.trans hj'), rfl⟩
    · obtain ⟨j, hj⟩ := hnot i
      rw [hball, hσ i j hj]
      exact T.handle_notMem hφ h j hp
  · rw [hball, ← T.image_union_handles hφ h]
    congr 1
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      obtain ⟨j, hj⟩ := hnot i
      exact ⟨j, hσ i j hj ▸ hx⟩
    · rintro ⟨j, hx⟩
      obtain ⟨i, rfl⟩ := hgS j
      exact ⟨i, by rwa [hσ i (g i) (hg i)]⟩
  · have hflow : ∀ j (a : ℝ) p,
        φ a (footSolid φ (c j) p) = boxExtend φ (c j) (boxFlow a (solidPoint p)) := fun j a p =>
      (T.isFlowBox j).flow_boxExtend hφ (solidPoint_mem_boxOrbits p) a
    have hcirc : ∀ j t, footSolid φ (c j) (t, 0) = c j (0, unitPoint t) := fun j t => by
      have hm := solidPoint_mem_boxOrbits (t, 0)
      rw [solidPoint_zero] at hm
      rw [footSolid, solidPoint_zero, (T.isFlowBox j).boxExtend_of_mem hφ hm
        ⟨by simp, (norm_unitPoint t).trans_lt one_lt_two⟩]
    refine ⟨hF.1, fun p hp => hs.exterior_localDiffeomorph p (hsub' hp),
      hs.exterior_injective.mono (prod_mono_right hsub'), fun i q => ?_, fun i t z => ?_,
      fun i t u r hr => ?_, fun i i' t u a he => ?_, fun i t a => ?_⟩
    · obtain ⟨k, rfl⟩ | ⟨j, rfl⟩ := hcases i
      · simp only [hsl]
        have hsq : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℂ) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
            (fun q : ℝ × ℝ × ℂ => (q.1, q.2.1, squeeze (δ k) q.2.2)) q := by
          have hg : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, squeeze (δ k) p.2) :=
            contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)
          refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
            (contDiff_fst.prodMk (hg.comp contDiff_snd)).contMDiff.contMDiffOn (mem_univ q) ?_
          rw [mfderiv_eq_fderiv]
          have hd : HasFDerivAt (fun q : ℝ × ℝ × ℂ => (q.1, q.2.1, squeeze (δ k) q.2.2)) _ q :=
            (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
              (((hg.differentiable (by simp)) q.2).hasFDerivAt.comp q hasFDerivAt_snd)
          rw [hd.fderiv]
          have hb := bijective_differential (isLocalDiffeomorphAt_squeeze (hδ k) q.2) (by simp)
          rw [differential, mfderiv_eq_fderiv] at hb
          exact bijective_id.prodMap hb
        exact hsq.comp (g := fun q : ℝ × ℝ × ℂ => φ q.1 (s k q.2))
          (hg := hs.solid_localDiffeomorph k _)
      · simp only [hsr, hflow]
        exact (isLocalDiffeomorph_boxFlow_solidPoint q).comp (g := boxExtend φ (c j))
          (hg := (T.isFlowBox j).isLocalDiffeomorphAt_boxExtend hφ
            (boxFlow_mem_boxOrbits (solidPoint_mem_boxOrbits _) _))
    · obtain ⟨k, rfl⟩ | ⟨j, rfl⟩ := hcases i
      · simp only [hsl, hs.solid_periodic]
      · simp [hsr, footSolid, solidPoint, unitPoint_add_one]
    · obtain ⟨k, rfl⟩ | ⟨j, rfl⟩ := hcases i
      · simp only [hsl, hτl, τd]
        have hsq : ∀ v : ℝ, squeeze (δ k) ((r : ℂ) * unitPoint v) =
            ((δ k * (√(1 + r ^ 2))⁻¹ * r : ℝ) : ℂ) * unitPoint v := fun v => by
          rw [squeeze_eq (hδ k), norm_mul_unitPoint_of_nonneg hr.le]
          simp [Complex.real_smul, mul_assoc]
        simp only [hsq]
        exact hs.gluing k t u _ (mul_pos (mul_pos (hδ k) (by positivity)) hr)
      · simp only [hsr, hτr, hto, squeeze_eq one_pos, one_mul,
          norm_mul_unitPoint_of_nonneg hr.le]
        have h0 : (solidPoint (t, (r : ℂ) * unitPoint u)).1 ≠ 0 := norm_pos_iff.1
          ((norm_mul_unitPoint_of_nonneg hr.le u).symm ▸ hr)
        refine ⟨-Real.log r, (T.boxExtend_eq_orbit hφ (solidPoint_mem_boxOrbits _) h0).2.trans ?_⟩
        simp only [solidPoint, norm_mul_unitPoint_of_nonneg hr.le]
        rw [← Complex.real_smul, ← Complex.real_smul, inv_smul_smul₀ hr.ne', smul_comm r]
    · obtain ⟨k, rfl⟩ | ⟨j, rfl⟩ := hcases i <;> obtain ⟨l, rfl⟩ | ⟨l, rfl⟩ := hcases i'
      · simp only [hsl, squeeze_zero] at he
        obtain ⟨ha, rfl, hk⟩ := hs.core_eq_imp k l t u a he
        exact ⟨ha, rfl, hk⟩
      · simp only [hsl, hsr, squeeze_zero, hcirc] at he
        refine (hcore k t l _ ((norm_unitPoint u).trans_lt one_lt_two) (-a) ?_).elim
        rw [← he, hφ.neg_apply]
      · simp only [hsl, hsr, squeeze_zero, hcirc] at he
        exact (hcore l u j _ ((norm_unitPoint t).trans_lt one_lt_two) a he).elim
      · simp only [hsr, hflow] at he
        obtain ⟨rfl, hq⟩ := T.boxExtend_injective hφ h
          (boxFlow_mem_boxOrbits (solidPoint_mem_boxOrbits _) _) (solidPoint_mem_boxOrbits _) he
        simp only [solidPoint_zero, boxFlow_apply, Prod.mk.injEq] at hq
        have hn := congrArg norm hq.2
        rw [norm_smul, norm_unitPoint, norm_unitPoint, mul_one,
          Real.norm_of_nonneg (Real.exp_pos _).le] at hn
        obtain rfl : a = 0 := by simpa using hn
        simp only [Real.exp_zero, one_smul] at hq
        exact ⟨rfl, rfl, exists_int_of_unitPoint_eq hq.2⟩
    · obtain ⟨k, rfl⟩ | ⟨j, rfl⟩ := hcases i
      · simp only [hsl, squeeze_zero]
        exact fun hm => hs.core_notMem k t a (image_mono hsub' hm)
      · simp only [hsr, hflow, solidPoint_zero, boxFlow_apply, smul_zero]
        rintro ⟨p, hp, he⟩
        exact (T.boxExtend_zero_notMem hφ j _).2 p (hsub' hp) 0
          (by rw [hφ.map_zero]; exact he.symm)
  · have hcirc : ∀ j t, footSolid φ (c j) (t, 0) = c j (0, unitPoint t) := fun j t => by
      have hm := solidPoint_mem_boxOrbits (t, 0)
      rw [solidPoint_zero] at hm
      rw [footSolid, solidPoint_zero, (T.isFlowBox j).boxExtend_of_mem hφ hm
        ⟨by simp, (norm_unitPoint t).trans_lt one_lt_two⟩]
    have hfoot : ∀ j t, toSphereThree (F.curve (Fin.natAdd U.numComponents j) t) =
        foot j (unitPoint t, 0) := fun j t => by
      rw [show F.curve (Fin.natAdd U.numComponents j) = γ j from Fin.append_right ..,
        show γ j t = τf j (t, 0) from (fam.core j t).symm, hto, squeeze_zero]
    refine T.surgeryOrbits_feet hφ h (A := ⋃ i, range fun t => s i (t, 0)) (fun p => ⟨?_, ?_⟩)
      (Set.ext fun x => ⟨?_, ?_⟩) ?_
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨k, rfl⟩ | ⟨j, rfl⟩ := hcases i
      · exact .inl ⟨_, mem_iUnion.2 ⟨k, t, (congrFun (hcurve k) t).symm⟩, rfl⟩
      · exact .inr ⟨j, t, (hfoot j t).symm⟩
    · rintro (hp | ⟨j, t, rfl⟩)
      · exact hsub hp
      · exact ⟨_, mem_iUnion.2 ⟨Fin.natAdd U.numComponents j, t, rfl⟩, hfoot j t⟩
    · intro hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨k, rfl⟩ | ⟨j, rfl⟩ := hcases i
      · exact .inl (mem_iUnion.2 ⟨k, t, by simp [hsl, squeeze_zero]⟩)
      · exact .inr (mem_iUnion.2 ⟨j, t, by simp [hsr, hcirc]⟩)
    · rintro (hx | hx) <;> obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
      · exact mem_iUnion.2 ⟨Fin.castAdd n k, t, by simp [hsl, squeeze_zero]⟩
      · exact mem_iUnion.2 ⟨Fin.natAdd U.numComponents k, t, by simp [hsr, hcirc]⟩
    · intro x hx a
      obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
      exact hs.core_notMem k t a

end Canon.FlowHandle

end
