import Canon.Bridge.Proofs.CGP.Torsion.GluingMap
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.DirectedTube
import Canon.Bridge.Proofs.Surgery.AlongExchange
import Canon.Export.CGP.SurgeryData
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgerySplit
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DipoleExchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes

/-!
# Surgery exchanges and surgery maps

A surgery exchange cuts a 3-manifold along solid tori and puts them back with the two circle factors
exchanged. This is the integral surgery of the library: the surgery maps with the coefficients
`0 / 1` along a tube are the exchanges along its solid tori, read with period one.

## Main results

* `Published3.Links.isSurgeryMap_iff_isSurgeryExchange`: surgery along a given tube.
* `Published3.Links.exists_isSurgeryExchange_iff`: surgery along some tube.
* `Published3.Links.isSurgeryAlong_iff_isSurgeryExchange`: surgery on a framed link of the 3-sphere.
-/

noncomputable section

open Set Function Filter Canon
open scoped Manifold ContDiff Topology Real

namespace Published3.Links

/-- The coordinates `(t, w) ↦ (-2πt, w exp (2πist))` of a solid torus: its core runs backwards with
period `2π`, and its discs turn `s` times. -/
def backTurn (s : ℤ) : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ ℝ × ℂ where
  toFun p := (-(2 * π) * p.1, p.2 * unitPoint (s * p.1))
  invFun p := (-(2 * π)⁻¹ * p.1, p.2 * unitPoint (s * ((2 * π)⁻¹ * p.1)))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · simp only
      field_simp
    · simp only
      rw [mul_assoc, ← unitPoint_add]
      have : (s * p.1 + s * ((2 * π)⁻¹ * (-(2 * π) * p.1)) : ℝ) = 0 := by field_simp; ring
      rw [this]
      simp [unitPoint]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp only
      field_simp
    · simp only
      rw [mul_assoc, ← unitPoint_add]
      have : (s * ((2 * π)⁻¹ * p.1) + s * (-(2 * π)⁻¹ * p.1) : ℝ) = 0 := by ring
      rw [this]
      simp [unitPoint]
  contMDiff_toFun := by
    refine ContDiff.contMDiff ((contDiff_const.mul contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_unitPoint.comp (contDiff_const.mul contDiff_fst))))
  contMDiff_invFun := by
    refine ContDiff.contMDiff ((contDiff_const.mul contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_unitPoint.comp
        (contDiff_const.mul (contDiff_const.mul contDiff_fst)))))

/-- The coordinates of a point. -/
theorem backTurn_apply (s : ℤ) (p : ℝ × ℂ) :
    backTurn s p = (-(2 * π) * p.1, p.2 * unitPoint (s * p.1)) := rfl

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {n : ℕ} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}

/-- The cores of the tubes of period one are the points of the link. -/
theorem mem_tubeCores_periodOne_iff {x : Y} :
    x ∈ tubeCores T.periodOne ↔ x ∉ L.complement := by
  rw [Knot.Link.mem_complement]
  push Not
  simp only [tubeCores, mem_iUnion, mem_range, Knot.Tube.periodOne_apply, T.core]
  refine exists_congr fun i => ⟨fun ⟨t, h⟩ => ⟨_, h⟩, fun ⟨t, h⟩ => ⟨(2 * π)⁻¹ * t, ?_⟩⟩
  rwa [mul_inv_cancel_left₀ (by positivity)]

/-- Polar coordinates of a disc, through the exponential function. -/
theorem exp_log_add {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    Complex.exp ((Real.log ρ : ℂ) + ((2 * π * t : ℝ) : ℂ) * Complex.I) = ρ * unitPoint t := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, unitPoint_eq_exp]

variable [IsManifold (𝓡 3) ∞ Y] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oY : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓡 3) M} {g : Y → M}

/-- A surgery map with the coefficients `0 / 1` is an exchange along the tubes of period one. -/
theorem exists_isSurgeryExchange_of_isSurgeryMap (hg : Manifold3.IsSurgeryMap oY T 0 1 oM g) :
    ∃ σ : Fin n → ℝ × ℂ → M, IsSurgeryExchange oY.toOther oM.toOther T.periodOne σ g := by
  have hat := fun x (hx : x ∈ L.complement) => hg.contMDiffAt_preservesAt hx
  have hinjg := hg.injOn
  obtain ⟨hT2, hT, h, r, s, -, -, -, hh, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  have hr : ∀ i, (r i : ℝ) = -1 := fun i => by
    have := hdet i
    simp only [Pi.zero_apply, Pi.one_apply] at this
    have : r i = -1 := by omega
    rw [this]
    norm_num
  set σ : Fin n → ℝ × ℂ → M := fun i p => h i (backTurn (s i) p) with hσ
  have hoff : ∀ i (t : ℝ) (w : ℂ), w ≠ 0 → T.periodOne i (t, w) ∈ L.complement := by
    intro i t w hw
    rw [← not_not (a := _ ∈ L.complement), ← mem_tubeCores_periodOne_iff]
    intro hm
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
    exact hw (T.injective hu).2.1.symm
  have hpol : ∀ {ρ : ℝ} (t : ℝ), 0 < ρ → (ρ : ℂ) * unitPoint t ≠ 0 := fun t hρ =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Circle.coe_ne_zero _)
  have hex : ∀ i t u, ∀ ρ : ℝ, 0 < ρ →
      σ i (t, ρ * unitPoint u) = g (T.periodOne i (u, ρ * unitPoint t)) := by
    intro i t u ρ hρ
    refine Eq.symm ((hglue i ⟨_, hoff i u _ (hpol t hρ)⟩ (-(2 * π) * t) (Real.log ρ)
      (2 * π * (u + s i * t)) ?_).trans ?_)
    · show T i (2 * π * u, ρ * unitPoint t) = _
      rw [← exp_log_add hρ t]
      refine congrArg (T i) (Prod.ext ?_ (congrArg Complex.exp ?_))
      · simp only [Pi.one_apply, Int.cast_one]
        ring
      · simp only [Pi.zero_apply, Int.cast_zero, hr]
        congr 3
        ring
    · rw [exp_log_add hρ, hσ]
      simp only [backTurn_apply]
      rw [unitPoint_add, mul_assoc]
  have hσc : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) := fun i p => by
    refine ((backTurn (s i)).isLocalDiffeomorph p).comp _ _ ?_
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hh i y)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i _))
  have hper : ∀ i t z, σ i (t + 1, z) = σ i (t, z) := by
    intro i t
    have hd : Dense {z : ℂ | z ≠ 0} := dense_compl_singleton 0
    have h1 : ∀ u : ℝ, Continuous fun z : ℂ => σ i (u, z) := fun u =>
      (hσc i).contMDiff.continuous.comp (by fun_prop)
    refine fun z => congrFun ((h1 (t + 1)).ext_on hd (h1 t) fun z hz => ?_) z
    obtain ⟨ρ, u, hρ, rfl⟩ := exists_eq_mul_unitPoint hz
    simp only
    rw [hex i _ u ρ hρ, hex i _ u ρ hρ, unitPoint_add_one]
  have hcoreσ : ∀ i t, σ i (t, 0) = h i (-(2 * π) * t, 0) := fun i t => by simp [hσ, backTurn_apply]
  refine ⟨σ, T.isTubeSystem_periodOne, ⟨hσc, hper, fun i j p q e => ?_⟩, fun x hx => ?_,
    fun x hx y hy e => hinjg (not_not.1 (mem_tubeCores_periodOne_iff.not.1 hx))
      (not_not.1 (mem_tubeCores_periodOne_iff.not.1 hy)) e, ?_, fun x hx => ?_, hex⟩
  · obtain ⟨hij, hw, k, hk⟩ := hinj _ _ _ _ _ _ e
    subst hij
    have hk' : q.1 = p.1 + k := by
      refine mul_left_cancel₀ (by positivity : 2 * π ≠ 0) ?_
      linear_combination hk
    refine ⟨rfl, ?_, k, hk'⟩
    have hu : unitPoint (s i * q.1) = unitPoint (s i * p.1) := by
      rw [hk', mul_add, ← Int.cast_mul, Dipole.unitPoint_add_int]
    rw [hu] at hw
    exact mul_right_cancel₀ (Circle.coe_ne_zero _) hw
  · have hx' := not_not.1 (mem_tubeCores_periodOne_iff.not.1 hx)
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.mem_of_superset (L.complement.isOpen.mem_nhds hx') fun y hy => (hat y hy).1)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hat x hx').2)
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩ hm
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
      refine hcore i (-(2 * π) * t) ⟨⟨x, not_not.1 (mem_tubeCores_periodOne_iff.not.1 hx)⟩, ?_⟩
      rw [← hcoreσ]
      exact ht.symm
    · rcases hcov.ge (mem_univ y) with ⟨x, rfl⟩ | hm
      · exact ⟨x, mem_tubeCores_periodOne_iff.not.2 (not_not.2 x.2), rfl⟩
      · obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hm
        obtain ⟨⟨t, z⟩, rfl⟩ := (backTurn (s i)).surjective q
        have hz : z ≠ 0 := by
          rintro rfl
          exact hy (mem_iUnion.2 ⟨i, t, rfl⟩)
        obtain ⟨ρ, u, hρ, rfl⟩ := exists_eq_mul_unitPoint hz
        exact ⟨_, mem_tubeCores_periodOne_iff.not.2 (not_not.2 (hoff i u _ (hpol t hρ))),
          (hex i t u ρ hρ).symm⟩
  · exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1
      (hat x (not_not.1 (mem_tubeCores_periodOne_iff.not.1 hx))).2

/-- The coordinates `(t, w) ↦ (c t, w)` of a solid torus. -/
def coreScale (c : ℝ) (hc : c ≠ 0) : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)

/-- The coordinates of a point. -/
theorem coreScale_apply (c : ℝ) (hc : c ≠ 0) (p : ℝ × ℂ) : coreScale c hc p = (c * p.1, p.2) := rfl

/-- The determinant of the change of coordinates. -/
theorem det_coreScale (c : ℝ) (hc : c ≠ 0) :
    LinearMap.det (coreScale c hc : ℝ × ℂ →L[ℝ] ℝ × ℂ).toLinearMap = c := by
  rw [← LinearMap.det_toMatrix SolidTorus.coverBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, SolidTorus.coverBasis, coreScale_apply]

/-- Running the core faster keeps the orientation of the solid torus. -/
theorem preservesOrientationAt_coreScale {c : ℝ} (hc : 0 < c) (p : ℝ × ℂ) :
    PreservesOrientationAt SolidTorus.coverManifoldOrientation SolidTorus.coverManifoldOrientation
      (coreScale c hc.ne') p := by
  have hd : differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (coreScale c hc.ne') p =
      (coreScale c hc.ne' : ℝ × ℂ →L[ℝ] ℝ × ℂ) :=
    mfderiv_eq_fderiv.trans (coreScale c hc.ne').fderiv
  show PreservesOrientation _ SolidTorus.coverOrientation SolidTorus.coverOrientation
  rw [hd]
  exact (preservesOrientation_self_iff_det_pos _ _).2 (hc.trans_eq (det_coreScale c hc.ne').symm)

omit [T2Space Y] in
/-- A tube preserves orientation exactly when its tubes of period one do. -/
theorem preservesOrientation_iff_periodOne :
    T.PreservesOrientation oY ↔ ∀ i p,
      PreservesOrientationAt SolidTorus.coverManifoldOrientation oY.toOther (T.periodOne i) p := by
  refine forall_congr' fun i => ⟨fun h p => ?_, fun h p => ?_⟩
  · exact ((SpatialFramedLink.preservesAt_cover_iff _ _ _).1 (h _)).comp
      (preservesOrientationAt_coreScale Real.two_pi_pos p)
      ((T.contMDiff_self i).mdifferentiableAt (by simp))
      (coreScale (2 * π) Real.two_pi_pos.ne').differentiableAt.mdifferentiableAt
  · have hT : T i = T.periodOne i ∘ coreScale (2 * π)⁻¹ (inv_ne_zero Real.two_pi_pos.ne') :=
      funext fun q => by
        rw [comp_apply, coreScale_apply, T.periodOne_apply, mul_inv_cancel_left₀ (by positivity)]
    rw [SpatialFramedLink.preservesAt_cover_iff, hT]
    exact (h _).comp (preservesOrientationAt_coreScale (inv_pos.2 Real.two_pi_pos) p)
      ((T.isTubeSystem_periodOne.isLocalDiffeomorph i _).mdifferentiableAt (by simp))
      (coreScale (2 * π)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')).differentiableAt.mdifferentiableAt

/-- An exchange along the tubes of period one of a tube that preserves orientation is a surgery map
with the coefficients `0 / 1`. -/
theorem isSurgeryMap_of_isSurgeryExchange [T2Space M] (hT : T.PreservesOrientation oY)
    {σ : Fin n → ℝ × ℂ → M}
    (h : IsSurgeryExchange oY.toOther oM.toOther T.periodOne σ g) :
    Manifold3.IsSurgeryMap oY T 0 1 oM g := by
  have hc : -(2 * π)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero Real.two_pi_pos.ne')
  have hoff : ∀ x, x ∈ L.complement → x ∉ tubeCores T.periodOne := fun x hx =>
    mem_tubeCores_periodOne_iff.not.2 (not_not.2 hx)
  have hsolid := h.target_tubes.isLocalDiffeomorph
  obtain ⟨h1, h2, h3⟩ := Manifold3.isOpenEmbedding_of_preservesAt (oY := oY) (oM := oM)
    (U := L.complement) (f := g)
    (fun x hx => (h.isLocalDiffeomorphAt x (hoff x hx)).contMDiffAt)
    (fun x hx => (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2
      (h.preservesOrientation x (hoff x hx)))
    (fun x hx y hy e => h.injOn (hoff x hx) (hoff y hy) e)
  refine ⟨inferInstance, hT, fun i p => σ i (coreScale _ hc p), fun _ => -1, 0, h1, h2, h3,
    fun i => (hsolid i).contMDiff.comp (coreScale _ hc).toDiffeomorph.contMDiff, fun i p => ?_, ?_,
    fun i => by simp, fun i y t u θ hy => ?_, fun i j t t' w w' e => ?_, fun i t => ?_⟩
  · rw [SpatialFramedLink.preservesAt_cover_iff]
    have h4 := preservesOrientationAt_neg_neg_iff.2
      (h.negative_of_positive (preservesOrientation_iff_periodOne.1 hT i) (coreScale _ hc p))
    rw [neg_neg] at h4
    exact h4.comp (preservesOrientationAt_neg_cover (by
        rw [det_coreScale]
        exact neg_neg_of_pos (inv_pos.2 Real.two_pi_pos)) p)
      ((hsolid i _).mdifferentiableAt (by simp)) (coreScale _ hc).differentiableAt.mdifferentiableAt
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ tubeCores σ
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      refine Or.inr (mem_iUnion.2 ⟨i, (coreScale _ hc).symm (t, 0), ?_⟩)
      simp
    · obtain ⟨y, hy, rfl⟩ := h.image_compl.ge hx
      exact Or.inl ⟨⟨y, not_not.1 (mem_tubeCores_periodOne_iff.not.1 hy)⟩, rfl⟩
  · have hexp : ∀ a : ℝ, Complex.exp ((u : ℂ) + (a : ℂ) * Complex.I) =
        (Real.exp u : ℂ) * unitPoint ((2 * π)⁻¹ * a) := fun a => by
      rw [← exp_log_add (Real.exp_pos u), Real.log_exp, mul_inv_cancel_left₀ (by positivity)]
    simp only [Pi.zero_apply, Pi.one_apply, Int.cast_zero, Int.cast_one, zero_mul, zero_add,
      one_mul, add_zero, Int.cast_neg, neg_mul, hexp] at hy
    simp only [coreScale_apply, hexp]
    rw [h.exchange i (-(2 * π)⁻¹ * t) ((2 * π)⁻¹ * θ) _ (Real.exp_pos u), hy, T.periodOne_apply,
      mul_inv_cancel_left₀ (by positivity), show -(2 * π)⁻¹ * t = (2 * π)⁻¹ * -t by ring]
  · obtain ⟨hij, hw, k, hk⟩ := h.target_tubes.eq_imp i j _ _ e
    refine ⟨hij, hw, k, ?_⟩
    simp only [coreScale_apply] at hk
    field_simp at hk
    linarith
  · rintro ⟨y, hy⟩
    have hm : g y ∈ tubeCores σ := mem_iUnion.2 ⟨i, _, hy.symm⟩
    exact h.image_compl.le ⟨_, hoff y y.2, rfl⟩ hm

/-- Every system of tubes of period one is that of a tube of the link of its cores. -/
theorem exists_periodOne_eq {τ : Fin n → ℝ × ℂ → Y} (h : IsTubeSystem τ) :
    ∃ (K : Knot.Link (𝓡 3) Y n) (S : Knot.Tube K), S.periodOne = τ := by
  let A : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (Complex.conjCLE.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)))
  have hA : IsTubeSystem fun i => τ i ∘ A :=
    { isLocalDiffeomorph := fun i p =>
        (A.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (h.isLocalDiffeomorph i _)
      periodic := fun i t z => h.periodic i t _
      eq_imp := fun i j p q e => by
        obtain ⟨hij, hz, hk⟩ := h.eq_imp i j _ _ e
        exact ⟨hij, (starRingEnd ℂ).injective
          (smul_right_injective ℂ (two_ne_zero (α := ℝ)) hz), hk⟩ }
  obtain ⟨K, S, hS, -⟩ := hA.exists_directedTube
  refine ⟨K, S, funext fun i => funext fun ⟨t, w⟩ => ?_⟩
  rw [S.periodOne_apply, hS, directedChange_apply]
  refine congrArg (τ i) (Prod.ext (inv_mul_cancel_left₀ Real.two_pi_pos.ne' t) ?_)
  show (2 : ℝ) • starRingEnd ℂ (((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ w) = w
  rw [map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul]
  norm_num

/-- **Surgery maps with the coefficients `0 / 1` are surgery exchanges**: into a Hausdorff manifold,
and along the tubes of period one of a tube that preserves orientation. -/
theorem isSurgeryMap_iff_isSurgeryExchange :
    Manifold3.IsSurgeryMap oY T 0 1 oM g ↔ T2Space M ∧ T.PreservesOrientation oY ∧
      ∃ σ, IsSurgeryExchange oY.toOther oM.toOther T.periodOne σ g := by
  refine ⟨fun h => ⟨h.1, h.2.1, exists_isSurgeryExchange_of_isSurgeryMap h⟩, ?_⟩
  rintro ⟨_, hT, σ, h⟩
  exact isSurgeryMap_of_isSurgeryExchange hT h

/-- A map between Hausdorff manifolds is an exchange along some tubes exactly when it is a surgery
map with the coefficients `0 / 1` along some tube of a link. -/
theorem exists_isSurgeryExchange_iff [T2Space M] :
    (∃ (τ : Fin n → ℝ × ℂ → Y) (σ : Fin n → ℝ × ℂ → M),
        IsSurgeryExchange oY.toOther oM.toOther τ σ g) ↔
      ∃ (K : Knot.Link (𝓡 3) Y n) (S : Knot.Tube K), Manifold3.IsSurgeryMap oY S 0 1 oM g := by
  constructor
  · rintro ⟨τ, σ, h⟩
    obtain ⟨τ', σ', h', hpos, -⟩ := h.exists_positive
    obtain ⟨K, S, rfl⟩ := exists_periodOne_eq h'.source_tubes
    exact ⟨K, S, isSurgeryMap_of_isSurgeryExchange (preservesOrientation_iff_periodOne.2 hpos) h'⟩
  · rintro ⟨K, S, h⟩
    exact ⟨_, exists_isSurgeryExchange_of_isSurgeryMap h⟩

/-- **Surgery on a framed link of the 3-sphere is an exchange**: the map `g` exhibits surgery on the
link through a tube exactly when the parallels of the tube have the framings as linking numbers and
`g` is an exchange along the tubes of period one. -/
theorem isSurgeryAlong_iff_isSurgeryExchange
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {S : Knot.Tube K.toLink} {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} :
    Export.IsSurgeryAlong K S oM f ↔
      (∀ i, (S.corePair i).sphereLinkingNumber 0 1 = K.framing i) ∧ T2Space M ∧
        S.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        ∃ σ, IsSurgeryExchange (ManifoldOrientation.sphere 3) oM.toOther S.periodOne σ f := by
  rw [Export.IsSurgeryAlong, isSurgeryMap_iff_isSurgeryExchange, Manifold.toOther_sphereOrientation]

end Published3.Links
