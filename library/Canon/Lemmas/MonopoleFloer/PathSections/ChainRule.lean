/-
The chain rule for smooth functions of paths on the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.PathSections.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Quotient

/-!
# The chain rule for functions of paths

A smooth function of paths has along a smooth family of paths the derivative that it has along the
velocity of the family.

## Main definition

* `MonopoleFloer.familyVelocity Γ x v`: the velocity of a family of paths.

## Main results

* `MonopoleFloer.IsPathFunction.contDiffAt`: smoothness near one parameter.
* `MonopoleFloer.IsBasepointSection.isPathSection`: the sections over the slice at time zero.
* `MonopoleFloer.IsPathFunction.fderiv_apply`: the chain rule.
* `MonopoleFloer.IsPathFunction.pathDeriv_add_smul`: the derivative is linear in the variation.
* `MonopoleFloer.IsPathSection.pathDeriv_gaugeDirection`: the derivative of a section along an
  infinitesimal gauge transformation.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul imQCLM imQCLM_apply)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {k : ℕ} {Γ : (Fin k → ℝ) → ℝ → BlownUp Y} {γ : ℝ → BlownUp Y}
  {U : Set (ℝ → BlownUp Y)} {F : (ℝ → BlownUp Y) → ℂ}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The members of a smooth family of paths are smooth. -/
theorem IsSmoothPathFamily.isSmoothTangentPath (hΓ : IsSmoothPathFamily Γ) (x : Fin k → ℝ) :
    IsSmoothTangentPath (coordinates (Γ x)) :=
  ⟨isSmoothFamily_comp hΓ.1 (contDiff_prodMk_right x), hΓ.2.comp (contDiff_prodMk_right x)⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A smooth function of the paths in `U` is smooth along smooth families near each parameter whose
path lies in `U`. -/
theorem IsPathFunction.contDiffAt (hF : IsPathFunction U F) (hΓ : IsSmoothPathFamily Γ)
    {x : Fin k → ℝ} (hx : Γ x ∈ U) : ContDiffAt ℝ ∞ (fun x => F (Γ x)) x := by
  obtain ⟨r, hr, hr0⟩ := Metric.isOpen_iff.1 (hF.isOpen hΓ) x hx
  -- near `x` nothing changes if the parameters are kept in the ball
  let g : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  set κ : (Fin k → ℝ) → Fin k → ℝ := fun w => x + g w • (w - x) with hκ
  have hκs : ContDiff ℝ ∞ fun z : (Fin k → ℝ) × ℝ => (κ z.1, z.2) :=
    ((contDiff_const.add (g.contDiff.smul (contDiff_id.sub contDiff_const))).comp
      contDiff_fst).prodMk contDiff_snd
  have hκr (w : Fin k → ℝ) : κ w ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, hκ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg g.nonneg]
    by_cases hw : ‖w - x‖ < r / 2
    · exact (mul_le_of_le_one_left (norm_nonneg _) g.le_one).trans_lt (by linarith)
    · rw [g.zero_of_le_dist (by rwa [dist_eq_norm, ← not_lt]), zero_mul]
      exact hr
  have h1 := hF.contDiff (Γ := fun w => Γ (κ w)) ⟨isSmoothFamily_comp hΓ.1 hκs, hΓ.2.comp hκs⟩
    fun w => hr0 (hκr w)
  refine h1.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [g.eventuallyEq_one] with w hw
  simp [hκ, hw]

/-- The sections over the slice at time zero are sections over all paths. -/
theorem IsBasepointSection.isPathSection {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {p : Y} {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) p σ) :
    IsPathSection he u univ p fun γ => σ (γ 0) where
  isOpen _ := isOpen_univ
  contDiff {k Γ} hΓ _ := hσ.2 k (fun x => Γ x 0)
    ⟨isSmoothFamily_comp hΓ.1 (contDiff_prodMk_left 0), hΓ.2.comp (contDiff_prodMk_left 0)⟩
  apply_gauge hγ hg := hσ.1 _ _ hg (isSmoothField_slice hγ.1 0)

/-- The velocity of the family `Γ` of paths at the parameter `x` in the direction `v`. -/
def familyVelocity (Γ : (Fin k → ℝ) → ℝ → BlownUp Y) (x v : Fin k → ℝ) (t : ℝ) : Tangent Y :=
  tangentTimeDeriv (coordinates fun s : ℝ => Γ (x + s • v) t) 0

/-- **Hadamard's lemma** for a smooth family of paths along a line of parameters. -/
private theorem IsSmoothPathFamily.exists_quotient (hΓ : IsSmoothPathFamily Γ) (x v : Fin k → ℝ) :
    ∃ W : ℝ × ℝ → Tangent Y, (IsSmoothFamily (fun z => ((W z).1, (W z).2.2)) ∧
      ContDiff ℝ ∞ fun z => (W z).2.1) ∧ (∀ s t, Γ (x + s • v) t = (Γ x t).move s (W (s, t))) ∧
        ∀ t, W (0, t) = familyVelocity Γ x v t := by
  have hl : ContDiff ℝ ∞ fun z : ℝ × ℝ => (x + z.1 • v, z.2) :=
    (contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd
  have hl' : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) (𝓘(ℝ, (Fin k → ℝ) × ℝ).prod (𝓡 3)) ∞
      fun z : ℝ × (ℝ × Y) => ((x + z.1 • v, z.2.1), z.2.2) :=
    (hl.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  obtain ⟨a, ha, ha'⟩ := FurtherProofs.MonopoleKnot.exists_quotient (hΓ.1.1.comp hl')
  obtain ⟨ψ, hψ, hψ'⟩ := FurtherProofs.MonopoleKnot.exists_quotient (hΓ.1.2.comp hl')
  obtain ⟨r, hr, hr'⟩ := FurtherProofs.MonopoleKnot.exists_quotient
    ((hΓ.2.comp hl).contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at hr
  have ha1 (s t : ℝ) (y : Y) :
      (Γ (x + s • v) t).form y = (Γ (x + (0 : ℝ) • v) t).form y + s • a (s, t, y) := ha' s (t, y)
  have hψ1 (s t : ℝ) (y : Y) :
      (Γ (x + s • v) t).spinor y = (Γ (x + (0 : ℝ) • v) t).spinor y + s • ψ (s, t, y) :=
    hψ' s (t, y)
  have hr1 (s t : ℝ) : (Γ (x + s • v) t).radius = (Γ (x + (0 : ℝ) • v) t).radius + s • r (s, t) :=
    hr' s t
  -- the difference quotients at the parameter zero are the velocity
  have key {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : ℝ → V}
      (h : ∀ s, f s = f 0 + s • g s) (hg : ContDiff ℝ ∞ g) : g 0 = deriv f 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul
      (hg.differentiable (by simp) 0).hasDerivAt).const_add (f 0)
    simpa using (h1.congr_of_eventuallyEq (.of_forall h)).deriv.symm
  have hp : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) ∞
      fun z : (ℝ × ℝ) × Y => (z.1.1, (z.1.2, z.2)) :=
    (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨fun z => (fun y => a (z.1, z.2, y), r z, fun y => ψ (z.1, z.2, y)),
    ⟨⟨ha.comp hp, hψ.comp hp⟩, hr⟩, fun s t => ?_, fun t => ?_⟩
  · exact BlownUp.ext (funext fun y => by simp [ha1 s, BlownUp.move])
      (by simp [hr1 s, BlownUp.move]) (funext fun y => by simp [hψ1 s, BlownUp.move])
  · refine Prod.ext (funext₂ fun y i => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · have h1 : ContDiff ℝ ∞ fun s => a (s, t, y) :=
        (ha.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
      exact key (f := fun s => (Γ (x + s • v) t).form y i) (g := fun s => a (s, t, y) i)
        (fun s => congrFun (ha1 s t y) i) (contDiff_pi.1 h1 i)
    · exact key (f := fun s => (Γ (x + s • v) t).radius) (g := fun s => r (s, t)) (fun s => hr1 s t)
        (hr.comp (contDiff_prodMk_left t))
    · exact key (f := fun s => (Γ (x + s • v) t).spinor y) (g := fun s => ψ (s, t, y))
        (fun s => hψ1 s t y) (hψ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff

/-- The velocity of a smooth family of paths is a smooth path of variations. -/
theorem IsSmoothPathFamily.isSmoothTangentPath_familyVelocity (hΓ : IsSmoothPathFamily Γ)
    (x v : Fin k → ℝ) : IsSmoothTangentPath (familyVelocity Γ x v) := by
  obtain ⟨W, hW, -, hW0⟩ := hΓ.exists_quotient x v
  rw [← funext hW0]
  exact ⟨isSmoothFamily_comp hW.1 (contDiff_prodMk_right 0), hW.2.comp (contDiff_prodMk_right 0)⟩

/-- **The chain rule.**  Along a smooth family of paths a smooth function of paths has the
derivative that it has along the velocity of the family. -/
theorem IsPathFunction.fderiv_apply (hF : IsPathFunction U F) (hΓ : IsSmoothPathFamily Γ)
    {x : Fin k → ℝ} (hx : Γ x ∈ U) (v : Fin k → ℝ) :
    fderiv ℝ (fun x => F (Γ x)) x v = pathDeriv F (Γ x) (familyVelocity Γ x v) := by
  obtain ⟨W, hW, hΓW, hW0⟩ := hΓ.exists_quotient x v
  set C : (Fin 2 → ℝ) → ℝ → BlownUp Y := fun z t => (Γ x t).move (z 0) (W (z 1, t)) with hC
  have hCs : IsSmoothPathFamily C := by
    have hp (i : Fin 2) : ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × ℝ => z.1 i :=
      (contDiff_apply ℝ ℝ i).comp contDiff_fst
    have hx' : ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × ℝ => (x, z.2) :=
      contDiff_const.prodMk contDiff_snd
    exact ⟨isSmoothFamily_add (isSmoothFamily_comp hΓ.1 hx') (isSmoothFamily_smul
      (isSmoothFamily_comp hW.1 ((hp 1).prodMk contDiff_snd)) (hp 0)),
      (hΓ.2.comp hx').add ((hp 0).mul (hW.2.comp ((hp 1).prodMk contDiff_snd)))⟩
  have e0 : C 0 = Γ x := by simp [hC, BlownUp.move]
  have h1 := hasDerivAt_diagonal ((hF.contDiffAt hCs (e0.symm ▸ hx)).differentiableAt (by simp))
    fun s => by simp [hC, BlownUp.move]
  have e1 (s : ℝ) : C ![s, s] = Γ (x + s • v) := funext fun t => (hΓW s t).symm
  have e2 (s : ℝ) : C ![s, 0] = fun t => (Γ x t).move s (familyVelocity Γ x v t) :=
    funext fun t => congrArg (BlownUp.move (Γ x t) s) (hW0 t)
  simp only [e1, e2] at h1
  rw [← ((hF.contDiffAt hΓ hx).differentiableAt (by simp)).lineDeriv_eq_fderiv]
  exact h1.deriv

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative of a smooth function of paths is linear in the variation. -/
theorem IsPathFunction.pathDeriv_add_smul (hF : IsPathFunction U F)
    (hγ : IsSmoothTangentPath (coordinates γ)) (hU : γ ∈ U) {v w : ℝ → Tangent Y}
    (hv : IsSmoothTangentPath v) (hw : IsSmoothTangentPath w) (a b : ℝ) :
    pathDeriv F γ (a • v + b • w) = a • pathDeriv F γ v + b • pathDeriv F γ w := by
  set C : (Fin 2 → ℝ) → ℝ → BlownUp Y := fun z t => (γ t).move 1 (z 0 • v t + z 1 • w t) with hC
  have hCs : IsSmoothPathFamily C := by
    have hp (i : Fin 2) : ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × ℝ => z.1 i :=
      (contDiff_apply ℝ ℝ i).comp contDiff_fst
    exact ⟨isSmoothFamily_add (isSmoothFamily_comp hγ.1 contDiff_snd)
      (isSmoothFamily_smul (isSmoothFamily_add
        (isSmoothFamily_smul (isSmoothFamily_comp hv.1 contDiff_snd) (hp 0))
        (isSmoothFamily_smul (isSmoothFamily_comp hw.1 contDiff_snd) (hp 1))) contDiff_const),
      (hγ.2.comp contDiff_snd).add (contDiff_const.mul (((hp 0).mul (hv.2.comp contDiff_snd)).add
        ((hp 1).mul (hw.2.comp contDiff_snd))))⟩
  have e0 : C 0 = γ := by simp [hC, BlownUp.move]
  have h1 := ((hF.contDiffAt hCs (e0.symm ▸ hU)).differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ (fun z => F (C z)) 0
  have key (a b : ℝ) : pathDeriv F γ (a • v + b • w) = L ![a, b] := by
    have h2 : HasDerivAt (fun s : ℝ => s • ![a, b]) ![a, b] 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const ![a, b]
    have h3 := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (by simpa using h1 :
      HasFDerivAt (fun z => F (C z)) L ((0 : ℝ) • ![a, b])) h2
    rw [← h3.deriv]
    refine congrArg (fun f => deriv f 0) (funext fun s => congrArg F (funext fun t => ?_))
    refine BlownUp.ext ?_ ?_ ?_
    · simp [hC, BlownUp.move, smul_add, smul_smul]
    · simp [hC, BlownUp.move]
      ring
    · simp [hC, BlownUp.move, smul_add, smul_smul]
  have e1 := key 1 0
  have e2 := key 0 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at e1 e2
  rw [key, e1, e2, ← map_smul, ← map_smul, ← map_add]
  congr 1
  funext i
  fin_cases i <;> simp

/-- **The derivative of a section along an infinitesimal gauge transformation** constant in time is
its value times the value of the transformation at the basepoint. -/
theorem IsPathSection.pathDeriv_gaugeDirection {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {p : Y}
    (hF : IsPathSection he u U p F) (hγ : IsSmoothTangentPath (coordinates γ)) (hU : γ ∈ U)
    {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    pathDeriv F γ (fun t => gaugeDirection he u (γ t) f) = f p * Complex.I * F γ := by
  set Γ : (Fin 1 → ℝ) → ℝ → BlownUp Y := fun z t =>
    ⟨(orbitPath he u ((γ t).form, (γ t).spinor) f (z 0)).1, (γ t).radius,
      (orbitPath he u ((γ t).form, (γ t).spinor) f (z 0)).2⟩ with hΓ
  have hΓs : IsSmoothPathFamily Γ := by
    have hz : ContDiff ℝ ∞ fun z : (Fin 1 → ℝ) × ℝ => z.1 0 :=
      (contDiff_apply ℝ ℝ 0).comp contDiff_fst
    have h1 := isSmoothFamily_comp hγ.1 (contDiff_snd (E := Fin 1 → ℝ))
    have h2 := (hz.contMDiff.comp contMDiff_fst).mul (hf.comp contMDiff_snd)
    have h3 := contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) h1.2
      ((imQCLM.contMDiff.comp hn).comp contMDiff_snd)
    refine ⟨⟨contMDiff_pi_space.2 fun k => ?_, ?_⟩, hγ.2.comp contDiff_snd⟩
    · exact (contMDiff_pi_space.1 h1.1 k).sub (contMDiff_const.mul
        ((hz.contMDiff.comp contMDiff_fst).mul ((contMDiff_frameDeriv
          (contMDiff_totalSpace_of_isLocalFrameOn he k) hf).comp contMDiff_snd)))
    · refine (((Real.contDiff_cos.contMDiff.comp h2).smul h1.2).sub
        ((Real.contDiff_sin.contMDiff.comp h2).smul h3)).congr fun z => ?_
      simp [hΓ, orbitPath, spinorSMul, imQCLM_apply, sub_eq_add_neg, coordinates]
  have h0 : Γ 0 = γ := by simp [hΓ, orbitPath]
  have h1 (s : ℝ) : F (Γ (0 + s • 1)) = Complex.exp ((s * f p : ℝ) * Complex.I) * F γ := by
    rw [← hF.apply_gauge hγ (exp_mem_gaugeGroup hf s)]
    simp only [BlownUp.gauge, gaugeField_exp hf]
    simp [hΓ]
  have h2 := hF.fderiv_apply hΓs (x := 0) (h0.symm ▸ hU) 1
  rw [← ((hF.contDiffAt hΓs (h0.symm ▸ hU)).differentiableAt (by simp)).lineDeriv_eq_fderiv,
    lineDeriv, h0] at h2
  simp only [h1] at h2
  have h3 (t : ℝ) : familyVelocity Γ 0 1 t = gaugeDirection he u (γ t) f := by
    have h4 := timeDeriv_orbitPath (he := he) (u := u) (f := f) ((γ t).form, (γ t).spinor)
    rw [timeDeriv_one] at h4
    have h5 (s : ℝ) : ((0 : Fin 1 → ℝ) + s • 1) 0 = s := by simp
    refine Prod.ext (funext₂ fun y i => ?_) (Prod.ext (deriv_const _ _) ?_)
    · have h6 := (((hasDerivAt_id (0 : ℝ)).mul_const (frameDeriv e i f y)).const_mul 2).const_sub
        ((γ t).form y i)
      simp only [hΓ, familyVelocity, coordinates, tangentTimeDeriv, h5, orbitPath]
      exact h6.deriv.trans (by simp [gaugeDirection])
    · simp only [hΓ, familyVelocity, coordinates, tangentTimeDeriv, h5]
      exact congrArg Prod.snd h4
  rw [funext h3] at h2
  rw [← h2]
  have h4 : HasDerivAt (fun s : ℝ => Complex.exp ((s * f p : ℝ) * Complex.I) * F γ)
      (f p * Complex.I * F γ) 0 := by
    have h5 := (((hasDerivAt_id (0 : ℝ)).mul_const (f p)).ofReal_comp.mul_const Complex.I).cexp
    simpa using h5.mul_const (F γ)
  exact h4.deriv

end MonopoleFloer
