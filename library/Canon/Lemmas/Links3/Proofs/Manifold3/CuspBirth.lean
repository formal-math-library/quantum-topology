/-
A cusp of a map of a 3-manifold to the plane is a birth of critical points in a family.
-/
import Canon.Lemmas.Links3.Proofs.Manifold3.CuspJets

/-!
# Cusps are births of critical points

Let a map of a 3-manifold to the plane be `(t, w) ↦ (t, g (t, w))` in local coordinates.

## Main results

* `Published3.Links.CuspJets.not_isBadJet_of_isCusp`: a degenerate critical point of the functions
  `w ↦ g (t, w)` at which the map has a cusp is a birth.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.BirthJet

noncomputable section

namespace Published3.Links.CuspJets

/-- The second derivative of a product at a point at which one factor vanishes to first order. -/
theorem fderiv_fderiv_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c k : E → ℝ}
    (hc : ContDiff ℝ ∞ c) (hk : ContDiff ℝ ∞ k) {x : E} (h0 : c x = 0) (h1 : fderiv ℝ c x = 0)
    (u v : E) :
    fderiv ℝ (fderiv ℝ fun p => c p * k p) x u v = k x * fderiv ℝ (fderiv ℝ c) x u v := by
  have e1 : (fderiv ℝ fun p => c p * k p) = fun p => c p • fderiv ℝ k p + k p • fderiv ℝ c p :=
    funext fun p => fderiv_fun_mul (hc.differentiable (by simp) p) (hk.differentiable (by simp) p)
  have hc' : HasFDerivAt (fderiv ℝ c) (fderiv ℝ (fderiv ℝ c) x) x :=
    ((hc.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hk' : HasFDerivAt (fderiv ℝ k) (fderiv ℝ (fderiv ℝ k) x) x :=
    ((hk.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  rw [e1, (((hc.differentiable (by simp) x).hasFDerivAt.fun_smul hk').fun_add
    ((hk.differentiable (by simp) x).hasFDerivAt.fun_smul hc')).fderiv]
  simp [h0, h1]

/-- The second component of a cusp. -/
def cuspForm (p : ℝ × ℝ × ℝ) : ℝ := p.2.1 ^ 3 + p.1 * p.2.1 + p.2.2 ^ 2

/-- The second component of a cusp is smooth. -/
theorem contDiff_cuspForm : ContDiff ℝ ∞ cuspForm := by
  unfold cuspForm
  fun_prop

/-- The derivative of the second component of a cusp. -/
theorem hasFDerivAt_cuspForm (p : ℝ × ℝ × ℝ) :
    HasFDerivAt cuspForm (p.2.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      (3 * p.2.1 ^ 2 + p.1) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ)) +
        (2 * p.2.2) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  refine (((h1.pow 3).add ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).mul h1)).add
    (h2.pow 2)).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  simp
  ring

/-- The second derivative of the second component of a cusp. -/
theorem fderiv_fderiv_cuspForm (u v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ cuspForm) 0 u v = u.1 * v.2.1 + u.2.1 * v.1 + 2 * (u.2.2 * v.2.2) := by
  have hc : DifferentiableAt ℝ (fderiv ℝ cuspForm) 0 :=
    (contDiff_cuspForm.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0
  have e1 : HasFDerivAt (fun p => fderiv ℝ cuspForm p v) _ 0 :=
    hc.hasFDerivAt.clm_apply (hasFDerivAt_const v 0)
  have e2 : (fun p => fderiv ℝ cuspForm p v) = fun p : ℝ × ℝ × ℝ =>
      p.2.1 * v.1 + (3 * p.2.1 ^ 2 + p.1) * v.2.1 + 2 * p.2.2 * v.2.2 := funext fun p => by
    rw [(hasFDerivAt_cuspForm p).fderiv]
    rfl
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))) 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))) 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have e3 := ((h1.mul_const v.1).add ((((h1.pow 2).const_mul 3).add
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))).mul_const v.2.1)).add
      ((h2.const_mul 2).mul_const v.2.2)
  rw [e2] at e1
  have e4 := DFunLike.congr_fun (e1.unique e3) u
  simp at e4
  rw [e4]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : M → ℝ × ℝ} {P : ℝ × ℝ × ℝ → M} {g : ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ}

/-- The family near a cusp, in the coordinates of the normal form. -/
theorem exists_cusp_coordinates (hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ P q)
    (hg : ContDiff ℝ ∞ g) (hF : ∀ᶠ p in 𝓝 q, F (P p) = (p.1, g p)) (h : PlaneMap.IsCusp F (P q)) :
    ∃ (θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (n : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) (k : ℝ × ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ n ∧ ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ k ∧
      Bijective (fderiv ℝ θ 0) ∧ (∀ X, (fderiv ℝ θ 0 X).1 = X.1 * fderiv ℝ n 0 (1, 0)) ∧ θ 0 = q ∧
      fderiv ℝ n 0 (1, 0) ≠ 0 ∧ k 0 ≠ 0 ∧
      (∀ᶠ p in 𝓝 0, (θ p).1 = n (p.1, cuspForm p)) ∧
      (∀ᶠ p in 𝓝 0, g (θ p) = ψ (θ p).1 + cuspForm p * k p) ∧
      ∀ᶠ p in 𝓝 0, 3 * p.2.1 ^ 2 + p.1 = 0 → p.2.2 = 0 → spaceD g (θ p) = 0 := by
  obtain ⟨κ, η, hκ, hκq, hη, hη0, he⟩ := h
  obtain ⟨θ, hθ, hθl, hθ0, hθe⟩ := FoldJets.exists_change hP hF hκ he hκq
  have hθb : Bijective (fderiv ℝ θ 0) := by
    rw [← mfderiv_eq_fderiv]
    exact (hθl.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hηs : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ ∞ η p := by
    obtain ⟨Ψ, h0, he⟩ := hη
    filter_upwards [Ψ.open_source.mem_nhds h0] with p hp
    exact contMDiffAt_iff_contDiffAt.1 ((Ψ.contMDiffOn.contMDiffAt
      (Ψ.open_source.mem_nhds hp)).congr_of_eventuallyEq
        (he.eventuallyEq_of_mem (Ψ.open_source.mem_nhds hp)))
  obtain ⟨n, hn, hne⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (hηs.mono fun p hp => hp.fst)
  have hGt : Tendsto (fun p : ℝ × ℝ × ℝ => (p.1, cuspForm p)) (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk contDiff_cuspForm.continuous).tendsto' _ _ (by simp [cuspForm])
  have hθn : ∀ᶠ p in 𝓝 0, (θ p).1 = n (p.1, cuspForm p) := by
    filter_upwards [hθe, hGt.eventually hne] with p hp1 hp2
    rw [hp2]
    exact congrArg Prod.fst hp1.2
  have hθ1 : ∀ X, (fderiv ℝ θ 0 X).1 = X.1 * fderiv ℝ n 0 (1, 0) := fun X => by
    have e1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, cuspForm p)) _ 0 :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).prodMk (hasFDerivAt_cuspForm 0)
    have e2 : HasFDerivAt n (fderiv ℝ n 0) ((0 : ℝ × ℝ × ℝ).1, cuspForm 0) := by
      rw [show ((0 : ℝ × ℝ × ℝ).1, cuspForm 0) = 0 by simp [cuspForm]]
      exact (hn.differentiable (by simp) 0).hasFDerivAt
    have e3 := DFunLike.congr_fun ((((hθ.differentiable (by simp) 0).hasFDerivAt.fst)
      |>.congr_of_eventuallyEq (hθn.mono fun p hp => hp.symm)).unique
        (HasFDerivAt.comp (0 : ℝ × ℝ × ℝ) e2 e1)) X
    have e4 : (fderiv ℝ θ 0 X).1 = fderiv ℝ n 0 (X.1, 0) := by
      refine e3.trans (congrArg (fderiv ℝ n 0) (Prod.ext rfl ?_))
      simp
    rw [e4, show ((X.1, 0) : ℝ × ℝ) = X.1 • (1, 0) by simp, map_smul, smul_eq_mul]
  have hnd : fderiv ℝ n 0 (1, 0) ≠ 0 := fun h0 => by
    obtain ⟨X, hX⟩ := hθb.2 (1, 0)
    have e1 := hθ1 X
    rw [hX, h0, mul_zero] at e1
    exact one_ne_zero e1
  obtain ⟨ψ, K, hψ, hK, hK0, hKe⟩ := PlaneMap.exists_eq_add_mul hη
    (by rwa [← EventuallyEq.fderiv_eq hne])
  have hη1 : (η 0).1 = (θ 0).1 := by
    rw [hη0, hF.self_of_nhds, hθ0]
  refine ⟨θ, n, ψ, fun p => K ((θ p).1, cuspForm p), hθ, hn, hψ,
    hK.comp (hθ.fst.prodMk contDiff_cuspForm), hθb, hθ1, hθ0, hnd, ?_, hθn, ?_, ?_⟩
  · show K ((θ 0).1, cuspForm 0) ≠ 0
    rw [← hη1, show cuspForm 0 = 0 by simp [cuspForm]]
    exact hK0
  · filter_upwards [hθe, hGt.eventually hKe] with p hp1 hp2
    have e1 := Prod.ext_iff.1 hp1.2
    have e2 : g (θ p) = (η (p.1, cuspForm p)).2 := e1.2
    have e3 : (θ p).1 = (η (p.1, cuspForm p)).1 := e1.1
    rw [e2, e3, hp2]
  · have t1 : Tendsto θ (𝓝 0) (𝓝 q) := hθ.continuous.tendsto' _ _ hθ0
    filter_upwards [hθe, t1.eventually (eventually_mem_criticalSet_iff hP hg hF),
      PlaneMap.eventually_mem_criticalSet_iff hκ hη (by simp)
        (G := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 ^ 3 + p.1 * p.2.1 + p.2.2 ^ 2)) (by fun_prop) he]
      with p h1 h2 h3 h4 h5
    rw [PlaneMap.not_surjective_cusp_iff] at h3
    rw [← h2, h1.1]
    exact h3.2 ⟨h4, h5⟩

/-- **A cusp is a birth**: a degenerate critical point at a cusp is not bad. -/
theorem not_isBadJet_of_isCusp (hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ P q)
    (hg : ContDiff ℝ ∞ g) (hF : ∀ᶠ p in 𝓝 q, F (P p) = (p.1, g p)) (h : PlaneMap.IsCusp F (P q)) :
    ¬ IsBadJet g q := by
  obtain ⟨θ, n, ψ, k, hθ, hn, hψ, hk, hθb, hθ1, rfl, hnd, hk0, hθn, hgθ, hsing⟩ :=
    exists_cusp_coordinates hP hg hF h
  -- the second derivative at the cusp
  have hf : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => g x - ψ x.1 := hg.sub (hψ.comp contDiff_fst)
  have hfθ : (fun x : ℝ × ℝ × ℝ => g x - ψ x.1) ∘ θ =ᶠ[𝓝 0] fun p => cuspForm p * k p :=
    hgθ.mono fun p hp => by
      show g (θ p) - ψ (θ p).1 = _
      rw [hp, add_sub_cancel_left]
  have hc0 : cuspForm 0 = 0 := by simp [cuspForm]
  have hc1 : fderiv ℝ cuspForm 0 = 0 := by
    rw [(hasFDerivAt_cuspForm 0).fderiv]
    simp
  have hf0 : fderiv ℝ (fun x : ℝ × ℝ × ℝ => g x - ψ x.1) (θ 0) = 0 := by
    have e1 := (((contDiff_cuspForm.differentiable (by simp) 0).hasFDerivAt.fun_mul
      (hk.differentiable (by simp) 0).hasFDerivAt).congr_of_eventuallyEq hfθ).unique
        ((hf.differentiable (by simp) (θ 0)).hasFDerivAt.comp 0
          (hθ.differentiable (by simp) 0).hasFDerivAt)
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨X, rfl⟩ := hθb.2 w
    refine (DFunLike.congr_fun e1 X).symm.trans ?_
    simp [hc0, hc1]
  have hess : ∀ X Y, fderiv ℝ (fderiv ℝ fun x : ℝ × ℝ × ℝ => g x - ψ x.1) (θ 0) (fderiv ℝ θ 0 Y)
      (fderiv ℝ θ 0 X) = k 0 * (Y.1 * X.2.1 + Y.2.1 * X.1 + 2 * (Y.2.2 * X.2.2)) := fun X Y => by
    rw [← SecondDerivative.fderiv_fderiv_comp (hθ.contDiffAt.of_le
      (WithTop.coe_le_coe.2 le_top)) (hf.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hf0,
      (hfθ.fderiv (𝕜 := ℝ)).fderiv_eq,
      fderiv_fderiv_mul contDiff_cuspForm hk hc0 hc1, fderiv_fderiv_cuspForm]
  have hdir : ∀ v a, fderiv ℝ (fderiv ℝ fun x : ℝ × ℝ × ℝ => g x - ψ x.1) (θ 0) a (0, v) =
      fderiv ℝ (dir v g) (θ 0) a := fun v a => by
    have e1 : (fun x => fderiv ℝ (fun x : ℝ × ℝ × ℝ => g x - ψ x.1) x (0, v)) = dir v g :=
      funext fun x => by
        have e2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => ψ x.1) _ x :=
          (hψ.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst
        rw [((hg.differentiable (by simp) x).hasFDerivAt.fun_sub e2).fderiv]
        simp [dir, spaceD]
    have e2 := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
      (θ 0)).hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), v) (θ 0))
    rw [← e1, e2.fderiv]
    simp
  rintro ⟨v, hv, hbad⟩
  obtain ⟨X, hX⟩ := hθb.2 (0, v)
  have hX1 : X.1 = 0 := by
    have e1 := hθ1 X
    rw [hX] at e1
    exact (mul_eq_zero.1 e1.symm).resolve_right hnd
  have key : ∀ Y : ℝ × ℝ × ℝ, Y.1 * fderiv ℝ n 0 (1, 0) * timeD (dir v g) (θ 0) =
      k 0 * (Y.1 * X.2.1 + 2 * (Y.2.2 * X.2.2)) := fun Y => by
    have e1 := hess X Y
    rw [hX, hdir, fderiv_eq_timeD_add, hv.2.2, zero_apply, add_zero, hθ1, hX1, mul_zero,
      add_zero] at e1
    exact e1
  have hX3 : X.2.2 = 0 := by simpa [hk0] using key (0, 0, 1)
  have hX2 : X.2.1 ≠ 0 := fun h0 => hv.1 (by
    rw [show X = 0 from Prod.ext hX1 (Prod.ext h0 hX3), map_zero] at hX
    exact (congrArg Prod.snd hX).symm)
  have hT : timeD (dir v g) (θ 0) ≠ 0 := fun h0 => by
    have e1 := key (1, 0, 0)
    rw [h0] at e1
    simp [hk0, hX2] at e1
  -- the singular points form a curve with the tangent `v`
  have hC := hbad.resolve_right hT
  obtain ⟨a, ha⟩ : ∃ a, a = X.2.1 := ⟨_, rfl⟩
  rw [← ha] at hX2
  have hγ : ContDiff ℝ ∞ fun t : ℝ => θ (-3 * (a * t) ^ 2, a * t, 0) := hθ.comp (by fun_prop)
  have hp0 : ((-3 * (a * 0) ^ 2, a * 0, 0) : ℝ × ℝ × ℝ) = 0 := by simp
  have hpd : HasDerivAt (fun t : ℝ => ((-3 * (a * t) ^ 2, a * t, 0) : ℝ × ℝ × ℝ)) X 0 := by
    have e1 : HasDerivAt (fun t : ℝ => a * t) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    have e2 := ((e1.pow 2).const_mul (-3)).prodMk (e1.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    refine e2.congr_deriv (Prod.ext ?_ (Prod.ext ha hX3.symm))
    simp [hX1]
  have hpt : Tendsto (fun t : ℝ => ((-3 * (a * t) ^ 2, a * t, 0) : ℝ × ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ hp0
  have hγ0 : θ (-3 * (a * 0) ^ 2, a * 0, 0) = θ 0 := congrArg θ hp0
  have hγd : HasDerivAt (fun t : ℝ => θ (-3 * (a * t) ^ 2, a * t, 0)) (0, v) 0 := by
    rw [← hX]
    refine HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((-3 * (a * t) ^ 2, a * t, 0) :
      ℝ × ℝ × ℝ)) (0 : ℝ) ?_ hpd
    rw [hp0]
    exact (hθ.differentiable (by simp) 0).hasFDerivAt
  have hγv : ∀ᶠ t : ℝ in 𝓝 0, dir v g (θ (-3 * (a * t) ^ 2, a * t, 0)) = 0 := by
    filter_upwards [hpt.eventually hsing] with t ht
    rw [dir, ht (by ring) rfl, zero_apply]
  have e1 := deriv_deriv_mul_timeD_add hg hγ (v := v) (by rw [hγ0]; exact hv.2.2) hγd.deriv hγv
  rw [hγ0, hC, add_zero] at e1
  refine (mul_eq_zero.1 e1).elim (fun h0 => ?_) hT
  -- along it the first component of the map has a nonzero second derivative
  have hN : ∀ t : ℝ, HasDerivAt (fun t : ℝ => n (-3 * (a * t) ^ 2, -2 * (a * t) ^ 3))
      (t * fderiv ℝ n (-3 * (a * t) ^ 2, -2 * (a * t) ^ 3) (-6 * a ^ 2, -6 * a ^ 3 * t)) t := by
    intro t
    have e2 : HasDerivAt (fun t : ℝ => ((-3 * (a * t) ^ 2, -2 * (a * t) ^ 3) : ℝ × ℝ))
        (t • (-6 * a ^ 2, -6 * a ^ 3 * t)) t := by
      have e3 : HasDerivAt (fun t : ℝ => a * t) a t := by simpa using (hasDerivAt_id t).const_mul a
      refine (((e3.pow 2).const_mul (-3)).prodMk ((e3.pow 3).const_mul (-2))).congr_deriv
        (Prod.ext ?_ ?_)
      · simp
        ring
      · simp
        ring
    have e3 := HasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => ((-3 * (a * t) ^ 2, -2 * (a * t) ^ 3) : ℝ × ℝ)) t
      (hn.differentiable (by simp) _).hasFDerivAt e2
    rwa [map_smul, smul_eq_mul] at e3
  have hs : (fun t : ℝ => (θ (-3 * (a * t) ^ 2, a * t, 0)).1) =ᶠ[𝓝 0]
      fun t => n (-3 * (a * t) ^ 2, -2 * (a * t) ^ 3) := by
    filter_upwards [hpt.eventually hθn] with t ht
    rw [ht]
    congr 2
    simp only [cuspForm]
    ring
  have hr : HasDerivAt (fun t : ℝ => t * fderiv ℝ n (-3 * (a * t) ^ 2, -2 * (a * t) ^ 3)
      (-6 * a ^ 2, -6 * a ^ 3 * t)) _ 0 :=
    (hasDerivAt_id (0 : ℝ)).mul (DifferentiableAt.hasDerivAt (f := fun t : ℝ =>
      fderiv ℝ n (-3 * (a * t) ^ 2, -2 * (a * t) ^ 3) (-6 * a ^ 2, -6 * a ^ 3 * t))
        ((((hn.fderiv_right (m := ∞) (by simp)).comp (by fun_prop)).clm_apply
          (by fun_prop)).differentiable (by simp) 0))
  rw [(hs.deriv.trans (EventuallyEq.of_eq (funext fun t => (hN t).deriv))).deriv_eq, hr.deriv] at h0
  have e2 : fderiv ℝ n (0, 0) ((-6 * a ^ 2) • (1, 0)) = 0 := by simpa using h0
  rw [map_smul] at e2
  exact (smul_eq_zero.1 e2).elim (by simp [hX2]) hnd

end Published3.Links.CuspJets
