/-
Orbifold charts in which invariant transversal hypersurfaces are hyperplanes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.OrbifoldChart
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Straightening hypersurfaces in a chart

Let finitely many holomorphic functions on the domain of an orbifold chart vanish at the centre
with independent differentials, the union of their zero sets being invariant.  The group permutes
the zero sets near the centre, so averaging coordinates in which these are hyperplanes gives an
equivariant coordinate in which they still are, that is, another chart.

## Main results

* `OrbifoldChart.exists_forall_mem_hyperplane`: the group permutes the hyperplanes.
* `OrbifoldChart.exists_straightened`.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ}

/-- Finitely many holomorphic functions, none of which vanishes near a point of a connected open
set, are all nonzero somewhere in it. -/
theorem exists_forall_ne_zero {κ : Type*} {f : κ → (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hne : U.Nonempty)
    (hf : ∀ j, DifferentiableOn ℂ (f j) U) (h0 : ∀ j, ¬ EqOn (f j) 0 U) (s : Finset κ) :
    ∃ x ∈ U, ∀ j ∈ s, f j x ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨hne.some, hne.some_mem, by simp⟩
  | insert a s _ ih =>
    obtain ⟨x, hx, hxs⟩ := ih
    by_contra hno
    simp only [Finset.forall_mem_insert, not_exists, not_and] at hno
    have hev : ∀ᶠ y in 𝓝 x, f a y = 0 := by
      filter_upwards [hU.mem_nhds hx, (Filter.eventually_all_finset s).2 fun j hj =>
        ((hf j).continuousOn.continuousAt (hU.mem_nhds hx)).eventually_ne (hxs j hj)] with y hy hys
      by_contra h
      exact hno y hy h hys
    exact h0 a ((analyticOnNhd_of_differentiableOn hU (hf a))
      |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hx hev)

namespace OrbifoldChart

variable {X : Type*} [TopologicalSpace X] (c : OrbifoldChart d X) {κ : Type*} [Fintype κ]
  [DecidableEq κ] {F : (Fin d → ℂ) → κ → ℂ} (hF : DifferentiableOn ℂ F c.source) (hF0 : F 0 = 0)
  {D : (Fin d → ℂ) →L[ℂ] κ → ℂ} (hD : HasFDerivAt F D 0)
  {R : κ → Fin d → ℂ} (hR : ∀ i j, D (R i) j = if j = i then 1 else 0)
  (hinv : ∀ γ, ∀ v ∈ c.source, (∃ k, F v k = 0) → ∃ k, F (c.act γ v) k = 0)

include hF hF0 hD hR in
/-- A coordinate at the centre in which the zero sets are hyperplanes. -/
theorem exists_flatCoordinate :
    ∃ e : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ), (0 : Fin d → ℂ) ∈ e.source ∧
      e 0 = 0 ∧ e.source ⊆ c.source ∧ (∀ v, e v = v + ∑ j, (F v j - D v j) • R j) ∧
      (∀ v k, D (e v) k = F v k) ∧
      HasFDerivAt e.symm (ContinuousLinearMap.id ℂ (Fin d → ℂ)) 0 ∧
      ∃ T ∈ 𝓝 (0 : Fin d → ℂ), DifferentiableOn ℂ e.symm T := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : (Fin d → ℂ) → Fin d → ℂ,
      A = fun v => v + ∑ j, (F v j - D v j) • R j := ⟨_, rfl⟩
  have hAd : DifferentiableOn ℂ A c.source := by
    rw [hA]
    refine differentiableOn_id.fun_add (DifferentiableOn.fun_sum fun j _ => ?_)
    exact ((differentiableOn_pi.1 hF j).fun_sub
      (differentiableOn_pi.1 D.differentiable.differentiableOn j)).smul_const (R j)
  have hA0 : A 0 = 0 := by simp [hA, hF0]
  have hderiv : HasFDerivAt A
      ((ContinuousLinearEquiv.refl ℂ (Fin d → ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))) 0 := by
    rw [hA]
    have h := (hasFDerivAt_id (𝕜 := ℂ) (0 : Fin d → ℂ)).fun_add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (((hasFDerivAt_pi'.1 hD) j).fun_sub ((hasFDerivAt_pi'.1 D.hasFDerivAt) j)).smul_const (R j))
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have hsmooth : ContDiffAt ℂ ∞ A 0 :=
    (contDiffOn_of_differentiableOn c.isOpen_source hAd).contDiffAt
      (c.isOpen_source.mem_nhds c.zero_mem)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set e := hsmooth.toOpenPartialHomeomorph A hderiv hn with he
  have hinvd : ContDiffAt ℂ ∞ e.symm 0 := by
    have h := hsmooth.to_localInverse hderiv hn
    rw [hA0] at h
    exact h
  obtain ⟨T, hT, hTd⟩ := hinvd.contDiffOn (m := 1) (by simp) (by simp)
  have h0e : (0 : Fin d → ℂ) ∈ e.source := hsmooth.mem_toOpenPartialHomeomorph_source hderiv hn
  have he0 : e.symm 0 = 0 := by
    have := e.left_inv h0e
    rwa [show e 0 = 0 from hA0] at this
  refine ⟨e.restrOpen c.source c.isOpen_source, ⟨h0e, c.zero_mem⟩, hA0, inter_subset_right,
    fun v => congrFun hA v, fun v k => ?_, ?_, T, hT, hTd.differentiableOn one_ne_zero⟩
  · change D (A v) k = F v k
    simp [hA, hR, mul_ite]
  · have hd : HasFDerivAt e
        ((ContinuousLinearEquiv.refl ℂ (Fin d → ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)))
        (e.symm 0) := by
      rw [he0]
      exact hderiv
    exact e.hasFDerivAt_symm (hA0 ▸ e.map_source h0e) hd

include hF hF0 hD hR hinv in
/-- **The group permutes the hyperplanes**, and near the centre the zero sets with them. -/
theorem exists_forall_mem_hyperplane (γ : c.G) (k : κ) :
    ∃ j, (∀ u, D u k = 0 → D (c.act γ u) j = 0) ∧
      ∀ᶠ v in 𝓝 0, F v k = 0 → F (c.act γ v) j = 0 := by
  classical
  obtain ⟨e, h0e, he0, hes, -, heF, hsymm', T, hT, hTd⟩ := c.exists_flatCoordinate hF hF0 hD hR
  -- the projection onto the hyperplane and the functions along it
  set P : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := ContinuousLinearMap.id ℂ _ -
    ((ContinuousLinearMap.proj k).comp D).smulRight (R k) with hP
  have hPk : ∀ x, D (P x) k = 0 := fun x => by simp [hP, hR]
  have hPid : ∀ x, D x k = 0 → P x = x := fun x hx => by simp [hP, hx]
  have h0t : (0 : Fin d → ℂ) ∈ e.target := he0 ▸ e.map_source h0e
  have hsymm0 : e.symm 0 = 0 := by
    have := e.left_inv h0e
    rwa [he0] at this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((P.continuous.tendsto' 0 0 (map_zero P)).eventually
      ((e.open_target.eventually_mem h0t).and (eventually_mem_set.2 (interior_mem_nhds.2 hT))))
  have hmem : ∀ x ∈ ball (0 : Fin d → ℂ) δ, e.symm (P x) ∈ c.source := fun x hx =>
    hes (e.map_target (hball x hx).1)
  set f : κ → (Fin d → ℂ) → ℂ := fun j x => F (c.act γ (e.symm (P x))) j with hf
  have hfd : ∀ j, DifferentiableOn ℂ (f j) (ball 0 δ) := fun j => by
    refine (differentiableOn_pi.1 hF j).comp ((c.act γ).differentiable.comp_differentiableOn
      ((hTd.mono interior_subset).comp P.differentiable.differentiableOn fun x hx =>
        (hball x hx).2)) fun x hx => c.act_mem γ _ (hmem x hx)
  obtain ⟨j, hj⟩ : ∃ j, EqOn (f j) 0 (ball 0 δ) := by
    by_contra hno
    obtain ⟨x, hx, hne⟩ := exists_forall_ne_zero isOpen_ball (convex_ball _ _).isPreconnected
      (nonempty_ball.2 hδ) hfd (not_exists.1 hno) Finset.univ
    obtain ⟨j, hj⟩ := hinv γ _ (hmem x hx) ⟨k, by
      rw [← heF, e.right_inv (hball x hx).1, hPk]⟩
    exact hne j (Finset.mem_univ j) hj
  refine ⟨j, fun u hu => ?_, ?_⟩
  · have h₁ : HasFDerivAt (fun x => e.symm (P x)) P 0 := by
      have h : HasFDerivAt e.symm (ContinuousLinearMap.id ℂ (Fin d → ℂ)) (P 0) := by
        rwa [map_zero]
      exact h.comp 0 P.hasFDerivAt
    have h₂ : HasFDerivAt (f j) ((ContinuousLinearMap.proj j).comp
        (D.comp ((c.act γ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).comp P))) 0 := by
      have hF' : HasFDerivAt (fun v => F v j) ((ContinuousLinearMap.proj j).comp D)
          (c.act γ (e.symm (P 0))) := by
        rw [map_zero, hsymm0, map_zero]
        exact hasFDerivAt_pi'.1 hD j
      have := hF'.comp 0 ((c.act γ).hasFDerivAt.comp 0 h₁)
      simpa [hf, Function.comp_def, ContinuousLinearMap.comp_assoc] using this
    have h₃ : HasFDerivAt (f j) (0 : (Fin d → ℂ) →L[ℂ] ℂ) 0 :=
      (hasFDerivAt_const 0 0).congr_of_eventuallyEq
        (eventually_of_mem (ball_mem_nhds 0 hδ) hj)
    simpa [hPid u hu] using DFunLike.congr_fun (h₂.unique h₃) u
  · have hec : Tendsto e (𝓝 0) (𝓝 0) := by
      have := (e.continuousAt h0e).tendsto
      rwa [he0] at this
    filter_upwards [e.open_source.eventually_mem h0e, hec.eventually (ball_mem_nhds 0 hδ)]
      with v hv hv' hvk
    have hPv : P (e v) = e v := hPid _ (by rw [heF, hvk])
    have := hj hv'
    simpa [hf, hPv, e.left_inv hv] using this

include hF hF0 hD hR hinv in
/-- **Straightening.**  There is a chart at the same point, with the group, action and stabilisers
of `c` and related to it by a biholomorphic change of coordinates, in which the zero sets are
hyperplanes. -/
theorem exists_straightened :
    ∃ (c' : OrbifoldChart d X) (Φ : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)),
      c'.toFun 0 = c.toFun 0 ∧ (0 : Fin d → ℂ) ∈ Φ.source ∧ Φ 0 = 0 ∧
      c'.source ⊆ Φ.target ∧ DifferentiableOn ℂ Φ Φ.source ∧
      DifferentiableOn ℂ Φ.symm c'.source ∧
      HasFDerivAt Φ (ContinuousLinearMap.id ℂ (Fin d → ℂ)) 0 ∧
      HasFDerivAt Φ.symm (ContinuousLinearMap.id ℂ (Fin d → ℂ)) 0 ∧
      (∀ v ∈ c'.source, Φ.symm v ∈ c.source ∧ c'.toFun v = c.toFun (Φ.symm v) ∧
        c'.stabilizerCard v = c.stabilizerCard (Φ.symm v) ∧
        ∀ k, D v k = 0 ↔ F (Φ.symm v) k = 0) ∧
      ∀ (γ : c'.G) k, ∃ j, ∀ u, D u k = 0 → D (c'.act γ u) j = 0 := by
  classical
  have := Fintype.ofFinite c.G
  obtain ⟨A, h0A, hA0, hAs, hAeq, hAF, hAsymm, T, hT, hTd⟩ :=
    c.exists_flatCoordinate hF hF0 hD hR
  choose π hπ hπev using c.exists_forall_mem_hyperplane hF hF0 hD hR hinv
  have hmulact : ∀ γ δ v, c.act (γ * δ) v = c.act γ (c.act δ v) := fun γ δ v => by
    rw [map_mul]
    rfl
  have hinvact : ∀ γ v, c.act γ⁻¹ (c.act γ v) = v := fun γ v => by
    rw [← hmulact, inv_mul_cancel, map_one]
    rfl
  have hπinv : ∀ γ k, π γ⁻¹ (π γ k) = k := fun γ k => by
    by_contra hne
    have h1 := hπ γ⁻¹ (π γ k) _ (hπ γ k (R (π γ⁻¹ (π γ k))) (by simp [hR, Ne.symm hne]))
    rw [hinvact] at h1
    simp [hR] at h1
  -- the averaged coordinate
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin d → ℂ) → Fin d → ℂ,
      φ = fun v => (Fintype.card c.G : ℂ)⁻¹ • ∑ γ : c.G, c.act γ⁻¹ (A (c.act γ v)) := ⟨_, rfl⟩
  have hequiv : ∀ δ v, φ (c.act δ v) = c.act δ (φ v) := fun δ v => by
    simp only [hφ, map_smul, map_sum]
    congr 1
    refine (Finset.sum_congr rfl fun γ _ => ?_).trans
      (Equiv.sum_comp (Equiv.mulRight δ) fun ε => c.act δ (c.act ε⁻¹ (A (c.act ε v))))
    show c.act γ⁻¹ (A (c.act γ (c.act δ v))) = c.act δ (c.act (γ * δ)⁻¹ (A (c.act (γ * δ) v)))
    rw [← hmulact, ← hmulact, mul_inv_rev, mul_inv_cancel_left]
  have hAd : DifferentiableOn ℂ A c.source := by
    have : (A : (Fin d → ℂ) → Fin d → ℂ) = fun v => v + ∑ j, (F v j - D v j) • R j := funext hAeq
    rw [this]
    exact differentiableOn_id.fun_add (DifferentiableOn.fun_sum fun j _ =>
      ((differentiableOn_pi.1 hF j).fun_sub
        (differentiableOn_pi.1 D.differentiable.differentiableOn j)).smul_const (R j))
  have hφd : DifferentiableOn ℂ φ c.source := by
    rw [hφ]
    exact (DifferentiableOn.fun_sum fun γ _ => (c.act γ⁻¹).differentiable.comp_differentiableOn
      (hAd.comp (c.act γ).differentiable.differentiableOn fun v hv => c.act_mem γ v hv)
      ).fun_const_smul _
  have hφ0 : φ 0 = 0 := by simp [hφ, hA0]
  have hAd1 : HasFDerivAt A (ContinuousLinearMap.id ℂ (Fin d → ℂ)) 0 := by
    have h : HasFDerivAt A.symm
        ((ContinuousLinearEquiv.refl ℂ (Fin d → ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)))
        (A.symm.symm 0) := by
      rw [OpenPartialHomeomorph.symm_symm, hA0]
      exact hAsymm
    exact A.symm.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℂ (Fin d → ℂ)) h0A h
  have hφd1 : HasFDerivAt φ
      ((ContinuousLinearEquiv.refl ℂ (Fin d → ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))) 0 := by
    have h : HasFDerivAt φ ((Fintype.card c.G : ℂ)⁻¹ • ∑ γ : c.G,
        (c.act γ⁻¹ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).comp
          ((ContinuousLinearMap.id ℂ (Fin d → ℂ)).comp
            (c.act γ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)))) 0 := by
      rw [hφ]
      refine (HasFDerivAt.fun_sum fun γ _ => ?_).fun_const_smul _
      have hA1 : HasFDerivAt A (ContinuousLinearMap.id ℂ (Fin d → ℂ)) (c.act γ 0) := by
        rwa [map_zero]
      exact (c.act γ⁻¹).hasFDerivAt.comp 0 (hA1.comp 0 (c.act γ).hasFDerivAt)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [-map_inv, hinvact, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hsmooth : ContDiffAt ℂ ∞ φ 0 :=
    (contDiffOn_of_differentiableOn c.isOpen_source hφd).contDiffAt
      (c.isOpen_source.mem_nhds c.zero_mem)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set Ψ := hsmooth.toOpenPartialHomeomorph φ hφd1 hn with hΨ
  have h0Ψ : (0 : Fin d → ℂ) ∈ Ψ.source := hsmooth.mem_toOpenPartialHomeomorph_source hφd1 hn
  have hinvd : ContDiffAt ℂ ∞ Ψ.symm 0 := by
    have h := hsmooth.to_localInverse hφd1 hn
    rw [hφ0] at h
    exact h
  obtain ⟨S, hS, hSd⟩ := hinvd.contDiffOn (m := 1) (by simp) (by simp)
  set Φ := Ψ.restrOpen c.source c.isOpen_source with hΦ
  have hΦs : ∀ v ∈ Φ.source, v ∈ c.source := fun v hv => hv.2
  have h0Φ : (0 : Fin d → ℂ) ∈ Φ.source := ⟨h0Ψ, c.zero_mem⟩
  have hΦ0 : Φ.symm 0 = 0 := by
    have := Φ.left_inv h0Φ
    rwa [show Φ 0 = 0 from hφ0] at this
  -- zero sets go into the hyperplanes
  have hact : ∀ γ : c.G, Tendsto (c.act γ) (𝓝 0) (𝓝 0) := fun γ =>
    (c.act γ).continuous.tendsto' 0 0 (map_zero _)
  have hfor : ∀ k, ∀ᶠ v in 𝓝 0, F v k = 0 → D (φ v) k = 0 := fun k => by
    filter_upwards [eventually_all.2 fun γ => hπev γ k] with v hv hvk
    simp only [hφ, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun γ _ => ?_, mul_zero]
    have := hπ γ⁻¹ (π γ k) (A (c.act γ v)) (by rw [hAF, hv γ hvk])
    rwa [hπinv] at this
  -- and fill them
  have hback : ∀ k, ∀ᶠ w in 𝓝 0, D w k = 0 → F (Φ.symm w) k = 0 := fun k => by
    set P : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := ContinuousLinearMap.id ℂ _ -
      ((ContinuousLinearMap.proj k).comp D).smulRight (R k) with hP
    set Ξ : (Fin d → ℂ) → Fin d → ℂ := fun x => φ (A.symm (P x)) + D x k • R k with hΞ
    have h₁ : HasFDerivAt (fun x => A.symm (P x)) P 0 := by
      have h : HasFDerivAt A.symm (ContinuousLinearMap.id ℂ (Fin d → ℂ)) (P 0) := by rwa [map_zero]
      exact h.comp 0 P.hasFDerivAt
    have h0t : (0 : Fin d → ℂ) ∈ A.target := hA0 ▸ A.map_source h0A
    have hA0' : A.symm 0 = 0 := by
      have := A.left_inv h0A
      rwa [hA0] at this
    have hΞd : HasFDerivAt Ξ
        ((ContinuousLinearEquiv.refl ℂ (Fin d → ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))) 0 := by
      have hφ1 : HasFDerivAt φ (ContinuousLinearMap.id ℂ (Fin d → ℂ)) (A.symm (P 0)) := by
        rw [map_zero, hA0']
        exact hφd1
      refine ((hφ1.comp 0 h₁).fun_add
        (((ContinuousLinearMap.proj k).comp D).smulRight (R k)).hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun x => by simp [hP])
    have hΞs : ContDiffAt ℂ ∞ Ξ 0 := by
      have hA' : ContDiffAt ℂ ∞ A.symm (P 0) := by
        rw [map_zero]
        exact (contDiffOn_of_differentiableOn isOpen_interior
          (hTd.mono interior_subset)).contDiffAt (isOpen_interior.mem_nhds
            (mem_interior_iff_mem_nhds.2 hT))
      refine ContDiffAt.add ?_
        (((ContinuousLinearMap.proj k).comp D).smulRight (R k)).contDiff.contDiffAt
      exact ContDiffAt.comp (g := φ) 0 (by rw [map_zero, hA0']; exact hsmooth)
        (hA'.comp 0 P.contDiff.contDiffAt)
    have hmap : Filter.map Ξ (𝓝 0) = 𝓝 0 := by
      have h := (hΞs.hasStrictFDerivAt' hΞd hn).map_nhds_eq_of_equiv
      rwa [show Ξ 0 = 0 by simp [hΞ, hA0', hφ0]] at h
    have hc : Tendsto (fun x => A.symm (P x)) (𝓝 0) (𝓝 0) := by
      have h := h₁.continuousAt.tendsto
      rwa [show A.symm (P 0) = 0 by rw [map_zero, hA0']] at h
    have hgood : ∀ᶠ x in 𝓝 0, P x ∈ A.target ∧ A.symm (P x) ∈ Φ.source ∧
        (F (A.symm (P x)) k = 0 → D (φ (A.symm (P x))) k = 0) :=
      ((P.continuous.tendsto' 0 0 (map_zero P)).eventually (A.open_target.eventually_mem h0t)).and
        ((hc.eventually (Φ.open_source.eventually_mem h0Φ)).and (hc.eventually (hfor k)))
    have hfill := image_mem_map (m := Ξ) hgood
    rw [hmap] at hfill
    filter_upwards [hfill] with w ⟨x, ⟨hxt, hxΦ, hxk⟩, hxw⟩ hwk
    have hFx : F (A.symm (P x)) k = 0 := by
      rw [← hAF, A.right_inv hxt]
      simp [hP, hR]
    have hDx : D x k = 0 := by
      rw [← hwk, ← hxw]
      simp [hΞ, hR, hxk hFx]
    have hwe : w = Φ (A.symm (P x)) := by
      rw [← hxw]
      simp only [hΞ, hDx, zero_smul, add_zero]
      rfl
    rw [hwe, Φ.left_inv hxΦ]
    exact hFx
  -- a small invariant ball
  have h0t : (0 : Fin d → ℂ) ∈ Φ.target := by
    have := Φ.map_source h0Φ
    rwa [show Φ 0 = 0 from hφ0] at this
  have hΦc : Tendsto Φ.symm (𝓝 0) (𝓝 0) := by
    have := (Φ.continuousAt_symm h0t).tendsto
    rwa [hΦ0] at this
  have hev : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), w ∈ Φ.target ∧ w ∈ interior S ∧
      (∀ γ, c.act γ (Φ.symm w) ∈ Φ.source) ∧
      (∀ k, D w k = 0 → F (Φ.symm w) k = 0) ∧
      ∀ k, F (Φ.symm w) k = 0 → D (φ (Φ.symm w)) k = 0 :=
    (Φ.open_target.eventually_mem h0t).and ((eventually_mem_set.2 (interior_mem_nhds.2 hS)).and
      ((eventually_all.2 fun γ => ((hact γ).comp hΦc).eventually
        (Φ.open_source.eventually_mem h0Φ)).and
        ((eventually_all.2 hback).and (eventually_all.2 fun k => hΦc.eventually (hfor k)))))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set B : Set (Fin d → ℂ) := ⋂ γ : c.G, c.act γ ⁻¹' ball 0 ρ with hB
  have hB1 : ∀ w ∈ B, w ∈ ball (0 : Fin d → ℂ) ρ := fun w hw => by
    have := mem_iInter.1 hw 1
    rwa [map_one] at this
  have hBinv : ∀ γ, ∀ w ∈ B, c.act γ w ∈ B := fun γ w hw => mem_iInter.2 fun δ => by
    have := mem_iInter.1 hw (δ * γ)
    rwa [mem_preimage, hmulact] at this
  have hcomm : ∀ γ, ∀ w ∈ B, Φ.symm (c.act γ w) = c.act γ (Φ.symm w) := fun γ w hw => by
    obtain ⟨hwt, -, hwγ, -⟩ := hball w (hB1 w hw)
    have h : Φ (c.act γ (Φ.symm w)) = c.act γ w := by
      change φ (c.act γ (Φ.symm w)) = _
      rw [hequiv]
      exact congrArg _ (Φ.right_inv hwt)
    rw [← h, Φ.left_inv (hwγ γ)]
  have hsub : ∀ w ∈ B, Φ.symm w ∈ c.source := fun w hw =>
    hΦs _ (Φ.map_target (hball w (hB1 w hw)).1)
  have hBo : IsOpen B :=
    isOpen_iInter_of_finite fun γ => isOpen_ball.preimage (c.act γ).continuous
  refine ⟨{
    G := c.G
    act := c.act
    source := B
    isOpen_source := hBo
    convex_source := convex_iInter fun γ => (convex_ball 0 ρ).linear_preimage
      (((c.act γ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).restrictScalars ℝ).toLinearMap)
    zero_mem := mem_iInter.2 fun γ => by simp [hρ]
    act_mem := hBinv
    toFun := c.toFun ∘ Φ.symm
    continuousOn := c.continuousOn.comp
      (Φ.continuousOn_symm.mono fun w hw => (hball w (hB1 w hw)).1) hsub
    isOpen_image := fun U hU hUo => by
      rw [image_comp]
      exact c.isOpen_image _ (image_subset_iff.2 fun w hw => hsub w (hU hw))
        (Φ.isOpen_image_symm_of_subset_target hUo fun w hw => (hball w (hB1 w (hU hw))).1)
    eq_iff := fun v hv w hw => by
      rw [Function.comp_apply, Function.comp_apply, c.eq_iff _ (hsub v hv) _ (hsub w hw)]
      refine exists_congr fun γ => ?_
      rw [← hcomm γ v hv]
      exact Φ.symm.injOn.eq_iff (hball _ (hB1 _ (hBinv γ v hv))).1 (hball w (hB1 w hw)).1 },
    Φ, by simp [hΦ0], h0Φ, hφ0, fun w hw => (hball w (hB1 w hw)).1,
    hφd.mono fun v hv => hΦs v hv,
    ((hSd.differentiableOn one_ne_zero).mono interior_subset).mono fun w hw =>
      (hball w (hB1 w hw)).2.1,
    hφd1, Φ.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℂ (Fin d → ℂ)) h0t
      (hΦ0.symm ▸ hφd1),
    fun w hw => ⟨hsub w hw, rfl, Nat.card_congr (Equiv.subtypeEquivRight fun γ => ?_), fun k => ?_⟩,
    fun γ k => ⟨π γ k, hπ γ k⟩⟩
  · rw [← hcomm γ w hw]
    exact (Φ.symm.injOn.eq_iff (hball _ (hB1 _ (hBinv γ w hw))).1
      (hball w (hB1 w hw)).1).symm
  · obtain ⟨hwt, -, -, h₁, h₂⟩ := hball w (hB1 w hw)
    refine ⟨h₁ k, fun h => ?_⟩
    have := h₂ k h
    rwa [show φ (Φ.symm w) = w from Φ.right_inv hwt] at this

end OrbifoldChart

end StableMappingClass.Moduli
