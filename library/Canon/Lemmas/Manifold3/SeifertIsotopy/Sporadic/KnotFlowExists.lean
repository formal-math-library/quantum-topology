/-
The existence of flows of slabs that keep a knot.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleDiffeotopy
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.KnotFlow
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandFlow
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Move

/-!
# Flows of slabs that keep a knot

A slab of regular heights in which a knot has no critical point of the height has a flow that
raises the height at unit speed and takes the knot along itself: a field of slope one is chosen
along the knot to be a multiple of its velocity.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_isKnotFlow`
-/

open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {γ : ℝ → M}

/-- The velocity of a knot extends to a field. -/
theorem exists_field_eq_curveVelocity (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0) :
    ∃ W : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ s, W (γ s) = curveVelocity γ s := by
  set F : Unit → ℝ → Circle → M :=
    fun _ t x => γ (Complex.arg (x : ℂ) / (2 * Real.pi) + t)
  have hFS : ∀ t θ, F () t (Circle.exp θ) = γ (θ / (2 * Real.pi) + t) := fun t θ => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    simp only [F, hk, add_div, mul_div_assoc, div_self Real.two_pi_pos.ne', mul_one]
    rw [add_right_comm]
    simpa using hper.int_mul k (θ / (2 * Real.pi) + t)
  have hsheet : FloerAnalysis.BP.sheet (F ()) =
      fun p => γ (p.2 / (2 * Real.pi) + p.1) := funext fun p => hFS p.1 p.2
  have hd : ∀ (t θ : ℝ), curveVelocity (fun r => γ (r / (2 * Real.pi) + t)) θ =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (θ / (2 * Real.pi) + t) (1 / (2 * Real.pi) : ℝ) := fun t θ =>
    curveVelocity_comp (Φ := γ) (k := fun r => r / (2 * Real.pi) + t)
      (hγ.mdifferentiableAt (by simp)) (((hasDerivAt_id θ).div_const (2 * Real.pi)).add_const t)
  obtain ⟨X, hX, -, -, hXv⟩ := FloerAnalysis.BP.exists_movingField (I := 𝓡 3) (F := F)
    (A := (∅ : Set M)) isClosed_empty
    (fun _ => by
      rw [hsheet]
      exact hγ.comp ((contDiff_snd.div_const _).add contDiff_fst).contMDiff)
    (fun i t θ => by
      show curveVelocity (fun θ' => FloerAnalysis.BP.sheet (F ()) (t, θ')) θ ≠ 0
      rw [hsheet]
      refine ne_of_eq_of_ne ((hd t θ).trans ((congrArg _ (show (1 : ℝ) / (2 * Real.pi) =
        (1 / (2 * Real.pi)) • (1 : ℝ) by simp)).trans (map_smul _ _ _))) ?_
      exact smul_ne_zero (by positivity) (hγ' _))
    (fun t i j u v he => by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      obtain ⟨θ', rfl⟩ := Circle.exp_surjective v
      rw [hFS, hFS] at he
      obtain ⟨k, hk⟩ := hγi _ _ he
      refine ⟨rfl, Circle.exp_eq_exp.2 ⟨-k, ?_⟩⟩
      have h2 := congrArg (fun r => (r - t) * (2 * Real.pi)) hk
      simp only [add_sub_cancel_right, add_sub_right_comm, add_mul,
        div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2
      push_cast
      linarith)
    fun _ _ _ => notMem_empty _
  refine ⟨fun x => (X (x, 0)).1, ?_, fun s => ?_⟩
  · exact contMDiff_fst.comp ((contMDiff_equivTangentBundleProd (I := 𝓡 3) (M := M)
      (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).comp (hX.comp (contMDiff_id.prodMk contMDiff_const)))
  · have h1 := hXv () 0 (by norm_num) (Circle.exp (s * (2 * Real.pi)))
    rw [hFS, mul_div_cancel_right₀ _ Real.two_pi_pos.ne', add_zero] at h1
    show (X (γ s, 0)).1 = _
    rw [h1]
    show curveVelocity (fun r => F () r (Circle.exp (s * (2 * Real.pi)))) 0 = _
    simp only [hFS, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
    have h2 := curveVelocity_comp (Φ := γ) (k := fun r => s + r) (u := 0)
      (hγ.mdifferentiableAt (by simp)) ((hasDerivAt_id (0 : ℝ)).const_add s)
    rw [h2, add_zero]
    rfl

/-- **A slab has a flow that keeps the knot.** -/
theorem exists_isKnotFlow (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    {c₁ c d d₁ : ℝ} (hc : c₁ < c) (hcd : c < d) (hd : d < d₁)
    (hreg : ∀ x, h x ∈ Icc c₁ d₁ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hknot : ∀ s, h (γ s) ∈ Icc c₁ d₁ → deriv (h ∘ γ) s ≠ 0) :
    ∃ Θ, IsKnotFlow h γ Θ c d := by
  classical
  obtain ⟨W, hW, hWγ⟩ := exists_field_eq_curveVelocity hγ hper hγi hγ'
  set φ : M → ℝ := fun x => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (W x)
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hh (contMDiffOn_univ.2 hW))
  have hfd : ∀ u, HasDerivAt (h ∘ γ) (φ (γ u)) u := fun u => by
    have hv : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ u
        (ContinuousLinearMap.toSpanSingleton ℝ (W (γ u))) := by
      have h1 := (hγ.mdifferentiableAt (x := u) (by simp)).hasMFDerivAt
      refine h1.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      refine Eq.trans ?_ (one_smul ℝ (W (γ u))).symm
      rw [hWγ]
      rfl
    exact Manifold.hasDerivAt_comp_of_hasMFDerivAt (hh.mdifferentiableAt (by simp)) hv
  set K : Set M := h ⁻¹' Icc c₁ d₁
  have hK : IsClosed K := isClosed_Icc.preimage hh.continuous
  have hγc : IsClosed (range γ) :=
    (hper.compact_of_continuous one_ne_zero hγ.continuous).isClosed
  have hφne : ∀ x ∈ K, x ∈ range γ → φ x ≠ 0 := by
    rintro _ hx ⟨s, rfl⟩ h0
    exact hknot s hx ((hfd s).deriv.trans h0)
  let T : (x : M) → Set (TangentSpace (𝓡 3) x) := fun x =>
    {v | x ∈ K → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v = (1 : ℝ) ∧ (x ∈ range γ → v = (φ x)⁻¹ • W x)}
  have hT : ∀ x, Convex ℝ (T x) := by
    intro x v hv v' hv' c₁ c₂ _ _ hc hx
    refine ⟨?_, fun hm => ?_⟩
    · rw [map_add, map_smul, map_smul, (hv hx).1, (hv' hx).1]
      show c₁ * 1 + c₂ * 1 = (1 : ℝ)
      linarith
    · rw [(hv hx).2 hm, (hv' hx).2 hm, ← add_smul, hc, one_smul]
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ Z : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) M)) U ∧ ∀ y ∈ U, Z y ∈ T y := by
    intro x₀
    by_cases hx₀ : x₀ ∈ K
    · by_cases hmem : x₀ ∈ range γ
      · refine ⟨{x | φ x ≠ 0}, (isOpen_ne_fun hφ.continuous continuous_const).mem_nhds
          (hφne x₀ hx₀ hmem), fun x => (φ x)⁻¹ • W x, ?_, fun y hy _ => ⟨?_, fun _ => rfl⟩⟩
        · exact (hφ.contMDiffOn.inv₀ fun y hy => hy).smul_section hW.contMDiffOn
        · rw [map_smul]
          show (φ y)⁻¹ * φ y = 1
          exact inv_mul_cancel₀ hy
      · obtain ⟨U, hU, Z, hZ, hZ1⟩ :=
          Manifold.exists_local_field_mfderiv_eq_one hh (hreg x₀ hx₀)
        exact ⟨U ∩ (range γ)ᶜ, inter_mem hU (hγc.isOpen_compl.mem_nhds hmem), Z,
          hZ.mono inter_subset_left, fun y hy _ => ⟨hZ1 y hy.1, fun hm => absurd hm hy.2⟩⟩
    · exact ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx₀, fun _ => 0,
        (contMDiff_zeroSection ℝ (TangentSpace (𝓡 3))).contMDiffOn,
        fun y hy hyK => absurd hyK hy⟩
  obtain ⟨Z, hZ⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3)
    (TangentSpace (𝓡 3)) (n := ⊤) T hT hloc
  obtain ⟨Θ, hΘ, h0, hint, hadd, -, -, -⟩ := Manifold.exists_contMDiff_flow Z.contMDiff
    isCompact_univ (fun x _ => BoundarylessManifold.isInteriorPoint)
    fun x hx => absurd (mem_univ x) hx
  have hheight : ∀ s x, h x ∈ Icc c d → h x + s ∈ Icc c d → h (Θ s x) = h x + s := by
    intro s x hx hs
    have hd' : ∀ r, |h (Θ r x) - (c₁ + d₁) / 2| ≤ (d₁ - c₁) / 2 →
        HasDerivAt (fun r => h (Θ r x)) 1 r := fun r hr => by
      have hr' : Θ r x ∈ K := by
        rw [abs_le] at hr
        constructor <;> linarith
      exact (Manifold.hasDerivAt_comp_of_hasMFDerivAt (hh.mdifferentiableAt (by simp))
        (hint x r)).congr_deriv (hZ _ hr').1
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hs1, hs2⟩ := hs
    have := eq_add_of_slope_one (hh.continuous.comp
      (hΘ.continuous.comp (continuous_id.prodMk continuous_const))) hd' (s := s)
      (by simp only [comp_apply, id_eq, h0]; rw [abs_lt]; constructor <;> linarith)
      (by simp only [comp_apply, id_eq, h0]; rw [abs_lt]; constructor <;> linarith)
    simpa [h0] using this
  refine ⟨Θ, hcd, hΘ, h0, hadd, hheight, fun s r hr hs => ?_⟩
  set x := γ r
  set V : Set ℝ := {v | Θ v x ∈ range γ}
  have hVc : IsClosed V :=
    hγc.preimage (hΘ.continuous.comp (continuous_id.prodMk continuous_const))
  have hev : ∀ v ∈ uIcc 0 s, v ∈ V → V ∈ 𝓝 v := by
    intro v hv hvV
    obtain ⟨u₁, hu₁⟩ := hvV
    have hI : h (γ u₁) ∈ Ioo c₁ d₁ := by
      rw [hu₁, hheight v x hr]
      all_goals
        rcases Set.mem_uIcc.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;>
          linarith [hr.1, hr.2, hs.1, hs.2]
    have hf : ContDiff ℝ ∞ (h ∘ γ) := (hh.comp hγ).contDiff
    have hne : φ (γ u₁) ≠ 0 := hφne _ (Ioo_subset_Icc_self hI) (mem_range_self u₁)
    set F : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne)
    have hF : HasFDerivAt (h ∘ γ) (F : ℝ →L[ℝ] ℝ) u₁ :=
      (hfd u₁).hasFDerivAt_equiv hne
    set e := hf.contDiffAt.toOpenPartialHomeomorph (h ∘ γ) hF (by simp)
    have hu₁e : u₁ ∈ e.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hF (by simp)
    have hee : (e : ℝ → ℝ) = h ∘ γ := ContDiffAt.toOpenPartialHomeomorph_coe hf.contDiffAt hF _
    set σ : ℝ → ℝ := fun w => e.symm (h (γ u₁) + (w - v))
    have hσv : σ v = u₁ := by
      simp only [σ, sub_self, add_zero]
      rw [show h (γ u₁) = e u₁ by rw [hee]; rfl, e.left_inv hu₁e]
    have hσc : ContinuousAt σ v := by
      refine ContinuousAt.comp ?_ (by fun_prop)
      simp only [sub_self, add_zero]
      exact e.continuousAt_symm (by
        rw [show h (γ u₁) = e u₁ by rw [hee]; rfl]
        exact e.map_source hu₁e)
    have hgood : ∀ᶠ w in 𝓝 v, h (γ (σ w)) ∈ Ioo c₁ d₁ ∧ h (γ u₁) + (w - v) ∈ e.target := by
      refine Filter.Eventually.and ?_ ?_
      · exact ((hh.continuous.comp hγ.continuous).continuousAt.comp hσc).preimage_mem_nhds
          (isOpen_Ioo.mem_nhds (by simpa only [comp_apply, hσv] using hI))
      refine (show ContinuousAt (fun w => h (γ u₁) + (w - v)) v by fun_prop).preimage_mem_nhds ?_
      rw [sub_self, add_zero, show h (γ u₁) = e u₁ by rw [hee]; rfl]
      exact e.open_target.mem_nhds (e.map_source hu₁e)
    obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
    rw [Real.ball_eq_Ioo] at hρball
    have hσd : ∀ w ∈ Ioo (v - ρ) (v + ρ),
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (γ ∘ σ) w
          (ContinuousLinearMap.toSpanSingleton ℝ (Z (γ (σ w)))) := by
      intro w hw
      obtain ⟨hwI, hwt⟩ := hρball w hw
      have hwK : γ (σ w) ∈ K := Ioo_subset_Icc_self hwI
      have hwne := hφne _ hwK (mem_range_self _)
      have hsymm : HasDerivAt e.symm (φ (γ (σ w)))⁻¹ (h (γ u₁) + (w - v)) :=
        e.hasDerivAt_symm hwt hwne (by rw [hee]; exact hfd _)
      have hsd : HasDerivAt σ (φ (γ (σ w)))⁻¹ w := by
        have h2 := hsymm.comp w (((hasDerivAt_id' w).sub_const v).const_add (h (γ u₁)))
        rw [mul_one] at h2
        exact h2
      have h1 := (hγ.mdifferentiableAt (x := σ w) (by simp)).hasMFDerivAt.comp w
        (hasDerivAt_iff_hasFDerivAt.1 hsd).hasMFDerivAt
      refine h1.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      refine Eq.trans ?_ (one_smul ℝ (Z (γ (σ w)))).symm
      rw [(hZ _ hwK).2 (mem_range_self _), hWγ]
      show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (σ w) ((1 : ℝ) • (φ (γ (σ w)))⁻¹) = _
      rw [one_smul]
      exact (congrArg _ (mul_one (φ (γ (σ w)))⁻¹).symm).trans
        (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (σ w)) (φ (γ (σ w)))⁻¹ (1 : ℝ))
    have heq : EqOn (fun w => Θ w x) (γ ∘ σ) (Ioo (v - ρ) (v + ρ)) :=
      isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := v)
        ⟨by linarith, by linarith⟩ (Z.contMDiff.of_le (by simp))
        ((hint x).isMIntegralCurveOn _) (fun w hw => (hσd w hw).hasMFDerivWithinAt)
        (by simp only [comp_apply, hσv, hu₁])
    exact mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) fun w hw =>
      show Θ w x ∈ range γ from ⟨σ w, (heq hw).symm⟩
  refine (interior_subset : interior V ⊆ V) (isPreconnected_uIcc.subset_left_of_subset_union
    isOpen_interior
    hVc.isOpen_compl (disjoint_compl_right.mono_left interior_subset) (fun v hv => ?_)
    ⟨0, left_mem_uIcc, mem_interior_iff_mem_nhds.2
      (hev 0 left_mem_uIcc ⟨r, (h0 x).symm⟩)⟩ (right_mem_uIcc (a := (0 : ℝ)) (b := s)))
  by_cases hm : v ∈ V
  · exact Or.inl (mem_interior_iff_mem_nhds.2 (hev v hv hm))
  · exact Or.inr hm

end Manifold3.SeifertIsotopy.Thin

end
