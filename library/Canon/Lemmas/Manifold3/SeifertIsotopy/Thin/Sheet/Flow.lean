/-
A flow raising a height at unit speed near a compact set of regular points.
-/
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Family
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Move

/-!
# A flow with given velocities which raises a height

Near a compact set of regular points of a height a flow raises the height at unit speed for short
times, and its velocities at finitely many points may be prescribed, as long as they do so.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_flow_velocity`
* `Manifold3.SeifertIsotopy.Thin.exists_isotopic_flow`
-/

open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ}

/-- Near `V` the flow raises the height at unit speed for times up to `δ`, through regular
points. -/
structure IsRaisingFlow (h : M → ℝ) (Θ : ℝ → M → M) (V : Set M) (δ : ℝ) : Prop where
  pos : 0 < δ
  isOpen : IsOpen V
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2
  map_zero : ∀ x, Θ 0 x = x
  map_add : ∀ a b x, Θ (a + b) x = Θ a (Θ b x)
  height : ∀ x ∈ V, ∀ s, |s| ≤ δ → h (Θ s x) = h x + s
  regular : ∀ x ∈ V, ∀ s, |s| ≤ δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (Θ s x) ≠ 0

/-- Each time of the flow is a diffeomorphism isotopic to the identity. -/
theorem exists_isotopic_flow [IsManifold (𝓡 3) ∞ M] {Θ : ℝ → M → M}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hadd : ∀ a b x, Θ (a + b) x = Θ a (Θ b x)) (s : ℝ) :
    ∃ T : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ T.toHomeomorph 1 ∧ ∀ x, T x = Θ s x := by
  let T : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := fun r =>
    { toFun := Θ r
      invFun := Θ (-r)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨T s, Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => Θ ((1 - (p.1 : ℝ)) * s) p.2, ?_⟩, fun x => ?_, fun x => ?_,
      fun r => ⟨(T ((1 - (r : ℝ)) * s)).toHomeomorph, Subgroup.mem_top _, fun x => rfl⟩⟩,
    fun x => rfl⟩
  · exact hΘ.continuous.comp (((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).mul continuous_const).prodMk continuous_snd)
  · show Θ ((1 - ((0 : unitInterval) : ℝ)) * s) x = Θ s x
    simp
  · show Θ ((1 - ((1 : unitInterval) : ℝ)) * s) x = x
    simp [h0]

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **A raising flow with prescribed velocities.** -/
theorem exists_flow_velocity (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {K : Set M} (hK : IsCompact K)
    (hreg : ∀ x ∈ K, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (P : Finset M)
    (v : M → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ p ∈ P, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p (v p) = (1 : ℝ)) :
    ∃ (Θ : ℝ → M → M) (V : Set M) (δ : ℝ), IsRaisingFlow h Θ V δ ∧ K ⊆ V ∧
      ∀ p ∈ P, curveVelocity (fun s => Θ s p) 0 = v p := by
  classical
  obtain ⟨K₁, hK₁, hKK₁, hK₁reg⟩ := exists_compact_between hK
    (Manifold.isOpen_setOf_mfderiv_ne_zero hh) (fun x hx => hreg x hx)
  obtain ⟨Y, hY, hY1⟩ := Manifold.exists_field_mfderiv_eq_one (K := K₁) hh hK₁.isClosed
    fun x hx => hK₁reg hx
  -- a field with the given values
  obtain ⟨ι, _, X, hX, hspan⟩ := exists_spanning_fields (M := M)
  choose c hc using fun p : P => hspan p (v p)
  have hbasis : ∀ p : P, ∃ f : SmoothBumpFunction (𝓡 3) (p : M),
      tsupport f ⊆ ((P.erase p : Finset M) : Set M)ᶜ := fun p => by
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) (p : M)).mem_iff.1
      ((P.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds
        fun h => (Finset.mem_erase.1 h).1 rfl)
    exact ⟨f, hf⟩
  choose f hf using hbasis
  set W : Π x : M, TangentSpace (𝓡 3) x := fun x => ∑ i, (∑ p : P, c p i * f p x) • X i x
  have hW : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M) :=
    ContMDiff.sum_section fun i _ =>
      (contMDiff_finsetSum fun p _ => contMDiff_const.mul (f p).contMDiff).smul_section (hX i)
  have hWp : ∀ p : P, W p = v p := fun p => by
    rw [← hc p]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single p (fun q _ hq => ?_) fun h => absurd (Finset.mem_univ _) h,
      (f p).eq_one, mul_one]
    refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun hp => hf q hp ?_)
    exact Finset.mem_erase.2 ⟨fun he => hq (Subtype.ext he.symm), p.2⟩
  have hdW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (W x) :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hh (contMDiffOn_univ.2 hW))
  set dW : M → ℝ := fun x => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (W x)
  set Z : Π x : M, TangentSpace (𝓡 3) x := fun x => W x + (1 - dW x) • Y x
  have hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) M) :=
    hW.add_section ((contMDiff_const (c := (1 : ℝ))).sub hdW |>.smul_section hY)
  have hZ1 : ∀ x ∈ K₁, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (Z x) = (1 : ℝ) := fun x hx => by
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (W x + (1 - dW x) • Y x) = (1 : ℝ)
    rw [map_add, map_smul, hY1 x hx]
    show dW x + (1 - dW x) * 1 = (1 : ℝ)
    ring
  obtain ⟨Θ, hΘ, h0, hint, hadd, -, -, -⟩ := Manifold.exists_contMDiff_flow hZ isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  -- for short times the orbits of a neighbourhood stay in the compact set
  obtain ⟨A, V, hA, hV, hA0, hKV, hAV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hK (n := (fun q : ℝ × M => Θ q.1 q.2) ⁻¹' interior K₁)
    (isOpen_interior.preimage hΘ.continuous)
    (by
      rintro ⟨r, x⟩ ⟨rfl, hx⟩
      show Θ 0 x ∈ interior K₁
      rw [h0]
      exact hKK₁ hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hA 0 (singleton_subset_iff.1 hA0)
  have hstay : ∀ x ∈ V, ∀ r, |r| < δ → Θ r x ∈ K₁ := fun x hx r hr =>
    interior_subset (hAV (mk_mem_prod (hball (by simpa [Metric.mem_ball, Real.dist_eq])) hx))
  refine ⟨Θ, V, δ / 2, ⟨half_pos hδ, hV, hΘ, h0, hadd, fun x hx s hs => ?_,
    fun x hx s hs => hK₁reg (hstay x hx s (by linarith))⟩, hKV, fun p hp => ?_⟩
  · have hd : ∀ r ∈ Ioo (-δ) δ, HasDerivAt (fun r => h (Θ r x) - r) 0 r := fun r hr => by
      have hc := ((hh.mdifferentiableAt (by simp)).hasMFDerivAt).comp r (hint x r)
      rw [hasMFDerivAt_iff_hasFDerivAt] at hc
      have h1 : HasDerivAt (fun r => h (Θ r x)) 1 r := by
        refine hasDerivAt_iff_hasFDerivAt.2 (hc.congr_fderiv (ContinuousLinearMap.ext_ring ?_))
        show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (Θ r x) ((1 : ℝ) • Z (Θ r x)) = (1 : ℝ) • (1 : ℝ)
        rw [one_smul, one_smul]
        exact hZ1 _ (hstay x hx r (abs_lt.2 hr))
      exact (h1.fun_sub (hasDerivAt_id' r)).congr_deriv (sub_self _)
    have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hd r hr).deriv)
      (show s ∈ Ioo (-δ) δ from abs_lt.1 (by linarith))
      (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨neg_lt_zero.2 hδ, hδ⟩)
    simp only [h0, sub_zero] at this
    linarith
  · rw [curveVelocity, mfderiv_one_of_isMIntegralCurve (hint p), h0]
    show W p + (1 - dW p) • Y p = v p
    have h1 : dW p = 1 := (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p) (hWp ⟨p, hp⟩)).trans (hv p hp)
    rw [h1, sub_self, zero_smul, add_zero]
    exact hWp ⟨p, hp⟩

end Manifold3.SeifertIsotopy.Thin
