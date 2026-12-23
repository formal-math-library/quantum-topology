/-
Change of fibre chart: velocities of shadows in two fibre charts, and regularity of shadows in
one fibre chart around each point.
-/
import Canon.Lemmas.Skein.Fibred.ChartFacts
import Canon.Lemmas.Skein.Fibred.Charts

/-!
# Change of fibre chart

Two fibre charts of a map `p : M → F` over charts `e`, `e'` of `F` differ by a map of the form
`(x, y, z) ↦ (g (x, y), h (x, y, z))`, where `g = e' ∘ e⁻¹` is the change of base charts.  Hence
`g` is differentiable wherever an interior point of `M` lies over the base point, its
differential there is invertible, and it carries the velocity of the shadow of a curve read in
`e` to the velocity read in `e'`.  It follows that the shadows of a core system are regular as
soon as the conditions of regularity hold in one fibre chart around each point.

## Main statements

* `Skein.Fibred.IsFibreChart.exists_hasFDerivAt_symm_comp`: the change of base charts is
  differentiable at the shadow of an interior point.
* `Skein.Fibred.IsFibreChart.exists_linearEquiv_deriv`: the linear automorphism of the plane
  carrying the velocities of shadows in one fibre chart to those in another.
* `Skein.Fibred.isRegularOver_of_exists_isFibreChart`: regularity in one fibre chart around each
  point.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

/-- The point of `ℝ³` over the point `v` of the plane at the height `z` has shadow `v`. -/
theorem shadow_planeLift_add_heightLift (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    (!₂[(planeLift v + heightLift z) 0, (planeLift v + heightLift z) 1] :
      EuclideanSpace ℝ (Fin 2)) = v := by
  ext i
  fin_cases i <;> simp [planeLift, heightLift, ContinuousLinearMap.toSpanSingleton_apply]

namespace IsFibreChart

/-- **The change of base charts is differentiable.**  For two fibre charts over the charts `e`
and `e'` of the base, the change of charts `e' ∘ e⁻¹` is differentiable at the image of the
shadow of an interior point of `M` lying over both domains, and near that image it is defined:
`e⁻¹` takes its values in the domain of `e'`. -/
theorem exists_hasFDerivAt_symm_comp (h : IsFibreChart o p e ψ) (h' : IsFibreChart o p e' ψ')
    {x : M} (hx : I.IsInteriorPoint x) (hxe : p x ∈ e.source) (hxe' : p x ∈ e'.source) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun v => e' (e.symm v)) L (e (p x)) ∧
        ∀ᶠ v in 𝓝 (e (p x)), e.symm v ∈ e'.source := by
  have hxr : x ∈ range ψ := h.mem_range x hx hxe
  have hxr' : x ∈ range ψ' := h'.mem_range x hx hxe'
  set q₀ : EuclideanSpace ℝ (Fin 3) := fibreInv ψ x with hq₀
  have hψq₀ : ψ q₀ = x := h.apply_fibreInv hxr
  have ha₀ : e (p x) = Reidemeister.shadowL q₀ := h.chart_proj_fibreInv hxr
  -- the horizontal plane through the point over `x`
  set lift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun v =>
    planeLift v + heightLift (q₀ 2) with hlift
  have hlift0 : lift (e (p x)) = q₀ := by
    rw [ha₀]
    exact planeLift_add_heightLift q₀
  have hliftsm : ContDiff ℝ ∞ lift := planeLift.contDiff.add contDiff_const
  have hmem : ψ (lift (e (p x))) ∈ range ψ' := by
    rw [hlift0, hψq₀]
    exact hxr'
  -- the change of charts, through the fibre charts
  set τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    Reidemeister.shadowL (fibreInv ψ' (ψ (lift v))) with hτ
  have hτsm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ τ
      (e (p x)) :=
    Reidemeister.shadowL.contDiff.contMDiff.contMDiffAt.comp (e (p x))
      ((h'.contMDiffAt_fibreInv hmem).comp (e (p x))
        (h.contMDiff.contMDiffAt.comp (e (p x)) hliftsm.contMDiff.contMDiffAt))
  have hτd : HasFDerivAt τ (fderiv ℝ τ (e (p x))) (e (p x)) :=
    ((contMDiffAt_iff_contDiffAt.1 hτsm).differentiableAt (by simp)).hasFDerivAt
  have hev : ∀ᶠ v in 𝓝 (e (p x)), ψ (lift v) ∈ range ψ' :=
    (h.contMDiff.continuous.comp hliftsm.continuous).continuousAt.preimage_mem_nhds
      (h'.isOpen_range.mem_nhds hmem)
  have hpv : ∀ v, p (ψ (lift v)) = e.symm v := fun v => by
    rw [h.proj, shadow_planeLift_add_heightLift]
  refine ⟨fderiv ℝ τ (e (p x)), hτd.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hev] with v hv
    rw [← hpv v]
    exact h'.chart_proj_fibreInv hv
  · filter_upwards [hev] with v hv
    rw [← hpv v]
    obtain ⟨q', hq'⟩ := hv
    rw [← hq']
    exact h'.proj_mem_source q'

/-- **Change of fibre chart.**  At a point `x` of the base in the domains of two fibre charts
there is a linear automorphism `L` of the plane, the differential of the change of base charts,
which carries the velocity of the shadow read in the first chart to its velocity read in the
second, for every smooth curve of `M` through an interior point over `x`. -/
theorem exists_linearEquiv_deriv (h : IsFibreChart o p e ψ) (h' : IsFibreChart o p e' ψ')
    {x : F} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ (σ : ℝ → M) (s : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) I ∞ σ s → I.IsInteriorPoint (σ s) →
        p (σ s) = x →
        deriv (fun t => e' (p (σ t))) s = L (deriv (fun t => e (p (σ t))) s) := by
  by_cases hex : ∃ y, I.IsInteriorPoint y ∧ p y = x
  swap
  · exact ⟨LinearEquiv.refl ℝ _, fun σ s _ hint hp => absurd ⟨σ s, hint, hp⟩ hex⟩
  obtain ⟨y, hy, rfl⟩ := hex
  obtain ⟨L₀, hL₀, hev⟩ := h.exists_hasFDerivAt_symm_comp h' hy hx hx'
  obtain ⟨L₀', hL₀', hev'⟩ := h'.exists_hasFDerivAt_symm_comp h hy hx' hx
  -- the two differentials are inverse to each other
  have hl : Function.LeftInverse L₀' L₀ := by
    have hc : HasFDerivAt (fun v => e (e'.symm (e' (e.symm v)))) (L₀'.comp L₀) (e (p y)) := by
      have h0 : HasFDerivAt (fun v => e (e'.symm v)) L₀' (e' (e.symm (e (p y)))) := by
        rw [e.left_inv hx]
        exact hL₀'
      exact h0.comp (e (p y)) hL₀
    have hid : HasFDerivAt (fun v => e (e'.symm (e' (e.symm v))))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (e (p y)) :=
      (hasFDerivAt_id (e (p y))).congr_of_eventuallyEq (by
        filter_upwards [hev] with v hv
        rw [e'.left_inv hv, e.right_inv (by rw [h.target_eq]; exact mem_univ _)]
        rfl)
    intro v
    exact DFunLike.congr_fun (hc.unique hid) v
  have hr : Function.RightInverse L₀' L₀ := by
    have hc : HasFDerivAt (fun v => e' (e.symm (e (e'.symm v)))) (L₀.comp L₀') (e' (p y)) := by
      have h0 : HasFDerivAt (fun v => e' (e.symm v)) L₀ (e (e'.symm (e' (p y)))) := by
        rw [e'.left_inv hx']
        exact hL₀
      exact h0.comp (e' (p y)) hL₀'
    have hid : HasFDerivAt (fun v => e' (e.symm (e (e'.symm v))))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (e' (p y)) :=
      (hasFDerivAt_id (e' (p y))).congr_of_eventuallyEq (by
        filter_upwards [hev'] with v hv
        rw [e.left_inv hv, e'.right_inv (by rw [h'.target_eq]; exact mem_univ _)]
        rfl)
    intro v
    exact DFunLike.congr_fun (hc.unique hid) v
  refine ⟨(ContinuousLinearEquiv.equivOfInverse L₀ L₀' hl hr).toLinearEquiv,
    fun σ s hσ hint hp => ?_⟩
  have hsr : σ s ∈ range ψ := h.mem_range _ hint (by rw [hp]; exact hx)
  have hnhds : σ ⁻¹' range ψ ∈ 𝓝 s :=
    hσ.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hsr)
  have hc1 : (fun t => e (p (σ t))) =ᶠ[𝓝 s]
      fun t => Reidemeister.shadowL (fibreInv ψ (σ t)) := by
    filter_upwards [hnhds] with t ht
    exact h.chart_proj_fibreInv ht
  have hd : HasDerivAt (fun t => e (p (σ t))) (deriv (fun t => e (p (σ t))) s) s := by
    have hsm : DifferentiableAt ℝ (fun t => fibreInv ψ (σ t)) s :=
      (h.deriv_chart_shadow hσ hsr).1.differentiableAt (by simp)
    have hsh : DifferentiableAt ℝ (fun t => Reidemeister.shadowL (fibreInv ψ (σ t))) s :=
      Reidemeister.shadowL.differentiableAt.comp s hsm
    exact (hsh.congr_of_eventuallyEq hc1).hasDerivAt
  have hc2 : (fun t => e' (p (σ t))) =ᶠ[𝓝 s] fun t => e' (e.symm (e (p (σ t)))) := by
    filter_upwards [hnhds] with t ht
    obtain ⟨q, hq⟩ := ht
    have hsrc : p (σ t) ∈ e.source := by
      rw [← hq]
      exact h.proj_mem_source q
    rw [e.left_inv hsrc]
  rw [hc2.deriv_eq]
  have hL : HasFDerivAt (fun v => e' (e.symm v)) L₀ (e (p (σ s))) := by
    rw [hp]
    exact hL₀
  exact (hL.comp_hasDerivAt s hd).deriv

end IsFibreChart

/-- **Regularity in one fibre chart.**  The shadows of a core system are regular over `Q` as
soon as, at every parameter with shadow in `Q`, the velocity of the shadow is nonzero in some
fibre chart, at every pair of different parameter points with the same shadow in `Q` the two
velocities are linearly independent in some fibre chart, and no three different parameter points
have the same shadow in `Q`. -/
theorem isRegularOver_of_exists_isFibreChart {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) {Q : Set F}
    (h1 : ∀ i s, p (c i s) ∈ Q → ∃ e ψ, IsFibreChart o p e ψ ∧ p (c i s) ∈ e.source ∧
      deriv (fun s => e (p (c i s))) s ≠ 0)
    (h2 : ∀ i j s s', p (c i s) ∈ Q → p (c i s) = p (c j s') →
      ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) → ∃ e ψ, IsFibreChart o p e ψ ∧ p (c i s) ∈ e.source ∧
        LinearIndependent ℝ
          ![deriv (fun s => e (p (c i s))) s, deriv (fun s => e (p (c j s))) s'])
    (h3 : ∀ i j k s s' s'', p (c i s) ∈ Q → p (c i s) = p (c j s') → p (c j s') = p (c k s'') →
      (i = j ∧ ∃ m : ℤ, s' = s + m) ∨ (j = k ∧ ∃ m : ℤ, s'' = s' + m) ∨
        (i = k ∧ ∃ m : ℤ, s'' = s + m)) :
    IsRegularOver o p c Q := by
  refine ⟨fun e ψ h i s hQ hs => ?_, fun e ψ h i j s s' hQ hs hij hne => ?_, h3⟩
  · obtain ⟨e₀, ψ₀, h₀, hs₀, hne₀⟩ := h1 i s hQ
    obtain ⟨L, hL⟩ := h₀.exists_linearEquiv_deriv h hs₀ hs
    rw [hL (c i) s (hc.1 i).contMDiffAt (hc.2.2.2.2 i s) rfl]
    exact fun h0 => hne₀ (L.map_eq_zero_iff.1 h0)
  · obtain ⟨e₀, ψ₀, h₀, hs₀, hli⟩ := h2 i j s s' hQ hij hne
    obtain ⟨L, hL⟩ := h₀.exists_linearEquiv_deriv h hs₀ hs
    rw [hL (c i) s (hc.1 i).contMDiffAt (hc.2.2.2.2 i s) rfl,
      hL (c j) s' (hc.1 j).contMDiffAt (hc.2.2.2.2 j s') hij.symm]
    have hmap := hli.map' (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (LinearMap.ker_eq_bot.2 L.injective)
    have hfun : ![L (deriv (fun t => e₀ (p (c i t))) s), L (deriv (fun t => e₀ (p (c j t))) s')] =
        ⇑(L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘
          ![deriv (fun t => e₀ (p (c i t))) s, deriv (fun t => e₀ (p (c j t))) s'] := by
      ext k : 1
      fin_cases k <;> rfl
    rw [hfun]
    exact hmap

end Skein.Fibred
