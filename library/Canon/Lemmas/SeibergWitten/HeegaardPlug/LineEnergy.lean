/-
The energy of solutions for moving fields that run forward.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ForwardMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearGradient
import Canon.Lemmas.SeibergWitten.MovingPath.EnergyOfMass
import Canon.Lemmas.SeibergWitten.MovingPath.FlowMass

/-!
# The energy of solutions for moving fields

We consider moving fields whose values are means of those of a field that runs forward. Large
multiples of them are perturbations of the Seiberg-Witten equations on the product of the line with
a closed three-manifold. The energy of the solutions in unit intervals of time is at most a multiple
of the factor, if their masses on some closed pages are bounded: elsewhere a function grows along
the field, and near the zeros the field is nearly a gradient.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RunsForward.exists_integral_energyDensity_le`
-/

open Manifold MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {A C : Set M} {G : ℝ → ExactField o} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- Near its zeros the aligned field is nearly a gradient, also for the frame of a field that runs
forward. -/
private theorem AlignedField.RunsForward.exists_gradient_sub_le (h : N.RunsForward e C G)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hμ : 0 < μ) (hB : H.core < B) :
    ∃ (f : M → ℝ) (D : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      ∀ y k, |N.field y k - frameDeriv e k f y| ≤ D * (N.field y ⬝ᵥ N.field y) := by
  obtain ⟨f, D, hf, hfN⟩ := N.exists_gradient_sub_le hμ hB
  obtain ⟨c', hc', h1⟩ := h.exists_forall_le hB
  obtain ⟨D', hD'⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun y => N.field y - fun k => frameDeriv e k f y) (N.contMDiff.continuous.sub
      (FrameHodge.contMDiff_frameDeriv_pi he hf).continuous).continuousOn
  refine ⟨f, max D (D' / c'), hf, fun y k => ?_⟩
  have h0 : 0 ≤ N.field y ⬝ᵥ N.field y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  by_cases hy : y ∈ C
  · have h2 : |N.field y k - frameDeriv e k f y| ≤ D' := (norm_le_pi_norm _ k).trans (hD' y trivial)
    calc _ ≤ D' := h2
      _ = D' / c' * c' := (div_mul_cancel₀ _ hc'.ne').symm
      _ ≤ D' / c' * (N.field y ⬝ᵥ N.field y) :=
        mul_le_mul_of_nonneg_left (h1 y hy).1 (div_nonneg ((abs_nonneg _).trans h2) hc'.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h0
  · have h2 : frameDeriv e k f y = N.gradient f y k := by
      rw [ExactField.gradient, frameDeriv, frameDeriv, h.frame_eq_of_notMem y hy]
    exact h2 ▸ (hfN y k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)

/-- **The energy of the solutions for a field that runs forward** in unit intervals of time, from
their masses on some closed pages. The function `τ` grows along the aligned field, off these pages
and the zeros. -/
theorem AlignedField.RunsForward.exists_integral_energyDensity_le [MeasurableSpace M]
    [BorelSpace M] (h : N.RunsForward e C G)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hμ : 0 < μ)
    (hB : H.radius 0 < B) (hA : IsClosed A) (hFA : Disjoint F.screen A) {τ : M → ℝ}
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ τ)
    (hτN : ∀ x ∉ interior F.screen, N.field x ≠ 0 → 0 < N.gradient τ x ⬝ᵥ N.field x)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu1 : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) (D₁ E : ℝ) :
    ∃ K, ∀ r ≥ K, ∀ v, IsMeanField e D₁ G v → ∀ z,
      IsFlowOn he u (fun t _ => (r • v t, 0)) univ z →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E * r) →
      (∀ s, ∫ p in Icc s (s + 1) ×ˢ F.screen, |r - ‖(z p.1).2 p.2‖ ^ 2|
        ∂(volume.prod (frameVolume e)) ≤ E) → ∀ s,
      ∫ p in Icc s (s + 1) ×ˢ univ, MovingPath.energyDensity he u (fun t => r • v t) z p.1 p.2
        ∂(volume.prod (frameVolume e)) ≤ K * r := by
  have hHB : H.core < B := (H.le_radius 0 le_rfl).trans_lt hB
  have hN : Continuous fun x => N.field x ⬝ᵥ N.field x :=
    N.contMDiff.continuous.dotProduct N.contMDiff.continuous
  have hN0 (x : M) : 0 ≤ N.field x ⬝ᵥ N.field x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hS (x : M) (hx : x ∈ F.screen) : N.field x ⬝ᵥ N.field x = 1 := by
    obtain ⟨h1, h2⟩ := N.field_eq_of_notMem hA hB (disjoint_left.1 hFA hx)
    rwa [← h1] at h2
  obtain ⟨c₂, hc₂, hC⟩ := h.exists_forall_le hHB
  have hvC {D : ℝ} {v : ℝ → M → Fin 3 → ℝ} (hv : IsMeanField e D G v) (t : ℝ) {y : M}
      (hy : y ∉ C) : v t y = N.field y := hv.eq_of_forall (fun s => h.field_eq s hy) t
  -- near the zeros it is nearly a gradient
  obtain ⟨f₀, D₀, hf₀, hfN⟩ := h.exists_gradient_sub_le he hμ hHB
  obtain ⟨D, hD, hD', hD4⟩ : ∃ D, D₀ ≤ D ∧ D₁ ≤ D ∧ c₂⁻¹ ≤ D := ⟨max D₀ (max D₁ c₂⁻¹), by simp⟩
  have hD0 : 0 ≤ D := (inv_pos.2 hc₂).le.trans hD4
  obtain ⟨c', hc', h₁⟩ := MovingPath.exists_integral_energyDensity_le_of_mass (he := he) hu
    hu1 N.contMDiff hf₀ D (fun y k => (hfN y k).trans (mul_le_mul_of_nonneg_right hD (hN0 y))) hc₂
  -- the mass off the zeros
  obtain ⟨f, hf, hfz, hfg⟩ := h.exists_growsAt hHB hFA hτ hτN
    (O := {x | N.field x ⬝ᵥ N.field x < c'}) fun j =>
    (isOpen_lt hN continuous_const).mem_nhds (by
      have h1 := (N.isScaled j).field_apply 0 (mem_ball_self (H.core_pos.trans hHB))
      rw [H.field_zero, smul_zero] at h1
      simpa [h1] using hc')
  obtain ⟨W, k, hW, hSW, hk, hWk⟩ :=
    exists_isOpen_growsAt isOpen_interior.isClosed_compl.isCompact hfg
  have hgr (s : ℝ) (y : M) : (G s).gradient f y = fun k => frameDeriv e k f y := by
    funext k
    rw [ExactField.gradient, h.frame_eq]
  simp only [hgr] at hWk
  have hA₁ : IsCompact (closure {y | (fun k => frameDeriv e k f y) ≠ 0}) :=
    isClosed_closure.isCompact
  obtain ⟨m, hm, hAm⟩ := hA₁.exists_forall_le' hN.continuousOn (a := 0) fun y hy => by
    refine (hN0 y).lt_of_ne fun h1 => ?_
    obtain ⟨j, rfl⟩ := AlignedField.exists_handle_eq hHB (dotProduct_self_eq_zero.1 h1.symm)
    refine mem_closure_iff_frequently.1 hy ?_
    filter_upwards [(hfz j).eventually_nhds] with x hx
    simp only [not_not]
    have hx' : f =ᶠ[𝓝 x] fun _ => f (N.handle j 0) := hx
    funext k
    rw [frameDeriv, hx'.mfderiv_eq.trans mfderiv_const]
    rfl
  have hm1 : 0 < min m 1 := lt_min hm one_pos
  have hlt {y : M} (hy : m ≤ N.field y ⬝ᵥ N.field y ∨ N.field y ⬝ᵥ N.field y = 1) :
      min m 1 / 2 < N.field y ⬝ᵥ N.field y := by
    refine (half_lt_self hm1).trans_le ?_
    obtain hy | hy := hy
    exacts [(min_le_left _ _).trans hy, hy ▸ min_le_right _ _]
  obtain ⟨C₁, hC₁, h₂⟩ := MovingPath.exists_mass_le_of_growing (he := he) hu hu1 D E
    (c := √(min c₂ (min m 1 / 2))) (by positivity) hk
    (O := {y | min m 1 / 2 < N.field y ⬝ᵥ N.field y}) (K := Wᶜ) (L := F.screen)
    (Z := {y | c' ≤ N.field y ⬝ᵥ N.field y}) (isOpen_lt continuous_const hN) hA₁
    (fun y hy => hlt (.inl (hAm y hy))) hW.isClosed_compl.isCompact F.isCompact_screen
    (compl_subset_comm.1 hSW) (fun y hy => hlt (.inr (hS y hy))) hf (fun y hy k =>
      congrFun (not_not.1 fun h1 => hy (subset_closure h1)) k)
  obtain ⟨C₂, h₃⟩ := h₁ (max E C₁)
  refine ⟨C₁ + |C₂|, fun r hr v hv z hz hE hm s => ?_⟩
  have hr1 : C₁ ≤ r := by linarith [abs_nonneg C₂]
  have hr0 : 0 < r := by linarith
  have hvD (t : ℝ) (y : M) : MovingPath.derivSize e 3 v t y ≤ D := (hv.derivSize_le t y).trans hD'
  refine (h₃ v r z s (by linarith [le_abs_self C₂]) hv.isSmoothFunctionFamily
    (fun t _ y => ⟨hvD t y, fun hy => hvC hv t fun hyC => (hC y hyC).1.not_gt hy, fun hy => ?_⟩)
      hz ?_ ?_).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₂]) hr0.le)
  · have h4 : c₂ ≤ v t y ⬝ᵥ v t y := by
      by_cases hyC : y ∈ C
      exacts [(hC y hyC).2 _ v hv t, hvC hv t hyC ▸ hy]
    calc (1 : ℝ) = c₂⁻¹ * c₂ := (inv_mul_cancel₀ hc₂.ne').symm
      _ ≤ _ := mul_le_mul hD4 h4 hc₂.le hD0
  · refine (MovingPath.setIntegral_velocity he hz.1 (by linarith)).trans_le ?_
    exact (hE _ _ (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0.le)
  · refine (h₂ _ r z hr1 hv.isSmoothFunctionFamily (fun t y hy => ⟨hvD t y, ?_⟩)
      (fun t y hy => ⟨?_, fun hy' => ?_⟩) hz hE (fun s => ?_) s).trans (le_max_right _ _)
    · refine Real.sqrt_le_sqrt ?_
      by_cases hyC : y ∈ C
      exacts [(min_le_left _ _).trans ((hC y hyC).2 _ v hv t),
        (min_le_right _ _).trans (hvC hv t hyC ▸ le_of_lt hy)]
    · exact le_dotProduct_of_mem (fun s => (hWk s y (not_not.1 hy)).1) (hv.mem_closedConvexHull t y)
    · have hy' : ¬ N.field y ⬝ᵥ N.field y < c' := not_lt.2 hy'
      exact le_dotProduct_of_mem (fun s => (hWk s y (not_not.1 hy)).2 hy')
        (hv.mem_closedConvexHull t y)
    · refine (setIntegral_congr_fun (measurableSet_Icc.prod F.isCompact_screen.measurableSet)
        fun p hp => ?_).trans_le (hm s)
      have h4 : v p.1 p.2 = N.field p.2 := hvC hv _ fun hyC =>
        disjoint_left.1 hFA hp.2 (h.subset hyC)
      rw [h4, hS _ hp.2, Real.sqrt_one, mul_one]

end SeibergWitten.HeegaardPlug
