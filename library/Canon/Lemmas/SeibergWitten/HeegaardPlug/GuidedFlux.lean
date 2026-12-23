/-
The fluxes of two solutions for a guided field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedSequence
import Canon.Lemmas.SeibergWitten.MovingPath.CurvatureTails
import Canon.Lemmas.SeibergWitten.MovingPath.FlowMass
import Canon.Lemmas.SeibergWitten.MovingPath.MassInTime

/-!
# The fluxes of two solutions for a guided field

A field that follows a holomorphic disc is stopped at late times, and perhaps mixed with its early
end. We consider two sequences of solutions for larger and larger multiples of it, and the fluxes of
their curvatures through the velocity of the one-forms of the stopped field. They are nearly the
same if the fluxes of the limit currents are small.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.eventually_abs_integral_le`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The energy of the velocity in all intervals of time. -/
theorem setIntegral_velocity_le {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {E : ℝ}
    (hE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E) (a b : ℝ) :
    ∫ p in Icc a b ×ˢ univ, (∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 +
      ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2) ∂(volume.prod (frameVolume e)) ≤ E := by
  rcases le_or_gt a b with h | h
  · rw [setIntegral_velocity he hz h]
    exact hE a b h
  · rw [Icc_eq_empty h.not_ge, empty_prod, setIntegral_empty]
    simpa using hE a a le_rfl

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {A : Set M} {G₁ G₂ : ExactField o} {G : ℝ → ExactField o}
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- **The fluxes of two solutions for a guided field** through the velocity of the one-forms are
nearly the same, if those of their limit currents are small. The field of the solutions may be mixed
with the early end. -/
theorem AlignedField.IsGuided.eventually_abs_integral_le (h : N.IsGuided K κ ℓ η q G ξ V)
    (hG : IsMovingField G A G₁ G₂) {K₁ κ₁ : ℝ} (hκ₁ : 0 < κ₁)
    (hK₁ : ∀ s x, ‖deriv (fun s => formField N.frame (G s).form x) s‖ ≤ K₁ * Real.exp (-κ₁ * |s|))
    {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (hf : ∀ k x, f k x = -N.frame k x)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hu1 : ∀ x, direction N.isFrame u x ⬝ᵥ direction N.isFrame u x = 1) {D : ℝ}
    {v : ℕ → ℝ → M → Fin 3 → ℝ} (hv : ∀ n, IsMeanField N.frame D G (v n)) {v₀ : ℝ → M → Fin 3 → ℝ}
    {r : ℕ → ℝ} {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ j, IsLargeSequence N.isFrame u v v₀ r (z j)) {E : ℝ}
    (hE : ∀ j n a b, a ≤ b →
      ∫ t in a..b, fieldNorm N.frame 0 (timeDeriv 1 (z j n) t) ^ 2 ≤ E * r n)
    (hE' : ∀ j, ∃ E', ∀ᶠ n in atTop, ∀ s, ∫ p in Icc s (s + 1) ×ˢ univ, energyDensity N.isFrame u
      (fun t => r n • v n t) (z j n) p.1 p.2 ∂(volume.prod (frameVolume N.frame)) ≤ E' * r n)
    {τ : Fin 2 → ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ j n, IsZeroForm N.isFrame u (fun t => r n • v n t) (z j n) (τ j n))
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {Λ : Fin 2 → PathForm M →ₗ[ℝ] ℝ}
    (hΛ : ∀ j, TendsToCurrent N.frame v₀ U (τ j) (Λ j)) {δ₁ δ₂ : ℝ}
    (hδ : ∀ j, ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, χ t ∈ Icc 0 1) →
      |Λ j (fun s x => χ s • deriv (fun s => formField N.frame (G s).form x) s, 0)| ≤ δ₁)
    (hδ' : 4 * π * (2 * δ₁) < δ₂) : ∀ᶠ n in (U : Filter ℕ),
      |∫ t, ∫ y, -deriv (fun t => stoppedForm f G G₁ G₂ (Real.log (r n) ^ 2) t y) t ⬝ᵥ
        (starCurvature N.isFrame u (z 0 n t).1 y - starCurvature N.isFrame u (z 1 n t).1 y)
          ∂frameVolume N.frame| ≤ δ₂ := by
  have hfr : G₁.frame = N.frame := (hG.frame_eq 0).symm.trans (h.frame_eq 0)
  have hfG (k : Fin 3) (x : M) : f k x = -G₁.frame k x := by rw [hf, hfr]
  have hN : Continuous fun x => N.field x ⬝ᵥ N.field x :=
    N.contMDiff.continuous.dotProduct N.contMDiff.continuous
  have hr := (hz 0).tendsto_strength
  have hD (n : ℕ) (t : ℝ) (x : M) := (hv n).derivSize_le t x
  have hK {m : ℝ} : IsCompact {x | m ≤ N.field x ⬝ᵥ N.field x} :=
    (isClosed_le continuous_const hN).isCompact
  have hKK' {m m' : ℝ} (hm : m < m') : {x | m' ≤ N.field x ⬝ᵥ N.field x} ⊆
      interior {x | m ≤ N.field x ⬝ᵥ N.field x} :=
    subset_interior_iff.2 ⟨{x | m < N.field x ⬝ᵥ N.field x}, isOpen_lt continuous_const hN,
      fun _ => hm.trans_le, fun _ => le_of_lt (α := ℝ)⟩
  have hX (t : ℝ) (x : M) (hx : ¬ 1 ≤ N.field x ⬝ᵥ N.field x) :
      deriv (fun s => formField N.frame (G s).form x) t = 0 := by
    have h1 (s : ℝ) : formField N.frame (G s).form x = formField N.frame N.form x := by
      funext k
      exact congrArg (fun L => L fun _ => N.frame k x) (h.form_eq s x fun j p hp _ hpx =>
        hx (hpx ▸ (h.isLineMap j p hp).dotProduct_self.ge))
    simp only [h1, deriv_const]
  have hF (n : ℕ) (t : ℝ) (x : M) (hx : 1 / 2 ≤ N.field x ⬝ᵥ N.field x) :
      1 / 4 ≤ v n t x ⬝ᵥ v n t x := by
    linarith [(h.eq_and_le_of_mem ((hv n).mem_closedConvexHull t x)).2]
  choose E' hE' using hE'
  choose C hC hmass using fun j => exists_forall_mass_le (he := N.isFrame) hu hu1 D (E' j)
    (show (0 : ℝ) < 1 / 4 by norm_num) hK hK (hKK' (show (1 / 2 : ℝ) < 3 / 4 by norm_num))
  have hlog : Tendsto (fun n => Real.log (r n) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop).comp hr
  refine (hz 0).eventually_abs_integral_le hu hu1 (hτ 0) hU (hΛ 0) (hz 1) (hτ 1) (hΛ 1)
    (hK (m := 1)) (hK (m := 3 / 4)) (hKK' (by norm_num)) hκ₁ (show (0 : ℝ) < 1 / 4 by norm_num)
    (D := max D ((1 + 2 / κ₁) * K₁)) (E := max (max (C 0) (C 1)) E)
    (fun n t y => ⟨(hD n t y).trans (le_max_left _ _), fun hy => hF n t y ?_⟩) ?_ ?_
    (W := fun n t y => -deriv (fun t => stoppedForm f G G₁ G₂ (Real.log (r n) ^ 2) t y) t)
    (X := fun t y => deriv (fun s => formField N.frame (G s).form y) t) (fun n => ?_) ?_
    (fun R => ?_) (fun n t y hy => ?_) (fun n t y => ?_) (δ := 2 * δ₁) (fun χ h1 h2 h3 => ?_) hδ'
  · exact (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans hy
  · have h1 (j : Fin 2) : ∀ᶠ n in (U : Filter ℕ), ∀ s, ∫ p in Icc (s - 1) (s + 2) ×ˢ
        {x | 3 / 4 ≤ N.field x ⬝ᵥ N.field x}, |r n * √(v n p.1 p.2 ⬝ᵥ v n p.1 p.2) -
          ‖(z j n p.1).2 p.2‖ ^ 2| ∂(volume.prod (frameVolume N.frame)) ≤ C j := by
      filter_upwards [hU (hE' j), hU (hr.eventually_ge_atTop (C j))] with n h1 h2
      exact hmass j h2 (hv n).isSmoothFunctionFamily (fun t x => ⟨hD n t x, hF n t x⟩)
        ((hz j).isFlowOn n) h1
    filter_upwards [h1 0, h1 1] with n h1 h2 s x hx
    rcases hx with rfl | rfl
    exacts [(h1 s).trans (by simp), (h2 s).trans (by simp)]
  · have h1 (j : Fin 2) (n : ℕ) (hn : 0 ≤ r n) (R : ℝ) :=
      (setIntegral_velocity_le N.isFrame ((hz j).isFlowOn n).1 (hE j n) (-R) R).trans
        (mul_le_mul_of_nonneg_right (le_max_right (max (C 0) (C 1)) E) hn)
    filter_upwards [hU (hr.eventually_ge_atTop 0)] with n hn R x hx
    rcases hx with rfl | rfl
    exacts [h1 0 n hn R, h1 1 n hn R]
  · exact ContMDiff.neg (hG.isSmoothFunctionFamily_stoppedForm hfG _).deriv
  · exact IsSmoothFunctionFamily.deriv (hfr ▸ hG.contMDiff_form)
  · filter_upwards [hU (hlog.eventually_gt_atTop R)] with n hn t ht
    funext y
    have h1 : (fun t => stoppedForm f G G₁ G₂ (Real.log (r n) ^ 2) t y) =ᶠ[𝓝 t]
        fun s => -formField N.frame (G s).form y := by
      filter_upwards [(continuous_abs.tendsto t).eventually_lt_const ((abs_le.2 ht).trans_lt hn)]
        with s hs
      rw [stoppedForm_of_abs_le hfG _ _ hs.le, hfr]
    rw [h1.deriv_eq, deriv.fun_neg, neg_neg]
  · have h1 := hG.norm_deriv_stoppedForm_le hfG one_pos (x := y) (K := 0) (fun s => by
      rw [hfr, hX s y hy, norm_zero, zero_mul]) (sq_nonneg (Real.log (r n))) t
    rw [mul_zero, zero_mul, norm_le_zero_iff] at h1
    rw [h1, neg_zero]
  · rw [norm_neg]
    exact (hG.norm_deriv_stoppedForm_le hfG hκ₁ (fun s => hfr ▸ hK₁ s y) (sq_nonneg _) t).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · refine (abs_sub _ _).trans ?_
    linarith [hδ 0 χ h1 h2 h3, hδ 1 χ h1 h2 h3]

end SeibergWitten.HeegaardPlug
