/-
The handles of an aligned field in the flat balls of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedForm
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge

/-!
# Handles in flat balls

The coordinates of the handles of an aligned field are linear functions of those of the flat balls
about the zeros of a plug. We give a one-form on these balls that is small near the planes in which
the lines of the curves of the diagram arrive.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsFlat.exists_linear`: the linear map.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_flatForm`: the one-form.
-/

open Complex Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The product of a turn of the plane and a dilation by `l`. -/
private def flatEquiv (l α : ℝ) (hl : l ≠ 0) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (l * exp (α * I) * ⟨p 0, p 1⟩, l * p 2)
      map_add' := fun p q => Prod.ext (mul_add _ (⟨p 0, p 1⟩ : ℂ) ⟨q 0, q 1⟩) (mul_add _ _ _)
      map_smul' := fun r p => by
        have h1 : (⟨r * p 0, r * p 1⟩ : ℂ) = r • ⟨p 0, p 1⟩ := by apply Complex.ext <;> simp
        exact Prod.ext ((congrArg _ h1).trans (mul_smul_comm _ _ _)) (mul_left_comm _ _ _)
      invFun := fun q => spacePoint ((l * exp (α * I))⁻¹ * q.1, l⁻¹ * q.2)
      left_inv := fun p => by
        have h1 : (l * exp (α * I) : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hl) (exp_ne_zero _)
        dsimp only
        rw [inv_mul_cancel_left₀ h1, inv_mul_cancel_left₀ hl]
        ext i
        fin_cases i <;> rfl
      right_inv := fun q => by
        have h1 : (l * exp (α * I) : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hl) (exp_ne_zero _)
        exact Prod.ext (mul_inv_cancel_left₀ h1 q.1) (mul_inv_cancel_left₀ hl q.2) }

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B ρ : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}

/-- **The coordinates of a handle** are linear in the flat ball. -/
theorem AlignedField.IsFlat.exists_linear (hN : N.IsFlat ρ f) (j : Fin g ⊕ Fin g) :
    ∃ (l : ℝ) (E : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ), 0 < l ∧ ρ ^ 2 * l ^ 3 = μ ^ 2 ∧
      (∀ p, ‖(E p).1‖ ^ 2 = l ^ 2 * (p 0 ^ 2 + p 1 ^ 2) ∧ (E p).2 = l * p 2 ∧
        E !₂[p 0, p 1, -2 * p 2] = ((E p).1, -2 * (E p).2) ∧
        ∀ y, (conj (E p).1 * (E y).1).im = l ^ 2 * (p 0 * y 1 - p 1 * y 0)) ∧
      ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, l * ‖p‖ < 1 ∧ N.handle j p = f j (E p) := by
  obtain ⟨l, α, hl, h1, h2⟩ := hN j
  have h0 : normSq (l * exp (α * I)) = l ^ 2 := by
    rw [normSq_eq_norm_sq, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      sq_abs]
  refine ⟨l, flatEquiv l α hl.ne', hl, h1, fun p => ⟨?_, rfl, ?_, fun y => ?_⟩, fun p hp => ?_⟩
  · change ‖(l * exp (α * I) : ℂ) * ⟨p 0, p 1⟩‖ ^ 2 = _
    rw [← normSq_eq_norm_sq, normSq_mul, h0, normSq_mk]
    ring
  · exact Prod.ext rfl (mul_left_comm _ _ _)
  · change (conj (l * exp (α * I) * ⟨p 0, p 1⟩) * (l * exp (α * I) * ⟨y 0, y 1⟩)).im = _
    rw [map_mul, mul_mul_mul_comm, ← normSq_eq_conj_mul_self, h0, im_ofReal_mul, mul_im]
    simp only [conj_re, conj_im]
    ring
  · obtain ⟨q, rfl⟩ := exists_spacePoint p
    exact h2 q hp

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Functions on flat balls** can be extended from smaller closed balls. -/
theorem exists_eq_on_flatBalls [T2Space M] {J : Type*} [Finite J]
    {f : J → OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : ∀ j, IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j))
    (hs : ∀ j, (f j).source = {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1})
    (hd : Pairwise fun i j => Disjoint (f i).target (f j).target) {φ : J → ℂ × ℝ → ℝ}
    (hφ : ∀ j, ContDiffOn ℝ ∞ (φ j) (f j).source) {r : ℝ} (hr : r ^ 2 < 1) :
    ∃ u : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      ∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r ^ 2 → u (f j q) = φ j q := by
  classical
  have := Fintype.ofFinite J
  set s := (1 + r ^ 2) / 2 with hsr
  let Q (q : ℂ × ℝ) : ℝ := ‖q.1‖ ^ 2 + q.2 ^ 2
  have hQ : ContDiff ℝ ∞ Q := (contDiff_fst.norm_sq ℝ).add (contDiff_snd.pow 2)
  let χ (q : ℂ × ℝ) : ℝ := Real.smoothTransition ((s - Q q) / (s - r ^ 2))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub hQ).div_const _)
  let K : Set (ℂ × ℝ) := {q | Q q ≤ s}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hQ.continuous continuous_const)
      (isBounded_iff_forall_norm_le.2 ⟨1, fun q hq => ?_⟩)
    have h1 : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ s := hq
    have h2 : s ≤ 1 := by linarith
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith [sq_nonneg q.2])
    · exact (sq_le_one_iff_abs_le_one q.2).1 (by nlinarith [sq_nonneg ‖q.1‖])
  have hKs (j : J) : K ⊆ (f j).source := fun q hq => by
    rw [hs]
    exact lt_of_le_of_lt (show Q q ≤ s from hq) (by linarith)
  have hχ0 (q : ℂ × ℝ) (hq : q ∉ K) : χ q = 0 := by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
    linarith [not_le.1 (show ¬Q q ≤ s from hq)]
  refine ⟨fun x => ∑ j, (f j).target.indicator ((fun q => χ q * φ j q) ∘ (f j).symm) x,
    contMDiff_finsetSum fun j _ => (hf j).contMDiff_indicator (hχ.contDiffOn.mul (hφ j)) hK (hKs j)
      fun q _ hq => by simp [hχ0 q hq], fun j q hq => ?_⟩
  have hqs : q ∈ (f j).source := hKs j (hq.trans (by linarith))
  have hqt := (f j).map_source hqs
  refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij => indicator_of_notMem
    (fun h => disjoint_left.1 (hd hij) h hqt) _).trans ?_
  have h1 : χ q = 1 := Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2
    (by linarith [show Q q ≤ r ^ 2 from hq]))
  rw [indicator_of_mem hqt, Function.comp_apply, (f j).left_inv hqs, h1, one_mul]

/-- **A one-form that is small near the planes** in which the lines of the curves arrive. It has the
same differential as that of the aligned field. -/
theorem AlignedField.exists_flatForm [T2Space M] (N : AlignedField F A H P ν ε δ μ B) {r₀ : ℝ}
    (hr₀ : H.core ≤ r₀) (hB : r₀ < B) {F₀ : ExactField o} (hF₀ : F₀.form = F.form)
    (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j))
    (hd : Pairwise fun i j => Disjoint (f i).target (f j).target) (hN : N.IsFlat ρ f)
    {e : EuclideanSpace ℝ (Fin 3) → ℝ} (he : ContDiff ℝ ∞ e) (he0 : ∀ p, r₀ ≤ ‖p‖ → e p = 0) {r : ℝ}
    (hr : r ^ 2 < 1) (hNr : ∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B,
      ∃ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 < r ^ 2 ∧ f j q = N.handle j p) :
    ∃ α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡 3) α ∧
      extDeriv (𝓡 3) α = extDeriv (𝓡 3) N.form ∧
      (∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 < r ^ 2 →
        (∀ i, f j q ∉ N.handle i '' closedBall 0 r₀) → ∀ v : ℂ × ℝ,
          α (f j q) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) q v) =
            -(zeroSign j * ρ ^ 2 / 2 * (q.2 * (conj q.1 * v.1).im))) ∧
      ∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, ∀ y : EuclideanSpace ℝ (Fin 3),
        α (N.handle j p) (fun _ => mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y) =
          zeroSign j * μ ^ 2 * (H.form p (fun _ => y) - fderiv ℝ e p y) := by
  have hs (j) : (f j).source = {p : ℂ × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1} := (hf j).source_eq
  obtain ⟨u, hu, hu0, h1⟩ := N.exists_form_add_eq hr₀ hB hF₀ hf hN he he0
  choose ψ hψ h2 using fun j => (hf j).exists_potential
  obtain ⟨u', hu', h3⟩ := exists_eq_on_flatBalls (fun j => (hf j).isSmoothChart) hs hd hψ hr
  have hud : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => u x - u' x := hu.sub hu'
  have hdu := isSmoothForm_differential hud
  -- the derivative of the potential in a flat ball
  have h4 (j) (q : ℂ × ℝ) (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 < r ^ 2) (v : ℂ × ℝ) :
      F.form (f j q) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) q v) -
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u' (f j q) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) q v)) =
          -(zeroSign j * ρ ^ 2 / 2 * (q.2 * (conj q.1 * v.1).im)) := by
    have hqs : q ∈ (f j).source := (hs j).ge (hq.trans hr)
    have h5 : u' ∘ f j =ᶠ[𝓝 q] ψ j := by
      have h5 : Continuous fun q : ℂ × ℝ => ‖q.1‖ ^ 2 + q.2 ^ 2 := by fun_prop
      filter_upwards [(isOpen_lt h5 continuous_const).mem_nhds hq] with q' hq'
        using h3 j q' (le_of_lt hq')
    have h6 := (hu'.mdifferentiable (by simp) (f j q)).hasMFDerivAt.comp q
      ((hf j).isSmoothChart.mdifferentiable.mdifferentiableAt hqs).hasMFDerivAt
    have h7 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u' (f j q) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) q v) =
        fderiv ℝ (ψ j) q v := by
      rw [← mfderiv_eq_fderiv]
      exact congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A v) (h6.mfderiv.symm.trans h5.mfderiv_eq)
    rw [← hF₀, h2 j q hqs]
    change _ - mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u' (f j q) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) q v) = _
    rw [h7]
    exact sub_sub_cancel_left _ _
  have h5 (x : M) (v : TangentSpace (𝓡 3) x) :
      (N.form + differential (𝓡 3) fun x => u x - u' x) x (fun _ => v) = N.form x (fun _ => v) +
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x v) - (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u' x v) := by
    have h5 : (fun _ => v) = ![v] := funext fun i => by
      fin_cases i
      rfl
    have h6 := (hu.mdifferentiable (by simp) x).hasMFDerivAt.sub
      (hu'.mdifferentiable (by simp) x).hasMFDerivAt
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, h5,
      differential_apply (hud.mdifferentiable (by simp) x)]
    refine (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => N.form x ![v] + A v)
      h6.mfderiv).trans ?_
    exact (add_sub_assoc _ _ _).symm
  refine ⟨N.form + differential (𝓡 3) fun x => u x - u' x, N.isSmoothForm.add hdu, ?_,
    fun j q hq hqN v => ?_, fun j p hp y => ?_⟩
  · rw [extDeriv_add N.isSmoothForm hdu, differential,
      extDeriv_extDeriv (isSmoothForm_functionForm hud), add_zero]
  · have h6 : u =ᶠ[𝓝 (f j q)] 0 := by
      have h6 : IsClosed (⋃ i, N.handle i '' closedBall 0 r₀) := isClosed_iUnion_of_finite fun i =>
        ((isCompact_closedBall 0 r₀).image_of_continuousOn ((N.handle i).continuousOn.mono
          ((closedBall_subset_ball hB).trans (N.isScaled i).source_eq.ge))).isClosed
      filter_upwards [h6.isOpen_compl.mem_nhds fun h => (mem_iUnion.1 h).elim hqN] with x hx
        using hu0 x fun i hi => hx (mem_iUnion.2 ⟨i, hi⟩)
    have h7 : N.form (f j q) = F.form (f j q) := N.form_eq _ fun i hi => hqN i
      (image_mono (closedBall_subset_closedBall hr₀) hi)
    have h8 (y : TangentSpace (𝓡 3) (f j q)) :
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (f j q) y) = 0 := by
      rw [h6.mfderiv_eq]
      exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A y) mfderiv_const
    rw [h5, ← h4 j q hq v, h7, h8, add_zero]
  · obtain ⟨l, E, hl, hlμ, hE, hE'⟩ := hN.exists_linear j
    obtain ⟨q, hq, hqp⟩ := hNr j p hp
    have hEs {p} (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B) : E p ∈ (f j).source := by
      have h6 := (hE p).2.1
      have h7 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      rw [hs]
      change ‖(E p).1‖ ^ 2 + (E p).2 ^ 2 < 1
      rw [(hE p).1, h6]
      have h8 := pow_lt_one₀ (by positivity) (hE' p hp).1 two_ne_zero
      rw [mul_pow, h7] at h8
      linarith
    have hqE : q = E p := (f j).injOn ((hs j).ge (hq.trans hr)) (hEs hp)
      (hqp.trans (hE' p hp).2)
    have h6 : mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y =
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) (E p) (E y) := by
      have h6 : N.handle j =ᶠ[𝓝 p] f j ∘ E := by
        filter_upwards [isOpen_ball.mem_nhds hp] with p' hp' using (hE' p' hp').2
      have h7 := ((hf j).isSmoothChart.mdifferentiable.mdifferentiableAt (hEs hp)).hasMFDerivAt.comp
        p (E : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ).hasMFDerivAt
      exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A y)
        (h6.mfderiv_eq.trans h7.mfderiv)
    have h7 := h4 j (E p) (hqE ▸ hq) (E y)
    have h8 : F.form (N.handle j p) (fun _ => mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y) =
        F.form (f j (E p)) fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) (E p) (E y) :=
      congrArg₂ (fun (x : M) (v : EuclideanSpace ℝ (Fin 3)) => F.form x fun _ => v) (hE' p hp).2 h6
    have h9 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u' (N.handle j p)
        (mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y)) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u' (f j (E p))
          (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) (E p) (E y)) :=
      congrArg₂ (fun (x : M) (v : EuclideanSpace ℝ (Fin 3)) =>
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u' x v)) (hE' p hp).2 h6
    rw [(hE p).2.1, (hE p).2.2.2 y] at h7
    rw [h5, h1 j p hp y, h8, h9]
    have h10 {a b c k : ℝ} (h : a - b = -(zeroSign j * ρ ^ 2 / 2 * (l * p 2 *
        (l ^ 2 * (p 0 * y 1 - p 1 * y 0))))) : a + k * (c + p 2 * (p 0 * y 1 - p 1 * y 0) / 2) - b =
          zeroSign j * μ ^ 2 * c + (k - zeroSign j * μ ^ 2) *
            (c + p 2 * (p 0 * y 1 - p 1 * y 0) / 2) := by
      rw [← hlμ]
      linear_combination h
    refine (h10 h7).trans ?_
    rw [sub_self, zero_mul, add_zero]

end SeibergWitten.HeegaardPlug
