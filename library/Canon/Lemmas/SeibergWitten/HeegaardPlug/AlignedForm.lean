/-
The one-form of an aligned field in its handles.
-/
import Canon.Lemmas.Schoenflies.BallSeparates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatPotential
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck

/-!
# The one-form of an aligned field

An aligned field has a small handle in the place of each zero of a plug. There its one-form is that
of the handle, up to a differential.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsScaled.exists_potential`: a field that is like one on
  `ℝ³`.
* `SeibergWitten.HeegaardPlug.IsSmoothChart.contMDiff_indicator`: extension by zero from a chart.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_form_add_eq`: **aligned fields**.
-/

open Complex Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

/-- A part of a field that is like one on `ℝ³` has the same one-form, up to a differential. -/
theorem ExactField.IsScaled.exists_potential {N : ExactField o}
    {H : ExactField (Manifold.Orientation.euclidean 3)} {σ μ B : ℝ}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M} (h : N.IsScaled H σ μ B φ) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ ψ (ball 0 B) ∧
      ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, ∀ y : EuclideanSpace ℝ (Fin 3),
        N.form (φ p) (fun _ => mfderiv (𝓡 3) (𝓡 3) φ p y) =
          fderiv ℝ ψ p y + σ * μ ^ 2 * H.form p fun _ => y := by
  let η (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := H.form p
  have hη : ContDiff ℝ ∞ η := (isSmoothForm_self_iff _).1 H.isSmoothForm
  have hφ {p} (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B) (v : EuclideanSpace ℝ (Fin 3)) :
      mfderiv (𝓡 3) (𝓡 3) φ p v = N.vector (μ • H.coord p v) (φ p) := by
    refine (congrArg (mfderiv (𝓡 3) (𝓡 3) φ p) (H.vector_coord p v).symm).trans ?_
    refine (map_sum (mfderiv (𝓡 3) (𝓡 3) φ p) _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_smul, h.mfderiv_frame p hp, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨ψ, h1, h2⟩ := h.isSmoothChart.exists_potential (h.source_eq ▸ convex_ball 0 B)
    N.isSmoothForm (hη.const_smul (σ * μ ^ 2)) fun p hp a b => by
      rw [h.source_eq] at hp
      rw [hφ hp, hφ hp]
      refine (N.extDeriv_apply _ _ _).trans ?_
      have h1 : extDeriv (𝓡 3) H.form p ![a, b] = H.field p ⬝ᵥ (H.coord p a ⨯₃ H.coord p b) := by
        refine Eq.trans (congrArg (extDeriv (𝓡 3) H.form p) ?_) (H.extDeriv_apply p _ _)
        exact congrArg₂ (![·, ·]) (H.vector_coord p a).symm (H.vector_coord p b).symm
      have h2 := congrFun (Manifold.extDeriv_smul (I := 𝓡 3) (σ * μ ^ 2) H.form) p
      refine Eq.trans ?_ (congrArg (fun A => A ![a, b]) h2).symm
      refine Eq.trans ?_ (congrArg (σ * μ ^ 2 * ·) h1).symm
      rw [h.field_apply p hp]
      simp
      ring
  rw [h.source_eq] at h1 h2
  exact ⟨ψ, h1, h2⟩

/-- In a small copy of a ball inside a flat ball the one-form is that of a linear zero, up to a
differential. -/
theorem ExactField.IsFlatZero.exists_potential_of_eq {F : ExactField o} {σ ρ : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F.IsFlatZero σ ρ f) {l α B : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hl : 0 < l)
    (h : ∀ p : ℂ × ℝ, spacePoint p ∈ ball 0 B →
      l * ‖spacePoint p‖ < 1 ∧ φ (spacePoint p) = f (l * exp (α * I) * p.1, l * p.2)) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ ψ (ball 0 B) ∧
      ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, ∀ y : EuclideanSpace ℝ (Fin 3),
        F.form (φ p) (fun _ => mfderiv (𝓡 3) (𝓡 3) φ p y) =
          fderiv ℝ ψ p y - σ * (ρ ^ 2 * l ^ 3) * (p 2 * (p 0 * y 1 - p 1 * y 0) / 2) := by
  let G : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun p => (l * exp (α * I) * ⟨p 0, p 1⟩, l * p 2)
      map_add' := fun p q => Prod.ext (mul_add _ (⟨p 0, p 1⟩ : ℂ) ⟨q 0, q 1⟩) (mul_add _ _ _)
      map_smul' := fun r p => by
        have h1 : (⟨r * p 0, r * p 1⟩ : ℂ) = r • ⟨p 0, p 1⟩ := by apply Complex.ext <;> simp
        exact Prod.ext ((congrArg _ h1).trans (mul_smul_comm _ _ _)) (mul_left_comm _ _ _) }
  have hG (p) (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B) :
      G p ∈ f.source ∧ φ p = f (G p) := by
    obtain ⟨q, rfl⟩ := exists_spacePoint p
    refine ⟨?_, (h q hp).2⟩
    have h1 : ‖l * exp (α * I) * q.1‖ ^ 2 + (l * q.2) ^ 2 = (l * ‖spacePoint q‖) ^ 2 := by
      rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hl.le,
        mul_pow l ‖spacePoint q‖, norm_spacePoint_sq]
      ring
    rw [hf.source_eq]
    exact h1.trans_lt (pow_lt_one₀ (by positivity) (h q hp).1 two_ne_zero)
  obtain ⟨ψ, h1, h2⟩ := hf.exists_potential
  refine ⟨ψ ∘ G, h1.comp G.contDiff.contDiffOn fun p hp => (hG p hp).1, fun p hp y => ?_⟩
  have h3 : mfderiv (𝓡 3) (𝓡 3) φ p y = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (G p) (G y) := by
    have h4 : φ =ᶠ[𝓝 p] f ∘ G := by
      filter_upwards [isOpen_ball.mem_nhds hp] with q hq using (hG q hq).2
    have h5 := (hf.isSmoothChart.mdifferentiable.mdifferentiableAt (hG p hp).1).hasMFDerivAt.comp p
      G.hasMFDerivAt
    exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A y)
      (h4.mfderiv_eq.trans h5.mfderiv)
  have h4 : F.form (φ p) (fun _ => mfderiv (𝓡 3) (𝓡 3) φ p y) =
      F.form (f (G p)) fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (G p) (G y) :=
    congrArg₂ (fun (x : M) (v : EuclideanSpace ℝ (Fin 3)) => F.form x fun _ => v) (hG p hp).2 h3
  have h5 : (conj (G p).1 * (G y).1).im = l ^ 2 * (p 0 * y 1 - p 1 * y 0) := by
    have h6 : conj (l * exp (α * I)) * (l * exp (α * I)) = (l ^ 2 : ℝ) := by
      rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, norm_mul, norm_exp_ofReal_mul_I, mul_one,
        norm_real, Real.norm_of_nonneg hl.le]
    change (conj (l * exp (α * I) * ⟨p 0, p 1⟩) * (l * exp (α * I) * ⟨y 0, y 1⟩)).im = _
    rw [map_mul, mul_mul_mul_comm, h6, im_ofReal_mul, mul_im]
    simp only [conj_re, conj_im]
    ring
  rw [h4, h2 _ (hG p hp).1, h5, fderiv_comp p ((h1.contDiffAt (f.open_source.mem_nhds
    (hG p hp).1)).differentiableAt (by simp)) G.differentiableAt, G.fderiv]
  change _ - σ * ρ ^ 2 / 2 * (l * p 2 * _) = _
  rw [ContinuousLinearMap.comp_apply]
  ring

/-- A function with compact support in a chart, extended by zero. -/
theorem IsSmoothChart.contMDiff_indicator {E E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [T2Space M]
    {f : OpenPartialHomeomorph E M} (hf : IsSmoothChart 𝓘(ℝ, E) I f) {φ : E → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ f.source) {K : Set E} (hK : IsCompact K) (hKf : K ⊆ f.source)
    (h0 : ∀ p ∈ f.source, p ∉ K → φ p = 0) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (f.target.indicator (φ ∘ f.symm)) := by
  intro x
  by_cases hx : x ∈ f.target
  · refine ((hφ.contMDiffOn.contMDiffAt (f.open_source.mem_nhds (f.map_target hx))).comp x
      (hf.contMDiffOn_symm.contMDiffAt (f.open_target.mem_nhds hx))).congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem (f.open_target.mem_nhds hx) fun y hy => indicator_of_mem hy _
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h1 : IsClosed (f '' K) := (hK.image_of_continuousOn (f.continuousOn.mono hKf)).isClosed
    filter_upwards [h1.isOpen_compl.mem_nhds fun ⟨p, hp, h⟩ => hx (h ▸ f.map_source (hKf hp))]
      with y hy
    exact indicator_apply_eq_zero.2 fun hyt =>
      h0 _ (f.map_target hyt) fun h => hy ⟨_, h, f.right_inv hyt⟩

section Aligned

variable {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The cores of the handles of an aligned field are disjoint from the rest of the handles. -/
theorem AlignedField.notMem_image (N : AlignedField F A H P ν ε δ μ B) (hB : H.core < B)
    {j : Fin g ⊕ Fin g} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B)
    (hp' : p ∉ closedBall 0 H.core) (i : Fin g ⊕ Fin g) :
    N.handle j p ∉ N.handle i '' closedBall 0 H.core := by
  have h1 (i) : ball 0 B = (N.handle i).source := (N.isScaled i).source_eq.symm
  rintro ⟨q, hq, h⟩
  have hq' := closedBall_subset_ball hB hq
  obtain rfl | hij := eq_or_ne i j
  · exact hp' ((N.handle i).injOn (h1 i ▸ hq') (h1 i ▸ hp) h ▸ hq)
  · exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source (h1 i ▸ hq')))
      (h ▸ .inl ((N.handle j).map_source (h1 j ▸ hp)))

/-- The one-form of an aligned field in one of its handles, up to the differential of a function
that vanishes far from the zero. -/
private theorem AlignedField.exists_potential (N : AlignedField F A H P ν ε δ μ B)
    (hB : H.core < B) {F₀ : ExactField o} (hF₀ : F₀.form = F.form) {ρ : ℝ}
    {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j)) (hN : N.IsFlat ρ f) (j : Fin g ⊕ Fin g) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ ψ (ball 0 B) ∧
      (∀ p ∈ ball 0 B, p ∉ closedBall 0 H.core → ψ p = 0) ∧
      ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, ∀ y : EuclideanSpace ℝ (Fin 3),
        N.form (N.handle j p) (fun _ => mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y) + fderiv ℝ ψ p y =
          F.form (N.handle j p) (fun _ => mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y) +
            zeroSign j * μ ^ 2 * (H.form p (fun _ => y) + p 2 * (p 0 * y 1 - p 1 * y 0) / 2) := by
  obtain ⟨ψ₁, h1, h2⟩ := (N.isScaled j).exists_potential
  obtain ⟨l, α, hl, hμ, hlα⟩ := hN j
  obtain ⟨ψ₀, h3, h4⟩ := (hf j).exists_potential_of_eq hl hlα
  rw [hF₀, hμ] at h4
  have h5 {p} (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B) :
      DifferentiableAt ℝ ψ₀ p ∧ DifferentiableAt ℝ ψ₁ p :=
    ⟨(h3.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp),
      (h1.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)⟩
  obtain ⟨c, hc⟩ : ∃ c, ∀ p ∈ ball 0 B, p ∉ closedBall 0 H.core → ψ₀ p - ψ₁ p = c := by
    have h0 := H.core_pos
    have h0' := h0.trans hB
    have h6 : IsPreconnected (ball (0 : EuclideanSpace ℝ (Fin 3)) B \ closedBall 0 H.core) := by
      convert (Schoenflies.isPreconnected_shell (E := EuclideanSpace ℝ (Fin 3)) (r := H.core / B)
        (by rw [← Module.finrank_eq_rank]; simp) (by positivity)).image (B • ·) (by fun_prop)
      ext p
      rw [image_smul, mem_smul_set_iff_inv_smul_mem₀ h0'.ne', mem_ofPred_eq, norm_smul, norm_inv,
        Real.norm_of_nonneg h0'.le, inv_mul_eq_div, div_lt_div_iff_of_pos_right h0',
        div_lt_one h0', mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, and_comm]
    refine ((isOpen_ball.sdiff isClosed_closedBall).exists_is_const_of_fderiv_eq_zero h6
      (f := fun p => ψ₀ p - ψ₁ p) (fun p hp => ((h5 hp.1).1.sub (h5 hp.1).2).differentiableWithinAt)
      fun p hp => ?_).imp fun c hc p hp hp' => hc p ⟨hp, hp'⟩
    ext y
    have h7 : H.core ≤ ‖p‖ := by simpa using (not_le.1 (mem_closedBall_zero_iff.not.1 hp.2)).le
    have h8 := (h2 p hp.1 y).symm
    rw [N.form_eq _ (N.notMem_image hB hp.1 hp.2), h4 p hp.1, H.form_apply p h7] at h8
    rw [fderiv_fun_sub (h5 hp.1).1 (h5 hp.1).2]
    show fderiv ℝ ψ₀ p y - fderiv ℝ ψ₁ p y = 0
    linarith
  refine ⟨fun p => ψ₀ p - ψ₁ p - c, (h3.sub h1).sub contDiffOn_const,
    fun p hp hp' => sub_eq_zero.2 (hc p hp hp'), fun p hp y => ?_⟩
  have h6 : fderiv ℝ (fun p => ψ₀ p - ψ₁ p - c) p y = fderiv ℝ ψ₀ p y - fderiv ℝ ψ₁ p y := by
    rw [fderiv_sub_const, fderiv_fun_sub (h5 hp).1 (h5 hp).2]
    rfl
  rw [h6, h2 p hp, h4 p hp]
  ring

/-- **The one-form of an aligned field** in its handles, up to a differential. -/
theorem AlignedField.exists_form_add_eq [T2Space M] (N : AlignedField F A H P ν ε δ μ B) {r : ℝ}
    (hr : H.core ≤ r) (hB : r < B) {F₀ : ExactField o} (hF₀ : F₀.form = F.form) {ρ : ℝ}
    {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j)) (hN : N.IsFlat ρ f)
    {e : EuclideanSpace ℝ (Fin 3) → ℝ} (he : ContDiff ℝ ∞ e) (he0 : ∀ p, r ≤ ‖p‖ → e p = 0) :
    ∃ u : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x, (∀ j, x ∉ N.handle j '' closedBall 0 r) → u x = 0) ∧
      ∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, ∀ y : EuclideanSpace ℝ (Fin 3),
        let x := N.handle j p
        let y' : TangentSpace (𝓡 3) x := mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y
        N.form x (fun _ => y') + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x y') =
          F.form x (fun _ => y') + zeroSign j * μ ^ 2 * (H.form p (fun _ => y) - fderiv ℝ e p y +
            p 2 * (p 0 * y 1 - p 1 * y 0) / 2) := by
  choose ψ h1 h2 h3 using N.exists_potential (hr.trans_lt hB) hF₀ hf hN
  have hs (j) : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  let φ (j : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)) : ℝ := ψ j p - zeroSign j * μ ^ 2 * e p
  have hφ (j) : ContDiffOn ℝ ∞ (φ j) (ball 0 B) := (h1 j).sub (contDiff_const.mul he).contDiffOn
  have hφ0 (j) (p) (hp : p ∈ ball 0 B) (hp' : p ∉ closedBall 0 r) : φ j p = 0 := by
    rw [mem_closedBall_zero_iff, not_le] at hp'
    simp [φ, h2 j p hp (by simpa using hr.trans_lt hp'), he0 p hp'.le]
  let u (x : M) : ℝ := ∑ j, (N.handle j).target.indicator (φ j ∘ (N.handle j).symm) x
  have hu (j) (p) (hp : p ∈ ball 0 B) : u (N.handle j p) = φ j p := by
    have h4 := (N.handle j).map_source ((hs j).ge hp)
    refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij =>
      indicator_of_notMem (fun h5 => ?_) _).trans ?_
    · exact disjoint_left.1 (N.disjoint hij) (.inl h5) (.inl h4)
    · rw [indicator_of_mem h4, Function.comp_apply, (N.handle j).left_inv ((hs j).ge hp)]
  have hu' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := contMDiff_finsetSum fun j _ =>
    (N.isScaled j).isSmoothChart.contMDiff_indicator ((hs j).symm ▸ hφ j)
      (isCompact_closedBall 0 r) ((hs j).symm ▸ closedBall_subset_ball hB) fun p hp =>
        hφ0 j p ((hs j).le hp)
  refine ⟨u, hu', fun x hx => Finset.sum_eq_zero fun j _ => indicator_apply_eq_zero.2 fun hxj => ?_,
    fun j p hp y => ?_⟩
  · exact hφ0 j _ ((hs j).le ((N.handle j).map_target hxj)) fun h =>
      hx j ⟨_, h, (N.handle j).right_inv hxj⟩
  · have h4 : u ∘ N.handle j =ᶠ[𝓝 p] φ j := by
      filter_upwards [isOpen_ball.mem_nhds hp] with q hq using hu j q hq
    have h5 := (hu'.mdifferentiable (by simp) (N.handle j p)).hasMFDerivAt.comp p
      ((N.isScaled j).isSmoothChart.mdifferentiable.mdifferentiableAt ((hs j).ge hp)).hasMFDerivAt
    have h6 : fderiv ℝ (φ j) p y = fderiv ℝ (ψ j) p y - zeroSign j * μ ^ 2 * fderiv ℝ e p y := by
      have h7 := ((h1 j).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
      rw [fderiv_fun_sub h7 ((he.differentiable (by simp) p).const_mul _),
        fderiv_const_mul (he.differentiable (by simp) p)]
      rfl
    have h7 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (N.handle j p) (mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y) =
        fderiv ℝ (φ j) p y := by
      rw [← mfderiv_eq_fderiv]
      exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A y)
        (h5.mfderiv.symm.trans h4.mfderiv_eq)
    show _ + mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (N.handle j p) (mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y) = _
    rw [h7, h6]
    have h8 {n m k a b c z : ℝ} (h : n + a = m + k * (b + z)) :
        n + (a - k * c) = m + k * (b - c + z) := by linear_combination h
    exact h8 (h3 j p hp y)

end Aligned

end SeibergWitten.HeegaardPlug
