/-
The flux of a current through the motion of a field that follows a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageFlux
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripAngle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripRise

/-!
# The flux of a current in the strips

A field that follows a holomorphic disc moves slowly, and in the strips behind the pages only. There
a function grows whose slope is large compared with the motion. The gradient of this function has no
flux through a positive current, so that the flux of the motion is bounded by that of a field near
the edges of the pages, and by the energy. It is as small as one likes if the handles are small. The
current may be positive for another field, whose values are means of those of the first one.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_abs_apply_le_mul`: the flux of the motion is a
  small multiple of one plus the energy.
-/

open Filter Manifold MeasureTheory Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.LargeField (isSmoothFunctionFamily_const)
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ B : ℝ}

/-- The gradient of a function has no flux. -/
private theorem apply_smul_frameDeriv [CompactSpace M] {μ K κ ℓ η : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
    {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (h : N.IsGuided K κ ℓ η q G ξ V) {v : ℝ → M → Fin 3 → ℝ}
    (hv : ∀ t x, v t x ∈ closedConvexHull ℝ (range fun s => (G s).field x))
    {Λ : PathForm M →ₗ[ℝ] ℝ} (hΛ : IsPositiveCurrent N.frame v Λ) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hf0 : ∀ x, N.field x ⬝ᵥ N.field x ≠ 1 → f x = 0)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ0 : HasCompactSupport β) :
    Λ (fun s x k => β s * frameDeriv N.frame k f x, 0) = 0 := by
  have hβ' : IsSmoothFunctionFamily fun (s : ℝ) (_ : M) => β s := hβ.contMDiff.comp contMDiff_fst
  obtain ⟨R, -, hR⟩ := hβ0.exists_pos_le_norm
  obtain ⟨D, hD⟩ := hβ0.exists_bound_of_continuous hβ.continuous
  let α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := 0
  have hα : IsSmoothFunctionFamily fun _ : ℝ => formField N.frame α :=
    isSmoothFunctionFamily_const (contMDiff_formField N.isFrame isSmoothForm_zero)
  have h1 : PathForm.ofOneForm N.frame (fun s x => -β s * f x) (fun _ => α) =
      (fun s x k => β s * frameDeriv N.frame k f x, 0) := by
    refine Prod.ext (funext fun s => funext fun x => funext fun k => ?_) (funext fun s => ?_)
    · have h2 : frameDeriv N.frame k (fun x => -β s * f x) x = -β s * frameDeriv N.frame k f x :=
        frameDeriv_clm_apply _ _ (-β s • ContinuousLinearMap.id ℝ ℝ)
          (hf.mdifferentiableAt (by simp))
      simp only [PathForm.ofOneForm, deriv_const, h2]
      ring
    · funext x k
      refine (frameCurl_formField N.isFrame isSmoothForm_zero k x).symm.trans ?_
      simp [frameCurl, formField, frameDeriv_fun_const]
  rw [← h1]
  refine hΛ.map_ofOneForm _ _ (hβ'.neg.smul (isSmoothFunctionFamily_const hf)) hα ?_ ?_ ?_
  · exact ⟨R, fun t ht => ⟨funext fun x => by simp [hR t ht], rfl⟩⟩
  · obtain ⟨B', hB'⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨2 * (D * B'), fun t x => ?_⟩
    have h2 : formField N.frame α x = 0 := rfl
    rw [h2, norm_zero, add_zero, ← Real.norm_eq_abs, norm_mul, norm_neg]
    by_cases h3 : N.field x ⬝ᵥ N.field x = 1
    · have h4 := (h.eq_and_le_of_mem (hv t x)).2
      have h5 := mul_le_mul (hD t) (hB' x (mem_univ x)) (norm_nonneg _)
        ((norm_nonneg _).trans (hD t))
      have h6 := (mul_nonneg (norm_nonneg (β t)) (norm_nonneg (f x))).trans h5
      rw [h3] at h4
      nlinarith
    · have h4 := (norm_nonneg _).trans (hD t)
      have h5 := (norm_nonneg _).trans (hB' x (mem_univ x))
      rw [hf0 x h3, norm_zero, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  · rw [h1]
    obtain ⟨B', hB'⟩ := isCompact_univ.exists_bound_of_continuousOn
      (FrameHodge.contMDiff_frameDeriv_pi N.isFrame hf).continuous.continuousOn
    refine ⟨2 * (D * B'), fun t x => ?_⟩
    have h2 : (fun k => β t * frameDeriv N.frame k f x) = β t • fun k => frameDeriv N.frame k f x :=
      rfl
    change ‖fun k => β t * frameDeriv N.frame k f x‖ + ‖(0 : Fin 3 → ℝ)‖ ≤ _
    rw [norm_zero, add_zero, h2, norm_smul]
    by_cases h3 : N.field x ⬝ᵥ N.field x = 1
    · have h4 := (h.eq_and_le_of_mem (hv t x)).2
      rw [h3] at h4
      have h5 := mul_le_mul (hD t) (hB' x (mem_univ x)) (norm_nonneg _)
        ((norm_nonneg _).trans (hD t))
      have h6 := (mul_nonneg (norm_nonneg (β t)) (norm_nonneg _)).trans h5
      have h7 : 1 / 2 ≤ √(v t x ⬝ᵥ v t x) := Real.le_sqrt_of_sq_le (by linarith)
      nlinarith
    · have h4 := (norm_nonneg _).trans (hD t)
      have h5 := (norm_nonneg _).trans (hB' x (mem_univ x))
      have hN := N.contMDiff.continuous
      have h6 : (fun k => frameDeriv N.frame k f x) = 0 := funext fun k =>
        frameDeriv_eq_zero_of_eqOn (isOpen_ne_fun (hN.dotProduct hN) continuous_const) hf0 h3 k
      rw [h6, norm_zero, mul_zero]
      positivity

/-- The flux of a small field in the strips, if a function grows there. -/
private theorem IsGuided.abs_apply_le [CompactSpace M] [T2Space M] {μ K κ ℓ ℓ' η δ₀ C E m r : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
    {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (h : N.IsGuided K κ ℓ' η q G ξ V)
    (hG : ∀ j s, ∀ p ∈ N.strip η j, ((G s).field (N.line j p) - N.field (N.line j p)) ⬝ᵥ
      ((G s).field (N.line j p) - N.field (N.line j p)) ≤ 1 / 16)
    (hμ : μ ∈ Ioc 0 1) (hd : 0 < d) (hδ : δ ∈ Ioc 0 δ₀) (hℓ : 0 < ℓ)
    (hF : ∀ j (z : ℂ) (t : ℝ), |z.im| < δ₀ → t ∈ Ioo (-ℓ) 0 →
      (P j z, 3 / 2 - zeroSign j * (1 / 2 - ε + t)) ∈ F.page.source)
    {f k : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hk1 : ∀ x, k x ∈ Icc 0 1) (hN : ∀ x, N.field x ⬝ᵥ N.field x ≠ 1 → f x = 0 ∧ k x = 0)
    (hr : r ∈ Ioc 0 (min ℓ δ)) (hks : ∀ x, k x ≠ 0 → ∃ j, ∃ p : ℂ × ℝ, |p.1.im| ≤ δ / 2 ∧
      p.2 ∈ Icc (-3 / 4 * r) (-r / 8) ∧ N.line j p = x) (hC : 0 ≤ C)
    (hX : ∀ x, let X k' := frameDeriv N.frame k' f x + k x * N.field x k'
      X ⬝ᵥ X ≤ C * (X ⬝ᵥ N.field x))
    (hfs : ∀ j, ∀ p ∈ N.strip η j, p.2 ≤ N.delay j - μ → ∀ k,
      frameDeriv N.frame k f (N.line j p) = √μ * N.field (N.line j p) k)
    {W : ℝ → M → Fin 3 → ℝ} (hW : IsSmoothFunctionFamily W) (hW0 : ∀ s x, (∀ j, ∀ p ∈ N.strip η j,
      p.2 ∈ Ioo (μ / 16) (N.delay j - μ) → N.line j p ≠ x) → W s x = 0) (hm : 0 < m)
    (hWm : ∀ s x, (1 + s ^ 2) ^ 2 * (W s x ⬝ᵥ W s x) ≤ (m * √μ / 8) ^ 2) {v : ℝ → M → Fin 3 → ℝ}
    (hvc : ∀ t, Continuous (v t))
    (hv : ∀ t x, v t x ∈ closedConvexHull ℝ (range fun s => (G s).field x)) {O : Set M}
    {Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {Λ : PathForm M →ₗ[ℝ] ℝ}
    (hΛ : IsPositiveCurrent N.frame v Λ) (hY : N.IsPageCurrent δ₀ ℓ O Y Λ)
    (hE : ∀ (C : ℝ) (X : ℝ → M → Fin 3 → ℝ), 0 ≤ C → PathForm.IsTest (X, 0) →
      (∀ s x, X s x ≠ 0 → v s x ⬝ᵥ v s x ∈ Icc (1 / 4) 4) →
      (∀ s x, X s x ⬝ᵥ X s x ≤ C * (X s x ⬝ᵥ v s x)) → -(C * E) ≤ Λ (X, 0))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : HasCompactSupport χ) (hχ1 : ∀ t, χ t ∈ Icc 0 1) :
    |Λ (fun s x => χ s • W s x, 0)| ≤
      m * (max C 5 * E + ∑ _j : Fin g ⊕ Fin g, ℓ * Real.pi) := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, ∀ s, β s = χ s / (1 + s ^ 2) := ⟨_, fun _ => rfl⟩
  have hp (s : ℝ) : 0 < 1 + s ^ 2 := by positivity
  have hβs : ContDiff ℝ ∞ β := by
    rw [funext hβ]
    exact hχ.div (by fun_prop) fun s => (hp s).ne'
  have hβ0 : HasCompactSupport β := by
    rw [funext hβ]
    simp only [div_eq_mul_inv]
    exact hχ0.mul_right
  have hβ1 (s : ℝ) : β s ∈ Icc 0 1 := by
    rw [hβ]
    exact ⟨div_nonneg (hχ1 s).1 (hp s).le,
      (div_le_one (hp s)).2 (by linarith [(hχ1 s).2, sq_nonneg s])⟩
  have hβi : ∫ s, β s ≤ Real.pi := by
    rw [← integral_univ_inv_one_add_sq]
    refine integral_mono_of_nonneg (.of_forall fun s => (hβ1 s).1) integrable_inv_one_add_sq
      (.of_forall fun s => ?_)
    rw [hβ, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_pos.2 (hp s)).le (hχ1 s).2
  obtain ⟨Z, hZ⟩ : ∃ Z : M → Fin 3 → ℝ,
    ∀ x, Z x = fun i => frameDeriv N.frame i f x + k x * N.field x i := ⟨_, fun _ => rfl⟩
  have hZs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ Z := by
    rw [funext hZ]
    exact (FrameHodge.contMDiff_frameDeriv_pi N.isFrame hf).add (hk.smul N.contMDiff)
  have hZ0 (x : M) (hx : N.field x ⬝ᵥ N.field x ≠ 1) : Z x = 0 := by
    have hNc := N.contMDiff.continuous
    rw [hZ]
    funext i
    rw [frameDeriv_eq_zero_of_eqOn (isOpen_ne_fun (hNc.dotProduct hNc) continuous_const)
      (fun y hy => (hN y hy).1) hx i, (hN x hx).2, zero_mul, add_zero]
    rfl
  have hZa (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : p ∈ N.strip η j) (ht : p.2 ≤ N.delay j - μ) :
      ∃ a ∈ Icc (√μ) 2, Z (N.line j p) = a • N.field (N.line j p) := by
    obtain ⟨h1, h2⟩ := hk1 (N.line j p)
    refine ⟨√μ + k (N.line j p), ⟨by linarith, ?_⟩, ?_⟩
    · linarith [Real.sqrt_le_one.2 hμ.2]
    · rw [hZ]
      funext i
      rw [hfs j p hp ht, Pi.smul_apply, smul_eq_mul, add_mul]
  have key (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : -(σ * Λ (fun s x => χ s • W s x, 0)) ≤
      m * (max C 5 * E + ∑ _j : Fin g ⊕ Fin g, ℓ * Real.pi) := by
    obtain ⟨X, hX'⟩ : ∃ X : ℝ → M → Fin 3 → ℝ,
      ∀ s x, X s x = β s • (Z x + (σ * (1 + s ^ 2) / m) • W s x) := ⟨_, fun _ _ => rfl⟩
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hWσ (s : ℝ) (x : M) : ((σ * (1 + s ^ 2) / m) • W s x) ⬝ᵥ
        ((σ * (1 + s ^ 2) / m) • W s x) ≤ (√μ / 8) ^ 2 := by
      have h1 := hWm s x
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, div_mul_div_comm,
        mul_mul_mul_comm, ← sq, hσ2, one_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc _ = (1 + s ^ 2) ^ 2 * (W s x ⬝ᵥ W s x) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have h1 (s : ℝ) (x : M) := h.dotProduct_le_of_strip hG (hvc s) (hv s)
      hZs.continuous
      ((hW.contMDiff s).continuous.const_smul (σ * (1 + s ^ 2) / m)) hC (Real.sqrt_nonneg μ) (hβ1 s)
      (fun x => by simpa only [hZ] using hX x) hZ0 hZa
      (fun x hx => by simp only [Pi.smul_apply, hW0 s x hx, smul_zero]) (hWσ s) x
    have h2 : ((X, 0) : PathForm M) = (fun s x k => β s * frameDeriv N.frame k f x, 0) +
        (fun s x => (β s * k x) • N.field x, 0) + (σ / m) • (fun s x => χ s • W s x, 0) := by
      refine Prod.ext (funext fun s => funext fun x => funext fun i => ?_) (by simp)
      change X s x i = β s * frameDeriv N.frame i f x + β s * k x * N.field x i +
        σ / m * (χ s * W s x i)
      rw [hX', hβ, hZ, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp [(hp s).ne', hm.ne']
    have h3 : PathForm.IsTest (X, 0) := by
      obtain ⟨R, -, hR⟩ := hβ0.exists_pos_le_norm
      have hc : ContDiff ℝ ∞ fun s : ℝ => σ * (1 + s ^ 2) / m := by fun_prop
      refine ⟨?_, isSmoothFunctionFamily_const contMDiff_const, R, fun s hs => ⟨?_, rfl⟩⟩
      · rw [show X = fun s x => β s • (Z x + (σ * (1 + s ^ 2) / m) • W s x) from
          funext fun s => funext fun x => hX' s x]
        exact IsSmoothFunctionFamily.smul (hβs.contMDiff.comp contMDiff_fst)
          ((isSmoothFunctionFamily_const hZs).add
            (IsSmoothFunctionFamily.smul (hc.contMDiff.comp contMDiff_fst) hW))
      · refine funext fun x => ?_
        change X s x = 0
        rw [hX', hR s hs, zero_smul]
    have h4 := hE (max C 5) X (hC.trans (le_max_left _ _)) h3
      (fun s x => by rw [hX']; exact (h1 s x).1) (fun s x => by rw [hX']; exact (h1 s x).2)
    have h5 := hY.apply_smul_field_le hℓ hF hμ.1 hd hδ hk hk1 hr hks hβs hβ0 fun s => (hβ1 s).1
    have h6 : ∑ _j : Fin g ⊕ Fin g, ℓ * ∫ s, β s ≤ ∑ _j : Fin g ⊕ Fin g, ℓ * Real.pi :=
      Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left hβi hℓ.le
    rw [h2, map_add, map_add, map_smul, apply_smul_frameDeriv h hv hΛ hf (fun x hx => (hN x hx).1)
      hβs hβ0, zero_add, smul_eq_mul] at h4
    obtain ⟨L, hL⟩ : ∃ L, L = Λ (fun s x => χ s • W s x, 0) := ⟨_, rfl⟩
    rw [← hL] at h4 ⊢
    have h7 : -(σ * L) = m * -(σ / m * L) := by field_simp
    rw [h7]
    exact mul_le_mul_of_nonneg_left (by linarith) hm.le
  rw [abs_le']
  constructor
  · have := key (-1) (.inr rfl)
    linarith
  · have := key 1 (.inl rfl)
    linarith

/-- **The flux of a current in the strips** is a small multiple of one plus its energy, if the
handles are small: the flux of the motion of a field that follows a disc, through a current that is
positive for means of this field. -/
theorem exists_abs_apply_le_mul [CompactSpace M] [T2Space M] (hw : 0 < w) (hd : 2 < d) {δ₀ : ℝ}
    (hδ : δ ∈ Ioc 0 δ₀) (hP : ∀ j, IsSqueeze w δ₀ (P j) (ν j)) (hB : H.radius (d + 1) + 1 ≤ B)
    {ℓ κ r : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) (hr : 0 < r)
    (hF : ∀ j (z : ℂ) (t : ℝ), |z.im| < δ₀ → t ∈ Ioo (-ℓ) 0 →
      (P j z, 3 / 2 - zeroSign j * (1 / 2 - ε + t)) ∈ F.page.source) (K : ℝ) :
    ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0,
      ∀ (N : AlignedField F A H P ν ε δ μ B) (q : ℂ → SymmetricProductSpace S g)
        (G : ℝ → ExactField o) (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ)
        (V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ) (ℓ' : ℝ), N.IsGuided K κ ℓ' η q G ξ V →
      ∀ v : ℝ → M → Fin 3 → ℝ, (∀ s, Continuous (v s)) →
        (∀ s x, v s x ∈ closedConvexHull ℝ (range fun t => (G t).field x)) →
      let W s x := deriv (fun s => formField N.frame (G s).form x) s
      IsSmoothFunctionFamily W → (∀ s x, ‖W s x‖ ≤ K * μ * Real.exp (-κ * |s|)) →
      ∀ (O : Set M) (Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (Λ : PathForm M →ₗ[ℝ] ℝ),
        IsPositiveCurrent N.frame v Λ → N.IsPageCurrent δ₀ ℓ O Y Λ →
        ∀ E ≥ 0, (∀ (C : ℝ) (X : ℝ → M → Fin 3 → ℝ), 0 ≤ C → PathForm.IsTest (X, 0) →
          (∀ s x, X s x ≠ 0 → v s x ⬝ᵥ v s x ∈ Icc (1 / 4) 4) →
          (∀ s x, X s x ⬝ᵥ X s x ≤ C * (X s x ⬝ᵥ v s x)) → -(C * E) ≤ Λ (X, 0)) →
        ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, χ t ∈ Icc 0 1) →
          |Λ (fun s x => χ s • W s x, 0)| ≤ r * (1 + E) := by
  obtain ⟨C, η₀, hη₀, hrise⟩ := exists_rise (F := F) (A := A) (ε := ε) hw hd hδ hP hB
    ⟨lt_min hℓ hδ.1, min_le_right ℓ δ⟩
  obtain ⟨η₂, hη₂, hnear⟩ := exists_dotProduct_sub_le F A H ε B hw hδ hP
  refine ⟨min η₀ η₂, lt_min hη₀ hη₂, fun η hη => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 16 * (|K| + 1) * (1 + 2 / κ ^ 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = max C 5 + ∑ _j : Fin g ⊕ Fin g, ℓ * Real.pi := ⟨_, rfl⟩
  have h0 : Tendsto (fun μ : ℝ => c * √μ * R) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun μ : ℝ => c * √μ * R) (𝓝 0) (𝓝 (c * √0 * R)) :=
      ((continuous_const.mul Real.continuous_sqrt).mul continuous_const).tendsto 0
    simpa using h1.mono_left nhdsWithin_le_nhds
  filter_upwards [hrise, hnear η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩, self_mem_nhdsWithin,
    h0.eventually (gt_mem_nhds hr), nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with μ hμr hμn hμ hμs
    hμ1 N q G ξ V ℓ' h v hvc hv W hWs hWb O Y Λ hΛ hY E hE0 hE χ hχ hχ0 hχ1
  replace hμ : 0 < μ := hμ
  obtain ⟨f, k, hf, hk, hk1, hN, hks, hX, hfs⟩ := hμr N
  have hstrip (j : Fin g ⊕ Fin g) : N.strip η j ⊆ N.strip η₀ j := fun p hp =>
    ⟨hp.1, hp.2.trans_le (mul_le_mul_of_nonneg_right (hη.2.trans (min_le_left _ _))
      (neckHeight_pos H.stretch_pos hμ.ne' _).le)⟩
  have hW0 (s : ℝ) (x : M) (hx : ∀ j, ∀ p ∈ N.strip η j, p.2 ∈ Ioo (μ / 16) (N.delay j - μ) →
      N.line j p ≠ x) : W s x = 0 := by
    have h1 : (fun s => formField N.frame (G s).form x) = fun _ => formField N.frame N.form x :=
      funext fun s => funext fun i => congrArg (fun L => L fun _ => N.frame i x)
        (h.form_eq s x hx)
    simp only [W, h1, deriv_const]
  rcases lt_or_ge C 0 with hC | hC
  · have h1 (s : ℝ) (x : M) : W s x = 0 := hW0 s x fun j p hp ht hpx => by
      have h1 := hX x
      have h2 : 0 < √μ + k x := add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 hμ) (hk1 x).1
      have h3 : (fun i => frameDeriv N.frame i f x + k x * N.field x i) =
          (√μ + k x) • N.field x := funext fun i => by
        rw [← hpx, hfs j p (hstrip j hp) ht.2.le, Pi.smul_apply, smul_eq_mul, add_mul]
      have h4 : N.field x ⬝ᵥ N.field x = 1 := hpx ▸ (h.isLineMap j p hp).dotProduct_self
      simp only [h3, smul_dotProduct, dotProduct_smul, h4, smul_eq_mul, mul_one] at h1
      nlinarith
    have h2 : ((fun s x => χ s • W s x, 0) : PathForm M) = 0 :=
      Prod.ext (funext fun s => funext fun x =>
        (congrArg (χ s • ·) (h1 s x)).trans (smul_zero _)) rfl
    rw [h2, map_zero, abs_zero]
    positivity
  have hRE : c * √μ * (max C 5 * E + ∑ _j : Fin g ⊕ Fin g, ℓ * Real.pi) ≤ r * (1 + E) := by
    have h1 : 0 ≤ ∑ _j : Fin g ⊕ Fin g, ℓ * Real.pi := Finset.sum_nonneg fun _ _ => by positivity
    calc _ ≤ c * √μ * (R * (1 + E)) := by
          gcongr
          rw [hR]
          nlinarith [le_max_right C 5]
      _ = c * √μ * R * (1 + E) := by ring
      _ ≤ _ := by gcongr
  refine (h.abs_apply_le (hμn N K κ ℓ' q G ξ V h) ⟨hμ, hμ1.le⟩ (by linarith) hδ hℓ hF hf hk
    hk1 hN ⟨lt_min hℓ hδ.1, le_rfl⟩ hks hC hX (fun j p hp => hfs j p (hstrip j hp)) hWs hW0
      (m := c * √μ) (by positivity) (fun s x => ?_) hvc hv hΛ hY hE hχ hχ0 hχ1).trans hRE
  have h1 : W s x ⬝ᵥ W s x ≤ 3 * ‖W s x‖ ^ 2 := by
    have h2 (i : Fin 3) : W s x i * W s x i ≤ ‖W s x‖ ^ 2 := by
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (W s x) i) 2
    rw [dotProduct, Fin.sum_univ_three]
    linarith [h2 0, h2 1, h2 2]
  have h2 : (1 + s ^ 2) * Real.exp (-κ * |s|) ≤ 1 + 2 / κ ^ 2 := by
    have h3 := Real.quadratic_le_exp_of_nonneg (x := κ * |s|) (by positivity)
    have h4 : s ^ 2 ≤ 2 / κ ^ 2 * Real.exp (κ * |s|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h5 : (κ * |s|) ^ 2 = s ^ 2 * κ ^ 2 := by rw [mul_pow, sq_abs, mul_comm]
      nlinarith [(by positivity : 0 ≤ κ * |s|)]
    have h5 : 1 ≤ Real.exp (κ * |s|) := Real.one_le_exp (by positivity)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), add_mul, one_mul]
    linarith
  have h3 : (1 + s ^ 2) * ‖W s x‖ ≤ (|K| + 1) * (1 + 2 / κ ^ 2) * μ :=
    calc (1 + s ^ 2) * ‖W s x‖ ≤ (1 + s ^ 2) * ((|K| + 1) * μ * Real.exp (-κ * |s|)) := by
          refine mul_le_mul_of_nonneg_left ((hWb s x).trans ?_) (by positivity)
          gcongr
          linarith [le_abs_self K]
      _ = (|K| + 1) * ((1 + s ^ 2) * Real.exp (-κ * |s|)) * μ := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ (1 + s ^ 2) ^ 2 * (3 * ‖W s x‖ ^ 2) := by gcongr
    _ = 3 * ((1 + s ^ 2) * ‖W s x‖) ^ 2 := by ring
    _ ≤ 4 * ((|K| + 1) * (1 + 2 / κ ^ 2) * μ) ^ 2 := by gcongr; norm_num
    _ = (c * (√μ * √μ) / 8) ^ 2 := by rw [Real.mul_self_sqrt hμ.le, hc]; ring
    _ = _ := by rw [mul_assoc]

/-- **The flux of a current in the strips is small**, if the handles are small and the energy of the
current is bounded by `E`. -/
theorem exists_abs_apply_le [CompactSpace M] [T2Space M] (hw : 0 < w) (hd : 2 < d) {δ₀ : ℝ}
    (hδ : δ ∈ Ioc 0 δ₀) (hP : ∀ j, IsSqueeze w δ₀ (P j) (ν j)) (hB : H.radius (d + 1) + 1 ≤ B)
    {ℓ κ r : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) (hr : 0 < r)
    (hF : ∀ j (z : ℂ) (t : ℝ), |z.im| < δ₀ → t ∈ Ioo (-ℓ) 0 →
      (P j z, 3 / 2 - zeroSign j * (1 / 2 - ε + t)) ∈ F.page.source) (K E : ℝ) :
    ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0,
      ∀ (N : AlignedField F A H P ν ε δ μ B) (q : ℂ → SymmetricProductSpace S g)
        (G : ℝ → ExactField o) (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ)
        (V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ) (ℓ' : ℝ), N.IsGuided K κ ℓ' η q G ξ V →
      ∀ v : ℝ → M → Fin 3 → ℝ, (∀ s, Continuous (v s)) →
        (∀ s x, v s x ∈ closedConvexHull ℝ (range fun t => (G t).field x)) →
      let W s x := deriv (fun s => formField N.frame (G s).form x) s
      IsSmoothFunctionFamily W → (∀ s x, ‖W s x‖ ≤ K * μ * Real.exp (-κ * |s|)) →
      ∀ (O : Set M) (Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (Λ : PathForm M →ₗ[ℝ] ℝ),
        IsPositiveCurrent N.frame v Λ → N.IsPageCurrent δ₀ ℓ O Y Λ →
        (∀ (C : ℝ) (X : ℝ → M → Fin 3 → ℝ), 0 ≤ C → PathForm.IsTest (X, 0) →
          (∀ s x, X s x ≠ 0 → v s x ⬝ᵥ v s x ∈ Icc (1 / 4) 4) →
          (∀ s x, X s x ⬝ᵥ X s x ≤ C * (X s x ⬝ᵥ v s x)) → -(C * E) ≤ Λ (X, 0)) →
        ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ t, χ t ∈ Icc 0 1) →
          |Λ (fun s x => χ s • W s x, 0)| ≤ r := by
  have hE : 0 < 1 + |E| := by positivity
  obtain ⟨η₁, hη₁, h⟩ := exists_abs_apply_le_mul (F := F) (A := A) (ε := ε) hw hd hδ hP hB hℓ hκ
    (div_pos hr hE) hF K
  refine ⟨η₁, hη₁, fun η hη => ?_⟩
  filter_upwards [h η hη] with μ h N q G ξ V ℓ' hG v hvc hv _ hW hb O Y Λ hΛ hY hX χ hχ hχ0 hχ1
  dsimp only at h
  exact (h N q G ξ V ℓ' hG v hvc hv hW hb O Y Λ hΛ hY |E| (abs_nonneg E)
    (fun C X hC h1 h2 h3 =>
      (neg_le_neg (mul_le_mul_of_nonneg_left (le_abs_self E) hC)).trans (hX C X hC h1 h2 h3)) χ hχ
      hχ0 hχ1).trans_eq (div_mul_cancel₀ _ hE.ne')

end SeibergWitten.HeegaardPlug.AlignedField
