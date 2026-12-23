/-
A function on the manifold that grows along the lines behind the pages of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineExtension
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PositiveGrowth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RisingFunction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteepFactor
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedCollar

/-!
# A function that grows behind the pages

Positive currents have little mass where a function with small values grows fast. Behind the pages
of an aligned field, near the curves of the diagram, such a function has the slope `√μ`.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.injective_mfderiv`: the collars are immersed.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_rise`: the function.
-/

open Complex Filter HeegaardFloer Manifold Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The collars of an aligned field are immersed. -/
theorem injective_mfderiv (N : AlignedField F A H P ν ε δ μ B) (hd : 0 < d) (hμ : 0 < μ)
    (j : Fin g ⊕ Fin g) {z : ℂ} (hz : |z.im| < δ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z) := by
  have hδ : 0 < δ := (abs_nonneg _).trans_lt hz
  have hσ : -(zeroSign j : ℝ) ≠ 0 := by cases j <;> simp [zeroSign]
  have h0 : (z, (0 : ℝ)) ∈ lineDomain δ μ (-δ) (N.delay j) :=
    ⟨⟨neg_lt_zero.2 hδ, (mul_pos hμ (by linarith)).trans (N.lt_delay j)⟩, by simpa using hz⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 3 / 2 - zeroSign j * (1 / 2 - ε + 0) := ⟨_, rfl⟩
  have h1 : ∀ᶠ z' in 𝓝 z, (P j z', t) ∈ F.page.source ∧ N.line j (z', 0) = F.page (P j z', t) := by
    have h1 : (0 : ℝ) ∈ Ioo (-δ) (μ / 16) := ⟨neg_lt_zero.2 hδ, by positivity⟩
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_im) continuous_const).mem_nhds hz]
      with z' hz'
    exact ht ▸ ⟨N.page_mem j z' 0 hz' h1, N.line_eq_page j z' 0 hz' h1⟩
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z' => N.line j (z', 0)) z
      ((mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (z, 0)).comp (.inl ℝ ℂ ℝ)) :=
    (((N.isLineStrip j).contMDiffAt _ h0).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      (((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z)).hasMFDerivAt)
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z := by
    have h3 : MDifferentiableAt (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) F.page.symm (N.line j (z, 0)) := by
      refine (F.isSmoothChart_page.contMDiffOn_symm.contMDiffAt
        (F.page.open_target.mem_nhds ?_)).mdifferentiableAt (by simp)
      rw [h1.self_of_nhds.2]
      exact F.page.map_source h1.self_of_nhds.1
    refine (mdifferentiableAt_fst.comp z (h3.comp z h2.mdifferentiableAt)).congr_of_eventuallyEq ?_
    filter_upwards [h1] with z' hz'
    simp [hz'.2, F.page.left_inv hz'.1]
  have h4 : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (P j z, t) :=
    (F.isSmoothChart_page.contMDiffOn.contMDiffAt
      (F.page.open_source.mem_nhds h1.self_of_nhds.1)).mdifferentiableAt (by simp)
  have h5 := (h4.hasMFDerivAt.comp z (h3.hasMFDerivAt.prodMk
    (hasMFDerivAt_const t z))).congr_of_eventuallyEq (h1.mono fun _ h => h.2)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h6 := congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v) (hasMFDerivAt_unique h2 h5)
  have h7 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (z, 0) (v, (0 : ℝ)) = 0 := by
    refine h6.trans ?_
    have h7 : ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z v, (0 : ℝ)) : ℂ × ℝ) = 0 := Prod.ext hv rfl
    exact (congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (P j z, t)) h7).trans (map_zero _)
  exact congrArg Prod.fst ((((N.isLineStrip j).isLocalDiffeomorphAt hσ
    h0).mfderivToContinuousLinearEquiv (by simp)).injective (h7.trans (map_zero _).symm))

/-- **A function that grows behind the pages.** Where it falls again, in the collars of the pages,
the multiple `h` of the field compensates for it. -/
theorem exists_rise [T2Space M] (hw : 0 < w) (hd : 2 < d) {δ₀ : ℝ} (hδ : δ ∈ Ioc 0 δ₀)
    (hP : ∀ j, IsSqueeze w δ₀ (P j) (ν j)) (hB : H.radius (d + 1) + 1 ≤ B) {ℓ : ℝ}
    (hℓ : ℓ ∈ Ioc 0 δ) : ∃ C η₀ : ℝ, 0 < η₀ ∧ ∀ᶠ μ in 𝓝[>] 0,
      ∀ N : AlignedField F A H P ν ε δ μ B, ∃ f h : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧ (∀ x, h x ∈ Icc 0 1) ∧
        (∀ x, N.field x ⬝ᵥ N.field x ≠ 1 → f x = 0 ∧ h x = 0) ∧
        (∀ x, h x ≠ 0 → ∃ j, ∃ p : ℂ × ℝ, |p.1.im| ≤ δ / 2 ∧ p.2 ∈ Icc (-3 / 4 * ℓ) (-ℓ / 8) ∧
          N.line j p = x) ∧
        (∀ x, let X k := frameDeriv N.frame k f x + h x * N.field x k
          X ⬝ᵥ X ≤ C * (X ⬝ᵥ N.field x)) ∧
        ∀ j, ∀ p ∈ N.strip η₀ j, p.2 ≤ N.delay j - μ → ∀ k,
          frameDeriv N.frame k f (N.line j p) = √μ * N.field (N.line j p) k := by
  have hν (j : Fin g ⊕ Fin g) : IsSqueeze w δ (P j) (ν j) := (hP j).mono hδ.2
  by_cases hN : ∃ μ > 0, Nonempty (AlignedField F A H P ν ε δ μ B)
  swap
  · refine ⟨0, 1, one_pos, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with μ hμ N
    exact (hN ⟨μ, hμ, ⟨N⟩⟩).elim
  obtain ⟨μ₁, hμ₁, ⟨N₁⟩⟩ := hN
  obtain ⟨c₁, hc₁, C₁, hturn⟩ := exists_im_turn_mem_Icc (o := o) (ι := ι) (a := a) (b := b) (c := c)
    (thin := thin) (T := T) (L := L) (δ' := δ / 2) hw (by linarith) (half_lt_self hδ.1) hν
    (fun j z hz => N₁.injective_mfderiv (by linarith) hμ₁ j hz) H
  obtain ⟨η, hη, hstrip⟩ := exists_forall_mem_strip (F := F) (A := A) (ε := ε) hw hδ.1 hν hB
  choose k' _ _ hkh using fun j => (hν j).exists_neckHeight_eq hδ.1 H
  obtain ⟨C₂, hC₂⟩ := Finite.exists_le fun j => max C₁ (k' j)
  have hr : 0 < min (δ / 2) (η * δ / 2) / 3 :=
    div_pos (lt_min (half_pos hδ.1) (half_pos (mul_pos hη hδ.1))) three_pos
  obtain ⟨r, hr3⟩ : ∃ r, r = min (δ / 2) (η * δ / 2) / 3 := ⟨_, rfl⟩
  rw [← hr3] at hr
  have hrδ : 3 * r ≤ δ / 2 := by
    rw [hr3, mul_div_cancel₀ _ three_ne_zero]
    exact min_le_left _ _
  have hrη : 3 * r < η * δ := by
    rw [hr3, mul_div_cancel₀ _ three_ne_zero]
    exact (min_le_right _ _).trans_lt (half_lt_self (mul_pos hη hδ.1))
  obtain ⟨C, hC, hrise⟩ := exists_strip_rise (c := c₁⁻¹) (abs_nonneg C₁) hr hℓ.1
  refine ⟨C + 2, r / (2 * (|C₂| + 1)), by positivity, ?_⟩
  have hlim : Tendsto (fun μ : ℝ => √μ * C) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun μ : ℝ => √μ * C) (𝓝 0) (𝓝 (√0 * C)) :=
      (Real.continuous_sqrt.mul continuous_const).tendsto 0
    simpa using h1.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioc_mem_nhdsGT one_pos, hlim.eventually (gt_mem_nhds one_half_pos),
    eventually_all.2 fun j => hkh j 1 1 one_pos] with μ hμ hμC hkh N
  have hμ0 : 0 < μ := hμ.1
  have hD (j : Fin g ⊕ Fin g) : μ * (d + 2) < N.delay j := N.lt_delay j
  have hD0 (j : Fin g ⊕ Fin g) : 0 < N.delay j := (mul_pos hμ0 (by linarith)).trans (hD j)
  have hexp (j : Fin g ⊕ Fin g) : μ ^ 2 * Real.exp (2 * N.delay j / μ) ≤ c₁⁻¹ := by
    have h1 := (hturn F A ε δ μ B hμ0 hδ.1 le_rfl N j).1.1
    rw [neg_mul, neg_div, Real.exp_neg, le_inv_comm₀ (by positivity) (by positivity), mul_inv,
      le_mul_inv_iff₀ (by positivity)] at h1
    linarith
  choose φ ψ hφ hψ hψ1 hφs hψs hφψ hstr hest using
    fun j => hrise μ hμ (N.delay j) (hD0 j) (hexp j)
  -- the lines on which the functions are not zero
  let Q (j : Fin g ⊕ Fin g) : Set (ℝ × ℝ) := {q | q.2 ∈ Icc (-3 / 4 * ℓ) (N.delay j - μ / 2) ∧
    |q.1| ≤ 3 * r * Real.exp (-2 * max q.2 0 / μ)}
  have hℓ0 := hℓ.1
  have hQ (j : Fin g ⊕ Fin g) : IsCompact (Q j) := by
    refine (isCompact_Icc (a := -(3 * r)) (b := 3 * r)).prod (isCompact_Icc (a := -3 / 4 * ℓ)
      (b := N.delay j - μ / 2)) |>.of_isClosed_subset ?_ fun q hq =>
        ⟨abs_le.1 (hq.2.trans ?_), hq.1⟩
    · exact (isClosed_Icc.preimage continuous_snd).inter (isClosed_le
        (f := fun q : ℝ × ℝ => |q.1|) (g := fun q => 3 * r * Real.exp (-2 * max q.2 0 / μ))
        (by fun_prop) (by fun_prop))
    · exact mul_exp_max_le (by positivity) hμ0 _
  have hQD {j : Fin g ⊕ Fin g} {p : ℂ × ℝ} (hp : (p.1.im, p.2) ∈ Q j) :
      p ∈ lineDomain δ μ (-δ) (N.delay j) := by
    refine ⟨⟨?_, ?_⟩, hp.2.trans_lt (mul_lt_mul_of_pos_right ?_ (Real.exp_pos _))⟩
    · linarith [hp.1.1, hℓ.2, hδ.1]
    · linarith [hp.1.2]
    · linarith [hδ.1]
  have hφQ (j : Fin g ⊕ Fin g) (q : ℝ × ℝ) (hq : q ∉ Q j) : φ j q = 0 := by
    by_contra h1
    exact hq ⟨Icc_subset_Icc_left (by linarith) (hφs j q h1), hφψ j q (.inl h1)⟩
  have hψQ (j : Fin g ⊕ Fin g) (q : ℝ × ℝ) (hq : q ∉ Q j) : ψ j q = 0 := by
    by_contra h1
    have h2 : -ℓ / 8 ≤ N.delay j - μ / 2 := by linarith [hD j, mul_pos hμ0 (two_pos.trans hd)]
    exact hq ⟨Icc_subset_Icc_right h2 (hψs j q h1), hφψ j q (.inr h1)⟩
  have hmap (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : (p.1.im, p.2) ∈ Q j) :
      N.IsLineMap (-zeroSign j) (N.turn j p) (N.line j) p := by
    rcases le_or_gt p.2 0 with h1 | h1
    · have h2 : N.turn j p = ν j (p.1, p.2 / μ) := if_pos (h1.trans_lt hμ0)
      rw [h2]
      exact N.isLineMap j p.1 p.2 ⟨(hQD hp).1.1, by linarith [hD j]⟩ (hQD hp).2
    · refine (hstrip μ hμ0 N j p ⟨⟨h1, (hQD hp).1.2⟩, ?_⟩).2.2
      have h2 := N.exp_le j p.2 ⟨h1.le, (hQD hp).1.2.le⟩
      refine hp.2.trans_lt ?_
      rw [max_eq_left h1.le]
      calc _ < η * δ * Real.exp (-2 * p.2 / μ) := mul_lt_mul_of_pos_right hrη (Real.exp_pos _)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h2 hη.le
  have hQD' (j : Fin g ⊕ Fin g) (q : ℝ × ℝ) (hq : q ∈ Q j) :
      (((q.1 : ℂ) * I, q.2) : ℂ × ℝ) ∈ lineDomain δ μ (-δ) (N.delay j) := hQD (by simpa using hq)
  obtain ⟨f, hf, hfφ, hf0⟩ := N.exists_function_of_lines hw
    (φ := fun j q => zeroSign j * √μ * φ j q) (fun j => contDiff_const.mul (hφ j)) hQ hQD'
    fun j q hq => by rw [hφQ j q hq, mul_zero]
  obtain ⟨h, hh, hhψ, hh0⟩ := N.exists_function_of_lines hw hψ hQ hQD' hψQ
  have hσ (j : Fin g ⊕ Fin g) : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by
    cases j <;> simp [zeroSign]
  have hμμ : √μ * √μ = μ := Real.mul_self_sqrt hμ0.le
  have hG (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : (p.1.im, p.2) ∈ Q j) :
      let D := fderiv ℝ (φ j) (p.1.im, p.2)
      let G := N.gradient f (N.line j p)
      G ⬝ᵥ N.field (N.line j p) = -(√μ * D (0, 1)) ∧
        G ⬝ᵥ G = μ * ((N.turn j p).im * D (1, 0) ^ 2 + D (0, 1) ^ 2) := by
    intro D G
    have h1 : f ∘ N.line j =ᶠ[𝓝 p] fun q => zeroSign j * √μ * φ j (q.1.im, q.2) := by
      filter_upwards [(isOpen_lineDomain _ _ _ _).mem_nhds (hQD hp)] with q hq using hfφ j q hq
    have h2 (v : ℂ × ℝ) : fderiv ℝ (f ∘ N.line j) p v =
        zeroSign j * √μ * D (1, 0) * v.1.im + zeroSign j * √μ * D (0, 1) * v.2 := by
      have h2 := (((hφ j).differentiable (by simp) (p.1.im, p.2)).hasFDerivAt.comp p
        ((imCLM.comp (.fst ℝ ℂ ℝ)).prod (.snd ℝ ℂ ℝ)).hasFDerivAt).const_mul (zeroSign j * √μ)
      have h3 : ((v.1.im, v.2) : ℝ × ℝ) = v.1.im • (1, 0) + v.2 • (0, 1) := by simp
      rw [h1.fderiv_eq]
      refine (congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A v) h2.fderiv).trans ?_
      change zeroSign j * √μ * D (v.1.im, v.2) = _
      rw [h3, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hσσ : zeroSign j * zeroSign j = (1 : ℝ) := by rcases hσ j with h | h <;> simp [h]
    obtain ⟨h3, h4⟩ := (hmap j p hp).gradient_eq (hf.mdifferentiableAt (by simp)) h2
      ((hσ j).symm.imp (by rintro h; simp [h]) (by rintro h; simp [h]))
    refine ⟨h3.trans ?_, h4.trans ?_⟩
    · linear_combination -(√μ * D (0, 1)) * hσσ
    · linear_combination (D (0, 1) ^ 2 + (N.turn j p).im * D (1, 0) ^ 2) *
        (μ * hσσ + zeroSign j * zeroSign j * hμμ)
  have hx (x : M) : (∃ j p, (p.1.im, p.2) ∈ Q j ∧ N.line j p = x) ∨
      f =ᶠ[𝓝 x] 0 ∧ h =ᶠ[𝓝 x] 0 := by
    by_cases hx : ∃ j p, (p.1.im, p.2) ∈ Q j ∧ N.line j p = x
    · exact .inl hx
    · have h1 j p (_ : p ∈ lineDomain δ μ (-δ) (N.delay j)) hp h := hx ⟨j, p, hp, h⟩
      exact .inr ⟨hf0 x h1, hh0 x h1⟩
  refine ⟨f, h, hf, hh, fun x => ?_, fun x hN => ?_, fun x hN => ?_, fun x => ?_,
    fun j p hp ht k => ?_⟩
  · obtain ⟨j, p, hp, rfl⟩ | ⟨-, h1⟩ := hx x
    · exact hhψ j p (hQD hp) ▸ hψ1 j _
    · simp [h1.self_of_nhds]
  · obtain ⟨j, p, hp, rfl⟩ | ⟨h1, h2⟩ := hx x
    · exact (hN (hmap j p hp).dotProduct_self).elim
    · exact ⟨h1.self_of_nhds, h2.self_of_nhds⟩
  · obtain ⟨j, p, hp, rfl⟩ | ⟨-, h1⟩ := hx x
    · rw [hhψ j p (hQD hp)] at hN
      exact ⟨j, p, (hp.2.trans (mul_exp_max_le (by positivity) hμ0 _)).trans hrδ, hψs j _ hN, rfl⟩
    · exact (hN h1.self_of_nhds).elim
  · obtain ⟨j, p, hp, rfl⟩ | ⟨h1, h2⟩ := hx x
    · obtain ⟨h1, h2⟩ := hG j p hp
      have h3 := hest j (p.1.im, p.2) (hQD hp).1.2.le (N.turn j p).im
        (((hturn F A ε δ μ B hμ0 hδ.1 le_rfl N j).2 p ((hp.2.trans (mul_exp_max_le (by positivity)
          hμ0 _)).trans hrδ) (hQD hp).1.2).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁)
            (Real.exp_pos _).le))
      have h4 := hψ1 j (p.1.im, p.2)
      have h5 : N.field (N.line j p) ⬝ᵥ N.field (N.line j p) = 1 := (hmap j p hp).dotProduct_self
      set D := fderiv ℝ (φ j) (p.1.im, p.2)
      set G := N.gradient f (N.line j p)
      set u := N.field (N.line j p)
      intro X
      have hX : X = G + ψ j (p.1.im, p.2) • u := by
        funext k
        change frameDeriv N.frame k f (N.line j p) + h (N.line j p) * u k = _
        rw [hhψ j p (hQD hp)]
        rfl
      have h6 : 0 ≤ G ⬝ᵥ G := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have h7 : G ⬝ᵥ G ≤ C * (ψ j (p.1.im, p.2) / 2 + G ⬝ᵥ u) := by
        calc _ = √μ * (√μ * ((N.turn j p).im * D (1, 0) ^ 2 + D (0, 1) ^ 2)) := by
              rw [h2, ← mul_assoc, hμμ]
          _ ≤ √μ * (C * (C * ψ j (p.1.im, p.2) - D (0, 1))) := by gcongr
          _ = C * (√μ * C * ψ j (p.1.im, p.2) + G ⬝ᵥ u) := by
              rw [h1]
              ring
          _ ≤ C * (1 / 2 * ψ j (p.1.im, p.2) + G ⬝ᵥ u) := by
              have h8 := h4.1
              gcongr
          _ = _ := by ring
      have h8 : 0 ≤ ψ j (p.1.im, p.2) / 2 + G ⬝ᵥ u := nonneg_of_mul_nonneg_right (h6.trans h7) hC
      have h9 : X ⬝ᵥ u = G ⬝ᵥ u + ψ j (p.1.im, p.2) := by
        rw [hX, add_dotProduct, smul_dotProduct, h5, smul_eq_mul, mul_one]
      have h10 : X ⬝ᵥ X = G ⬝ᵥ G + 2 * ψ j (p.1.im, p.2) * (G ⬝ᵥ u) + ψ j (p.1.im, p.2) ^ 2 := by
        rw [hX]
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h5,
          dotProduct_comm u G, smul_eq_mul]
        ring
      rw [h9, h10]
      have h11 := h4.1
      have h12 := h4.2
      nlinarith
    · intro X
      have hX : X = 0 := by
        funext k
        change frameDeriv N.frame k f x + h x * N.field x k = 0
        rw [frameDeriv, h1.mfderiv_eq, h2.self_of_nhds, Pi.zero_apply, zero_mul]
        exact (add_zero _).trans (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
          A (N.frame k x)) mfderiv_const)
      rw [hX]
      simp
  · have h0 : N.height j p.2 ≤ (|C₂| + 1) * Real.exp (-2 * p.2 / μ) := by
      have h1 : max C₁ (k' j) ≤ |C₂| + 1 := (hC₂ j).trans ((le_abs_self _).trans (by linarith))
      rcases le_total p.2 (N.delay j - μ * (d + 1)) with h2 | h2
      · exact ((hkh j _ (N.isNeck hδ.1 j)).2.1 _ h2).trans_le
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h1) (Real.exp_pos _).le)
      · have h3 := ((hturn F A ε δ μ B hμ0 hδ.1 le_rfl N j).2 (0, p.2)
          (by simpa using (half_pos hδ.1).le) hp.1.2).2
        rw [show N.turn j (0, p.2) = N.height j p.2 * I from if_neg (by
          have h4 := hD j
          simp only [not_lt]
          linarith), im_ofReal_mul, I_im, mul_one, max_eq_left hp.1.1.le] at h3
        exact h3.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h1) (Real.exp_pos _).le)
    have h1 : |p.1.im| ≤ r / 2 * Real.exp (-2 * p.2 / μ) := by
      refine hp.2.le.trans ((mul_le_mul_of_nonneg_left h0 (by positivity)).trans_eq ?_)
      field_simp
    have h2 : (p.1.im, p.2) ∈ Q j := by
      refine ⟨⟨?_, ?_⟩, h1.trans ?_⟩
      · linarith [hp.1.1]
      · linarith
      · rw [max_eq_left hp.1.1.le]
        gcongr
        linarith
    obtain ⟨h3, h4⟩ := hstr j (p.1.im, p.2) ⟨hp.1.1.le, ht⟩ h1
    obtain ⟨h5, h6⟩ := hG j p h2
    rw [h4] at h5
    rw [h3, h4] at h6
    have h7 : N.field (N.line j p) ⬝ᵥ N.field (N.line j p) = 1 := (hmap j p h2).dotProduct_self
    have h8 : N.gradient f (N.line j p) - √μ • N.field (N.line j p) = 0 := by
      refine dotProduct_self_eq_zero.1 ?_
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, h5, h6, h7,
        dotProduct_comm (N.field _) (N.gradient f _), smul_eq_mul]
      linear_combination -hμμ
    exact congrFun (sub_eq_zero.1 h8) k

end SeibergWitten.HeegaardPlug.AlignedField
