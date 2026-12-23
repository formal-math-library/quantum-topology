/-
The decay of discs along their edges, and their continuation.
-/
import Canon.Lemmas.Analysis.Seeley.Weighted
import Canon.Lemmas.FloerAnalysis.Transverse.SectionEnds

/-!
# The decay of a disc along one of its edges

The coordinates of a disc that converges exponentially at its ends do so near an edge, with all
derivatives. They are continued across the edge with the same bounds.

## Main results

* `SeibergWitten.HeegaardPlug.exists_norm_iteratedFDerivWithin_le`: the decay.
* `SeibergWitten.HeegaardPlug.exists_contDiff_eq_of_decay`: the continuation.
-/

open FloerAnalysis Metric SeeleyExtension Set Topology
open scoped ContDiff Manifold Pointwise

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The change from one constant to another one takes place in a compact set. -/
private theorem exists_norm_iteratedFDeriv_transition_le (κ : ℝ) (c₀ c : ℂ) (n : ℕ) :
    ∃ C, ∀ s r : ℝ, ‖iteratedFDeriv ℝ (n + 1)
      (fun x : ℝ × ℝ => c₀ + Real.smoothTransition x.1 • c) (s, r)‖ ≤ C * Real.exp (-κ * |s|) := by
  let f (x : ℝ × ℝ) : ℂ := c₀ + Real.smoothTransition x.1 • c
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_singleton).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)})
    (hf.continuous_iteratedFDeriv (m := n + 1) (by exact_mod_cast le_top)).continuousOn
  refine ⟨|M| * Real.exp |κ|, fun s r => ?_⟩
  have h0 : 0 ≤ |M| * Real.exp |κ| * Real.exp (-κ * |s|) := by positivity
  have h1 (c' : ℂ) (h : f =ᶠ[𝓝 (s, r)] fun _ => c') : iteratedFDeriv ℝ (n + 1) f (s, r) = 0 := by
    rw [(h.iteratedFDeriv ℝ (n + 1)).self_of_nhds, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
    rfl
  rcases lt_or_ge s 0 with hs | hs
  · rw [h1 c₀, norm_zero]
    · exact h0
    · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
        (show (s, r).1 < 0 from hs)] with x hx
      simp only [f]
      rw [Real.smoothTransition.zero_of_nonpos (le_of_lt hx), zero_smul, add_zero]
  rcases lt_or_ge 1 s with hs' | hs'
  · rw [h1 (c₀ + c), norm_zero]
    · exact h0
    · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show 1 < (s, r).1 from hs')] with x hx
      simp only [f]
      rw [Real.smoothTransition.one_of_one_le (le_of_lt hx), one_smul]
  have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) (n + 1) (0, r) (s, 0)
  rw [Prod.mk_add_mk, add_zero, zero_add] at h2
  have h3 : (fun z => f (z + (0, r))) = f := by
    ext1 z
    simp [f]
  rw [h3] at h2
  change ‖iteratedFDeriv ℝ (n + 1) f (s, r)‖ ≤ _
  rw [← h2, mul_assoc, ← Real.exp_add]
  refine (hM (s, 0) ⟨⟨hs, hs'⟩, rfl⟩).trans ((le_abs_self M).trans
    (le_mul_of_one_le_right (abs_nonneg M) (Real.one_le_exp ?_)))
  rw [abs_of_nonneg hs]
  nlinarith [abs_nonneg κ, le_abs_self κ, neg_abs_le κ]

/-- **The continuation of a strip across its edge**, if it converges exponentially at its ends. -/
theorem exists_contDiff_eq_of_decay {κ R ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) {f : ℝ × ℝ → ℂ}
    {c₀ c₁ : ℂ} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Icc 0 ℓ))
    (h0 : ∀ n, ∃ C, ∀ s ≤ -R, ∀ r ∈ Icc 0 ℓ,
      ‖iteratedFDerivWithin ℝ n (fun x => f x - c₀) (univ ×ˢ Icc 0 ℓ) (s, r)‖ ≤
        C * Real.exp (-κ * |s|))
    (h1 : ∀ n, ∃ C, ∀ s, R ≤ s → ∀ r ∈ Icc 0 ℓ,
      ‖iteratedFDerivWithin ℝ n (fun x => f x - c₁) (univ ×ˢ Icc 0 ℓ) (s, r)‖ ≤
        C * Real.exp (-κ * |s|)) :
    ∃ (g : ℝ × ℝ → ℂ) (C : ℕ → ℝ), ∃ ε ∈ Ioc 0 ℓ, ContDiff ℝ ∞ g ∧
      (∀ s, ∀ r ∈ Icc 0 ε, g (s, r) = f (s, r)) ∧ (∀ x, ‖g x‖ ≤ C 0) ∧
        ∀ n s r, ‖iteratedFDeriv ℝ (n + 1) g (s, r)‖ ≤ C (n + 1) * Real.exp (-κ * |s|) := by
  let θ (x : ℝ × ℝ) : ℂ := c₀ + Real.smoothTransition x.1 • (c₁ - c₀)
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)
  have hfθ : ContDiffOn ℝ ∞ (fun x => f x - θ x) (univ ×ˢ Icc 0 ℓ) := hf.sub hθ.contDiffOn
  have h2 (n : ℕ) : ∃ C, ∀ s, ∀ r ∈ Icc 0 ℓ, ‖iteratedFDerivWithin ℝ n (fun x => f x - θ x)
      (univ ×ˢ Icc 0 ℓ) (s, r)‖ ≤ C * Real.exp (-κ * |s|) := by
    obtain ⟨C₀, h0⟩ := h0 n
    obtain ⟨C₁, h1⟩ := h1 n
    set R' := max R 2
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc (-R') R' ×ˢ Icc 0 ℓ) ((hfθ.continuousOn_iteratedFDerivWithin (m := n)
        (by exact_mod_cast le_top) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hℓ))).mono
          (prod_mono_left (subset_univ _)))
    have hR : R ≤ R' := le_max_left _ _
    have hR2 : 2 ≤ R' := le_max_right _ _
    clear_value R'
    refine ⟨max (max C₀ C₁) (|M| * Real.exp (κ * R')), fun s r hr => ?_⟩
    rcases le_or_gt s (-R') with hs | hs
    · have h2 : (fun x => f x - θ x) =ᶠ[𝓝[univ ×ˢ Icc 0 ℓ] (s, r)] fun x => f x - c₀ := by
        refine eventually_nhdsWithin_of_eventually_nhds ?_
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
          (show (s, r).1 < 0 by simp only; linarith)] with x hx
        simp only [θ]
        rw [Real.smoothTransition.zero_of_nonpos (le_of_lt hx), zero_smul, add_zero]
      rw [h2.iteratedFDerivWithin_eq (h2.eq_of_nhdsWithin ⟨trivial, hr⟩)]
      refine (h0 s (by linarith) r hr).trans ?_
      gcongr
      exact (le_max_left _ _).trans (le_max_left _ _)
    rcases le_or_gt R' s with hs' | hs'
    · have h2 : (fun x => f x - θ x) =ᶠ[𝓝[univ ×ˢ Icc 0 ℓ] (s, r)] fun x => f x - c₁ := by
        refine eventually_nhdsWithin_of_eventually_nhds ?_
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
          (show 1 < (s, r).1 by simp only; linarith)] with x hx
        simp only [θ]
        rw [Real.smoothTransition.one_of_one_le (le_of_lt hx), one_smul, add_sub_cancel]
      rw [h2.iteratedFDerivWithin_eq (h2.eq_of_nhdsWithin ⟨trivial, hr⟩)]
      refine (h1 s (by linarith) r hr).trans ?_
      gcongr
      exact (le_max_right _ _).trans (le_max_left _ _)
    · refine (hM (s, r) ⟨⟨hs.le, hs'.le⟩, hr⟩).trans ?_
      have h2 : |M| * Real.exp (κ * R') * Real.exp (-κ * |s|) ≤
          max (max C₀ C₁) (|M| * Real.exp (κ * R')) * Real.exp (-κ * |s|) := by
        gcongr
        exact le_max_right _ _
      refine le_trans ?_ h2
      rw [mul_assoc, ← Real.exp_add]
      refine (le_abs_self M).trans (le_mul_of_one_le_right (abs_nonneg M) (Real.one_le_exp ?_))
      have h3 : |s| ≤ R' := abs_le.2 ⟨hs.le, hs'.le⟩
      nlinarith
  obtain ⟨g, hg, ⟨ε, hε, h3⟩, h4⟩ := exists_contDiff_extension_of_norm_le hℓ hfθ
    (W := fun s => Real.exp (-κ * |s|)) h2
  choose C h4 using h4
  choose D h5 using exists_norm_iteratedFDeriv_transition_le κ c₀ (c₁ - c₀)
  let C' : ℕ → ℝ
    | 0 => ‖c₀‖ + ‖c₁ - c₀‖ + |C 0|
    | n + 1 => D n + C (n + 1)
  refine ⟨fun x => θ x + g x, C', min ε ℓ, ⟨lt_min hε hℓ, min_le_right _ _⟩, hθ.add hg,
    fun s r hr => ?_, fun x => ?_, fun n s r => ?_⟩
  · simp only [h3 s r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩, add_sub_cancel]
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    · have h6 := h4 0 x.1 x.2
      rw [norm_iteratedFDeriv_zero] at h6
      refine h6.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)))
      nlinarith [abs_nonneg x.1]
  · have h6 : iteratedFDeriv ℝ (n + 1) (fun x => θ x + g x) (s, r) =
        iteratedFDeriv ℝ (n + 1) θ (s, r) + iteratedFDeriv ℝ (n + 1) g (s, r) :=
      iteratedFDeriv_add_apply (hθ.contDiffAt.of_le (by exact_mod_cast le_top))
        (hg.contDiffAt.of_le (by exact_mod_cast le_top))
    rw [h6]
    refine (norm_add_le _ _).trans ((add_le_add (h5 n s r) (h4 (n + 1) s r)).trans_eq ?_)
    exact (add_mul _ _ _).symm

variable {σ τ : ℝ}

/-- The change of the coordinates of a strip to those at one of its edges is an isometry. -/
private theorem norm_iteratedFDerivWithin_edge {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (f : ℝ × ℝ → F) (n : ℕ) {T s r : ℝ}
    (hs : T ≤ τ * s) (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖iteratedFDerivWithin ℝ n (fun x : ℝ × ℝ => f (1 / 2 + σ * (1 / 2 - x.2), τ * x.1))
      ({s | T ≤ τ * s} ×ˢ Icc 0 1) (s, r)‖ =
        ‖iteratedFDerivWithin ℝ n f (halfStrip T) (1 / 2 + σ * (1 / 2 - r), τ * s)‖ := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  let L : ℝ × ℝ ≃ₗᵢ[ℝ] ℝ × ℝ :=
    { toFun x := (-σ * x.2, τ * x.1)
      invFun x := (τ * x.2, -σ * x.1)
      map_add' x y := by simp [mul_add]
      map_smul' c x := by simp [mul_left_comm]
      left_inv x := by simp [← mul_assoc, hσσ, hττ]
      right_inv x := by simp [← mul_assoc, hσσ, hττ]
      norm_map' x := by
        have h1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have h2 : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
        simp [Prod.norm_def, h1, h2, max_comm] }
  let b : ℝ × ℝ := (1 / 2 + σ / 2, 0)
  have h1 (x : ℝ × ℝ) : b + L x = (1 / 2 + σ * (1 / 2 - x.2), τ * x.1) := by
    refine Prod.ext ?_ (zero_add _)
    change 1 / 2 + σ / 2 + -σ * x.2 = _
    ring
  let S : Set (ℝ × ℝ) := Icc (-b.1) (1 - b.1) ×ˢ Ici T
  have h2 (x : ℝ × ℝ) : x ∈ S ↔ b + x ∈ halfStrip T := by
    simp only [S, halfStrip, mem_prod, mem_Icc, mem_Ici, Prod.fst_add, Prod.snd_add, b, zero_add]
    refine and_congr_left fun _ => and_congr ?_ ?_ <;> constructor <;> intro h <;> linarith
  have h3 : b +ᵥ S = halfStrip T := by
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem, h2, vadd_eq_add, add_neg_cancel_left]
  have h4 : {s | T ≤ τ * s} ×ˢ Icc (0 : ℝ) 1 = L ⁻¹' S := by
    ext x
    rw [mem_preimage, h2, h1]
    refine and_comm.trans (and_congr_left fun _ => ?_)
    simp only [mem_Icc]
    rcases hσ with rfl | rfl <;> constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith
  have h5 : L (s, r) ∈ S := by
    rw [← mem_preimage, ← h4]
    exact ⟨hs, hr⟩
  have h6 := L.norm_iteratedFDerivWithin_comp_right (fun z => f (b + z))
    ((uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Ici T)) h5 n
  rw [iteratedFDerivWithin_comp_add_left, h3, h1, ← h4] at h6
  rw [← h6]
  congr 2
  ext1 x
  exact congrArg f (h1 x).symm

private theorem uniqueDiffOn_edge (hτ : τ = 1 ∨ τ = -1) (T : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    UniqueDiffOn ℝ ({s | T ≤ τ * s} ×ˢ Icc 0 ℓ) := by
  refine UniqueDiffOn.prod ?_ (uniqueDiffOn_Icc hℓ)
  rcases hτ with rfl | rfl
  · convert uniqueDiffOn_Ici T using 1
    ext s
    simp
  · convert uniqueDiffOn_Iic (-T) using 1
    ext s
    simp [le_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {u : C(closedBall (0 : ℂ) 1, X)} {z : X}

/-- **The decay of the coordinates of a disc near an edge.** -/
theorem exists_norm_iteratedFDerivWithin_le (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hu : ConvergesExponentially 𝓘(ℝ, E) (fun p => stripForm u (p.1, τ * p.2)) z) {G : X → ℂ}
    {O : Set X} (hO : IsOpen O) (hz : z ∈ O) (hG : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ G O)
    {f : ℝ × ℝ → ℂ} {ℓ : ℝ} (hℓ : ℓ ∈ Ioc (0 : ℝ) 1) (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Icc 0 ℓ))
    {T : ℝ} (hfG : ∀ s, T ≤ τ * s → ∀ r ∈ Icc 0 ℓ,
      f (s, r) = G (stripForm u (1 / 2 + σ * (1 / 2 - r), s))) :
    ∃ κ₀ R, 0 < κ₀ ∧ ∀ κ ≤ κ₀, ∀ n, ∃ C, ∀ s, R ≤ τ * s → ∀ r ∈ Icc 0 ℓ,
      ‖iteratedFDerivWithin ℝ n (fun x => f x - G z) (univ ×ˢ Icc 0 ℓ) (s, r)‖ ≤
        C * Real.exp (-κ * |s|) := by
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  obtain ⟨T', C, δ, hδ, hb, h0⟩ := Transverse.exists_end_bounds hu (Ψ := fun q => G q.2 - G z)
    (W := univ ×ˢ O) (isOpen_univ.prod hO)
    ((hG.comp contMDiffOn_snd fun q hq => hq.2).sub contMDiffOn_const)
    (fun s _ => ⟨trivial, hz⟩) fun s _ => sub_self _
  set R := max T' (max T 0)
  have hR : T' ≤ R := le_max_left _ _
  refine ⟨δ / 2, R, half_pos hδ, fun κ hκ n => ?_⟩
  obtain ⟨D, hD0, hD⟩ := exists_iteratedFDerivWithin_exp_decay hb hδ.le
    (C := C * Real.exp (-δ * T'))
    (fun p hp => (h0 p hp).trans_eq (by rw [mul_assoc, ← Real.exp_add]; ring_nf)) n
  refine ⟨D * Real.exp (δ / 2 * T'), fun s hs r hr => ?_⟩
  let Φ (p : ℝ × ℝ) : ℂ := G (stripForm u (p.1, τ * p.2)) - G z
  let A (x : ℝ × ℝ) : ℝ × ℝ := (1 / 2 + σ * (1 / 2 - x.2), τ * x.1)
  have h1 : MapsTo A ({s | T' ≤ τ * s} ×ˢ Icc 0 1) (halfStrip T') := by
    rintro x ⟨h1, h2, h3⟩
    refine ⟨?_, h1⟩
    rcases hσ with rfl | rfl <;> constructor <;> simp only [A] <;> linarith
  have h2 : ContDiffOn ℝ ∞ (Φ ∘ A) ({s | T' ≤ τ * s} ×ˢ Icc 0 1) :=
    hb.1.comp (by fun_prop) h1
  have hsr : (s, r) ∈ {s | R ≤ τ * s} ×ˢ Icc 0 ℓ := ⟨hs, hr⟩
  have h3 := uniqueDiffOn_edge hτ R hℓ.1
  have h4 : {s | R ≤ τ * s} ×ˢ Icc 0 ℓ ⊆ {s | T' ≤ τ * s} ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (fun s hs => hR.trans hs) (Icc_subset_Icc_right hℓ.2)
  rw [← iteratedFDerivWithin_subset (s := {s | R ≤ τ * s} ×ˢ Icc 0 ℓ)
    (prod_mono (subset_univ _) Subset.rfl) h3 (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hℓ.1))
    ((hf.sub contDiffOn_const).of_le (by exact_mod_cast le_top)) hsr,
    iteratedFDerivWithin_congr (f := Φ ∘ A) (fun x hx => ?_) hsr,
    iteratedFDerivWithin_subset h4 h3 (uniqueDiffOn_edge hτ T' one_pos)
      (h2.of_le (by exact_mod_cast le_top)) hsr]
  · refine (norm_iteratedFDerivWithin_edge hσ hτ Φ n (h4 hsr).1 (h4 hsr).2).trans_le
      ((hD _ (h1 (h4 hsr))).trans ?_)
    have h5 : |s| = τ * s := by
      have h5 : 0 ≤ τ * s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
      rw [← abs_of_nonneg h5, abs_mul]
      rcases hτ with rfl | rfl <;> simp
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD0
    have h6 := mul_le_mul_of_nonneg_right hκ (abs_nonneg s)
    simp only [A, ← h5]
    linarith
  · have h5 := hfG x.1 (((le_max_left _ _).trans (le_max_right _ _)).trans hx.1) x.2 hx.2
    simp only [Φ, A, Function.comp_apply, ← mul_assoc, hττ, one_mul]
    rw [← h5]

end SeibergWitten.HeegaardPlug
