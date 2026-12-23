/-
The spectral flow of the compressions of a family of operators.
-/
import Canon.Lemmas.SpectralFlow.BoundedHomotopy
import Canon.Lemmas.SpectralFlow.Negation

/-!
# The flow of a compression

Let `N` embed `S₁` isometrically in `S`, with adjoint `P`, and let `E` be close to the compression
`P L N` of `L`.  If `L` is bounded below on the kernel of `P`, up to the range of `N`, then the
operators `(v, b) ↦ (L v + σ N b, σ P v - E b)` are bounded below for large `σ`, and for all `σ`
where `E` is bounded below by more than the square of `L N - N E`.  So `L` and `E` have one spectral
flow.

## Main results

* `SpectralFlow.isSpectralFlow_compression`: the flow of a compression.
-/

open Filter Module Set Topology
open scoped RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SpectralFlow

variable {S S₁ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S₁]
  [InnerProductSpace ℝ S₁] {L : End ℝ S} {E : End ℝ S₁} {N : S₁ →ₗᵢ[ℝ] S} {P : S →ₗ[ℝ] S₁}

/-- The operator `(v, b) ↦ (L v + σ N b, σ P v - E b)`. -/
private def coupled (L : End ℝ S) (E : End ℝ S₁) (N : S₁ →ₗᵢ[ℝ] S) (P : S →ₗ[ℝ] S₁) (σ : ℝ) :
    End ℝ (WithLp 2 (S × S₁)) where
  toFun u := WithLp.toLp 2 (L u.fst + σ • N u.snd, σ • P u.fst - E u.snd)
  map_add' u v := (WithLp.ofLp_injective 2) (Prod.ext (by simp; abel) (by simp; abel))
  map_smul' c u := (WithLp.ofLp_injective 2) (Prod.ext (by simp [smul_comm c])
    (by simp [smul_comm c, smul_sub]))

omit [InnerProductSpace ℝ S] [InnerProductSpace ℝ S₁] in
/-- The norm of a pair is at most the sum of the norms. -/
private theorem norm_le_add (u : WithLp 2 (S × S₁)) : ‖u‖ ≤ ‖u.fst‖ + ‖u.snd‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [norm_nonneg u.fst, norm_nonneg u.snd]

/-- The adjoint of an isometry is a left inverse. -/
private theorem apply_isometry (hP : ∀ v b, ⟪P v, b⟫ = ⟪v, N b⟫) (b : S₁) : P (N b) = b :=
  ext_inner_right ℝ fun c => by rw [hP, N.inner_map_map]

/-- The adjoint of an isometry does not increase the norm. -/
private theorem norm_adjoint_le (hP : ∀ v b, ⟪P v, b⟫ = ⟪v, N b⟫) (v : S) : ‖P v‖ ≤ ‖v‖ := by
  rcases (norm_nonneg (P v)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg v
  · refine le_of_mul_le_mul_right ?_ h
    rw [← real_inner_self_eq_norm_mul_norm, hP, ← N.norm_map (P v)]
    exact real_inner_le_norm _ _

/-- The arithmetic of the bound of the coupled operator. -/
private theorem exists_add_le {g β D : ℝ} (hg : 0 < g) (hβ : 0 ≤ β) (hD : 0 < D)
    (hβD : 2 * β ^ 2 ≤ g * D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ζ b z : ℝ, 0 ≤ ζ → g * w ≤ z + β * ζ →
      D * ζ ≤ z + β * w + D / 4 * ζ → D * b ≤ z + β * w + D / 4 * ζ → w + ζ + b ≤ C * z := by
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 4 * (g + β) / (g * D) := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = (1 + β * C₁) / g := ⟨_, rfl⟩
  have p1 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have p2 : 0 ≤ C₂ := by rw [hC₂]; positivity
  refine ⟨C₂ + C₁ + (1 + β * C₂ + D / 4 * C₁) / D, by positivity, fun w ζ b z hζ h1 h2 h3 => ?_⟩
  have e1 : ζ ≤ C₁ * z := by
    rw [hC₁, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_le_mul_of_nonneg_left h2 hg.le,
      mul_le_mul_of_nonneg_right hβD hζ]
  have e2 : w ≤ C₂ * z := by
    rw [hC₂, div_mul_eq_mul_div, le_div_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_left e1 hβ]
  have e3 : b ≤ (1 + β * C₂ + D / 4 * C₁) / D * z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left e2 hβ, mul_le_mul_of_nonneg_left e1 hD.le]
  linarith

/-- The coupled operator is bounded below. -/
private theorem exists_norm_le_coupled (hL : L.IsSymmetric) (hE : E.IsSymmetric)
    (hP : ∀ v b, ⟪P v, b⟫ = ⟪v, N b⟫) {g β D σ : ℝ} (hg : 0 < g)
    (hgap : ∀ v, P v = 0 → ∀ b, g * ‖v‖ ≤ ‖L v + N b‖) (hβ : 0 ≤ β)
    (hR : ∀ b, ‖L (N b) - N (E b)‖ ≤ β * ‖b‖) (hD : 0 < D) (hβD : 2 * β ^ 2 ≤ g * D)
    (hPL : ∀ b, ‖P (L (N b)) - E b‖ ≤ D / 4 * ‖b‖)
    (hED : ∀ b, D ^ 2 * ‖b‖ ^ 2 ≤ ‖E b‖ ^ 2 + σ ^ 2 * ‖b‖ ^ 2) :
    ∃ C : ℝ, ∀ u, ‖u‖ ≤ C * ‖coupled L E N P σ u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_add_le hg hβ hD hβD
  refine ⟨C * 2, fun u => ?_⟩
  set v := u.fst
  set b := u.snd
  set ζ := P v
  set w := v - N ζ
  set f := L v + σ • N b
  set h := σ • ζ - E b
  have hw : P w = 0 := by rw [map_sub, apply_isometry hP, sub_self]
  have h1 : g * ‖w‖ ≤ ‖f‖ + β * ‖ζ‖ := by
    refine (hgap w hw (E ζ + σ • b)).trans ?_
    rw [show L w + N (E ζ + σ • b) = f - (L (N ζ) - N (E ζ)) by
      simp only [w, f, map_sub, map_add, map_smul]; abel]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hR ζ))
  have h2 : ‖P (L w)‖ ≤ β * ‖w‖ := by
    set q := P (L w)
    rcases (norm_nonneg q).eq_or_lt with h | h
    · rw [← h]; positivity
    refine le_of_mul_le_mul_right ?_ h
    have e : ⟪q, q⟫ = ⟪w, L (N q) - N (E q)⟫ := by
      rw [inner_sub_right, ← hP w, hw, inner_zero_left, sub_zero, ← hL w, ← hP]
    rw [← real_inner_self_eq_norm_mul_norm, e, mul_right_comm, mul_comm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hR q) (norm_nonneg w))
  have h3 : ‖E ζ + σ • b‖ ≤ ‖f‖ + β * ‖w‖ + D / 4 * ‖ζ‖ := by
    rw [show E ζ + σ • b = P f - P (L w) - (P (L (N ζ)) - E ζ) by
      simp only [w, f, map_sub, map_add, map_smul, apply_isometry hP]; abel]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_adjoint_le hP f) h2)) (hPL ζ))
  have h4 : ‖E ζ + σ • b‖ ^ 2 + ‖h‖ ^ 2 = ‖E ζ‖ ^ 2 + ‖E b‖ ^ 2 + σ ^ 2 * (‖ζ‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hE ζ b]
    ring
  have h5 : ∀ x : ℝ, 0 ≤ x → (D * x) ^ 2 ≤ ‖E ζ + σ • b‖ ^ 2 + ‖h‖ ^ 2 →
      D * x ≤ ‖f‖ + ‖h‖ + β * ‖w‖ + D / 4 * ‖ζ‖ := fun x hx hle => by
    have := le_of_sq_le_sq (a := D * x) (b := ‖E ζ + σ • b‖ + ‖h‖)
      (by nlinarith [norm_nonneg (E ζ + σ • b), norm_nonneg h]) (by positivity)
    linarith
  have h6 := hC ‖w‖ ‖ζ‖ ‖b‖ (‖f‖ + ‖h‖) (norm_nonneg ζ) (by linarith [norm_nonneg h])
    (h5 _ (norm_nonneg ζ) (by rw [h4]; nlinarith [hED ζ, sq_nonneg ‖E b‖, sq_nonneg (σ * ‖b‖)]))
    (h5 _ (norm_nonneg b) (by rw [h4]; nlinarith [hED b, sq_nonneg ‖E ζ‖, sq_nonneg (σ * ‖ζ‖)]))
  have h7 : ‖f‖ + ‖h‖ ≤ 2 * ‖coupled L E N P σ u‖ := by
    rw [two_mul]
    exact add_le_add (WithLp.norm_fst_le _ (coupled L E N P σ u))
      (WithLp.norm_snd_le _ (coupled L E N P σ u))
  have h8 : ‖v‖ ≤ ‖w‖ + ‖ζ‖ := by
    have := norm_add_le w (N ζ)
    rwa [sub_add_cancel, N.norm_map] at this
  nlinarith [mul_le_mul_of_nonneg_left h7 hC0, norm_le_add u]

/-- The coupled operator is symmetric. -/
private theorem isSymmetric_coupled (hL : L.IsSymmetric) (hE : E.IsSymmetric)
    (hP : ∀ v b, ⟪P v, b⟫ = ⟪v, N b⟫) (σ : ℝ) : (coupled L E N P σ).IsSymmetric := fun u v => by
  show ⟪L u.fst + σ • N u.snd, v.fst⟫ + ⟪σ • P u.fst - E u.snd, v.snd⟫ =
    ⟪u.fst, L v.fst + σ • N v.snd⟫ + ⟪u.snd, σ • P v.fst - E v.snd⟫
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hP, hL u.fst, hE u.snd]
  rw [real_inner_comm (P v.fst), hP, real_inner_comm v.fst]
  ring

/-- The value without coupling. -/
private theorem coupled_zero_apply (u : WithLp 2 (S × S₁)) :
    coupled L E N P 0 u = WithLp.toLp 2 (L u.fst, -E u.snd) := by
  show WithLp.toLp 2 (L u.fst + (0 : ℝ) • N u.snd, (0 : ℝ) • P u.fst - E u.snd) = _
  rw [zero_smul, zero_smul, add_zero, zero_sub]

/-- Without coupling the operator is solvable. -/
private theorem solvableOperator_coupled (hL : SolvableOperator L) (hE : SolvableOperator E)
    (hP : ∀ v b, ⟪P v, b⟫ = ⟪v, N b⟫) : SolvableOperator (coupled L E N P 0) := by
  have hsource : ∀ (μ : ℝ) (f : WithLp 2 (S × S₁)) (u : ℕ → WithLp 2 (S × S₁)), CauchySeq u →
      (∀ v, Tendsto (fun n => ⟪u n, coupled L E N P 0 v - μ • v⟫) atTop (𝓝 ⟪f, v⟫)) →
      ∃ a, Tendsto u atTop (𝓝 a) := fun μ f u hu h => by
    have hu' := (WithLp.prod_uniformContinuous_ofLp 2 S S₁).comp_cauchySeq hu
    obtain ⟨a, ha⟩ := hL.exists_tendsto_source μ f.fst (fun n => (u n).fst)
      (uniformContinuous_fst.comp_cauchySeq hu') fun v => by
        simpa [coupled_zero_apply, WithLp.prod_inner_apply] using h (WithLp.toLp 2 (v, 0))
    obtain ⟨b, hb⟩ := hE.exists_tendsto_source (-μ) (-f.snd) (fun n => (u n).snd)
      (uniformContinuous_snd.comp_cauchySeq hu') fun v => by
        have := (h (WithLp.toLp 2 (0, v))).neg
        simpa [coupled_zero_apply, WithLp.prod_inner_apply, inner_sub_right, inner_add_right,
          add_comm] using this
    exact ⟨WithLp.toLp 2 (a, b), ((WithLp.prod_continuous_toLp 2 S S₁).tendsto (a, b)).comp
      (ha.prodMk_nhds hb)⟩
  refine ⟨⟨isSymmetric_coupled hL.isSymmetric hE.isSymmetric hP 0, fun C u h h' => ?_,
    fun μ u hu h => hsource μ 0 u hu (by simpa using h)⟩, hsource⟩
  obtain ⟨φ, hφ, h1⟩ := hL.exists_cauchySeq_subseq C (fun n => (u n).fst)
    (fun n => (WithLp.norm_fst_le _ _).trans (h n)) fun n => by
      have := (WithLp.norm_fst_le _ _).trans (h' n)
      rwa [coupled_zero_apply] at this
  obtain ⟨ψ, hψ, h2⟩ := hE.exists_cauchySeq_subseq C (fun n => (u (φ n)).snd)
    (fun n => (WithLp.norm_snd_le _ _).trans (h _)) fun n => by
      have := (WithLp.norm_snd_le _ _).trans (h' (φ n))
      rwa [coupled_zero_apply, WithLp.toLp_snd, norm_neg] at this
  exact ⟨φ ∘ ψ, hφ.comp hψ, (WithLp.prod_uniformContinuous_toLp 2 S S₁).comp_cauchySeq
    ((h1.comp_tendsto hψ.tendsto_atTop).prodMk h2)⟩

/-- The eigenspaces of the operator without coupling. -/
private theorem eigenspace_coupled (μ : ℝ) : eigenspace ((coupled L E N P 0).toPMap ⊤) μ =
    (eigenspace (directSum (L.toPMap ⊤) (-E.toPMap ⊤)) μ).map
      ((WithLp.linearEquiv 2 ℝ (S × S₁)).symm : S × S₁ →ₗ[ℝ] WithLp 2 (S × S₁)) := by
  ext u
  have h : u ∈ eigenspace ((coupled L E N P 0).toPMap ⊤) μ ↔
      u.ofLp ∈ eigenspace (directSum (L.toPMap ⊤) (-E.toPMap ⊤)) μ := by
    rw [mem_eigenspace_directSum, eigenspace_neg, mem_eigenspace_toPMap_iff,
      mem_eigenspace_toPMap_iff, mem_eigenspace_toPMap_iff, coupled_zero_apply, neg_smul,
      ← neg_eq_iff_eq_neg]
    exact ⟨fun h => ⟨congrArg WithLp.fst h, congrArg WithLp.snd h⟩,
      fun h => WithLp.ofLp_injective 2 (Prod.ext h.1 h.2)⟩
  rw [h]
  exact ⟨fun hu => ⟨_, hu, rfl⟩, fun ⟨_, hv, e⟩ => e ▸ hv⟩

/-- The differences of the coupled operators. -/
private theorem norm_coupled_sub_le {L' : End ℝ S} {E' : End ℝ S₁}
    (hP : ∀ v b, ⟪P v, b⟫ = ⟪v, N b⟫) {ε σ σ' : ℝ} (hL : ∀ v, ‖L' v - L v‖ ≤ ε * ‖v‖)
    (hE : ∀ b, ‖E' b - E b‖ ≤ ε * ‖b‖) (hσ : |σ' - σ| ≤ ε) (u : WithLp 2 (S × S₁)) :
    ‖coupled L' E' N P σ' u - coupled L E N P σ u‖ ≤ 4 * ε * ‖u‖ := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hσ
  have h1 : (coupled L' E' N P σ' u - coupled L E N P σ u).fst =
      L' u.fst - L u.fst + (σ' - σ) • N u.snd := by
    show L' u.fst + σ' • N u.snd - (L u.fst + σ • N u.snd) = _
    module
  have h2 : (coupled L' E' N P σ' u - coupled L E N P σ u).snd =
      (σ' - σ) • P u.fst - (E' u.snd - E u.snd) := by
    show σ' • P u.fst - E' u.snd - (σ • P u.fst - E u.snd) = _
    module
  have h3 := norm_add_le (L' u.fst - L u.fst) ((σ' - σ) • N u.snd)
  have h4 := norm_sub_le ((σ' - σ) • P u.fst) (E' u.snd - E u.snd)
  rw [← h1, norm_smul, N.norm_map, Real.norm_eq_abs] at h3
  rw [← h2, norm_smul, Real.norm_eq_abs] at h4
  have h5 := mul_le_mul hσ (norm_adjoint_le hP u.fst) (norm_nonneg _) hε
  have h6 := mul_le_mul_of_nonneg_right hσ (norm_nonneg u.snd)
  have h7 := mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ u) hε
  have h8 := mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ u) hε
  linarith [norm_le_add (coupled L' E' N P σ' u - coupled L E N P σ u), hL u.fst, hE u.snd]

/-- **The flow of a compression.**  Let an isometry `N` carry `E` to `L` up to a bounded term.  If
`L` is bounded below on the complement of the range of `N`, up to that range, and `E` is bounded
below at the ends by more than the square of that term and close there to the compression of `L`,
then `L` and `E` have one spectral flow. -/
theorem isSpectralFlow_compression {L : ℝ → End ℝ S} {E : ℝ → End ℝ S₁}
    (hL : ∀ c ∈ Icc (0 : ℝ) 1, SolvableOperator (L c))
    (hE : ∀ c ∈ Icc (0 : ℝ) 1, SolvableOperator (E c))
    (hLc : ∀ c ∈ Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∀ᶠ c' in 𝓝[Icc 0 1] c,
      ∀ v, ‖L c' v - L c v‖ ≤ ε * ‖v‖)
    (hEc : ∀ c ∈ Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∀ᶠ c' in 𝓝[Icc 0 1] c,
      ∀ b, ‖E c' b - E c b‖ ≤ ε * ‖b‖)
    (N : S₁ →ₗᵢ[ℝ] S) (P : S →ₗ[ℝ] S₁) (hP : ∀ v b, ⟪P v, b⟫ = ⟪v, N b⟫)
    (hK : ∃ K, ∀ c ∈ Icc (0 : ℝ) 1, ∀ b, ‖L c (N b) - N (E c b)‖ ≤ K * ‖b‖) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ c ∈ Icc (0 : ℝ) 1, ∀ v, P v = 0 → ∀ b, g * ‖v‖ ≤ ‖L c v + N b‖)
    (hends : ∀ c ∈ ({0, 1} : Set ℝ), ∃ β δ, 0 < δ ∧ 4 * β ^ 2 ≤ g * δ ∧ ∀ b, δ * ‖b‖ ≤ ‖E c b‖ ∧
      ‖L c (N b) - N (E c b)‖ ≤ β * ‖b‖ ∧ ‖P (L c (N b)) - E c b‖ ≤ δ / 4 * ‖b‖)
    {n : ℤ} (hn : IsSpectralFlow (fun c => (L c).toPMap ⊤) 0 1 n) :
    IsSpectralFlow (fun c => (E c).toPMap ⊤) 0 1 n := by
  set p : ℝ → ℝ := fun c => projIcc 0 1 zero_le_one c
  have hpI : ∀ c, p c ∈ Icc (0 : ℝ) 1 := fun c => (projIcc 0 1 zero_le_one c).2
  have hpe : ∀ c ∈ Icc (0 : ℝ) 1, p c = c := fun c hc =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one hc)
  have hpc : ∀ c, Tendsto p (𝓝 c) (𝓝[Icc 0 1] (p c)) := fun c => tendsto_nhdsWithin_iff.2
    ⟨(continuous_subtype_val.comp continuous_projIcc).tendsto c, .of_forall hpI⟩
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ c ∈ Icc (0 : ℝ) 1, ∀ b,
      ‖L c (N b) - N (E c b)‖ ≤ K * ‖b‖ := by
    obtain ⟨K, hK⟩ := hK
    exact ⟨|K|, abs_nonneg K, fun c hc b => (hK c hc b).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg b))⟩
  obtain ⟨k, hk, hk1, hk2⟩ : ∃ k : ℝ, 0 < k ∧ 2 * K ^ 2 ≤ g * k ∧ K ≤ k / 4 :=
    ⟨2 * K ^ 2 / g + 4 * K + 1, by positivity, by field_simp; nlinarith [mul_nonneg hg.le hK0],
      by linarith [show 0 ≤ 2 * K ^ 2 / g by positivity]⟩
  set A : ℝ × ℝ → End ℝ (WithLp 2 (S × S₁)) := fun q =>
    coupled (L (p q.2)) (E (p q.2)) N P (q.1 * k) with hA
  have hA0 : ∀ t, A (0, t) = coupled (L (p t)) (E (p t)) N P 0 := fun t => by
    simp only [hA, zero_mul]
  have hinj : ∀ c ∈ ({0, 1} : Set ℝ), eigenCount ((E c).toPMap ⊤) {0} = 0 := fun c hc => by
    obtain ⟨_, δ, hδ, -, h⟩ := hends c hc
    have hbot : eigenspace ((E c).toPMap ⊤) 0 = ⊥ := (Submodule.eq_bot_iff _).2 fun b hb => by
      have h1 := (h b).1
      rw [mem_eigenspace_toPMap_iff.1 hb, zero_smul, norm_zero] at h1
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hδ)
    rw [eigenCount, spectralSubspace, iSup_singleton, hbot, finrank_bot]
  obtain ⟨m, hm⟩ := exists_isSpectralFlow_of_regularOperator (V := S₁) (T := E)
    (D := fun c => (E c).toPMap ⊤) zero_le_one LinearMap.id Function.injective_id
    (fun t _ μ => (Submodule.map_id _).symm) (fun t ht => (hE t ht).toRegularOperator)
    fun t ht ε hε => by
      filter_upwards [hEc t ht ε hε] with s hs v
      exact (hs v).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hε.le)
  have hnm : IsSpectralFlow (fun t => directSum ((L (p t)).toPMap ⊤) (-(E (p t)).toPMap ⊤)) 0 1
      (n + -m) := by
    have h1 : IsSpectralFlow (fun t => -(E t).toPMap ⊤) 0 1 (-m) := by
      have := hm.neg_family
      rwa [hinj 0 (by simp), hinj 1 (by simp), Nat.cast_zero, add_zero, sub_zero] at this
    refine IsSpectralFlow.congr_family (fun t ht => ?_) (hn.directSum h1)
    rw [hpe t ht]
  have h0 : n + -m = 0 := by
    refine IsSpectralFlow.eq_zero_of_bounded_homotopy (A := A) (fun q => ?_) (fun q ε hε => ?_)
      (fun t => ?_) (fun s t ht => ?_) (fun t => ?_) ?_
    · exact isSymmetric_coupled (hL _ (hpI _)).isSymmetric (hE _ (hpI _)).isSymmetric hP _
    · have hp2 := (hpc q.2).comp (continuous_snd.tendsto q)
      have h2 : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, |(q'.1 - q.1) * k| < ε / 4 := by
        refine (Continuous.tendsto' ?_ q 0 ?_).eventually (eventually_lt_nhds (by positivity))
        · fun_prop
        · simp
      filter_upwards [hp2.eventually (hLc _ (hpI q.2) (ε / 4) (by positivity)),
        hp2.eventually (hEc _ (hpI q.2) (ε / 4) (by positivity)), h2] with q' h3 h4 h5 u
      refine (norm_coupled_sub_le hP h3 h4 ?_ u).trans_eq (by ring)
      rw [← sub_mul]
      exact h5.le
    · rw [hA0]
      exact solvableOperator_coupled (hL _ (hpI t)) (hE _ (hpI t)) hP
    · obtain ⟨β, δ, hδ, hβ, h⟩ := hends t ht
      have hpt := hpe t (by rcases ht with rfl | rfl <;> simp)
      refine exists_norm_le_coupled (β := |β|) (D := δ) (hL _ (hpI t)).isSymmetric
        (hE _ (hpI t)).isSymmetric hP hg (hgap _ (hpI t)) (abs_nonneg β) (fun b => ?_) hδ
        (by rw [sq_abs]; nlinarith [sq_nonneg β]) (fun b => ?_) fun b => ?_
      · rw [hpt]
        exact (h b).2.1.trans (mul_le_mul_of_nonneg_right (le_abs_self β) (norm_nonneg b))
      · rw [hpt]
        exact (h b).2.2
      · rw [hpt, ← mul_pow]
        exact (pow_le_pow_left₀ (by positivity) (h b).1 2).trans
          (le_add_of_nonneg_right (by positivity))
    · refine exists_norm_le_coupled (hL _ (hpI t)).isSymmetric (hE _ (hpI t)).isSymmetric hP hg
        (hgap _ (hpI t)) hK0 (hK _ (hpI t)) hk hk1 (fun b => ?_) fun b => ?_
      · have h := (norm_adjoint_le hP _).trans (hK _ (hpI t) b)
        rw [map_sub, apply_isometry hP] at h
        exact h.trans (mul_le_mul_of_nonneg_right hk2 (norm_nonneg b))
      · rw [one_mul]
        exact le_add_of_nonneg_left (sq_nonneg _)
    · refine hnm.of_eigenspace_eq_map (WithLp.linearEquiv 2 ℝ (S × S₁)).symm fun t μ => ?_
      rw [hA0, eigenspace_coupled]
  rwa [show n = m by linarith]

end SpectralFlow
