import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.Crossing

/-!
# Constants and invertible values of solutions

Solutions of the KZ form stay solutions when multiplied by a constant on the right, are invertible
everywhere if invertible at one configuration, and so are invertible if they collapse to
invertible limits.
-/

noncomputable section

open Set Filter Topology

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (merge merge_of_ne)

variable {n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

omit [NormedAlgebra ℂ 𝔸] in
/-- An element commuting with a family commutes with every merged family. -/
theorem commute_merge {m : ℕ} (f : Fin n → Fin m) {T : Fin n → Fin n → 𝔸} {x : 𝔸}
    (hx : ∀ a b, Commute x (T a b)) (a b : Fin m) : Commute x (merge f T a b) := by
  rcases eq_or_ne a b with rfl | hab
  · simp [merge]
  rw [merge_of_ne _ _ hab]
  exact Commute.sum_right _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ => hx k l

/-- A solution times a constant on the right is a solution. -/
theorem isJointSolutionOn_mul_const {T : Fin n → Fin n → 𝔸} {G : (Fin n → ℝ) → 𝔸}
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs n)) (c : 𝔸) :
    IsJointSolutionOn (configForm T) (fun x => G x * c) (orderedConfigs n) :=
  fun x hx => ((hG x hx).mul_const' c).congr_fderiv (by ext v; simp [mul_assoc])

variable [CompleteSpace 𝔸] {J : Submodule ℂ 𝔸} {N : ℕ}

/-- A solution invertible at one configuration is invertible at all. -/
theorem isUnit_of_isUnit_at {T : Fin n → Fin n → 𝔸} {G : (Fin n → ℝ) → 𝔸}
    (hN : J ^ N = ⊥) (hJ : ∀ a b, T a b ∈ J)
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs n)) {x₀ x : Fin n → ℝ}
    (hx₀ : x₀ ∈ orderedConfigs n) (hx : x ∈ orderedConfigs n) (h : IsUnit (G x₀)) :
    IsUnit (G x) := by
  set γ : ℝ → Fin n → ℝ := fun s => x₀ + s • (x - x₀) with hγ
  have hopen : IsOpen (γ ⁻¹' orderedConfigs n) :=
    isOpen_orderedConfigs.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hconv : (γ ⁻¹' orderedConfigs n).OrdConnected := by
    have : γ = AffineMap.lineMap x₀ x := by
      funext s; simp [γ, AffineMap.lineMap_apply_module']; abel
    rw [this]
    exact (convex_orderedConfigs.affine_preimage _).ordConnected
  obtain ⟨δ₀, hδ₀, hb₀⟩ := Metric.isOpen_iff.1 hopen 0 (by simpa [γ] using hx₀)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.1 hopen 1 (by simpa [γ] using hx)
  have hsub : Ioo (-(δ₀ / 2)) (1 + δ₁ / 2) ⊆ γ ⁻¹' orderedConfigs n :=
    Ioo_subset_Icc_self.trans (hconv.out (hb₀ (by simp [abs_of_pos hδ₀, hδ₀]))
      (hb₁ (by simp [abs_of_pos hδ₁, hδ₁])))
  have hs : IsSolutionOn (fun s => configForm T (γ s) (x - x₀)) (fun s => G (γ s))
      (Ioo (-(δ₀ / 2)) (1 + δ₁ / 2)) := fun s hs => by
    refine ((hG _ (hsub hs)).comp_hasDerivAt s
      (((hasDerivAt_id' s).smul_const (x - x₀)).const_add x₀)).congr_deriv ?_
    simp [γ, sub_mul]
  have hc : ContinuousOn (fun s => configForm T (γ s) (x - x₀))
      (Ioo (-(δ₀ / 2)) (1 + δ₁ / 2)) := by
    simp only [configForm_apply, dlogSub]
    refine ContinuousOn.const_smul (continuousOn_finsetSum _ fun a _ =>
      continuousOn_finsetSum _ fun b _ => ?_) ((2 : ℝ)⁻¹)
    rcases eq_or_ne a b with rfl | hab
    · simpa using continuousOn_const
    refine (ContinuousOn.div (g := fun s => γ s a - γ s b) continuousOn_const ?_
      fun s hs => sub_ne_zero.2 ((hsub hs : γ s ∈ orderedConfigs n).injective.ne hab)).smul
        continuousOn_const
    have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    exact (((continuous_apply a).comp hγc).sub ((continuous_apply b).comp hγc)).continuousOn
  have := hs.isUnit hN hc (fun s _ => configForm_mem hJ _ _)
    (t₀ := 0) ⟨by linarith, by linarith⟩ (by simpa [γ] using h)
    (t := 1) ⟨by linarith, by linarith⟩
  simpa [γ] using this

/-- A solution collapsing to an invertible limit is invertible. -/
theorem IsCollapse.isUnit {i : Fin n} {T : Fin (n + 1) → Fin (n + 1) → 𝔸}
    {G : (Fin (n + 1) → ℝ) → 𝔸} {G' : (Fin n → ℝ) → 𝔸} (hN : IsNilpotentSpace J N)
    (hT : IsInfinitesimalBraidFamily T) (hJ : ∀ a b, T a b ∈ J)
    (hG : IsJointSolutionOn (configForm T) G (orderedConfigs (n + 1))) (h : IsCollapse i T G G')
    (hu : IsUnit (G' (halfTurnCentre i))) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ orderedConfigs (n + 1)) : IsUnit (G x) := by
  have hmem : ∀ w ∈ Ico (0 : ℝ) (3 / 2),
      splitPair i (halfTurnCentre i) w ∈ clusterDomain i.predAbove :=
    fun w hw => splitPair_halfTurnCentre_mem i hw
  have hord : ∀ w ∈ Ioo (0 : ℝ) (3 / 2),
      splitPair i (halfTurnCentre i) w ∈ orderedConfigs (n + 1) :=
    fun w hw => splitPair_mem_orderedConfigs i (hmem w (Ioo_subset_Ico_self hw)) hw.1
  obtain ⟨g, hg⟩ := exists_isTangentialSolution hN (by norm_num : (0 : ℝ) < 3 / 2)
    (C := pairChord i T) (hJ _ _) (continuousOn_pairRegular (T := T) i _ hmem)
    fun w _ => pairRegular_mem i hJ _ w
  have h1 : (1 : ℝ) ∈ Ioo (0 : ℝ) (3 / 2) := by norm_num
  refine isUnit_of_isUnit_at hN.pow_eq_bot hJ hG (hord 1 h1) hx ?_
  rw [h.eq_mul_of_isTangentialSolution i hN hT hJ hG (halfTurnCentre_mem i) hord hg h1]
  exact (hg.isUnit hN (hJ _ _) (continuousOn_pairRegular i _ hmem)
    (fun w _ => pairRegular_mem i hJ _ w) h1).mul hu

end Canon.NilpotentODE
