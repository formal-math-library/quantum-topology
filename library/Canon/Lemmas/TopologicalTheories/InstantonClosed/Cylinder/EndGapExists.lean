/-
Ends with a gap of weights: diagonal, rotated, with a term moved.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndGap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedFredholm

/-!
# Existence of gaps of weights

An operator with an eigenbasis gives an end with the gap `μ` around every number `m` from which
all its eigenvalues have at least the distance `μ`.  In particular there is a gap on each side of
zero also when zero is an eigenvalue.  Gaps pass to rotated ends and to ends with a symmetric term
of order zero moved.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isEndGap_diagonal`: the diagonal end.
* `FarTopology.InstantonClosed.Cylinder.isEndGap_of_eigenbasis`: an end with an eigenbasis.
* `FarTopology.InstantonClosed.Cylinder.exists_gap_beside_zero`: intervals beside zero.
* `FarTopology.InstantonClosed.Cylinder.IsEndGap.rotate`: the rotated end.
* `FarTopology.InstantonClosed.Cylinder.IsEndGap.absorb`: a symmetric term moved.
-/

open Set Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {ι S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- Eigenvalues that leave bounded sets leave a gap around `γ` and one around `-γ`, both with
the end zero, for some positive `γ`. -/
theorem exists_gap_beside_zero {lam : ι → ℝ} (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) :
    ∃ γ > 0, ∀ k, γ ≤ |lam k - γ| ∧ γ ≤ |lam k + γ| := by
  classical
  obtain ⟨F, hF⟩ := hfin 1
  set T := insert (1 : ℝ) ((F.filter fun k => lam k ≠ 0).image fun k => |lam k|) with hT
  have hne : T.Nonempty := Finset.insert_nonempty _ _
  have hpos : 0 < T.min' hne := by
    refine (Finset.lt_min'_iff _ hne).2 fun x hx => ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact one_pos
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      exact abs_pos.2 (Finset.mem_filter.1 hk).2
  refine ⟨T.min' hne / 2, half_pos hpos, fun k => ?_⟩
  rcases eq_or_ne (lam k) 0 with h0 | h0
  · simp [h0, abs_of_pos (half_pos hpos)]
  have hle : T.min' hne ≤ |lam k| := by
    by_cases hk : k ∈ F
    · exact T.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨k, Finset.mem_filter.2 ⟨hk, h0⟩, rfl⟩))
    · exact (T.min'_le 1 (Finset.mem_insert_self _ _)).trans (hF k hk)
  rcases le_abs.1 hle with h | h
  · exact ⟨le_abs.2 (.inl (by linarith)), le_abs.2 (.inl (by linarith))⟩
  · exact ⟨le_abs.2 (.inr (by linarith)), le_abs.2 (.inr (by linarith))⟩

/-- **The diagonal end.**  Eigenvalues at least `μ` away from `m` give the gap `μ` around `m`. -/
theorem isEndGap_diagonal [CompleteSpace H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}
    {i A : S →ₗ[ℝ] H} {e : ι → S} (hie : ∀ k, i (e k) = b k) (hAe : ∀ k, A (e k) = lam k • b k)
    (hsymm : ∀ φ ψ, ⟪A φ, i ψ⟫ = ⟪i φ, A ψ⟫) (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)
    {μ : ℝ} (hμ : 0 < μ) (m : ℝ) (hgap : ∀ k, μ ≤ |lam k - m|) :
    IsEndGap i A (0 - m • ContinuousLinearMap.id ℝ H) μ := by
  refine ⟨hμ, fun τ hτ => ?_, fun τ σ hτ hσ g h v w hv hw hgh t => ?_⟩
  · obtain ⟨G, hG⟩ := exists_isEndOperator_shift (i := i) (A := A) (b := b) (lam := lam)
      (B₁ := 0) hie (fun k => by simp [hAe]) hsymm (fun x y => by simp) hfin (c := m - τ)
      fun k hk => absurd (hgap k) (by simpa [hk] using hτ)
    refine ⟨G, ?_⟩
    rwa [sub_smul, ← sub_add] at hG
  set c := τ - σ with hc
  have hd : ∀ x, HasDerivAt (fun s => c * s) c x := fun x => by
    simpa using (hasDerivAt_id x).const_mul c
  have hv' := (hv.expSmul hd).change fun _ => 0 - m • ContinuousLinearMap.id ℝ H +
    σ • ContinuousLinearMap.id ℝ H
  have hdiff : IsWeak i A (fun _ => 0 - m • ContinuousLinearMap.id ℝ H +
      σ • ContinuousLinearMap.id ℝ H) 0 (fun s => w s - exp (c * s) • v s) := by
    convert hw.sub hv' using 1
    · funext s
      simp [hgh, hc, sub_smul]
      abel
    · rfl
  set B₁ : H →L[ℝ] H := 0 - m • ContinuousLinearMap.id ℝ H + σ • ContinuousLinearMap.id ℝ H with hB₁
  have habs := (isWeak_absorb (i := i) (A := A) (B₁ := B₁) fun x y => by
    simp [hB₁, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]).1 hdiff
  simp only [sub_self] at habs
  have hsol := IsWeak.isSolution (b := b) (lam := fun k => lam k - m + σ) hie
    (A := A + B₁.toLinearMap ∘ₗ i)
    (fun k => by simp [hB₁, hAe, hie, add_smul, sub_smul]; abel) habs
  have hgap' : ∀ k, m + μ ≤ lam k ∨ lam k ≤ m - μ := fun k =>
    (le_abs.1 (hgap k)).imp (fun h => by linarith) fun h => by linarith
  have h0 := hsol.eq_zero (η := 0) (ε := -c) (C := ‖w‖ + ‖v‖) (fun k => ?_) fun s => ?_
  · exact sub_eq_zero.1 (congrFun h0 t)
  · have h1 := abs_lt.1 hτ
    have h2 := abs_lt.1 hσ
    rcases hgap' k with h | h
    · exact .inr (max_lt (by linarith) (by linarith))
    · exact .inl (lt_min (by linarith) (by linarith))
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_of_nonneg (exp_pos _).le]
    have h1 := w.norm_coe_le_norm s
    have h2 := mul_le_mul_of_nonneg_left (v.norm_coe_le_norm s) (exp_pos (c * s)).le
    simp only [neg_zero, zero_mul, exp_zero, neg_neg]
    nlinarith [norm_nonneg w, norm_nonneg v, exp_pos (c * s)]

variable {i A : S →ₗ[ℝ] H} {B₀ : H →L[ℝ] H} {μ : ℝ}

/-- **The rotated end** has the same gap. -/
theorem IsEndGap.rotate (h : IsEndGap i A B₀ μ) {I : H →L[ℝ] H} {J : S →ₗ[ℝ] S}
    (hI : ∀ x, I (I x) = -x) (hskew : ∀ x y, ⟪I x, y⟫ = -⟪x, I y⟫)
    (hiJ : ∀ φ, i (J φ) = I (i φ)) (hAJ : ∀ φ, A (J φ) = I (A φ))
    (hB : ∀ x, B₀ (I x) = I (B₀ x)) (c : ℝ) : IsEndGap i A (B₀ + c • I) μ := by
  refine ⟨h.pos, fun τ hτ => ?_, fun τ σ hτ hσ g k v w hv hw hgk t => ?_⟩
  · obtain ⟨G, hG⟩ := h.exists_end τ hτ
    obtain ⟨G', hG'⟩ := hG.exists_rotate hI hskew hiJ hAJ (fun x => by simp [hB]) c
    exact ⟨G', by rwa [add_right_comm] at hG'⟩
  · set R := mulOp (rotation I (-c))
    have key : ∀ (ρ : ℝ) (f u : ℝ →ᵇ H),
        IsWeak i A (fun _ => B₀ + c • I + ρ • ContinuousLinearMap.id ℝ H) f u →
        IsWeak i A (fun _ => B₀ + ρ • ContinuousLinearMap.id ℝ H) (R f) (R u) := fun ρ f u hu => by
      have h' := hu.rotate hI hskew hiJ hAJ (fun x => by simp [hB, hI]) (-c)
      rwa [show B₀ + c • I + ρ • ContinuousLinearMap.id ℝ H + (-c) • I =
        B₀ + ρ • ContinuousLinearMap.id ℝ H by module] at h'
    have h' := h.eq_exp_smul τ σ hτ hσ (R g) (R k) (R v) (R w) (key τ g v hv) (key σ k w hw)
      (fun s => by simp [R, hgk]) t
    have h'' := congrArg (rotation I c t) h'
    simpa [R, rotation_neg_apply hI] using h''

/-- An end after a symmetric term of order zero is moved has the same gap. -/
theorem IsEndGap.absorb {B₁ : H →L[ℝ] H} (hB₁ : ∀ x y, ⟪B₁ x, y⟫ = ⟪x, B₁ y⟫)
    (h : IsEndGap i (A + B₁.toLinearMap ∘ₗ i) (B₀ - B₁) μ) : IsEndGap i A B₀ μ := by
  refine ⟨h.pos, fun τ hτ => ?_, fun τ σ hτ hσ g k v w hv hw hgk => ?_⟩
  · obtain ⟨G, hG⟩ := h.exists_end τ hτ
    exact ⟨G, IsEndOperator.absorb hB₁ (by rwa [sub_add_eq_add_sub] at hG)⟩
  · refine h.eq_exp_smul τ σ hτ hσ g k v w ?_ ?_ hgk <;> simp only [sub_add_eq_add_sub]
    exacts [(isWeak_absorb hB₁).1 hv, (isWeak_absorb hB₁).1 hw]

/-- **An end with an eigenbasis.**  If the eigenvalues of `A + B₁` have at least the distance `μ`
from `m`, the end with the constant `B₁ - m` has the gap `μ`. -/
theorem isEndGap_of_eigenbasis [CompleteSpace H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}
    {e : ι → S} {B₁ : H →L[ℝ] H} (hie : ∀ k, i (e k) = b k)
    (hAe : ∀ k, A (e k) + B₁ (b k) = lam k • b k)
    (hsymm : ∀ φ ψ, ⟪A φ, i ψ⟫ = ⟪i φ, A ψ⟫) (hB₁ : ∀ x y, ⟪B₁ x, y⟫ = ⟪x, B₁ y⟫)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) (hμ : 0 < μ) (m : ℝ)
    (hgap : ∀ k, μ ≤ |lam k - m|) :
    IsEndGap i A (B₁ - m • ContinuousLinearMap.id ℝ H) μ := by
  refine IsEndGap.absorb hB₁ ?_
  rw [show B₁ - m • ContinuousLinearMap.id ℝ H - B₁ = 0 - m • ContinuousLinearMap.id ℝ H by abel]
  exact isEndGap_diagonal hie (fun k => by simp [hie, hAe])
    (fun φ ψ => by simp [inner_add_left, inner_add_right, hsymm, hB₁]) hfin hμ m hgap

end FarTopology.InstantonClosed.Cylinder
