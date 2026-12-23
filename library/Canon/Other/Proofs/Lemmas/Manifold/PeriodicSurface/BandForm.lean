import Canon.Other.Proofs.Lemmas.Analysis.UnitaryArc
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.AngleBand
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.FlatForm

/-!
# Forms carried by separated bands

For arcs in `SU(n)` and closed real one-forms of the plane carried by separated vertical bands,
the sum of the forms times the generators is flat, and on the half-plane where they are steps the
ordered product of the arcs is its gauge.

## Main results

* `Canon.exists_orderedArcs`, `Canon.exists_bandSum`
-/

noncomputable section

open Matrix Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ}

theorem conjTranspose_arcGenerator (U : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℝ) :
    (arcGenerator U θ)ᴴ = -arcGenerator U θ := by
  have h : (diagonal fun j ↦ (θ j : ℂ) * Complex.I)ᴴ = -diagonal fun j ↦ (θ j : ℂ) * Complex.I := by
    rw [diagonal_conjTranspose, diagonal_neg]
    congr 1
    funext j
    simp
  rw [arcGenerator, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h,
    neg_mul, mul_neg, mul_assoc]

/-- The derivative of an arc run with a changing parameter. -/
theorem hasDerivAt_unitaryArc_comp {U : Matrix (Fin n) (Fin n) ℂ} {θ : Fin n → ℝ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) {φ : ℝ → ℝ} {φ' x : ℝ} (hφ : HasDerivAt φ φ' x)
    (a b : Fin n) : HasDerivAt (fun y ↦ unitaryArc U θ (φ y) a b)
      ((unitaryArc U θ (φ x) * (φ' • arcGenerator U θ)) a b) x := by
  have h := (hasDerivAt_unitaryArc (θ := θ) hU (φ x) a b).scomp x hφ
  simpa [Function.comp_def, mul_smul_comm] using h

/-- The ordered product of arcs whose parameters move in order, an earlier one no longer moving
once a later one has left zero, and its logarithmic derivative. -/
theorem exists_orderedArcs : ∀ {m : ℕ} (U : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (θ : Fin m → Fin n → ℝ) (φ : Fin m → ℝ → ℝ), (∀ l, U l ∈ unitaryGroup (Fin n) ℂ) →
    (∀ l, ∑ j, θ l j = 0) → (∀ l, ContDiff ℝ ∞ (φ l)) →
    (∀ x l k, l < k → φ k x = 0 ∨ deriv (φ l) x = 0) →
    ∃ F : ℝ → Matrix (Fin n) (Fin n) ℂ, (∀ x, F x ∈ specialUnitaryGroup (Fin n) ℂ) ∧
      (∀ a b, ContDiff ℝ ∞ fun x ↦ F x a b) ∧
      (∀ x a b, HasDerivAt (fun y ↦ F y a b)
        ((F x * ∑ l, deriv (φ l) x • arcGenerator (U l) (θ l)) a b) x) ∧
      (∀ x, (∀ l, φ l x = 0) → F x = 1) ∧
      ∀ x, (∀ l, φ l x = 1) → F x = (List.ofFn fun l ↦ unitaryArc (U l) (θ l) 1).prod := by
  intro m
  induction m with
  | zero =>
    exact fun _ _ _ _ _ _ _ ↦ ⟨fun _ ↦ 1, fun _ ↦ one_mem _, fun _ _ ↦ contDiff_const,
      fun x a b ↦ by simpa using hasDerivAt_const x ((1 : Matrix (Fin n) (Fin n) ℂ) a b),
      fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  | succ m ih =>
    intro U θ φ hU hθ hφ hsep
    obtain ⟨F, hm, hs, hd, h0, h1⟩ := ih (fun l ↦ U l.castSucc) (fun l ↦ θ l.castSucc)
      (fun l ↦ φ l.castSucc) (fun l ↦ hU _) (fun l ↦ hθ _) (fun l ↦ hφ _)
      (fun x l k hlk ↦ hsep x _ _ (Fin.castSucc_lt_castSucc_iff.2 hlk))
    set R := fun x ↦ unitaryArc (U (Fin.last m)) (θ (Fin.last m)) (φ (Fin.last m) x)
    refine ⟨fun x ↦ F x * R x, fun x ↦ mul_mem (hm x) (unitaryArc_mem (hU _) (hθ _) _),
      fun a b ↦ ?_, fun x a b ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [Matrix.mul_apply]
      exact ContDiff.sum fun c _ ↦ (hs a c).mul ((contDiff_unitaryArc c b).comp (hφ _))
    · set S := ∑ l : Fin m, deriv (φ l.castSucc) x • arcGenerator (U l.castSucc) (θ l.castSucc)
      set Y := deriv (φ (Fin.last m)) x • arcGenerator (U (Fin.last m)) (θ (Fin.last m))
      have hcomm : R x * S = S * R x := by
        by_cases h : φ (Fin.last m) x = 0
        · simp [R, h, unitaryArc_zero (hU _)]
        · have : S = 0 := Finset.sum_eq_zero fun l _ ↦ by
            rw [(hsep x l.castSucc (Fin.last m) (Fin.castSucc_lt_last l)).resolve_left h, zero_smul]
          simp [this]
      have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun c _ ↦
        HasDerivAt.fun_mul (hd x a c) (hasDerivAt_unitaryArc_comp (θ := θ (Fin.last m))
          (hU (Fin.last m)) (((hφ (Fin.last m)).differentiable (by simp)) x).hasDerivAt c b)
      have e : F x * R x * ∑ l, deriv (φ l) x • arcGenerator (U l) (θ l) =
          F x * S * R x + F x * (R x * Y) := by
        rw [Fin.sum_univ_castSucc, mul_add, mul_assoc, hcomm, ← mul_assoc, mul_assoc (F x) (R x)]
      rw [e]
      simp only [Matrix.add_apply]
      rw [Matrix.mul_apply (M := F x * S), Matrix.mul_apply (M := F x) (N := R x * Y),
        ← Finset.sum_add_distrib]
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)
    · simp [R, h0 x fun l ↦ hx _, hx (Fin.last m), unitaryArc_zero (hU _)]
    · rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        ← h1 x fun l ↦ hx _]
      simp [R, hx (Fin.last m)]

/-- Closed forms in separated bands times generators of arcs add up to a flat form. -/
theorem exists_bandSum {ι : Type*} [Fintype ι] (U : ι → Matrix (Fin n) (Fin n) ℂ)
    (θ : ι → Fin n → ℝ) (hU : ∀ l, U l ∈ unitaryGroup (Fin n) ℂ) (hθ : ∀ l, ∑ j, θ l j = 0)
    (ν : ι → ℂ → ℂ →L[ℝ] ℝ) (c : ι → ℝ) (hc : ∀ k l, k ≠ l → 5 ≤ |c k - c l|)
    (hν : ∀ l (z : ℂ), 2 ≤ |z.re - c l| → ν l z = 0) (S : Set ℂ)
    (hp : ∀ l, ∀ z ∈ S, |z.re - c l| < 5 / 2 → ∃ (W : Set ℂ) (Φ : ℂ → ℝ), IsOpen W ∧ z ∈ W ∧
      ContDiffOn ℝ ∞ Φ W ∧ ∀ y ∈ W, fderiv ℝ Φ y = ν l y) :
    ∃ A : MatrixOneForm 𝓘(ℝ, ℂ) ℂ n,
      (∀ z w : ℂ, A z w = ∑ l, ν l z w • arcGenerator (U l) (θ l)) ∧ IsFlatFormOn A S := by
  refine ⟨fun z ↦ (∑ l, (ν l z).toLinearMap.smulRight (arcGenerator (U l) (θ l)) :
    ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ), fun z w ↦ ?_, fun z hz ↦ ?_⟩
  · show (∑ l, (ν l z).toLinearMap.smulRight (arcGenerator (U l) (θ l)) :
      ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) w = _
    simp
  by_cases hnear : ∃ l, |z.re - c l| < 5 / 2
  · obtain ⟨l, hl⟩ := hnear
    obtain ⟨W, Φ, hW, hzW, hΦ, hd⟩ := hp l z hz hl
    have hopen : IsOpen (W ∩ {y : ℂ | |y.re - c l| < 5 / 2}) := hW.inter
      (isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const)
    refine ⟨_, fun y ↦ unitaryArc (U l) (θ l) (Φ y), ⟨hopen, fun y _ ↦ ?_, fun a b ↦ ?_,
      fun y hy v a b ↦ ?_⟩, ⟨hzW, hl⟩, fun y _ ↦ unitaryArc_mem (hU _) (hθ _) _⟩
    · exact IsUnit.of_mul_eq_one _
        (mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (unitaryArc_mem (hU _) (hθ _) _)).1)
    · exact ((contDiff_unitaryArc a b).comp_contDiffOn (hΦ.mono inter_subset_left)).contMDiffOn
    · have hsum : ∑ k, (ν k y).toLinearMap.smulRight (arcGenerator (U k) (θ k)) =
          (ν l y).toLinearMap.smulRight (arcGenerator (U l) (θ l)) :=
        Finset.sum_eq_single l (fun k _ hk ↦ by
          rw [hν k y (by
            have h1 := hc k l hk
            have h2 : |y.re - c l| < 5 / 2 := hy.2
            have h3 := abs_sub_le (c k) y.re (c l)
            rw [abs_sub_comm (c k) y.re] at h3
            linarith)]
          ext
          simp) (by simp)
      have hD := ((hasDerivAt_unitaryArc (θ := θ l) (hU l) (Φ y) a b).hasFDerivAt.comp y
        (((hΦ.contDiffAt (hW.mem_nhds hy.1)).differentiableAt (by simp)).hasFDerivAt)).fderiv
      show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) _ y v = _
      rw [mfderiv_eq_fderiv]
      beta_reduce
      rw [hsum]
      refine (congrArg (fun L ↦ L v) hD :).trans ?_
      rw [hd y hy.1]
      show ν l y v • (unitaryArc (U l) (θ l) (Φ y) * arcGenerator (U l) (θ l)) a b =
        (unitaryArc (U l) (θ l) (Φ y) * (ν l y v • arcGenerator (U l) (θ l))) a b
      rw [mul_smul_comm]
      rfl
  · push Not at hnear
    refine isFlatFormOn_of_eventually_eq_zero (B := {z}) (fun x hx ↦ ?_) z rfl
    rw [mem_singleton_iff] at hx
    subst hx
    have hev : ∀ᶠ y in 𝓝 x, ∀ l, 2 ≤ |y.re - c l| := eventually_all.2 fun l ↦
      eventually_of_mem ((isOpen_lt continuous_const
        ((Complex.continuous_re.sub continuous_const).abs)).mem_nhds
          (show (2 : ℝ) < |x.re - c l| by linarith [hnear l])) fun y hy ↦ le_of_lt hy
    filter_upwards [hev] with y hy
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [hν l y (hy l)]
    ext
    simp
    rfl

end Canon

end
