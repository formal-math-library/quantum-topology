import Canon.Lemmas.Published5.SchwartzAction.Carries
import Canon.Lemmas.Published5.SchwartzAction.FlipTorus
import Canon.Lemmas.Published5.SchwartzAction.Weights
import Canon.Lemmas.QuantumTeichmuller.Dilog.Identities

/-!
# The quantum dilogarithm of a generator and Laurent polynomials of one weight

Let all monomials of two Laurent polynomials have the same commutator with a generator, and let the
two differ by the ratio of quantum dilogarithms that belongs to this commutator.  Then the quantum
dilogarithm of the generator carries the second to the first, and its inverse carries the first to
the second.

## Main definitions

* `Published5.SchwartzAction.IsDilogPair`: the relation of the two Laurent polynomials.

## Main results

* `Published5.SchwartzAction.IsDilogPair.carries`,
  `Published5.SchwartzAction.IsDilogPair.carries_star`
-/

open Complex FurtherTheory FurtherTheory.WeylOrbit Skein Skein.QuantumTorus
open Skein.QuantumTorus.FractionField
open scoped BoundedContinuousFunction Real

noncomputable section

namespace Published5.SchwartzAction

section Pair

variable {R : Type*} [CommRing R] {t : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- All monomials of the Laurent polynomials `A` and `B` have the same weight `n = ω m b / D` for
the exponent `b`, and `B` is `A` times the ratio `Ψ (e b) / Ψ (q ^ (2 n) e b)` of quantum
dilogarithms of the parameter `q = t ^ D`. -/
def IsDilogPair (D : ℕ) (b : Λ) (A B : Skein.QuantumTorus R t ω) : Prop :=
  ∃ j : ℕ, ((∀ m ∈ ((basis t ω).repr A).support, ω m b = D * j) ∧
      B = dilogPoly (t ^ D) (e t ω b) j * A) ∨
    (∀ m ∈ ((basis t ω).repr B).support, ω m b = -(D * j)) ∧
      A = dilogPoly (t ^ D) ((((t ^ D) ^ (-2 * j : ℤ) : Rˣ) : R) • e t ω b) j * B

variable [IsDomain R] [UniqueSums Λ] {D : ℕ} {b b₁ b₂ : Λ} {w : Λ → ℤ × ℤ}

/-- Two Laurent polynomials of the same weight that differ by the ratio of quantum dilogarithms of
this weight. -/
theorem isDilogPair_of_eq (hb : b ≠ 0) {A C : Skein.QuantumTorus R t ω} {n : ℤ}
    (hA : ∀ m ∈ ((basis t ω).repr A).support, ω m b = D * n)
    (hC : ∀ m ∈ ((basis t ω).repr C).support, ω m b = D * n)
    (h : toFractionField t ω C =
      dilogRatio (t ^ D) (toFractionField t ω (e t ω b)) n * toFractionField t ω A) :
    IsDilogPair D b A C := by
  obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
  · refine ⟨j, .inl ⟨hA, toFractionField_injective ?_⟩⟩
    rw [h, dilogRatio_natCast, map_mul, map_dilogPoly]
  · refine ⟨j, .inr ⟨fun m hm => by rw [hC m hm]; ring, toFractionField_injective ?_⟩⟩
    rw [map_mul, map_dilogPoly, h, dilogRatio_neg_natCast, map_smul, neg_mul_comm,
      mul_inv_cancel_left₀ (dilogPoly_ne_zero (dilogFactor_smul_ne_zero
        (scaled_dilogFactor_toFractionField_e_ne_zero _ hb) _) _)]

/-- Let the Laurent polynomials `A` and `B` of one weight differ by a product of two ratios of
quantum dilogarithms.  Then they are joined by a Laurent polynomial, in one of the two orders. -/
theorem exists_isDilogPair (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (h₁₂ : ω b₁ b₂ = ω b₂ b₁)
    (hw₁ : ∀ m, ω m b₁ = D * (w m).1) (hw₂ : ∀ m, ω m b₂ = D * (w m).2)
    (hw : ∀ m, w (b₂ + m) = w m) {A B : Skein.QuantumTorus R t ω} {γ : ℤ × ℤ}
    (hA : weightPart t ω w γ A = A) (hB : weightPart t ω w γ B = B)
    (h : toFractionField t ω A = dilogRatio (t ^ D) (toFractionField t ω (e t ω b₁)) γ.1 *
      ((dilogRatio (t ^ D) (toFractionField t ω (e t ω b₂)) γ.2)⁻¹ * toFractionField t ω B)) :
    (∃ C, IsDilogPair D b₂ A C ∧ IsDilogPair D b₁ B C) ∨
      ∃ C, IsDilogPair D b₂ C B ∧ IsDilogPair D b₁ C A := by
  have hm : ∀ {C : Skein.QuantumTorus R t ω}, weightPart t ω w γ C = C →
      (∀ m ∈ ((basis t ω).repr C).support, ω m b₁ = D * γ.1) ∧
        ∀ m ∈ ((basis t ω).repr C).support, ω m b₂ = D * γ.2 := fun {C} hC => by
    have h2 : ∀ m ∈ ((basis t ω).repr C).support, w m = γ := fun m hm =>
      eq_of_mem_support_weightPart (by rwa [hC])
    exact ⟨fun m hm => by rw [hw₁, h2 m hm], fun m hm => by rw [hw₂, h2 m hm]⟩
  have hx₂ := scaled_dilogFactor_toFractionField_e_ne_zero (R := R) (t := t) (ω := ω) (t ^ D) hb₂
  have h0 := dilogRatio_ne_zero hx₂ γ.2
  have hcomm : Commute (dilogRatio (t ^ D) (toFractionField t ω (e t ω b₁)) γ.1)
      (dilogRatio (t ^ D) (toFractionField t ω (e (R := R) t ω b₂)) γ.2) := by
    refine DilogTwist.commute_ratio_ratio ?_ _ _
    rw [commute_iff_eq, ← map_mul, ← map_mul, e_mul_e, e_mul_e, h₁₂, add_comm]
  rcases le_or_gt γ.2 0 with h2 | h2
  · obtain ⟨l, hl⟩ := Int.exists_eq_neg_ofNat h2
    set C := dilogPoly (t ^ D) ((((t ^ D) ^ (2 * -(l : ℤ)) : Rˣ) : R) • e t ω b₂) l * B with hC
    have e1 : toFractionField t ω B =
        dilogRatio (t ^ D) (toFractionField t ω (e t ω b₂)) γ.2 * toFractionField t ω C := by
      rw [hl, dilogRatio_neg_natCast, hC, map_mul, map_dilogPoly, map_smul,
        inv_mul_cancel_left₀ (dilogPoly_ne_zero (dilogFactor_smul_ne_zero hx₂ _) _)]
    have e2 : weightPart t ω w γ C = C := by rw [hC, weightPart_dilogPoly_mul hw, hB]
    refine .inr ⟨C, isDilogPair_of_eq hb₂ (hm e2).2 (hm hB).2 e1,
      isDilogPair_of_eq hb₁ (hm e2).1 (hm hA).1 ?_⟩
    rw [h, e1, inv_mul_cancel_left₀ h0]
  · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le h2.le
    set C := dilogPoly (t ^ D) (e t ω b₂) l * A with hC
    have e1 : toFractionField t ω C =
        dilogRatio (t ^ D) (toFractionField t ω (e t ω b₂)) γ.2 * toFractionField t ω A := by
      rw [hl, dilogRatio_natCast, hC, map_mul, map_dilogPoly]
    have e2 : weightPart t ω w γ C = C := by
      have h3 := weightPart_dilogPoly_mul (R := R) (t := t) (ω := ω) (q := t ^ D) hw γ 1 l A
      rwa [one_smul, hA] at h3
    refine .inl ⟨C, isDilogPair_of_eq hb₂ (hm hA).2 (hm e2).2 e1,
      isDilogPair_of_eq hb₁ (hm hB).1 (hm e2).1 ?_⟩
    rw [e1, h, ← mul_assoc, ← hcomm.eq, mul_assoc, mul_inv_cancel_left₀ h0]

end Pair

section Commutator

variable {ι : Type*} [Fintype ι] {M : ι → ι → ℝ} {k : ι → ℝ} {r : ℝ} {v : ι → ℂ}

/-- The commutator of a generator with the exponentials in a tube. -/
theorem abs_im_commutatorForm_le (hv : v ∈ tube ι r) :
    |(commutatorForm M k v).im| ≤ r * ∑ f, |∑ e, k e * (M e f - M f e)| := by
  have h1 : commutatorForm M k v = ∑ f, v f * (∑ e, k e * (M e f - M f e) : ℝ) := by
    simp only [commutatorForm, complexForm]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_sub_distrib, ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    push_cast
    ring
  rw [h1, im_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  rw [im_mul_ofReal, abs_mul]
  exact mul_le_mul_of_nonneg_right (hv f).le (abs_nonneg _)

end Commutator

variable {R : Type*} [CommRing R] {t : Rˣ} {ι : Type*} [Fintype ι]
  {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {W : (ι → ℝ) → H →L[ℂ] H} {σ : ι → ι → ℤ} {b : ι → ℤ} {k : ι → ℝ} {ħ : ℝ}
  {D : ℕ} {A B : Skein.QuantumTorus R t ω}

/-- The quantum dilogarithm of a generator and its inverse for a small scale: on vectors whose orbit
extends to a large tube they carry Laurent polynomials to each other. -/
theorem exists_scale (hσ : ∀ e f, σ e f = -σ f e)
    (hω : ∀ a b, ω a b = ∑ e, ∑ f, σ e f * (a e * b f)) (hħ : 0 < ħ)
    (hW : ∀ u v, W u * W v = cexp ((-(π * ħ * ∑ e, ∑ f, u e * v f * σ e f) : ℝ) * I) • W (u + v))
    (hk : ∀ i, k i = b i) (hU : ∀ s : ℝ, UnitaryGroup fun τ : ℝ => W (s • τ • k)) (hD : 0 < D)
    (h : IsDilogPair D b A B) (r : ℝ) :
    ∃ r' s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∀ x F, IsTubeOrbit (fun v => W (s • v)) r' x F →
      (∃ G, IsTubeOrbit (fun v => W (s • v)) r
          ((hU s).calculus (fockGoncharovPhiLine (D * (s ^ 2 * ħ))) x) G ∧
        ∀ χ : R →+* ℂ, χ t = cexp (π * (s ^ 2 * ħ : ℝ) * I) → torusValue χ G A =
          (hU s).calculus (fockGoncharovPhiLine (D * (s ^ 2 * ħ))) (torusValue χ F B)) ∧
      ∃ G, IsTubeOrbit (fun v => W (s • v)) r
          ((hU s).calculus (star (fockGoncharovPhiLine (D * (s ^ 2 * ħ)))) x) G ∧
        ∀ χ : R →+* ℂ, χ t = cexp (π * (s ^ 2 * ħ : ℝ) * I) → torusValue χ F A =
          (hU s).calculus (fockGoncharovPhiLine (D * (s ^ 2 * ħ))) (torusValue χ G B) := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨N, hN⟩ := exists_forall_mem_support b A B
  obtain ⟨β, hβ, hkβ⟩ : ∃ β : ℝ, 0 < β ∧ ∀ i, |k i| ≤ β := by
    refine ⟨1 + ∑ i, |k i|, by positivity, fun i => ?_⟩
    have := Finset.single_le_sum (f := fun i => |k i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  set r₂ : ℝ := max r ((j + 1) * β + (N + 1)) with hr₂
  have hr₂0 : 0 < r₂ := lt_max_of_lt_right (by positivity)
  obtain ⟨N', hN'⟩ := exists_nat_gt (r₂ * ∑ f, |∑ e, k e * (σ e f - σ f e : ℝ)|)
  have hN'0 : (0 : ℝ) < N' := lt_of_le_of_lt (by positivity) hN'
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  refine ⟨r₂ + (N' + 1) * β, min 1 (1 / (4 * (D * ħ) * (N' + j))), by positivity,
    fun s hs hs₀ x F hF => ?_⟩
  have hs2 : 4 * (D * (s ^ 2 * ħ)) * (N' + j) ≤ 1 := by
    have h1 : s < 1 := hs₀.trans_le (min_le_left _ _)
    have h2 := (hs₀.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h2
    refine le_trans ?_ h2
    have h3 : s ^ 2 ≤ s := by nlinarith
    have h4 : (0 : ℝ) ≤ 4 * (D * ħ) * (N' + j) := by positivity
    nlinarith
  have hħs : 0 < s ^ 2 * ħ := by positivity
  have hDs : 0 < D * (s ^ 2 * ħ) := by positivity
  set M : ι → ι → ℝ := fun e f => π * (s ^ 2 * ħ) * σ e f with hM
  have hWs : ∀ u v : ι → ℝ, W (s • u) * W (s • v) =
      cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (s • (u + v)) := fun u v => by
    rw [hW, smul_add]
    congr 4
    simp only [hM, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, neg_inj]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have hMω : ∀ m n : ι → ℤ, complexForm M (fun i => m i) (fun i => n i) =
      π * (s ^ 2 * ħ : ℝ) * ω m n := fun m n => by
    rw [hω, complexForm]
    push_cast
    simp only [hM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by push_cast; ring
  have hω' : ∀ a b, ω b a = -ω a b := fun a b => by
    rw [hω, hω, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hσ]
    ring
  have hMc : ∀ v ∈ tube ι r₂, |(commutatorForm M k v).im| < 2 * π * (D * (s ^ 2 * ħ)) * N' :=
    fun v hv => by
    refine (abs_im_commutatorForm_le hv).trans_lt ?_
    have h1 : ∑ f, |∑ e, k e * (M e f - M f e)| =
        π * (s ^ 2 * ħ) * ∑ f, |∑ e, k e * (σ e f - σ f e : ℝ)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← abs_of_pos (by positivity : 0 < π * (s ^ 2 * ħ)), ← abs_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun e _ => by simp only [hM]; ring
    rw [h1]
    have h2 : 0 < π * (s ^ 2 * ħ) := by positivity
    calc r₂ * (π * (s ^ 2 * ħ) * ∑ f, |∑ e, k e * (σ e f - σ f e : ℝ)|)
        = π * (s ^ 2 * ħ) * (r₂ * ∑ f, |∑ e, k e * (σ e f - σ f e : ℝ)|) := by ring
      _ < π * (s ^ 2 * ħ) * N' := mul_lt_mul_of_pos_left hN' h2
      _ ≤ 2 * π * (D * (s ^ 2 * ħ)) * N' := by
          have : π * (s ^ 2 * ħ) * N' * 1 ≤ π * (s ^ 2 * ħ) * N' * (2 * D) := by
            gcongr
            linarith
          linarith
  have hr : (j + 1) * β + (N + 1) ≤ r₂ := le_max_right _ _
  have hr' : (N : ℝ) + 1 ≤ r₂ := by linarith [(by positivity : 0 ≤ (j + 1) * β)]
  have hN4 : 4 * (D * (s ^ 2 * ħ)) * N' ≤ 1 := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hj2 : 2 * j * (D * (s ^ 2 * ħ)) ≤ 1 := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  -- the action of the two Laurent polynomials
  have key : ∀ {χ : R →+* ℂ}, χ t = cexp (π * (s ^ 2 * ħ : ℝ) * I) → ∀ {x y F G},
      IsTubeOrbit (fun v => W (s • v)) r₂ x F → IsTubeOrbit (fun v => W (s • v)) r₂ y G →
      (∀ v ∈ tube ι r₂, (hU s).IsValue
        (fun t => fockGoncharovPhi (D * (s ^ 2 * ħ)) (t + commutatorForm M k v)) (F v) (G v)) →
      torusValue χ G A =
        (hU s).calculus (fockGoncharovPhiLine (D * (s ^ 2 * ħ))) (torusValue χ F B) := by
    intro χ hχ x y F G hF hG hFG
    have hsum : ∀ A : Skein.QuantumTorus R t ω, A = ∑ m ∈ ((basis t ω).repr A).support,
        (basis t ω).repr A m • e t ω m := fun A => by
      conv_lhs => rw [← (basis t ω).linearCombination_repr A, Finsupp.linearCombination_apply]
      simp only [basis_apply]
      rfl
    have hm1 := fun m hm => (hN m hm).1
    obtain ⟨hA, rfl⟩ | ⟨hB, rfl⟩ := hj
    · conv_lhs => rw [hsum A]
      conv_rhs => rw [hsum A]
      rw [Finset.mul_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := hm1 m (Finset.mem_union_left _ hm)
      rw [torusValue_smul, mul_smul_comm, torusValue_smul, map_smul, torusValue_eq_of_nonneg hD hħs
        hχ hω' hMω hWs (hU s) hk hβ hkβ (by positivity) hj2 (hF.mono hr) hm' (hA m hm)
        (hFG _ (tube_mono hr' hm'))]
    · conv_lhs => rw [hsum B]
      conv_rhs => rw [hsum B]
      rw [Finset.mul_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := hm1 m (Finset.mem_union_right _ hm)
      rw [torusValue_smul, mul_smul_comm, torusValue_smul, map_smul, torusValue_eq_of_nonpos hD hħs
        hχ hω' hMω hWs (hU s) hk hβ hkβ (by positivity) hj2 (hG.mono hr) hm' (hB m hm)
        (hFG _ (tube_mono hr' hm'))]
  have hF₂ := hF.mono (show r₂ ≤ r₂ + (N' + 1) * β from le_add_of_nonneg_right (by positivity))
  obtain ⟨G, hG, hGv⟩ := hF.dilogarithm hDs hWs (hU s) hβ hkβ hr₂0 hN4 hMc
  obtain ⟨G', hG', hGv'⟩ := hF.dilogarithm_star hDs hWs (hU s) hβ hkβ hr₂0 hN4 hMc
  exact ⟨⟨G, hG.mono (le_max_left _ _), fun χ hχ => key hχ hF₂ hG hGv⟩,
    ⟨G', hG'.mono (le_max_left _ _), fun χ hχ => key hχ hG' hF₂ hGv'⟩⟩

/-- The quantum dilogarithm of a generator carries Laurent polynomials that differ by a ratio of
quantum dilogarithms. -/
theorem IsDilogPair.carries (h : IsDilogPair D b A B) (hσ : ∀ e f, σ e f = -σ f e)
    (hω : ∀ a b, ω a b = ∑ e, ∑ f, σ e f * (a e * b f)) (hħ : 0 < ħ)
    (hW : ∀ u v, W u * W v = cexp ((-(π * ħ * ∑ e, ∑ f, u e * v f * σ e f) : ℝ) * I) • W (u + v))
    (hk : ∀ i, k i = b i) (hU : ∀ s : ℝ, UnitaryGroup fun τ : ℝ => W (s • τ • k)) (hD : 0 < D) :
    Carries ħ W W (fun s => (hU s).calculus (fockGoncharovPhiLine (D * (s ^ 2 * ħ)))) A B :=
  fun r => by
  obtain ⟨r', s₀, hs₀, h₁⟩ := exists_scale hσ hω hħ hW hk hU hD h r
  exact ⟨r', s₀, hs₀, fun s hs hss x F hF => (h₁ s hs hss x F hF).1⟩

/-- The inverse of the quantum dilogarithm of a generator carries Laurent polynomials that differ by
a ratio of quantum dilogarithms. -/
theorem IsDilogPair.carries_star (h : IsDilogPair D b A B) (hσ : ∀ e f, σ e f = -σ f e)
    (hω : ∀ a b, ω a b = ∑ e, ∑ f, σ e f * (a e * b f)) (hħ : 0 < ħ)
    (hW : ∀ u v, W u * W v = cexp ((-(π * ħ * ∑ e, ∑ f, u e * v f * σ e f) : ℝ) * I) • W (u + v))
    (hk : ∀ i, k i = b i) (hU : ∀ s : ℝ, UnitaryGroup fun τ : ℝ => W (s • τ • k)) (hD : 0 < D) :
    Carries ħ W W (fun s => (hU s).calculus (star (fockGoncharovPhiLine (D * (s ^ 2 * ħ))))) B A :=
  fun r => by
  obtain ⟨r', s₀, hs₀, h₁⟩ := exists_scale hσ hω hħ hW hk hU hD h r
  refine ⟨r', s₀, hs₀, fun s hs hss x F hF => ?_⟩
  obtain ⟨G, hG, h₂⟩ := (h₁ s hs hss x F hF).2
  refine ⟨G, hG, fun χ hχ => ?_⟩
  beta_reduce
  rw [h₂ χ hχ, map_star, ← mul_apply_eq_comp, (Unitary.mem_iff.1 ((hU s).calculus_mem_unitary
    (QuantumTeichmuller.norm_fockGoncharovPhiLine (by positivity)))).1, one_apply_eq_self]

end Published5.SchwartzAction
