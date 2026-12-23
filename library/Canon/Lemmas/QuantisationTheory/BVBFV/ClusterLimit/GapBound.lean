/-
A bound of forms of top degree at scales with one distinguished scale.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ScaleBound
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Forms at scales with one distinguished scale

`BVBFV.exists_scaleBound` bounds a form of top degree bounded on tame vectors by weights to a
power above minus one; here it suffices to know the bound on tame vectors whose factor is at most
the inverse square root of their threshold.  For a propagator regularised at a scale `h` the form `dh / h ∧ ω` is only
bounded by the logarithmic velocity of `h`.  A scaling at the largest gap, and a second one at
the next gap when the first lies above `h`, then still bound the form by a product of weights
whose integral is bounded uniformly in `h`.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.IsGapTame ℓ ρ z C v`: these vectors.
* `QuantisationTheory.BVBFV.ClusterLimit.gapWeight δ h r`: `(min (r/h) (h/r) ^ δ + r ^ δ) / r`.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_gapScaleBound`: the bound.

This file contains lemmas and auxiliary definitions only.
-/

open Module Function BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

/-- The weight of a functional of size `r` next to the scale `h`. -/
def gapWeight (δ h r : ℝ) : ℝ :=
  (min (r / h) (h / r) ^ δ + r ^ δ) / r

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {A : Type*} {ι : Type*}

/-- `v` is tame with a threshold `σ` below which it scales by at most the inverse square root
of `σ`. -/
def IsGapTame (ℓ : A → V →ₗ[ℝ] ℝ) (ρ : A → ℝ) (z : V) (C : ℝ) (v : V) : Prop :=
  ∃ σ lam : ℝ, σ < 1 ∧ 0 ≤ lam ∧ lam * σ ≤ C ∧ lam ^ 2 * σ ≤ C ∧
    (∀ a, ρ a ≤ σ → ℓ a v = lam * ℓ a z) ∧
    ∀ a, σ < ρ a → |ℓ a v| ≤ C * ρ a ∧ lam * σ ≤ C * ρ a

/-- A gap between the weights from `ρ a₀` up to `c`. -/
theorem exists_gap_between [Fintype A] (ρ : A → ℝ) {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (a₀ : A) (ha₀ : ρ a₀ ≤ c * q ^ Fintype.card A) :
    ∃ a, ρ a₀ ≤ ρ a ∧ ρ a / q ≤ c ∧ ∀ b, ρ a < ρ b → ρ a / q ≤ c ∧ min c (ρ b) ≥ ρ a / q := by
  classical
  let ρ' : A → ℝ := fun a => if ρ a < ρ a₀ then 1 else min 1 (ρ a / c)
  have h0 : ρ' a₀ ≤ q ^ Fintype.card A := by
    simp only [ρ', lt_irrefl, if_false]
    exact (min_le_right _ _).trans ((div_le_iff₀' hc).2 ha₀)
  obtain ⟨a, ha1, haq, hgap⟩ := BVBFV.exists_scale_gap ρ' q hq0 hq1 a₀ h0
  have hlo : ρ a₀ ≤ ρ a := not_lt.1 fun h => by simp [ρ', h] at ha1
  have hac : ρ a / c < 1 := by simpa [ρ', not_lt.2 hlo] using ha1
  have hρ' : ρ' a = ρ a / c := by simp [ρ', not_lt.2 hlo, hac.le]
  have hq : ρ a / q ≤ c := by
    rw [hρ', div_div, div_le_one (mul_pos hc hq0)] at haq
    exact (div_le_iff₀ hq0).2 haq
  refine ⟨a, hlo, hq, fun b hb => ⟨hq, le_min hq ?_⟩⟩
  have hbρ : ρ' b = min 1 (ρ b / c) := by simp [ρ', not_lt.2 (hlo.trans hb.le)]
  have hlt : ρ' a < ρ' b := by
    rw [hρ', hbρ]
    exact lt_min hac (div_lt_div_of_pos_right hb hc)
  have h := (hgap b hlt).trans (hbρ.le.trans (min_le_right _ _))
  rwa [hρ', div_div, mul_comm, ← div_div, div_le_div_iff_of_pos_right hc] at h

/-- A basis adapted to weights: dual to a selection of functionals, each functional only seeing
basis vectors of no greater weight, with constants independent of the weights. -/
theorem exists_adaptedBasis [Fintype A] [Fintype ι] [DecidableEq ι] (ℓ : A → V →ₗ[ℝ] ℝ)
    (e : Basis ι ℝ V) (hsep : ∀ v, (∀ a, ℓ a v = 0) → v = 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ρ : A → ℝ, ∃ (B : ι → A) (b : Basis ι ℝ V),
      Injective (LinearMap.pi fun i => ℓ (B i)) ∧ (∀ v, v = ∑ i, ℓ (B i) v • b i) ∧
      (∀ i, ℓ (B i) (b i) = 1) ∧ (∀ a i, ℓ a (b i) ≠ 0 → ρ (B i) ≤ ρ a) ∧
      (∀ a, ∑ i, |ℓ a (b i)| ≤ K) ∧ |b.det e| ≤ K := by
  classical
  have := e.finiteDimensional_of_finite
  let Good := {B : ι → A // Injective (LinearMap.pi fun i => ℓ (B i))}
  have : Nonempty Good :=
    let ⟨B, hB⟩ := BVBFV.exists_injective_pi ℓ e hsep
    ⟨⟨B, hB⟩⟩
  have hfr : finrank ℝ V = finrank ℝ (ι → ℝ) := by
    rw [finrank_eq_card_basis e, finrank_pi]
  let J : Good → V ≃ₗ[ℝ] (ι → ℝ) := fun B =>
    LinearEquiv.ofInjectiveOfFinrankEq (LinearMap.pi fun i => ℓ (B.1 i)) B.2 hfr
  let b : Good → Basis ι ℝ V := fun B => Basis.ofEquivFun (J B)
  have hdual : ∀ (B : Good) i j, ℓ (B.1 j) (b B i) = if j = i then 1 else 0 := fun B i j => by
    rw [show ℓ (B.1 j) (b B i) = J B (b B i) j from rfl, Basis.coe_ofEquivFun]
    simp [Pi.single_apply]
  have hexp : ∀ (B : Good) v, v = ∑ i, ℓ (B.1 i) v • b B i := fun B v =>
    ((b B).sum_equivFun v).symm
  have hrow : ∀ (B : Good) a, 0 ≤ ∑ i, |ℓ a (b B i)| := fun B a =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnn : ∀ B : Good, 0 ≤ (∑ a, ∑ i, |ℓ a (b B i)|) + |(b B).det e| := fun B =>
    add_nonneg (Finset.sum_nonneg fun a _ => hrow B a) (abs_nonneg _)
  refine ⟨1 + ∑ B : Good, ((∑ a, ∑ i, |ℓ a (b B i)|) + |(b B).det e|),
    le_add_of_nonneg_right (Finset.sum_nonneg fun B _ => hnn B), fun ρ => ?_⟩
  obtain ⟨B, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun B : Good => ∑ i, ρ (B.1 i)) Finset.univ_nonempty
  have hsum := Finset.single_le_sum (f := fun B : Good =>
    (∑ a, ∑ i, |ℓ a (b B i)|) + |(b B).det e|) (fun B _ => hnn B) (Finset.mem_univ B)
  refine ⟨B.1, b B, B.2, hexp B, fun i => by simp [hdual], fun a i hne => ?_, fun a => ?_, ?_⟩
  · have hgood : Injective (LinearMap.pi fun j => ℓ (update B.1 i a j)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have hj : ∀ j, j ≠ i → ℓ (B.1 j) v = 0 := fun j hj => by
        simpa [update_of_ne hj] using congrFun hv j
      have hv' : v = ℓ (B.1 i) v • b B i := by
        conv_lhs => rw [hexp B v]
        exact Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji, zero_smul]) (by simp)
      have ha : ℓ a v = 0 := by simpa using congrFun hv i
      rw [hv', map_smul, smul_eq_mul, mul_eq_zero] at ha
      rw [hv', ha.resolve_right hne, zero_smul]
    have h := hmin ⟨update B.1 i a, hgood⟩ (Finset.mem_univ _)
    have hupd : (fun j => ρ (update B.1 i a j)) = update (fun j => ρ (B.1 j)) i (ρ a) :=
      funext fun j => apply_update (fun _ => ρ) B.1 i a j
    simp only [hupd, Finset.sum_update_of_mem (Finset.mem_univ i),
      Finset.sum_eq_sum_sdiff_singleton_add (Finset.mem_univ i) fun j => ρ (B.1 j)] at h
    linarith
  · have := Finset.single_le_sum (f := fun a => ∑ i, |ℓ a (b B i)|) (fun a _ => hrow B a)
      (Finset.mem_univ a)
    linarith [abs_nonneg ((b B).det e)]
  · have : 0 ≤ ∑ a, ∑ i, |ℓ a (b B i)| := Finset.sum_nonneg fun a _ => hrow B a
    linarith

variable [Fintype ι] [DecidableEq ι] {ℓ : A → V →ₗ[ℝ] ℝ} {ρ : A → ℝ} {z : V} {B : ι → A}
  {b : Basis ι ℝ V} {K : ℝ}

/-- The scaling vector of a gap, by the inverse square root of its ratio, expanded in the frame
`ρ (B i) • b i`. -/
theorem exists_gapVector (hpos : ∀ a, 0 < ρ a) (hval : ∀ a, ρ a < 1 → |ℓ a z| ≤ ρ a)
    (hatt : ∀ a, ρ a < 1 → ∃ c, ρ c = ρ a ∧ ρ a ≤ |ℓ c z|) (hK : 1 ≤ K)
    (hexp : ∀ v, v = ∑ i, ℓ (B i) v • b i) (hbelow : ∀ a i, ℓ a (b i) ≠ 0 → ρ (B i) ≤ ρ a)
    (hcoef : ∀ a, ∑ i, |ℓ a (b i)| ≤ K) {a : A} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (ha1 : ρ a < 1)
    (haq : ρ a / q ≤ 1) (hgap : ∀ c, ρ a < ρ c → ρ a / q ≤ ρ c) :
    ∃ (v : V) (c : ι → ℝ) (β : ι), IsGapTame ℓ ρ z K v ∧
      (∀ d, ρ d ≤ ρ a → ℓ d v = (√q)⁻¹ * ℓ d z) ∧ (∀ d, ρ a < ρ d → |ℓ d v| ≤ K * ρ d) ∧
      v = ∑ i, c i • (ρ (B i) • b i) ∧ (∀ i, c i ≠ 0 → ρ (B i) ≤ ρ a) ∧
      ρ a ≤ K * ρ (B β) ∧ 1 ≤ K * √q * |c β| := by
  classical
  have hrt : 0 < √q := Real.sqrt_pos.2 hq0
  have hinv : (√q)⁻¹ ≤ q⁻¹ := inv_anti₀ hq0 (Real.le_sqrt_of_sq_le (by nlinarith))
  obtain ⟨a', ha'ρ, ha'⟩ := hatt a ha1
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  let S := Finset.univ.filter fun i => ρ (B i) ≤ ρ a
  have hout : ∀ d, ρ d ≤ ρ a → ∀ i, i ∉ S → ℓ d (b i) = 0 := fun d hd i hi => by
    by_contra hne
    exact hi (by simpa [S] using (hbelow d i hne).trans hd)
  have hexpz : ∀ d, ρ d ≤ ρ a → ℓ d z = ∑ i ∈ S, ℓ (B i) z * ℓ d (b i) := by
    intro d hd
    conv_lhs => rw [hexp z]
    rw [map_sum, Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
      rw [hout d hd i hi, mul_zero]]
    simp
  have hSne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have := hexpz a' ha'ρ.le
    rw [hS, Finset.sum_empty] at this
    rw [this, abs_zero] at ha'
    exact absurd (hpos a) (not_lt.2 ha')
  obtain ⟨β, hβS, hβ⟩ := Finset.exists_max_image S (fun i => |ℓ (B i) z|) hSne
  have hβ1 : ρ a ≤ K * |ℓ (B β) z| :=
    calc ρ a ≤ |ℓ a' z| := ha'
      _ ≤ ∑ i ∈ S, |ℓ (B i) z| * |ℓ a' (b i)| := by
          rw [hexpz a' ha'ρ.le]
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ =>
            abs_mul _ _)
      _ ≤ ∑ i ∈ S, |ℓ (B β) z| * |ℓ a' (b i)| :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hβ i hi) (abs_nonneg _)
      _ ≤ |ℓ (B β) z| * K := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun _ _ _ => abs_nonneg _).trans (hcoef a')) (abs_nonneg _)
      _ = K * |ℓ (B β) z| := mul_comm _ _
  have hiS : ∀ i ∈ S, ρ (B i) ≤ ρ a := fun i hi => by simpa [S] using hi
  let v : V := ∑ i ∈ S, ((√q)⁻¹ * ℓ (B i) z) • b i
  have hlow : ∀ d, ρ d ≤ ρ a → ℓ d v = (√q)⁻¹ * ℓ d z := fun d hd => by
    rw [hexpz d hd, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
  have hhigh : ∀ d, ρ a < ρ d → |ℓ d v| ≤ K * ρ d := fun d hd => by
    rw [map_sum]
    calc |∑ i ∈ S, ℓ d (((√q)⁻¹ * ℓ (B i) z) • b i)|
        ≤ ∑ i ∈ S, ρ d * |ℓ d (b i)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          rw [map_smul, smul_eq_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hrt)]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ (hgap d hd)) (abs_nonneg _)
          rw [div_eq_inv_mul]
          exact mul_le_mul hinv ((hval _ (lt_of_le_of_lt (hiS i hi) ha1)).trans
            (hiS i hi)) (abs_nonneg _) (inv_pos.2 hq0).le
      _ ≤ ρ d * K := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun _ _ _ => abs_nonneg _).trans (hcoef d)) (hpos d).le
      _ = K * ρ d := mul_comm _ _
  have hqa : ρ a / q = q⁻¹ * ρ a := div_eq_inv_mul _ _
  have hle : (√q)⁻¹ * ρ a ≤ ρ a / q := hqa ▸ mul_le_mul_of_nonneg_right hinv (hpos a).le
  refine ⟨v, fun i => if i ∈ S then (√q)⁻¹ * ℓ (B i) z / ρ (B i) else 0, β,
    ⟨ρ a, (√q)⁻¹, ha1, (inv_pos.2 hrt).le, hle.trans (haq.trans hK),
      by rw [inv_pow, Real.sq_sqrt hq0.le, ← hqa]; exact haq.trans hK, hlow,
      fun d hd => ⟨hhigh d hd,
        (hle.trans (hgap d hd)).trans (le_mul_of_one_le_left (hpos d).le hK)⟩⟩,
    hlow, hhigh, ?_, fun i hi => hiS i (by simpa using fun h => hi (if_neg h)), ?_, ?_⟩
  · refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_)
    · exact Finset.sum_congr rfl fun i hi => by
        simp only [if_pos hi, smul_smul, div_mul_cancel₀ _ (hpos (B i)).ne']
    · simp [hi]
  · exact hβ1.trans (mul_le_mul_of_nonneg_left (hval _ (lt_of_le_of_lt (hiS β hβS) ha1)) hK0)
  · simp only [if_pos hβS]
    rw [abs_div, abs_mul, abs_of_pos (inv_pos.2 hrt), abs_of_pos (hpos _),
      ← mul_div_assoc, le_div_iff₀ (hpos _), one_mul, mul_assoc K, ← mul_assoc (√q),
      mul_inv_cancel₀ hrt.ne', one_mul]
    exact (hiS β hβS).trans hβ1

omit [DecidableEq ι] in
/-- Replacing one vector by a combination leaves the coefficient of that vector. -/
theorem map_update_combination [DecidableEq ι] (Ω : V [⋀^ι]→ₗ[ℝ] ℝ) {w u : ι → V} {c : ι → ℝ}
    {β : ι} {v : V} (hv : v = ∑ i, c i • w i) (hu : ∀ i, c i ≠ 0 → u i = w i) (hβ : c β ≠ 0) :
    Ω (update u β v) = c β * Ω u := by
  rw [hv, AlternatingMap.map_update_sum, Finset.sum_eq_single β (fun i _ hiβ => ?_) (by simp)]
  · rw [AlternatingMap.map_update_smul, ← hu β hβ, update_eq_self, smul_eq_mul]
  · rcases eq_or_ne (c i) 0 with h | h
    · rw [h, zero_smul]
      exact AlternatingMap.map_coord_zero Ω (i := β) (by simp)
    · rw [AlternatingMap.map_update_smul, ← hu i h, AlternatingMap.map_update_self _ _ hiβ.symm,
        smul_zero]

omit [DecidableEq ι] in
/-- The gap weights absorb a gain which is a small power of a number below them. -/
theorem rpow_le_prod_gap {δ h X : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hh : 0 < h) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hX0 : 0 ≤ X)
    (hX : ∀ i, X ≤ min (r i / h) (h / r i) + r i) :
    X ^ (δ * Fintype.card ι) ≤ ∏ i, (min (r i / h) (h / r i) ^ δ + r i ^ δ) := by
  rw [Real.rpow_mul_natCast hX0]
  calc (X ^ δ) ^ Fintype.card ι = ∏ _i : ι, X ^ δ := by simp
    _ ≤ _ := Finset.prod_le_prod (fun i _ => Real.rpow_nonneg hX0 _) fun i _ =>
        (Real.rpow_le_rpow hX0 (hX i) hδ0).trans (Real.rpow_add_le_add_rpow
          (le_min (by have := hr i; positivity) (by have := hr i; positivity)) (hr i).le hδ0 hδ1)

/-- Two scaling vectors at gaps `r₁`, `r₂` far enough apart replace two vectors of a frame: the
pivot of the higher one lies outside the support of the lower one. -/
theorem exists_update_two (hK0 : 0 < K) (Ω : V [⋀^ι]→ₗ[ℝ] ℝ) {w : ι → V} {P : V → Prop}
    (hw : ∀ i, P (w i)) {η : V → ℝ} {N : ℝ}
    (hsumη : ∀ u : ι → V, ∀ T : Finset ι, (∀ i ∉ T, u i = w i) →
      ∑ i, η (u i) ≤ N + ∑ i ∈ T, η (u i))
    {v₁ v₂ : V} {c₁ c₂ : ι → ℝ} {β₁ β₂ : ι} {r₁ r₂ : ℝ} (h₁ : P v₁) (h₂ : P v₂)
    (he₁ : v₁ = ∑ i, c₁ i • w i) (he₂ : v₂ = ∑ i, c₂ i • w i)
    (hS₁ : ∀ i, c₁ i ≠ 0 → ρ (B i) ≤ r₁) (hn₁ : c₁ β₁ ≠ 0) (hn₂ : c₂ β₂ ≠ 0)
    (hr₂ : r₂ ≤ K * ρ (B β₂)) (hr : K * r₁ < r₂) :
    ∃ u : ι → V, (∀ i, P (u i)) ∧ (∑ i, η (u i) ≤ N + (η v₁ + η v₂)) ∧
      Ω u = c₁ β₁ * c₂ β₂ * Ω w := by
  have hβ₂ : c₁ β₂ = 0 := by
    by_contra hne
    linarith [mul_le_mul_of_nonneg_left (hS₁ β₂ hne) hK0.le]
  have hne : β₁ ≠ β₂ := fun e => hn₁ (e ▸ hβ₂)
  refine ⟨update (update w β₂ v₂) β₁ v₁, fun i => ?_, ?_, ?_⟩
  · rcases eq_or_ne i β₁ with rfl | h₁'
    · rw [update_self]; exact h₁
    · rw [update_of_ne h₁']
      rcases eq_or_ne i β₂ with rfl | h₂'
      · rw [update_self]; exact h₂
      · rw [update_of_ne h₂']; exact hw i
  · refine (hsumη _ {β₁, β₂} fun i hi => ?_).trans_eq ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [update_of_ne hi.1, update_of_ne hi.2]
    · rw [Finset.sum_pair hne, update_self, update_of_ne hne.symm, update_self]
  · rw [map_update_combination Ω he₁ (fun i hi => update_of_ne (fun e : i = β₂ => hi
        (e ▸ hβ₂)) _ _) hn₁,
      map_update_combination Ω he₂ (fun i _ => rfl) hn₂, mul_assoc]

/-- The gain from two scalings when the largest gap lies above `h`. -/
theorem exists_gain_above [Fintype A] (hpos : ∀ a, 0 < ρ a)
    (hval : ∀ a, ρ a < 1 → |ℓ a z| ≤ ρ a)
    (hatt : ∀ a, ρ a < 1 → ∃ c, ρ c = ρ a ∧ ρ a ≤ |ℓ c z|) (hK : 1 ≤ K)
    (hexp : ∀ v, v = ∑ i, ℓ (B i) v • b i) (hbelow : ∀ a i, ℓ a (b i) ≠ 0 → ρ (B i) ≤ ρ a)
    (hcoef : ∀ a, ∑ i, |ℓ a (b i)| ≤ K) {a₁ a : A} {q L D h M : ℝ} (hh0 : 0 < h) (hM : 0 ≤ M)
    (hLA : L = 2 * Fintype.card A) (hD : D = 3 + (Fintype.card ι + 2) * K)
    (hmin' : ∀ d, ρ a₁ ≤ ρ d) (hlt₁ : ρ a₁ < 1) (hh1 : ρ a₁ ≤ h)
    (hq : q = ρ a₁ ^ (1 / (Fintype.card A : ℝ))) (hah : h ≤ ρ a) (ha1 : ρ a < 1)
    (haq : ρ a / q ≤ 1) (hagap : ∀ d, ρ a < ρ d → ρ a / q ≤ ρ d) {w : ι → V}
    (hwdef : w = fun i => ρ (B i) • b i) {η : V → ℝ} {Ω : V [⋀^ι]→ₗ[ℝ] ℝ}
    (hw : ∀ i, IsGapTame ℓ ρ z K (w i))
    (hΩ : ∀ u : ι → V, (∀ i, IsGapTame ℓ ρ z K (u i)) → |Ω u| ≤ M * (1 + ∑ i, η (u i)))
    (hη : ∀ (v : V) (a : A) (q : ℝ), 0 < q → ρ a < 1 →
      (∀ d, ρ d ≤ ρ a → ℓ d v = q⁻¹ * ℓ d z) → (∀ d, ρ a < ρ d → |ℓ d v| ≤ K * ρ d) →
      η v ≤ K + q⁻¹)
    (hsumη : ∀ u : ι → V, ∀ T : Finset ι, (∀ i ∉ T, u i = w i) →
      ∑ i, η (u i) ≤ Fintype.card ι * K + ∑ i ∈ T, η (u i))
    {v : V} {c : ι → ℝ} {β : ι} (hv : IsGapTame ℓ ρ z K v) (hηv : η v ≤ K + (√q)⁻¹)
    (hvexp : v = ∑ i, c i • w i) (hcS : ∀ i, c i ≠ 0 → ρ (B i) ≤ ρ a)
    (hβρ : ρ a ≤ K * ρ (B β)) (hcβ : 1 ≤ K * √q * |c β|) :
    ∃ X, 0 ≤ X ∧ X ≤ 1 ∧ (∀ i, X ≤ min (ρ (B i) / h) (h / ρ (B i)) + ρ (B i)) ∧
      |Ω w| ≤ 2 * K * K * D * M * X ^ (1 / (2 * L)) := by
  classical
  have : Nonempty A := ⟨a⟩
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hL : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hq0 : 0 < q := hq ▸ Real.rpow_pos_of_pos (hpos _) _
  have hq1 : q < 1 := hq ▸ Real.rpow_lt_one (hpos _).le hlt₁ (by positivity)
  have hcβ0 : c β ≠ 0 := fun h0 => by rw [h0, abs_zero, mul_zero] at hcβ; linarith
  have htriv : |Ω w| ≤ M * D := (hΩ w hw).trans <| mul_le_mul_of_nonneg_left (by
    have := hsumη w ∅ fun i _ => rfl
    simp only [Finset.sum_empty, add_zero] at this
    rw [hD]; linarith) hM
  obtain ⟨s, hs, hsle, hsgap, hsatt⟩ : ∃ s, ρ a / q ≤ s ∧ s ≤ 1 ∧
      (∀ d, ρ a < ρ d → s ≤ ρ d) ∧ (s < 1 → ∃ d, ρ d = s) := by
    have hS : (insert (1 : ℝ) ((Finset.univ.filter fun d => ρ a < ρ d).image ρ)).Nonempty :=
      Finset.insert_nonempty _ _
    obtain ⟨s, hsmem, hsmin⟩ := Finset.exists_min_image _ id hS
    refine ⟨s, ?_, hsmin 1 (Finset.mem_insert_self _ _), fun d hd => hsmin _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simpa using hd))), fun h1 => ?_⟩
    · rcases Finset.mem_insert.1 hsmem with rfl | hmem
      · exact haq
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hmem
        exact hagap d (by simpa using hd)
    · rcases Finset.mem_insert.1 hsmem with rfl | hmem
      · exact absurd h1 (lt_irrefl _)
      · obtain ⟨d, -, hd⟩ := Finset.mem_image.1 hmem
        exact ⟨d, hd⟩
  have has : ρ a ≤ s := ((le_div_iff₀ hq0).2 (mul_le_of_le_one_right (hpos a).le hq1.le)).trans hs
  let X : ℝ := ρ a₁ / ρ a * s
  have hr1 : ρ a₁ / ρ a ≤ 1 := (div_le_one (hpos a)).2 (hmin' a)
  have hs0 : 0 < s := (hpos a).trans_le has
  have hX0 : 0 < X := mul_pos (div_pos (hpos _) (hpos a)) hs0
  have hX1 : X ≤ 1 := (mul_le_of_le_one_left hs0.le hr1).trans hsle
  have hXlow : ρ a₁ ≤ X := by
    rw [show X = ρ a₁ * (s / ρ a) by simp only [X]; ring]
    exact le_mul_of_one_le_right (hpos _).le ((one_le_div (hpos a)).2 has)
  refine ⟨X, hX0.le, hX1, fun i => ?_, ?_⟩
  · have hr := hpos (B i)
    rcases le_or_gt (ρ (B i)) (ρ a) with hle' | hgt
    · refine le_add_of_le_of_nonneg ((mul_le_of_le_one_right
        (div_pos (hpos a₁) (hpos a)).le hsle).trans (le_min ?_ ?_)) hr.le
      · exact div_le_div₀ hr.le (hmin' _) hh0 hah
      · exact div_le_div₀ hh0.le hh1 hr hle'
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      exact (mul_le_of_le_one_left hs0.le hr1).trans (hsgap _ hgt)
  let p : ℝ := X ^ (1 / L)
  have hp0 : 0 < p := Real.rpow_pos_of_pos hX0 _
  rw [show X ^ (1 / (2 * L)) = √p by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]; congr 1; ring]
  by_cases hKp : 1 ≤ K * p
  · have hpp : p ≤ √p := Real.le_sqrt_of_sq_le (by
      nlinarith [Real.rpow_le_one hX0.le hX1 (show 0 ≤ 1 / L by rw [hLA]; positivity)])
    calc |Ω w| ≤ M * D * (K * √p) := htriv.trans (le_mul_of_one_le_right (by positivity)
          (hKp.trans (mul_le_mul_of_nonneg_left hpp hK0.le)))
      _ = 1 * (K * D * M * √p) := by ring
      _ ≤ (2 * K) * (K * D * M * √p) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  push Not at hKp
  have hp1 : p < 1 := lt_of_le_of_lt (le_mul_of_one_le_left hp0.le hK) hKp
  have hL0 : 0 ≤ 1 / L := by rw [hLA]; positivity
  have hqp : q ≤ p := by
    rw [hq]
    exact (Real.rpow_le_rpow_of_exponent_ge (hpos _) hlt₁.le
      (one_div_le_one_div_of_le hL (by linarith))).trans
        (Real.rpow_le_rpow (hpos _).le hXlow hL0)
  have hKq : K * q < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hqp hK0.le) hKp
  have hpL : p ^ Fintype.card A * p ^ Fintype.card A = X := by
    simp only [p]
    rw [← pow_add, ← two_mul, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le,
      show (1 / L) * ((2 * Fintype.card A : ℕ) : ℝ) = 1 by
        rw [hLA]; push_cast; field_simp, Real.rpow_one]
  -- a second gap on one of the sides of the first, and the order of the two
  have hsecond : ∃ a', ρ a' < 1 ∧ ρ a' / p ≤ 1 ∧ (∀ d, ρ a' < ρ d → ρ a' / p ≤ ρ d) ∧
      (K * ρ a' < ρ a ∨ K * ρ a < ρ a') := by
    rcases le_or_gt (ρ a₁ / ρ a) (p ^ Fintype.card A) with hlow | hup
    · rw [div_le_iff₀ (hpos a), mul_comm] at hlow
      obtain ⟨a', -, ha'q, ha'gap⟩ := exists_gap_between ρ hp0 hp1 (hpos a) a₁ hlow
      have hlt' : K * ρ a' < ρ a := by
        rw [div_le_iff₀ hp0] at ha'q
        calc K * ρ a' ≤ ρ a * (K * p) := by nlinarith
          _ < ρ a * 1 := mul_lt_mul_of_pos_left hKp (hpos a)
          _ = ρ a := mul_one _
      refine ⟨a', ?_, ha'q.trans ha1.le, fun d hd => ?_, Or.inl hlt'⟩
      · exact lt_of_le_of_lt (le_mul_of_one_le_left (hpos a').le hK) (hlt'.trans ha1)
      · exact (ha'gap d hd).2.trans (min_le_right _ _)
    · have hsp : s ≤ 1 * p ^ Fintype.card A := by
        rw [one_mul]
        refine le_of_not_gt fun hs' => absurd hpL (ne_of_lt ?_)
        exact mul_lt_mul hup hs'.le (pow_pos hp0 _) (div_pos (hpos _) (hpos a)).le
      have hs1 : s < 1 := lt_of_le_of_lt (hsp.trans_eq (one_mul _))
        (pow_lt_one₀ hp0.le hp1 Fintype.card_ne_zero)
      obtain ⟨d₀, hd₀⟩ := hsatt hs1
      obtain ⟨a', ha'lo, ha'q, ha'gap⟩ :=
        exists_gap_between ρ hp0 hp1 one_pos d₀ (hd₀.trans_le hsp)
      refine ⟨a', ?_, ha'q, fun d hd => (ha'gap d hd).2.trans (min_le_right _ _), Or.inr ?_⟩
      · rw [div_le_iff₀ hp0, one_mul] at ha'q
        exact lt_of_le_of_lt ha'q hp1
      · calc K * ρ a = (K * q) * (ρ a / q) := by field_simp
          _ < 1 * (ρ a / q) := mul_lt_mul_of_pos_right hKq (div_pos (hpos a) hq0)
          _ ≤ s := by rw [one_mul]; exact hs
          _ ≤ ρ a' := hd₀ ▸ ha'lo
  obtain ⟨a', ha'1, ha'q, ha'gap, hord⟩ := hsecond
  obtain ⟨v', c', β', hv', hv'low, hv'high, hv'exp, hc'S, hβ'ρ, hc'β⟩ :=
    exists_gapVector hpos hval hatt hK hexp hbelow hcoef hp0 hp1.le ha'1 ha'q ha'gap
  replace hv'exp : v' = ∑ i, c' i • w i := hwdef ▸ hv'exp
  have hc'β0 : c' β' ≠ 0 := fun h0 => by rw [h0, abs_zero, mul_zero] at hc'β; linarith
  obtain ⟨u, hu, huT, hΩu⟩ : ∃ u : ι → V, (∀ i, IsGapTame ℓ ρ z K (u i)) ∧
      (∑ i, η (u i) ≤ Fintype.card ι * K + (η v + η v')) ∧ Ω u = c β * c' β' * Ω w := by
    rcases hord with hlt | hlt
    · obtain ⟨u, hu, hT, hΩu⟩ :=
        exists_update_two hK0 Ω hw hsumη hv' hv hv'exp hvexp hc'S hc'β0 hcβ0 hβρ hlt
      exact ⟨u, hu, by linarith, by rw [hΩu]; ring⟩
    · exact exists_update_two hK0 Ω hw hsumη hv hv' hvexp hv'exp hcS hcβ0 hc'β0 hβ'ρ hlt
  have hηv' := hη v' a' (√p) (Real.sqrt_pos.2 hp0) ha'1 hv'low hv'high
  have hq' : 0 < √q := Real.sqrt_pos.2 hq0
  have hp' : 0 < √p := Real.sqrt_pos.2 hp0
  have hbd : |c β| * |c' β'| * |Ω w| ≤
      M * (1 + (Fintype.card ι * K + (2 * K + (√q)⁻¹ + (√p)⁻¹))) := by
    rw [← abs_mul, ← abs_mul, ← hΩu]
    refine (hΩ u hu).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hM)
    linarith
  have hexpand : √q * √p * (1 + (Fintype.card ι * K + (2 * K + (√q)⁻¹ + (√p)⁻¹))) =
      √q * √p * (1 + (Fintype.card ι * K + 2 * K)) + √p + √q := by
    field_simp
    ring
  calc |Ω w| ≤ (K * √q * |c β|) * (K * √p * |c' β'|) * |Ω w| :=
        le_mul_of_one_le_left (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hcβ hc'β)
    _ = K * K * (√q * √p) * (|c β| * |c' β'| * |Ω w|) := by ring
    _ ≤ K * K * (√q * √p) * (M * (1 + (Fintype.card ι * K + (2 * K + (√q)⁻¹ + (√p)⁻¹)))) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = K * K * M * (√q * √p * (1 + (Fintype.card ι * K + (2 * K + (√q)⁻¹ + (√p)⁻¹)))) := by
        ring
    _ ≤ K * K * M * (√p * (2 * D)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hexpand]
        have h1 : √q * √p * (1 + (Fintype.card ι * K + 2 * K)) ≤
            1 * √p * (1 + (Fintype.card ι * K + 2 * K)) := by
          gcongr
          exact Real.sqrt_le_one.2 hq1.le
        have h2 : √q ≤ √p := Real.sqrt_le_sqrt hqp
        rw [hD]
        linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 by norm_num)
          (show (0 : ℝ) ≤ √p * (Fintype.card ι * K + 2 * K) by positivity)]
    _ = _ := by ring

/-- **The bound.**  If a form of top degree is bounded on tame vectors by one plus their
logarithmic velocities of the weight `h = ρ a₀`, it is bounded on a basis by a product of gap
weights at an independent selection of functionals. -/
theorem exists_gapScaleBound [Fintype A] (ℓ : A → V →ₗ[ℝ] ℝ) (e : Basis ι ℝ V)
    (hsep : ∀ v, (∀ a, ℓ a v = 0) → v = 0) (a₀ : A) :
    ∃ δ C C' : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ C' ∧ ∀ (ρ : A → ℝ) (z : V), (∀ a, 0 < ρ a) →
      (∀ a, ρ a ≤ 1) → (∀ a, ρ a < 1 → |ℓ a z| ≤ ρ a) →
      (∀ a, ρ a < 1 → ∃ c, ρ c = ρ a ∧ ρ a ≤ |ℓ c z|) →
      ∀ (Ω : V [⋀^ι]→ₗ[ℝ] ℝ) (M : ℝ), 0 ≤ M →
        (∀ w : ι → V, (∀ i, IsGapTame ℓ ρ z C (w i)) →
          |Ω w| ≤ M * (1 + ∑ i, |ℓ a₀ (w i)| / ρ a₀)) →
        ∃ B : ι → A, Injective (LinearMap.pi fun i => ℓ (B i)) ∧
          |Ω e| ≤ C' * M * ∏ i, gapWeight δ (ρ a₀) (ρ (B i)) := by
  classical
  obtain ⟨K, hK, hadapt⟩ := exists_adaptedBasis ℓ e hsep
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have : Nonempty A := ⟨a₀⟩
  have hL : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  let L : ℝ := 2 * Fintype.card A
  let δ : ℝ := 1 / (2 * L * (Fintype.card ι + 1))
  let D : ℝ := 3 + (Fintype.card ι + 2) * K
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
    simp only [L]; linarith
  have hL2 : 1 ≤ 2 * L := by linarith
  refine ⟨δ, K, K * (2 * K * K * D), by positivity, (div_le_one (by positivity)).2
    (one_le_mul_of_one_le_of_one_le hL2 (by simp)), by positivity, ?_⟩
  intro ρ z hpos hle hval hatt Ω M hM hΩ
  obtain ⟨B, b, hB, hexp, hone, hbelow, hcoef, hdet⟩ := hadapt ρ
  refine ⟨B, hB, ?_⟩
  set h := ρ a₀ with hh
  have hh0 : 0 < h := hpos _
  let w : ι → V := fun i => ρ (B i) • b i
  let η : V → ℝ := fun v => |ℓ a₀ v| / h
  have hw : ∀ i, IsGapTame ℓ ρ z K (w i) := by
    refine fun i => ⟨0, 0, zero_lt_one, le_rfl, by simpa using hK0.le, by simpa using hK0.le,
      fun a ha => absurd ha (not_le.2 (hpos a)), fun a _ => ⟨?_, ?_⟩⟩
    on_goal 2 => simpa using mul_nonneg hK0.le (hpos a).le
    simp only [w, map_smul, smul_eq_mul, abs_mul, abs_of_pos (hpos _)]
    by_cases h0 : ℓ a (b i) = 0
    · rw [h0, abs_zero, mul_zero]; exact mul_nonneg hK0.le (hpos a).le
    · rw [mul_comm K]
      exact mul_le_mul (hbelow a i h0) ((Finset.single_le_sum (f := fun i => |ℓ a (b i)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (hcoef a)) (abs_nonneg _) (hpos a).le
  have hηw : ∀ i, η (w i) ≤ K := fun i => by
    obtain ⟨σ, lam, -, -, -, -, -, -⟩ := hw i
    simp only [η, w, map_smul, smul_eq_mul, abs_mul, abs_of_pos (hpos _)]
    rw [div_le_iff₀ hh0]
    by_cases h0 : ℓ a₀ (b i) = 0
    · rw [h0, abs_zero, mul_zero]; positivity
    · rw [mul_comm K]
      exact mul_le_mul (hbelow a₀ i h0) ((Finset.single_le_sum (f := fun i => |ℓ a₀ (b i)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (hcoef a₀)) (abs_nonneg _) hh0.le
  -- the velocities of `h` of frames which differ from `w` at no more than two places
  have hsumη : ∀ u : ι → V, ∀ T : Finset ι, (∀ i ∉ T, u i = w i) →
      ∑ i, η (u i) ≤ Fintype.card ι * K + ∑ i ∈ T, η (u i) := by
    intro u T hu
    rw [← Finset.sum_add_sum_compl T, add_comm]
    refine add_le_add ((Finset.sum_le_sum (g := fun _ => K) fun i hi => ?_).trans ?_) le_rfl
    · rw [hu i (Finset.mem_compl.1 hi)]; exact hηw i
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hK0.le
  have htriv : |Ω w| ≤ M * D := (hΩ w hw).trans <| mul_le_mul_of_nonneg_left (by
    have := hsumη w ∅ fun i _ => rfl
    simp only [η, Finset.sum_empty, add_zero] at this
    simp only [D]; linarith [hK0]) hM
  have hη : ∀ (v : V) (a : A) (q : ℝ), 0 < q → ρ a < 1 →
      (∀ d, ρ d ≤ ρ a → ℓ d v = q⁻¹ * ℓ d z) → (∀ d, ρ a < ρ d → |ℓ d v| ≤ K * ρ d) →
      η v ≤ K + q⁻¹ ∧ (ρ a < h → η v ≤ K) := by
    intro v a q hq ha hlow hhigh
    have hlt : ρ a < h → η v ≤ K := fun hlt => (div_le_iff₀ hh0).2 (hhigh a₀ hlt)
    refine ⟨?_, hlt⟩
    rcases lt_or_ge (ρ a) h with h1 | h1
    · linarith [hlt h1, inv_pos.2 hq]
    · refine le_add_of_nonneg_of_le hK0.le ((div_le_iff₀ hh0).2 ?_)
      rw [hlow a₀ h1, abs_mul, abs_of_pos (inv_pos.2 hq)]
      exact mul_le_mul_of_nonneg_left (hval a₀ (lt_of_le_of_lt h1 ha)) (inv_pos.2 hq).le
  -- the gain
  suffices hgain : ∃ X, 0 ≤ X ∧ X ≤ 1 ∧ (∀ i, X ≤ min (ρ (B i) / h) (h / ρ (B i)) + ρ (B i)) ∧
      |Ω w| ≤ 2 * K * K * D * M * X ^ (1 / (2 * L)) by
    obtain ⟨X, hX0, hX1, hX, hΩX⟩ := hgain
    have hpow : X ^ (1 / (2 * L)) ≤ X ^ (δ * Fintype.card ι) := by
      refine Real.rpow_le_rpow_of_exponent_ge' hX0 hX1 (by positivity) ?_
      simp only [δ]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hL2]
    have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).2
      (one_le_mul_of_one_le_of_one_le hL2 (by simp))
    have hprod := hpow.trans (rpow_le_prod_gap (by positivity) hδ1 hh0
      (fun i => hpos (B i)) hX0 hX)
    have hΩw : Ω w = (∏ i, ρ (B i)) * Ω b := by
      rw [AlternatingMap.map_smul_univ, smul_eq_mul]
    have hP : 0 < ∏ i, ρ (B i) := Finset.prod_pos fun i _ => hpos _
    have hexpE : Ω e = b.det e * Ω b := by
      conv_lhs => rw [Ω.eq_smul_basis_det b]
      rw [AlternatingMap.smul_apply, smul_eq_mul, mul_comm]
    simp only [gapWeight, Finset.prod_div_distrib]
    rw [hexpE, abs_mul, ← mul_div_assoc, le_div_iff₀ hP]
    calc |b.det e| * |Ω b| * ∏ i, ρ (B i) = |b.det e| * |Ω w| := by
          rw [hΩw, abs_mul, abs_of_pos hP]; ring
      _ ≤ K * (2 * K * K * D * M * ∏ i, (min (ρ (B i) / h) (h / ρ (B i)) ^ δ + ρ (B i) ^ δ)) :=
          mul_le_mul hdet (hΩX.trans (mul_le_mul_of_nonneg_left hprod (by positivity)))
            (abs_nonneg _) hK0.le
      _ = _ := by ring
  obtain ⟨a₁, -, hmin⟩ := Finset.exists_min_image Finset.univ ρ Finset.univ_nonempty
  have hmin' : ∀ a, ρ a₁ ≤ ρ a := fun a => hmin a (Finset.mem_univ a)
  have hD0 : 0 ≤ D := by positivity
  rcases (hle a₁).eq_or_lt with hone₁ | hlt₁
  · refine ⟨1, zero_le_one, le_rfl, fun i => ?_, ?_⟩
    · refine le_add_of_nonneg_of_le ?_ (hone₁ ▸ hmin' (B i))
      have := hpos (B i); positivity
    · rw [Real.one_rpow, mul_one]
      refine htriv.trans ?_
      rw [mul_comm M D]
      refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hD0 ?_) hM
      nlinarith
  let q : ℝ := ρ a₁ ^ (1 / (Fintype.card A : ℝ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos (hpos _) _
  have hq1 : q < 1 := Real.rpow_lt_one (hpos _).le hlt₁ (by positivity)
  have hqN : q ^ Fintype.card A = ρ a₁ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos _).le, one_div, inv_mul_cancel₀ hL.ne',
      Real.rpow_one]
  obtain ⟨a, ha1, haq, hagap⟩ := BVBFV.exists_scale_gap ρ q hq0 hq1 a₁ hqN.ge
  obtain ⟨v, c, β, hv, hvlow, hvhigh, hvexp, hcS, hβρ, hcβ⟩ :=
    exists_gapVector hpos hval hatt hK hexp hbelow hcoef hq0 hq1.le ha1 haq hagap
  have hcβ0 : c β ≠ 0 := fun h0 => by rw [h0, abs_zero, mul_zero] at hcβ; linarith
  have hηv := hη v a (√q) (Real.sqrt_pos.2 hq0) ha1 hvlow hvhigh
  have hsingle : |Ω w| ≤ K * √q * (M * (1 + (Fintype.card ι * K + η v))) := by
    have hupd := map_update_combination Ω (u := w) hvexp (fun i _ => rfl) hcβ0
    have hbd : |c β| * |Ω w| ≤ M * (1 + (Fintype.card ι * K + η v)) := by
      rw [← abs_mul, ← hupd]
      refine (hΩ _ fun i => ?_).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hM)
      · rcases eq_or_ne i β with rfl | hne
        · rw [update_self]; exact hv
        · rw [update_of_ne hne]; exact hw i
      · have := hsumη (update w β v) {β} fun i hi => update_of_ne (by simpa using hi) _ _
        simpa [η] using this
    calc |Ω w| ≤ K * √q * |c β| * |Ω w| := le_mul_of_one_le_left (abs_nonneg _) hcβ
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbd (by positivity)
  rcases lt_or_ge (ρ a) h with hah | hah
  · -- the gap lies below `h`
    refine ⟨ρ a₁, (hpos _).le, hlt₁.le, fun i => ?_, ?_⟩
    · refine le_add_of_nonneg_of_le ?_ (hmin' (B i))
      have := hpos (B i); positivity
    have hqX : √q ≤ ρ a₁ ^ (1 / (2 * L)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hpos _).le]
      refine Real.rpow_le_rpow_of_exponent_ge (hpos _) hlt₁.le ?_
      simp only [L]
      rw [div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    calc |Ω w| ≤ K * √q * (M * (1 + (Fintype.card ι * K + K))) :=
          hsingle.trans (by have := hηv.2 hah; gcongr)
      _ = K * (1 + (Fintype.card ι * K + K)) * M * √q := by ring
      _ ≤ 2 * K * K * D * M * ρ a₁ ^ (1 / (2 * L)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hM) hqX (Real.sqrt_nonneg _)
            (by positivity)
          rw [show 2 * K * K * D = K * (2 * K * D) by ring]
          refine mul_le_mul_of_nonneg_left ?_ hK0.le
          have : D ≤ 2 * K * D := le_mul_of_one_le_left hD0 (by linarith)
          simp only [D] at this ⊢; linarith
  · exact exists_gain_above hpos hval hatt hK hexp hbelow hcoef hh0 hM rfl rfl hmin' hlt₁
      (hmin' a₀) rfl hah ha1 haq hagap rfl hw hΩ
      (fun v a q hq ha hlow hhigh => (hη v a q hq ha hlow hhigh).1) hsumη hv hηv.1 hvexp hcS hβρ
      hcβ

end QuantisationTheory.BVBFV.ClusterLimit

end
