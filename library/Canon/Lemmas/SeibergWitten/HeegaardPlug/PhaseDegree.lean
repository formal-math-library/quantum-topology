/-
Degrees of pairs, from their phases relative to given pairs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PhaseClass

/-!
# Degrees from phases

The degree of a pair near a generator depends only on its phase relative to given references.

## Main result

* `SeibergWitten.HeegaardPlug.exists_phaseDegree`
-/

open Complex ContinuousLog EmbeddedContact Filter Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

open PlugField

/-- A function on a subgroup that respects products extends to a function on the group that changes
in the same way. -/
private theorem exists_forall_apply_mul {G : Type*} [CommGroup G] {R : G → ℤ → Prop} (h1 : R 1 0)
    (hm : ∀ x y m n, R x m → R y n → R (x * y) (m + n)) (hi : ∀ x m, R x m → R x⁻¹ (-m))
    (hu : ∀ m, R 1 m → m = 0) : ∃ e : G → ℤ, e 1 = 0 ∧ (∀ x, ∃ y, R y (e x)) ∧
      ∀ x y m, R y m → e (y * x) = m + e x := by
  let K : Subgroup G :=
    { carrier := {x | ∃ m, R x m}
      one_mem' := ⟨0, h1⟩
      mul_mem' := fun ⟨m, hx⟩ ⟨n, hy⟩ => ⟨m + n, hm _ _ _ _ hx hy⟩
      inv_mem' := fun ⟨m, hx⟩ => ⟨-m, hi _ _ hx⟩ }
  have hu' {x m n} (h : R x m) (h' : R x n) : m = n := by
    have h2 := hm _ _ _ _ h (hi _ _ h')
    rw [mul_inv_cancel] at h2
    linarith [hu _ h2]
  have h2 (x : G) : ∃ m, R (x * (x : G ⧸ K).out⁻¹) m := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x
    rw [hk, mul_inv, mul_inv_cancel_left]
    exact K.inv_mem k.2
  choose e he using h2
  refine ⟨fun x => e x - e 1, sub_self _, fun x => ⟨_, sub_eq_add_neg (e x) (e 1) ▸
    hm _ _ _ _ (he x) (hi _ _ (he 1))⟩, fun x y m hy => ?_⟩
  have h3 : ((y * x : G) : G ⧸ K) = x := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (N := K) y).2 ⟨m, hy⟩, one_mul]
  have h4 := he (y * x)
  rw [h3, mul_assoc] at h4
  linarith [hu' h4 (hm _ _ _ _ hy (he x))]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {d : M → Fin 3 → ℝ} {A : Set S}

/-- **Degrees from phases.** Let `Ref q w δ` say that `w` is a reference of degree `δ` for `q`, and
let `k γ` be the number by which the gauge transformation `γ` changes degrees. Then all pairs have
degrees, and the degrees of pairs with the same phases relative to references differ by the same
numbers from the degrees of these. Gauge transformations change degrees by these numbers, too. -/
theorem exists_phaseDegree (hF : F.IsThin) (hA0 : c.symm 0 ∉ A) (hd1 : ∀ y, d y ⬝ᵥ d y = 1)
    (hd : Continuous d) {Q : Type*} {Ref : Q → MonopoleFloer.Field M → ℤ → Prop} {k : (M → ℂ) → ℤ}
    (hk : ∀ γ ∈ gaugeGroup M, ∀ γ' ∈ gaugeGroup M, k (fun y => γ y * γ' y) = k γ + k γ')
    (hk0 : ∀ γ ∈ gaugeGroup M, HasLogOn (fun p => γ (F.page (p, 3 / 2))) A → k γ = 0)
    (hR : ∀ q w δ w' δ', Ref q w δ → Ref q w' δ' → F.IsClear d A w → F.IsClear d A w' →
      ∃ γ ∈ gaugeGroup M, F.phaseClass d A w w' = logClass A (fun p => γ (F.page (p, 3 / 2))) ∧
        δ = δ' + k γ) :
    ∃ (e : LogClasses A → ℤ) (E : Q → MonopoleFloer.Field M → ℤ), e 1 = 0 ∧
      (∀ φ, (∃ γ ∈ gaugeGroup M, e φ = k γ) ∧ ∀ γ ∈ gaugeGroup M,
        e (logClass A (fun p => γ (F.page (p, 3 / 2))) * φ) = k γ + e φ) ∧ ∀ q z w,
      F.IsClear d A z → F.IsClear d A w → (∀ δ, Ref q w δ → E q z = δ + e (F.phaseClass d A z w)) ∧
        ∀ γ ∈ gaugeGroup M, F.phaseClass d A z w = logClass A (fun p => γ (F.page (p, 3 / 2))) →
          E q z = E q w + k γ := by
  let p (γ : M → ℂ) (q : S) : ℂ := γ (F.page (q, 3 / 2))
  have hp {γ} (hγ : γ ∈ gaugeGroup M) (q) (_ : q ∈ A) : p γ q ≠ 0 :=
    norm_ne_zero_iff.1 ((hγ.2 _).trans_ne one_ne_zero)
  have h1 : (fun _ => 1) ∈ gaugeGroup M := const_mem_gaugeGroup norm_one
  have hk1 : k (fun _ => 1) = 0 := hk0 _ h1 (hasLogOn_const one_ne_zero A)
  have hi {γ} (hγ : γ ∈ gaugeGroup M) : k (fun y => (γ y)⁻¹) = -k γ ∧
      logClass A (p fun y => (γ y)⁻¹) = (logClass A (p γ))⁻¹ := by
    have h2 (y) : γ y * (γ y)⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.1
      ((hγ.2 _).trans_ne one_ne_zero))
    have h3 := hk _ hγ _ (inv_mem_gaugeGroup hγ)
    have h4 := logClass_mul (hp hγ) (hp (inv_mem_gaugeGroup hγ))
    simp only [h2, p, hk1, logClass_eq_one (hasLogOn_const one_ne_zero A)] at h3 h4
    exact ⟨by linarith, (inv_eq_of_mul_eq_one_right h4.symm).symm⟩
  obtain ⟨e, he, hek, he'⟩ := exists_forall_apply_mul (G := LogClasses A)
    (R := fun x m => ∃ γ ∈ gaugeGroup M, logClass A (p γ) = x ∧ k γ = m)
    ⟨_, h1, logClass_eq_one (hasLogOn_const one_ne_zero A), hk1⟩
    (by
      rintro _ _ _ _ ⟨γ, hγ, rfl, rfl⟩ ⟨γ', hγ', rfl, rfl⟩
      exact ⟨_, mul_mem_gaugeGroup hγ hγ', logClass_mul (hp hγ) (hp hγ'), hk _ hγ _ hγ'⟩)
    (by
      rintro _ _ ⟨γ, hγ, rfl, rfl⟩
      exact ⟨_, inv_mem_gaugeGroup hγ, (hi hγ).2, (hi hγ).1⟩)
    (by
      rintro _ ⟨γ, hγ, h2, rfl⟩
      rw [← logClass_eq_one (hasLogOn_const one_ne_zero A), logClass_eq_iff (hp hγ)
        fun _ _ => one_ne_zero] at h2
      exact hk0 γ hγ (by simpa using h2))
  -- a reference for each label
  have h2 (q : Q) : ∃ w₀ δ₀, (∃ z, F.IsClear d A z) → F.IsClear d A w₀ ∧ ∀ w δ, Ref q w δ →
      F.IsClear d A w → ∃ γ ∈ gaugeGroup M, F.phaseClass d A w w₀ = logClass A (p γ) ∧
        δ = δ₀ + k γ := by
    by_cases h2 : ∃ w δ, Ref q w δ ∧ F.IsClear d A w
    · obtain ⟨w₀, δ₀, h2, h3⟩ := h2
      exact ⟨w₀, δ₀, fun _ => ⟨h3, fun w δ h hw => hR q w δ w₀ δ₀ h h2 hw h3⟩⟩
    · push Not at h2
      by_cases h3 : ∃ z, F.IsClear d A z
      · exact ⟨_, 0, fun _ => ⟨h3.choose_spec, fun w δ h hw => absurd hw (h2 w δ h)⟩⟩
      · exact ⟨0, 0, fun h => absurd h h3⟩
  choose w₀ δ₀ h2 using h2
  refine ⟨e, fun q z => δ₀ q + e (F.phaseClass d A z (w₀ q)), he,
    fun φ => ⟨?_, fun γ hγ => he' φ _ _ ⟨γ, hγ, rfl, rfl⟩⟩,
    fun q z w hz hw => ⟨fun δ hδ => ?_, fun γ hγ h3 => ?_⟩⟩
  · obtain ⟨_, γ, hγ, -, h3⟩ := hek φ
    exact ⟨γ, hγ, h3.symm⟩
  · obtain ⟨γ, hγ, h3, rfl⟩ := (h2 q ⟨z, hz⟩).2 w δ hδ hw
    have h4 := he' (F.phaseClass d A z w) _ _ ⟨γ, hγ, h3.symm, rfl⟩
    rw [mul_comm, phaseClass_mul_phaseClass hF hA0 hd1 hd hz hw (h2 q ⟨z, hz⟩).1] at h4
    linarith
  · have h4 := he' (F.phaseClass d A w (w₀ q)) _ _ ⟨γ, hγ, h3.symm, rfl⟩
    rw [phaseClass_mul_phaseClass hF hA0 hd1 hd hz hw (h2 q ⟨z, hz⟩).1] at h4
    linarith

end SeibergWitten.HeegaardPlug
