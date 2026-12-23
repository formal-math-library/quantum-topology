/-
Tori with nearly coinciding points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.TorusClass

/-!
# Tori with two and three points near a collision

The maps forgetting and relabelling points act on the classes of pointed tori, and nearby
parameters with a generic modulus or a generic point give the same class only in the evident ways.

## Main definitions

* `sectionFst`, `sectionSnd`: the sections gluing a three-pointed sphere at the first and at the
  second point.
* `collision₂`, `collision₃`: tori with points `ζ, 0` and `u, 0, -ζ`, continued by the sections
  to `ζ = 0`.

## Main results

* `forgetClass_torusClass`, `relabelMap_torusClass`, `torusClass_eq_of_affine`.
* `eventually_eq_of_torusClass_one`, `eventually_eq_of_torusClass_two`,
  `eventually_eq_of_torusClass_three`, `eventually_eq_or_eq_neg_of_torusClass_two`.
-/

open Filter Topology Set Function

noncomputable section

namespace StableMappingClass.Moduli

variable {n : ℕ} {τ τ' : ℂ} {a a' : Fin (n + 1) → ℂ}

/-- Multiplying and translating the points does not change the class. -/
theorem torusClass_eq_of_affine (h : IsAdmissibleTorus τ' a') {c : ℂ} (hc : MapsPeriods c τ τ')
    (v : ℂ) (ha : ∀ j, IsPeriod τ' (c * a j + v - a' j)) : torusClass τ a = torusClass τ' a' := by
  obtain ⟨C, hC⟩ := h.exists_isPointedTorus
  rw [torusClass_eq hC, torusClass_eq (hC.comp_affine hc v ha)]

/-- A translation preserves periods. -/
theorem mapsPeriods_one (τ : ℂ) : MapsPeriods 1 τ τ :=
  ⟨one_ne_zero, fun z => by rw [one_mul]⟩

/-- So does the sign. -/
theorem mapsPeriods_neg_one (τ : ℂ) : MapsPeriods (-1) τ τ :=
  ⟨by norm_num, fun z => by rw [neg_one_mul, isPeriod_neg_iff]⟩

/-- **Forgetting the last point.** -/
theorem forgetClass_torusClass (h : 2 < 2 * 1 + (n + 1)) {b : Fin (n + 2) → ℂ}
    (hb : IsAdmissibleTorus τ b) :
    forgetClass h (torusClass τ b) = torusClass τ (b ∘ Fin.castSucc) := by
  obtain ⟨C₁, h₁⟩ := hb.exists_isPointedTorus
  obtain ⟨C, hC⟩ := (show IsAdmissibleTorus τ (b ∘ Fin.castSucc) from
    ⟨hb.1, fun i j hij => Fin.castSucc_injective _ (hb.2 _ _ hij)⟩).exists_isPointedTorus
  rw [torusClass_eq h₁, torusClass_eq hC, forgetClass_eq h (h₁.isStabilisation hC)]

/-- **Relabelling.** -/
theorem relabelMap_torusClass (h : IsAdmissibleTorus τ a) (σ : Equiv.Perm (Fin (n + 1))) :
    relabelMap 1 σ (torusClass τ a) = torusClass τ (fun j => a (σ.symm j)) := by
  obtain ⟨C, hC⟩ := h.exists_isPointedTorus
  obtain ⟨D, hD, hDt⟩ := hC.relabel σ
  rw [torusClass_eq hC, hD, torusClass_eq hDt]

/-- Equal classes with a common mark at the origins differ by a multiplication. -/
theorem exists_mul_of_torusClass_eq (h : IsAdmissibleTorus τ a) (h' : IsAdmissibleTorus τ' a')
    (he : torusClass τ a = torusClass τ' a') {i : Fin (n + 1)} (hi : a i = 0) (hi' : a' i = 0) :
    ∃ c : ℂ, MapsPeriods c τ τ' ∧ ∀ j, IsPeriod τ' (c * a j - a' j) := by
  obtain ⟨C, hC⟩ := h.exists_isPointedTorus
  obtain ⟨C', hC'⟩ := h'.exists_isPointedTorus
  rw [torusClass_eq hC, torusClass_eq hC'] at he
  exact hC.exists_mul_of_mk_eq hC' he hi hi'

/-- One point is admissible. -/
theorem isAdmissibleTorus_one {x : ℂ} (h : 0 < τ.im) : IsAdmissibleTorus τ ![x] :=
  ⟨h, fun i j _ => Subsingleton.elim (α := Fin 1) i j⟩

/-- Two points are admissible when their difference is not a period. -/
theorem isAdmissibleTorus_two {u : ℂ} (h : 0 < τ.im) (hu : ¬IsPeriod τ u) :
    IsAdmissibleTorus τ ![u, 0] := by
  refine ⟨h, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd (by simpa [isPeriod_neg_iff] using hij) hu

/-- Three points are admissible when none of their differences is a period. -/
theorem isAdmissibleTorus_three {u w : ℂ} (h : 0 < τ.im) (hu : ¬IsPeriod τ u)
    (hw : ¬IsPeriod τ w) (huw : ¬IsPeriod τ (w - u)) : IsAdmissibleTorus τ ![u, 0, w] := by
  refine ⟨h, fun i j hij => ?_⟩
  have huw' : ¬IsPeriod τ (u - w) := fun h' => huw (by simpa using h'.neg)
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | exact absurd (by simpa [isPeriod_neg_iff] using hij) hu
      | exact absurd (by simpa [isPeriod_neg_iff] using hij) hw
      | exact absurd (by simpa using hij) huw
      | exact absurd (by simpa using hij) huw'

variable {τ₀ u₀ w₀ : ℂ}

/-- Short periods vanish near a given modulus. -/
theorem eventually_eq_zero_of_isPeriod (h₀ : 0 < τ₀.im) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (τ₀, 0), IsPeriod p.1 p.2 → p.2 = 0 := by
  filter_upwards [((continuous_norm.comp continuous_snd).tendsto' (τ₀, (0 : ℂ)) 0
      norm_zero).eventually_lt_const (lt_min one_pos (half_pos h₀)),
    ((Complex.continuous_im.comp continuous_fst).tendsto (τ₀, (0 : ℂ))).eventually_const_lt
      (show τ₀.im / 2 < τ₀.im by linarith)] with p h₁ h₂ hp
  exact hp.eq_zero_of_norm_lt (lt_min_iff.1 h₁).1 ((lt_min_iff.1 h₁).2.trans h₂)

/-- **One point**: near a generic modulus the class determines the modulus. -/
theorem eventually_eq_of_torusClass_one (h₀ : 0 < τ₀.im) (hgen : IsGenericModulus τ₀) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (τ₀, τ₀), torusClass p.1 ![0] = torusClass p.2 ![0] → p.2 = p.1 := by
  filter_upwards [eventually_eq_of_mapsPeriods h₀ hgen,
    ((Complex.continuous_im.comp continuous_fst).tendsto (τ₀, τ₀)).eventually_const_lt h₀,
    ((Complex.continuous_im.comp continuous_snd).tendsto (τ₀, τ₀)).eventually_const_lt h₀]
    with p hp h₁ h₂ he
  obtain ⟨c, hc, -⟩ := exists_mul_of_torusClass_eq (isAdmissibleTorus_one h₁)
    (isAdmissibleTorus_one h₂) he (i := 0) rfl rfl
  exact (hp c hc).2

/-- **Two points**: near a generic point the class determines the parameters. -/
theorem eventually_eq_of_torusClass_two (h₀ : 0 < τ₀.im) (hu : IsRigidPoint τ₀ u₀) :
    ∀ᶠ p : (ℂ × ℂ) × (ℂ × ℂ) in 𝓝 ((τ₀, u₀), (τ₀, u₀)),
      torusClass p.1.1 ![p.1.2, 0] = torusClass p.2.1 ![p.2.2, 0] → p.2 = p.1 := by
  have hev : ∀ᶠ q : ℂ × ℂ in 𝓝 (τ₀, u₀), 0 < q.1.im ∧ ¬IsPeriod q.1 q.2 :=
    isOpen_notPeriod.eventually_mem (show (τ₀, u₀) ∈ _ from ⟨h₀, hu.1⟩)
  filter_upwards [eventually_eq_one_of_mapsPeriods h₀ hu, (continuous_fst.tendsto _).eventually hev,
    (continuous_snd.tendsto _).eventually hev] with p hp h₁ h₂ he
  obtain ⟨c, hc, hcj⟩ := exists_mul_of_torusClass_eq (isAdmissibleTorus_two h₁.1 h₁.2)
    (isAdmissibleTorus_two h₂.1 h₂.2) he (i := 1) rfl rfl
  exact (hp c hc (hcj 0)).2

/-- **Three points**: near a generic second point the class determines the parameters. -/
theorem eventually_eq_of_torusClass_three (h₀ : 0 < τ₀.im) (hu : IsRigidPoint τ₀ u₀)
    (hw : ¬IsPeriod τ₀ w₀) (huw : ¬IsPeriod τ₀ (w₀ - u₀)) :
    ∀ᶠ p : (ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ) in 𝓝 ((τ₀, u₀, w₀), (τ₀, u₀, w₀)),
      torusClass p.1.1 ![p.1.2.1, 0, p.1.2.2] = torusClass p.2.1 ![p.2.2.1, 0, p.2.2.2] →
        p.2 = p.1 := by
  have hev : ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (τ₀, u₀, w₀),
      IsAdmissibleTorus q.1 ![q.2.1, 0, q.2.2] := by
    filter_upwards [((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto
        (τ₀, u₀, w₀)).eventually (isOpen_notPeriod.eventually_mem
          (show (τ₀, u₀) ∈ _ from ⟨h₀, hu.1⟩)),
      ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto
        (τ₀, u₀, w₀)).eventually (isOpen_notPeriod.eventually_mem
          (show (τ₀, w₀) ∈ _ from ⟨h₀, hw⟩)),
      ((continuous_fst.prodMk ((continuous_snd.comp continuous_snd).sub
        (continuous_fst.comp continuous_snd))).tendsto (τ₀, u₀, w₀)).eventually
          (isOpen_notPeriod.eventually_mem (show (τ₀, w₀ - u₀) ∈ _ from ⟨h₀, huw⟩))]
      with q h₁ h₂ h₃
    exact isAdmissibleTorus_three h₁.1 h₁.2 h₂.2 h₃.2
  have htwo : Tendsto (fun p : (ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ) => ((p.1.1, p.1.2.1), (p.2.1, p.2.2.1)))
      (𝓝 ((τ₀, u₀, w₀), (τ₀, u₀, w₀))) (𝓝 ((τ₀, u₀), (τ₀, u₀))) :=
    (by fun_prop : Continuous _).tendsto' _ _ rfl
  have hdiff : Tendsto (fun p : (ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ) => (p.2.1, p.1.2.2 - p.2.2.2))
      (𝓝 ((τ₀, u₀, w₀), (τ₀, u₀, w₀))) (𝓝 (τ₀, 0)) :=
    (by fun_prop : Continuous _).tendsto' _ _ (by simp)
  filter_upwards [htwo.eventually (eventually_eq_one_of_mapsPeriods h₀ hu),
    (continuous_fst.tendsto _).eventually hev, (continuous_snd.tendsto _).eventually hev,
    hdiff.eventually (eventually_eq_zero_of_isPeriod h₀)] with p hp h₁ h₂ hz he
  obtain ⟨c, hc, hcj⟩ := exists_mul_of_torusClass_eq h₁ h₂ he (i := 1) rfl rfl
  obtain ⟨rfl, h⟩ := hp c hc (hcj 0)
  have h2 : p.1.2.2 - p.2.2.2 = 0 := hz (by simpa using hcj 2)
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2 (sub_eq_zero.1 h2).symm)

/-- **Two nearby points** on a torus with generic modulus: the class determines the modulus and
the points up to sign. -/
theorem eventually_eq_or_eq_neg_of_torusClass_two (h₀ : 0 < τ₀.im) (hgen : IsGenericModulus τ₀) :
    ∀ᶠ p : (ℂ × ℂ) × (ℂ × ℂ) in 𝓝 ((τ₀, 0), (τ₀, 0)), p.1.2 ≠ 0 → p.2.2 ≠ 0 →
      torusClass p.1.1 ![p.1.2, 0] = torusClass p.2.1 ![p.2.2, 0] →
        p.2.1 = p.1.1 ∧ (p.2.2 = p.1.2 ∨ p.2.2 = -p.1.2) := by
  have hmod : Tendsto (fun p : (ℂ × ℂ) × (ℂ × ℂ) => (p.1.1, p.2.1))
      (𝓝 ((τ₀, 0), (τ₀, 0))) (𝓝 (τ₀, τ₀)) := (by fun_prop : Continuous _).tendsto' _ _ rfl
  have him : ∀ᶠ q : ℂ × ℂ in 𝓝 (τ₀, 0), 0 < q.1.im :=
    ((Complex.continuous_im.comp continuous_fst).tendsto _).eventually_const_lt h₀
  have hs : ∀ e : ℂ, Tendsto (fun p : (ℂ × ℂ) × (ℂ × ℂ) => (p.2.1, e * p.1.2 - p.2.2))
      (𝓝 ((τ₀, 0), (τ₀, 0))) (𝓝 (τ₀, 0)) := fun e =>
    (by fun_prop : Continuous _).tendsto' _ _ (by simp)
  filter_upwards [hmod.eventually (eventually_eq_of_mapsPeriods h₀ hgen),
    (continuous_fst.tendsto _).eventually (eventually_eq_zero_of_isPeriod h₀),
    (continuous_snd.tendsto _).eventually (eventually_eq_zero_of_isPeriod h₀),
    (continuous_fst.tendsto _).eventually him, (continuous_snd.tendsto _).eventually him,
    (hs 1).eventually (eventually_eq_zero_of_isPeriod h₀),
    (hs (-1)).eventually (eventually_eq_zero_of_isPeriod h₀)]
    with p hp hz₁ hz₂ h₁ h₂ hp₁ hp₂ hne₁ hne₂ he
  obtain ⟨c, hc, hcj⟩ := exists_mul_of_torusClass_eq
    (isAdmissibleTorus_two h₁ fun h => hne₁ (hz₁ h))
    (isAdmissibleTorus_two h₂ fun h => hne₂ (hz₂ h)) he (i := 1) rfl rfl
  obtain ⟨hc', hττ⟩ := hp c hc
  refine ⟨hττ, ?_⟩
  have h0 := hcj 0
  simp only [Matrix.cons_val_zero] at h0
  rcases hc' with rfl | rfl
  · exact Or.inl (by linear_combination -(hp₁ h0))
  · exact Or.inr (by linear_combination -(hp₂ h0))

/-- The section gluing a sphere at the point. -/
def sectionFst (B : StableNodalCurve 0 3) :
    C(StableNodalCurve.Moduli 1 1, StableNodalCurve.Moduli 1 2) :=
  (glueSepMap (g₁ := 1) (n₁ := 0) (g₂ := 0) (n₂ := 2) (Nat.add_zero 1) rfl).comp
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (StableNodalCurve.Moduli.mk B)))

/-- The section gluing a sphere at the second point. -/
def sectionSnd (B : StableNodalCurve 0 3) :
    C(StableNodalCurve.Moduli 1 2, StableNodalCurve.Moduli 1 3) :=
  (glueSepMap (g₁ := 1) (n₁ := 1) (g₂ := 0) (n₂ := 2) (Nat.add_zero 1) rfl).comp
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (StableNodalCurve.Moduli.mk B)))

/-- The torus with the points `ζ, 0` at `(ζ, τ)`, the first section at `ζ = 0`. -/
def collision₂ (B : StableNodalCurve 0 3) (v : Fin 2 → ℂ) : StableNodalCurve.Moduli 1 2 :=
  if v 0 = 0 then sectionFst B (torusClass (v 1) ![0]) else torusClass (v 1) ![v 0, 0]

/-- The torus with the points `u, 0, -ζ` at `(ζ, τ, u)`, the second section at `ζ = 0`. -/
def collision₃ (B : StableNodalCurve 0 3) (v : Fin 3 → ℂ) : StableNodalCurve.Moduli 1 3 :=
  if v 0 = 0 then sectionSnd B (torusClass (v 1) ![v 2, 0])
  else torusClass (v 1) ![v 2, 0, -v 0]

end StableMappingClass.Moduli
