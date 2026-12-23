/-
The derivation of the integral of a form against fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.BoundaryField
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.Integrals
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.FunctionDerivation
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.KernelLeibniz

/-!
# The Leibniz rule under the integral

The derivation of the fields, on the integral of a form on configurations against fields, is up to
signs the integral of the differential of the product minus that of the product with the
differential of the form.  Stokes' theorem gives the former.

## Main definitions

* `QuantisationTheory.BVBFV.placedProduct`: the product of a form with fields at given points.

## Main results

* `QuantisationTheory.BVBFV.integral_kernelDifferential_placedProduct`: the Leibniz rule.
* `QuantisationTheory.BVBFV.functionDerivation_placedValue_add`: the derivation.

This file contains lemmas and auxiliary definitions only.
-/

open Function MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

section Signs

variable {k : ℕ}

/-- The exponents of the signs in the derivation. -/
theorem derivation_exponent (g : Fin k → ℤ) (q : Fin k → ℕ) (M e : ℕ) (a : Fin k) :
    ∑ b ∈ Finset.univ.filter (· < a), (g b - q b) +
        (∑ b, (g b - (q b + if b = a then 1 else 0 : ℕ)) *
          ((M + e + ∑ x ∈ Finset.univ.filter (· < b), (q x + if x = a then 1 else 0) : ℕ) : ℤ) +
        (g a - q a)) =
      ∑ b, (g b - q b) * ((M + (e + 1) + ∑ x ∈ Finset.univ.filter (· < b), q x : ℕ) : ℤ) -
        ((M + e + ∑ x ∈ Finset.univ.filter (· < a), q x : ℕ) : ℤ) := by
  set v : Fin k → ℤ := fun b => ((M + e + ∑ x ∈ Finset.univ.filter (· < b), q x : ℕ) : ℤ)
  have h1 : ∀ b, (g b - (q b + if b = a then 1 else 0 : ℕ)) *
      ((M + e + ∑ x ∈ Finset.univ.filter (· < b), (q x + if x = a then 1 else 0) : ℕ) : ℤ) =
      (g b - q b) * v b + (if a < b then g b - q b else 0) - if b = a then v b else 0 := fun b => by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
    split_ifs with h h' h'
    · exact absurd (h ▸ h') (lt_irrefl a)
    all_goals push_cast; ring
  have h2 : ∀ b,
      (g b - q b) * ((M + (e + 1) + ∑ x ∈ Finset.univ.filter (· < b), q x : ℕ) : ℤ) =
      (g b - q b) * v b + ((if b < a then g b - q b else 0) + (if b = a then g b - q b else 0) +
        if a < b then g b - q b else 0) := fun b => by
    have h : g b - q b = (if b < a then g b - q b else 0) + (if b = a then g b - q b else 0) +
        if a < b then g b - q b else 0 := by
      rcases lt_trichotomy b a with h | h | h
      · simp [h, h.ne, h.not_gt]
      · simp [h]
      · simp [h, h.ne', h.not_gt]
    rw [← h]
    simp only [v]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_congr rfl fun b _ => h2 b, Finset.sum_filter]
  simp only [Finset.sum_sub_distrib (fun b => _ + _), Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  change _ = _ - v a
  ring

/-- Signs from equal exponents. -/
theorem mul_sign_eq {x y r u : ℤ} {v : ℕ} (h : x + (y + r) = u - v) (I : ℂ) :
    ((x.negOnePow : ℤ) : ℂ) * (((y.negOnePow : ℤ) : ℂ) * (((r.negOnePow : ℤ) : ℂ) * I)) =
      ((u.negOnePow : ℤ) : ℂ) * ((-1) ^ v * I) := by
  have hv : ((-1) ^ v * (-1) ^ v : ℂ) = 1 := by rw [← mul_pow]; simp
  rw [show u = x + (y + r) + v by omega, Int.negOnePow_add _ (v : ℤ), Int.negOnePow_add x,
    Int.negOnePow_add y]
  simp only [Units.val_mul, Int.cast_mul, Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  linear_combination
    -((x.negOnePow : ℤ) : ℂ) * ((y.negOnePow : ℤ) : ℂ) * ((r.negOnePow : ℤ) : ℂ) * I * hv

/-- A product with one of the fields replaced by a multiple. -/
theorem wedgeValue_update_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (κ : HomForm V)
    (f : Fin k → HomForm V) (a : Fin k) {e : ℕ} (s : ℝ) (α : V [⋀^Fin e]→L[ℝ] ℝ) {l : ℕ}
    (w : Fin l → V) : wedgeValue (κ :: List.ofFn (update f a ⟨e, s • α⟩)) w =
      s * wedgeValue (κ :: List.ofFn (update f a ⟨e, α⟩)) w := by
  have hset : ∀ x, List.ofFn (update f a x) =
      (List.ofFn f).take a ++ x :: (List.ofFn f).drop (a + 1) := fun x => by
    have h : List.ofFn (update f a x) = (List.ofFn f).set a x := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn, update_apply]
      exact if_congr (by rw [Fin.ext_iff]; exact eq_comm) rfl rfl
    rw [h, List.set_eq_take_append_cons_drop, if_pos (by simp)]
  rw [hset, hset, ← List.cons_append, wedgeValue_smul]
  rfl

end Signs

variable {n m d k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The product of a form on configurations with fields at given points, in one degree. -/
def placedProduct (D : ℕ) (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (p : Fin k → Fin m)
    {q : Fin k → ℕ} (β : ∀ a, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q a)]→L[ℝ] ℝ) (y : Fin m → N) :
    PowerVector n m [⋀^Fin D]→L[ℝ] ℝ :=
  wedgeForm D (⟨d, γ y⟩ :: List.ofFn fun a => ⟨q a, pointForm (p a) (β a) y⟩)

omit [IsManifold (𝓡 n) ∞ N] in
/-- The product as a product of a list of forms on configurations. -/
theorem placedProduct_eq (D : ℕ) (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ)
    (p : Fin k → Fin m) {q : Fin k → ℕ}
    (β : ∀ a, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q a)]→L[ℝ] ℝ) :
    placedProduct D γ p β = fun y => wedgeForm D ((⟨d, γ⟩ :: List.ofFn fun a =>
      (⟨q a, pointForm (p a) (β a)⟩ : Σ d, (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ)).map
        fun a => ⟨a.1, a.2 y⟩) :=
  funext fun y => by
    rw [List.map_cons, List.map_ofFn]
    rfl

omit [IsManifold (𝓡 n) ∞ N] in
/-- The product vanishes where the form does. -/
theorem placedProduct_eq_zero {D : ℕ} {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}
    (p : Fin k → Fin m) {q : Fin k → ℕ}
    (β : ∀ a, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q a)]→L[ℝ] ℝ) {y : Fin m → N} (h : γ y = 0) :
    placedProduct D γ p β y = 0 := by
  ext v
  rw [placedProduct, wedgeForm_apply]
  exact wedgeValue_eq_zero_of_mem (q := d) (by simp [h]) _

variable [T2Space N] [CompactSpace N]

/-- The product of a form with logarithmic corners with smooth fields has logarithmic corners. -/
theorem isLogForm_placedProduct (D : ℕ) {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}
    (hγ : IsLogForm γ) (p : Fin k → Fin m) {q : Fin k → ℕ}
    {β : ∀ a, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q a)]→L[ℝ] ℝ}
    (hβ : ∀ a, Manifold.IsSmoothForm (𝓡 n) (β a)) : IsLogForm (placedProduct D γ p β) := by
  rw [placedProduct_eq]
  refine isLogForm_wedgeForm _ (fun a ha => ?_) D
  rcases List.mem_cons.1 ha with rfl | ha
  · exact hγ
  · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 ha
    exact isLogForm_pointForm _ (hβ b)

/-- Integrability of a sum with an integrable summand. -/
theorem isConfigurationIntegrable_add_iff {oN : Manifold.Orientation (𝓡 n) N}
    {F F' : (Fin 0 → Empty) → (Fin m → N) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ}
    (h : IsConfigurationIntegrable (emptyOrientation n) oN F') :
    IsConfigurationIntegrable (emptyOrientation n) oN (fun x y w => F x y w + F' x y w) ↔
      IsConfigurationIntegrable (emptyOrientation n) oN F := by
  have hadd : ∀ {G G' H : (Fin 0 → Empty) → (Fin m → N) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ},
      IsConfigurationIntegrable (emptyOrientation n) oN G →
      IsConfigurationIntegrable (emptyOrientation n) oN G' →
      (∀ x y w, H x y w = G x y w + G' x y w) →
      IsConfigurationIntegrable (emptyOrientation n) oN H := by
    intro G G' H hG hG' hH
    have hb : ∀ b ∈ (Finset.univ : Finset Bool), IsConfigurationIntegrable (emptyOrientation n) oN
        fun x y w => bif b then G x y w else G' x y w := fun b _ => by
      cases b
      exacts [hG', hG]
    have hs : H = fun x y w => ∑ b : Bool, bif b then G x y w else G' x y w := by
      funext x y w
      exact (hH x y w).trans (by simp [Fintype.sum_bool])
    rw [hs]
    exact (configurationIntegral_finsetSum Finset.univ _ hb).1
  exact ⟨fun hs => hadd hs (h.mul_left (-1)) fun x y w => by ring,
    fun hF => hadd hF h fun _ _ _ => rfl⟩

/-- **The Leibniz rule under the integral.** -/
theorem integral_kernelDifferential_placedProduct (oN : Manifold.Orientation (𝓡 n) N)
    {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hγ : IsLogForm γ) (p : Fin k → Fin m)
    {q : Fin k → ℕ} {β : ∀ a, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q a)]→L[ℝ] ℝ}
    (hβ : ∀ a, Manifold.IsSmoothForm (𝓡 n) (β a)) {D : ℕ} (hd : d + ∑ a, q a = D)
    (hD : D + 1 = 0 * (n + 1) + m * n) :
    (IsConfigurationIntegrable (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y
        (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
      ((kernelDifferential (placedProduct D γ p β) y fun r => (w (Fin.cast hD r)).2 : ℝ) : ℂ)) ↔
      IsConfigurationIntegrable (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y
        (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
      ((wedgeValue (⟨d + 1, kernelDifferential γ y⟩ :: List.ofFn fun a =>
        (⟨q a, pointForm (p a) (β a) y⟩ : HomForm (PowerVector n m))) fun r => (w r).2 : ℝ) : ℂ))) ∧
    (IsConfigurationIntegrable (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y
        (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
      ((wedgeValue (⟨d + 1, kernelDifferential γ y⟩ :: List.ofFn fun a =>
        (⟨q a, pointForm (p a) (β a) y⟩ : HomForm (PowerVector n m))) fun r => (w r).2 : ℝ) : ℂ)) →
    configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
        ((kernelDifferential (placedProduct D γ p β) y fun r => (w (Fin.cast hD r)).2 : ℝ) : ℂ)) =
      configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
        ((wedgeValue (⟨d + 1, kernelDifferential γ y⟩ :: List.ofFn fun a =>
          (⟨q a, pointForm (p a) (β a) y⟩ : HomForm (PowerVector n m)))
            fun r => (w r).2 : ℝ) : ℂ)) +
      ∑ a, (-1) ^ (d + ∑ b ∈ Finset.univ.filter (fun b => b < a), q b) *
        configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
          ((wedgeValue (⟨d, γ y⟩ :: List.ofFn (update (fun b =>
            (⟨q b, pointForm (p b) (β b) y⟩ : HomForm (PowerVector n m))) a
              ⟨q a + 1, pointForm (p a) (Manifold.extDeriv (𝓡 n) (β a)) y⟩)) fun r => (w r).2 : ℝ) :
                ℂ))) := by
  set F : Fin k → Σ d, (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ :=
    fun a => ⟨q a, pointForm (p a) (β a)⟩
  have hF : ∀ a, IsLogForm (F a).2 := fun a => isLogForm_pointForm _ (hβ a)
  -- the product with one field differentiated
  set B : Fin k → (Fin 0 → Empty) → (Fin m → N) →
      (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ := fun a _ y w =>
    ((wedgeValue (⟨d, γ y⟩ :: List.ofFn (update (fun b =>
      (⟨q b, pointForm (p b) (β b) y⟩ : HomForm (PowerVector n m))) a
        ⟨q a + 1, pointForm (p a) (Manifold.extDeriv (𝓡 n) (β a)) y⟩)) fun r => (w r).2 : ℝ) : ℂ)
  have hB : ∀ a ∈ Finset.univ, IsConfigurationIntegrable (emptyOrientation n) oN fun x y w =>
      (-1) ^ (d + ∑ b ∈ Finset.univ.filter (fun b => b < a), q b) * B a x y w := fun a _ => by
    have h := isConfigurationIntegrable_wedgeValue oN (⟨d, γ⟩ :: List.ofFn (update F a
      ⟨q a + 1, pointForm (p a) (Manifold.extDeriv (𝓡 n) (β a))⟩)) fun b hb => by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hγ
        · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hb
          by_cases hba : b = a
          · subst hba
            rw [update_self]
            exact isLogForm_pointForm _ (hβ b).extDeriv
          · rw [update_of_ne hba]
            exact hF b
    simp only [List.map_cons, List.map_ofFn, comp_update] at h
    exact h.mul_left _
  obtain ⟨hsum, hval⟩ := configurationIntegral_finsetSum Finset.univ _ hB
  obtain ⟨hi, hv⟩ := configurationIntegral_congr (oM := emptyOrientation n) (oN := oN)
    (F := fun (_ : Fin 0 → Empty) y (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
      ((kernelDifferential (placedProduct D γ p β) y fun r => (w (Fin.cast hD r)).2 : ℝ) : ℂ))
    (F' := fun x y w => ((wedgeValue (⟨d + 1, kernelDifferential γ y⟩ :: List.ofFn fun a =>
        (⟨q a, pointForm (p a) (β a) y⟩ : HomForm (PowerVector n m))) fun r => (w r).2 : ℝ) : ℂ) +
      ∑ a, (-1) ^ (d + ∑ b ∈ Finset.univ.filter (fun b => b < a), q b) * B a x y w)
    fun x y _ hy _ w => by
      have hs : ∀ {e : ℕ} {η : (Fin m → N) → PowerVector n m [⋀^Fin e]→L[ℝ] ℝ}, IsLogForm η →
          DifferentiableAt ℝ (kernelReading η y) fun v => extChartAt (𝓡 n) (y v) (y v) :=
        fun {e η} hη => ((isSmooth_formTerm_iff.1 hη.1 y).contDiffAt
          ((isOpen_distinctCoordinates y).mem_nhds (mem_distinctCoordinates hy))).differentiableAt
            (by simp)
      have h := kernelDifferential_wedgeForm_cons (hs hγ) (fun a => hs (hF a)) hd
        fun a => (w (Fin.cast hD a)).2
      have hc : ∀ l : List (HomForm (PowerVector n m)), wedgeValue l (fun r => (w r).2) =
          wedgeValue l fun a => (w (Fin.cast hD a)).2 := fun l => wedgeValue_congr_cast l hD _
      simp only [B, hc]
      rw [placedProduct_eq, h]
      push_cast
      refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
      rw [show kernelDifferential (F a).2 y = pointForm (p a) (Manifold.extDeriv (𝓡 n) (β a)) y from
        kernelDifferential_pointForm (p a) (hβ a) y]
  refine ⟨hi.trans (isConfigurationIntegrable_add_iff hsum), fun hA => ?_⟩
  rw [hv, configurationIntegral_add hA hsum, hval]
  exact congrArg _ (Finset.sum_congr rfl fun a _ =>
    _root_.BVBFV.configurationIntegral_mul_left _ _ _ (B a))

variable {ι : Type} {aPart : Set N} {c : Fin k → WordKind ι} {oN : Manifold.Orientation (𝓡 n) N}

omit [T2Space N] [CompactSpace N] in
/-- The degrees of the fields with one of them raised. -/
theorem fst_update_field (q : Fin k → ℕ) (β : ∀ b, KindForms n N aPart ((c b).inDegree (q b)))
    (a : Fin k) (α : KindForms n N aPart ((c a).inDegree (q a + 1))) (b : Fin k) :
    (update (fun b => (⟨q b, β b⟩ : Σ p, KindForms n N aPart ((c b).inDegree p))) a
      ⟨q a + 1, α⟩ b).1 = q b + if b = a then 1 else 0 := by
  by_cases h : b = a
  · subst h
    rw [update_self, if_pos rfl]
  · rw [update_of_ne h, if_neg h, add_zero]

/-- The derivation is zero unless the degrees add up. -/
theorem functionDerivation_placedValue_of_degree_ne
    (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (p : Fin k → Fin m) {q : Fin k → ℕ}
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) (hd : d + 1 + ∑ a, q a ≠ m * n) :
    functionDerivation (placedValue oN p γ c) q β = 0 := by
  refine Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_
  refine placedValue_eq_zero_of_degree_ne _ _ _ _ _ fun h => hd ?_
  simp only [fst_update_field, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h
  omega

/-- **The derivation of the integral of a form against fields.** -/
theorem functionDerivation_placedValue_add (hA : IsClopen aPart)
    {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hγ : IsLogForm γ)
    (p : Fin k → Fin m) {q : Fin k → ℕ} {β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))}
    {D : ℕ} (hd : d + ∑ a, q a = D) (hD : D + 1 = 0 * (n + 1) + m * n)
    (hI : IsConfigurationIntegrable (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y
        (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
      ((wedgeValue (⟨d + 1, kernelDifferential γ y⟩ :: List.ofFn fun a =>
        (⟨q a, pointForm (p a) (β a).1 y⟩ : HomForm (PowerVector n m)))
          fun r => (w r).2 : ℝ) : ℂ))) :
    functionDerivation (placedValue oN p γ c) q β +
        (-1) ^ (m * n) * placedValue oN p (kernelDifferential γ) c q β =
      (-1) ^ (m * n) * (((((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) *
        ((m * n + (d + 1) + ∑ b ∈ Finset.univ.filter (fun b => b < a), q b : ℕ) : ℤ)).negOnePow :
          ℤˣ) : ℤ) : ℂ) * configurationIntegral (emptyOrientation n) oN
            (fun (_ : Fin 0 → Empty) y w =>
              ((kernelDifferential (placedProduct D γ p fun a => (β a).1) y
                fun r => (w (Fin.cast hD r)).2 : ℝ) : ℂ))) := by
  have h := (integral_kernelDifferential_placedProduct oN hγ p (q := q) (fun a => (β a).2.1) hd
    hD).2 hI
  rw [show configurationIntegral _ _ (fun _ y w => ((kernelDifferential _ y _ : ℝ) : ℂ)) = _ from h,
    placedValue]
  refine Eq.trans (congrArg (· + _) ?_) ((add_comm _ _).trans
    ((mul_add _ _ _).symm.trans (congrArg _ (mul_add _ _ _).symm)))
  rw [functionDerivation, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [replaceField, placedValue]
  simp only [fst_update_field]
  set r := compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)
  have hclosed : IsClosed (bif (c a).1 then aPart else aPartᶜ) := by
    cases (c a).1
    exacts [hA.compl.1, hA.1]
  have hlist : ∀ y : Fin m → N, (List.ofFn fun b => (⟨(update (fun b => (⟨q b, β b⟩ :
      Σ p, KindForms n N aPart ((c b).inDegree p))) a ⟨q a + 1, signedDerivative
        (bif (c a).1 then aPart else aPartᶜ) r (q a) (β a)⟩ b).1, pointForm (p b) (update (fun b =>
          (⟨q b, β b⟩ : Σ p, KindForms n N aPart ((c b).inDegree p))) a ⟨q a + 1, signedDerivative
            (bif (c a).1 then aPart else aPartᶜ) r (q a) (β a)⟩ b).2.1 y⟩ :
              HomForm (PowerVector n m))) =
      List.ofFn (update (fun b => (⟨q b, pointForm (p b) (β b).1 y⟩ : HomForm (PowerVector n m))) a
        ⟨q a + 1, (((r.negOnePow : ℤˣ) : ℤ) : ℝ) •
          pointForm (p a) (Manifold.extDeriv (𝓡 n) (β a).1) y⟩) :=
    fun y => by
      refine congrArg List.ofFn (funext fun b => ?_)
      refine (apply_update (fun b (x : Σ p, KindForms n N aPart ((c b).inDegree p)) =>
        (⟨x.1, pointForm (p b) x.2.1 y⟩ : HomForm (PowerVector n m))) _ a _ b).trans ?_
      refine congrArg (fun x => update (fun b => (⟨q b, pointForm (p b) (β b).1 y⟩ :
        HomForm (PowerVector n m))) a x b) (congrArg (Sigma.mk (q a + 1)) ?_)
      rw [pointForm, signedDerivative_apply hclosed]
      rfl
  simp only [hlist, wedgeValue_update_smul, Complex.ofReal_mul]
  rw [_root_.BVBFV.configurationIntegral_mul_left]
  have hsign := derivation_exponent (fun b => compositeDegree n (c b).1 (c b).2.1.length) q
    (m * n) d a
  refine (mul_sign_eq hsign _).trans ?_
  rw [add_assoc (m * n) d, pow_add]
  ring

end QuantisationTheory.BVBFV

end
