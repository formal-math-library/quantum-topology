/-
Regular functionals as integrals over products of configuration spaces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.PlacedTerms
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.ProductSmooth

/-!
# Integrals over the configurations of two parts

A closed manifold is the union of a part for the fields `𝔸` and a part for the fields `𝔹`.  The
regular functionals are the combinations of integrals over products of the configuration spaces of
the two parts, in which the fields `𝔸` sit at points of the first and the fields `𝔹` at points of
the second part.

## Main definitions

* `QuantisationTheory.BVBFV.ProductTerm`: a summand, as an integral over the product.

## Main results

* `QuantisationTheory.BVBFV.exists_placedValue_product`: **an integral over all configurations**.
* `QuantisationTheory.BVBFV.isConfigurationSum_iff_productTerm`: **regular functionals**.
-/

open Function Set
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m l d k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- The integral is additive in smooth forms. -/
theorem placedValue_sum {α : Type*} (s : Finset α) (place : Fin k → Fin m)
    {κ : α → (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}
    (hκ : ∀ a, IsSmoothOnCompactification (κ a)) (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    placedValue oN place (∑ a ∈ s, κ a) c q β = ∑ a ∈ s, placedValue oN place (κ a) c q β := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using placedValue_zero place c q β
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact congrFun₂ (placedValue_add place (isLogForm_of_isSmoothOnCompactification (hκ a))
      (isFreeForm_sum (oN := oN) s fun a _ => .smooth (hκ a)).isLogForm c) q β

/-- The form `κ` where exactly the points in `A` lie in `aPart`, and zero elsewhere. -/
def sideForm (aPart : Set N) (A : Finset (Fin m))
    (κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (y : Fin m → N) :
    PowerVector n m [⋀^Fin d]→L[ℝ] ℝ :=
  open Classical in if ∀ i, y i ∈ aPart ↔ i ∈ A then κ y else 0

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- It is smooth if `κ` is. -/
theorem isSmoothOnCompactification_sideForm (hA : IsClopen aPart) (A : Finset (Fin m))
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hκ : IsSmoothOnCompactification κ) :
    IsSmoothOnCompactification (sideForm aPart A κ) := by
  intro D ε h₁ h₂ h₃
  obtain ⟨Θ, hΘ, hv⟩ := hκ D ε h₁ h₂ h₃
  obtain ⟨φ, hφ, hφv⟩ := exists_contDiff_eq_indicator hA h₁.continuous h₂.injective (· ∈ A)
  refine ⟨fun z => φ z • Θ z, hφ.smul hΘ, fun y hy w => ?_⟩
  change _ = φ (blowupMap (ε ∘ y)) * blowupPullback ε Θ y w
  by_cases h : ∀ i, y i ∈ aPart ↔ i ∈ A
  · rw [sideForm, if_pos h, (hφv y).1 h, one_mul, hv y hy]
  · rw [sideForm, if_neg h, (hφv y).2 h, zero_mul]
    rfl

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- A form is the sum of these parts. -/
theorem sum_sideForm (aPart : Set N) (κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) :
    ∑ A, sideForm aPart A κ = κ := by
  classical
  funext y
  rw [Finset.sum_apply, Fintype.sum_eq_single (Finset.univ.filter fun i => y i ∈ aPart)]
  · rw [sideForm, if_pos fun i => by simp]
  · intro A hA
    rw [sideForm, if_neg fun h => hA ?_]
    ext i
    simp [h i]

/-- The integral is zero if at each configuration the form or a field at its point vanishes. -/
theorem placedValue_eq_zero {place : Fin k → Fin m}
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} {c : Fin k → WordKind ι} {q : Fin k → ℕ}
    {β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))}
    (h : ∀ y, κ y = 0 ∨ ∃ a, (β a).1 (y (place a)) = 0) : placedValue oN place κ c q β = 0 := by
  refine mul_eq_zero_of_right _ (Eq.trans (congrArg _ (show _ = 0 from funext fun x =>
    funext fun y => funext fun w => Complex.ofReal_eq_zero.2 ?_)) ?_)
  · rcases h y with h0 | ⟨a, h0⟩
    · exact wedgeValue_eq_zero_of_mem (List.mem_cons.2 (.inl (by rw [h0]))) _
    · refine wedgeValue_eq_zero_of_mem (q := q a)
        (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨a, congrArg (Sigma.mk (q a)) ?_⟩)) _
      rw [pointForm, h0]
      rfl
  · simp [configurationIntegral, configurationIntegrand]

omit [T2Space N] [CompactSpace N] in
/-- A field vanishes at the points of the other part. -/
theorem apply_eq_zero_of_side {c : Fin k → WordKind ι} {q : Fin k → ℕ}
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) {a : Fin k} {y : N}
    (h : ¬(y ∈ aPart ↔ (c a).1 = true)) : (β a).1 y = 0 := by
  refine (β a).2.2 _ fun hy => h ?_
  cases hc : (c a).1 <;> simpa [WordKind.inDegree, hc] using hy

/-- The part of a form at configurations whose points lie on the wrong sides does not count. -/
theorem placedValue_sideForm_eq_zero {A : Finset (Fin m)} {place : Fin k → Fin m}
    {c : Fin k → WordKind ι} (h : ¬∀ a, place a ∈ A ↔ (c a).1 = true)
    (κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    placedValue oN place (sideForm aPart A κ) c q β = 0 := by
  refine placedValue_eq_zero fun y => ?_
  by_cases hy : ∀ i, y i ∈ aPart ↔ i ∈ A
  · obtain ⟨a, ha⟩ := not_forall.1 h
    exact .inr ⟨a, apply_eq_zero_of_side β fun h => ha ((hy _).symm.trans h)⟩
  · exact .inl (if_neg hy)

/-- The points may be renumbered, with one sign for all fields. -/
theorem exists_placedValue_renumber (e : Fin l ≃ Fin m) (place : Fin k → Fin m)
    (κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) : ∃ u : ℝ, ∀ c : Fin k → WordKind ι,
      placedValue (aPart := aPart) oN place κ c =
        placedValue oN (e.symm ∘ place) (u • pointsPullback e.symm κ) c := by
  obtain rfl : l = m := by simpa using Fintype.card_congr e
  refine ⟨_, fun c => Eq.trans ?_ (placedValue_comp e (e.symm ∘ place) κ c)⟩
  rw [← comp_assoc, e.self_comp_symm, id_comp]

/-- **An integral over all configurations** is a finite sum of integrals over products of
configuration spaces of the two parts, in which the fields `𝔸` sit at points of the first part and
the fields `𝔹` at points of the second. -/
theorem exists_placedValue_product (hA : IsClopen aPart) (place : Fin k → Fin m) (s : Fin k → Bool)
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hκ : IsSmoothOnCompactification κ) :
    ∃ (J : Type) (_ : Fintype J) (m₁ m₂ : J → ℕ) (p : ∀ j, Fin k → Fin (m₁ j + m₂ j))
      (L : ∀ j, (Fin (m₁ j) → N) → (Fin (m₂ j) → N) →
        (PowerVector n (m₁ j) × PowerVector n (m₂ j)) [⋀^Fin d]→L[ℝ] ℝ),
      (∀ j, IsSmoothOnProduct aPart (L j)) ∧ (∀ j a, (p j a : ℕ) < m₁ j ↔ s a = true) ∧
      ∀ c : Fin k → WordKind ι, (∀ a, (c a).1 = s a) → ∀ q β,
        placedValue (aPart := aPart) oN place κ c q β =
          ∑ j, placedValue oN (p j) (joinedForm aPart (L j)) c q β := by
  classical
  let J := {A : Finset (Fin m) // ∀ a, place a ∈ A ↔ s a = true}
  let e : ∀ A : J, Fin (A.1.card + A.1ᶜ.card) ≃ Fin m := fun A =>
    finSumFinEquiv.symm.trans (finSumEquivOfFinset rfl rfl)
  have he : ∀ (A : J) i, e A i ∈ A.1 ↔ (i : ℕ) < A.1.card := fun A i => by
    refine i.addCases (fun i => ?_) fun i => ?_
    · simp [e]
    · simpa [e] using Finset.mem_compl.1 (Finset.orderEmbOfFin_mem A.1ᶜ rfl i)
  choose u hu using fun A : J => exists_placedValue_renumber (ι := ι) (aPart := aPart) (oN := oN)
    (e A) place (sideForm aPart A.1 κ)
  set δ : ∀ A : J, (Fin (A.1.card + A.1ᶜ.card) → N) →
      PowerVector n (A.1.card + A.1ᶜ.card) [⋀^Fin d]→L[ℝ] ℝ := fun A =>
    u A • pointsPullback (e A).symm (sideForm aPart A.1 κ)
  have hδ : ∀ A, IsSmoothOnCompactification (δ A) := fun A =>
    isSmoothOnCompactification_smul _ (isSmoothOnCompactification_pointsPullback
      (e A).symm.injective (isSmoothOnCompactification_sideForm hA A.1 hκ))
  refine ⟨J, inferInstance, fun A => A.1.card, fun A => A.1ᶜ.card, fun A => (e A).symm ∘ place,
    _, fun A => isSmoothOnProduct_append hA (hδ A), fun A a => ?_, fun c hc q β => ?_⟩
  · exact (he A _).symm.trans (by simpa using A.2 a)
  · have hj : ∀ A : J, placedValue oN place (sideForm aPart A.1 κ) c q β =
        placedValue oN ((e A).symm ∘ place) (joinedForm aPart fun y z =>
          (δ A (Fin.append y z)).compContinuousLinearMap (appendCLM _ _ _)) c q β := fun A => by
      rw [hu, joinedForm_restrict fun y hy => ?_]
      have h0 : sideForm aPart A.1 κ (y ∘ (e A).symm) = 0 := if_neg fun h => hy fun i => by
        simpa [← he] using h (e A i)
      change u A • (sideForm aPart A.1 κ (y ∘ (e A).symm)).compContinuousLinearMap _ = 0
      rw [h0]
      exact smul_zero _
    have h0 : ∀ A : Finset (Fin m), placedValue oN place (sideForm aPart A κ) c q β ≠ 0 →
        ∀ a, place a ∈ A ↔ s a = true := fun A hne => not_not.1 fun h =>
      hne (placedValue_sideForm_eq_zero (by simpa only [hc] using h) κ q β)
    conv_lhs => rw [← sum_sideForm aPart κ]
    rw [placedValue_sum _ _ fun A => isSmoothOnCompactification_sideForm hA A hκ,
      ← Finset.sum_filter_of_ne fun A _ => h0 A,
      Finset.sum_subtype _ (p := fun A => ∀ a, place a ∈ A ↔ s a = true) fun A => by simp]
    exact Finset.sum_congr rfl fun A _ => hj A

variable (n N aPart) in
/-- **A summand of a regular functional as an integral over a product of configuration spaces**: a
coefficient, some points of the part `aPart`, on which the fields `𝔸` live, and some points of the
other part, on which the fields `𝔹` live, the point at which each field sits, and a smooth form on
the product of the compactified configuration spaces.  The field number `a` is a field `𝔸` if `s a`
is true and else a field `𝔹`.

See more: cmr-perturbative-quantum-gauge p.53 -/
structure ProductTerm (s : Fin k → Bool) where
  /-- The coefficient. -/
  weight : ℂ
  /-- The number of points of the part for `𝔸`. -/
  pointsA : ℕ
  /-- The number of points of the part for `𝔹`. -/
  pointsB : ℕ
  /-- The point of each field, those of the part for `𝔸` numbered first. -/
  place : Fin k → Fin (pointsA + pointsB)
  /-- The fields `𝔸` sit on their part and the fields `𝔹` on theirs. -/
  place_lt_iff : ∀ a, (place a : ℕ) < pointsA ↔ s a = true
  /-- The degree of the form. -/
  degree : ℕ
  /-- The form. -/
  kernel : (Fin pointsA → N) → (Fin pointsB → N) →
    (PowerVector n pointsA × PowerVector n pointsB) [⋀^Fin degree]→L[ℝ] ℝ
  /-- The form is smooth on the product of the compactified configuration spaces. -/
  isSmooth : IsSmoothOnProduct aPart kernel

/-- The value of a summand on fields: its coefficient times the integral of the product of its form
with the fields, each at its point. -/
def ProductTerm.value (oN : Manifold.Orientation (𝓡 n) N) (c : Fin k → WordKind ι)
    (t : ProductTerm n N aPart fun a => (c a).1) : FieldFunction n N aPart c := fun q β =>
  t.weight * placedValue oN t.place (joinedForm aPart t.kernel) c q β

/-- **The regular functionals are the finite combinations of integrals over products of the
configuration spaces of the two parts**, with the fields `𝔸` at points of the first and the fields
`𝔹` at points of the second part. -/
theorem isConfigurationSum_iff_productTerm (hA : IsClopen aPart) {c : Fin k → WordKind ι}
    {Φ : FieldFunction n N aPart c} : IsConfigurationSum oN c Φ ↔
      ∃ ts : List (ProductTerm n N aPart fun a => (c a).1),
        ∀ q β, Φ q β = (ts.map fun t => t.value oN c q β).sum := by
  constructor
  · rintro ⟨ts, hts⟩
    rw [show Φ = _ from funext₂ hts]
    clear hts
    induction ts with
    | nil => exact ⟨[], fun _ _ => rfl⟩
    | cons t ts ih =>
      obtain ⟨us, hus⟩ := ih
      obtain ⟨J, _, m₁, m₂, p, L, hL, hp, h⟩ := exists_placedValue_product (ι := ι) (oN := oN) hA
        t.place (fun a => (c a).1) t.isSmooth
      refine ⟨(Finset.univ.toList.map fun j =>
        ⟨t.weight, m₁ j, m₂ j, p j, hp j, _, L j, hL j⟩) ++ us, fun q β => ?_⟩
      rw [List.map_append, List.sum_append, List.map_map]
      refine (List.sum_cons ..).trans (congrArg₂ (· + ·) ?_ (hus q β))
      refine (mul_assoc _ _ _).trans
        ((congrArg (t.weight * ·) (h c (fun _ => rfl) q β)).trans ?_)
      rw [Finset.mul_sum]
      exact (Finset.sum_map_toList _ _).symm
  · rintro ⟨ts, hts⟩
    rw [show Φ = _ from funext₂ hts]
    clear hts
    induction ts with
    | nil => exact isConfigurationSum_zero oN c
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((isConfigurationSum_placed (.smooth (isSmoothOnCompactification_joinedForm hA
        t.isSmooth)) c).const_mul t.weight).add ih

end QuantisationTheory.BVBFV

end
