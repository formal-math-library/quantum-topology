/-
Two pieces sharing points of a seam give terms with one field at each point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.Forget
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.GroupWeight
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.LogTerms
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.SeamProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Expansion

/-!
# Fields of two groups next to a seam

Two forms with logarithmic corners share points of a seam, and their other points carry the fields
of two groups, kept apart by a clopen set of the boundary.  The integral of their product is a sum
of terms with one field at each point of the boundary, also after multiplication by the signs of
the orders of the fields in each group and any function of the total degree of the first.

## Main definitions

* `QuantisationTheory.BVBFV.GluedRegular.orderExponent`: the sign of fields in their order.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.hasLogTerms_separated`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV
open _root_.BVBFV (HomForm wedgeValue wedgeForm degreeSum PowerVector ConfigurationVector
  compositeDegree configurationIntegral)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k l m m₁ m₂ D D₁ D₂ : ℕ} {ι : Type}

/-- The exponent of the sign of the parameters of fields in the degrees `q` that pass the forms of
the fields before them. -/
def orderExponent (n : ℕ) (c : Fin m → WordKind ι) (q : Fin m → ℕ) : ℤ :=
  ∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) *
    ∑ b ∈ Finset.univ.filter (fun b => b < a), (q b : ℤ)

/-- The exponent of fields of two groups. -/
theorem orderExponent_append (c : Fin (m₁ + m₂) → WordKind ι) (q : Fin (m₁ + m₂) → ℕ) :
    orderExponent n c q = orderExponent n (fun a => c (Fin.castAdd m₂ a))
        (fun a => q (Fin.castAdd m₂ a)) +
      orderExponent n (fun a => c (Fin.natAdd m₁ a)) (fun a => q (Fin.natAdd m₁ a)) +
      (∑ a : Fin m₂, (compositeDegree n (c (Fin.natAdd m₁ a)).1 (c (Fin.natAdd m₁ a)).2.1.length -
        (q (Fin.natAdd m₁ a) : ℤ))) * ∑ b : Fin m₁, (q (Fin.castAdd m₂ b) : ℤ) := by
  simp only [orderExponent, Finset.sum_filter, Fin.sum_univ_add, Finset.sum_mul]
  have h1 : ∀ (a b : Fin m₁), Fin.castAdd m₂ b < Fin.castAdd m₂ a ↔ b < a := fun _ _ => Iff.rfl
  have h2 : ∀ (a : Fin m₁) (b : Fin m₂), ¬Fin.natAdd m₁ b < Fin.castAdd m₂ a := fun a b h =>
    absurd (show m₁ + (b : ℕ) < a from h) (by omega)
  have h3 : ∀ (a : Fin m₂) (b : Fin m₁), Fin.castAdd m₂ b < Fin.natAdd m₁ a := fun a b =>
    show (b : ℕ) < m₁ + a by omega
  have h4 : ∀ (a b : Fin m₂), Fin.natAdd m₁ b < Fin.natAdd m₁ a ↔ b < a := fun a b =>
    show m₁ + (b : ℕ) < m₁ + a ↔ (b : ℕ) < a by omega
  simp only [h1, h2, h3, h4, if_true, if_false, Finset.sum_const_zero, add_zero, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  ring

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- The exponent of a term with one field at each point. -/
theorem parameterExponent_formTerm (γ : (Fin m → N) → PowerVector n m [⋀^Fin D]→L[ℝ] ℝ)
    (c : Fin m → WordKind ι) (q : Fin m → ℕ) :
    (formTerm γ).parameterExponent c q =
      (∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ))) * ((m : ℤ) * n + D) +
        orderExponent n c q := by
  simp only [CornerTerm.parameterExponent, orderExponent, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sum, mul_add, Finset.sum_add_distrib, Finset.sum_mul]

variable [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {oN : Manifold.Orientation (𝓡 n) N}

/-- Only forms of the top degree have an integral. -/
theorem formIntegral_eq_zero (γ : (Fin m → N) → PowerVector n m [⋀^Fin D]→L[ℝ] ℝ)
    {L : (Fin m → N) → List (HomForm (PowerVector n m))}
    (h : ∀ y, D + degreeSum (L y) ≠ 0 * (n + 1) + m * n) : formIntegral oN γ L = 0 := by
  unfold formIntegral configurationIntegral
  split_ifs
  swap
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun ce =>
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun v _ => ?_
  simp only [_root_.BVBFV.configurationIntegrand]
  rw [_root_.BVBFV.wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using h _)]
  simp

/-- An integral over configurations numbered anew. -/
theorem configurationIntegral_evalForms_cast (h : l = m) (L : FormList n l N) :
    configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
        (wedgeValue (evalForms L y) (fun r => (w r).2) : ℂ)) =
      configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
        (wedgeValue (evalForms (pullForms (Fin.cast h) L) y) (fun r => (w r).2) : ℂ)) := by
  subst h
  rw [show pullForms (Fin.cast rfl) L = L from (List.map_congr_left fun f _ => ?_).trans L.map_id]
  exact congrArg (Sigma.mk f.1) (funext fun y => ContinuousAlternatingMap.ext fun v => rfl)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- Forms at some of the points, numbered anew. -/
theorem pullForms_pullForms (φ : Fin k → Fin l) (ψ : Fin m → Fin k) (L : FormList n m N) :
    pullForms φ (pullForms ψ L) = pullForms (φ ∘ ψ) L := by
  simp only [pullForms, List.map_map]
  exact List.map_congr_left fun f _ => rfl

variable {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) A]
  [IsManifold (𝓡 n) ∞ A] [T2Space A] [CompactSpace A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold (𝓡 n) ∞ B] [T2Space B] [CompactSpace B]

/-- The fields on the boundary, on the disjoint union. -/
abbrev boundaryTail {q : ℕ} (α : (x : B) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) :
    (x : A ⊕ B) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ :=
  joinForm (0 : (x : A) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) α

variable (oA : Manifold.Orientation (𝓡 n) A) (oB : Manifold.Orientation (𝓡 n) B)

/-- The product of two forms sharing their first points, as one form. -/
theorem exists_separatedForm {U₁ U₂ : Set B}
    {γ₁ : (Fin (k + m₁) → A ⊕ B) → PowerVector n (k + m₁) [⋀^Fin D₁]→L[ℝ] ℝ} (hγ₁ : IsLogForm γ₁)
    (hs₁ : ∀ y, γ₁ y ≠ 0 → IsHeadTail (fun _ => U₁) y)
    {γ₂ : (Fin (k + m₂) → A ⊕ B) → PowerVector n (k + m₂) [⋀^Fin D₂]→L[ℝ] ℝ} (hγ₂ : IsLogForm γ₂)
    (hs₂ : ∀ y, γ₂ y ≠ 0 → IsHeadTail (fun _ => U₂) y) :
    ∃ γ : (Fin (k + (m₁ + m₂)) → A ⊕ B) →
        PowerVector n (k + (m₁ + m₂)) [⋀^Fin (D₂ + D₁)]→L[ℝ] ℝ,
      IsLogForm γ ∧
      (∀ y, γ y ≠ 0 → IsHeadTail (Fin.append (fun _ => U₁) fun _ => U₂) y) ∧
      ∀ (q : Fin (m₁ + m₂) → ℕ) (α : ∀ a, (x : B) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ),
        configurationIntegral (emptyOrientation n) (oA.sum oB) (fun (_ : Fin 0 → Empty) y w =>
            (wedgeValue (evalForms (productForms γ₁ γ₂
                (fun a => boundaryTail (α (Fin.castAdd m₂ a)))
                fun a => boundaryTail (α (Fin.natAdd m₁ a))) y) (fun r => (w r).2) : ℂ)) =
          (-1) ^ ((∑ a : Fin m₁, q (Fin.castAdd m₂ a)) * D₁ +
              (D₁ + ((∑ a : Fin m₁, q (Fin.castAdd m₂ a)) + ∑ a : Fin m₂, q (Fin.natAdd m₁ a))) *
                D₂) *
            formIntegral (oA.sum oB) γ fun y =>
              List.ofFn fun a => ⟨q a, pointForm (Fin.natAdd k a) (boundaryTail (α a)) y⟩ := by
  set ψ₁ : Fin (k + m₁) → Fin (k + (m₁ + m₂)) :=
    Fin.cast (Nat.add_assoc k m₁ m₂) ∘ Fin.castAdd m₂ with hψ₁
  set ψ₂ : Fin (k + m₂) → Fin (k + (m₁ + m₂)) := Fin.cast (Nat.add_assoc k m₁ m₂) ∘
    Fin.append (fun r => Fin.castAdd m₂ (Fin.castAdd m₁ r)) fun a => Fin.natAdd (k + m₁) a
  have hi₁ : Injective ψ₁ := (Fin.cast_injective _).comp (Fin.castAdd_injective _ _)
  have hi₂ : Injective ψ₂ := (Fin.cast_injective _).comp fun a b h => by
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Fin.ext_iff, Fin.val_castAdd,
        Fin.val_natAdd] at h ⊢ <;> omega
  have e₁ : ∀ r, ψ₁ (Fin.castAdd m₁ r) = Fin.castAdd (m₁ + m₂) r := fun r => Fin.ext rfl
  have e₁' : ∀ a, ψ₁ (Fin.natAdd k a) = Fin.natAdd k (Fin.castAdd m₂ a) := fun a => Fin.ext rfl
  have e₂ : ∀ r, ψ₂ (Fin.castAdd m₂ r) = Fin.castAdd (m₁ + m₂) r := fun r => by
    simp only [ψ₂, comp_apply, Fin.append_left]
    exact Fin.ext rfl
  have e₂' : ∀ a, ψ₂ (Fin.natAdd k a) = Fin.natAdd k (Fin.natAdd m₁ a) := fun a => by
    simp only [ψ₂, comp_apply, Fin.append_right]
    exact Fin.ext (Nat.add_assoc k m₁ a)
  refine ⟨fun y => wedgeForm (D₂ + D₁) (evalForms (pullForms ψ₂ [⟨D₂, γ₂⟩] ++
    pullForms ψ₁ [⟨D₁, γ₁⟩]) y), isLogForm_wedgeForm _ (fun f hf => ?_) _, fun y hy => ?_,
    fun q α => ?_⟩
  · rcases List.mem_append.1 hf with hf | hf
    · exact isLogForm_of_mem_pullForms hi₂ (by simpa using hγ₂) f hf
    · exact isLogForm_of_mem_pullForms hi₁ (by simpa using hγ₁) f hf
  · have hne : γ₁ (y ∘ ψ₁) ≠ 0 ∧ γ₂ (y ∘ ψ₂) ≠ 0 := by
      refine ⟨fun h => hy ?_, fun h => hy ?_⟩ <;> refine ContinuousAlternatingMap.ext fun v => ?_
      all_goals rw [_root_.BVBFV.wedgeForm_apply]
      · have h0 : pointsPullback ψ₁ γ₁ y = 0 :=
          ContinuousAlternatingMap.ext fun u => by simp [pointsPullback, h]
        exact _root_.BVBFV.wedgeValue_eq_zero_of_mem (q := D₁)
          (by simp [evalForms, pullForms, h0]) _
      · have h0 : pointsPullback ψ₂ γ₂ y = 0 :=
          ContinuousAlternatingMap.ext fun u => by simp [pointsPullback, h]
        exact _root_.BVBFV.wedgeValue_eq_zero_of_mem (q := D₂)
          (by simp [evalForms, pullForms, h0]) _
    obtain ⟨hh₁, ht₁⟩ := hs₁ _ hne.1
    obtain ⟨-, ht₂⟩ := hs₂ _ hne.2
    refine ⟨fun r => by simpa only [comp_apply, e₁] using hh₁ r, fun a => ?_⟩
    induction a using Fin.addCases with
    | left a => simpa only [comp_apply, e₁', Fin.append_left] using ht₁ a
    | right a => simpa only [comp_apply, e₂', Fin.append_right] using ht₂ a
  · rw [configurationIntegral_evalForms_cast (Nat.add_assoc k m₁ m₂), formIntegral,
      ← _root_.BVBFV.configurationIntegral_mul_left]
    refine congrArg _ (funext fun _ => funext fun y => funext fun w => ?_)
    set H₁ : List (HomForm (PowerVector n (k + (m₁ + m₂)))) := List.ofFn fun a : Fin m₁ =>
      ⟨q (Fin.castAdd m₂ a), pointForm (Fin.natAdd k (Fin.castAdd m₂ a))
        (boundaryTail (α (Fin.castAdd m₂ a))) y⟩
    set H₂ : List (HomForm (PowerVector n (k + (m₁ + m₂)))) := List.ofFn fun a : Fin m₂ =>
      ⟨q (Fin.natAdd m₁ a), pointForm (Fin.natAdd k (Fin.natAdd m₁ a))
        (boundaryTail (α (Fin.natAdd m₁ a))) y⟩
    have hd₁ : degreeSum H₁ = ∑ a : Fin m₁, q (Fin.castAdd m₂ a) := by
      simp [H₁, List.ofFn_eq_map, _root_.BVBFV.degreeSum_map_mk, ← List.sum_ofFn]
    have hd₂ : degreeSum H₂ = ∑ a : Fin m₂, q (Fin.natAdd m₁ a) := by
      simp [H₂, List.ofFn_eq_map, _root_.BVBFV.degreeSum_map_mk, ← List.sum_ofFn]
    set a₁ : HomForm (PowerVector n (k + (m₁ + m₂))) := ⟨D₁, pointsPullback ψ₁ γ₁ y⟩
    set a₂ : HomForm (PowerVector n (k + (m₁ + m₂))) := ⟨D₂, pointsPullback ψ₂ γ₂ y⟩
    have hL : evalForms (pullForms (Fin.cast (Nat.add_assoc k m₁ m₂)) (productForms γ₁ γ₂
        (fun a => boundaryTail (α (Fin.castAdd m₂ a)))
        fun a => boundaryTail (α (Fin.natAdd m₁ a)))) y = H₁ ++ a₁ :: (H₂ ++ [a₂]) := by
      have hp : ∀ {j : ℕ} (ψ : Fin j → Fin (k + (m₁ + m₂))) (i : Fin j) (i' : Fin (k + (m₁ + m₂)))
          (d : ℕ) (f : (x : A ⊕ B) → TangentSpace (𝓡 n) x [⋀^Fin d]→L[ℝ] ℝ), ψ i = i' →
          (⟨d, pointsPullback ψ (pointForm i f) y⟩ : HomForm (PowerVector n (k + (m₁ + m₂)))) =
            ⟨d, pointForm i' f y⟩ := by
        rintro j ψ i i' d f rfl
        rfl
      simp only [productForms, tailForms, evalForms, pullForms, List.map_append, List.map_ofFn,
        List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append, H₁, H₂, a₁, a₂]
      refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun a => hp _ _ _ _ _ (e₁' a)))
        (congrArg₂ List.cons rfl (congrArg₂ (· ++ ·)
          (congrArg List.ofFn (funext fun a => hp _ _ _ _ _ (e₂' a))) rfl))
    have hR : (List.ofFn fun a => (⟨q a, pointForm (Fin.natAdd k a) (boundaryTail (α a)) y⟩ :
        HomForm (PowerVector n (k + (m₁ + m₂))))) = H₁ ++ H₂ := by
      rw [List.ofFn_add]
      rfl
    have hblock := fun v : Fin (0 * (n + 1) + (k + (m₁ + m₂)) * n) →
        PowerVector n (k + (m₁ + m₂)) => wedgeValue_wedgeForm_block [] [a₂, a₁] (H₁ ++ H₂)
      (D := D₂ + D₁) (by simp [degreeSum, a₁, a₂]) v
    simp only [List.nil_append, List.cons_append] at hblock
    rw [hL, wedgeValue_move_front, hd₁, ← List.append_assoc, ← List.cons_append,
      wedgeValue_move_front (a₁ :: (H₁ ++ H₂)), List.append_nil, hR,
      show evalForms (pullForms ψ₂ [⟨D₂, γ₂⟩] ++ pullForms ψ₁ [⟨D₁, γ₁⟩]) y = [a₂, a₁] from rfl,
      hblock]
    simp only [degreeSum, a₁, a₂]
    rw [← hd₁, ← hd₂]
    push_cast [_root_.BVBFV.degreeSum_append]
    ring

variable {oA oB}

/-- **The fields of two groups next to a seam give terms with one field at each point.** -/
theorem hasLogTerms_separated {U : Set B} (hU : IsClopen U)
    {γ₁ : (Fin (k + m₁) → A ⊕ B) → PowerVector n (k + m₁) [⋀^Fin D₁]→L[ℝ] ℝ} (hγ₁ : IsLogForm γ₁)
    (hs₁ : ∀ y, γ₁ y ≠ 0 → IsHeadTail (fun _ => U) y)
    {γ₂ : (Fin (k + m₂) → A ⊕ B) → PowerVector n (k + m₂) [⋀^Fin D₂]→L[ℝ] ℝ} (hγ₂ : IsLogForm γ₂)
    (hs₂ : ∀ y, γ₂ y ≠ 0 → IsHeadTail (fun _ => Uᶜ) y) (s : ℕ → ℂ)
    (c : Fin (m₁ + m₂) → WordKind ι) {aPart : Set B} :
    HasLogTerms (aPart := aPart) oB c fun q β => s (∑ a : Fin m₁, q (Fin.castAdd m₂ a)) *
      signParity (orderExponent n (fun a => c (Fin.castAdd m₂ a))
        fun a => q (Fin.castAdd m₂ a)) *
      signParity (orderExponent n (fun a => c (Fin.natAdd m₁ a))
        fun a => q (Fin.natAdd m₁ a)) *
      configurationIntegral (emptyOrientation n) (oA.sum oB) (fun (_ : Fin 0 → Empty) y w =>
        (wedgeValue (evalForms (productForms γ₁ γ₂
          (fun a => boundaryTail (β (Fin.castAdd m₂ a)).1)
          fun a => boundaryTail (β (Fin.natAdd m₁ a)).1) y) (fun r => (w r).2) : ℂ)) := by
  obtain ⟨γ, hγ, hsupp, hval⟩ := exists_separatedForm oA oB hγ₁ hs₁ hγ₂ hs₂
  obtain ⟨D', lam, hlam, hlsupp, hlval⟩ := exists_seamForgotten oA oB
    (U := Fin.append (fun _ => U) fun _ => Uᶜ)
    (fun a => by induction a using Fin.addCases <;> simp [hU, hU.compl]) hγ hsupp
  set C : Fin (m₁ + m₂) → ℤ := fun a => compositeDegree n (c a).1 (c a).2.1.length
  -- the total degree when the integral does not vanish
  set top : ℕ := (m₁ + m₂) * n - D'
  set t : ℕ → ℂ := fun Q => s Q * (-1) ^ (Q * D₁ + (D₁ + top) * D₂) *
    signParity (((∑ a, C a) - top) * (((m₁ + m₂ : ℕ) : ℤ) * n + D') +
      ((∑ a : Fin m₂, C (Fin.natAdd m₁ a)) - (top - Q : ℤ)) * Q)
  obtain ⟨J, z, δ, hδ, hw⟩ := IsLogForm.exists_groupWeight oB hU hlam (fun y hy =>
    ⟨fun r => by simpa using hlsupp y hy (Fin.castAdd m₂ r),
      fun a => by simpa using hlsupp y hy (Fin.natAdd m₁ a)⟩) t
  refine ⟨List.ofFn fun j => (z j, ⟨D', δ j⟩), fun u hu => ?_, fun q β => ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
    exact hδ j
  simp only [List.map_ofFn, List.sum_ofFn, comp_def]
  rw [hval q fun a => (β a).1, hlval q _ fun a => (β a).2.1]
  have hterm : ∀ (δ' : (Fin (m₁ + m₂) → B) → PowerVector n (m₁ + m₂) [⋀^Fin D']→L[ℝ] ℝ),
      (formTerm δ').value oB c q β = signParity ((formTerm δ').parameterExponent c q) *
        formIntegral oB δ' (fun y => List.ofFn fun a => ⟨q a, pointForm a (β a).1 y⟩) :=
      fun δ' => by
    rw [CornerTerm.value, one_mul]
    rfl
  simp only [hterm, parameterExponent_formTerm, mul_left_comm (z _) (signParity _)]
  rw [← Finset.mul_sum, hw q fun a => (β a).1]
  by_cases hQ : D' + ∑ a, q a = (m₁ + m₂) * n
  swap
  · rw [formIntegral_eq_zero lam fun y => by
      simpa [List.ofFn_eq_map, _root_.BVBFV.degreeSum_map_mk, ← List.sum_ofFn] using hQ]
    simp
  have htop : (∑ a : Fin m₁, q (Fin.castAdd m₂ a)) + ∑ a : Fin m₂, q (Fin.natAdd m₁ a) = top := by
    rw [← Fin.sum_univ_add (f := q)]
    omega
  set Q := ∑ a : Fin m₁, q (Fin.castAdd m₂ a)
  have hC : ∑ a, (C a - (q a : ℤ)) = (∑ a, C a) - top := by
    rw [Finset.sum_sub_distrib, ← htop, Fin.sum_univ_add (f := fun a => (q a : ℤ))]
    push_cast [Q]
    ring
  have hC₂ : ∑ a : Fin m₂, (C (Fin.natAdd m₁ a) - (q (Fin.natAdd m₁ a) : ℤ)) =
      (∑ a : Fin m₂, C (Fin.natAdd m₁ a)) - (top - Q : ℤ) := by
    rw [Finset.sum_sub_distrib, ← htop]
    push_cast [Q]
    ring
  simp only [C] at hC hC₂
  have hQz : ∑ b : Fin m₁, (q (Fin.castAdd m₂ b) : ℤ) = Q := by simp [Q]
  rw [hC, orderExponent_append, hC₂, hQz, htop]
  simp only [t, C, signParity_add]
  have hsq : ∀ x : ℤ, signParity x * signParity x = 1 := signParity_mul_self
  linear_combination -(s Q * (-1 : ℂ) ^ (Q * D₁ + (D₁ + top) * D₂) *
    signParity (orderExponent n (fun a => c (Fin.castAdd m₂ a))
        fun a => q (Fin.castAdd m₂ a)) *
      signParity (orderExponent n (fun a => c (Fin.natAdd m₁ a))
        fun a => q (Fin.natAdd m₁ a)) *
      formIntegral oB lam fun y => List.ofFn fun a => ⟨q a, pointForm a (β a).1 y⟩) *
    congrArg₂ (· * ·) (hsq (((∑ a, C a) - top) * (((m₁ + m₂ : ℕ) : ℤ) * n + D')))
      (hsq (((∑ a : Fin m₂, C (Fin.natAdd m₁ a)) - (top - Q : ℤ)) * Q))

end QuantisationTheory.BVBFV.GluedRegular

end
