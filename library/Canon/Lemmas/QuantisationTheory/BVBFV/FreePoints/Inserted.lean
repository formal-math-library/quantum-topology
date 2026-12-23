/-
Regular functionals are what the functional derivatives make of smooth forms with a field at every
point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Functional
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.SmoothSpan
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.CollapsedFields
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.Substitution
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph
import Canon.Lemmas.FieldTheoryResults.BVBFV.SimpleOperator

/-!
# Forms in the place of fields

A simple operator without fields, `∫ θ δ/δ[𝔸^I]` for a form `θ` on the part of the field, puts `θ`
in the place of a field of a functional.  It leaves a point of the integral without a field.  These
operators preserve the regular functionals, and every regular functional is a sum of functionals
that they make of those given by smooth forms with a field at every point.

## Main definitions

* `QuantisationTheory.BVBFV.fieldDerivative`: a form takes the place of the first field.
* `QuantisationTheory.BVBFV.regularSpan`: the regular functionals of fields of given words, as a
  subspace.

## Main results

* `QuantisationTheory.BVBFV.orderCoefficient_simpleOperator`: these are the simple operators that only
  derive.
* `QuantisationTheory.BVBFV.isConfigurationSum_fieldDerivative`: regular functionals stay regular.
* `QuantisationTheory.BVBFV.isConfigurationSum_iff_forall_fieldDerivative`: **the regular functionals
  are the smallest class** that contains those with smooth forms and a field at every point and
  admits these operators.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m d k r : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- **Products of forms smooth on the compactified configurations** are smooth. -/
theorem isSmoothOnCompactification_wedge {κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}
    {δ : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} (hκ : IsSmoothOnCompactification κ)
    (hδ : IsSmoothOnCompactification δ) :
    IsSmoothOnCompactification fun y => wedgeForm (d + r) [⟨d, κ y⟩, ⟨r, δ y⟩] := by
  intro D ε h₁ h₂ h₃
  obtain ⟨Θ, hΘ, hv⟩ := hκ D ε h₁ h₂ h₃
  obtain ⟨Θ', hΘ', hv'⟩ := hδ D ε h₁ h₂ h₃
  let q : Bool → ℕ := fun b => bif b then d else r
  let a : ∀ b, BlowupSpace D m → BlowupSpace D m [⋀^Fin (q b)]→L[ℝ] ℝ := fun b =>
    match b with
    | true => Θ
    | false => Θ'
  have ha := contDiffOn_wedgeForm (N := d + r) q a [true, false] fun b _ => by
    cases b
    exacts [hΘ'.contDiffOn (s := Set.univ), hΘ.contDiffOn]
  refine ⟨_, contDiffOn_univ.1 ha, fun y hy w => ?_⟩
  have h : [(⟨d, κ y⟩ : HomForm (PowerVector n m)), ⟨r, δ y⟩] =
      ([true, false].map fun b => (⟨q b, a b (blowupMap (ε ∘ y))⟩ : HomForm (BlowupSpace D m))).map
        fun b => HomForm.comp b (blowupTangent ε y) :=
    congrArg₂ (fun κ δ => [(⟨d, κ⟩ : HomForm (PowerVector n m)), ⟨r, δ⟩])
      (ContinuousAlternatingMap.ext (hv y hy)) (ContinuousAlternatingMap.ext (hv' y hy))
  rw [wedgeForm_apply, h, wedgeValue_map_comp]
  exact (wedgeForm_apply _ _).symm

variable [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N}

/-- **The operator `∫ θ δ/δ[𝔸^I]`** on functions of fields: the form `θ` takes the place of the
first field. -/
def fieldDerivative {c₀ : WordKind ι} {c : Fin k → WordKind ι}
    (θ : KindForms n N aPart (c₀.inDegree r))
    (Φ : FieldFunction n N aPart (Fin.cons c₀ c : Fin (k + 1) → WordKind ι)) :
    FieldFunction n N aPart c :=
  fun q β => Φ (Fin.cons r q) (Fin.cons θ β)

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- **A simple operator that only derives** acts so on the coefficients of a functional. -/
theorem orderCoefficient_simpleOperator {ρ : Type} {deg : ρ → ℕ} (c₀ : WordKind ι)
    (c : Fin k → WordKind ι) (θ : KindForms n N aPart (c₀.inDegree r))
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : ∀ q l, F (fieldVariable c₀.1 c₀.2 ⟨q, 0⟩ :: l) = 0) (e : ℤ) :
    orderCoefficient (simpleOperator oN c₀.1 c₀.2.1 (oneTerm [] ⟨r, θ⟩) F) [] c e =
      fieldDerivative θ (orderCoefficient F [] (Fin.cons c₀ c) e) := by
  funext q β
  refine congrArg (HahnSeries.coeff · e) ((simpleOperator_derivative oN c₀.1 c₀.2 hF ⟨r, θ⟩ _).trans
    (congrArg F ?_))
  simp only [variableList, List.map_nil, List.nil_append, List.ofFn_succ]
  rfl

/-- **A form in the place of the first field** of an integral is a factor of its form. -/
theorem fieldDerivative_placedValue {c₀ : WordKind ι} (θ : KindForms n N aPart (c₀.inDegree r))
    (place : Fin (k + 1) → Fin m) (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ)
    (c : Fin k → WordKind ι) :
    fieldDerivative θ (placedValue oN place γ (Fin.cons c₀ c : Fin (k + 1) → WordKind ι)) =
      (((((compositeDegree n c₀.1 c₀.2.1.length - (r : ℤ)) * ((m * n + d : ℕ) : ℤ)).negOnePow :
        ℤˣ) : ℤ) : ℂ) • placedValue oN (fun a => place a.succ)
          (fun y => wedgeForm (d + r) [⟨d, γ y⟩, ⟨r, pointForm (place 0) θ.1 y⟩]) c := by
  funext q β
  have hs : (∑ a : Fin (k + 1), (compositeDegree n ((Fin.cons c₀ c : Fin (k + 1) → WordKind ι) a).1
      ((Fin.cons c₀ c : Fin (k + 1) → WordKind ι) a).2.1.length -
        ((Fin.cons r q : Fin (k + 1) → ℕ) a : ℤ)) *
      ((m * n + d + ∑ b ∈ Finset.univ.filter (fun b => b < a),
        (Fin.cons r q : Fin (k + 1) → ℕ) b : ℕ) : ℤ)) =
      (compositeDegree n c₀.1 c₀.2.1.length - (r : ℤ)) * ((m * n + d : ℕ) : ℤ) +
        ∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) *
          ((m * n + (d + r) + ∑ b ∈ Finset.univ.filter (fun b => b < a), q b : ℕ) : ℤ) := by
    rw [Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun a _ => ?_)
    · simp
    · have h : ∑ b ∈ Finset.univ.filter (fun b => b < a.succ), (Fin.cons r q : Fin (k + 1) → ℕ) b =
          r + ∑ b ∈ Finset.univ.filter (fun b => b < a), q b := by
        rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
        simp
      rw [h]
      simp only [Fin.cons_succ]
      push_cast
      ring
  rw [Pi.smul_apply, Pi.smul_apply, fieldDerivative, placedValue, placedValue, hs,
    Int.negOnePow_add, smul_eq_mul]
  push_cast
  rw [mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (congrArg _ ?_))
  funext x y w
  rw [List.ofFn_succ]
  exact congrArg Complex.ofReal (wedgeValue_wedgeForm_cons
    [⟨d, γ y⟩, ⟨r, pointForm (place 0) θ.1 y⟩] (List.ofFn fun a =>
      (⟨q a, pointForm (place a.succ) (β a).1 y⟩ : HomForm (PowerVector n m))) rfl _).symm

/-- **Regular functionals stay regular** when a form takes the place of a field. -/
theorem isConfigurationSum_fieldDerivative {c₀ : WordKind ι} {c : Fin k → WordKind ι}
    (θ : KindForms n N aPart (c₀.inDegree r))
    {Φ : FieldFunction n N aPart (Fin.cons c₀ c : Fin (k + 1) → WordKind ι)}
    (hΦ : IsConfigurationSum oN _ Φ) : IsConfigurationSum oN c (fieldDerivative θ Φ) := by
  obtain ⟨ts, hts⟩ := hΦ
  obtain rfl : Φ = fun q β => (ts.map fun t => t.value oN _ q β).sum := funext₂ hts
  clear hts
  induction ts with
  | nil => exact isConfigurationSum_zero oN c
  | cons t ts ih =>
    refine IsConfigurationSum.add (Φ := fieldDerivative θ (t.value oN _)) ?_ ih
    have h : t.value oN (Fin.cons c₀ c : Fin (k + 1) → WordKind ι) =
        fun q β => t.weight * placedValue (aPart := aPart) oN t.place t.kernel _ q β :=
      funext₂ fun _ _ => mul_assoc _ _ _
    rw [h]
    refine IsConfigurationSum.const_mul (Φ := fieldDerivative θ (placedValue oN t.place t.kernel _))
      ?_ t.weight
    rw [fieldDerivative_placedValue]
    have hs := isConfigurationSum_placed (aPart := aPart) (oN := oN) (place := fun a =>
      t.place a.succ) (.smooth (isSmoothOnCompactification_wedge t.isSmooth
        (isSmoothOnCompactification_pointForm (t.place 0) θ.2.1))) c
    exact hs.const_mul _

variable (oN) in
/-- The regular functionals of fields of given words, as a subspace. -/
def regularSpan (c : Fin k → WordKind ι) : Submodule ℂ (FieldFunction n N aPart c) where
  carrier := {Φ | IsConfigurationSum oN c Φ}
  add_mem' h h' := h.add h'
  zero_mem' := isConfigurationSum_zero oN c
  smul_mem' z _ h := h.const_mul z

/-- Smooth forms with a field at every point give regular functionals. -/
theorem smoothSpan_le_regularSpan (c : Fin k → WordKind ι) :
    smoothSpan oN c ≤ regularSpan (aPart := aPart) oN c :=
  Submodule.span_le.2 fun _ ⟨_, _, _, _, _, hκ, h⟩ => h ▸ isConfigurationSum_placed (.smooth hκ) c

omit [T2Space N] [CompactSpace N] in
/-- The function one on the part of a field, as a value of the field. -/
theorem exists_partConstant (hA : IsClopen aPart) (c₀ : WordKind ι) :
    ∃ θ : KindForms n N aPart (c₀.inDegree 0), ∀ y, θ.1 y =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) y) (Fin 0)
        ((bif c₀.1 then aPart else aPartᶜ).indicator (fun _ => (1 : ℝ)) y) := by
  have hs : IsClopen (bif c₀.1 then aPart else aPartᶜ) := by
    cases c₀.1
    exacts [hA.compl, hA]
  refine ⟨⟨_, isSmoothForm_indicator hs, fun y hy => ?_⟩, fun y => rfl⟩
  rw [Set.indicator_of_notMem hy]
  rfl

/-- A constant as the last factor of a product. -/
theorem wedgeForm_constant {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V [⋀^Fin d]→L[ℝ] ℝ) (u : ℝ) : wedgeForm d [(⟨d, α⟩ : HomForm V),
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) u⟩] = u • α := by
  ext w
  rw [wedgeForm_apply]
  exact (wedgeValue_cons_congr (l := [⟨0, _⟩]) (l' := []) ⟨d, α⟩ rfl (fun M w =>
    wedgeValue_constant_cons u [] w) w).trans (congrArg (u * ·) (wedgeValue_singleton_apply α w))

/-- Functionals without fields are constants, the value of an integral over no points. -/
theorem smoothSpan_eq_top (c : Fin 0 → WordKind ι) : smoothSpan (aPart := aPart) oN c = ⊤ := by
  have h1 : placedValue (aPart := aPart) oN (Fin.elim0 : Fin 0 → Fin 0) (fun _ =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector n 0) (Fin 0) 1) c = fun _ _ => 1 := by
    funext q β
    rw [placedValue, configurationIntegral_empty, wedgeValue_constant_cons, List.ofFn_zero,
      wedgeValue_nil]
    simp
  refine eq_top_iff.2 fun Φ _ => ?_
  have h : Φ = Φ Fin.elim0 (fun a => a.elim0) • fun _ _ => 1 := by
    funext q β
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    obtain rfl : q = Fin.elim0 := Subsingleton.elim _ _
    exact congrArg _ (Subsingleton.elim _ _)
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 0, Fin.elim0, _, fun x => x.elim0,
    fun _ _ _ _ _ => ⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1,
      contDiff_const, fun _ _ _ => rfl⟩, h1.symm⟩)

/-- **Points without a field** come from fields whose place is taken by constants. -/
theorem placedValue_mem_of_fieldDerivative (hA : IsClopen aPart)
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hκ : IsSmoothOnCompactification κ)
    {P : ∀ (k : ℕ) (c : Fin k → WordKind ι), Submodule ℂ (FieldFunction n N aPart c)}
    (h₁ : ∀ (k : ℕ) (c : Fin k → WordKind ι), smoothSpan oN c ≤ P k c)
    (h₂ : ∀ (k : ℕ) (c₀ : WordKind ι) (c : Fin k → WordKind ι) (r : ℕ)
      (θ : KindForms n N aPart (c₀.inDegree r)), ∀ Φ ∈ P (k + 1) (Fin.cons c₀ c),
        fieldDerivative θ Φ ∈ P k c) [Nonempty ι] (j : ℕ) :
    ∀ (k : ℕ) (c : Fin k → WordKind ι) (place : Fin k → Fin m),
      (Finset.univ.image place)ᶜ.card = j → placedValue oN place κ c ∈ P k c := by
  classical
  induction j with
  | zero =>
    intro k c place hj
    refine h₁ k c (Submodule.subset_span ⟨m, d, place, κ, fun x => ?_, hκ, rfl⟩)
    have hx : x ∉ (Finset.univ.image place)ᶜ := by rw [Finset.card_eq_zero.1 hj]; simp
    simpa using hx
  | succ j ih =>
    intro k c place hj
    obtain ⟨x, hx⟩ : (Finset.univ.image place)ᶜ.Nonempty := Finset.card_pos.1 (by omega)
    let i : ι := Classical.arbitrary ι
    let c₀ : Bool → WordKind ι := fun b => (b, ⟨[i], by simp⟩)
    choose θ hθ using fun b => exists_partConstant (n := n) (N := N) hA (c₀ b)
    let γ : Bool → (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ := fun b y =>
      wedgeForm (d + 0) [⟨d, κ y⟩, ⟨0, pointForm x (θ b).1 y⟩]
    have hγ : ∀ b, IsSmoothOnCompactification (γ b) := fun b =>
      isSmoothOnCompactification_wedge hκ (isSmoothOnCompactification_pointForm x (θ b).2.1)
    have hP : ∀ b, placedValue oN place (γ b) c ∈ P k c := fun b => by
      have h := h₂ k (c₀ b) c 0 (θ b) _ (ih (k + 1) (Fin.cons (c₀ b) c) (Fin.cons x place) ?_)
      · rw [fieldDerivative_placedValue, Submodule.smul_mem_iff _ (by
          exact_mod_cast Units.ne_zero _)] at h
        exact h
      · rw [show Finset.univ.image (Fin.cons x place : Fin (k + 1) → Fin m) =
            insert x (Finset.univ.image place) by
          ext z
          simp [Fin.exists_fin_succ, eq_comm], Finset.compl_insert, Finset.card_erase_of_mem hx, hj]
        rfl
    have hsum : placedValue (aPart := aPart) oN place κ c =
        placedValue oN place (γ true) c + placedValue oN place (γ false) c := by
      refine Eq.trans (congrArg (fun κ => placedValue oN place κ c) ?_) (placedValue_add place
        (isLogForm_of_isSmoothOnCompactification (hγ true))
        (isLogForm_of_isSmoothOnCompactification (hγ false)) c)
      funext y
      have h : ∀ b, γ b y = ((bif b then aPart else aPartᶜ).indicator (fun _ => (1 : ℝ)) (y x)) •
          κ y := fun b => by
        refine Eq.trans ?_ (wedgeForm_constant (κ y) _)
        simp only [γ, pointForm, hθ]
        rfl
      rw [Pi.add_apply, h, h, ← add_smul]
      by_cases hy : y x ∈ aPart <;> simp [hy]
    rw [hsum]
    exact add_mem (hP true) (hP false)

/-- **The regular functionals are the smallest class** of functionals that contains those with
smooth forms and a field at every point and admits the operators `∫ θ δ/δ[𝔸^I]`. -/
theorem isConfigurationSum_iff_forall_fieldDerivative (hA : IsClopen aPart) {c : Fin k → WordKind ι}
    {Φ : FieldFunction n N aPart c} : IsConfigurationSum oN c Φ ↔
      ∀ P : ∀ (k : ℕ) (c : Fin k → WordKind ι), Submodule ℂ (FieldFunction n N aPart c),
        (∀ (k : ℕ) (c : Fin k → WordKind ι), smoothSpan oN c ≤ P k c) →
        (∀ (k : ℕ) (c₀ : WordKind ι) (c : Fin k → WordKind ι) (r : ℕ)
          (θ : KindForms n N aPart (c₀.inDegree r)), ∀ Ψ ∈ P (k + 1) (Fin.cons c₀ c),
            fieldDerivative θ Ψ ∈ P k c) → Φ ∈ P k c := by
  constructor
  · rintro ⟨ts, hts⟩ P h₁ h₂
    refine mem_of_eq_sum hts fun t => ?_
    have h : t.value oN c = t.weight • placedValue (aPart := aPart) oN t.place t.kernel c :=
      funext₂ fun _ _ => mul_assoc _ _ _
    rw [h]
    refine Submodule.smul_mem _ _ ?_
    rcases isEmpty_or_nonempty ι with hι | hι
    · obtain rfl : k = 0 := by
        by_contra hk
        obtain ⟨i, -⟩ := List.exists_mem_of_ne_nil _ (c ⟨0, Nat.pos_of_ne_zero hk⟩).2.2
        exact hι.elim i
      exact h₁ 0 c (smoothSpan_eq_top (aPart := aPart) (oN := oN) c ▸ Submodule.mem_top)
    · exact placedValue_mem_of_fieldDerivative hA t.isSmooth h₁ h₂ _ k c t.place rfl
  · intro h
    exact h (fun _ c => regularSpan oN c) (fun _ c => smoothSpan_le_regularSpan c)
      fun _ _ _ _ θ _ hΨ => isConfigurationSum_fieldDerivative θ hΨ

end QuantisationTheory.BVBFV

end
