/-
Functionals of composite boundary fields with logarithms at the corners of the configurations.
-/
import Canon.FieldTheoryResults.BVBFV.StateSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Functionals with logarithms at the corners

A regular functional of `FieldTheoryResults.BVBFV.IsRegularState` is a combination of integrals of smooth
forms over compactified configurations, some of whose points carry no field.  When these points are
integrated out the forms get logarithms of the scales at the corners.  This file has the
functionals given by such forms on the points that carry fields.

## Main definitions

* `FieldTheoryResults.BVBFV.CornerTerm`: a term of such a functional.
* `FieldTheoryResults.BVBFV.IsLogSum`: a finite combination of terms.
* `FieldTheoryResults.BVBFV.IsLogRegular`: a functional such that it and its derivation are of this kind.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- A term of a functional with logarithms at the corners: a coefficient, a number of points, the
point at which each field sits, every point carrying at least one, and a form on configurations of
the points. -/
structure CornerTerm (n : ℕ) (N : Type) (k : ℕ) where
  /-- The coefficient. -/
  weight : ℂ
  /-- The number of points. -/
  points : ℕ
  /-- The point of each field. -/
  place : Fin k → Fin points
  /-- Every point carries a field. -/
  surjective_place : Function.Surjective place
  /-- The degree of the form. -/
  degree : ℕ
  /-- The form. -/
  kernel : (Fin points → N) → PowerVector n points [⋀^Fin degree]→L[ℝ] ℝ

variable {ι : Type} {aPart : Set N} {k : ℕ}

/-- The form of a term is smooth on the configurations of distinct points, in products of
charts. -/
def CornerTerm.IsSmooth (t : CornerTerm n N k) : Prop :=
  ∀ c : Fin t.points → N, ContDiffOn ℝ ∞
    (fun u : PowerVector n t.points =>
      (t.kernel fun v => (extChartAt (𝓡 n) (c v)).symm (u v)).compContinuousLinearMap
        (ContinuousLinearMap.pi fun v =>
          (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
            tangentCoordChange (𝓡 n) (c v) ((extChartAt (𝓡 n) (c v)).symm (u v))
              ((extChartAt (𝓡 n) (c v)).symm (u v))).comp (ContinuousLinearMap.proj v)))
    {u | (∀ v, u v ∈ (extChartAt (𝓡 n) (c v)).target) ∧
      Function.Injective fun v => (extChartAt (𝓡 n) (c v)).symm (u v)}

/-- The form of a term wedged with the pulled-back fields, as an integrand on configurations. -/
def CornerTerm.integrand (t : CornerTerm n N k) (c : Fin k → FieldKind ι)
    (β : ∀ a, KindForms n N aPart (c a)) :
    (Fin 0 → Empty) → (Fin t.points → N) →
      (Fin (0 * (n + 1) + t.points * n) → ConfigurationVector n 0 t.points) → ℂ :=
  fun _ y w =>
    (wedgeValue (⟨t.degree, t.kernel y⟩ :: List.ofFn fun a =>
      (⟨(c a).2.2, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (c a).2.2]→L[ℝ] ℝ from
          (β a).1 (y (t.place a))).compContinuousLinearMap
            (ContinuousLinearMap.proj (t.place a))⟩ : HomForm (PowerVector n t.points)))
      (fun r => (w r).2) : ℂ)

/-- The exponent of the Koszul sign that brings the parameters of the fields in front of the
integral: each passes the integral, the form of the term and the forms of the fields before it. -/
def CornerTerm.parameterExponent (t : CornerTerm n N k) (c : Fin k → WordKind ι)
    (q : Fin k → ℕ) : ℤ :=
  ∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) *
    ((t.points * n + t.degree + ∑ b ∈ Finset.univ.filter (fun b => b < a), q b : ℕ) : ℤ)

/-- The product over the sets `S` of at least two points of the powers `p S` of the logarithm of
their scale. -/
def logarithmicMonomial {D m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin D))
    (p : Finset (Fin m) → ℕ) : ℝ :=
  ∏ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => 2 ≤ S.card),
    Real.log (clusterScale x S) ^ p S

/-- The form of a term extends to the compactified configurations up to logarithms: for every
smooth embedding of `N` in a Euclidean space it is a finite sum of products of powers of the
logarithms of the scales with pull-backs of smooth forms along the blow-up map. -/
def CornerTerm.HasLogarithmicCorners (t : CornerTerm n N k) : Prop :=
  ∀ (D : ℕ) (ε : N → EuclideanSpace ℝ (Fin D)),
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε → Topology.IsEmbedding ε →
    (∀ y, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y)) →
    ∃ (J : ℕ) (p : Fin J → Finset (Fin t.points) → ℕ)
      (Θ : Fin J → BlowupSpace D t.points →
        BlowupSpace D t.points [⋀^Fin t.degree]→L[ℝ] ℝ),
      (∀ j, ContDiff ℝ ∞ (Θ j)) ∧
      ∀ y, Function.Injective y → ∀ w,
        t.kernel y w = ∑ j, logarithmicMonomial (ε ∘ y) (p j) * blowupPullback ε (Θ j) y w

variable [T2Space N] [CompactSpace N]

/-- The value of a term on composite fields of form degrees `q`, the parameters of the fields
standing on the left: its coefficient times the Koszul sign times the integral. -/
def CornerTerm.value (oN : Manifold.Orientation (𝓡 n) N) (t : CornerTerm n N k)
    (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) : ℂ :=
  t.weight * (((t.parameterExponent c q).negOnePow : ℤˣ) : ℤ) *
    configurationIntegral (emptyOrientation n) oN (t.integrand (fun a => (c a).inDegree (q a)) β)

/-- The function `Φ` of `k` composite fields is a finite linear combination of absolutely
convergent integrals over configurations of distinct points of a form wedged with the fields that is
smooth on the compactified configurations up to logarithms of the scales. -/
def IsLogSum (oN : Manifold.Orientation (𝓡 n) N) (c : Fin k → WordKind ι)
    (Φ : FieldFunction n N aPart c) : Prop :=
  ∃ ts : List (CornerTerm n N k),
    (∀ t ∈ ts, t.IsSmooth ∧ t.HasLogarithmicCorners ∧
      ∀ (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
        IsConfigurationIntegrable (emptyOrientation n) oN
          (t.integrand (fun a => (c a).inDegree (q a)) β)) ∧
    ∀ q β, Φ q β = (ts.map fun t => t.value oN c q β).sum

/-- The zero function of fields is regular. -/
theorem isLogSum_zero (oN : Manifold.Orientation (𝓡 n) N) (c : Fin k → WordKind ι) :
    IsLogSum (aPart := aPart) oN c fun _ _ => 0 :=
  ⟨[], by simp, by simp⟩

/-- A sum of two regular functions of fields is regular. -/
theorem IsLogSum.add {oN : Manifold.Orientation (𝓡 n) N} {c : Fin k → WordKind ι}
    {Φ Ψ : FieldFunction n N aPart c} (hΦ : IsLogSum oN c Φ)
    (hΨ : IsLogSum oN c Ψ) :
    IsLogSum oN c fun q β => Φ q β + Ψ q β := by
  obtain ⟨ts, hts, hv⟩ := hΦ
  obtain ⟨us, hus, hw⟩ := hΨ
  refine ⟨ts ++ us, fun t ht => ?_, fun q β => by simp [hv, hw]⟩
  rcases List.mem_append.1 ht with h | h
  exacts [hts t h, hus t h]

/-- A multiple of a regular function of fields is regular. -/
theorem IsLogSum.const_mul {oN : Manifold.Orientation (𝓡 n) N}
    {c : Fin k → WordKind ι} {Φ : FieldFunction n N aPart c}
    (hΦ : IsLogSum oN c Φ) (z : ℂ) :
    IsLogSum oN c fun q β => z * Φ q β := by
  obtain ⟨ts, hts, hv⟩ := hΦ
  refine ⟨ts.map fun t => { t with weight := z * t.weight }, ?_, fun q β => ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hts u hu
  · simp only [hv]
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [CornerTerm.value, Function.comp_apply, mul_assoc]
    rfl

variable {ρ : Type} {deg : ρ → ℕ}

/-- The de Rham differential of the fields on one variable: none for a residual coordinate. -/
def fieldDifferential :
    (compositeSpace n N ι ρ aPart deg).Point → List (compositeSpace n N ι ρ aPart deg).Point
  | ⟨Sum.inl _, _⟩ => []
  | ⟨Sum.inr (inA, I, q), α⟩ =>
      [⟨Sum.inr (inA, I, q + 1),
        signedDerivative (bif inA then aPart else aPartᶜ)
          (compositeDegree n inA I.1.length - q) q α⟩]

/-- The recursion of `FieldTheoryResults.BVBFV.fieldDerivation`: `pre` is the part of the list passed. -/
def fieldDerivationAux {R : Type} [Ring R]
    (F : List (compositeSpace n N ι ρ aPart deg).Point → R) :
    List (compositeSpace n N ι ρ aPart deg).Point →
      List (compositeSpace n N ι ρ aPart deg).Point → R
  | _, [] => 0
  | pre, x :: l =>
      koszulSign R (-1) ((compositeSpace n N ι ρ aPart deg).listDegree pre) *
          ((fieldDifferential x).map fun y => F (pre ++ y :: l)).sum +
        fieldDerivationAux F (pre ++ [x]) l

/-- The derivation by the de Rham differential of all composite fields, `Ω₀` without its constant. -/
def fieldDerivation {R : Type} [Ring R] (F : List (compositeSpace n N ι ρ aPart deg).Point → R)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) : R :=
  fieldDerivationAux F [] l

omit [T2Space N] [CompactSpace N] in
/-- The derivation of the fields is additive. -/
theorem fieldDerivation_add {R : Type} [Ring R]
    (F G : List (compositeSpace n N ι ρ aPart deg).Point → R) :
    fieldDerivation (F + G) = fieldDerivation F + fieldDerivation G := by
  funext l
  have h : ∀ pre l, fieldDerivationAux (F + G) pre l =
      fieldDerivationAux F pre l + fieldDerivationAux G pre l := by
    intro pre l
    induction l generalizing pre with
    | nil => simp [fieldDerivationAux]
    | cons x l ih =>
      simp only [fieldDerivationAux, ih, Pi.add_apply, List.sum_map_add, mul_add]
      abel
  exact h [] l

omit [T2Space N] [CompactSpace N] in
/-- The derivation of the fields commutes with multiplication by scalars. -/
theorem fieldDerivation_smul {R : Type} [CommRing R] (a : R)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → R) :
    fieldDerivation (a • F) = a • fieldDerivation F := by
  funext l
  have h : ∀ pre l, fieldDerivationAux (a • F) pre l = a * fieldDerivationAux F pre l := by
    intro pre l
    induction l generalizing pre with
    | nil => simp [fieldDerivationAux]
    | cons x l ih =>
      simp only [fieldDerivationAux, ih, Pi.smul_apply, smul_eq_mul, List.sum_map_mul_left,
        mul_add, mul_left_comm a]
  exact h [] l

/-- On given residual variables and composite fields of given words the orders of `F` in `ħ` are
bounded below, and each of them and of its image under the de Rham derivation of the fields is a
combination of integrals with logarithms at the corners. -/
def IsLogRegular (oN : Manifold.Orientation (𝓡 n) N)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) : Prop :=
  ∀ (r : List ((Bool × ι × ρ) × ℝ)) (k : ℕ) (c : Fin k → WordKind ι),
    ∃ e₀ : ℤ, ∀ e : ℤ,
      (e < e₀ → ∀ q β, orderCoefficient F r c e q β = 0 ∧
        orderCoefficient (fieldDerivation F) r c e q β = 0) ∧
      IsLogSum oN c (orderCoefficient F r c e) ∧
      IsLogSum oN c (orderCoefficient (fieldDerivation F) r c e)

/-- Sums of regular functionals are regular. -/
theorem IsLogRegular.add {oN : Manifold.Orientation (𝓡 n) N}
    {F G : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : IsLogRegular oN F) (hG : IsLogRegular oN G) : IsLogRegular oN (F + G) := by
  intro r k c
  obtain ⟨e₀, he⟩ := hF r k c
  obtain ⟨e₁, he'⟩ := hG r k c
  refine ⟨min e₀ e₁, fun e => ⟨fun h q β => ?_, (he e).2.1.add (he' e).2.1, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (he e).1 (h.trans_le (min_le_left _ _)) q β
    obtain ⟨h3, h4⟩ := (he' e).1 (h.trans_le (min_le_right _ _)) q β
    simp only [orderCoefficient] at h1 h2 h3 h4
    simp [orderCoefficient, fieldDerivation_add, h1, h2, h3, h4]
  · rw [fieldDerivation_add]
    exact (he e).2.2.add (he' e).2.2

/-- A finite sum of regular functions of fields is regular. -/
theorem isLogSum_finsetSum {α : Type} {oN : Manifold.Orientation (𝓡 n) N}
    {c : Fin k → WordKind ι} (s : Finset α) {Φ : α → FieldFunction n N aPart c}
    (h : ∀ i ∈ s, IsLogSum oN c (Φ i)) :
    IsLogSum oN c fun q β => ∑ i ∈ s, Φ i q β := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLogSum_zero oN c
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Multiples of regular functionals by Laurent series are regular. -/
theorem IsLogRegular.smul {oN : Manifold.Orientation (𝓡 n) N}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : IsLogRegular oN F) (a : LaurentSeries ℂ) : IsLogRegular oN (a • F) := by
  intro r k c
  obtain ⟨e₀, he⟩ := hF r k c
  obtain ⟨a₀, ha⟩ : ∃ a₀ : ℤ, ∀ i, i < a₀ → a.coeff i = 0 :=
    ⟨a.order, fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi⟩
  have key : ∀ G : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ,
      (∀ q β i, i < e₀ → orderCoefficient G r c i q β = 0) →
      ∀ e, orderCoefficient (a • G) r c e = fun q β =>
        ∑ i ∈ Finset.Icc a₀ (e - e₀), a.coeff i * orderCoefficient G r c (e - i) q β := by
    intro G hG e
    funext q β
    exact coeff_mul_eq_sum_Icc ha (hG q β) e
  have h1 : ∀ q β i, i < e₀ → orderCoefficient F r c i q β = 0 :=
    fun q β i hi => ((he i).1 hi q β).1
  have h2 : ∀ q β i, i < e₀ → orderCoefficient (fieldDerivation F) r c i q β = 0 :=
    fun q β i hi => ((he i).1 hi q β).2
  refine ⟨a₀ + e₀, fun e => ⟨fun h q β => ?_, ?_, ?_⟩⟩
  · rw [fieldDerivation_smul, key F h1, key _ h2]
    dsimp only
    rw [Finset.Icc_eq_empty (by linarith)]
    simp
  · rw [key F h1]
    exact isLogSum_finsetSum _ fun i _ => (he (e - i)).2.1.const_mul (a.coeff i)
  · rw [fieldDerivation_smul, key _ h2]
    exact isLogSum_finsetSum _ fun i _ => (he (e - i)).2.2.const_mul (a.coeff i)

end FieldTheoryResults.BVBFV
