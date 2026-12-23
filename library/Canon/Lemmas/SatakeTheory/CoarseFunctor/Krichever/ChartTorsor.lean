import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.OpenTorsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PuncturedChart

/-!
# Torsors on a chart that contains the point

Let a torsor on a curve without one point be given by the expansions of its functions at the point.
On a chart that contains the point its functions are combinations of these expansions over the
functions on the chart without the point, and the connection extends the torsor across the point:
the combinations without pole are a torsor on the whole chart with a connection.

## Main definitions

* `SatakeTheory.CoarseFunctor.regularSeries`: the series without pole.
* `SatakeTheory.CoarseFunctor.expansionAlgebra`: series as an algebra over the functions on a chart.
* `SatakeTheory.CoarseFunctor.chartFunctions`: the functions of the torsor on a chart.

## Main results

* `SatakeTheory.CoarseFunctor.IsPuncturedChart.exists_isTorsorOrder`: the torsor on a chart.
-/

noncomputable section

universe u

open HopfAlgebra LaurentSeries Matrix RightComodule TensorProduct
open LanglandsStatement.ProjectiveLine (baseDerivation)

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

variable (k) in
/-- The series without pole. -/
def regularSeries (R : Type*) [CommRing R] [Algebra k R] : Subalgebra k R⸨X⸩ where
  carrier := {x | ∀ m < 0, x.coeff m = 0}
  mul_mem' hx hy := by simpa using (coeff_mul_of_lt hx hy).1
  add_mem' hx hy m hm := by rw [HahnSeries.coeff_add, hx m hm, hy m hm, add_zero]
  algebraMap_mem' c m hm := HahnSeries.coeff_single_of_ne hm.ne

/-- The functions on a chart act on the series at a point of the chart. -/
abbrev expansionAlgebra (R : Type*) [CommRing R] [Algebra k R] {A : Type*} [CommRing A]
    [Algebra k A] (e : A →ₐ[k] k⸨X⸩) : Algebra (R ⊗[k] A) R⸨X⸩ :=
  (expandOver R e).toRingHom.toAlgebra

variable {R : Type u} [CommRing R] [Algebra k R]

theorem mapSeries_mem_regularSeries {x : k⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0) :
    mapSeries (Algebra.ofId k R) x ∈ regularSeries k R := fun m hm => by
  rw [coeff_mapSeries, hx m hm, map_zero]

/-- A field is a combination of fields for which the derivatives of some functions have sum one. -/
theorem rTensor_seriesField {H : Type u} [CommRing H] [Algebra k H] {ι : Type*} [Fintype ι]
    {θ f : ι → k⸨X⸩} (hθf : ∑ i, θ i * derivative k (f i) = 1) (h : k⸨X⸩) (z : R⸨X⸩ ⊗[k] H) :
    ((seriesField (mapSeries (Algebra.ofId k R) h)).restrictScalars k :
      R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z =
        ∑ i, (mapSeries (Algebra.ofId k R) (h * derivative k (f i)) ⊗ₜ 1) *
          ((seriesField (mapSeries (Algebra.ofId k R) (θ i))).restrictScalars k :
            R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z := by
  induction z with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz, mul_add, Finset.sum_add_distrib]
  | tmul x a =>
    have hh : mapSeries (Algebra.ofId k R) h = ∑ i, mapSeries (Algebra.ofId k R)
        (h * derivative k (f i)) * mapSeries (Algebra.ofId k R) (θ i) := by
      conv_lhs => rw [← mul_one h, ← hθf, Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← map_mul]; congr 1; ring
    simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← sum_tmul]
    refine congrArg (· ⊗ₜ a) ?_
    change mapSeries (Algebra.ofId k R) h * derivative R x = _
    rw [hh, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc ..

/-- The functions of a torsor on a chart: combinations without pole of the functions `T` on the
curve without the point; `S` are the functions on the chart without the point. -/
def chartFunctions {H : Type u} [CommRing H] [Algebra k H] (S : Subalgebra k k⸨X⸩)
    (T : Set (R⸨X⸩ ⊗[k] H)) : Set (R⸨X⸩ ⊗[k] H) :=
  {z | z ∈ Algebra.adjoin (functionsOver R S) T ∧
    z ∈ (Algebra.TensorProduct.map (regularSeries k R).val (AlgHom.id k H)).range}

theorem chartFunctions_mono {H : Type u} [CommRing H] [Algebra k H] {S S' : Subalgebra k k⸨X⸩}
    (hS : S ≤ S') (T : Set (R⸨X⸩ ⊗[k] H)) : chartFunctions S T ⊆ chartFunctions S' T := by
  rintro z ⟨hz, hz'⟩
  refine ⟨?_, hz'⟩
  clear hz'
  induction hz using Algebra.adjoin_induction with
  | mem z hz => exact Algebra.subset_adjoin hz
  | algebraMap s =>
    exact Subalgebra.algebraMap_mem _
      (⟨s, Algebra.adjoin_mono (Set.image_mono hS) s.2⟩ : functionsOver R S')
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

namespace IsPuncturedChart

variable {B : Subalgebra k k⸨X⸩} {A : Type u} [CommRing A] [Algebra k A] {e : A →ₐ[k] k⸨X⸩}
  {d : Derivation k A A} {h : k⸨X⸩} {S : Subalgebra k k⸨X⸩}
  (hA : IsPuncturedChart (B : Set k⸨X⸩) e d h S)

include hA

theorem expandOver_mem (z : R ⊗[k] A) : expandOver R e z ∈ functionsOver R S :=
  mem_functionsOver.2 (Submodule.span_mono (Set.image_mono (Set.range_subset_iff.2 hA.mem))
    ((mem_range_expandOver e).1 ⟨z, rfl⟩))

theorem expandOver_mem_regularSeries (z : R ⊗[k] A) : expandOver R e z ∈ regularSeries k R := by
  induction z with
  | zero => rw [map_zero]; exact zero_mem _
  | add y z hy hz => rw [map_add]; exact add_mem hy hz
  | tmul r a =>
    intro m hm
    rw [expandOver_tmul, HahnSeries.coeff_smul,
      mapSeries_mem_regularSeries (hA.coeff_eq_zero a) m hm, smul_zero]

/-- The functions on the chart are those without pole at the point. -/
theorem mem_range_expandOver {s : R⸨X⸩} (hs : s ∈ functionsOver R S) (hs' : s ∈ regularSeries k R) :
    s ∈ (expandOver R e).range :=
  (CoarseFunctor.mem_range_expandOver e).2 (Submodule.span_mono
    (Set.image_mono fun s hs => hA.exists_eq s hs.1 hs.2)
    (mem_span_of_coeff_eq_zero (E := Subalgebra.toSubmodule S) (N := Set.Iio 0)
      (mem_functionsOver.1 hs) hs'))

theorem seriesField_mem_regularSeries {x : R⸨X⸩} (hx : x ∈ regularSeries k R) :
    seriesField (mapSeries (Algebra.ofId k R) h) x ∈ regularSeries k R :=
  mul_mem (mapSeries_mem_regularSeries hA.coeff_field) fun m hm => by
    change (derivative R x).coeff m = 0
    rw [derivative_apply, hasseDeriv_coeff]
    rcases (show m + ((1 : ℕ) : ℤ) ≤ 0 by omega).lt_or_eq with h0 | h0
    · rw [hx _ h0, smul_zero]
    · rw [Ring.choose_one_right, h0, zero_smul]

theorem seriesField_expandOver (z : R ⊗[k] A) :
    seriesField (mapSeries (Algebra.ofId k R) h) (expandOver R e z) =
      expandOver R e (baseDerivation R d z) := by
  induction z with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]
  | tmul r a =>
    change _ = expandOver R e (r ⊗ₜ d a)
    rw [expandOver_tmul, expandOver_tmul, hA.map_field, map_mul, mapSeries_derivative,
      Derivation.map_smul]
    rfl

/-- A function that vanishes at the point kills poles. -/
theorem exists_pow_mul_mem (y : A) (x : R⸨X⸩) :
    ∃ N : ℕ, expandOver R e (1 ⊗ₜ (y - algebraMap k A ((e y).coeff 0))) ^ N * x ∈
      regularSeries k R := by
  set q := expandOver R e (1 ⊗ₜ (y - algebraMap k A ((e y).coeff 0))) with hq'
  have hq : ∀ m < 1, q.coeff m = 0 := fun m hm => by
    rw [hq', expandOver_tmul, one_smul, coeff_mapSeries, map_sub, HahnSeries.coeff_sub, e.commutes]
    rcases eq_or_ne m 0 with rfl | h0
    · rw [show (algebraMap k k⸨X⸩ ((e y).coeff 0)).coeff 0 = (e y).coeff 0 from
        HahnSeries.coeff_single_same .., sub_self, map_zero]
    · rw [show (algebraMap k k⸨X⸩ ((e y).coeff 0)).coeff m = 0 from
        HahnSeries.coeff_single_of_ne h0, hA.coeff_eq_zero _ _ (by omega), sub_zero, map_zero]
  have hqN (N : ℕ) : ∀ m < (N : ℤ), (q ^ N).coeff m = 0 := by
    induction N with
    | zero =>
      intro m hm
      rw [pow_zero]
      exact HahnSeries.coeff_single_of_ne (by omega)
    | succ N ih =>
      rw [pow_succ]
      exact_mod_cast (coeff_mul_of_lt ih hq).1
  exact ⟨(-x.order).toNat, fun m hm => (coeff_mul_of_lt (hqN (-x.order).toNat)
    (fun _ => HahnSeries.coeff_eq_zero_of_lt_order)).1 m (by omega)⟩

/-- **The torsor on a chart**: `T` is a torsor on the curve without the point, and `θ` are fields
that keep it.  Combinations without pole are a torsor on the chart, kept by the field of the
chart. -/
theorem exists_isTorsorOrder [CharZero k] {y : A} (hy : IsUnit (d y)) {H : Type u} [CommRing H]
    [HopfAlgebra k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H)} (hT : IsTorsorOrder T) {ι : Type*}
    [Fintype ι] {θ f : ι → k⸨X⸩} (hf : ∀ i, f i ∈ B) (hθf : ∑ i, θ i * derivative k (f i) = 1)
    (hθT : ∀ i, ∀ z ∈ T, ((seriesField (mapSeries (Algebra.ofId k R) (θ i))).restrictScalars k :
      R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z ∈ T) :
    letI := expansionAlgebra R e
    ∃ T' : Subalgebra (R ⊗[k] A) (R⸨X⸩ ⊗[k] H), IsTorsorOrder T' ∧
      (T' : Set (R⸨X⸩ ⊗[k] H)) = chartFunctions S T ∧
      ∀ z ∈ T', ((seriesField (mapSeries (Algebra.ofId k R) h)).restrictScalars k :
        R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z ∈ T' := by
  let : Algebra (R ⊗[k] A) R⸨X⸩ := expansionAlgebra R e
  have : IsScalarTower k (R ⊗[k] A) R⸨X⸩ :=
    .of_algebraMap_eq fun c => ((expandOver R e).commutes c).symm
  let : Algebra (functionsOver R B) (functionsOver R S) :=
    (Subalgebra.inclusion (Algebra.adjoin_mono (Set.image_mono hA.subset))).toRingHom.toAlgebra
  have : IsScalarTower (functionsOver R B) (functionsOver R S) R⸨X⸩ :=
    .of_algebraMap_eq fun _ => rfl
  let : Algebra (R ⊗[k] A) (functionsOver R S) :=
    ((expandOver R e).toRingHom.codRestrict (functionsOver R S) hA.expandOver_mem).toAlgebra
  have : IsScalarTower (R ⊗[k] A) (functionsOver R S) R⸨X⸩ := .of_algebraMap_eq fun _ => rfl
  let D : Derivation k R⸨X⸩ R⸨X⸩ := (seriesField (mapSeries (Algebra.ofId k R) h)).restrictScalars k
  let T₁ := Algebra.adjoin (functionsOver R S) (T : Set (R⸨X⸩ ⊗[k] H))
  have hDT₁ : ∀ z ∈ T₁, (D : R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z ∈ T₁ := fun z hz => by
    refine rTensor_mem_adjoin (fun s => ?_) (fun z hz => ?_) hz
    · exact ⟨⟨_, seriesField_mem_functionsOver hA.field_mem s.2⟩, rfl⟩
    · rw [rTensor_seriesField hθf]
      refine sum_mem fun i _ => mul_mem ?_ (Algebra.subset_adjoin (hθT i z hz))
      exact T₁.algebraMap_mem ⟨_, Algebra.subset_adjoin
        ⟨_, hA.field_mem _ (hA.subset (hf i)), rfl⟩⟩
  have hDK : ∀ x ∈ regularSeries k R, D x ∈ regularSeries k R :=
    fun x => hA.seriesField_mem_regularSeries
  have := DivisionRing.toRatAlgebra (R := k)
  have : Algebra ℚ (R ⊗[k] A) := ((algebraMap k (R ⊗[k] A)).comp (algebraMap ℚ k)).toAlgebra
  refine ⟨regularPart (regularSeries k R) hA.expandOver_mem_regularSeries T₁,
    isTorsorOrder_regularPart hμ hc hgen (isTorsorOrder_adjoin hμ hc hgen hT)
      (fun s => hA.mem_range_expandOver s.2) (D := D) (d := (baseDerivation R d).restrictScalars ℤ)
      hA.seriesField_expandOver hDK hDT₁ (g := 1 ⊗ₜ (y - algebraMap k A ((e y).coeff 0))) ?_
      fun x => ?_, rfl, fun z hz => rTensor_mem_regularPart hDK hDT₁ hz⟩
  · suffices h1 : IsUnit ((1 : R) ⊗ₜ[k] d (y - algebraMap k A ((e y).coeff 0))) from h1
    rw [map_sub, d.map_algebraMap, sub_zero]
    exact hy.map (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)
  · obtain ⟨N, hN⟩ := hA.exists_pow_mul_mem y x
    refine ⟨N, ?_⟩
    rw [Algebra.smul_def, map_pow]
    exact hN

end IsPuncturedChart

end SatakeTheory.CoarseFunctor
