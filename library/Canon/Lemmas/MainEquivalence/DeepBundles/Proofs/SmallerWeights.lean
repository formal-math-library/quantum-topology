import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualRepresentations
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.CarriedCrystals
import Canon.Lemmas.MainEquivalence.DeepBundles.BorelBounds
import Canon.Lemmas.MainEquivalence.DeepBundles.MaximalLevi
import Canon.Lemmas.MainEquivalence.DeepCoweights.LowerWeights
import Canon.Lemmas.SatakeTheory.CohomologyNotions.OppositeOrbits

/-!
# Degrees of bundles that belong to smaller weights

Let `μ` be a dominant coweight that is orthogonal to all simple roots but one, and `ν` a smaller
dominant coweight than a large multiple `m • μ`.  Bundles with a reduction to the Borel subgroup of
degree `q - ν` have smaller degrees than those of degree `q - m • μ`, in terms of the fundamental
representations.

## Main results

* `HopfAlgebra.CellDatum.FundamentalRep.mul_le_apply`,
  `HopfAlgebra.CellDatum.FundamentalRep.mul_lt_apply`: smaller dominant coweights on the weights of
  a fundamental representation.
* `HopfAlgebra.CellDatum.exists_forall_ofBorelDegree_sub_le`: the degrees.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicSet ClassicalLanglands ClassicalLanglands.BunG CurveField LanglandsSpectral
  LanglandsStatement MainEquivalence TensorProduct HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace HopfAlgebra.CellDatum

namespace FundamentalRep

section

variable {k H Λ ι Y : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base} {i : ι} {n : ℕ}
  (U : D.FundamentalRep b i n) {μ : Module.Dual ℤ Λ} (hμ : ∀ j ∈ b.support, μ (D.P.root j) ≤ 0)

include hμ

/-- A coweight that is not positive on the simple roots is least at the highest weight. -/
theorem apply_le (p : Fin (n + 1)) : μ (U.weight 0) ≤ μ (U.weight p) := by
  obtain rfl | hp := eq_or_ne p 0
  · exact le_rfl
  obtain ⟨m, -, h⟩ := U.exists_eq_add p hp
  rw [h, map_add, map_sum]
  refine add_le_of_nonpos_right (Finset.sum_nonpos fun j hj ↦ ?_)
  rw [map_nsmul]
  exact nsmul_nonpos (hμ j hj) _

/-- It is less there than at all other weights if it is negative on the simple root that occurs in
all differences. -/
theorem apply_lt (hi : i ∈ b.support) (h₀ : μ (D.P.root i) < 0) {p : Fin (n + 1)} (hp : p ≠ 0) :
    μ (U.weight 0) < μ (U.weight p) := by
  obtain ⟨m, hm, h⟩ := U.exists_eq_add p hp
  rw [h, map_add, map_sum]
  refine add_lt_of_neg_right _ (Finset.sum_neg' (fun j hj ↦ ?_) ⟨i, hi, ?_⟩)
  · rw [map_nsmul]
    exact nsmul_nonpos (hμ j hj) _
  · rw [map_nsmul]
    exact smul_neg_of_pos_of_neg hm h₀

end

variable {k H Λ ι : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Finite ℤ Λ]
  [Module.Free ℤ Λ] {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base} {i : ι} {n : ℕ}
  (U : D.FundamentalRep b i n) (hH : IsReductive k H) {P : Pinning k H Λ} (hD : D.torus = P.torus)

include hH hD

/-- **The weights of a fundamental representation** are stable under simple reflections. -/
theorem reflection_mem {b' : D.P.Base} (hb : P.HasBasedRootDatum D.P b') {j : ι}
    (hj : j ∈ b'.support) {x : Λ} (hx : x ∈ Set.range U.weight) :
    D.P.reflection j x ∈ Set.range U.weight := by
  obtain ⟨p, rfl⟩ := hx
  have h : FDComod.weightSpace P.torus (FDComod.ofMatrix U.c U.isComatrix) (U.weight p) ≠ ⊥ := by
    rw [← hD]
    exact fun h ↦ one_ne_zero (α := k) (by
      have := (Submodule.mem_bot k).1 (h ▸ U.single_mem_weightSpace_weight p)
      simpa using congrFun this p)
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (P.weightSpace_reflection_ne_bot hH hb h hj)
  by_contra hn
  exact hv₀ (funext fun q ↦ U.apply_eq_zero (hD ▸ hv) fun h ↦ hn ⟨q, h⟩)

variable [Finite ι] [D.P.IsReduced] (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (R : RootDecomposition P.torus D.P) {μ ν : Module.Dual ℤ Λ}
  (hν : P.toBorelTorus.IsDominant ν.toAddMonoidHom) {m : ℕ}
  (hle : P.toBorelTorus.DominanceLE ν.toAddMonoidHom (m • μ).toAddMonoidHom)

include hev R hν hle

/-- **Smaller dominant coweights are not smaller on the weights** of a fundamental representation
than the least value. -/
theorem mul_le_apply (hμ : ∀ j ∈ b.support, μ (D.P.root j) ≤ 0) (p : Fin (n + 1)) :
    m * μ (U.weight 0) ≤ ν (U.weight p) := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨b', -, hb, hpos⟩ := BorelTorus.exists_base_of_torus_eq (P' := P.toBorelTorus) R rfl
  obtain ⟨_, ⟨p', rfl⟩, h⟩ := exists_toLinearMap_le
    (fun j hj x ↦ U.reflection_mem hH hD hb (j := j) hj (x := x)) (Set.finite_range _)
    ((BorelTorus.isDominant_iff hev hpos).1 hν) ((BorelTorus.dominanceLE_iff hev hb hpos).1 hle)
    ⟨p, rfl⟩
  rw [hev, hev] at h
  exact (mul_le_mul_of_nonneg_left (U.apply_le hμ p') (Nat.cast_nonneg m)).trans
    ((nsmul_eq_mul _ _).ge.trans h)

/-- They are larger at the highest weight, and much larger at the other weights, if the coweight is
negative on the simple root of the representation and vanishes on the others. -/
theorem mul_lt_apply (hμ : P.toBorelTorus.IsDominant μ.toAddMonoidHom) (hne : ν ≠ m • μ)
    (hi : i ∈ b.support) (h₀ : μ (D.P.root i) < 0)
    (h₀' : ∀ j ∈ b.support, j ≠ i → μ (D.P.root j) = 0) :
    m * μ (U.weight 0) < ν (U.weight 0) ∧
      ∀ p ≠ 0, m * (2 * μ (U.weight 0) + 1) ≤ 2 * ν (U.weight p) := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨b', -, hb, hpos⟩ := BorelTorus.exists_base_of_torus_eq (P' := P.toBorelTorus) R rfl
  have hlt {p} := U.apply_lt (fun j hj ↦ by
    obtain rfl | h := eq_or_ne j i
    · exact h₀.le
    · exact (h₀' j hj h).le) hi h₀ (p := p)
  have hS j hj x := U.reflection_mem hH hD hb (j := j) hj (x := x)
  have hμ' := (BorelTorus.isDominant_iff hev hpos).1 hμ
  have hν' := (BorelTorus.isDominant_iff hev hpos).1 hν
  have hz : (m : ℤ) • μ.toAddMonoidHom = (m • μ).toAddMonoidHom := natCast_zsmul _ _
  have hle' := hz ▸ (BorelTorus.dominanceLE_iff hev hb hpos).1 hle
  have hlt' : ∀ x ∈ Set.range U.weight, x ≠ U.weight 0 →
      D.P.toLinearMap (U.weight 0) μ.toAddMonoidHom < D.P.toLinearMap x μ.toAddMonoidHom := by
    rintro _ ⟨p, rfl⟩ hp
    rw [hev, hev]
    exact hlt fun h ↦ hp (congrArg _ h)
  refine ⟨?_, fun p hp ↦ ?_⟩
  · have h := mul_lt_toLinearMap hS ⟨0, rfl⟩ hμ' hlt' (fun j _ ↦ root'_eq_zero_of_coroot'_eq_zero
      (j₀ := ⟨i, hi⟩) (fun j hj h ↦ U.coroot'_eq_zero j hj h) U.coroot'_pos.ne'
      fun j hj h ↦ (hev _ _).trans (h₀' j hj h)) hν' hle'
        fun h ↦ hne (LinearMap.toAddMonoidHom_injective (h.trans hz))
    rwa [hev, hev] at h
  · have h := mul_le_two_mul_toLinearMap hS ⟨0, rfl⟩ hμ' hlt' (Set.finite_range _) hν'
      (Nat.cast_nonneg m) hle' ⟨p, rfl⟩ fun h ↦ (hlt hp).ne' (congrArg μ h)
    rwa [hev, hev] at h

end FundamentalRep

variable {k H Λ ι F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ] [Finite ι]
  {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] (hev : ∀ x l, D.P.toLinearMap x l = l x)
  {b : D.P.Base} {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i))
  [Field F] [Algebra k F] [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  (hH : IsReductive k H) {P : Pinning k H Λ} (R : RootDecomposition P.torus D.P)
  (hD : D.torus = P.torus) {μ : Module.Dual ℤ Λ} (hμ : P.toBorelTorus.IsDominant μ.toAddMonoidHom)
  {j₀ : b.support} (hj₀ : μ (D.P.root j₀) < 0) (hj₀' : ∀ j ∈ b.support, j ≠ j₀ → μ (D.P.root j) = 0)

include hev hψ hδ hH R hD hμ hj₀ hj₀' in
/-- **Bundles that belong to smaller weights** have smaller degrees. -/
theorem exists_forall_ofBorelDegree_sub_le (q : Module.Dual ℤ Λ) :
    ∃ (N : ℕ) (B : ℤ), ∀ m ≥ N, ∀ θ : b.support → ℤ,
      (q - m • μ) ((V j₀).weight 0) ≤ θ j₀ + 1 →
      (∀ i ≠ j₀, (q - m • μ) ((V i).weight 0) + B ≤ θ i) → ∀ ν : Module.Dual ℤ Λ,
        P.toBorelTorus.IsDominant ν.toAddMonoidHom →
        P.toBorelTorus.DominanceLE ν.toAddMonoidHom (m • μ).toAddMonoidHom → ν ≠ m • μ →
          ofBorelDegree (X := X) P.toBorelTorus {q - ν} ≤ fun y : BunPoint X (hopfGroup k H) ↦
            ∀ i, (restriction C y).family.LineDegreeLE (V i).c δ (genus k F) (θ i) := by
  let A : ℤ := ∑ i, ∑ p, |q ((V i).weight p) - q ((V i).weight 0)|
  have hA (i p) : q ((V i).weight p) - q ((V i).weight 0) ≤ A :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun p ↦
      |q ((V i).weight p) - q ((V i).weight 0)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ p, |q ((V i).weight p) - q ((V i).weight 0)|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)))
  have hμ' : ∀ j ∈ b.support, μ (D.P.root j) ≤ 0 := fun j hj ↦ by
    obtain h | h := eq_or_ne j (j₀ : ι)
    · exact h ▸ hj₀.le
    · exact (hj₀' j hj h).le
  refine ⟨(4 * genus k F + 2 * δ + 2 + 2 * A).toNat, 2 * genus k F + δ + A,
    fun m hm θ h₀ h₁ ν hν hle hne y hy i ↦ ?_⟩
  obtain ⟨E₀, d, rfl, hft, hd, ⟨f⟩⟩ := hy
  have e (x : Λ) : (q - m • μ) x = q x - m * μ x := congrArg (q x - ·) (nsmul_eq_mul _ _)
  have hχ := hD ▸ (V i).torus_c
  obtain hi | rfl := ne_or_eq i j₀
  · refine lineDegreeLE_of_hasBorelDegree hψ hδ hH hd hft (V i).isComatrix hχ f fun p ↦ ?_
    have h₂ := (V i).mul_le_apply hH hD hev R hν hle hμ' p
    have h₃ := h₁ i hi
    have h₄ := hA i p
    rw [e] at h₃
    change _ < _ - (q _ - ν _)
    omega
  · obtain ⟨h₂, h₃⟩ := (V i).mul_lt_apply hH hD hev R hν hle hμ hne i.2 hj₀ hj₀'
    rw [e] at h₀
    refine lineDegreeLE_of_hasBorelDegree_of_lowest hψ hδ hH hd hft (V i).isComatrix hχ f hμ
      (q := 0) (fun p ↦ (V i).apply_lt hμ' i.2 hj₀) ?_ fun p hp ↦ ?_
    · change q _ - ν _ ≤ _
      omega
    · have h₄ := hA i p
      have h₅ := h₃ p hp
      rw [mul_add, mul_left_comm, mul_one] at h₅
      change _ < _ - (q _ - ν _)
      omega

end HopfAlgebra.CellDatum

end
