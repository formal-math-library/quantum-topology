/-
Multiplication on a product of two spaces by a class with a given restriction to the slices.
-/
import Canon.Lemmas.SingularCohomology.TotallyDisconnected
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.DegreeZero
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Even
import Canon.Lemmas.StableMappingClass.Recon.Gysin.FreeGeneration
import Canon.Lemmas.StableMappingClass.Recon.Kunneth.Coordinates

/-!
# Multiplication by a class of even degree on a product

On a product `X × Y` let a class `E` of even degree `k` restrict to `Q` on every slice `X × {y}`.
In the coordinates in bases of the cohomology of `X` its top part is then `Q ⊗ 1`.  So
multiplication by `E` is injective in a degree `d` when multiplication by `Q` is injective on `X`
in the degrees up to `d` and the cohomology is finite dimensional there, in particular when classes
generate the cohomology of `X` freely up to degree `d + k` and `Q` is a non-zero polynomial in
them.

## Main definitions

* `StableMappingClass.Recon.HasTopPart E Q k`: the top part of `E` is `Q ⊗ 1`.

## Main results

* `StableMappingClass.Recon.hasTopPart_of_slices`: the top part from the slices.
* `StableMappingClass.Recon.eq_zero_of_hasTopPart`: injectivity on cycles.
* `StableMappingClass.Recon.eq_zero_of_hasTopPart_of_isFreelyGeneratedAt`: the free case.
-/

open AlgebraicTopology StableMappingClass.Moduli DirectSum MvPolynomial

universe u v

noncomputable section

namespace StableMappingClass.Recon

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The top part of `E` is `Q ⊗ 1`: on cross products of cycles of degree at least `k + p` in the
first factor only `Q` counts. -/
def HasTopPart (E : ComplexCohomology (X × Y)) (Q : ComplexCohomology X) (k : ℕ) : Prop :=
  ∀ {p : ℕ} {α : ComplexCohomology X}, IsPureDegree p α → ∀ (η : ComplexCohomology Y) {m n : ℕ}
    {z : singularChain X m} {w : singularChain Y n} (hz : singularChainBoundary X m z = 0)
    (hw : singularChainBoundary Y n w = 0), k + p ≤ m →
    evalCycle (crossChain (m + n) z w) (singularChainBoundary_crossChain rfl hz hw)
        (E * (pullFst (Y := Y) α * pullSnd (X := X) η)) =
      evalCycle z hz (Q * α) * evalCycle w hw η

section Slices

/-- A class of positive degree vanishes at a point. -/
theorem pullback_point_eq_zero {q : ℕ} (hq : q ≠ 0) {x : ComplexCohomology Y}
    (hx : IsPureDegree q x) (y : Y) :
    ComplexCohomology.pullback (ContinuousMap.const PUnit.{u + 1} y) x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  have := subsingleton_singularCohomology_of_totallyDisconnectedSpace ℂ PUnit.{u + 1} ℂ hq
  obtain ⟨b, hb⟩ := IsPureDegree.pullback (ContinuousMap.const PUnit.{u + 1} y)
    (⟨a, rfl⟩ : IsPureDegree q (ComplexCohomology.of q a))
  rw [hb, Subsingleton.elim b 0, map_zero]

/-- A class of degree zero restricts along a constant map to its value at the point. -/
theorem pullback_const_eq_valueAt_smul {x : ComplexCohomology Y} (hx : IsPureDegree 0 x) (y : Y) :
    ComplexCohomology.pullback (ContinuousMap.const X y) x =
      ComplexCohomology.valueAt y x • 1 := by
  have h0 : ComplexCohomology.degreeZero Y x = x := by
    obtain ⟨a, rfl⟩ := hx
    exact (ComplexCohomology.degreeZero_of 0 a).trans (if_pos rfl)
  refine eq_of_valueAt_eq ?_ ?_ fun z => ?_
  · rw [ComplexCohomology.degreeZero_pullback, h0]
  · rw [map_smul, ComplexCohomology.degreeZero_one]
  · rw [valueAt_pullback, ContinuousMap.const_apply, map_smul, valueAt_unit, smul_eq_mul, mul_one]

variable {k : ℕ} {E : ComplexCohomology (X × Y)} {Q : ComplexCohomology X}

/-- **The top part from the slices.** -/
theorem hasTopPart_of_slices (hk : Even k) (hE : IsPureDegree k E) (hQ : IsPureDegree k Q)
    (hfin : ∀ p ≤ k, FiniteDimensional ℂ (singularCohomologyB ℂ X ℂ p))
    (hslice : ∀ y, ComplexCohomology.pullback
      ((ContinuousMap.id X).prodMk (ContinuousMap.const X y)) E = Q) : HasTopPart E Q k := by
  have : ∀ p : Fin (k + 1), FiniteDimensional ℂ (singularCohomologyB ℂ X ℂ p) :=
    fun p => hfin p (Nat.lt_succ_iff.1 p.isLt)
  let b := fun p : Fin (k + 1) => Module.finBasis ℂ (singularCohomologyB ℂ X ℂ p)
  obtain ⟨c, rfl⟩ := hE
  obtain ⟨q, rfl⟩ := hQ
  obtain ⟨ys, hys⟩ := exists_coordinates b c
  set B := fun (p : Fin (k + 1)) i => ComplexCohomology.of (p : ℕ) (b p i)
  set η₀ := fun (p : Fin (k + 1)) i => ComplexCohomology.of (k - (p : ℕ)) (ys p i)
  change ComplexCohomology.of k c = ∑ p, ∑ i, pullFst (Y := Y) (B p i) *
    pullSnd (X := X) (η₀ p i) at hys
  have htop : ∀ i, IsPureDegree 0 (η₀ (Fin.last k) i) := fun i => by
    have h0 : IsPureDegree (k - (Fin.last k : ℕ)) (η₀ (Fin.last k) i) := ⟨_, rfl⟩
    simpa using h0
  let s : _ → ℂ := fun i => (b (Fin.last k)).repr q i
  have hq' : ComplexCohomology.of k q = ∑ i, s i • B (Fin.last k) i :=
    (congrArg (ComplexCohomology.of k) ((b (Fin.last k)).sum_repr q).symm).trans
      ((map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _))
  have hs : ∀ i, η₀ (Fin.last k) i = s i • 1 := fun i => by
    refine eq_of_valueAt_eq ?_ (by rw [map_smul, ComplexCohomology.degreeZero_one]) fun y => ?_
    · obtain ⟨a, ha⟩ := htop i
      rw [ha]
      exact (ComplexCohomology.degreeZero_of 0 a).trans (if_pos rfl)
    have hpull : ∀ p i, ComplexCohomology.pullback
        ((ContinuousMap.id X).prodMk (ContinuousMap.const X y))
          (pullFst (Y := Y) (B p i) * pullSnd (X := X) (η₀ p i)) =
        B p i * ComplexCohomology.pullback (ContinuousMap.const X y) (η₀ p i) := by
      intro p i
      simp only [pullFst, pullSnd, ComplexCohomology.pullback, map_mul,
        singularCohomologyRingMap_map]
      exact congrArg (· * _) (DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) _)
    let r := fun i => ComplexCohomology.valueAt y (η₀ (Fin.last k) i)
    have hq : ComplexCohomology.of k q = ∑ i, r i • B (Fin.last k) i := by
      rw [← hslice y, hys, map_sum, Finset.sum_eq_single (Fin.last k)]
      · rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hpull, pullback_const_eq_valueAt_smul (htop i), mul_smul_comm, mul_one]
      · intro p _ hp
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : k - (p : ℕ) ≠ 0 := by
          have := Fin.val_lt_last hp
          omega
        rw [hpull, show ContinuousMap.const X y = (ContinuousMap.const PUnit.{u + 1} y).comp
            (ContinuousMap.const X PUnit.unit) from rfl, ← singularCohomologyRingMap_map,
          pullback_point_eq_zero hne ⟨_, rfl⟩ y, map_zero, mul_zero]
      · simp
    have hind : LinearIndependent ℂ (B (Fin.last k)) :=
      (b (Fin.last k)).linearIndependent.map' (ComplexCohomology.of (Fin.last k : ℕ))
        (LinearMap.ker_eq_bot.2 (DirectSum.of_injective _))
    rw [map_smul, valueAt_unit, smul_eq_mul, mul_one]
    refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hind (fun i => r i - s i) ?_ i)
    simp only [sub_smul, Finset.sum_sub_distrib, ← hq, ← hq', sub_self]
  intro p₀ α hα η m n z w hz hw hm
  have hEc : IsPureDegree k (ComplexCohomology.of k c) := ⟨c, rfl⟩
  rw [← mul_assoc, ((isEvenClass_of_isPureDegree hk hEc).commute (pullFst α)).eq, hys,
    Finset.mul_sum, Finset.sum_mul, map_sum]
  have hterm : ∀ p i, evalCycle (crossChain (m + n) z w)
      (singularChainBoundary_crossChain rfl hz hw)
        (pullFst (Y := Y) α * (pullFst (B p i) * pullSnd (X := X) (η₀ p i)) * pullSnd η) =
      evalCycle z hz (α * B p i) * evalCycle w hw (η₀ p i * η) := fun p i => by
    rw [← evalCycle_crossChain rfl hz hw (α * B p i) (η₀ p i * η)]
    simp only [map_mul, mul_assoc]
  rw [Finset.sum_eq_single (Fin.last k)]
  · rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => by
      rw [hterm, hs, smul_mul_assoc, one_mul, map_smul, smul_eq_mul, ← mul_assoc]) ?_
    rw [← Finset.sum_mul]
    refine congrArg (· * _) ?_
    rw [((isEvenClass_of_isPureDegree hk
      (⟨q, rfl⟩ : IsPureDegree k (ComplexCohomology.of k q))).commute α).eq,
      hq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  · intro p _ hp
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨a, ha⟩ := hα.mul (⟨b p i, rfl⟩ : IsPureDegree (p : ℕ) (B p i))
    rw [hterm, ha, evalCycle_of_ne z hz (by
      have := Fin.val_lt_last hp
      omega), zero_mul]
  · simp

end Slices

variable {E : ComplexCohomology (X × Y)} {Q : ComplexCohomology X} {k : ℕ}

/-- **Injectivity of multiplication** in degree `d`, seen on the cross products of cycles of
degree at least `k` in the first factor. -/
theorem eq_zero_of_hasTopPart (hT : HasTopPart E Q k) (hQ : IsPureDegree k Q) {d : ℕ}
    (hfin : ∀ p ≤ d, FiniteDimensional ℂ (singularCohomologyB ℂ X ℂ p))
    (hinj : ∀ p ≤ d, ∀ a : singularCohomologyB ℂ X ℂ p,
      Q * ComplexCohomology.of p a = 0 → a = 0)
    {x : singularCohomologyB ℂ (X × Y) ℂ d}
    (h : ∀ {m n : ℕ} {z : singularChain X m} {w : singularChain Y n}
      (hz : singularChainBoundary X m z = 0) (hw : singularChainBoundary Y n w = 0),
      k ≤ m → evalCycle (crossChain (m + n) z w) (singularChainBoundary_crossChain rfl hz hw)
        (E * ComplexCohomology.of d x) = 0) : x = 0 := by
  have : ∀ p : Fin (d + 1), FiniteDimensional ℂ (singularCohomologyB ℂ X ℂ p) :=
    fun p => hfin p (Nat.lt_succ_iff.1 p.isLt)
  let b := fun p : Fin (d + 1) => Module.finBasis ℂ (singularCohomologyB ℂ X ℂ p)
  obtain ⟨y, hy⟩ := exists_coordinates b x
  suffices hy0 : ∀ p i, y p i = 0 by
    refine DirectSum.of_injective (β := fun k => singularCohomologyB ℂ (X × Y) ℂ k) d ?_
    rw [map_zero, ← DirectSum.lof_eq_of ℂ]
    refine hy.trans ?_
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun i _ => by
      rw [hy0, map_zero, map_zero, mul_zero]
  suffices key : ∀ j, ∀ p : Fin (d + 1), d - p < j → ∀ i, y p i = 0 from
    fun p => key (d + 1) p (by omega)
  intro j
  induction j with
  | zero => exact fun p hp => absurd hp (Nat.not_lt_zero _)
  | succ j ih =>
    intro p hp i
    have hind : LinearIndependent ℂ fun i => Q * ComplexCohomology.of (p : ℕ) (b p i) :=
      (b p).linearIndependent.map' ((LinearMap.mulLeft ℂ Q).comp (ComplexCohomology.of (p : ℕ)))
        (LinearMap.ker_eq_bot'.2 fun a ha => hinj p (Nat.lt_succ_iff.1 p.isLt) a ha)
    refine DirectSum.of_injective (β := fun k => singularCohomologyB ℂ Y ℂ k) (d - p) ?_
    rw [map_zero, ← DirectSum.lof_eq_of ℂ]
    refine eq_zero_of_forall_evalCycle fun n w hw => Fintype.linearIndependent_iff.1 hind
      (fun i => evalCycle w hw (ComplexCohomology.of (d - p) (y p i)))
      (eq_zero_of_forall_evalCycle fun m z hz => ?_) i
    have hpure : ∀ (p' : Fin (d + 1)) i', IsPureDegree (k + p')
        (Q * ComplexCohomology.of (p' : ℕ) (b p' i')) :=
      fun p' i' => hQ.mul ⟨_, rfl⟩
    by_cases hm : m = k + p
    · have h' := h (n := n) hz hw (by omega)
      rw [hy, Finset.mul_sum, map_sum, Finset.sum_eq_single p (fun p' _ hne => by
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun i' _ => ?_
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [hT ⟨_, rfl⟩ _ hz hw (by omega)]
          obtain ⟨c, hc⟩ := hpure p' i'
          rw [hc, evalCycle_of_ne z hz (by omega), zero_mul]
        · rw [ih p' (by omega) i', map_zero, map_zero, mul_zero, mul_zero, map_zero])
        (by simp), Finset.mul_sum, map_sum] at h'
      rw [map_sum, ← h']
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [map_smul, smul_eq_mul, hT ⟨_, rfl⟩ _ hz hw hm.ge, mul_comm]
    · rw [map_sum]
      refine Finset.sum_eq_zero fun i' _ => ?_
      obtain ⟨c, hc⟩ := hpure p i'
      rw [hc, map_smul, evalCycle_of_ne z hz (Ne.symm hm), smul_zero]

variable {σ : Type v} {wt : σ → ℕ} {hwt : ∀ i, Even (wt i)}
  {v : ∀ i, singularCohomologyB ℂ X ℂ (wt i)} {d : ℕ}

/-- With finitely many variables of each weight, none of weight zero, the weighted homogeneous
polynomials of a weight are finite dimensional. -/
theorem finite_weightedHomogeneousSubmodule (hpos : ∀ i, wt i ≠ 0)
    (hfinite : ∀ p, {i | wt i ≤ p}.Finite) (n : ℕ) :
    Module.Finite ℂ (weightedHomogeneousSubmodule ℂ wt n) := by
  classical
  have hsub : {d : σ →₀ ℕ | Finsupp.weight wt d = n} ⊆
      ((hfinite n).toFinset.finsupp fun _ => Finset.range (n + 1) : Set (σ →₀ ℕ)) := fun d hd => by
    have hle : ∀ i ∈ d.support, d i * wt i ≤ n := fun i hi => by
      rw [← show Finsupp.weight wt d = n from hd, Finsupp.weight_apply]
      exact Finset.single_le_sum (f := fun j => d j • wt j) (fun _ _ => Nat.zero_le _) hi
    refine Finset.mem_coe.2 (Finset.mem_finsupp_iff.2 ⟨fun i hi => ?_, fun i _ => ?_⟩)
    · rw [Set.Finite.mem_toFinset]
      exact le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)))
        (hle i hi)
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      rcases eq_or_ne (d i) 0 with h0 | h0
      · rw [h0]
        exact Nat.zero_le _
      · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hpos i)))
          (hle i (Finsupp.mem_support_iff.2 h0))
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  have := ((Finset.finite_toSet _).subset hsub).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport ℂ {d | Finsupp.weight wt d = n})

/-- Where classes generate freely, the cohomology is finite dimensional. -/
theorem finiteDimensional_of_isFreelyGeneratedAt (hpos : ∀ i, wt i ≠ 0)
    (hfinite : ∀ p, {i | wt i ≤ p}.Finite) {p : ℕ} (h : IsFreelyGeneratedAt ℂ wt hwt v p) :
    FiniteDimensional ℂ (singularCohomologyB ℂ X ℂ p) := by
  have := finite_weightedHomogeneousSubmodule hpos hfinite p
  exact Module.Finite.of_surjective
    ((DirectSum.component ℂ ℕ _ p).comp
      ((evenEval ℂ wt hwt v).toLinearMap.comp (weightedHomogeneousSubmodule ℂ wt p).subtype)) h.2

/-- **Injectivity over a freely generated factor, on cycles**: when classes generate the
cohomology of `X` freely up to degree `d + k`, multiplication by a class with top part a non-zero
polynomial of weight `k` in the classes is injective in degree `d`, seen on the cross products of
cycles of degree at least `k` in the first factor. -/
theorem eq_zero_of_hasTopPart_of_isFreelyGeneratedAt (hpos : ∀ i, wt i ≠ 0)
    (hfinite : ∀ p, {i | wt i ≤ p}.Finite) {P : MvPolynomial σ ℂ}
    (hP : IsWeightedHomogeneous wt P k) (hP0 : P ≠ 0)
    (hT : HasTopPart E (evenEval ℂ wt hwt v P) k)
    (hfree : ∀ n ≤ d + k, IsFreelyGeneratedAt ℂ wt hwt v n)
    {x : singularCohomologyB ℂ (X × Y) ℂ d}
    (h : ∀ {m n : ℕ} {z : singularChain X m} {w : singularChain Y n}
      (hz : singularChainBoundary X m z = 0) (hw : singularChainBoundary Y n w = 0),
      k ≤ m → evalCycle (crossChain (m + n) z w) (singularChainBoundary_crossChain rfl hz hw)
        (E * ComplexCohomology.of d x) = 0) : x = 0 := by
  refine eq_zero_of_hasTopPart hT ⟨_, evenEval_eq_of ℂ wt hwt hP⟩
    (fun p hp => finiteDimensional_of_isFreelyGeneratedAt hpos hfinite (hfree p (by omega)))
    (fun p hp a ha => ?_) h
  obtain ⟨R, rfl⟩ := (hfree p (by omega)).2 a
  rw [show ComplexCohomology.of p (evenEval ℂ wt hwt v R.1 p) = evenEval ℂ wt hwt v R.1 from
    (evenEval_eq_of ℂ wt hwt R.2).symm, ← map_mul] at ha
  have hz := (hfree _ (by omega : k + p ≤ d + k)).component_eq_zero
    (P := P * R.1) (by rw [ha, DirectSum.zero_apply])
  rw [weightedHomogeneousComponent_of_mem (n := k + p) (hP.mul R.2), if_pos rfl] at hz
  change evenEval ℂ wt hwt v R.1 p = 0
  rw [(mul_eq_zero.1 hz).resolve_left hP0, map_zero, DirectSum.zero_apply]

end StableMappingClass.Recon
