/-
The nested Hilbert schemes of a plane curve germ in colengths zero and one.
-/
import Canon.Algebra.Module.GradedModule.WeightPolynomial
import Canon.Lemmas.PlaneCurve.TangentDirections
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.Bordism.CircleReduction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Homotopy.Contractible

/-!
# Nested Hilbert schemes in low colength

For a germ through the origin `C^{[0 ≤ m]}` is a point for `m ≤ 1` and empty otherwise; for a
singular germ `C^{[1 ≤ 1+m]}` is a point for `m = 2` and empty for `m ≥ 3`.  A point has the weight
polynomial `1` for the filtration of weight `0`, and the empty space has `0`.

## Main results

* `PlaneCurve.nestedHilbertSpace_zero_subsingleton`, `PlaneCurve.nonempty_nestedHilbertSpace_zero`,
  `PlaneCurve.isEmpty_nestedHilbertSpace_zero`.
* `PlaneCurve.nestedHilbertSpace_one_two_subsingleton`,
  `PlaneCurve.nonempty_nestedHilbertSpace_one_two`, `PlaneCurve.isEmpty_nestedHilbertSpace_one`.
* `PlaneCurve.weightPolynomial_of_subsingleton`, `PlaneCurve.weightPolynomial_of_isEmpty`.
-/

open Module AlgebraicTopology
open LaurentPolynomial (T)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace PlaneCurve

/-- The ring structure of the local ring of a germ, named for a shorter instance search. -/
noncomputable local instance localRingCommRing' (f : convergentSeries) : CommRing (LocalRing f) :=
  Ideal.Quotient.commRing _

variable {f : convergentSeries} {l m : ℕ}

/-- An ideal of colength `0` is the whole ring. -/
theorem eq_top_of_rank_quotient_eq_zero {I : Ideal (LocalRing f)}
    (h : Module.rank ℂ (LocalRing f ⧸ I) = (0 : ℕ)) : I = ⊤ :=
  Ideal.Quotient.subsingleton_iff.1 (rank_zero_iff.1 (by simpa using h))

/-- Two nested ideals of the same finite colength are equal. -/
theorem eq_of_le_of_rank_quotient_eq {I J : Ideal (LocalRing f)} (hle : I ≤ J) {n : ℕ}
    (hI : Module.rank ℂ (LocalRing f ⧸ I) = n) (hJ : Module.rank ℂ (LocalRing f ⧸ J) = n) :
    I = J := by
  have : Module.Finite ℂ (LocalRing f ⧸ I) :=
    Module.rank_lt_aleph0_iff.1 (hI ▸ Cardinal.natCast_lt_aleph0)
  have : Module.Finite ℂ (LocalRing f ⧸ J) :=
    Module.rank_lt_aleph0_iff.1 (hJ ▸ Cardinal.natCast_lt_aleph0)
  let φ := (Submodule.factor hle).restrictScalars ℂ
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_eq_of_rank_eq hI).trans (finrank_eq_of_rank_eq hJ).symm)).2
      (Submodule.factor_surjective hle)
  refine le_antisymm hle fun a ha => (Submodule.Quotient.mk_eq_zero _).1 (hinj ?_)
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).2 ha

/-- A larger ideal has at most the colength of a smaller one. -/
theorem rank_quotient_le_of_le {I J : Ideal (LocalRing f)} (h : I ≤ J) :
    Module.rank ℂ (LocalRing f ⧸ J) ≤ Module.rank ℂ (LocalRing f ⧸ I) :=
  LinearMap.rank_le_of_surjective ((Submodule.factor h).restrictScalars ℂ)
    (Submodule.factor_surjective h)

/-- The colength in the local ring of the image of an ideal that contains the equation. -/
theorem rank_quotient_map_eq {K : Ideal convergentSeries} (h : Ideal.span {f} ≤ K) :
    Module.rank ℂ (LocalRing f ⧸ K.map (Ideal.Quotient.mk (Ideal.span {f}))) =
      Module.rank ℂ (convergentSeries ⧸ K) :=
  (DoubleQuot.quotQuotEquivQuotOfLEₐ ℂ h).toLinearEquiv.rank_eq

/-- The value at the origin gives `ℂ{x, y}/(x, y) ≅ ℂ`. -/
theorem rank_quotient_origin : Module.rank ℂ (convergentSeries ⧸ origin) = 1 := by
  let φ : convergentSeries →ₗ[ℂ] ℂ :=
    MvPowerSeries.coeff 0 ∘ₗ convergentSeries.val.toLinearMap
  have hs : Function.Surjective φ := fun c => ⟨c • 1, by simp [φ]⟩
  have hker : LinearMap.ker φ = origin.restrictScalars ℂ := by
    ext g
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_origin_iff]
    simp [φ]
  rw [← (Submodule.Quotient.restrictScalarsEquiv ℂ origin).rank_eq, ← hker,
    (φ.quotKerEquivOfSurjective hs).rank_eq, rank_self]

/-- The value and the two partial derivatives at the origin give `ℂ{x, y}/(x, y)² ≅ ℂ³`. -/
theorem rank_quotient_origin_sq :
    Module.rank ℂ (convergentSeries ⧸ origin * origin) = (3 : ℕ) := by
  classical
  let Φ : convergentSeries →ₗ[ℂ] (Fin 3 → ℂ) :=
    LinearMap.pi fun i => MvPowerSeries.coeff
      (![0, Finsupp.single 0 1, Finsupp.single 1 1] i) ∘ₗ convergentSeries.val.toLinearMap
  have hlin : ∀ c u v : ℂ, Φ (c • 1 + (u • X 0 + v • X 1)) = ![c, u, v] := fun c u v => by
    ext i; fin_cases i <;>
      simp [Φ, X, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one, Finsupp.single_eq_single_iff]
  have hsq : ∀ r ∈ origin * origin, Φ r = 0 := fun r hr => by
    have e₁ := (mem_ker_jetMap (1, 0) r).1 (sq_le_directionIdeal _ hr)
    have e₂ := (mem_ker_jetMap (0, 1) r).1 (sq_le_directionIdeal _ hr)
    ext i; fin_cases i
    · simpa [Φ] using e₁.1
    · simpa [Φ] using e₁.2
    · simpa [Φ] using e₂.2
  have hs : Function.Surjective Φ := fun w =>
    ⟨_, (hlin (w 0) (w 1) (w 2)).trans (by ext i; fin_cases i <;> rfl)⟩
  have hker : LinearMap.ker Φ = (origin * origin).restrictScalars ℂ := by
    refine le_antisymm (fun g hg => ?_) fun g hg => hsq g hg
    have h0 : MvPowerSeries.constantCoeff g.1 = 0 := congrFun (LinearMap.mem_ker.1 hg) 0
    obtain ⟨u, v, r, hr, rfl⟩ := exists_linear_add g ((mem_origin_iff g).2 h0)
    have h := LinearMap.mem_ker.1 hg
    rw [map_add, hsq r hr, add_zero, ← zero_add (u • X 0 + v • X 1),
      ← zero_smul ℂ (1 : convergentSeries), hlin] at h
    have hu : u = 0 := by simpa using congrFun h 1
    have hv : v = 0 := by simpa using congrFun h 2
    rw [hu, hv, zero_smul, zero_smul, add_zero, zero_add]
    exact hr
  rw [← (Submodule.Quotient.restrictScalarsEquiv ℂ (origin * origin)).rank_eq, ← hker,
    (Φ.quotKerEquivOfSurjective hs).rank_eq, rank_fin_fun]

/-- The maximal ideal of a germ through the origin has colength `1`. -/
theorem rank_quotient_maximalIdeal_eq_one (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    Module.rank ℂ (LocalRing f ⧸ maximalIdeal f) = (1 : ℕ) := by
  rw [maximalIdeal, rank_quotient_map_eq ((Ideal.span_singleton_le_iff_mem _).2
    ((mem_origin_iff f).2 hf)), rank_quotient_origin, Nat.cast_one]

/-- The square of the maximal ideal of a singular germ has colength `3`. -/
theorem rank_quotient_maximalIdeal_sq (hf : f ∈ origin * origin) :
    Module.rank ℂ (LocalRing f ⧸ maximalIdeal f * maximalIdeal f) = (3 : ℕ) := by
  rw [maximalIdeal, ← Ideal.map_mul, rank_quotient_map_eq
    ((Ideal.span_singleton_le_iff_mem _).2 hf), rank_quotient_origin_sq]

/-- An ideal of colength `1` of a germ through the origin is the maximal one. -/
theorem eq_maximalIdeal_of_rank_quotient (hf : MvPowerSeries.constantCoeff f.1 = 0)
    {I : Ideal (LocalRing f)} (hI : Module.rank ℂ (LocalRing f ⧸ I) = (1 : ℕ)) :
    I = maximalIdeal f :=
  (eq_of_le_of_rank_quotient_eq (by simpa using maximalIdeal_pow_le_of_rank_eq hI)
    (rank_quotient_maximalIdeal_eq_one hf) hI).symm

/-- Pairs forming a set with one element at most give a subsingleton space. -/
theorem subsingleton_nestedHilbertSpace (h : (nestedPairs f l m).Subsingleton) :
    Subsingleton (nestedHilbertSpace f l m) := by
  refine ⟨fun W W' => Subtype.ext ?_⟩
  obtain ⟨p, hp, h₁, h₂⟩ := W.2
  obtain ⟨q, hq, h₁', h₂'⟩ := W'.2
  obtain rfl := h hp hq
  exact Prod.ext (Grassmannian.ext (h₁.symm.trans h₁')) (Grassmannian.ext (h₂.symm.trans h₂'))

/-- A pair gives a point of the nested Hilbert scheme. -/
theorem nonempty_nestedHilbertSpace {p : Ideal (LocalRing f) × Ideal (LocalRing f)}
    (hp : p ∈ nestedPairs f l m) : Nonempty (nestedHilbertSpace f l m) := by
  obtain ⟨e, -⟩ := exists_nestedPairsEquiv (f := f) (l := l) (m := m) (le_refl (l + m))
  exact ⟨e ⟨p, hp⟩⟩

/-- Without pairs the nested Hilbert scheme is empty. -/
theorem isEmpty_nestedHilbertSpace (h : nestedPairs f l m = ∅) :
    IsEmpty (nestedHilbertSpace f l m) :=
  ⟨fun W => by obtain ⟨p, hp, -⟩ := W.2; rw [h] at hp; exact hp⟩

/-- `C^{[0 ≤ m]}` of a germ through the origin is at most a point. -/
theorem nestedHilbertSpace_zero_subsingleton (hf : MvPowerSeries.constantCoeff f.1 = 0)
    (hm : m ≤ 1) : Subsingleton (nestedHilbertSpace f 0 m) := by
  refine subsingleton_nestedHilbertSpace fun p hp q hq => Prod.ext
    ((eq_top_of_rank_quotient_eq_zero hp.2.2.1).trans
      (eq_top_of_rank_quotient_eq_zero hq.2.2.1).symm) ?_
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · exact (eq_top_of_rank_quotient_eq_zero hp.2.2.2).trans
      (eq_top_of_rank_quotient_eq_zero hq.2.2.2).symm
  · exact (eq_maximalIdeal_of_rank_quotient hf hp.2.2.2).trans
      (eq_maximalIdeal_of_rank_quotient hf hq.2.2.2).symm

/-- `C^{[0 ≤ m]}` of a germ through the origin is not empty for `m ≤ 1`. -/
theorem nonempty_nestedHilbertSpace_zero (hf : MvPowerSeries.constantCoeff f.1 = 0)
    (hm : m ≤ 1) : Nonempty (nestedHilbertSpace f 0 m) := by
  have ht : Module.rank ℂ (LocalRing f ⧸ (⊤ : Ideal (LocalRing f))) = (0 : ℕ) := by
    simp [rank_subsingleton']
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · exact nonempty_nestedHilbertSpace (p := (⊤, ⊤)) ⟨le_rfl, le_top, ht, ht⟩
  · exact nonempty_nestedHilbertSpace (p := (⊤, maximalIdeal f))
      ⟨le_top, (Ideal.mul_top _).le, ht, rank_quotient_maximalIdeal_eq_one hf⟩

/-- `C^{[0 ≤ m]}` of a germ through the origin is empty for `m ≥ 2`. -/
theorem isEmpty_nestedHilbertSpace_zero (hf : MvPowerSeries.constantCoeff f.1 = 0)
    (hm : 2 ≤ m) : IsEmpty (nestedHilbertSpace f 0 m) := by
  refine isEmpty_nestedHilbertSpace (Set.eq_empty_of_forall_notMem fun ⟨I, J⟩ => ?_)
  rintro ⟨-, hmJ, hI, hJ⟩
  rw [eq_top_of_rank_quotient_eq_zero hI, Ideal.mul_top] at hmJ
  have := rank_quotient_le_of_le hmJ
  rw [hJ, rank_quotient_maximalIdeal_eq_one hf, Nat.cast_le] at this
  omega

/-- A singular germ vanishes at the origin. -/
theorem constantCoeff_of_mem_origin_sq (hf : f ∈ origin * origin) :
    MvPowerSeries.constantCoeff f.1 = 0 :=
  (mem_origin_iff f).1 (Ideal.mul_le_left hf)

/-- `C^{[1 ≤ 3]}` of a singular germ is at most a point. -/
theorem nestedHilbertSpace_one_two_subsingleton (hf : f ∈ origin * origin) :
    Subsingleton (nestedHilbertSpace f 1 2) := by
  refine subsingleton_nestedHilbertSpace fun p hp q hq => ?_
  have hp1 := eq_maximalIdeal_of_rank_quotient (constantCoeff_of_mem_origin_sq hf) hp.2.2.1
  have hq1 := eq_maximalIdeal_of_rank_quotient (constantCoeff_of_mem_origin_sq hf) hq.2.2.1
  have hp2 := hp.2.1
  have hq2 := hq.2.1
  rw [hp1] at hp2
  rw [hq1] at hq2
  exact Prod.ext (hp1.trans hq1.symm)
    ((eq_of_le_of_rank_quotient_eq hp2 (rank_quotient_maximalIdeal_sq hf) hp.2.2.2).symm.trans
      (eq_of_le_of_rank_quotient_eq hq2 (rank_quotient_maximalIdeal_sq hf) hq.2.2.2))

/-- `C^{[1 ≤ 3]}` of a singular germ is not empty. -/
theorem nonempty_nestedHilbertSpace_one_two (hf : f ∈ origin * origin) :
    Nonempty (nestedHilbertSpace f 1 2) :=
  nonempty_nestedHilbertSpace (p := (maximalIdeal f, maximalIdeal f * maximalIdeal f))
    ⟨Ideal.mul_le_left, le_rfl,
      rank_quotient_maximalIdeal_eq_one (constantCoeff_of_mem_origin_sq hf),
      rank_quotient_maximalIdeal_sq hf⟩

/-- `C^{[1 ≤ 1+m]}` of a singular germ is empty for `m ≥ 3`. -/
theorem isEmpty_nestedHilbertSpace_one (hf : f ∈ origin * origin) (hm : 3 ≤ m) :
    IsEmpty (nestedHilbertSpace f 1 m) := by
  refine isEmpty_nestedHilbertSpace (Set.eq_empty_of_forall_notMem fun ⟨I, J⟩ => ?_)
  rintro ⟨-, hmJ, hI, hJ⟩
  rw [eq_maximalIdeal_of_rank_quotient (constantCoeff_of_mem_origin_sq hf) hI] at hmJ
  have := rank_quotient_le_of_le hmJ
  rw [hJ, rank_quotient_maximalIdeal_sq hf, Nat.cast_le] at this
  omega

/-- The weight polynomial of the empty space is `0`. -/
theorem weightPolynomial_of_isEmpty (X : Type) [TopologicalSpace X] [IsEmpty X]
    (W : ∀ i, IncreasingFiltration ℚ (singularCohomologyB ℚ X ℚ i)) :
    IncreasingFiltration.weightPolynomial W = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
  have := subsingleton_singularCohomology_of_isEmpty (R := ℚ) (X := X) (A := ℚ) p.1
  rw [Module.finrank_zero_of_subsingleton]
  simp

/-- A point has the weight polynomial `1` when its zeroth cohomology has weight `0`. -/
theorem weightPolynomial_of_subsingleton (X : Type) [TopologicalSpace X] [Subsingleton X]
    [Nonempty X] (W : ∀ i, IncreasingFiltration ℚ (singularCohomologyB ℚ X ℚ i))
    (h : ∀ k, W 0 k = ⊤) : IncreasingFiltration.weightPolynomial W = 1 := by
  have : Unique X := uniqueOfSubsingleton (Classical.arbitrary X)
  have h1 : finrank ℚ (singularCohomologyB ℚ X ℚ 0) = 1 := by
    rw [(singularCohomologyZeroEquivOfPathConnected ℚ X ℚ).finrank_eq, finrank_self]
  have : Module.Finite ℚ (singularCohomologyB ℚ X ℚ 0) :=
    Module.Finite.equiv (singularCohomologyZeroEquivOfPathConnected ℚ X ℚ).symm
  rw [IncreasingFiltration.weightPolynomial, finsum_eq_single _ (0, 0) fun p hp => by
    obtain ⟨i, k⟩ := p
    rcases eq_or_ne i 0 with rfl | hi
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero fun hk : k = 0 => hp (by rw [hk])
      have : Subsingleton ((W 0).gr (k + 1)) := by
        refine Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_subtype_eq_top.2 ?_)
        show W 0 (k + 1) ≤ W 0 k
        rw [h k]
        exact le_top
      simp [Module.finrank_zero_of_subsingleton]
    · have := subsingleton_singularCohomology_of_contractibleSpace (R := ℚ) X (A := ℚ) hi
      simp [Module.finrank_zero_of_subsingleton]]
  have h0 : finrank ℚ ((W 0).gr 0) = 1 := by
    have e := Submodule.finrank_quotient_add_finrank (((W 0).below 0).comap (W 0 0).subtype)
    rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe
      (show (W 0).below 0 ≤ W 0 0 from bot_le))] at e
    have e0 : finrank ℚ ↥((W 0).below 0) = 0 := finrank_bot ℚ _
    have e1 : finrank ℚ ↥(W 0 0) = 1 := by rw [h 0, finrank_top, h1]
    rw [e0, add_zero, e1] at e
    exact e
  simp [h0]

/-- The coefficients of a monomial in `a` and `t` times a polynomial in `t` with integer
coefficients. -/
theorem coeff_monomial_mul (k j i d : ℤ) (p : LaurentPolynomial ℤ) :
    ((LaurentPolynomial.C (T k) * T j *
        AddMonoidAlgebra.mapRingHom (M := ℤ) (Int.castRingHom (LaurentPolynomial ℤ)) p).coeff i).coeff
          d = if k = d then p.coeff (i - j) else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply,
    AddMonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom, mul_comm, ← zsmul_eq_mul,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, neg_add_eq_sub]
  split_ifs <;> simp

end PlaneCurve
