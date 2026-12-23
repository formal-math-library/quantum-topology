import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Conjugation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedPair
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Antipode

/-!
# Crossings preserve the completed braided core

Conjugation by the R-matrix expands a first leg `u` of weight `γ` as `∑ Lₚ u ⊗ K_{γ - αₚ} bₚ` and
conjugation by its inverse a second one as `∑ aₚ K_{-αₚ - γ} ⊗ Mₚ u`, with `bₚ`, `aₚ` of weights
`± αₚ` and divisible by `(q; q)` in the middle lattice. With the antipode in both legs, which fixes
the R-matrix, these give the four expansions of the crossings on transmuted pairs, so crossings of
neighbouring legs preserve the completed braided core.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Lemmas 7.7–7.10.

## Main definitions

* `Canon.FormalQuantumGroup.crossingOver`, `crossingUnder`: the two crossings on the square.
* `Canon.FormalQuantumGroup.IsCrossingFamily`: what is asked of the lattices and expansions.

## Main results

* `Canon.FormalQuantumGroup.IsCrossingFamily.hasWeightExpansion_over_first`,
  `hasWeightExpansion_over_second`, `hasWeightExpansion_under_first`,
  `hasWeightExpansion_under_second`: the expansions.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  (h : IsStandardData D d w)

section Antipode

/-- The antipode of both legs fixes `1`. -/
theorem rootAntipodeBoth_one : rootAntipodeBoth h 1 = 1 := by
  simp [rootAntipodeBoth]

/-- The antipode of `U_√ℏ` inverts the `K γ`. -/
theorem rootAntipode_K (γ : I →₀ ℤ) : rootAntipode h (rootLeg D.a d 0 (K D.a d γ)) =
    (rootLeg D.a d 0 (K D.a d (-γ))) := by
  obtain ⟨u, hu⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) (K D.a d γ)
  rw [← antipodeHom_K h.symmetric (fun _ _ hij ↦ D.a_nonpos hij) γ]
  simp only [rootAntipode, LinearMap.flip_apply, AlgHom.toLinearMap_apply, ← hu]
  erw [legAction_rootLeg_right h _ (i := (0 : Fin 1)) rfl u 1]
  rw [one_mul]
  rfl

end Antipode

omit [Fintype I] [DecidableEq I] in
/-- Exchanging the legs moves the first to the second. -/
theorem rootPlace_swap_zero (x : RootPower D.a d 1) :
    rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) (rootPlace D.a d (singleLeg (0 : Fin
        2)) x) = rootPlace D.a d (singleLeg (1 : Fin 2)) x := by
  rw [rootPlace_rootPlace]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- Exchanging the legs moves the second to the first. -/
theorem rootPlace_swap_one (x : RootPower D.a d 1) :
    rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) (rootPlace D.a d (singleLeg (1 : Fin
        2)) x) = rootPlace D.a d (singleLeg (0 : Fin 2)) x := by
  rw [rootPlace_rootPlace]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- Pure pairs multiply leg by leg. -/
theorem pair_mul_pair (x y x' y' : RootPower D.a d 1) :
    rootPlace D.a d (singleLeg (0 : Fin 2)) x * rootPlace D.a d (singleLeg (1 : Fin 2)) y *
        (rootPlace D.a d (singleLeg (0 : Fin 2)) x' *
            rootPlace D.a d (singleLeg (1 : Fin 2)) y') =
                rootPlace D.a d (singleLeg (0 : Fin 2)) (x * x') *
                    rootPlace D.a d (singleLeg (1 : Fin 2)) (y * y') := by
  rw [(commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) y
      x').mul_mul_mul_comm,
    ← map_mul, ← map_mul]

/-- The antipode of both legs on the second. -/
theorem rootAntipodeBoth_singleLeg_one (x : RootPower D.a d 1) :
    rootAntipodeBoth h (rootPlace D.a d (singleLeg (1 : Fin 2)) x) =
        rootPlace D.a d (singleLeg (1 : Fin 2)) (rootAntipode h x) := by
  simpa [rootAntipode_one] using rootAntipodeBoth_pair h 1 x

variable {ι : Type*} (e : ι → FormalQuantumGroup D.a d) (wt : ι → I →₀ ℤ) (s : ι → PowerSeries ℂ)
  {P : Type*}

/-- The crossing pushed down: conjugate by the R-matrix, then exchange the legs. -/
def crossingOver : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2 :=
  (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap ∘ₗ
    LinearMap.mulLeft (PowerSeries ℂ) (rootRMatrix h : RootPower D.a d 2) ∘ₗ
      LinearMap.mulRight (PowerSeries ℂ) (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2)

/-- The crossing pushed up: exchange the legs, then conjugate by the inverse R-matrix. -/
def crossingUnder : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2 :=
  LinearMap.mulLeft (PowerSeries ℂ) (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2) ∘ₗ
    LinearMap.mulRight (PowerSeries ℂ) (rootRMatrix h : RootPower D.a d 2) ∘ₗ
      (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap

/-- Hypotheses for the stability of a braided core under crossings: graded lattices closed under
products and the twisted antipode, containing the even `K`, and the two direct expansions of
conjugations by the R-matrix. -/
structure IsCrossingFamily (ν : P → ℕ) (α : P → I →₀ ℤ)
    (L M : P → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1)
    (a b : P → RootPower D.a d 1) : Prop where
  weight : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J))
  scale_mem : ∀ J, s J ∈ rootCyclotomicRing
  mul_span : ∀ J K, rootLeg D.a d 0 (e J * e K) ∈ weightSpan e wt (wt J + wt K)
  mul_lattice : ∀ J K,
    (s J * s K) • rootLeg D.a d 0 (e J * e K) ∈ weightLattice e wt s (wt J + wt K)
  cartan_span : ∀ γ : I →₀ ℤ, (rootLeg D.a d 0 (K D.a d (γ + γ))) ∈ weightSpan e wt 0
  cartan_lattice : ∀ γ : I →₀ ℤ, (rootLeg D.a d 0 (K D.a d (γ + γ))) ∈ weightLattice e wt s 0
  antipode_span : ∀ γ, ∀ x ∈ weightSpan e wt γ, rootAntipode h x * (rootLeg D.a d 0 (K D.a d γ)) ∈
      weightSpan e wt γ
  antipode_lattice : ∀ γ, ∀ x ∈ weightLattice e wt s γ,
    rootAntipode h x * (rootLeg D.a d 0 (K D.a d γ)) ∈ weightLattice e wt s γ
  antipode_preimage : ∀ J, ∃ u ∈ weightSpan e wt (wt J), s J • u ∈ weightLattice e wt s (wt J) ∧
    rootAntipode h u * (rootLeg D.a d 0 (K D.a d (wt J))) = rootLeg D.a d 0 (e J)
  antipode_rMatrix : rootAntipodeBoth h (rootRMatrix h : RootPower D.a d 2) = rootRMatrix h
  commute_rMatrix : ∀ γ : I →₀ ℤ,
      Commute (rootRMatrix h : RootPower D.a d 2) (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg
          D.a d 0 (K D.a d γ)) *
              rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d γ)))
  finite : ∀ j, {p | ν p ≤ j}.Finite
  finite_weight : ∀ g, {x : P × P | α x.1 + α x.2 = g}.Finite
  first_span : ∀ p γ, ∀ x ∈ weightSpan e wt γ, L p x ∈ weightSpan e wt (γ - α p)
  first_lattice : ∀ p γ, ∀ x ∈ weightLattice e wt s γ, L p x ∈ weightLattice e wt s (γ - α p)
  first_factor_span : ∀ p, b p ∈ weightSpan e wt (α p)
  first_factor_lattice : ∀ p, ∃ y ∈ weightLattice e wt s (α p), b p = rootPochhammer ℂ (ν p) • y
  second_span : ∀ p γ, ∀ x ∈ weightSpan e wt γ, M p x ∈ weightSpan e wt (γ + α p)
  second_lattice : ∀ p γ, ∀ x ∈ weightLattice e wt s γ, M p x ∈ weightLattice e wt s (γ + α p)
  second_factor_span : ∀ p, a p ∈ weightSpan e wt (-α p)
  second_factor_lattice : ∀ p, ∃ y ∈ weightLattice e wt s (-α p), a p = rootPochhammer ℂ (ν p) • y
  hasAdicSum_first : ∀ γ, ∀ x ∈ weightSpan e wt γ, HasAdicSum (PowerSeries.X : PowerSeries ℂ)
    (fun p ↦ rootPlace D.a d (singleLeg (0 : Fin 2)) (L p x) *
        rootPlace D.a d (singleLeg (1 : Fin 2)) ((rootLeg D.a d 0 (K D.a d (γ - α p))) * b p))
    ((rootRMatrix h : RootPower D.a d 2) * rootPlace D.a d (singleLeg (0 : Fin 2)) x *
        ↑(rootRMatrix h)⁻¹)
  hasAdicSum_second : ∀ γ, ∀ x ∈ weightSpan e wt γ, HasAdicSum (PowerSeries.X : PowerSeries ℂ)
    (fun p ↦ rootPlace D.a d (singleLeg (0 : Fin 2)) (a p *
        (rootLeg D.a d 0 (K D.a d (-α p - γ)))) * rootPlace D.a d (singleLeg (1 : Fin 2)) (M p x))
    ((↑(rootRMatrix h)⁻¹ : RootPower D.a d 2) * rootPlace D.a d (singleLeg (1 : Fin 2)) x *
        rootRMatrix h)

variable {e wt s}

omit [Fintype I] [DecidableEq I] in
/-- Elements of a graded lattice have their weight. -/
theorem isRootWeight_of_mem_weightSpan
    (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J))) {γ : I →₀ ℤ}
    {x : RootPower D.a d 1} (hx : x ∈ weightSpan e wt γ) : IsRootWeight D d γ x := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨⟨J, rfl⟩, rfl⟩ := hy; exact hwt J
  | zero => exact fun i ↦ by simp
  | add y z _ _ hy hz => exact hy.add hz
  | smul r y _ hy => rw [Subring.smul_def]; exact hy.smul _

omit [DecidableEq I] in
/-- A pair of elements of graded lattices is in the integral lattice of their total weight. -/
theorem pair_mem_parameterSpan {γ δ : I →₀ ℤ} {x y : RootPower D.a d 1}
    (hx : x ∈ weightSpan e wt γ) (hy : y ∈ weightSpan e wt δ) :
    rootPlace D.a d (singleLeg (0 : Fin 2)) (x * (rootLeg D.a d 0 (K D.a d δ))) *
        rootPlace D.a d (singleLeg (1 : Fin 2)) y ∈
            parameterSpan (totalWeightBasis (n := 2) e wt (γ + δ)) := by
  classical
  have e₀ : transmutedTensor D.a d ![γ, δ] ![x, y] =
      rootPlace D.a d (singleLeg (0 : Fin 2)) (x * (rootLeg D.a d 0 (K D.a d δ))) *
          rootPlace D.a d (singleLeg (1 : Fin 2)) y := by
    rw [transmutedTensor_apply, legTensor_apply]
    simp [List.ofFn_succ, weightTail, K_zero_eq_one,
      show Finset.Ioi (0 : Fin 2) = {1} by decide]
  rw [← e₀]
  refine Submodule.span_mono ?_ (multilinearMap_mem_span (transmutedTensor D.a d ![γ, δ]) _
    (fun (i : Fin 2) (J : {J // wt J = ![γ, δ] i}) ↦ rootLeg D.a d 0 (e J))
    (x := ![x, y]) fun i ↦ by fin_cases i <;> assumption)
  rintro _ ⟨J, rfl⟩
  refine ⟨⟨fun i ↦ (J i).1, by
    rw [Fin.sum_univ_two, (J 0).2, (J 1).2]; rfl⟩, ?_⟩
  simp only [totalWeightBasis, braidedBasis]
  congr
  exact funext fun i ↦ (J i).2

omit [DecidableEq I] in
/-- A pair of elements of graded middle lattices is in the middle lattice of their total
weight. -/
theorem pair_mem_dilatation {γ δ : I →₀ ℤ} {x y : RootPower D.a d 1}
    (hx : x ∈ weightLattice e wt s γ) (hy : y ∈ weightLattice e wt s δ) :
    rootPlace D.a d (singleLeg (0 : Fin 2)) (x * (rootLeg D.a d 0 (K D.a d δ))) *
        rootPlace D.a d (singleLeg (1 : Fin 2)) y ∈
      dilatation (totalWeightBasis (n := 2) e wt (γ + δ)) fun J ↦ ∏ i, s (J.1 i) := by
  classical
  have e₀ : transmutedTensor D.a d ![γ, δ] ![x, y] =
      rootPlace D.a d (singleLeg (0 : Fin 2)) (x * (rootLeg D.a d 0 (K D.a d δ))) *
          rootPlace D.a d (singleLeg (1 : Fin 2)) y := by
    rw [transmutedTensor_apply, legTensor_apply]
    simp [List.ofFn_succ, weightTail, K_zero_eq_one,
      show Finset.Ioi (0 : Fin 2) = {1} by decide]
  rw [← e₀]
  refine Submodule.span_mono ?_ (multilinearMap_mem_span (transmutedTensor D.a d ![γ, δ]) _
    (fun (i : Fin 2) (J : {J // wt J = ![γ, δ] i}) ↦ s J • rootLeg D.a d 0 (e J))
    (x := ![x, y]) fun i ↦ by fin_cases i <;> assumption)
  rintro _ ⟨J, rfl⟩
  refine ⟨⟨fun i ↦ (J i).1, by
    rw [Fin.sum_univ_two, (J 0).2, (J 1).2]; rfl⟩, ?_⟩
  simp only [totalWeightBasis, braidedBasis, MultilinearMap.map_smul_univ]
  congr
  exact funext fun i ↦ (J i).2

omit [DecidableEq I] in
/-- A family of scalar multiples of graded pairs gives an expansion. -/
theorem hasWeightExpansion_of_pairs (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J)))
    {ν : P → ℕ} {β₀ : P → I →₀ ℤ} {γ : I →₀ ℤ} {c : PowerSeries ℂ}
    {z : RootPower D.a d 2} {t : P → RootPower D.a d 2}
    (hz : HasAdicSum (PowerSeries.X : PowerSeries ℂ) t z)
    (ht : ∀ p, ∃ (r : ℤ[T;T⁻¹]) (β β' : I →₀ ℤ) (x y x' y' : RootPower D.a d 1),
      β = β₀ p ∧ β + β' = γ ∧ x ∈ weightSpan e wt β ∧ y ∈ weightSpan e wt β' ∧
      x' ∈ weightLattice e wt s β ∧ y' ∈ weightLattice e wt s β' ∧
      t p = parameterHom r • (rootPlace D.a d (singleLeg (0 : Fin 2)) (x *
          (rootLeg D.a d 0 (K D.a d β'))) * rootPlace D.a d (singleLeg (1 : Fin 2)) y) ∧
      c • (rootPlace D.a d (singleLeg (0 : Fin 2)) (x * (rootLeg D.a d 0 (K D.a d β'))) *
          rootPlace D.a d (singleLeg (1 : Fin 2)) y) =
              rootPochhammer ℂ (ν p) • (rootPlace D.a d (singleLeg (0 : Fin 2)) (x' *
                  (rootLeg D.a d 0 (K D.a d β'))) * rootPlace D.a d (singleLeg (1 : Fin 2)) y')) :
    HasWeightExpansion e wt s ν β₀ γ c z := by
  classical
  refine ⟨t, hz, hz.isAdicNull, fun p ↦ ?_⟩
  obtain ⟨r, β, β', x, y, x', y', hβ, rfl, hx, hy, hx', hy', htp, hsc⟩ := ht p
  refine ⟨?_, htp ▸ (parameterSpan _).smul_mem (⟨_, r, rfl⟩ : ↥parameterHom.range)
      (pair_mem_parameterSpan hx hy), _,
    (dilatation _ _).smul_mem (⟨_, parameterHom_mem r⟩ : rootCyclotomicRing)
      (pair_mem_dilatation hx' hy'), ?_⟩
  · rw [htp, ← hβ]
    refine IsLegWeight.smul (IsRootWeight.isLegWeight_pair ?_ _) _
    simpa using (isRootWeight_of_mem_weightSpan hwt hx).mul (isRootWeight_rootLeg_K β')
  rw [htp, smul_comm, hsc, Subring.smul_def, smul_comm]

omit [Fintype I] [DecidableEq I] in
/-- An element of the span times a member of the same family lattice. -/
theorem mul_mem_weightSpan_of_gen
    (h1 : ∀ J K, rootLeg D.a d 0 (e J * e K) ∈ weightSpan e wt (wt J + wt K))
    {γ δ : I →₀ ℤ} {x y : RootPower D.a d 1} (hx : x ∈ weightSpan e wt γ)
    (hy : y ∈ weightSpan e wt δ) : x * y ∈ weightSpan e wt (γ + δ) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨J, rfl⟩, rfl⟩ := ha
    refine map_mem_parameterSpan (LinearMap.mulLeft (PowerSeries ℂ) _) (fun K ↦ ?_) hy
    obtain ⟨K, rfl⟩ := K
    simpa [weightSpan, ← map_mul] using h1 J K
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha =>
    rw [Subring.smul_def, smul_mul_assoc, ← Subring.smul_def]
    exact Submodule.smul_mem _ r ha

omit [Fintype I] [DecidableEq I] in
/-- Graded middle lattices multiply. -/
theorem mul_mem_weightLattice_of_gen
    (h2 : ∀ J K, (s J * s K) • rootLeg D.a d 0 (e J * e K) ∈ weightLattice e wt s (wt J + wt K))
    {γ δ : I →₀ ℤ} {x y : RootPower D.a d 1} (hx : x ∈ weightLattice e wt s γ)
    (hy : y ∈ weightLattice e wt s δ) : x * y ∈ weightLattice e wt s (γ + δ) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨J, rfl⟩, rfl⟩ := ha
    refine (Submodule.span_le (p := (weightLattice e wt s _).comap
      ((LinearMap.mulLeft (PowerSeries ℂ) _).restrictScalars rootCyclotomicRing))).2 ?_ hy
    rintro _ ⟨⟨K, rfl⟩, rfl⟩
    simpa [weightLattice, smul_mul_smul_comm, ← map_mul, smul_smul, mul_comm (s K)] using h2 J K
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha =>
    rw [Subring.smul_def, smul_mul_assoc, ← Subring.smul_def]
    exact Submodule.smul_mem _ r ha

namespace IsCrossingFamily

variable {h} {ν : P → ℕ} {α : P → I →₀ ℤ}
  {L M : P → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1}
  {a b : P → RootPower D.a d 1} (hF : IsCrossingFamily h e wt s ν α L M a b)
  {γ : I →₀ ℤ} {c : PowerSeries ℂ} {x : RootPower D.a d 1}

include hF in
/-- Moving a `K δ` past an element of a graded lattice. -/
theorem K_mul_of_mem_weightSpan (hx : x ∈ weightSpan e wt γ) (δ : I →₀ ℤ) :
    (rootLeg D.a d 0 (K D.a d δ)) * x =
        parameterHom (T (D.form δ γ)) • (x * (rootLeg D.a d 0 (K D.a d δ))) := by
  rw [(isRootWeight_of_mem_weightSpan hF.weight hx).K_mul h.coe_scaling, ← parameterHom_T]

include hF in
/-- The antipode of both legs fixes the inverse R-matrix. -/
theorem antipode_rMatrix_inv :
    rootAntipodeBoth h (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2) = ↑(rootRMatrix h)⁻¹ := by
  refine Units.eq_inv_of_mul_eq_one_right ?_
  conv_lhs => rw [← hF.antipode_rMatrix]
  rw [← rootAntipodeBoth_mul, Units.mul_inv, rootAntipodeBoth_one]

include hF in
/-- The crossing pushed down on the first leg. -/
theorem hasWeightExpansion_over_first (hx : x ∈ weightSpan e wt γ)
    (hcx : c • x ∈ weightLattice e wt s γ) :
    HasWeightExpansion e wt s ν α γ c
      (crossingOver h (rootPlace D.a d (singleLeg (0 : Fin 2)) x)) := by
  have hsum := (hF.hasAdicSum_first γ x hx).map
    (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap
  refine hasWeightExpansion_of_pairs hF.weight (t := fun p ↦
      rootPlace D.a d (singleLeg (0 : Fin 2)) ((rootLeg D.a d 0 (K D.a d (γ - α p))) * b p) *
          rootPlace D.a d (singleLeg (1 : Fin 2)) (L p x)) ?_
    fun p ↦ ?_
  · convert hsum using 1
    · funext p
      rw [AlgHom.toLinearMap_apply, map_mul (rootPlace D.a d (pairLeg _)), rootPlace_swap_zero,
        rootPlace_swap_one]
      exact (commute_rootPlace (show singleLeg (0 : Fin 2) 0 ≠ singleLeg 1 0 by decide) _ _).eq
    · simp [crossingOver, mul_assoc]
  · obtain ⟨y, hy, hby⟩ := hF.first_factor_lattice p
    refine ⟨T (D.form (γ - α p) (α p)), α p, γ - α p, b p, L p x, y, c • L p x,
      rfl, add_sub_cancel _ _, hF.first_factor_span p, hF.first_span p γ x hx, hy, ?_, ?_, ?_⟩
    · rw [← map_smul]; exact hF.first_lattice p γ _ hcx
    · rw [hF.K_mul_of_mem_weightSpan (hF.first_factor_span p), map_smul, smul_mul_assoc]
    · rw [hby, smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_comm]

include hF in
/-- The crossing pushed up on the first leg. -/
theorem hasWeightExpansion_under_first (hx : x ∈ weightSpan e wt γ)
    (hcx : c • x ∈ weightLattice e wt s γ) :
    HasWeightExpansion e wt s ν (fun p ↦ -α p) γ c
      (crossingUnder h (rootPlace D.a d (singleLeg (0 : Fin 2)) x)) := by
  refine hasWeightExpansion_of_pairs hF.weight (t := fun p ↦
    rootPlace D.a d (singleLeg (0 : Fin 2)) (a p *
      (rootLeg D.a d 0 (K D.a d (-α p - γ)))) * rootPlace D.a d (singleLeg (1 : Fin 2)) (M p x)) ?_
    fun p ↦ ?_
  · convert hF.hasAdicSum_second γ x hx using 1
    simp [crossingUnder, rootPlace_swap_zero, mul_assoc]
  · obtain ⟨y, hy, hay⟩ := hF.second_factor_lattice p
    have hK : ∀ z : RootPower D.a d 1,
        z * (rootLeg D.a d 0 (K D.a d ((-α p - γ) + (-α p - γ)))) *
            (rootLeg D.a d 0 (K D.a d (γ + α p))) =
                z * (rootLeg D.a d 0 (K D.a d (-α p - γ))) := fun z ↦ by
      rw [mul_assoc, ← map_mul, K_mul_K]
      congr 3
      abel
    have hs := mul_mem_weightSpan_of_gen hF.mul_span (hF.second_factor_span p)
      (hF.cartan_span (-α p - γ))
    have hl := mul_mem_weightLattice_of_gen hF.mul_lattice hy (hF.cartan_lattice (-α p - γ))
    rw [add_zero] at hs hl
    refine ⟨1, -α p, γ + α p, _, M p x, _, c • M p x, rfl, by abel, hs, hF.second_span p γ x hx, hl,
      ?_, ?_, ?_⟩
    · rw [← map_smul]; exact hF.second_lattice p γ _ hcx
    · rw [hK, map_one, one_smul]
    · simp only [hay, smul_mul_assoc, map_smul, mul_smul_comm]
      rw [smul_comm]

include hF in
/-- The crossing pushed down on the second leg with its tail. -/
theorem hasWeightExpansion_over_second (J : ι) :
    HasWeightExpansion e wt s ν (fun p ↦ wt J + α p) (wt J) (s J)
      (crossingOver h (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (K D.a d (wt J))) *
          rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (e J)))) := by
  obtain ⟨u, hu, hcu, hJ⟩ := hF.antipode_preimage J
  set γ := wt J
  set W := rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (K D.a d γ)) *
      rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d γ)) with hW
  have hsum := (hF.hasAdicSum_second γ u hu).map
    ((rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap ∘ₗ
      LinearMap.mulRight (PowerSeries ℂ) W ∘ₗ rootAntipodeBoth h)
  refine hasWeightExpansion_of_pairs hF.weight (t := fun p ↦
      rootPlace D.a d (singleLeg (0 : Fin 2)) (rootAntipode h (M p u) *
          (rootLeg D.a d 0 (K D.a d γ))) *
    rootPlace D.a d (singleLeg (1 : Fin 2)) ((rootLeg D.a d 0 (K D.a d (α p + γ))) *
        rootAntipode h (a p) * (rootLeg D.a d 0 (K D.a d γ)))) ?_ fun p ↦ ?_
  · convert hsum using 1
    · funext p
      rw [LinearMap.comp_apply, LinearMap.comp_apply, rootAntipodeBoth_pair,
        LinearMap.mulRight_apply,
        rootAntipode_mul, rootAntipode_K, show -(-α p - γ) = α p + γ by abel, hW,
        AlgHom.toLinearMap_apply, pair_mul_pair, map_mul (rootPlace D.a d (pairLeg _)),
        rootPlace_swap_zero, rootPlace_swap_one]
      exact (commute_rootPlace (show singleLeg (0 : Fin 2) 0 ≠ singleLeg 1 0 by decide) _ _).eq
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, rootAntipodeBoth_mul, rootAntipodeBoth_mul,
        hF.antipode_rMatrix, hF.antipode_rMatrix_inv, rootAntipodeBoth_singleLeg_one]
      have e : rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (K D.a d γ)) *
          rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (e J)) =
              rootPlace D.a d (singleLeg (1 : Fin 2)) (rootAntipode h u) * W := by
        rw [← hJ, map_mul, hW, ← mul_assoc, ← mul_assoc]
        congr 1
        exact (commute_rootPlace (show singleLeg (0 : Fin 2) 0 ≠ singleLeg 1 0 by decide) _ _).eq
      rw [e]
      simp only [crossingOver, LinearMap.comp_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, mul_assoc]
      rw [(Commute.units_inv_left (hF.commute_rMatrix γ)).eq.symm]
  · obtain ⟨y, hy, hay⟩ := hF.second_factor_lattice p
    set g := α p + γ with hg
    have hs := mul_mem_weightSpan_of_gen hF.mul_span
      (hF.antipode_span _ _ (hF.second_factor_span p)) (hF.cartan_span g)
    have hl := mul_mem_weightLattice_of_gen hF.mul_lattice
      (hF.antipode_lattice _ _ hy) (hF.cartan_lattice g)
    rw [add_zero] at hs hl
    have hmove : (rootLeg D.a d 0 (K D.a d g)) * rootAntipode h (a p) *
        (rootLeg D.a d 0 (K D.a d γ)) = parameterHom (T (D.form g (-α p))) •
        (rootAntipode h (a p) * (rootLeg D.a d 0 (K D.a d (-α p))) *
            (rootLeg D.a d 0 (K D.a d (g + g)))) := by
      rw [show rootAntipode h (a p) =
          rootAntipode h (a p) * (rootLeg D.a d 0 (K D.a d (-α p))) *
              (rootLeg D.a d 0 (K D.a d (α p))) by
        rw [mul_assoc, ← map_mul, K_mul_K, neg_add_cancel, K_zero_eq_one, map_one, mul_one]]
      rw [← mul_assoc, hF.K_mul_of_mem_weightSpan (hF.antipode_span _ _ (hF.second_factor_span p)),
        smul_mul_assoc, smul_mul_assoc]
      simp only [mul_assoc, ← map_mul, K_mul_K]
      congr 4
      rw [hg]
      abel
    refine ⟨T (D.form g (-α p)), γ + α p, -α p, rootAntipode h (M p u) *
        (rootLeg D.a d 0 (K D.a d (γ + α p))), _,
      rootAntipode h (M p (s J • u)) * (rootLeg D.a d 0 (K D.a d (γ + α p))), _, rfl, by abel,
      hF.antipode_span _ _ (hF.second_span p γ u hu), hs,
      hF.antipode_lattice _ _ (hF.second_lattice p γ _ hcu), hl, ?_, ?_⟩
    · rw [hmove, map_smul, mul_smul_comm, mul_assoc (rootAntipode h (M p u)), ← map_mul, K_mul_K,
        add_neg_cancel_right]
    · simp only [hay, map_smul, smul_mul_assoc, mul_smul_comm]
      rw [smul_comm]

include hF in
/-- The crossing pushed up on the second leg with its tail. -/
theorem hasWeightExpansion_under_second (J : ι) :
    HasWeightExpansion e wt s ν (fun p ↦ wt J - α p) (wt J) (s J)
      (crossingUnder h (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (K D.a d (wt J))) *
          rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (e J)))) := by
  obtain ⟨u, hu, hcu, hJ⟩ := hF.antipode_preimage J
  set γ := wt J
  set W := rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (K D.a d γ)) *
      rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d γ)) with hW
  have hsum := (hF.hasAdicSum_first γ u hu).map
    (LinearMap.mulRight (PowerSeries ℂ) W ∘ₗ rootAntipodeBoth h)
  refine hasWeightExpansion_of_pairs hF.weight (t := fun p ↦
      rootPlace D.a d (singleLeg (0 : Fin 2)) (rootAntipode h (L p u) *
          (rootLeg D.a d 0 (K D.a d γ))) *
    rootPlace D.a d (singleLeg (1 : Fin 2)) (rootAntipode h (b p) *
        (rootLeg D.a d 0 (K D.a d (α p))))) ?_ fun p ↦ ?_
  · convert hsum using 1
    · funext p
      rw [LinearMap.comp_apply, rootAntipodeBoth_pair, LinearMap.mulRight_apply, rootAntipode_mul,
        rootAntipode_K, hW, pair_mul_pair, mul_assoc (rootAntipode h (b p)), ← map_mul, K_mul_K,
        show -(γ - α p) + γ = α p by abel]
    · rw [LinearMap.comp_apply, rootAntipodeBoth_mul, rootAntipodeBoth_mul, hF.antipode_rMatrix,
        hF.antipode_rMatrix_inv, rootAntipodeBoth_singleLeg]
      have e : rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
          (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (K D.a d γ)) *
              rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (e J))) =
                  rootPlace D.a d (singleLeg (0 : Fin 2)) (rootAntipode h u) * W := by
        rw [← hJ, map_mul, rootPlace_swap_zero, rootPlace_swap_one,
          (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq,
          map_mul, hW, mul_assoc]
      simp only [crossingUnder, LinearMap.comp_apply, AlgHom.toLinearMap_apply, e,
        LinearMap.mulRight_apply, LinearMap.mulLeft_apply, mul_assoc]
      rw [(hF.commute_rMatrix γ).eq]
  · obtain ⟨y, hy, hby⟩ := hF.first_factor_lattice p
    refine ⟨1, γ - α p, α p, rootAntipode h (L p u) * (rootLeg D.a d 0 (K D.a d (γ - α p))),
      rootAntipode h (b p) * (rootLeg D.a d 0 (K D.a d (α p))), rootAntipode h (L p (s J • u)) *
          (rootLeg D.a d 0 (K D.a d (γ - α p))),
      rootAntipode h y * (rootLeg D.a d 0 (K D.a d (α p))), rfl, by abel,
      hF.antipode_span _ _ (hF.first_span p γ u hu), hF.antipode_span _ _ (hF.first_factor_span p),
      hF.antipode_lattice _ _ (hF.first_lattice p γ _ hcu), hF.antipode_lattice _ _ hy, ?_, ?_⟩
    · rw [map_one, one_smul, mul_assoc (rootAntipode h (L p u)), ← map_mul, K_mul_K,
        sub_add_cancel]
    · simp only [hby, map_smul, smul_mul_assoc, mul_smul_comm]
      rw [smul_comm]

end IsCrossingFamily

end Canon.FormalQuantumGroup

end
