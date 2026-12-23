import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.PairTerms
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenCrossing

/-!
# Plain tensors of given weights

For weights `ν` of the legs the weight tensor core consists of the elements that are combinations
of plain tensors, without tails, of members of the family of those weights, both in the integral
lattice and in the middle one. A pair in it next to a factor that is a multiple of `(q; q)ₖ` gives
a multiple of `(q; q)ₖ` in the braided core of three legs, once the tails are put back.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main definitions

* `Canon.FormalQuantumGroup.weightTensorCore`: the plain tensors of given weights.

## Main results

* `Canon.FormalQuantumGroup.exists_mem_braidedCore_firstPair`, `exists_mem_braidedCore_lastPair`:
  a pair next to a factor in the outer leg.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {ι : Type*}
  {n : ℕ}

/-- The elements of both lattices spanned by the plain tensors of members of weights `ν`. -/
def weightTensorCore (e : ι → FormalQuantumGroup D.a d) (wt : ι → I →₀ ℤ) (s : ι → PowerSeries ℂ)
    (ν : Fin n → I →₀ ℤ) : AddSubgroup (RootPower D.a d n) :=
  integralPart
    (fun J : {J : Fin n → ι // wt ∘ J = ν} ↦
      legTensor D.a d n fun i ↦ rootLeg D.a d 0 (e (J.1 i)))
    fun J ↦ ∏ i, s (J.1 i)

variable {e : ι → FormalQuantumGroup D.a d} {wt : ι → I →₀ ℤ} {s : ι → PowerSeries ℂ}
  {ν ν' : Fin n → I →₀ ℤ}

omit [Fintype I] [DecidableEq I] in
/-- A tensor of elements of the middle lattices is in the middle lattice of the weights. -/
theorem legTensor_mem_weight_dilatation {x : Fin n → RootPower D.a d 1}
    (hx : ∀ i, x i ∈ weightLattice e wt s (ν i)) :
    legTensor D.a d n x ∈ dilatation
      (fun J : {J : Fin n → ι // wt ∘ J = ν} ↦
        legTensor D.a d n fun i ↦ rootLeg D.a d 0 (e (J.1 i)))
      fun J ↦ ∏ i, s (J.1 i) := by
  refine Submodule.span_mono ?_ (multilinearMap_mem_span (legTensor D.a d n) _ _ hx)
  rintro _ ⟨J, rfl⟩
  exact ⟨⟨fun i ↦ (J i).1, funext fun i ↦ (J i).2⟩, by
    simp only [MultilinearMap.map_smul_univ]⟩

omit [Fintype I] [DecidableEq I] in
/-- A tensor of elements of the integral lattices is in the integral lattice of the weights. -/
theorem legTensor_mem_weight_parameterSpan {x : Fin n → RootPower D.a d 1}
    (hx : ∀ i, x i ∈ weightSpan e wt (ν i)) :
    legTensor D.a d n x ∈ parameterSpan
      (fun J : {J : Fin n → ι // wt ∘ J = ν} ↦
        legTensor D.a d n fun i ↦ rootLeg D.a d 0 (e (J.1 i))) := by
  refine Submodule.span_mono ?_ (multilinearMap_mem_span (legTensor D.a d n) _ _ hx)
  rintro _ ⟨J, rfl⟩
  exact ⟨⟨fun i ↦ (J i).1, funext fun i ↦ (J i).2⟩, rfl⟩

omit [Fintype I] [DecidableEq I] in
/-- A tensor of elements of both lattices is in the weight tensor core. -/
theorem legTensor_mem_weightTensorCore {x : Fin n → RootPower D.a d 1}
    (h1 : ∀ i, x i ∈ weightLattice e wt s (ν i)) (h2 : ∀ i, x i ∈ weightSpan e wt (ν i)) :
    legTensor D.a d n x ∈ weightTensorCore e wt s ν :=
  ⟨legTensor_mem_weight_dilatation h1, legTensor_mem_weight_parameterSpan h2⟩

omit [Fintype I] [DecidableEq I] in
/-- The weight tensor cores multiply with the family. -/
theorem mul_mem_weightTensorCore
    (h1 : ∀ J K, rootLeg D.a d 0 (e J * e K) ∈ weightSpan e wt (wt J + wt K))
    (h2 : ∀ J K, (s J * s K) • rootLeg D.a d 0 (e J * e K) ∈ weightLattice e wt s (wt J + wt K))
    {x y : RootPower D.a d n} (hx : x ∈ weightTensorCore e wt s ν)
    (hy : y ∈ weightTensorCore e wt s ν') : x * y ∈ weightTensorCore e wt s (ν + ν') := by
  refine map₂_mem_integralPart (LinearMap.mul (PowerSeries ℂ) (RootPower D.a d n))
    (fun J K ↦ ?_) (fun J K ↦ ?_) hx hy <;>
    rw [LinearMap.mul_apply', legTensor_mul]
  · refine legTensor_mem_weight_parameterSpan fun i ↦ ?_
    simpa only [← map_mul, Pi.add_apply, ← congrFun J.2 i, ← congrFun K.2 i,
      Function.comp_apply] using h1 (J.1 i) (K.1 i)
  · rw [← Finset.prod_mul_distrib, ← MultilinearMap.map_smul_univ]
    refine legTensor_mem_weight_dilatation fun i ↦ ?_
    simpa only [← map_mul, Pi.add_apply, ← congrFun J.2 i, ← congrFun K.2 i,
      Function.comp_apply] using h2 (J.1 i) (K.1 i)

omit [Fintype I] [DecidableEq I] in
/-- Exchanging the legs exchanges the weights. -/
theorem rootPlace_swap_mem_weightTensorCore {ν : Fin 2 → I →₀ ℤ} {z : RootPower D.a d 2}
    (hz : z ∈ weightTensorCore e wt s ν) :
    rootPlace D.a d (Equiv.swap (0 : Fin 2) 1).toEmbedding z ∈
      weightTensorCore e wt s ![ν 1, ν 0] := by
  have key : ∀ x : Fin 2 → RootPower D.a d 1,
      rootPlace D.a d (Equiv.swap (0 : Fin 2) 1).toEmbedding (legTensor D.a d 2 x) =
        legTensor D.a d 2 ![x 1, x 0] := fun x ↦ by
    rw [legTensor_pair, legTensor_pair, map_mul, rootPlace_rootPlace, rootPlace_rootPlace,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact (commute_rootPlace (show ((singleLeg (0 : Fin 2)).trans
      (Equiv.swap (0 : Fin 2) 1).toEmbedding) 0 ≠
        ((singleLeg 1).trans (Equiv.swap (0 : Fin 2) 1).toEmbedding) 0 by decide) _ _).eq
  refine map_mem_integralPart (rootPlace D.a d (Equiv.swap (0 : Fin 2) 1).toEmbedding).toLinearMap
    (fun J ↦ ?_) (fun J ↦ ?_) hz <;> rw [AlgHom.toLinearMap_apply, key]
  · refine Submodule.subset_span ⟨⟨![J.1 1, J.1 0], ?_⟩, ?_⟩
    · funext i
      fin_cases i
      · exact congrFun J.2 1
      · exact congrFun J.2 0
    · simp only
      congr 1
      funext i
      fin_cases i <;> rfl
  · refine Submodule.subset_span ⟨⟨![J.1 1, J.1 0], ?_⟩, ?_⟩
    · funext i
      fin_cases i
      · exact congrFun J.2 1
      · exact congrFun J.2 0
    · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_comm (s (J.1 1))]
      congr 2
      funext i
      fin_cases i <;> rfl

variable (he : LinearIndependent (PowerSeries ℂ) (braidedBasis e wt (n := 3)))
  (hs : ∀ J, s J ∈ rootCyclotomicRing) {k : ℕ} {g : I →₀ ℤ}

include he hs in
/-- A pair of weights `0`, `-g` in the first two legs, its second leg carrying the tail, and a
factor of weight `g` in the last one. -/
theorem exists_mem_braidedCore_firstPair {z : RootPower D.a d 2} {η : RootPower D.a d 1}
    (hz : z ∈ weightTensorCore e wt s ![0, -g]) (hη : η ∈ weightSpan e wt g)
    (hη' : ∃ y ∈ weightLattice e wt s g, η = rootPochhammer ℂ k • y) :
    ∃ u ∈ braidedCore e wt s 3, rootPlace D.a d firstPair
        (z * rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d g))) *
          rootPlace D.a d (singleLeg (2 : Fin 3)) η = rootPochhammer ℂ k • u := by
  obtain ⟨y, hy, rfl⟩ := hη'
  let f : RootPower D.a d 1 → RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 3 := fun c ↦
    LinearMap.mulRight (PowerSeries ℂ) (rootPlace D.a d (singleLeg (2 : Fin 3)) c) ∘ₗ
      (rootPlace D.a d firstPair).toLinearMap ∘ₗ LinearMap.mulRight (PowerSeries ℂ)
        (rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d g)))
  have hf : ∀ (c : RootPower D.a d 1) (x : Fin 2 → RootPower D.a d 1),
      f c (legTensor D.a d 2 x) = transmutedTensor D.a d ![0, -g, g] ![x 0, x 1, c] := by
    intro c x
    rw [show f c (legTensor D.a d 2 x) = rootPlace D.a d firstPair (legTensor D.a d 2 x *
      rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d g))) *
        rootPlace D.a d (singleLeg (2 : Fin 3)) c from rfl, legTensor_pair, mul_assoc, ← map_mul,
      map_mul, rootPlace_rootPlace, rootPlace_rootPlace]
    have e := legTensor_three_eq 0 g (x 0) (x 1 * rootLeg D.a d 0 (K D.a d g)) c
    simp only [neg_zero, zero_sub, mul_assoc (x 1), rootLeg_K_mul_neg, mul_one, K_zero_eq_one,
      map_one] at e
    rw [← e, legTensor_three]
    rfl
  have hdec : f (rootPochhammer ℂ k • y) z = rootPochhammer ℂ k • f y z := by
    simp only [f, LinearMap.comp_apply, LinearMap.mulRight_apply, map_smul, mul_smul_comm]
  have hd1 : f y z ∈ dilatation (braidedBasis e wt (n := 3)) fun J ↦ ∏ i, s (J i) := by
    refine (Submodule.span_le (p := (dilatation _ _).comap
      ((f y).restrictScalars rootCyclotomicRing))).2 ?_ hz.1
    rintro _ ⟨J, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars]
    rw [← MultilinearMap.map_smul_univ, hf]
    refine transmutedTensor_mem_dilatation fun i ↦ ?_
    have h0 : ∀ i : Fin 2, s (J.1 i) • rootLeg D.a d 0 (e (J.1 i)) ∈
        weightLattice e wt s (![0, -g] i) := fun i ↦
      Submodule.subset_span ⟨⟨J.1 i, congrFun J.2 i⟩, rfl⟩
    fin_cases i
    · exact h0 0
    · exact h0 1
    · exact hy
  have hd2 : f (rootPochhammer ℂ k • y) z ∈ parameterSpan (braidedBasis e wt (n := 3)) := by
    refine map_mem_parameterSpan _ (fun J ↦ ?_) hz.2
    rw [hf]
    refine transmutedTensor_mem_parameterSpan fun i ↦ ?_
    fin_cases i
    · exact Submodule.subset_span ⟨⟨J.1 0, congrFun J.2 0⟩, rfl⟩
    · exact Submodule.subset_span ⟨⟨J.1 1, congrFun J.2 1⟩, rfl⟩
    · exact hη
  rw [rootPochhammer_eq_parameterHom] at hdec hd2 ⊢
  exact exists_mem_integralPart_eq_smul he (fun J ↦ Subring.prod_mem _ fun i _ ↦ hs _)
    (qPochhammer_T_two_ne_zero k) hd1 hdec hd2

include he hs in
/-- A factor of weight `g` in the first leg, carrying the tail, and a pair of weights `-g`, `0` in
the last two. -/
theorem exists_mem_braidedCore_lastPair {z : RootPower D.a d 2} {φ : RootPower D.a d 1}
    (hz : z ∈ weightTensorCore e wt s ![-g, 0])
    (hφ : φ * rootLeg D.a d 0 (K D.a d g) ∈ weightSpan e wt g)
    (hφ' : ∃ y, y * rootLeg D.a d 0 (K D.a d g) ∈ weightLattice e wt s g ∧
      φ = rootPochhammer ℂ k • y) :
    ∃ u ∈ braidedCore e wt s 3, rootPlace D.a d (singleLeg (0 : Fin 3)) φ *
      rootPlace D.a d lastPair z = rootPochhammer ℂ k • u := by
  obtain ⟨y, hy, rfl⟩ := hφ'
  let f : RootPower D.a d 1 → RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 3 := fun c ↦
    LinearMap.mulLeft (PowerSeries ℂ) (rootPlace D.a d (singleLeg (0 : Fin 3)) c) ∘ₗ
      (rootPlace D.a d lastPair).toLinearMap
  have hf : ∀ (c : RootPower D.a d 1) (x : Fin 2 → RootPower D.a d 1),
      f c (legTensor D.a d 2 x) =
        transmutedTensor D.a d ![g, -g, 0] ![c * rootLeg D.a d 0 (K D.a d g), x 0, x 1] := by
    intro c x
    rw [show f c (legTensor D.a d 2 x) = rootPlace D.a d (singleLeg (0 : Fin 3)) c *
      rootPlace D.a d lastPair (legTensor D.a d 2 x) from rfl, legTensor_pair,
      map_mul, rootPlace_rootPlace, rootPlace_rootPlace, ← mul_assoc]
    have e := legTensor_three_eq g 0 c (x 0) (x 1)
    simp only [neg_zero, sub_zero, K_zero_eq_one, map_one, mul_one] at e
    rw [← e, legTensor_three]
    rfl
  have hdec : f (rootPochhammer ℂ k • y) z = rootPochhammer ℂ k • f y z := by
    simp only [f, LinearMap.comp_apply, LinearMap.mulLeft_apply, map_smul, smul_mul_assoc]
  have hd1 : f y z ∈ dilatation (braidedBasis e wt (n := 3)) fun J ↦ ∏ i, s (J i) := by
    refine (Submodule.span_le (p := (dilatation _ _).comap
      ((f y).restrictScalars rootCyclotomicRing))).2 ?_ hz.1
    rintro _ ⟨J, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars]
    rw [← MultilinearMap.map_smul_univ, hf]
    refine transmutedTensor_mem_dilatation fun i ↦ ?_
    have h0 : ∀ i : Fin 2, s (J.1 i) • rootLeg D.a d 0 (e (J.1 i)) ∈
        weightLattice e wt s (![-g, 0] i) := fun i ↦
      Submodule.subset_span ⟨⟨J.1 i, congrFun J.2 i⟩, rfl⟩
    fin_cases i
    · exact hy
    · exact h0 0
    · exact h0 1
  have hd2 : f (rootPochhammer ℂ k • y) z ∈ parameterSpan (braidedBasis e wt (n := 3)) := by
    refine map_mem_parameterSpan _ (fun J ↦ ?_) hz.2
    rw [hf]
    refine transmutedTensor_mem_parameterSpan fun i ↦ ?_
    fin_cases i
    · exact hφ
    · exact Submodule.subset_span ⟨⟨J.1 0, congrFun J.2 0⟩, rfl⟩
    · exact Submodule.subset_span ⟨⟨J.1 1, congrFun J.2 1⟩, rfl⟩
  rw [rootPochhammer_eq_parameterHom] at hdec hd2 ⊢
  exact exists_mem_integralPart_eq_smul he (fun J ↦ Subring.prod_mem _ fun i _ ↦ hs _)
    (qPochhammer_T_two_ne_zero k) hd1 hdec hd2

end Canon.FormalQuantumGroup

end
