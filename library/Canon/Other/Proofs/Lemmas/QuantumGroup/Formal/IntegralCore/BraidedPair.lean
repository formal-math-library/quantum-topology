import Canon.Other.Proofs.Lemmas.Algebra.Adic.SumMul
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.WeightComponents
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Beads
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Ext
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootVectorWeight

/-!
# Expansions of pairs in the braided core

An element of the square of `U_√ℏ` may expand by integral terms of one total weight, of given
weights in the first leg, that are multiples of `(q; q)` of indices tending to infinity in the
middle lattice; such expansions multiply. A pair is put into two neighbouring legs of a transmuted
tensor by multiplying the other legs and the total tail of the legs to its right.

## Main definitions

* `Canon.FormalQuantumGroup.totalWeightBasis`: transmuted tensors of a given total weight.
* `Canon.FormalQuantumGroup.HasWeightExpansion`: the expansions.
* `Canon.FormalQuantumGroup.pairEmbedding`: the pairs in two legs of a transmuted tensor.

## Main results

* `Canon.FormalQuantumGroup.HasWeightExpansion.mul`: products of expansions.
* `Canon.FormalQuantumGroup.pairEmbedding_braidedBasis`: the value on a transmuted pair.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon

namespace FormalQuantumGroup

variable {I : Type*} [Fintype I] {D : CartanDatum I} {d : I → ℂˣ} {n : ℕ} {ι : Type*}
  (e : ι → FormalQuantumGroup D.a d) (wt : ι → I →₀ ℤ) (s : ι → PowerSeries ℂ)

/-- The transmuted tensors of a family of total weight `γ`. -/
def totalWeightBasis (γ : I →₀ ℤ) (J : {J : Fin n → ι // ∑ i, wt (J i) = γ}) :
    RootPower D.a d n :=
  braidedBasis e wt J.1

/-- An element of the square is a sum of integral terms of total weight `γ`, of weights `β` in the
first leg, that, times `c`, are multiples of `(q; q)` of the indices `ν` in the middle lattice. -/
def HasWeightExpansion {P : Type*} (ν : P → ℕ) (β : P → I →₀ ℤ) (γ : I →₀ ℤ) (c : PowerSeries ℂ)
    (x : RootPower D.a d 2) : Prop :=
  ∃ t : P → RootPower D.a d 2, HasAdicSum (PowerSeries.X : PowerSeries ℂ) t x ∧
    IsAdicNull (PowerSeries.X : PowerSeries ℂ) t ∧
    ∀ p, IsLegWeight D d (0 : Fin 2) (β p) (t p) ∧
      t p ∈ parameterSpan (totalWeightBasis (n := 2) e wt γ) ∧
      ∃ y ∈ dilatation (totalWeightBasis (n := 2) e wt γ) fun J ↦ ∏ i, s (J.1 i),
        c • t p = rootPochhammer ℂ (ν p) • y

variable {e wt s}

section Mul

variable [DecidableEq I] (hd : ∀ i, (d i : ℂ) = D.d i)
  (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J)))
  (h1 : ∀ J K, rootLeg D.a d 0 (e J * e K) ∈ weightSpan e wt (wt J + wt K))
  (h2 : ∀ J K, (s J * s K) • rootLeg D.a d 0 (e J * e K) ∈ weightLattice e wt s (wt J + wt K))
  {γ δ : I →₀ ℤ}

include hd hwt h1 in
/-- The integral spans of given total weights multiply. -/
theorem mul_mem_parameterSpan_totalWeight {x z : RootPower D.a d n}
    (hx : x ∈ parameterSpan (totalWeightBasis e wt γ))
    (hz : z ∈ parameterSpan (totalWeightBasis e wt δ)) :
    x * z ∈ parameterSpan (totalWeightBasis e wt (γ + δ)) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨J, rfl⟩ := ha
    refine map_mem_parameterSpan (LinearMap.mulLeft (PowerSeries ℂ) _) (fun K ↦ ?_) hz
    rw [LinearMap.mulLeft_apply, totalWeightBasis, totalWeightBasis, braidedBasis, braidedBasis,
      transmutedTensor_mul (wt ∘ J.1) (wt ∘ K.1) _ _ hd fun i ↦ hwt (K.1 i)]
    refine (parameterSpan _).smul_mem (⟨_, _, rfl⟩ : ↥parameterHom.range) ?_
    refine Submodule.span_mono ?_ (multilinearMap_mem_span
      (transmutedTensor D.a d (wt ∘ J.1 + wt ∘ K.1)) _ _ fun i ↦ by
        simpa only [← map_mul, weightSpan, parameterSpan] using h1 (J.1 i) (K.1 i))
    rintro _ ⟨M, rfl⟩
    refine ⟨⟨fun i ↦ (M i).1, (Finset.sum_congr rfl fun i _ ↦ (M i).2).trans
      (by rw [Finset.sum_add_distrib, J.2, K.2])⟩, ?_⟩
    simp only [totalWeightBasis, braidedBasis]
    congr
    exact funext fun i ↦ (M i).2
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha =>
    rw [Subring.smul_def, smul_mul_assoc, ← Subring.smul_def]
    exact Submodule.smul_mem _ r ha

include hd hwt h2 in
/-- The middle lattices of given total weights multiply. -/
theorem mul_mem_dilatation_totalWeight {x z : RootPower D.a d n}
    (hx : x ∈ dilatation (totalWeightBasis e wt γ) fun J ↦ ∏ i, s (J.1 i))
    (hz : z ∈ dilatation (totalWeightBasis e wt δ) fun J ↦ ∏ i, s (J.1 i)) :
    x * z ∈ dilatation (totalWeightBasis e wt (γ + δ)) fun J ↦ ∏ i, s (J.1 i) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨J, rfl⟩ := ha
    refine (Submodule.span_le (p := (dilatation _ _).comap
      ((LinearMap.mulLeft (PowerSeries ℂ) _).restrictScalars rootCyclotomicRing))).2 ?_ hz
    rintro _ ⟨K, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      LinearMap.mulLeft_apply, smul_mul_smul_comm, totalWeightBasis, braidedBasis,
      transmutedTensor_mul (wt ∘ J.1) (wt ∘ K.1) _ _ hd fun i ↦ hwt (K.1 i)]
    rw [smul_comm, ← Finset.prod_mul_distrib, ← MultilinearMap.map_smul_univ]
    refine (dilatation _ _).smul_mem (⟨_, parameterHom_mem _⟩ : rootCyclotomicRing) ?_
    refine Submodule.span_mono ?_ (multilinearMap_mem_span
      (transmutedTensor D.a d (wt ∘ J.1 + wt ∘ K.1)) _ _ fun i ↦ by
        simpa only [← map_mul, weightLattice, dilatation] using h2 (J.1 i) (K.1 i))
    rintro _ ⟨M, rfl⟩
    refine ⟨⟨fun i ↦ (M i).1, (Finset.sum_congr rfl fun i _ ↦ (M i).2).trans
      (by rw [Finset.sum_add_distrib, J.2, K.2])⟩, ?_⟩
    simp only [totalWeightBasis, braidedBasis, MultilinearMap.map_smul_univ]
    congr
    exact funext fun i ↦ (M i).2
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha =>
    rw [Subring.smul_def, smul_mul_assoc, ← Subring.smul_def]
    exact Submodule.smul_mem _ r ha

include hd hwt h1 h2 in
/-- Products of expansions. -/
theorem HasWeightExpansion.mul {P Q : Type*} {ν : P → ℕ} {μ : Q → ℕ} {α : P → I →₀ ℤ}
    {β : Q → I →₀ ℤ} {b c : PowerSeries ℂ}
    {x z : RootPower D.a d 2} (hx : HasWeightExpansion e wt s ν α γ b x)
    (hz : HasWeightExpansion e wt s μ β δ c z) :
    HasWeightExpansion e wt s (fun p : P × Q ↦ max (ν p.1) (μ p.2))
      (fun p ↦ α p.1 + β p.2) (γ + δ) (b * c) (x * z) := by
  obtain ⟨f, hf, hf0, hf'⟩ := hx
  obtain ⟨g, hg, hg0, hg'⟩ := hz
  refine ⟨_, hf.mul_prod hg hf0 hg0, fun N ↦ ?_, fun p ↦
    ⟨(hf' p.1).1.mul (hg' p.2).1,
      mul_mem_parameterSpan_totalWeight hd hwt h1 (hf' p.1).2.1 (hg' p.2).2.1, ?_⟩⟩
  · refine ((hf0 N).prod (hg0 N)).subset fun p hp ↦ ⟨fun ⟨y, hy⟩ ↦ hp ?_, fun ⟨y, hy⟩ ↦ hp ?_⟩
    · exact ⟨y * g p.2, by simp only [hy, smul_mul_assoc]⟩
    · exact ⟨f p.1 * y, by simp only [hy, mul_smul_comm]⟩
  obtain ⟨y, hy, hy'⟩ := (hf' p.1).2.2
  obtain ⟨y', hy₂, hy₂'⟩ := (hg' p.2).2.2
  have hm := mul_mem_dilatation_totalWeight hd hwt h2 hy hy₂
  rcases le_total (ν p.1) (μ p.2) with h | h
  · refine ⟨_, (dilatation _ _).smul_mem
      (⟨_, rootPochhammer_eq_parameterHom (ν p.1) ▸ parameterHom_mem _⟩ : rootCyclotomicRing) hm,
      ?_⟩
    simp only [max_eq_right h]
    rw [ ← smul_mul_smul_comm, hy', hy₂', smul_mul_smul_comm, Subring.smul_def,
      smul_smul, mul_comm]
  · refine ⟨_, (dilatation _ _).smul_mem
      (⟨_, rootPochhammer_eq_parameterHom (μ p.2) ▸ parameterHom_mem _⟩ : rootCyclotomicRing) hm,
      ?_⟩
    simp only [max_eq_left h]
    rw [ ← smul_mul_smul_comm, hy', hy₂', smul_mul_smul_comm, Subring.smul_def,
      smul_smul]

end Mul

omit [Fintype I] in
/-- The tensor over two legs placed in the legs `p`, `q`. -/
theorem rootPlace_pairLeg_legTensor {p q : Fin n} (hpq : p ≠ q) (u : Fin 2 → RootPower D.a d 1) :
    rootPlace D.a d (pairLeg hpq) (legTensor D.a d 2 u) =
      legTensor D.a d n fun i ↦ if i = p then u 0 else if i = q then u 1 else 1 := by
  rw [legTensor_apply, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_cons, List.prod_nil, mul_one, map_mul, rootPlace_rootPlace, rootPlace_rootPlace,
    show (singleLeg (0 : Fin 2)).trans (pairLeg hpq) = singleLeg p from
      Function.Embedding.ext fun _ ↦ rfl,
    show (singleLeg ((0 : Fin 1).succ : Fin 2)).trans (pairLeg hpq) = singleLeg q from
      Function.Embedding.ext fun _ ↦ rfl,
    ← legTensor_mulSingle, ← legTensor_mulSingle, legTensor_mul]
  congr 1
  funext i
  by_cases hp : i = p
  · subst hp
    simp [Pi.mulSingle_eq_of_ne hpq]
  · by_cases hq : i = q
    · subst i
      simp [hpq.symm]
    · simp [hp, hq]

variable [DecidableEq I]

/-- A transmuted pair is the product of its two one-leg factors. -/
theorem braidedBasis_pair (J : Fin 2 → ι) : braidedBasis e wt J =
    rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (e (J 0))) *
      (rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (K D.a d (wt (J 1)))) *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (e (J 1)))) := by
  have h1 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
  rw [braidedBasis, transmutedTensor_apply, legTensor_apply]
  simp [List.ofFn_succ, weightTail, h1, K_zero_eq_one, mul_assoc]

variable (e wt)

/-- The map that puts a pair into the legs `p`, `q` of the transmuted tensor of `J`, with the other
legs of `J` and the tail of the legs to the right of `q`. -/
def pairEmbedding {p q : Fin n} (hpq : p ≠ q) (J : Fin n → ι) :
    RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d n :=
  LinearMap.mulLeft (PowerSeries ℂ) (legTensor D.a d n fun i ↦
      if i = p ∨ i = q then 1
      else rootLeg D.a d 0 (e (J i)) * weightTail D.a d (wt ∘ J) i) ∘ₗ
    (rootPlace D.a d (pairLeg hpq)).toLinearMap ∘ₗ
      LinearMap.mulRight (PowerSeries ℂ)
        (legTensor D.a d 2 fun _ ↦ rootLeg D.a d 0 (K D.a d (∑ j ∈ Finset.Ioi q, wt (J j))))

variable {e wt}

/-- A transmuted pair of the same total weight gives the transmuted tensor with its two factors. -/
theorem pairEmbedding_braidedBasis {p q : Fin n} (hpq : p ≠ q) (hq : (q : ℕ) = p + 1)
    (J : Fin n → ι) (M : Fin 2 → ι) (hM : ∑ i, wt (M i) = wt (J p) + wt (J q)) :
    pairEmbedding e wt hpq J (braidedBasis e wt M) =
      braidedBasis e wt fun i ↦ if i = p then M 0 else if i = q then M 1 else J i := by
  classical
  let τ : I →₀ ℤ := ∑ j ∈ Finset.Ioi q, wt (J j)
  have hplt : p < q := Fin.lt_def.2 (by omega)
  rw [Fin.sum_univ_two] at hM
  set J' : Fin n → ι := fun i ↦ if i = p then M 0 else if i = q then M 1 else J i with hJ'
  have hsum : ∀ i : Fin n, (q < i ∨ i < p) →
      ∑ j ∈ Finset.Ioi i, wt (J' j) = ∑ j ∈ Finset.Ioi i, wt (J j) := by
    rintro i (hi | hi)
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ioi] at hj
      simp [hJ', (hplt.trans (hi.trans hj)).ne', (hi.trans hj).ne']
    · have hsub : ({p, q} : Finset (Fin n)) ⊆ Finset.Ioi i := by
        simp [Finset.insert_subset_iff, hi, hi.trans hplt]
      rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub, Finset.sum_pair hpq,
        Finset.sum_pair hpq]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [hJ', hj.2.1, hj.2.2]
      · simpa [hJ', hpq.symm] using hM
  have hIoi : Finset.Ioi p = insert q (Finset.Ioi q) := by
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  have hpair : ∀ i, i = p ∨ i = q ∨ q < i ∨ i < p := fun i ↦ by
    simp only [Fin.lt_def, Fin.ext_iff]
    omega
  have hτ : ∑ j ∈ Finset.Ioi q, wt (if j = p then M 0 else if j = q then M 1 else J j) = τ :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_Ioi] at hj
      simp [(hplt.trans hj).ne', hj.ne']
  simp only [pairEmbedding, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply, braidedBasis, transmutedTensor_apply, legTensor_mul,
    rootPlace_pairLeg_legTensor]
  congr 1
  funext i
  rcases hpair i with hi | hi | hi
  · subst i
    simp [hJ', hpq, weightTail, mul_assoc,
      show Finset.Ioi (0 : Fin 2) = {1} by decide]
    rw [← map_mul, K_mul_K, hIoi, Finset.sum_insert (by simp)]
    simp only [hpq.symm, if_false, if_true]
    rw [hτ]
  · subst i
    simp [hJ', hpq.symm, weightTail,
      show Finset.Ioi (1 : Fin 2) = ∅ by decide, K_zero_eq_one]
    rw [hτ]
  · have h' : i ≠ p ∧ i ≠ q := by
      rcases hi with hi | hi
      · exact ⟨(hplt.trans hi).ne', hi.ne'⟩
      · exact ⟨hi.ne, (hi.trans hplt).ne⟩
    simp [hJ', weightTail, h'.1, h'.2, Function.comp_apply, ← hsum i hi]

/-- A transmuted pair is put back by the map of its tensor. -/
theorem pairEmbedding_braidedBasis_self {p q : Fin n} (hpq : p ≠ q) (hq : (q : ℕ) = p + 1)
    (J : Fin n → ι) : pairEmbedding e wt hpq J (braidedBasis e wt ![J p, J q]) =
      braidedBasis e wt J := by
  rw [pairEmbedding_braidedBasis hpq hq J _ (by simp [Fin.sum_univ_two])]
  exact congrArg (braidedBasis e wt) (funext fun i ↦ by split_ifs with h h' <;> simp [*])

omit [DecidableEq I] in
/-- An operator acting in the two legs by a map that commutes with the tails commutes with putting
pairs there. -/
theorem map_pairEmbedding {p q : Fin n} (hpq : p ≠ q) (J : Fin n → ι)
    (f : RootPower D.a d n →ₗ[PowerSeries ℂ] RootPower D.a d n)
    (f₂ : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2)
    (hf : ∀ (u : Fin n → RootPower D.a d 1) z, u p = 1 → u q = 1 →
      f (legTensor D.a d n u * rootPlace D.a d (pairLeg hpq) z) =
        legTensor D.a d n u * rootPlace D.a d (pairLeg hpq) (f₂ z))
    (hK : ∀ z (τ : I →₀ ℤ), f₂ (z * legTensor D.a d 2 fun _ ↦ rootLeg D.a d 0 (K D.a d τ)) =
      f₂ z * legTensor D.a d 2 fun _ ↦ rootLeg D.a d 0 (K D.a d τ))
    (z : RootPower D.a d 2) : f (pairEmbedding e wt hpq J z) = pairEmbedding e wt hpq J (f₂ z) := by
  simp only [pairEmbedding, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, AlgHom.toLinearMap_apply]
  rw [hf _ _ (by simp) (by simp), hK]

omit [DecidableEq I] in
/-- `K γ` has weight zero. -/
theorem isRootWeight_rootLeg_K (γ : I →₀ ℤ) :
    IsRootWeight D d 0 (rootLeg D.a d 0 (K D.a d γ)) := fun i ↦ by
  rw [← map_mul, ← map_mul, (commute_H_K γ i).eq, sub_self]
  simp

omit [Fintype I] [DecidableEq I] in
/-- A pair has in the first leg the weight of that leg. -/
theorem IsRootWeight.isLegWeight_pair {γ : I →₀ ℤ} {x : RootPower D.a d 1}
    (hx : IsRootWeight D d γ x) (y : RootPower D.a d 1) : IsLegWeight D d (0 : Fin 2) γ
      (rootPlace D.a d (singleLeg 0) x * rootPlace D.a d (singleLeg 1) y) := by
  have h₁ : IsLegWeight D d (0 : Fin 2) 0 (rootPlace D.a d (singleLeg (1 : Fin 2)) y) :=
    IsLegWeight.of_commute fun i ↦ by
      simpa [rootPlace_rootLeg] using
        commute_rootPlace (show singleLeg (0 : Fin 2) 0 ≠ singleLeg 1 0 by decide)
          (rootLeg D.a d 0 (H D.a d i)) y
  simpa using (IsLegWeight.rootPlace_singleLeg (j := (0 : Fin 2)) hx).mul h₁

omit [Fintype I] [DecidableEq I] in
/-- A tensor that is `1` in two legs commutes with what is placed in them. -/
theorem commute_legTensor_rootPlace_pairLeg {p q : Fin n} (hpq : p ≠ q)
    {u : Fin n → RootPower D.a d 1} (hp : u p = 1) (hq : u q = 1) (z : RootPower D.a d 2) :
    Commute (legTensor D.a d n u) (rootPlace D.a d (pairLeg hpq) z) := by
  refine LinearMap.congr_fun (linearMap_ext_pair
    (F := LinearMap.mulLeft (PowerSeries ℂ) (legTensor D.a d n u) ∘ₗ
      (rootPlace D.a d (pairLeg hpq)).toLinearMap)
    (G := LinearMap.mulRight (PowerSeries ℂ) (legTensor D.a d n u) ∘ₗ
      (rootPlace D.a d (pairLeg hpq)).toLinearMap) fun x y ↦ ?_) z
  have e : rootPlace D.a d (singleLeg (0 : Fin 2)) x * rootPlace D.a d (singleLeg 1) y =
      legTensor D.a d 2 ![x, y] := by
    simp [legTensor_apply, List.ofFn_succ]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply, e, rootPlace_pairLeg_legTensor, legTensor_mul]
  congr 1
  funext i
  by_cases h₁ : i = p
  · subst i
    simp [hp]
  · by_cases h₂ : i = q
    · subst i
      simp [hq, hpq.symm]
    · simp [h₁, h₂]

/-- Putting a pair in keeps the weight of its first leg. -/
theorem isLegWeight_pairEmbedding {p q : Fin n} (hpq : p ≠ q) (J : Fin n → ι) {γ : I →₀ ℤ}
    {z : RootPower D.a d 2} (hz : IsLegWeight D d (0 : Fin 2) γ z) :
    IsLegWeight D d p γ (pairEmbedding e wt hpq J z) := by
  have hplace : ∀ i, rootLeg D.a d p (H D.a d i) =
      rootPlace D.a d (pairLeg hpq) (rootLeg D.a d (0 : Fin 2) (H D.a d i)) := fun i ↦ by
    rw [rootPlace_rootLeg]
    rfl
  set τ := ∑ j ∈ Finset.Ioi q, wt (J j)
  have hK : IsLegWeight D d (0 : Fin 2) 0
      (legTensor D.a d 2 fun _ ↦ rootLeg D.a d 0 (K D.a d τ)) := by
    have e₂ : (legTensor D.a d 2 fun _ ↦ rootLeg D.a d 0 (K D.a d τ)) =
        rootLeg D.a d (0 : Fin 2) (K D.a d τ) * rootLeg D.a d 1 (K D.a d τ) := by
      simp [legTensor_apply, List.ofFn_succ, rootPlace_rootLeg]
    refine IsLegWeight.of_commute fun i ↦ ?_
    rw [e₂]
    simpa [rootPlace_rootLeg] using
      (((commute_H_K τ i).map (rootLeg D.a d (0 : Fin 1))).map
        (rootPlace D.a d (singleLeg (0 : Fin 2)))).mul_right
      (commute_rootPlace (show singleLeg (0 : Fin 2) 0 ≠ singleLeg 1 0 by decide)
        (rootLeg D.a d 0 (H D.a d i)) (rootLeg D.a d 0 (K D.a d τ)))
  have h0 : IsLegWeight D d p 0 (legTensor D.a d n fun i ↦ if i = p ∨ i = q then 1
      else rootLeg D.a d 0 (e (J i)) * weightTail D.a d (wt ∘ J) i) :=
    IsLegWeight.of_commute fun i ↦ by
      rw [hplace]
      exact (commute_legTensor_rootPlace_pairLeg hpq (by simp) (by simp) _).symm
  have h1 : IsLegWeight D d p (γ + 0) (rootPlace D.a d (pairLeg hpq)
      (z * legTensor D.a d 2 fun _ ↦ rootLeg D.a d 0 (K D.a d (∑ j ∈ Finset.Ioi q, wt (J j))))) :=
    fun i ↦ by
      rw [hplace, ← map_mul, ← map_mul, ← map_sub, hz.mul hK i, AlgHom.map_smul_of_tower]
  simpa [pairEmbedding] using h0.mul h1

end FormalQuantumGroup

end Canon

end
