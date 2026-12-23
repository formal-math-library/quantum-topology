/-
The rank of the pairing of words at the points.
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.ResidueWord

/-!
# The rank of the pairing of words

For polynomials that are one near the point of each node, and for the raising side zero near the
other poles, the pairing of words in blocks has the rank of the residue pairing with the geometric
weight and the orders of the poles at the points.

## Main results

* `QuantumAffine.ResidueData.finrank_range_pairingValue`: the rank.
-/

noncomputable section

open Cluster.ResidueRank MvPolynomial

namespace Cluster.ResidueRank

/-- The geometric weight is symmetric in each block. -/
theorem geometricWeight_mem_blockSymmetric {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]
    (γ : ι → ℤ) (E : Finset (ι × ι)) (β : ι → ℕ) :
    geometricWeight K γ E β ∈ blockSymmetric K β := by
  intro σ
  simp only [geometricWeight, map_prod, map_sum, map_mul, map_pow, rename_X]
  refine Finset.prod_congr rfl fun e _ => ?_
  refine Fintype.prod_equiv (σ e.1) _ _ fun a => Fintype.prod_equiv (σ e.2) _ _ fun b => ?_
  simp [Equiv.sigmaCongrRight]

end Cluster.ResidueRank

namespace QuantumAffine.ResidueData

variable {K ι : Type*} [Field K] (S : ResidueData K ι) [Fintype ι] [DecidableEq ι] {β : ι → ℕ}

/-- The linear factor of two variables of a node, expanded. -/
def exchangeDenom (k : ι) (i j : Fin (β k)) : MvPolynomial (Var β) K :=
  S.shift β (X ⟨k, i⟩ - C S.ratio * X ⟨k, j⟩)

omit [Fintype ι] in
/-- The class of a linear factor. -/
theorem jetMk_exchangeDenom (k : ι) (i j : Fin (β k)) :
    jetMk (S.exponent β) (S.exchangeDenom k i j) =
      S.localVar β ⟨k, i⟩ - algebraMap K _ S.ratio * S.localVar β ⟨k, j⟩ := by
  rw [exchangeDenom, ← AlgHom.comp_apply, ← localize.eq_def]
  rw [map_sub, map_mul, localize_X, localize_X, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

/-- The product over the nodes of the linear factors of the pairs of variables in order. -/
def denomProduct (β : ι → ℕ) : MvPolynomial (Var β) K :=
  ∏ k, ∏ i : Fin (β k), ∏ j ∈ Finset.Ioi i, S.exchangeDenom k i j

/-- The product over the nodes of the linear factors of the pairs of variables, reversed. -/
def denomReversed (β : ι → ℕ) : MvPolynomial (Var β) K :=
  ∏ k, ∏ i : Fin (β k), ∏ j ∈ Finset.Ioi i, S.exchangeDenom k j i

omit [Fintype ι] [DecidableEq ι] in
/-- The constant term of a product of linear factors is not zero. -/
theorem constantCoeff_exchangeDenom_ne_zero (k : ι) (i j : Fin (β k)) :
    constantCoeff (S.exchangeDenom k i j) ≠ 0 := by
  have h : constantCoeff (S.exchangeDenom k i j) = (1 - S.ratio) * S.point k := by
    simp [exchangeDenom, shift]
    ring
  rw [h]
  exact mul_ne_zero (sub_ne_zero.2 S.ratio_ne_one.symm) (S.point_ne_zero k)

omit [Fintype ι] [DecidableEq ι] in
/-- The expansion commutes with the permutations within the nodes. -/
theorem rename_shift (e : ∀ k, Equiv.Perm (Fin (β k))) (p : MvPolynomial (Var β) K) :
    rename (Equiv.sigmaCongrRight e) (S.shift β p) =
      S.shift β (rename (Equiv.sigmaCongrRight e) p) :=
  DFunLike.congr_fun (algHom_ext (A := MvPolynomial (Var β) K)
    (f := (rename (Equiv.sigmaCongrRight e)).comp (S.shift β))
    (g := (S.shift β).comp (rename (Equiv.sigmaCongrRight e))) fun v => by
      simp [shift, Equiv.sigmaCongrRight]) p

omit [Fintype ι] [DecidableEq ι] in
/-- The expansion is surjective. -/
theorem shift_surjective : Function.Surjective (S.shift β) := by
  intro p
  refine ⟨aeval (R := K) (fun v : Var β => C (S.point v.1)⁻¹ * X v - 1) p, ?_⟩
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp, aeval_X, map_sub, map_mul, map_one,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, shift, aeval_X,
      MvPolynomial.algebraMap_eq, ← mul_assoc (C (S.point v.1)⁻¹), ← map_mul,
      inv_mul_cancel₀ (S.point_ne_zero v.1), map_one, one_mul, add_sub_cancel_left]

/-- **The sum over the orders in all nodes is an alternation**, up to a unit. -/
theorem denomProduct_mul_prod_blockOrderSum (P : Var β → Polynomial K) :
    jetMk (S.exponent β) (S.denomProduct β) *
        ∏ k, S.blockOrderSum (fun i : Fin (β k) => (⟨k, i⟩ : Var β)) (fun i => P ⟨k, i⟩) =
      jetMk (S.exponent β) (C (∏ k, ∏ i : Fin (β k), ∏ _j ∈ Finset.Ioi i, (-1 : K)) *
        alternation K β (S.denomReversed β *
          S.shift β (∏ v, Polynomial.aeval (X v) (P v)))) := by
  simp only [blockOrderSum, Fintype.prod_sum]
  rw [alternation_apply, Finset.mul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hone : ∀ k, (∏ i, ∏ j ∈ Finset.Ioi i, jetMk (S.exponent β) (S.exchangeDenom k i j)) *
      exchangeFactor (fun i j => S.exchange β ⟨k, i⟩ ⟨k, j⟩) (e k) =
        (∏ i : Fin (β k), ∏ _j ∈ Finset.Ioi i, (-1 : Jet K (S.exponent β))) *
          ((Equiv.Perm.sign (e k) : ℤ) : Jet K (S.exponent β)) *
          ∏ i, ∏ j ∈ Finset.Ioi i, jetMk (S.exponent β) (S.exchangeDenom k (e k j) (e k i)) := by
    refine fun k => prod_mul_exchangeFactor _ _ (fun i j _ => ?_) (e k)
    rw [jetMk_exchangeDenom, jetMk_exchangeDenom, exchange, exchangeTop, mul_left_comm,
      Ring.mul_inverse_cancel _
        (S.isUnit_localVar_sub β (a := ⟨k, i⟩) (b := ⟨k, j⟩) rfl), mul_one]
    ring
  have hren : rename (Equiv.sigmaCongrRight e) (S.denomReversed β) =
      ∏ k, ∏ i, ∏ j ∈ Finset.Ioi i, S.exchangeDenom k (e k j) (e k i) := by
    simp only [denomReversed, exchangeDenom, map_prod, S.rename_shift]
    simp [Equiv.sigmaCongrRight]
  have hP : jetMk (S.exponent β) (rename (Equiv.sigmaCongrRight e)
      (S.shift β (∏ v, Polynomial.aeval (X v) (P v)))) =
        ∏ k, ∏ i, Polynomial.aeval (S.localVar β ⟨k, e k i⟩) (P ⟨k, i⟩) := by
    rw [S.rename_shift, ← Fintype.prod_sigma' fun k i =>
      Polynomial.aeval (S.localVar β ⟨k, e k i⟩) (P ⟨k, i⟩)]
    rw [← AlgHom.comp_apply, ← localize.eq_def]
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← Polynomial.aeval_algHom_apply, rename_X, localize_aeval]
    rfl
  rw [smul_eq_C_mul, map_mul, map_mul, map_mul, map_mul, hren, hP, denomProduct,
    Finset.prod_mul_distrib, mul_left_comm,
    map_prod (jetMk (K := K) (S.exponent β))]
  simp only [map_prod, ← Finset.prod_mul_distrib, hone]
  simp only [Finset.prod_mul_distrib, blockSign, map_prod, map_intCast, map_neg, map_one]
  ring

/-- The product of the geometric sums is the geometric weight of the orders of the poles. -/
theorem prod_edgeSums :
    ∏ v, S.edgeSums β v = jetMk (S.exponent β)
      (geometricWeight K (fun k => (S.poleOrder k : ℤ)) S.edges β) := by
  set f : Var β → Var β → Jet K (S.exponent β) := fun u v =>
    ∑ n ∈ Finset.range (S.poleOrder u.1), jetVar _ u ^ n * jetVar _ v ^ (S.poleOrder u.1 - 1 - n)
  have hL : ∏ v, S.edgeSums β v =
      ∏ u : Var β, ∏ v : Var β, if (u.1, v.1) ∈ S.edges then f u v else 1 := by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun v _ => by rw [edgeSums, incoming, Finset.prod_filter]
  have hR : jetMk (S.exponent β) (geometricWeight K (fun k => (S.poleOrder k : ℤ)) S.edges β) =
      ∏ k, ∏ l, if (k, l) ∈ S.edges then ∏ i : Fin (β k), ∏ j : Fin (β l), f ⟨k, i⟩ ⟨l, j⟩
        else 1 := by
    rw [← Fintype.prod_prod_type' fun k l => if (k, l) ∈ S.edges then
      ∏ i : Fin (β k), ∏ j : Fin (β l), f ⟨k, i⟩ ⟨l, j⟩ else 1, Fintype.prod_ite_mem,
      geometricWeight, map_prod]
    simp [f, jetVar]
  rw [hL, hR, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Fintype.prod_sigma]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun l _ => by split_ifs <;> simp

variable {eM eP : ι → Polynomial K}

/-- The product of the weights of all removals. -/
theorem prod_poleWeight :
    ∏ v, S.poleWeight β v = jetMk (S.exponent β)
        ((∏ v : Var β, X v ^ S.zeroOrder v.1) *
          geometricWeight K (fun k => (S.poleOrder k : ℤ)) S.edges β) *
      ∏ v, S.removalUnit β v := by
  simp only [poleWeight, Finset.prod_mul_distrib, map_mul, prod_edgeSums, map_prod, map_pow,
    ← jetVar.eq_def]
  ring

omit [Fintype ι] in
/-- Polynomials that are one near the points expand to one. -/
theorem localize_prod_aeval_eq_one [Fintype ι]
    (hM : ∀ k, (Polynomial.X - Polynomial.C (S.point k)) ^ S.bound β ∣ eM k - 1) :
    S.localize β (∏ v : Var β, Polynomial.aeval (X v) (eM v.1)) = 1 := by
  rw [map_prod]
  refine Finset.prod_eq_one fun v _ => ?_
  rw [localize_aeval]
  obtain ⟨d, hd⟩ := hM v.1
  have hle : S.exponent β v ≤ S.bound β := by
    simpa using (Nat.le_add_left _ _).trans (S.sum_exponent_le_bound β v.1 {v})
  have h := congrArg (Polynomial.aeval (S.localVar β v)) hd
  rw [map_sub, map_one, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    localVar, mul_add, mul_one, add_sub_cancel_left, mul_pow, jetVar_pow_eq_zero hle, mul_zero,
    zero_mul, sub_eq_zero] at h
  rw [localVar, mul_add, mul_one]
  exact h

/-- The residue of the jets with the weight of the removals. -/
theorem jetResidue_monomial_geometricWeight {γ : ι → ℤ}
    (hγ : ∀ k, (S.poleOrder k : ℤ) - S.zeroOrder k = if k ∈ S.targets then -γ k else γ k)
    (Q : MvPolynomial (Var β) K) :
    jetResidue (S.exponent_pos β) (jetMk (S.exponent β) ((∏ v : Var β, X v ^ S.zeroOrder v.1) *
        geometricWeight K (fun k => (S.poleOrder k : ℤ)) S.edges β * Q)) =
      coeffResidue (geometricExponent S.edges S.targets γ β) β (geometricWeight K γ S.edges β)
        Q := by
  have hsrc : ∀ e ∈ S.edges, γ e.1 = (S.poleOrder e.1 : ℤ) - S.zeroOrder e.1 := fun e he => by
    rw [hγ, if_neg (S.edge_source e he)]
  have hexp : ∀ e ∈ S.edges, geometricExponent S.edges S.targets γ β e.1 ≤ γ e.1 :=
    fun e he => by rw [geometricExponent, if_neg (S.edge_source e he)]
  refine (jetResidue_jetMk (β := β) (E := S.nodeExponent β)
    (fun v => S.exponent_pos β v) _).trans ?_
  rw [coeffResidue_mul, one_mul]
  have hfun : (fun k => (S.nodeExponent β k : ℤ)) = fun k =>
      ((geometricExponent S.edges S.targets γ β k + ((∑ e ∈ S.edges with e.2 = k,
        β e.1 * ((S.poleOrder e.1 : ℤ).toNat - (γ e.1).toNat) : ℕ) : ℤ)) +
          S.zeroOrder k) := by
    funext k
    have hk := hγ k
    by_cases hT : k ∈ S.targets
    · rw [if_pos hT] at hk
      have hsum : ∑ e ∈ S.edges with e.2 = k, (β e.1 : ℤ) * max (γ e.1) 0 +
          ((∑ e ∈ S.edges with e.2 = k,
            β e.1 * ((S.poleOrder e.1 : ℤ).toNat - (γ e.1).toNat) : ℕ) : ℤ) =
          ((∑ e ∈ S.edges with e.2 = k, β e.1 * S.poleOrder e.1 : ℕ) : ℤ) := by
        rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e he => ?_
        have h1 := hsrc e (Finset.mem_filter.1 he).1
        rw [Int.toNat_natCast, Nat.cast_mul, Nat.cast_mul, ← mul_add,
          Nat.cast_sub (by omega), Int.toNat_eq_max]
        ring
      rw [geometricExponent, if_pos hT, nodeExponent, Nat.cast_add]
      omega
    · rw [if_neg hT] at hk
      rw [geometricExponent, if_neg hT, S.nodeExponent_of_notMem β hT,
        Finset.sum_eq_zero (s := S.edges.filter fun e => e.2 = k) fun e he => ?_]
      · simp only [Nat.cast_zero]
        omega
      · obtain ⟨he, hek⟩ := Finset.mem_filter.1 he
        exact absurd (hek ▸ S.edge_target e he) hT
  have h1 := coeffResidue_monomial_mul (β := β)
    (fun k => geometricExponent S.edges S.targets γ β k + ((∑ e ∈ S.edges with e.2 = k,
      β e.1 * ((S.poleOrder e.1 : ℤ).toNat - (γ e.1).toNat) : ℕ) : ℤ))
    S.zeroOrder (geometricWeight K (fun k => (S.poleOrder k : ℤ)) S.edges β)
  have h2 := coeffResidue_geometricWeight_bound (β := β)
    (geometricExponent S.edges S.targets γ β) γ (fun k => (S.poleOrder k : ℤ)) S.edges
    (fun e he e' he' h => S.edge_source e he (h ▸ S.edge_target e' he')) hexp
    (fun e he => by rw [hsrc e he]; omega) (1 : MvPolynomial (Var β) K)
  rw [mul_one, mul_one] at h2
  rw [hfun, h1, h2]

variable [CharZero K]

/-- **The rank of the pairing of words in blocks.** -/
theorem finrank_range_pairingValue {γ : ι → ℤ}
    (hγ : ∀ k, (S.poleOrder k : ℤ) - S.zeroOrder k = if k ∈ S.targets then -γ k else γ k)
    (hM : ∀ k, (Polynomial.X - Polynomial.C (S.point k)) ^ S.bound β ∣ eM k - 1)
    (hP : ∀ k, S.den k * (Polynomial.X - Polynomial.C (S.ratio * S.point k)) ^ S.bound β ∣ eP k)
    (hP1 : ∀ k, (Polynomial.X - Polynomial.C (S.point k)) ^ S.bound β ∣ eP k - 1) :
    Module.finrank K (LinearMap.range (LinearMap.pi fun Ps : Var β → Polynomial K =>
      pairingValue Sigma.fst S.degree S.series S.zeroMode S.scalar
          ((variableList β S.targets).map fun v => (v.1, eP v.1 * Ps v))
          (variableList β S.targets) ∘ₗ
        LinearMap.mulLeft K (∏ v : Var β, Polynomial.aeval (X v) (eM v.1)))) =
      rank K (geometricExponent S.edges S.targets γ β) β (geometricWeight K γ S.edges β) := by
  have hD := S.exponent_pos β
  -- the unit of all removals
  have hden : IsUnit (jetMk (S.exponent β) (S.denomProduct β)) := isUnit_jetMk (by
    simp only [denomProduct, map_prod, Finset.prod_ne_zero_iff]
    exact fun k _ i _ j _ => S.constantCoeff_exchangeDenom_ne_zero k i j)
  obtain ⟨u, hu⟩ := jetMk_surjective (K := K) (S.exponent β)
    ((∏ v, S.removalUnit β v) * Ring.inverse (jetMk (S.exponent β) (S.denomProduct β)))
  have hu0 : constantCoeff u ≠ 0 := constantCoeff_ne_zero_of_isUnit hD (by
    rw [hu]
    exact (IsUnit.prod_iff.2 fun v _ => S.isUnit_removalUnit β v).mul hden.ringInverse)
  set κ : K := (∏ v : Var β, S.scalar v.1 * S.removalScalar β v.1) *
    ∏ k, ∏ i : Fin (β k), ∏ _j ∈ Finset.Ioi i, (-1 : K)
  have hκ : κ ≠ 0 := by
    simp only [κ, mul_ne_zero_iff, Finset.prod_ne_zero_iff, removalScalar]
    exact ⟨fun v _ => ⟨S.scalar_ne_zero _, inv_ne_zero (pow_ne_zero _ (S.point_ne_zero _))⟩,
      fun k _ i _ j _ => neg_ne_zero.2 one_ne_zero⟩
  set kk : MvPolynomial (Var β) K := C κ * u with hkk
  set h : MvPolynomial (Var β) K := S.denomReversed β with hh
  set w := geometricWeight K γ S.edges β
  set γ' := geometricExponent S.edges S.targets γ β
  have hw : w ∈ blockSymmetric K β := geometricWeight_mem_blockSymmetric _ _ _
  set B : MvPolynomial (Var β) K →ₗ[K] Module.Dual K (MvPolynomial (Var β) K) :=
    (LinearMap.mul K _).compr₂ (coeffResidue γ' β w) ∘ₗ
      LinearMap.mulLeft K h ∘ₗ alternation K β ∘ₗ LinearMap.mulLeft K kk
  have hB : ∀ F G, B F G = coeffResidue γ' β w (G * h * alternation K β (kk * F)) := fun F G => by
    change coeffResidue γ' β w (h * alternation K β (kk * F) * G) = _
    congr 1
    ring
  have hval : ∀ G (Ps : Var β → Polynomial K),
      pairingValue Sigma.fst S.degree S.series S.zeroMode S.scalar
          ((variableList β S.targets).map fun v => (v.1, eP v.1 * Ps v))
          (variableList β S.targets)
          ((∏ v : Var β, Polynomial.aeval (X v) (eM v.1)) * G) =
        B (S.shift β G) (S.shift β (∏ v, Polynomial.aeval (X v) (Ps v))) := by
    intro G Ps
    rw [S.pairingValue_variableList hP hP1 Ps, map_mul (S.localize β),
      S.localize_prod_aeval_eq_one hM, one_mul, prod_poleWeight, hB]
    set sgn := ∏ k, ∏ i : Fin (β k), ∏ _j ∈ Finset.Ioi i, (-1 : K)
    set F := S.shift β (∏ v, Polynomial.aeval (X v) (Ps v))
    set z := jetMk (S.exponent β) ((∏ v : Var β, X v ^ S.zeroOrder v.1) *
      geometricWeight K (fun k => (S.poleOrder k : ℤ)) S.edges β)
    set Sg := ∏ k, S.blockOrderSum (fun i : Fin (β k) => (⟨k, i⟩ : Var β)) fun i => Ps ⟨k, i⟩
    have hsum : z * (∏ v, S.removalUnit β v) * Sg * S.localize β G =
        z * jetMk (S.exponent β) (u * S.shift β G * (C sgn * alternation K β (h * F))) := by
      rw [map_mul, map_mul, hu, ← S.denomProduct_mul_prod_blockOrderSum Ps, localize,
        AlgHom.comp_apply]
      linear_combination (-(z * (∏ v, S.removalUnit β v) * Sg * jetMk _ (S.shift β G))) *
        Ring.mul_inverse_cancel _ hden
    rw [hsum, ← map_mul, S.jetResidue_monomial_geometricWeight hγ]
    have e1 : u * S.shift β G * (C sgn * alternation K β (h * F)) =
        sgn • (alternation K β (h * F) * (u * S.shift β G)) := by
      rw [smul_eq_C_mul]; ring
    rw [e1, map_smul, coeffResidue_alternation_mul γ' hw]
    have e2 : F * h * alternation K β (kk * S.shift β G) =
        κ • (h * F * alternation K β (u * S.shift β G)) := by
      rw [hkk, mul_assoc (C κ), ← smul_eq_C_mul, map_smul, mul_smul_comm, mul_comm h F]
    rw [e2, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have hspan : ∀ φ : Module.Dual K (MvPolynomial (Var β) K),
      (∀ Ps : Var β → Polynomial K, φ (S.shift β (∏ v, Polynomial.aeval (X v) (Ps v))) = 0) →
        φ = 0 := by
    intro φ hφ
    refine LinearMap.ext fun p => ?_
    obtain ⟨q, rfl⟩ := S.shift_surjective p
    induction q using MvPolynomial.induction_on' with
    | add q q' hq hq' => simp only [map_add, hq, hq']
    | monomial d c =>
      have hmon : monomial d c =
          c • ∏ v : Var β, Polynomial.aeval (X v) ((Polynomial.X : Polynomial K) ^ d v) := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, smul_eq_C_mul]
        simp
      rw [hmon, map_smul, map_smul, hφ fun v => Polynomial.X ^ d v, smul_zero, LinearMap.zero_apply]
  rw [finrank_range_eq_of_ker_eq (g := B ∘ₗ (S.shift β).toLinearMap), LinearMap.range_comp,
    LinearMap.range_eq_top.2 S.shift_surjective, Submodule.map_top,
    finrank_range_alternation_pairing γ' hw (h := kk) (k := h) ?_ ?_ hB]
  · rw [hkk, map_mul, constantCoeff_C]
    exact mul_ne_zero hκ hu0
  · simp only [hh, denomReversed, map_prod, Finset.prod_ne_zero_iff]
    exact fun k _ i _ j _ => S.constantCoeff_exchangeDenom_ne_zero k j i
  · ext G
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    refine ⟨fun hG => hspan _ fun Ps => ?_, fun hG => funext fun Ps => ?_⟩
    · rw [← hval]
      exact congrFun hG Ps
    · rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, hval, hG]
      rfl

end QuantumAffine.ResidueData

end
