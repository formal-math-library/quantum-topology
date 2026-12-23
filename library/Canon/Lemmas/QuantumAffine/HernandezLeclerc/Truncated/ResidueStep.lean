/-
The effect of removing one variable, expanded at the points of the nodes.
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.ResidueData

/-!
# One removal at the points

With polynomials that are one near the point of a node and zero near the other poles, the removal
of a variable is the residue at that point. Against the top power of the variable it becomes the
multiplication by the weight of the removal and by the exchange factors with the later variables
of the node.

## Main results

* `Cluster.ResidueRank.topCoeff_comp_affine`: residues in an affine coordinate.
* `QuantumAffine.ResidueData.jetResidue_localize_removeVariable`: one removal.
-/

noncomputable section

open Polynomial

namespace Cluster.ResidueRank

variable {A : Type*} [CommRing A]

/-- A linear factor divides a power of another that reaches the nilpotency of the difference. -/
theorem X_sub_C_dvd_X_sub_C_pow {u y : A} {n : ℕ} (h : (y - u) ^ n = 0) :
    X - C y ∣ (X - C u) ^ n := by
  have h1 := sub_dvd_pow_sub_pow (X - C u) (C (y - u)) n
  rwa [← C_pow, h, map_zero, sub_zero, map_sub, sub_sub, add_sub_cancel] at h1

/-- **Residues in an affine coordinate.** -/
theorem topCoeff_comp_affine [Nontrivial A] {Q Q₁ : A[X]} (hQ : Q.Monic) (hQ₁ : Q₁.Monic)
    (hdeg : Q.natDegree ≠ 0) (hdeg₁ : Q₁.natDegree = Q.natDegree) (c : A)
    (h : Q.comp (C c * (1 + X)) = C (c ^ Q.natDegree) * Q₁) (G : A[X]) :
    topCoeff Q₁ (G.comp (C c * (1 + X))) = c ^ (Q.natDegree - 1) * topCoeff Q G := by
  set φ := C c * (1 + X) with hφ
  set m := Q.natDegree with hm
  have hr : (G %ₘ Q).natDegree < m := natDegree_modByMonic_lt G hQ fun h => hdeg (by
    rw [hm, h, natDegree_one])
  have hdvd : Q₁ ∣ G.comp φ - (G %ₘ Q).comp φ := by
    conv_rhs => enter [1]; rw [← modByMonic_add_div G Q, add_comp, mul_comp, h]
    rw [add_sub_cancel_left]
    exact (dvd_mul_left _ _).mul_right _
  have hco : ∀ i, (φ ^ i).natDegree ≤ i ∧ (φ ^ i).coeff i = c ^ i := fun i => by
    rw [hφ, mul_pow, ← C_pow, coeff_C_mul, coeff_one_add_X_pow, Nat.choose_self, Nat.cast_one,
      mul_one]
    refine ⟨(natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_), rfl⟩
    calc i * (1 + X : A[X]).natDegree ≤ i * 1 :=
          Nat.mul_le_mul_left _ ((natDegree_add_le _ _).trans (by simp))
      _ = i := mul_one i
  have hdeg2 : ((G %ₘ Q).comp φ).natDegree < m :=
    (natDegree_comp_le.trans (Nat.mul_le_mul_left _ (show φ.natDegree ≤ 1 by
      simpa using (hco 1).1))).trans_lt (by simpa using hr)
  rw [topCoeff_eq_of_dvd_sub hQ₁ hdvd, topCoeff_apply, topCoeff_apply, hdeg₁, ← hm,
    (modByMonic_eq_self_iff hQ₁).2 (by
      rw [degree_eq_natDegree hQ₁.ne_zero, hdeg₁, degree_lt_iff_coeff_zero]
      exact fun i hi => coeff_eq_zero_of_natDegree_lt (hdeg2.trans_le (by exact_mod_cast hi)))]
  rw [comp_eq_sum_left, sum_over_range' (G %ₘ Q) (fun n => by simp) m hr,
    finsetSum_coeff, Finset.sum_eq_single_of_mem (m - 1) (Finset.mem_range.2 (by omega)),
    coeff_C_mul, (hco (m - 1)).2, mul_comm]
  intro i hi hne
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((hco i).1.trans_lt ?_), mul_zero]
  have := Finset.mem_range.1 hi
  omega

/-- **The sum of the residues as one coefficient** in an affine coordinate. -/
theorem topCoeff_eq_coeff_comp [Nontrivial A] {Q Q₁ H : A[X]} (hQ : Q.Monic) (hQ₁ : Q₁.Monic)
    (hdeg : Q.natDegree ≠ 0) (hdeg₁ : Q₁.natDegree = Q.natDegree) {c u : A} {D : ℕ}
    (h : Q.comp (C c * (1 + X)) = C (c ^ Q.natDegree) * Q₁) (hH : Q₁ * H = X ^ D)
    (hu : u * c ^ (Q.natDegree - 1) = 1) (G : A[X]) :
    topCoeff Q G = u * (G.comp (C c * (1 + X)) * H).coeff (D - 1) := by
  rw [← topCoeff_eq_coeff_mul hQ₁ (hdeg₁ ▸ hdeg) hH,
    topCoeff_comp_affine hQ hQ₁ hdeg hdeg₁ c h, ← mul_assoc, hu, one_mul]

end Cluster.ResidueRank

namespace QuantumAffine

open Cluster.ResidueRank

namespace ResidueData

variable {K ι : Type*} [Field K] (S : ResidueData K ι) [Fintype ι] [DecidableEq ι] (β : ι → ℕ)

/-- The orders of the poles at the incoming sources. -/
theorem sum_incoming_poleOrder (k : ι) :
    ∑ v ∈ S.incoming β k, S.poleOrder v.1 =
      ∑ e ∈ S.edges with e.2 = k, β e.1 * S.poleOrder e.1 := by
  rw [incoming, Finset.sum_filter, Fintype.sum_sigma]
  refine ((Finset.sum_nbij' (s := {e ∈ S.edges | e.2 = k})
    (t := Finset.univ.filter fun i => (i, k) ∈ S.edges) (g := fun i => β i * S.poleOrder i)
    (fun e => e.1) (fun j => (j, k)) ?_ ?_ ?_ ?_ fun _ _ => rfl).trans ?_).symm
  · rintro ⟨i, j⟩ he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he.2 ▸ he.1
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa using hi
  · rintro ⟨i, j⟩ he
    rw [← (Finset.mem_filter.1 he).2]
  · exact fun _ _ => rfl
  · rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ => by simp

/-- The bound covers the pole at a node and any set of variables. -/
theorem sum_exponent_le_bound (k : ι) (s : Finset (Var β)) :
    S.poleOrder k + ∑ v ∈ s, S.exponent β v ≤ S.bound β :=
  add_le_add (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    (Finset.sum_le_sum_of_subset (Finset.subset_univ s))

omit [Fintype ι] in
/-- The expansion of a variable after dropping another. -/
theorem dropVar_localVar {a v : Var β} (h : v ≠ a) :
    dropVar (S.exponent β) a (S.localVar β v) = S.localVar β v := by
  rw [localVar, map_mul, map_add, map_one, AlgHom.commutes, dropVar_jetVar, if_neg h]

/-- An incoming source is not the variable removed. -/
theorem ne_of_mem_incoming {a v : Var β} (hv : v ∈ S.incoming β a.1) : v ≠ a :=
  fun e => S.edge_ne (Finset.mem_filter.1 hv).2 (congrArg Sigma.fst e)

variable {β}

/-- The part of the denominator at the point of a node. -/
def localPart (β : ι → ℕ) (k : ι) : (Jet K (S.exponent β))[X] :=
  (X - C (algebraMap K _ (S.point k))) ^ S.poleOrder k *
    ∏ v ∈ S.incoming β k, (X - C (algebraMap K _ (S.degree k v.1) * S.localVar β v))

/-- The geometric sums that complete the part at the point to a power of the variable. -/
def localSums (β : ι → ℕ) (k : ι) : (Jet K (S.exponent β))[X] :=
  ∏ v ∈ S.incoming β k, ∑ n ∈ Finset.range (S.poleOrder v.1),
    C (jetVar _ v) ^ n * X ^ (S.poleOrder v.1 - 1 - n)

/-- An incoming source times its degree is the point of the target, expanded. -/
theorem degree_mul_localVar {k : ι} {v : Var β} (hv : v ∈ S.incoming β k) :
    algebraMap K _ (S.degree k v.1) * S.localVar β v =
      algebraMap K _ (S.point k) * (1 + jetVar _ v) := by
  rw [localVar, ← mul_assoc, ← map_mul, S.degree_edge _ _ (Finset.mem_filter.1 hv).2]

/-- The part at the point is monic. -/
theorem monic_localPart (k : ι) : (S.localPart β k).Monic :=
  ((monic_X_sub_C _).pow _).mul (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)

/-- The degree of the part at the point. -/
theorem natDegree_localPart [Nontrivial (Jet K (S.exponent β))] (k : ι) :
    (S.localPart β k).natDegree = S.localDegree β k := by
  rw [localPart, localDegree, ((monic_X_sub_C _).pow _).natDegree_mul
    (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _), (monic_X_sub_C _).natDegree_pow,
    natDegree_X_sub_C, mul_one, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun v _ => natDegree_X_sub_C _, Finset.sum_const, smul_eq_mul, mul_one]

/-- In the coordinate at the point the roots are nilpotent. -/
theorem localPart_comp (k : ι) :
    (S.localPart β k).comp (C (algebraMap K _ (S.point k)) * (1 + X)) =
      C (algebraMap K _ (S.point k) ^ S.localDegree β k) *
        (X ^ S.poleOrder k * ∏ v ∈ S.incoming β k, (X - C (jetVar _ v))) := by
  set c := algebraMap K (Jet K (S.exponent β)) (S.point k) with hc
  have h1 : (X - C c).comp (C c * (1 + X)) = C c * X := by
    rw [sub_comp, X_comp, C_comp]
    ring
  have h2 : ∀ v ∈ S.incoming β k,
      (X - C (algebraMap K _ (S.degree k v.1) * S.localVar β v)).comp (C c * (1 + X)) =
        C c * (X - C (jetVar _ v)) := fun v hv => by
    rw [sub_comp, X_comp, C_comp, S.degree_mul_localVar hv, ← hc, map_mul, map_add, map_one]
    ring
  rw [localPart, localDegree, mul_comp, pow_comp, prod_comp, Finset.prod_congr rfl h2,
    Finset.prod_mul_distrib, Finset.prod_const, h1, mul_pow, pow_add, map_mul, C_pow, C_pow]
  ring

/-- The geometric sums complete the part at the point. -/
theorem mul_localSums (a : Var β) :
    (X ^ S.poleOrder a.1 * ∏ v ∈ S.incoming β a.1, (X - C (jetVar (K := K) (S.exponent β) v))) *
        S.localSums β a.1 = X ^ S.exponent β a := by
  rw [localSums, mul_assoc, ← Finset.prod_mul_distrib, exponent, nodeExponent,
    ← sum_incoming_poleOrder, pow_add,
    ← Finset.prod_pow_eq_pow_sum (S.incoming β a.1) (fun v => S.poleOrder v.1)
      (X : (Jet K (S.exponent β))[X])]
  refine congrArg _ (Finset.prod_congr rfl fun v hv => ?_)
  have h := geom_sum₂_mul (C (jetVar (K := K) (S.exponent β) v)) X (S.poleOrder v.1)
  rw [← C_pow, jetVar_pow_eq_zero (S.exponent_of_mem_incoming β hv).le, map_zero, zero_sub] at h
  linear_combination -h

/-- The part at the point divides the power that covers all poles. -/
theorem localPart_dvd (k : ι) :
    S.localPart β k ∣ (X - C (algebraMap K _ (S.point k))) ^ S.bound β := by
  refine dvd_trans ?_ (pow_dvd_pow _ (S.sum_exponent_le_bound β k (S.incoming β k)))
  rw [localPart, pow_add]
  refine mul_dvd_mul_left _ ((Finset.prod_dvd_prod_of_dvd _ _ fun v hv => ?_).trans
    (Finset.prod_pow_eq_pow_sum _ _ _).dvd)
  refine X_sub_C_dvd_X_sub_C_pow ?_
  rw [S.degree_mul_localVar hv, ← mul_sub_one, add_sub_cancel_left, mul_pow,
    jetVar_pow_eq_zero le_rfl, mul_zero]

variable (a : Var β) (s : Finset (Var β))

/-- The part of the numerator in the expansion of a removal, the later variables of the node
being `s`. -/
def topPart : (Jet K (S.exponent β))[X] :=
  ((X - C (S.point a.1)) ^ S.zeroOrder a.1 * S.num a.1).map (algebraMap K _) *
    ((∏ b ∈ s, (C (algebraMap K _ S.ratio) * X - C (S.localVar β b))) *
      ∏ v ∈ S.incoming β a.1,
        (C (algebraMap K _ (S.degree a.1 v.1)) * X - C (S.localVar β v)))

/-- The part of the denominator away from the point. -/
def awayPart : (Jet K (S.exponent β))[X] :=
  (S.den a.1).map (algebraMap K _) *
    ∏ b ∈ s, (X - C (algebraMap K _ S.ratio * S.localVar β b))

omit [Fintype ι] in
/-- The part away from the point is monic. -/
theorem monic_awayPart : (S.awayPart a s).Monic :=
  ((S.den_monic _).map _).mul (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)

variable {a s}

/-- The part away from the point divides a polynomial that vanishes at the other poles. -/
theorem awayPart_dvd (hs : ∀ b ∈ s, b.1 = a.1) {eP : K[X]}
    (hP : S.den a.1 * (X - C (S.ratio * S.point a.1)) ^ S.bound β ∣ eP) :
    S.awayPart a s ∣ eP.map (algebraMap K _) := by
  refine dvd_trans ?_ (Polynomial.map_dvd _ hP)
  rw [awayPart, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  refine mul_dvd_mul_left _ (dvd_trans ?_ (pow_dvd_pow _
    ((Nat.le_add_left _ _).trans (S.sum_exponent_le_bound β a.1 s))))
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun b hb => X_sub_C_dvd_X_sub_C_pow ?_).trans
    (Finset.prod_pow_eq_pow_sum _ _ _).dvd
  rw [map_mul, localVar, hs b hb, ← mul_sub, ← mul_sub_one, add_sub_cancel_left, mul_pow,
    mul_pow, jetVar_pow_eq_zero le_rfl, mul_zero, mul_zero]

/-- Evaluation at a variable at its point, the coefficients made free of it. -/
def evalAt (a : Var β) : (Jet K (S.exponent β))[X] →+* Jet K (S.exponent β) :=
  eval₂RingHom (dropVar (K := K) (S.exponent β) a).toRingHom (S.localVar β a)

omit [Fintype ι] in
/-- A polynomial with scalar coefficients at a variable. -/
theorem evalAt_map (p : K[X]) :
    S.evalAt a (p.map (algebraMap K _)) = aeval (S.localVar β a) p := by
  rw [evalAt, coe_eval₂RingHom, eval₂_map, aeval_def]
  congr 1
  exact (dropVar (K := K) (S.exponent β) a).comp_algebraMap

omit [Fintype ι] in
/-- An expanded polynomial split at a variable, evaluated at that variable. -/
theorem evalAt_split (G : MvPolynomial (Var β) K) :
    S.evalAt a ((splitVariable a G).map
      (S.localize β : MvPolynomial (Var β) K →+* Jet K (S.exponent β))) = S.localize β G := by
  rw [evalAt, coe_eval₂RingHom, eval₂_map]
  induction G using MvPolynomial.induction_on with
  | C k => simp [splitVariable, ← MvPolynomial.algebraMap_eq]
  | add F F' hF hF' => rw [map_add, eval₂_add, hF, hF', map_add]
  | mul_X F i hF =>
    rw [map_mul, eval₂_mul, hF, map_mul]
    congr 1
    rcases eq_or_ne i a with rfl | hi
    · simp [splitVariable]
    · simpa [splitVariable, hi] using S.dropVar_localVar β hi

/-- The part of the numerator at the variable. -/
theorem evalAt_topPart (hs : ∀ b ∈ s, b ≠ a) :
    S.evalAt a (S.topPart a s) = algebraMap K _ (S.point a.1 ^ S.zeroOrder a.1) *
      jetVar _ a ^ S.zeroOrder a.1 * aeval (S.localVar β a) (S.num a.1) *
        ((∏ b ∈ s, S.exchangeTop β a b) * ∏ v ∈ S.incoming β a.1,
          (algebraMap K _ (S.degree a.1 v.1) * S.localVar β a - S.localVar β v)) := by
  rw [topPart, map_mul, evalAt_map, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul,
    map_prod, map_prod]
  simp only [evalAt, map_sub, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  congr 1
  · rw [map_pow, ← mul_pow]
    congr 2
    rw [localVar]
    ring
  · congr 1
    · exact Finset.prod_congr rfl fun b hb => by rw [S.dropVar_localVar β (hs b hb)]; rfl
    · exact Finset.prod_congr rfl fun v hv => by
        rw [S.dropVar_localVar β (S.ne_of_mem_incoming β hv)]

omit [Fintype ι] in
/-- The part of the denominator away from the point at the variable. -/
theorem evalAt_awayPart (hs : ∀ b ∈ s, b ≠ a) :
    S.evalAt a (S.awayPart a s) = aeval (S.localVar β a) (S.den a.1) *
      ∏ b ∈ s, (S.localVar β a - algebraMap K _ S.ratio * S.localVar β b) := by
  rw [awayPart, map_mul, evalAt_map, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  simp only [evalAt, map_sub, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    S.dropVar_localVar β (hs b hb)]

omit [Fintype ι] in
/-- In the coordinate at the point evaluation is at the nilpotent part of the variable. -/
theorem eval₂_comp (F : (Jet K (S.exponent β))[X]) :
    (F.comp (C (algebraMap K _ (S.point a.1)) * (1 + X))).eval₂
      (dropVar (K := K) (S.exponent β) a).toRingHom (jetVar _ a) = S.evalAt a F := by
  induction F using Polynomial.induction_on' with
  | add F F' hF hF' => rw [add_comp, eval₂_add, map_add, hF, hF']
  | monomial n z =>
    simp [evalAt, localVar, ← C_mul_X_pow_eq_monomial, mul_comp, eval₂_pow, eval₂_mul]

/-- The geometric sums at the variable. -/
theorem eval₂_localSums :
    (S.localSums β a.1).eval₂ (dropVar (K := K) (S.exponent β) a).toRingHom (jetVar _ a) =
      S.edgeSums β a := by
  simp only [localSums, edgeSums, eval₂_finsetProd, eval₂_finsetSum, eval₂_mul, eval₂_pow,
    eval₂_C, eval₂_X]
  refine Finset.prod_congr rfl fun v hv => Finset.sum_congr rfl fun n _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, dropVar_jetVar,
    if_neg (S.ne_of_mem_incoming β hv)]

/-- Against the geometric sums the part at the point vanishes at the variable. -/
theorem edgeSums_mul_evalAt_localPart : S.edgeSums β a * S.evalAt a (S.localPart β a.1) = 0 := by
  rw [← eval₂_localSums, ← eval₂_comp, ← eval₂_mul, mul_comm (S.localSums β a.1),
    localPart_comp, mul_assoc, S.mul_localSums, eval₂_mul, eval₂_pow, eval₂_X,
    jetVar_pow_eq_zero le_rfl, mul_zero]

variable {after : List (Var β)}

/-- The series moved through the later variables. -/
theorem isRationalSeries_localize [Nontrivial (Jet K (S.exponent β))] (hafter : after.Nodup)
    (hsrc : ∀ v ∈ S.incoming β a.1, v ∈ after)
    (hord : ∀ b ∈ after, a.1 ∈ S.targets ∨ b.1 ∉ S.targets) :
    IsRationalSeries
      (PowerSeries.map (S.localize β : MvPolynomial (Var β) K →+* Jet K (S.exponent β))
        (wordSeries Sigma.fst S.degree S.series a.1 after))
      (S.localize β (wordZeroMode Sigma.fst S.degree S.zeroMode a.1 after))
      (S.topPart a (after.toFinset.filter fun b => b.1 = a.1))
      (S.localPart β a.1 * S.awayPart a (after.toFinset.filter fun b => b.1 = a.1)) := by
  let p : Var β → Prop := fun b => b.1 = a.1 ∨ (b.1, a.1) ∈ S.edges
  have hsplit : ∀ f : Var β → (Jet K (S.exponent β))[X],
      (after.map fun b => if p b then f b else 1).prod =
        (∏ b ∈ after.toFinset.filter fun b => b.1 = a.1, f b) *
          ∏ v ∈ S.incoming β a.1, f v := fun f => by
    refine (List.prod_toFinset (fun b => if p b then f b else 1) hafter).symm.trans ?_
    rw [← Finset.prod_union, ← Finset.prod_filter]
    · refine Finset.prod_congr ?_ fun _ _ => rfl
      ext b
      have := hsrc b
      simp only [incoming, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp only [p, incoming, Finset.mem_union, Finset.mem_filter, List.mem_toFinset,
        Finset.mem_univ, true_and]
      tauto
    · exact Finset.disjoint_left.2 fun b hb hb' =>
        S.edge_ne (Finset.mem_filter.1 hb').2 (Finset.mem_filter.1 hb).2
  have h := IsRationalSeries.map_wordSeries (ψ := S.series) (ψ' := S.zeroMode)
    (num := fun k => (X - C (S.point k)) ^ S.zeroOrder k * S.num k)
    (den := fun k => (X - C (S.point k)) ^ S.poleOrder k * S.den k)
    Sigma.fst S.degree (S.localize β) a.1 (S.rational a.1) after p
    (fun b _ hb => by
      rcases hb with h | h
      · rw [h, S.degree_self]; exact S.ratio_ne_zero
      · intro h0
        exact S.point_ne_zero a.1 (by rw [← S.degree_edge _ _ h, h0, zero_mul]))
    (fun b hb hp => S.degree_eq_one _ _ (fun h => hp (Or.inl h.symm)) (fun h => hp (Or.inr h))
      (hord b hb))
  simp only [hsplit, localize_X] at h
  have hsame : ∀ f : K → Var β → (Jet K (S.exponent β))[X],
      ∏ b ∈ after.toFinset.filter (fun b => b.1 = a.1), f (S.degree a.1 b.1) b =
        ∏ b ∈ after.toFinset.filter (fun b => b.1 = a.1), f S.ratio b := fun f =>
    Finset.prod_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2, S.degree_self]
  rw [hsame fun t b => C (algebraMap K _ t) * X - C (S.localVar β b),
    hsame fun t b => X - C (algebraMap K _ t * S.localVar β b)] at h
  convert h using 1
  · rw [topPart]
  · rw [localPart, awayPart, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
      map_C]
    ring

/-- The sum of the residues at the point as one coefficient, in the coordinate there. -/
theorem topCoeff_localPart [Nontrivial (Jet K (S.exponent β))]
    (F : (Jet K (S.exponent β))[X]) :
    topCoeff (S.localPart β a.1) F = algebraMap K _ (S.removalScalar β a.1) *
      (F.comp (C (algebraMap K _ (S.point a.1)) * (1 + X)) * S.localSums β a.1).coeff
        (S.exponent β a - 1) := by
  set Q := S.localPart β a.1 with hQ
  have hQm : Q.Monic := S.monic_localPart _
  have hQdeg : Q.natDegree = S.localDegree β a.1 := S.natDegree_localPart _
  have hm0 : Q.natDegree ≠ 0 := hQdeg ▸ (Nat.add_pos_left (S.poleOrder_pos _) _).ne'
  have hQ₁m : (X ^ S.poleOrder a.1 *
      ∏ v ∈ S.incoming β a.1, (X - C (jetVar (K := K) (S.exponent β) v))).Monic :=
    (monic_X_pow _).mul (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)
  have hQ₁deg : (X ^ S.poleOrder a.1 *
      ∏ v ∈ S.incoming β a.1, (X - C (jetVar (K := K) (S.exponent β) v))).natDegree =
        Q.natDegree := by
    rw [hQdeg, localDegree, (monic_X_pow _).natDegree_mul
      (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _), natDegree_X_pow,
      natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _,
      Finset.sum_congr rfl fun v _ => natDegree_X_sub_C _, Finset.sum_const, smul_eq_mul, mul_one]
  have hcomp : Q.comp (C (algebraMap K _ (S.point a.1)) * (1 + X)) =
      C (algebraMap K (Jet K (S.exponent β)) (S.point a.1) ^ Q.natDegree) *
        (X ^ S.poleOrder a.1 * ∏ v ∈ S.incoming β a.1, (X - C (jetVar (S.exponent β) v))) := by
    rw [hQdeg]
    exact S.localPart_comp a.1
  refine topCoeff_eq_coeff_comp hQm hQ₁m hm0 hQ₁deg hcomp (S.mul_localSums a) ?_ F
  rw [hQdeg, removalScalar, ← map_pow, ← map_mul,
    inv_mul_cancel₀ (pow_ne_zero _ (S.point_ne_zero _)), map_one]

/-- The numerator over the variable is a polynomial. -/
theorem exists_mul_X_eq [Nontrivial (Jet K (S.exponent β))] (hafter : after.Nodup)
    (hsrc : ∀ v ∈ S.incoming β a.1, v ∈ after)
    (hord : ∀ b ∈ after, a.1 ∈ S.targets ∨ b.1 ∉ S.targets) (P : K[X])
    (G : MvPolynomial (Var β) K) :
    ∃ H : (Jet K (S.exponent β))[X], ∃ z : Jet K (S.exponent β),
      H * X = S.topPart a (after.toFinset.filter fun b => b.1 = a.1) - C z * (S.localPart β a.1 *
        S.awayPart a (after.toFinset.filter fun b => b.1 = a.1)) ∧
      S.localize β (removeVariable Sigma.fst S.degree S.series S.zeroMode a.1 after a P G) =
        topCoeff (S.localPart β a.1 * S.awayPart a (after.toFinset.filter fun b => b.1 = a.1))
          (H * (P.map (algebraMap K _) * (splitVariable a G).map
            (S.localize β : MvPolynomial (Var β) K →+* Jet K (S.exponent β)))) := by
  have hser := S.isRationalSeries_localize hafter hsrc hord
  refine ⟨_, S.localize β (wordZeroMode Sigma.fst S.degree S.zeroMode a.1 after), ?_,
    map_removeVariable_eq_topCoeff (ψ := S.series) (ψ' := S.zeroMode) Sigma.fst
      S.degree (S.localize β) a.1 after a hser ?_ P G⟩
  · have h := divX_mul_X_add (S.topPart a (after.toFinset.filter fun b => b.1 = a.1) -
      C (S.localize β (wordZeroMode Sigma.fst S.degree S.zeroMode a.1 after)) *
        (S.localPart β a.1 * S.awayPart a (after.toFinset.filter fun b => b.1 = a.1)))
    rwa [coeff_sub, coeff_C_mul, ← hser.zero, sub_self, map_zero, add_zero] at h
  · rw [(S.monic_localPart _).natDegree_mul (S.monic_awayPart _ _), S.natDegree_localPart]
    exact (Nat.add_pos_left (Nat.add_pos_left (S.poleOrder_pos _) _) _).ne'

/-- **A removal is one coefficient** at the point, in the coordinate there. -/
theorem exists_localize_removeVariable [Nontrivial (Jet K (S.exponent β))]
    (hafter : after.Nodup) (hsrc : ∀ v ∈ S.incoming β a.1, v ∈ after)
    (hord : ∀ b ∈ after, a.1 ∈ S.targets ∨ b.1 ∉ S.targets) {eP : K[X]}
    (hP : S.den a.1 * (X - C (S.ratio * S.point a.1)) ^ S.bound β ∣ eP)
    (hP1 : (X - C (S.point a.1)) ^ S.bound β ∣ eP - 1) (P : K[X]) (G : MvPolynomial (Var β) K) :
    ∃ e H : (Jet K (S.exponent β))[X], ∃ z : Jet K (S.exponent β),
      S.localPart β a.1 ∣ S.awayPart a (after.toFinset.filter fun b => b.1 = a.1) * e - 1 ∧
      H * X = S.topPart a (after.toFinset.filter fun b => b.1 = a.1) - C z * (S.localPart β a.1 *
        S.awayPart a (after.toFinset.filter fun b => b.1 = a.1)) ∧
      S.localize β (removeVariable Sigma.fst S.degree S.series S.zeroMode a.1 after a (eP * P)
          G) =
        algebraMap K _ (S.removalScalar β a.1) *
          ((e * (H * (P.map (algebraMap K _) * (splitVariable a G).map
              (S.localize β : MvPolynomial (Var β) K →+* Jet K (S.exponent β))))).comp
            (C (algebraMap K _ (S.point a.1)) * (1 + X)) * S.localSums β a.1).coeff
              (S.exponent β a - 1) := by
  obtain ⟨e, he⟩ := S.awayPart_dvd (a := a)
    (s := after.toFinset.filter fun b => b.1 = a.1) (fun b hb => (Finset.mem_filter.1 hb).2) hP
  have he1 : S.localPart β a.1 ∣ eP.map (algebraMap K (Jet K (S.exponent β))) - 1 := by
    have h := Polynomial.map_dvd (algebraMap K (Jet K (S.exponent β))) hP1
    rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, Polynomial.map_sub,
      Polynomial.map_one] at h
    exact (S.localPart_dvd a.1).trans h
  obtain ⟨H, z, hH, hval⟩ := S.exists_mul_X_eq hafter hsrc hord (eP * P) G
  refine ⟨e, H, z, he ▸ he1, hH, ?_⟩
  rw [hval, Polynomial.map_mul, mul_assoc (eP.map _), mul_left_comm H,
    topCoeff_mul_idempotent (S.monic_localPart _) (S.monic_awayPart _ _) ?_ ⟨e, he⟩ he1
      (he ▸ he1), topCoeff_localPart]
  rw [S.natDegree_localPart]
  exact (Nat.add_pos_left (S.poleOrder_pos _) _).ne'

omit [Fintype ι] in
/-- The jets are not the zero ring. -/
theorem nontrivial_jet [Finite ι] : Nontrivial (Jet K (S.exponent β)) :=
  nontrivial_of_ne (1 : Jet K (S.exponent β)) 0 fun h => by
    have h1 : IsUnit (jetMk (S.exponent β) (0 : MvPolynomial (Var β) K)) := by
      rw [map_zero, ← h]
      exact isUnit_one
    exact constantCoeff_ne_zero_of_isUnit (S.exponent_pos β) h1 (map_zero _)

/-- **One removal at the points.** -/
theorem jetResidue_localize_removeVariable (hafter : after.Nodup) (ha : a ∉ after)
    (hsrc : ∀ v ∈ S.incoming β a.1, v ∈ after)
    (hord : ∀ b ∈ after, a.1 ∈ S.targets ∨ b.1 ∉ S.targets) {eP : K[X]}
    (hP : S.den a.1 * (X - C (S.ratio * S.point a.1)) ^ S.bound β ∣ eP)
    (hP1 : (X - C (S.point a.1)) ^ S.bound β ∣ eP - 1) (P : K[X]) (G : MvPolynomial (Var β) K)
    {M : Jet K (S.exponent β)} (hM : dropVar _ a M = M) :
    jetResidue (S.exponent_pos β) (M * jetVar _ a ^ (S.exponent β a - 1) *
        S.localize β (removeVariable Sigma.fst S.degree S.series S.zeroMode a.1 after a (eP * P)
          G)) =
      S.removalScalar β a.1 * jetResidue (S.exponent_pos β) (M * (S.poleWeight β a *
        (after.map fun b => if b.1 = a.1 then S.exchange β a b else 1).prod *
          aeval (S.localVar β a) P * S.localize β G)) := by
  have := S.nontrivial_jet (β := β)
  obtain ⟨e, H, z, ⟨d, hd⟩, hH, hval⟩ :=
    S.exists_localize_removeVariable hafter hsrc hord hP hP1 P G
  rw [hval, mul_left_comm (M * _), ← Algebra.smul_def, map_smul, smul_eq_mul,
    jetResidue_coeff (S.exponent_pos β) hM, eval₂_mul, eval₂_comp, eval₂_localSums,
    map_mul (S.evalAt a), map_mul (S.evalAt a), map_mul (S.evalAt a), evalAt_map, evalAt_split]
  congr 3
  set s := after.toFinset.filter fun b => b.1 = a.1 with hs
  have hsne : ∀ b ∈ s, b ≠ a := fun b hb h =>
    ha (h ▸ List.mem_toFinset.1 (Finset.mem_filter.1 hb).1)
  set x := S.localVar β
  set r := algebraMap K (Jet K (S.exponent β)) S.ratio
  -- the two relations at the variable
  have hzero := S.edgeSums_mul_evalAt_localPart (a := a)
  have hinv : S.edgeSums β a * (S.evalAt a (S.awayPart a s) * S.evalAt a e) = S.edgeSums β a := by
    have h := congrArg (fun F => S.edgeSums β a * S.evalAt a F) hd
    simp only [map_sub, map_mul, map_one, mul_sub, mul_one, ← mul_assoc, hzero, zero_mul] at h
    rw [← mul_assoc]
    exact sub_eq_zero.1 h
  have hHX : S.evalAt a H * x a = S.evalAt a (S.topPart a s) -
      S.evalAt a (C z) * (S.evalAt a (S.localPart β a.1) * S.evalAt a (S.awayPart a s)) := by
    have h := congrArg (S.evalAt a) hH
    simp only [map_sub, map_mul] at h
    rwa [show S.evalAt a X = x a by simp [evalAt, x]] at h
  rw [S.evalAt_awayPart hsne] at hinv hHX
  rw [S.evalAt_topPart hsne] at hHX
  have hg : (after.map fun b => if b.1 = a.1 then S.exchange β a b else 1).prod =
      ∏ b ∈ s, S.exchange β a b := by
    refine (List.prod_toFinset (fun b => if b.1 = a.1 then S.exchange β a b else 1)
      hafter).symm.trans ?_
    rw [hs, Finset.prod_filter]
  -- cancel the units
  have hD : IsUnit (x a * aeval (x a) (S.den a.1)) :=
    (S.isUnit_localVar β a).mul (S.isUnit_aeval_localVar β (S.den_eval _))
  have hu : IsUnit (x a * aeval (x a) (S.den a.1) * ∏ b ∈ s, (x a - r * x b)) :=
    hD.mul (IsUnit.prod_iff.2 fun b hb => S.isUnit_localVar_sub β (Finset.mem_filter.1 hb).2)
  have hdinv := Ring.mul_inverse_cancel _ hD
  have hsinv : (∏ b ∈ s, (x a - r * x b)) * ∏ b ∈ s, S.exchange β a b =
      ∏ b ∈ s, S.exchangeTop β a b := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [exchange, mul_left_comm, Ring.mul_inverse_cancel _
      (S.isUnit_localVar_sub β (Finset.mem_filter.1 hb).2), mul_one]
  rw [hg, poleWeight, removalUnit]
  refine hu.mul_left_cancel ?_
  set D₀ := x a * aeval (x a) (S.den a.1)
  set T₀ := algebraMap K _ (S.point a.1 ^ S.zeroOrder a.1) * aeval (x a) (S.num a.1) *
    (∏ v ∈ S.incoming β a.1, (algebraMap K _ (S.degree a.1 v.1) * x a - x v))
  set J := aeval (x a) P * S.localize β G
  set W₀ := jetVar _ a ^ S.zeroOrder a.1 * S.edgeSums β a * J
  linear_combination (S.evalAt a H * x a * J) * hinv + (S.edgeSums β a * J) * hHX -
    (aeval (x a) (S.den a.1) * (∏ b ∈ s, (x a - r * x b)) * S.evalAt a (C z) * J) * hzero -
    (W₀ * T₀ * (∏ b ∈ s, S.exchangeTop β a b)) * hdinv -
    (D₀ * Ring.inverse D₀ * T₀ * W₀) * hsinv

end ResidueData

end QuantumAffine

end
