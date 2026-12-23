/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.SourceMutated
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PrincipalChart
import Canon.Lemmas.FurtherTheorems.HernandezLeclerc.OppositeSeed
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.GrothendieckRing
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SimpleTruncation
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.FurtherTheorems.HernandezLeclerc

/-!
# The cluster algebra as a ring of truncated q-characters

The Laurent polynomials in the variables of the category `C_1` have values in the field of the
cluster algebra: the two variables of the vertex `i` go to `f_i / z_i` and `z_i`, where the `z_i`
and the frozen variables `f_i` form an extended cluster.  This is injective, and the truncated
q-characters of the modules in `C_1` generate a ring that goes onto the cluster algebra.

The truncation is any additive map `t` that keeps the monomials in the variables of `C_1` and
removes the others.

## Main definitions

* `QuantumGroup.QuantumAffine.valueHom C q I₀`: the values of Laurent polynomials.

## Main statements

* `QuantumGroup.QuantumAffine.eq_of_valueHom_eq`: the values determine the Laurent polynomial.
* `QuantumGroup.QuantumAffine.exists_ringHom_truncated`: the isomorphism of the cluster algebra with
  the ring of truncated q-characters.
-/

noncomputable section

open Finset

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine Cluster SkewSymmetrizableSeed FurtherTheorems.HernandezLeclerc

/-- Laurent monomials in algebraically independent elements, with integer coefficients. -/
theorem eq_zero_of_sum_intCast_mul {K κ : Type*} [Field K] [Algebra ℚ K] [Fintype κ] {y : κ → K}
    (hy : AlgebraicIndependent ℚ y) {s : Finset (κ → ℤ)} {g : (κ → ℤ) → ℤ}
    (h : ∑ a ∈ s, (g a : K) * ∏ u, y u ^ a u = 0) {a : κ → ℤ} (ha : a ∈ s) : g a = 0 := by
  have h1 : LinearIndependent ℚ fun a : κ → ℤ => ∏ u, y u ^ a u :=
    GarsideBaxter.DonaldsonThomas.linearIndependent_prod_zpow hy
  have h2 := linearIndependent_iff'.1 h1 s (fun a => (g a : ℚ)) ?_ a ha
  · exact_mod_cast h2
  · rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Algebra.smul_def, map_intCast]

variable {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ} {I₀ : Finset (Fin n)}

variable (C q I₀) in
/-- The ring homomorphism that takes `Y_{i,ξ_i}` to `f_i / z_i`, `Y_{i,ξ_i+2}` to `z_i` and the
other variables to one. -/
def valueHom : QCharacterRing (Fin n) →+* DoubledField n :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom _)
    { toFun := fun e => truncatedValue C q I₀ e.toAdd
      map_one' := truncatedValue_zero
      map_mul' := fun _ _ => truncatedValue_add _ _ } fun _ _ => .all _ _

/-- The value of a multiple of a monomial. -/
theorem valueHom_single (e : Fin n × ℂˣ →₀ ℤ) (c : ℤ) :
    valueHom C q I₀ (.single e c) = c * truncatedValue C q I₀ e :=
  AddMonoidAlgebra.liftNC_single _ _ _ _

/-- The extended cluster of the `z_i` and the `f_i` belongs to a seed of the cluster algebra. -/
theorem labelledReachable_zCluster (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) :
    LabelledReachable (initialSeed C.cartan I₀)
      (partlyMutatedCluster C.cartan I₀ᶜ, partlyMutatedMatrix C.cartan I₀ᶜ I₀ᶜ) := by
  have hI₁ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ᶜ ↔ j ∉ I₀ᶜ) := fun i j h => by
    have := hI₀ i j h
    simp only [mem_compl]
    tauto
  have hneg : -hernandezLeclercMatrix C.cartan I₀ᶜ = hernandezLeclercMatrix C.cartan I₀ := by
    ext u k
    induction u using Fin.addCases <;>
      simp only [hernandezLeclercMatrix, Matrix.neg_apply, Matrix.of_apply, Fin.addCases_left,
        Fin.addCases_right, mem_compl] <;> split_ifs <;> simp_all
  have h := labelledReachable_partlyMutated hI₁ I₀ᶜ subset_rfl
  rwa [hneg] at h

/-- The matrix of the initial seed is skew-symmetric. -/
theorem isSkewSymmetrizable_initialSeed (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) :
    (Matrix.of fun i j => hernandezLeclercMatrix C.cartan I₀ (Fin.castAdd n i)
      (mutableEquiv n j)).IsSkewSymmetrizable :=
  ⟨fun _ => 1, fun _ => Int.one_pos, fun i j => by
    simpa [neg_eq_iff_eq_neg] using
      hernandezLeclercMatrix_skew (I₀ := I₀) (cartan_comm_of_isSymmetric hd) hI₀ i j⟩

/-- The exponents of the `z_i` and the `f_i` in the value of a monomial. -/
def valueExponent (q : ℂˣ) (I₀ : Finset (Fin n)) (e : Fin n × ℂˣ →₀ ℤ) : Fin (n + n) → ℤ :=
  Fin.addCases
    (fun k => e (k, q ^ (bipartiteHeight I₀ k + 2)) - e (k, q ^ bipartiteHeight I₀ k))
    fun k => e (k, q ^ bipartiteHeight I₀ k)

/-- The exponent of `z_k`. -/
theorem valueExponent_castAdd (e : Fin n × ℂˣ →₀ ℤ) (k : Fin n) :
    valueExponent q I₀ e (Fin.castAdd n k) =
      e (k, q ^ (bipartiteHeight I₀ k + 2)) - e (k, q ^ bipartiteHeight I₀ k) :=
  Fin.addCases_left k

/-- The exponent of `f_k`. -/
theorem valueExponent_natAdd (e : Fin n × ℂˣ →₀ ℤ) (k : Fin n) :
    valueExponent q I₀ e (Fin.natAdd n k) = e (k, q ^ bipartiteHeight I₀ k) :=
  Fin.addCases_right k

/-- The exchangeable members of the cluster of the `z_i`. -/
theorem partlyMutatedCluster_compl (k : Fin n) :
    partlyMutatedCluster C.cartan I₀ᶜ (Fin.castAdd n k) = upperValue C.cartan I₀ k := by
  rw [partlyMutatedCluster_castAdd, upperValue]
  by_cases hk : k ∈ I₀ <;> simp [hk]

/-- The value of a monomial is a monomial in the `z_i` and the `f_i`. -/
theorem truncatedValue_eq_prod (e : Fin n × ℂˣ →₀ ℤ) :
    truncatedValue C q I₀ e =
      ∏ u, partlyMutatedCluster C.cartan I₀ᶜ u ^ valueExponent q I₀ e u := by
  rw [Fin.prod_univ_add, ← prod_mul_distrib, truncatedValue]
  refine prod_congr rfl fun k _ => ?_
  rw [partlyMutatedCluster_compl, partlyMutatedCluster_natAdd, valueExponent_castAdd,
    valueExponent_natAdd, eq_div_of_mul_eq (upperValue_ne_zero _ _ _)
      (lowerValue_mul_upperValue C.cartan I₀ k), div_zpow, zpow_sub₀ (upperValue_ne_zero _ _ _)]
  ring

/-- A monomial in the variables of `C_1` is determined by its exponents. -/
theorem valueExponent_injOn : Set.InjOn (valueExponent q I₀)
    {e | ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1} := by
  intro e he e' he' h
  have hlow : ∀ k, e (k, q ^ bipartiteHeight I₀ k) = e' (k, q ^ bipartiteHeight I₀ k) := fun k => by
    simpa only [valueExponent_natAdd] using congrFun h (Fin.natAdd n k)
  have hup : ∀ k, e (k, q ^ (bipartiteHeight I₀ k + 2)) =
      e' (k, q ^ (bipartiteHeight I₀ k + 2)) := fun k => by
    have := congrFun h (Fin.castAdd n k)
    rwa [valueExponent_castAdd, valueExponent_castAdd, hlow, sub_left_inj] at this
  ext x
  by_cases hx : x ∈ categoryVariables q (bipartiteHeight I₀) 1
  · obtain ⟨k, hk, hx⟩ := hx
    rw [show x = (x.1, q ^ (2 * (k : ℤ) + bipartiteHeight I₀ x.1)) from Prod.ext rfl hx]
    interval_cases k
    · simpa using hlow x.1
    · simpa [add_comm] using hup x.1
  · rw [Finsupp.notMem_support_iff.1 fun h => hx (he h),
      Finsupp.notMem_support_iff.1 fun h => hx (he' h)]

/-- **Independence of the variables.** A Laurent polynomial in the variables of `C_1` is determined
by its value. -/
theorem valueHom_injOn (hd : C.IsSymmetric) (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    {P : QCharacterRing (Fin n)}
    (hP : ∀ e, P.coeff e ≠ 0 → ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1)
    (h : valueHom C q I₀ P = 0) : P = 0 := by
  classical
  have hB := labelledReachable_zCluster (C := C) hI₀
  set S : Set (Fin n × ℂˣ →₀ ℤ) := {e | ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1}
  have hinj : Set.InjOn (valueExponent q I₀) S := valueExponent_injOn
  have hS : (↑P.coeff.support : Set _) ⊆ S := fun e he => hP e (Finsupp.mem_support_iff.1 he)
  have hinv : ∀ e ∈ S, Function.invFunOn (valueExponent q I₀) S (valueExponent q I₀ e) = e :=
    fun e he => hinj.leftInvOn_invFunOn he
  refine AddMonoidAlgebra.ext (Finsupp.ext fun e => by_contra fun he => he ?_)
  have h0 := eq_zero_of_sum_intCast_mul
    (isTranscendenceBasis_of_labelledReachable (isSkewSymmetrizable_initialSeed hd hI₀) hB).1.1
    (s := P.coeff.support.image (valueExponent q I₀))
    (g := fun a => P.coeff (Function.invFunOn (valueExponent q I₀) S a)) ?_
    (mem_image_of_mem _ (Finsupp.mem_support_iff.2 he))
  · rwa [hinv e (hP e he)] at h0
  · rw [sum_image (hinj.mono hS), ← h]
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single P, Finsupp.sum, map_sum]
    refine sum_congr rfl fun e he => ?_
    rw [valueHom_single, truncatedValue_eq_prod, hinv e (hS he)]

/-- The constant one is a Laurent polynomial in the variables of `C_1`. -/
theorem support_subset_of_coeff_one {e : Fin n × ℂˣ →₀ ℤ}
    (he : (1 : QCharacterRing (Fin n)).coeff e ≠ 0) :
    ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1 := by
  obtain rfl : e = 0 := by
    by_contra h
    exact he (Finsupp.single_eq_of_ne h)
  simp

/-- The variables of `C_1` are such Laurent polynomials. -/
theorem support_subset_of_coeff_single {x : Fin n × ℂˣ}
    (hx : x ∈ categoryVariables q (bipartiteHeight I₀) 1) {e : Fin n × ℂˣ →₀ ℤ}
    (he : (AddMonoidAlgebra.single (.single x 1) 1 : QCharacterRing (Fin n)).coeff e ≠ 0) :
    ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1 := by
  obtain rfl : e = .single x 1 := by
    by_contra h
    exact he (Finsupp.single_eq_of_ne h)
  intro y hy
  obtain rfl : y = x := by simpa using Finsupp.support_single_subset hy
  exact hx

/-- Products of such Laurent polynomials. -/
theorem support_subset_of_coeff_mul {P Q : QCharacterRing (Fin n)}
    (hP : ∀ e, P.coeff e ≠ 0 → ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1)
    (hQ : ∀ e, Q.coeff e ≠ 0 → ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1)
    {e : Fin n × ℂˣ →₀ ℤ} (he : (P * Q).coeff e ≠ 0) :
    ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1 := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1
    (AddMonoidAlgebra.support_coeff_mul_subset P Q (Finsupp.mem_support_iff.2 he))
  intro x hx
  rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
  · exact hP a (Finsupp.mem_support_iff.1 ha) h
  · exact hQ b (Finsupp.mem_support_iff.1 hb) h

/-- Sums of such Laurent polynomials. -/
theorem support_subset_of_coeff_add {P Q : QCharacterRing (Fin n)}
    (hP : ∀ e, P.coeff e ≠ 0 → ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1)
    (hQ : ∀ e, Q.coeff e ≠ 0 → ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1)
    {e : Fin n × ℂˣ →₀ ℤ} (he : (P + Q).coeff e ≠ 0) :
    ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1 := by
  by_cases h : P.coeff e = 0
  · exact hQ e fun h' => he (by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, h', add_zero])
  · exact hP e h

/-- Negatives of such Laurent polynomials. -/
theorem support_subset_of_coeff_neg {P : QCharacterRing (Fin n)}
    (hP : ∀ e, P.coeff e ≠ 0 → ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1)
    {e : Fin n × ℂˣ →₀ ℤ} (he : (-P).coeff e ≠ 0) :
    ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1 :=
  hP e fun h => he (by rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, h, neg_zero])

/-- **Independence.** Laurent polynomials in the variables of `C_1` with equal values are equal. -/
theorem eq_of_valueHom_eq (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) {P Q : QCharacterRing (Fin n)}
    (hP : ∀ e, P.coeff e ≠ 0 → ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1)
    (hQ : ∀ e, Q.coeff e ≠ 0 → ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1)
    (h : valueHom C q I₀ P = valueHom C q I₀ Q) : P = Q := by
  refine sub_eq_zero.1 (valueHom_injOn hd hI₀ (fun e he => ?_) (by rw [map_sub, h, sub_self]))
  rw [sub_eq_add_neg] at he
  exact support_subset_of_coeff_add hP (fun _ => support_subset_of_coeff_neg hQ) he

/-- The lower variable of a vertex is a variable of `C_1`. -/
theorem lower_mem_categoryVariables (i : Fin n) :
    (i, q ^ bipartiteHeight I₀ i) ∈ categoryVariables q (bipartiteHeight I₀) 1 :=
  ⟨0, zero_le_one, by simp⟩

/-- The upper variable of a vertex is a variable of `C_1`. -/
theorem upper_mem_categoryVariables (i : Fin n) :
    (i, q ^ (bipartiteHeight I₀ i + 2)) ∈ categoryVariables q (bipartiteHeight I₀) 1 :=
  ⟨1, le_rfl, by simp [add_comm]⟩

/-- The extended cluster of the `z_i` and the `f_i` lies in the cluster algebra. -/
theorem partlyMutatedCluster_mem (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (u : Fin (n + n)) :
    partlyMutatedCluster C.cartan I₀ᶜ u ∈ clusterSubring (initialSeed C.cartan I₀) :=
  Subring.subset_closure ⟨_, labelledReachable_zCluster hI₀, u, rfl⟩

section Truncation

variable {t : QCharacterRing (Fin n) →+ QCharacterRing (Fin n)}
  (h1 : ∀ e c, ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1 →
    t (.single e c) = .single e c)
  (h0 : ∀ e c, ¬ ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1 → t (.single e c) = 0)

include h1 h0

/-- The monomials of a truncated Laurent polynomial. -/
theorem support_subset_of_coeff_truncated (P : QCharacterRing (Fin n)) :
    ∀ e, (t P).coeff e ≠ 0 → ↑e.support ⊆ categoryVariables q (bipartiteHeight I₀) 1 := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => exact fun e he => absurd (by rw [map_zero]; rfl) he
  | add P Q hP hQ =>
    intro e he
    rw [map_add] at he
    exact support_subset_of_coeff_add hP hQ he
  | single m c =>
    intro e he
    by_cases hm : ↑m.support ⊆ categoryVariables q (bipartiteHeight I₀) 1
    · obtain rfl : e = m := by
        by_contra h
        rw [h1 m c hm] at he
        exact he (Finsupp.single_eq_of_ne h)
      exact hm
    · exact absurd (by rw [h0 m c hm]; rfl) he

/-- The value of a truncated Laurent polynomial. -/
theorem valueHom_truncated (P : QCharacterRing (Fin n)) :
    valueHom C q I₀ (t P) = truncation C q I₀ P := by
  classical
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single e c =>
    rw [truncation_single]
    by_cases he : ∀ x, e x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1
    · rw [h1 e c fun x hx => he x (Finsupp.mem_support_iff.1 hx), valueHom_single, if_pos he,
        zsmul_eq_mul]
    · rw [h0 e c fun h => he fun x hx => h (Finsupp.mem_support_iff.2 hx), map_zero, if_neg he]
      exact (zsmul_zero c).symm

/-- A section of the truncation gives a ring homomorphism. -/
theorem exists_ringHom_of_truncation (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) {R : Subring (DoubledField n)}
    (θ : R →+ QCharacterRing (Fin n)) (hθ : ∀ a, truncation C q I₀ (θ a) = a) :
    ∃ φ : R →+* QCharacterRing (Fin n),
      (∀ a, φ a = t (θ a)) ∧ ∀ a, valueHom C q I₀ (φ a) = a := by
  have hval : ∀ a, valueHom C q I₀ (t (θ a)) = a := fun a =>
    (valueHom_truncated h1 h0 _).trans (hθ a)
  have hsupp := support_subset_of_coeff_truncated h1 h0
  exact ⟨{ t.comp θ with
    map_one' := eq_of_valueHom_eq hd hI₀ (hsupp _) (fun _ => support_subset_of_coeff_one)
      ((hval 1).trans (map_one _).symm)
    map_mul' := fun a b => eq_of_valueHom_eq hd hI₀ (hsupp _)
      (fun _ => support_subset_of_coeff_mul (hsupp _) (hsupp _))
      ((hval _).trans ((congrArg₂ _ (hval a) (hval b)).symm.trans (map_mul _ _ _).symm)) },
    fun _ => rfl, hval⟩

/-- **Existence.** There is an isomorphism of the cluster algebra onto the Grothendieck ring of
`C_1`, with fundamental modules at the initial variables and at the variables exchanged for them.
Followed by the truncated q-character it is an isomorphism onto the ring that these characters
generate, and inverse to the evaluation. -/
theorem exists_ringHom_truncated (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (hd : C.IsSymmetric) (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hq : ¬ IsOfFinOrder q) :
    ∃ (Φ : clusterSubring (initialSeed C.cartan I₀) →+ RepGroup C q)
      (φ : clusterSubring (initialSeed C.cartan I₀) →+* QCharacterRing (Fin n)),
      IsClassRingIso C q (IsInCategoryC C q (bipartiteHeight I₀) 1) Φ ∧
      (∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ (2 - bipartiteHeight I₀ i)) ∧
          ∃ a : clusterSubring (initialSeed C.cartan I₀),
            (a : DoubledField n) = indeterminates (Fin.castAdd n i) ∧ Φ a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 1 (q ^ (3 * bipartiteHeight I₀ i)) ∧
          ∃ a : clusterSubring (initialSeed C.cartan I₀),
            (a : DoubledField n) = neighbourVariable C.cartan i ∧ Φ a = RepGroup.of C q V) ∧
      φ.range = Subring.closure {χ | ∃ V : TypeOneModule C q,
        IsInCategoryC C q (bipartiteHeight I₀) 1 V ∧ χ = t (qCharacter C q V)} ∧
      (∀ a, valueHom C q I₀ (φ a) = a) ∧
      ∀ (a) (V : TypeOneModule C q), Φ a = RepGroup.of C q V → φ a = t (qCharacter C q V) := by
  obtain ⟨χ, hχ, -⟩ := exists_addMonoidHom_qCharacter (C := C) hq
  obtain ⟨Φ, hiso, hval, hΦ⟩ :
      ∃ Φ : clusterSubring (initialSeed C.cartan I₀) →+ RepGroup C q,
      IsClassRingIso C q (IsInCategoryC C q (bipartiteHeight I₀) 1) Φ ∧
      (∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ (2 - bipartiteHeight I₀ i)) ∧
          ∃ a : clusterSubring (initialSeed C.cartan I₀),
            (a : DoubledField n) = indeterminates (Fin.castAdd n i) ∧ Φ a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 1 (q ^ (3 * bipartiteHeight I₀ i)) ∧
          ∃ a : clusterSubring (initialSeed C.cartan I₀),
            (a : DoubledField n) = neighbourVariable C.cartan i ∧ Φ a = RepGroup.of C q V) ∧
      ∀ a, truncation C q I₀ (χ (Φ a)) = a := by
    have hring : clusterSubring (initialSeed C.cartan I₀) =
        clusterSubring ((indeterminates (n := n)), -hernandezLeclercMatrix C.cartan I₀) :=
      (clusterSubring_neg _ _).symm
    rw [hring]
    obtain ⟨-, -, Ψ, hΨ, hval⟩ :=
      exists_classRingIso_neighbours_of_exists_isTensorProduct hfin hsimple hd hI₀ hq
        fun V W => exists_isTensorProduct hfin hsimple hq V W
    exact ⟨Ψ, hΨ, fun i => ⟨(hval i).1, (hval i).2.2⟩,
      truncation_comp_eq_coe hfin hsimple hd hI₀ hq hΨ (fun i => ⟨(hval i).1, (hval i).2.1⟩) hχ⟩
  obtain ⟨φ, hφ, hv⟩ := exists_ringHom_of_truncation h1 h0 hd hI₀ (χ.comp Φ) hΦ
  refine ⟨Φ, φ, hiso, hval, le_antisymm ?_ ?_, hv, fun a V ha => ?_⟩
  · rintro _ ⟨a, rfl⟩
    induction mem_closure_preimage_classes hiso.1 hiso.2.1 a using
      AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨V, hV, ha⟩ := ha
      refine Subring.subset_closure ⟨V, hV, ?_⟩
      rw [← hχ, ← ha]
      exact hφ a
    | zero => simp only [map_zero, zero_mem]
    | add a b _ _ ha hb => simpa only [map_add] using add_mem ha hb
    | neg a _ ha => simpa only [map_neg] using neg_mem ha
  · refine Subring.closure_le.2 ?_
    rintro _ ⟨V, hV, rfl⟩
    obtain ⟨a, ha⟩ : RepGroup.of C q V ∈ Φ.range :=
      hiso.2.1.ge (AddSubgroup.subset_closure ⟨V, hV, rfl⟩)
    refine ⟨a, (hφ a).trans ?_⟩
    rw [← hχ, ← ha]
    rfl
  · rw [hφ, AddMonoidHom.comp_apply, ha, hχ]

end Truncation

end QuantumGroup.QuantumAffine
