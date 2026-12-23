import Canon.Lemmas.Cluster.Bipartite.SourceMutated
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Categorification
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SimpleTruncation
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalTensorOrder

/-!
# `C_1` of quantum affine `sl(2)` as a monoidal categorification

For `sl(2)` the seed of Hernandez and Leclerc has one exchangeable variable `x`, one frozen `f`
and one more cluster variable `x' = (f + 1) / x`.  The truncated class of the simple module whose
top monomial is `Y_{1}^A Y_{q^2}^B` is `x ^ (B - A) f ^ A` for `A ≤ B` and
`x' ^ (A - B) f ^ B` otherwise, so the simple classes are the cluster monomials.

## Main statements

* `QuantumGroup.QuantumAffine.exists_isMonoidalCategorification_slTwo`.
-/

noncomputable section

open Finset

namespace QuantumGroup.QuantumAffine

open Cluster SkewSymmetrizableSeed _root_.QuantumAffine

/-- The seed of Hernandez and Leclerc for `sl(2)`. -/
def slTwoSeed : (Fin (1 + 1) → DoubledField 1) × Matrix (Fin (1 + 1)) (mutableLabels 1) ℤ :=
  ((indeterminates (n := 1)), -hernandezLeclercMatrix CartanDatum.slTwo.cartan
    (univ : Finset (Fin 1)))

/-- The exchangeable label of `sl(2)`. -/
def slTwoLabel : mutableLabels 1 := mutableEquiv 1 0

/-- There is one exchangeable label. -/
theorem eq_slTwoLabel (k : mutableLabels 1) : k = slTwoLabel := by
  obtain ⟨i, rfl⟩ := (mutableEquiv 1).surjective k
  rw [Subsingleton.elim i 0]
  rfl

/-- The column of the seed: no loop, and `1` at the frozen label. -/
theorem slTwoSeed_snd (u : Fin (1 + 1)) :
    slTwoSeed.2 u slTwoLabel = if u = Fin.natAdd 1 0 then 1 else 0 := by
  induction u using Fin.addCases with
  | left i =>
    rw [Subsingleton.elim i 0, if_neg fun h => natAdd_ne_castAdd 0 0 h.symm]
    simp only [slTwoSeed, slTwoLabel, Matrix.neg_apply, hernandezLeclercMatrix, Matrix.of_apply,
      Fin.addCases_left, mutableVertex_mutableEquiv, CartanDatum.slTwo.cartan_diag]
    norm_num
  | right i =>
    rw [Subsingleton.elim i 0]
    simp only [slTwoSeed, slTwoLabel, Matrix.neg_apply, hernandezLeclercMatrix, Matrix.of_apply,
      Fin.addCases_right, mutableVertex_mutableEquiv, mem_univ, if_true]
    norm_num

/-- The new variable `(f + 1) / x`. -/
def slTwoExchanged : DoubledField 1 :=
  (indeterminates (Fin.natAdd 1 0) + 1) / indeterminates (Fin.castAdd 1 0)

/-- The exchange at the one label. -/
theorem mutationAt_slTwoSeed :
    (mutationAt slTwoLabel slTwoSeed.1 slTwoSeed.2).1 =
      Function.update (indeterminates (n := 1)) (Fin.castAdd 1 0) slTwoExchanged := by
  have h1 : ∏ u, indeterminates (n := 1) u ^ (slTwoSeed.2 u slTwoLabel).toNat =
      indeterminates (Fin.natAdd 1 0) := by
    rw [prod_eq_single (Fin.natAdd 1 (0 : Fin 1)) (fun u _ hu => by
      rw [slTwoSeed_snd, if_neg hu]; simp) (by simp), slTwoSeed_snd, if_pos rfl]
    simp
  have h2 : ∏ u, indeterminates (n := 1) u ^ (-slTwoSeed.2 u slTwoLabel).toNat = 1 :=
    prod_eq_one fun u _ => by rw [slTwoSeed_snd]; split_ifs <;> simp
  simp only [mutationAt, slTwoExchanged, ← h1, ← h2]
  rfl

/-- The two extended clusters are the only ones reached. -/
theorem fst_eq_of_labelledReachable_slTwoSeed
    {T : (Fin (1 + 1) → DoubledField 1) × Matrix (Fin (1 + 1)) (mutableLabels 1) ℤ}
    (h : LabelledReachable slTwoSeed T) :
    T.1 = indeterminates (n := 1) ∨
      T.1 = Function.update (indeterminates (n := 1)) (Fin.castAdd 1 0) slTwoExchanged := by
  suffices T = slTwoSeed ∨ T = mutationAt slTwoLabel slTwoSeed.1 slTwoSeed.2 by
    rcases this with rfl | rfl
    · exact .inl rfl
    · exact .inr mutationAt_slTwoSeed
  induction h with
  | refl => exact .inl rfl
  | tail _ hs ih =>
    obtain ⟨k, rfl⟩ := hs
    rw [eq_slTwoLabel k]
    rcases ih with rfl | rfl
    · exact .inr rfl
    · refine .inl (mutationAt_mutationAt_eq ?_ ?_)
      · rw [slTwoSeed_snd, if_neg fun h => natAdd_ne_castAdd (0 : Fin 1) 0
          (h.symm.trans (coe_mutableEquiv 0))]
      · rw [mutationAt_slTwoSeed]
        rw [show (slTwoLabel : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl]
        rw [Function.update_self, slTwoExchanged]
        refine div_ne_zero ?_ (indeterminates_ne_zero _)
        intro h0
        have h1 : (MvPolynomial.X (Fin.natAdd 1 (0 : Fin 1)) + 1 :
            MvPolynomial (Fin (1 + 1)) ℚ) = 0 := by
          refine (map_eq_zero_iff _ (IsFractionRing.injective _ (DoubledField 1))).1 ?_
          rw [map_add, map_one]
          exact h0
        simpa using congrArg MvPolynomial.constantCoeff h1

/-- The cluster monomials are `x ^ a f ^ c` and `x' ^ a f ^ c`. -/
theorem mem_clusterMonomials_slTwoSeed {z : DoubledField 1} :
    z ∈ clusterMonomials slTwoSeed ↔ ∃ a c : ℕ,
      z = indeterminates (Fin.castAdd 1 0) ^ a * indeterminates (Fin.natAdd 1 0) ^ c ∨
      z = slTwoExchanged ^ a * indeterminates (Fin.natAdd 1 0) ^ c := by
  constructor
  · rintro ⟨T, hT, e, rfl⟩
    refine ⟨e (Fin.castAdd 1 0), e (Fin.natAdd 1 0), ?_⟩
    rcases fst_eq_of_labelledReachable_slTwoSeed hT with h | h <;>
      rw [h, Fin.prod_univ_add, Fin.prod_univ_one, Fin.prod_univ_one]
    · exact .inl rfl
    · right
      rw [Function.update_self, Function.update_of_ne (natAdd_ne_castAdd _ _)]
  · rintro ⟨a, c, rfl | rfl⟩
    · exact ⟨slTwoSeed, .refl, Fin.addCases (fun _ => a) (fun _ => c),
        by simp only [Fin.prod_univ_add, Fin.prod_univ_one, Fin.addCases_left, Fin.addCases_right]
           rfl⟩
    · refine ⟨_, Relation.ReflTransGen.single ⟨slTwoLabel, rfl⟩,
        Fin.addCases (fun _ => a) (fun _ => c), ?_⟩
      simp only [Fin.prod_univ_add, Fin.prod_univ_one, Fin.addCases_left, Fin.addCases_right,
        mutationAt_slTwoSeed]
      rw [Function.update_self, Function.update_of_ne (natAdd_ne_castAdd _ _)]

/-- For `γ > 0` the expansion numbers of a single vertex are those of `(1 + X) ^ γ`, so the
expansion is `x' ^ γ f ^ (-γ)`. -/
theorem blockExpansion_slTwoSeed {a : mutableLabels 1 → mutableLabels 1 → ℕ}
    {g : (mutableLabels 1 → ℤ) → (mutableLabels 1 → ℕ) → ℕ} (hg : IsExpansionRule a g)
    (ha : a slTwoLabel slTwoLabel = 0) {γ : mutableLabels 1 → ℤ} (hγ : 0 < γ slTwoLabel) :
    blockExpansion g univ γ (bipartiteSign (univ : Finset (Fin 1))) slTwoSeed =
      slTwoExchanged ^ (γ slTwoLabel).toNat *
        indeterminates (Fin.natAdd 1 0) ^ (-γ slTwoLabel) := by
  classical
  have hall : ∀ k, k = slTwoLabel := eq_slTwoLabel
  have huniv : (univ : Finset (mutableLabels 1)) = {slTwoLabel} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun k _ => hall k⟩
  have h := hg.move univ ∅ γ (fun k => -γ k) (disjoint_bot_right)
    (fun k _ l _ => by rw [hall k, hall l]; exact ha) (by simp)
    (fun k _ => by rw [hall k]; exact hγ) (fun j _ => by simp) (by simp) 0
    (zero_mem_expansionBox _ _)
  have hbox : expansionBox univ (fun k : mutableLabels 1 => -γ k) = {0} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨zero_mem_expansionBox _ _, fun β hβ => ?_⟩
    funext k
    have := mem_expansionBox.1 hβ k
    rw [hall k] at this ⊢
    simp [Int.toNat_of_nonpos (show -γ slTwoLabel ≤ 0 by omega)] at this
    simpa using this
  have hg0 : g (fun k => -γ k) ((fun k => if k ∈ (∅ : Finset (mutableLabels 1)) then
      (γ k).toNat - (0 : mutableLabels 1 → ℕ) k else 0) + 0) = 1 := by
    convert hg.zero (fun k => -γ k) using 2
    funext k
    simp
  simp only [Finset.sum_empty, pow_zero, prod_const_one, one_mul, hbox, Finset.sum_singleton,
    hg0, zero_add] at h
  simp only [Nat.cast_one, Pi.zero_apply, pow_zero, prod_const_one, mul_one] at h
  let u := bipartiteVar (bipartiteSign (univ : Finset (Fin 1))) slTwoSeed
  have he := congrArg (MvPolynomial.eval₂Hom (Nat.castRingHom (DoubledField 1)) u) h
  simp only [map_sum, map_mul, map_prod, map_pow, map_add, map_one, map_natCast,
    MvPolynomial.eval₂Hom_X'] at he
  rw [blockExpansion, he, huniv, prod_singleton, prod_singleton]
  have hu : u slTwoLabel = (indeterminates (Fin.natAdd 1 0))⁻¹ := by
    simp only [u, bipartiteVar]
    rw [prod_eq_single (Fin.natAdd 1 (0 : Fin 1)) (fun l _ hl => by
      rw [slTwoSeed_snd, if_neg hl, mul_zero, zpow_zero]) (by simp), slTwoSeed_snd, if_pos rfl]
    rw [bipartiteSign, if_pos (mem_univ _), mul_one, zpow_neg_one]
    rfl
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le hγ.le
  have hf := indeterminates_ne_zero (n := 1) (Fin.natAdd 1 0)
  rw [hu, ht, Int.toNat_natCast, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, slTwoExchanged]
  change (indeterminates (Fin.castAdd 1 0) ^ t)⁻¹ * _ = _
  rw [← inv_pow, ← inv_pow, ← mul_pow, ← mul_pow]
  congr 1
  field_simp

/-- **`C_1` of quantum affine `sl(2)` is a monoidal categorification**: the exchangeable initial
variable goes to a fundamental module, the frozen one to a Kirillov–Reshetikhin module and the
exchanged one to the other fundamental module. -/
theorem exists_isMonoidalCategorification_slTwo {q : ℂˣ} (hq : ¬ IsOfFinOrder q) :
    ∃ Φ : clusterSubring slTwoSeed →+ RepGroup CartanDatum.slTwo q,
      IsMonoidalCategorification CartanDatum.slTwo q
          (IsInCategoryC CartanDatum.slTwo q (bipartiteHeight (univ : Finset (Fin 1))) 1)
          slTwoSeed Φ ∧
      ∃ V W V' : TypeOneModule CartanDatum.slTwo q,
        IsKirillovReshetikhin CartanDatum.slTwo q V 0 1 (q ^ (2 : ℤ)) ∧
        IsKirillovReshetikhin CartanDatum.slTwo q W 0 2 1 ∧
        IsKirillovReshetikhin CartanDatum.slTwo q V' 0 1 1 ∧
        ∃ a b c : clusterSubring slTwoSeed,
          (a : DoubledField 1) = indeterminates (Fin.castAdd 1 0) ∧
          (b : DoubledField 1) = indeterminates (Fin.natAdd 1 0) ∧
          (c : DoubledField 1) = slTwoExchanged ∧
          Φ a = RepGroup.of _ q V ∧ Φ b = RepGroup.of _ q W ∧ Φ c = RepGroup.of _ q V' := by
  classical
  set C := CartanDatum.slTwo
  set I₀ := (univ : Finset (Fin 1))
  have hfin : C.IsFiniteType := EvalTensor.slTwo_isFiniteType
  have hsimple : C.IsIndecomposable := EvalTensor.slTwo_isIndecomposable
  have hd : C.IsSymmetric := fun _ => rfl
  have hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀) := fun i j h =>
    absurd h (by rw [Subsingleton.elim j i, C.cartan_diag]; norm_num)
  have hn : neighbourVertices C.cartan (0 : Fin 1) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun j _ => by
      rw [Subsingleton.elim j 0, C.cartan_diag]
      norm_num
  obtain ⟨-, -, Φ, hΦ, hval⟩ := exists_classRingIso_neighbours_of_exists_isTensorProduct
    hfin hsimple hd hI₀ hq fun V W => exists_isTensorProduct hfin hsimple hq V W
  obtain ⟨⟨V, hV, a, ha, hΦa⟩, ⟨W, hW, b, hb, hΦb⟩, ⟨V', hV', c, hc, hΦc⟩⟩ := hval 0
  refine ⟨Φ, ?_, V, W, V', by simpa [bipartiteHeight, I₀] using hV,
    by simpa [bipartiteHeight, I₀] using hW, by simpa [bipartiteHeight, I₀] using hV', a, b, c,
    ha, hb, ?_, hΦa, hΦb, hΦc⟩
  swap
  · rw [hc, neighbourVariable, hn, prod_empty, slTwoExchanged]
  have hB : (Matrix.of fun i j => (-hernandezLeclercMatrix C.cartan I₀) (Fin.castAdd 1 i)
      (mutableEquiv 1 j)).IsSkewSymmetrizable :=
    ⟨fun _ => 1, fun _ => Int.one_pos, fun i j => by
      simpa using hernandezLeclercMatrix_skew (cartan_comm_of_isSymmetric hd) hI₀ i j⟩
  refine (isMonoidalCategorification_of_image_clusterMonomials hfin hq hB hΦ ?_).1
  obtain ⟨φ, hφ, -⟩ := exists_injective_addMonoidHom_qCharacter C q hfin hq
  have hid := truncation_comp_eq_coe hfin hsimple hd hI₀ hq hΦ
    (fun i => ⟨(hval i).1, (hval i).2.1⟩) hφ
  have hmono : ∀ {U : TypeOneModule C q} {z : clusterSubring slTwoSeed},
      Φ z = RepGroup.of C q U →
        (z : DoubledField 1) = truncation C q I₀ (qCharacter C q U) :=
    fun {U z} h => by
      have h1 : truncation C q I₀ (φ (Φ z)) = (z : DoubledField 1) := hid z
      rw [← h1]
      exact congrArg (truncation C q I₀) ((congrArg φ h).trans (hφ U))
  have hg := isExpansionRule_bipartiteRank (C := C) (I₀ := I₀) hd hI₀
  have ha0 : bipartiteAdjacency C.cartan slTwoLabel slTwoLabel = 0 := by
    simp [bipartiteAdjacency, C.cartan_diag]
  have hne : (q : ℂˣ) ^ (2 : ℤ) ≠ 1 := fun h =>
    hq (isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by exact_mod_cast h⟩)
  -- the truncation of the simple module with top monomial `Y_1 ^ A Y_{q^2} ^ B`
  have hsimpleValue : ∀ (U : TypeOneModule C q) (_ : IsSimpleModule (QuantumAffine C q) U)
      (m : Fin 1 × ℂˣ →₀ ℤ) (_ : HasTopMonomial C q (qCharacter C q U) m)
      (_ : ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1) (A B : ℕ)
      (_ : m (0, q ^ (0 : ℤ)) = A) (_ : m (0, q ^ (2 : ℤ)) = B),
      truncation C q I₀ (qCharacter C q U) = if A ≤ B
        then indeterminates (Fin.castAdd 1 0) ^ (B - A) * indeterminates (Fin.natAdd 1 0) ^ A
        else slTwoExchanged ^ (A - B) * indeterminates (Fin.natAdd 1 0) ^ B := by
    intro U hU m hm hsupp A B hA hB
    rw [truncation_qCharacter_simple hfin hd hI₀ hq U hm hsupp (fun _ => A) (fun _ => B)
      (fun k => by rw [Subsingleton.elim k 0]; simpa [bipartiteHeight, I₀] using hA)
      (fun k => by rw [Subsingleton.elim k 0]; simpa [bipartiteHeight, I₀] using hB)]
    simp only [Fin.prod_univ_one, I₀, mem_univ, if_true]
    split_ifs with hAB
    · rw [blockExpansion_of_nonpos hg (fun k => by omega), prod_eq_single slTwoLabel
        (fun k _ hk => absurd (eq_slTwoLabel k) hk) (by simp)]
      change _ * indeterminates (Fin.castAdd 1 (0 : Fin 1)) ^ _ = _
      rw [show -((A : ℤ) - B) = ((B - A : ℕ) : ℤ) by omega, zpow_natCast, mul_comm]
    · have h := blockExpansion_slTwoSeed hg ha0 (γ := fun _ => (A : ℤ) - B)
        (show (0 : ℤ) < (A : ℤ) - B by omega)
      change indeterminates _ ^ A * blockExpansion _ _ _ _ slTwoSeed = _
      rw [h, show ((A : ℤ) - B).toNat = A - B by omega,
        show indeterminates (Fin.natAdd 1 (0 : Fin 1)) ^ A =
          indeterminates (Fin.natAdd 1 0) ^ B * indeterminates (Fin.natAdd 1 0) ^ (A - B) by
            rw [← pow_add]; congr 1; omega]
      rw [show -((A : ℤ) - B) = -((A - B : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      have := pow_ne_zero (A - B) (indeterminates_ne_zero (n := 1) (Fin.natAdd 1 0))
      field_simp
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, t, hst⟩ := mem_clusterMonomials_slTwoSeed.1 hz
    obtain ⟨A, B, hz'⟩ : ∃ A B : ℕ, (z : DoubledField 1) = if A ≤ B
        then indeterminates (Fin.castAdd 1 0) ^ (B - A) * indeterminates (Fin.natAdd 1 0) ^ A
        else slTwoExchanged ^ (A - B) * indeterminates (Fin.natAdd 1 0) ^ B := by
      rcases hst with h | h
      · exact ⟨t, s + t, by rw [if_pos (by omega), Nat.add_sub_cancel]; exact h⟩
      · rcases Nat.eq_zero_or_pos s with hs | hs
        · exact ⟨t, t, by rw [if_pos le_rfl, Nat.sub_self, h, hs]; simp⟩
        · exact ⟨s + t, t, by rw [if_neg (by omega), Nat.add_sub_cancel]; exact h⟩
    let m : Fin 1 × ℂˣ →₀ ℤ :=
      Finsupp.single (0, q ^ (0 : ℤ)) (A : ℤ) + Finsupp.single (0, q ^ (2 : ℤ)) (B : ℤ)
    have hm : ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1 := by
      intro x hx
      rw [Finsupp.add_apply] at hx
      rcases (show x = (0, q ^ (0 : ℤ)) ∨ x = (0, q ^ (2 : ℤ)) from by
        by_contra h
        simp only [not_or] at h
        exact hx (by rw [Finsupp.single_eq_of_ne h.1, Finsupp.single_eq_of_ne h.2, add_zero])) with
        rfl | rfl
      · exact ⟨0, Nat.zero_le 1, by simp [bipartiteHeight, I₀]⟩
      · exact ⟨1, le_rfl, by simp [bipartiteHeight, I₀]⟩
    have hdom : IsDominant m := fun x => by
      rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      positivity
    obtain ⟨U, hU, htop⟩ := exists_typeOne_hasTopMonomial hfin hq hdom
    have hmemU := (isInCategoryC_iff_of_hasTopMonomial hfin hd hI₀ hq hdom htop).2 hm
    obtain ⟨z', hzU⟩ : RepGroup.of C q U ∈ Φ.range :=
      hΦ.2.1.ge (AddSubgroup.subset_closure ⟨U, hmemU, rfl⟩)
    refine ⟨U, ⟨hmemU, hU⟩, ?_⟩
    rw [← hzU]
    refine congrArg Φ (Subtype.ext ((hmono hzU).trans ?_))
    rw [hz']
    have h0 : ((0 : Fin 1), q ^ (0 : ℤ)) ≠ (0, q ^ (2 : ℤ)) := fun h =>
      hne (by rw [← (Prod.mk.inj h).2, zpow_zero])
    refine hsimpleValue U hU m htop hm A B ?_ ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h0, add_zero]
    · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h0.symm, zero_add]
  · rintro _ ⟨U, ⟨hmemU, hU⟩, rfl⟩
    obtain ⟨z, hz⟩ : RepGroup.of C q U ∈ Φ.range :=
      hΦ.2.1.ge (AddSubgroup.subset_closure ⟨U, hmemU, rfl⟩)
    refine ⟨z, ?_, hz⟩
    have : IsSimpleModule (QuantumAffine C q) U := hU
    obtain ⟨m, -, hdom, -, -, -, htop⟩ := exists_highest_hasTopMonomial hfin hq U
    have hsupp := (isInCategoryC_iff_of_hasTopMonomial hfin hd hI₀ hq hdom htop).1 hmemU
    refine mem_clusterMonomials_slTwoSeed.2 ?_
    rw [hmono hz, hsimpleValue U hU m htop hsupp _ _ (Int.toNat_of_nonneg (hdom _)).symm
      (Int.toNat_of_nonneg (hdom _)).symm]
    split_ifs
    · exact ⟨_, _, .inl rfl⟩
    · exact ⟨_, _, .inr rfl⟩

end QuantumGroup.QuantumAffine
