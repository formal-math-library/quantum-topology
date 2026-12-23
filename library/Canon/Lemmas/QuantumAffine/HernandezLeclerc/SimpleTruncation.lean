/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.ExpansionTruncated
import Canon.Lemmas.Cluster.Bipartite.TruncationValues
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.BipartiteRank
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SimpleCharacter
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.Dimension
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncation
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.TSystem
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.GrothendieckRing

/-!
# Truncated q-characters of the simple modules of `C_1`

An isomorphism of the cluster algebra of the seed of Hernandez and Leclerc onto the Grothendieck
ring of `C_1` with the expected values at the initial variables is inverse to the truncation of
q-characters, and the truncation of a simple module is a frozen monomial times the expansion of
its exponents.

## Main statements

* `QuantumGroup.QuantumAffine.truncation_qCharacter_simple`.
* `QuantumGroup.QuantumAffine.truncation_comp_eq_coe`.
-/

noncomputable section

open Finset

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine Cluster

variable {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ} {I₀ : Finset (Fin n)}

open SkewSymmetrizableSeed

/-- A dominant monomial below a monomial in the variables of `C_1` is one. -/
theorem category_of_add_lowerCone (hfin : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    (m y : Fin n × ℂˣ →₀ ℤ)
    (hm : ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1) (hy : y ∈ lowerCone C q)
    (hdom : ∀ x, 0 ≤ (m + y) x) (x : Fin n × ℂˣ) (hx : (m + y) x ≠ 0) :
    x ∈ categoryVariables q (bipartiteHeight I₀) 1 :=
  mem_categoryVariables_of_add_lowerCone hq hd
    (fun i j => neg_one_le_cartan_of_isSymmetric hfin hd) bipartiteHeight_eq_zero_or_one
    (fun i j h => by
      have h1 := bipartiteHeight_add_of_cartan_neg hI₀ h
      have h2 := bipartiteHeight_eq_zero_or_one (I₀ := I₀) i
      omega) hm hy hdom hx

/-- A simple module is in `C_1` exactly when its top monomial is a monomial in the variables of
`C_1`. -/
theorem isInCategoryC_iff_of_hasTopMonomial (hfin : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    {V : TypeOneModule C q} {m : Fin n × ℂˣ →₀ ℤ} (hdom : IsDominant m)
    (hm : HasTopMonomial C q (qCharacter C q V) m) :
    IsInCategoryC C q (bipartiteHeight I₀) 1 V ↔
      ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1 := by
  rw [isInCategoryC_iff_dominant hfin hq (category_of_add_lowerCone hfin hd hI₀ hq)]
  refine ⟨fun h => h m (by rw [hm.1]; exact one_ne_zero) hdom, fun h r hr hrd => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hm.2 r hr
  exact category_of_add_lowerCone hfin hd hI₀ hq m y h hy hrd

/-- The monomials of a module in `C_1` lie below monomials in the variables of `C_1`. -/
theorem exists_category_add_lowerCone (hfin : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    {V : TypeOneModule C q} (hV : IsInCategoryC C q (bipartiteHeight I₀) 1 V)
    {r : Fin n × ℂˣ →₀ ℤ} (hr : (qCharacter C q V).coeff r ≠ 0) :
    ∃ m, (∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1) ∧
      ∃ y ∈ lowerCone C q, r = m + y := by
  obtain ⟨N, S, hS, hrS⟩ := exists_simple_subquotient_of_coeff_ne_zero hq V hr
  have : IsSimpleModule (QuantumAffine C q) ((V.ofQuotient N).ofSubmodule hq S) := hS
  obtain ⟨m, -, hdom, -, -, -, hm⟩ := exists_highest_hasTopMonomial hfin hq
    ((V.ofQuotient N).ofSubmodule hq S)
  refine ⟨m, ?_, hm.2 r hrS⟩
  exact (isInCategoryC_iff_dominant hfin hq (category_of_add_lowerCone hfin hd hI₀ hq) V).1 hV m
    (coeff_qCharacter_ne_zero_of_subquotient hq V N S (by rw [hm.1]; exact one_ne_zero)) hdom

/-- The expansion of non-positive exponents is a monomial. -/
theorem blockExpansion_of_nonpos {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)}
    {a : ex → ex → ℕ} {g : (ex → ℤ) → (ex → ℕ) → ℕ} (hg : IsExpansionRule a g) {J : Finset ex}
    {γ : ex → ℤ} (hγ : ∀ k, γ k ≤ 0) (ε : ex → ℤ) (S : (Fin m → F) × Matrix (Fin m) ex ℤ) :
    blockExpansion g J γ ε S = ∏ k ∈ J, S.1 k ^ (-γ k) := by
  rw [blockExpansion, Finset.sum_eq_single_of_mem 0 (zero_mem_expansionBox J γ) fun β hβ hne => ?_]
  · simp [hg.zero]
  · refine absurd (funext fun k => ?_) hne
    have := mem_expansionBox.1 hβ k
    split_ifs at this <;> simp_all [Int.toNat_of_nonpos (hγ k)]

/-- **The truncation of a simple module of `C_1`.** -/
theorem truncation_qCharacter_simple (hfin : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    (V : TypeOneModule C q) [IsSimpleModule (QuantumAffine C q) V] {m : Fin n × ℂˣ →₀ ℤ}
    (hm : HasTopMonomial C q (qCharacter C q V) m)
    (hsupp : ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1) (a b : Fin n → ℕ)
    (ha : ∀ k, m (k, q ^ bipartiteHeight I₀ k) = a k)
    (hb : ∀ k, m (k, q ^ (bipartiteHeight I₀ k + 2)) = b k) :
    truncation C q I₀ (qCharacter C q V) =
      (∏ k, indeterminates (Fin.natAdd n k) ^ (if k ∈ I₀ then a k else b k)) *
        blockExpansion (bipartiteRank C I₀) univ
          (fun k => if mutableVertex k ∈ I₀
            then (a (mutableVertex k) : ℤ) - b (mutableVertex k)
            else (b (mutableVertex k) : ℤ) - a (mutableVertex k))
          (bipartiteSign I₀) ((indeterminates (n := n)), -hernandezLeclercMatrix C.cartan I₀) := by
  classical
  set γ₀ := truncationExponents q I₀ m
  have hγ : ∀ k : mutableLabels n, (γ₀ ∘ mutableVertex) k = if mutableVertex k ∈ I₀
      then (a (mutableVertex k) : ℤ) - b (mutableVertex k)
      else (b (mutableVertex k) : ℤ) - a (mutableVertex k) := by
    intro k
    simp only [Function.comp_apply, γ₀, truncationExponents, ← ha, ← hb, bipartiteHeight]
    split_ifs <;> simp
  rw [← funext hγ, ← sum_rootValue_eq_blockExpansion (cartan_comm_of_isSymmetric hd) hI₀
    (isReflectionRule_bipartiteRank hd hI₀) a b _ hγ,
    truncation_eq_sum hfin hd hI₀ hq hsupp hm.2
      (expansionBox univ (signedReflect (bipartiteAdjacency C.cartan) (bipartiteSign I₀)
        (γ₀ ∘ mutableVertex)))
      (fun β => ResidueRank.rank ℂ (ResidueRank.geometricExponent (bipartiteEdges C I₀)
        (Finset.univ \ I₀) γ₀ (β ∘ mutableEquiv n)) (β ∘ mutableEquiv n)
        (ResidueRank.geometricWeight ℂ γ₀ (bipartiteEdges C I₀) (β ∘ mutableEquiv n)))
      (fun β => ?_) (fun β hβ => rank_geometric_eq_zero hI₀ γ₀ hβ)]
  · simp only [ha, hb, zpow_natCast]
    congr 1
    exact Finset.sum_congr rfl fun β hβ => by rw [rank_geometric_eq_bipartiteRank hI₀ γ₀ hβ]
  · have hroot : rootSum (fun i j => C.cartan i j) C.d q
        (LoopAction.kept (fun k => q ^ (bipartiteHeight I₀ k + 1))
          fun k => β (mutableEquiv n k)) =
        ∑ k, (β ∘ mutableEquiv n) k • aExponent C q k (q ^ (bipartiteHeight I₀ k + 1)) := by
      rw [LoopAction.kept, map_sum]
      simp only [rootSum_single, Function.comp_apply, aExponent]
    rw [← finrank_lWeightSpace_truncation hfin hd hI₀ hq V hm hsupp (β ∘ mutableEquiv n), hroot,
      coeff_qCharacter V.typeOne hq, lWeightSpace_eq_lSpace]

/-- The preimages of the classes of modules span. -/
theorem mem_closure_preimage_classes {R : Subring (DoubledField n)} {p : TypeOneModule C q → Prop}
    {Φ : R →+ RepGroup C q} (hinj : Function.Injective Φ) (hrange : Φ.range = classGroup C q p)
    (z : R) : z ∈ AddSubgroup.closure {a | ∃ V, p V ∧ Φ a = RepGroup.of C q V} := by
  classical
  set mem := p
  have hz : Φ z ∈ classGroup C q mem := hrange.le ⟨z, rfl⟩
  suffices h : ∀ c ∈ classGroup C q mem, ∀ z, Φ z = c →
      z ∈ AddSubgroup.closure {a | ∃ V, mem V ∧ Φ a = RepGroup.of C q V} from h _ hz z rfl
  intro c hc
  induction hc using AddSubgroup.closure_induction with
  | mem c hc =>
    obtain ⟨V, hV, rfl⟩ := hc
    exact fun z hz => AddSubgroup.subset_closure ⟨V, hV, hz⟩
  | zero => exact fun z hz => (hinj (hz.trans (map_zero Φ).symm)) ▸ zero_mem _
  | add c c' hc hc' ih ih' =>
    intro z hz
    obtain ⟨w, hw⟩ : c ∈ Φ.range := hrange.ge hc
    have : z = w + (z - w) := by abel
    rw [this]
    exact add_mem (ih w hw) (ih' _ (by rw [map_sub, hz, hw]; abel))
  | neg c hc ih =>
    intro z hz
    rw [← neg_neg z]
    exact neg_mem (ih _ (by rw [map_neg, hz, neg_neg]))

/-- The truncation of a ring isomorphism onto the classes of `C_1` is multiplicative. -/
theorem truncation_classRingIso_mul (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (hd : C.IsSymmetric) (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hq : ¬ IsOfFinOrder q) {R : Subring (DoubledField n)} {Φ : R →+ RepGroup C q}
    (hΦ : IsClassRingIso C q (IsInCategoryC C q (bipartiteHeight I₀) 1) Φ)
    {φ : RepGroup C q →+ QCharacterRing (Fin n)}
    (hφ : ∀ V : TypeOneModule C q, φ (RepGroup.of C q V) = qCharacter C q V) (u v : R) :
    truncation C q I₀ (φ (Φ (u * v))) =
      truncation C q I₀ (φ (Φ u)) * truncation C q I₀ (φ (Φ v)) := by
  classical
  obtain ⟨hinj, hrange, -, htens, hmul⟩ := hΦ
  induction mem_closure_preimage_classes hinj hrange u using AddSubgroup.closure_induction with
  | mem u hu =>
    induction mem_closure_preimage_classes hinj hrange v using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨V, hV, hu⟩ := hu
      obtain ⟨W, hW, hv⟩ := hv
      obtain ⟨T, hT, -⟩ := htens V W hV hW
      rw [hmul u v V W T hV hW hT hu hv, hu, hv, hφ, hφ, hφ,
        qCharacter_of_isTensorProduct hfin hsimple hq V W T hT]
      exact truncation_mul hfin hd hI₀ hq
        (fun r hr => exists_category_add_lowerCone hfin hd hI₀ hq hV hr)
        (fun r hr => exists_category_add_lowerCone hfin hd hI₀ hq hW hr)
    | zero => simp
    | add x y _ _ hx hy => simp only [mul_add, map_add, hx, hy]
    | neg x _ hx => simp only [mul_neg, map_neg, hx]
  | zero => simp
  | add x y _ _ hx hy => simp only [add_mul, map_add, hx, hy]
  | neg x _ hx => simp only [neg_mul, map_neg, hx]

/-- The truncation of a Kirillov–Reshetikhin module whose exponents are not positive. -/
theorem truncation_kirillovReshetikhin (hfin : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    {V : TypeOneModule C q} {i : Fin n} {k : ℕ} {c : ℂˣ} (a b : Fin n → ℕ)
    (hV : IsKirillovReshetikhin C q V i k c)
    (hsupp : ∀ x, stringExponent (qPow C q i) i k c x ≠ 0 →
      x ∈ categoryVariables q (bipartiteHeight I₀) 1)
    (ha : ∀ l, stringExponent (qPow C q i) i k c (l, q ^ bipartiteHeight I₀ l) = a l)
    (hb : ∀ l, stringExponent (qPow C q i) i k c (l, q ^ (bipartiteHeight I₀ l + 2)) = b l)
    (hle : ∀ l, if l ∈ I₀ then a l ≤ b l else b l ≤ a l) :
    truncation C q I₀ (qCharacter C q V) =
      (∏ l, indeterminates (Fin.natAdd n l) ^ (if l ∈ I₀ then a l else b l)) *
        ∏ l, indeterminates (Fin.castAdd n l) ^
          (if l ∈ I₀ then b l - a l else a l - b l) := by
  have : IsSimpleModule (QuantumAffine C q) V := hV.2.2.1
  obtain ⟨hs1, hs2⟩ := qCharacter_kirillovReshetikhin hfin hq hV
  have htop : HasTopMonomial C q (qCharacter C q V) (stringExponent (qPow C q i) i k c) :=
    ⟨hs1, fun r hr => (isStringCharacter_qCharacter hfin hq hV).exists_cone hr⟩
  rw [truncation_qCharacter_simple hfin hd hI₀ hq V htop hsupp a b ha hb,
    blockExpansion_of_nonpos (isExpansionRule_bipartiteRank hd hI₀) fun l => by
      have := hle (mutableVertex l)
      split_ifs at this ⊢ <;> omega]
  congr 1
  rw [← (mutableEquiv n).prod_comp]
  refine Finset.prod_congr rfl fun l _ => ?_
  have := hle l
  simp only [mutableVertex_mutableEquiv, coe_mutableEquiv]
  rw [← zpow_natCast]
  congr 1
  by_cases hl : l ∈ I₀ <;> simp only [hl, if_true, if_false] at this ⊢ <;> omega

/-- **The isomorphism is inverse to the truncation.** -/
theorem truncation_comp_eq_coe (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (hd : C.IsSymmetric) (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hq : ¬ IsOfFinOrder q)
    {Φ : clusterSubring ((indeterminates (n := n)), (-hernandezLeclercMatrix C.cartan I₀)) →+
      RepGroup C q}
    (hΦ : IsClassRingIso C q (IsInCategoryC C q (bipartiteHeight I₀) 1) Φ)
    (hval : ∀ i, (∃ V : TypeOneModule C q,
        IsKirillovReshetikhin C q V i 1 (q ^ (2 - bipartiteHeight I₀ i)) ∧
        ∃ a : clusterSubring ((indeterminates (n := n)), (-hernandezLeclercMatrix C.cartan I₀)),
          (a : DoubledField n) = indeterminates (Fin.castAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
      ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
        ∃ a : clusterSubring ((indeterminates (n := n)), (-hernandezLeclercMatrix C.cartan I₀)),
          (a : DoubledField n) = indeterminates (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V)
    {φ : RepGroup C q →+ QCharacterRing (Fin n)}
    (hφ : ∀ V : TypeOneModule C q, φ (RepGroup.of C q V) = qCharacter C q V)
    (a : clusterSubring ((indeterminates (n := n)), (-hernandezLeclercMatrix C.cartan I₀))) :
    truncation C q I₀ (φ (Φ a)) = a := by
  classical
  obtain ⟨V₁, hV₁, -, h1⟩ := hΦ.2.2.1
  let θ' : clusterSubring ((indeterminates (n := n)), (-hernandezLeclercMatrix C.cartan I₀)) →+*
      DoubledField n :=
    { (truncation C q I₀).comp (φ.comp Φ) with
      map_one' := by
        show truncation C q I₀ (φ (Φ 1)) = 1
        rw [h1, hφ, qCharacter_of_isTrivialModule hq V₁ hV₁]
        simp [truncation, truncatedValue_zero, AddMonoidAlgebra.one_def]
      map_mul' := truncation_classRingIso_mul hfin hsimple hd hI₀ hq hΦ hφ }
  have hinjz : Function.Injective fun e : ℤ => q ^ e :=
    injective_zpow_iff_not_isOfFinOrder.mpr hq
  have hne : ∀ e e' : ℤ, q ^ e = q ^ e' ↔ e = e' := fun e e' => hinjz.eq_iff
  have hcat1 : ∀ i, (i, q ^ (2 - bipartiteHeight I₀ i)) ∈
      categoryVariables q (bipartiteHeight I₀) 1 := by
    intro i
    rcases bipartiteHeight_eq_zero_or_one (I₀ := I₀) i with h | h
    · exact ⟨1, le_rfl, by simp [h]⟩
    · exact ⟨0, Nat.zero_le 1, by simp [h]⟩
  have hgen : ∀ (u : Fin (n + n))
      (a : clusterSubring ((indeterminates (n := n)), (-hernandezLeclercMatrix C.cartan I₀))),
      (a : DoubledField n) = indeterminates u → θ' a = indeterminates u := by
    intro u
    induction u using Fin.addCases with
    | left i =>
      obtain ⟨V, hV, a, ha, hΦa⟩ := (hval i).1
      intro a' ha'
      obtain rfl : a' = a := Subtype.ext (ha'.trans ha.symm)
      show truncation C q I₀ (φ (Φ a')) = _
      have hstr : stringExponent (qPow C q i) i 1 (q ^ (2 - bipartiteHeight I₀ i)) =
          Finsupp.single (i, q ^ (2 - bipartiteHeight I₀ i)) 1 := by simp [stringExponent]
      rw [hΦa, hφ, truncation_kirillovReshetikhin hfin hd hI₀ hq (fun l => if l = i ∧ l ∉ I₀ then 1 else 0)
        (fun l => if l = i ∧ l ∈ I₀ then 1 else 0) hV ?_ ?_ ?_ ?_]
      · have h1 : ∀ l, (if l ∈ I₀ then (if l = i ∧ l ∉ I₀ then 1 else 0)
            else if l = i ∧ l ∈ I₀ then 1 else 0) = 0 := fun l => by
          by_cases hl : l ∈ I₀ <;> simp [hl]
        simp only [h1, pow_zero, Finset.prod_const_one, one_mul]
        rw [Finset.prod_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
        by_cases hi : i ∈ I₀ <;> simp [hi]
      · intro x hx
        rw [hstr] at hx
        rw [show x = (i, q ^ (2 - bipartiteHeight I₀ i)) from
          by_contra fun h => hx (Finsupp.single_eq_of_ne h)]
        exact hcat1 i
      · intro l
        rw [hstr, Finsupp.single_apply]
        by_cases hl : l = i
        · subst hl
          simp only [Prod.mk.injEq, hne, true_and]
          by_cases hi : l ∈ I₀ <;> simp [bipartiteHeight, hi]
        · simp [hl, Ne.symm hl]
      · intro l
        rw [hstr, Finsupp.single_apply]
        by_cases hl : l = i
        · subst hl
          simp only [Prod.mk.injEq, hne, true_and]
          by_cases hi : l ∈ I₀ <;> simp [bipartiteHeight, hi]
        · simp [hl, Ne.symm hl]
      · intro l
        by_cases hl : l ∈ I₀ <;> simp [hl]
    | right i =>
      obtain ⟨V, hV, a, ha, hΦa⟩ := (hval i).2
      intro a' ha'
      obtain rfl : a' = a := Subtype.ext (ha'.trans ha.symm)
      show truncation C q I₀ (φ (Φ a')) = _
      have hstr : stringExponent (qPow C q i) i 2 (q ^ bipartiteHeight I₀ i) =
          Finsupp.single (i, q ^ bipartiteHeight I₀ i) 1 +
            Finsupp.single (i, q ^ (bipartiteHeight I₀ i + 2)) 1 := by
        simp [stringExponent, Finset.sum_range_succ, qPow, hd i, zpow_add]
      rw [hΦa, hφ, truncation_kirillovReshetikhin hfin hd hI₀ hq (fun l => if l = i then 1 else 0)
        (fun l => if l = i then 1 else 0) hV ?_ ?_ ?_ ?_]
      · simp
      · intro x hx
        rw [hstr, Finsupp.add_apply] at hx
        rcases (show x = (i, q ^ bipartiteHeight I₀ i) ∨
            x = (i, q ^ (bipartiteHeight I₀ i + 2)) from by
          by_contra h
          simp only [not_or] at h
          exact hx (by simp [Finsupp.single_eq_of_ne h.1, Finsupp.single_eq_of_ne h.2])) with
          rfl | rfl
        · exact ⟨0, Nat.zero_le 1, by simp⟩
        · exact ⟨1, le_rfl, by simp [add_comm]⟩
      · intro l
        rw [hstr, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
        by_cases hl : l = i
        · subst hl
          simp only [Prod.mk.injEq, hne, true_and]
          simp
        · simp [hl, Ne.symm hl]
      · intro l
        rw [hstr, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
        by_cases hl : l = i
        · subst hl
          simp only [Prod.mk.injEq, hne, true_and]
          simp
        · simp [hl, Ne.symm hl]
      · intro l
        by_cases hl : l ∈ I₀ <;> simp [hl]
  -- extension to the subring
  have hrn := range_neighbourHom (cartan_comm_of_isSymmetric hd) hI₀
    (fun i => by rw [C.cartan_diag]; norm_num)
  let π : MvPolynomial (Fin n ⊕ Fin n) ℤ →+*
      clusterSubring ((indeterminates (n := n)), (-hernandezLeclercMatrix C.cartan I₀)) :=
    (neighbourHom C.cartan).codRestrict _ fun p => hrn.le ⟨p, rfl⟩
  have hπ : θ'.comp π = neighbourHom C.cartan := by
    have hx : ∀ i, θ' (π (MvPolynomial.X (Sum.inl i))) = indeterminates (Fin.castAdd n i) :=
      fun i => hgen _ _ (by simp [π, neighbourHom])
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun u => ?_
    rcases u with i | k
    · rw [RingHom.comp_apply, hx]
      simp [neighbourHom]
    · have hf := hgen (Fin.natAdd n k) (π (frozenElement (neighbourVertices C.cartan) k))
        (neighbourHom_frozenElement C.cartan k)
      simp only [frozenElement, map_sub, map_mul, map_prod, hx] at hf
      rw [RingHom.comp_apply]
      refine mul_left_cancel₀ (indeterminates_ne_zero (Fin.castAdd n k)) ?_
      have hN := neighbourHom_frozenElement C.cartan k
      simp only [frozenElement, map_sub, map_mul, map_prod, neighbourHom,
        MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr] at hN ⊢
      linear_combination hf - hN
  obtain ⟨p, hp⟩ := hrn.ge a.2
  obtain rfl : π p = a := Subtype.ext hp
  exact RingHom.congr_fun hπ p

end QuantumGroup.QuantumAffine
