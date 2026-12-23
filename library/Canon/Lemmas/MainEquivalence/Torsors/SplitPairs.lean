import Canon.Lemmas.ClassicalLanglands.CurveField.DivisorClass
import Canon.Lemmas.MainEquivalence.Torsors.DominantDivisors
import Canon.MainEquivalence.SplitPair

/-!
# Split pairs without zeros

A set of split pairs that does not depend on frames contains the pairs without zeros if it has a
pair, if one can make the bundle of a pair of least degree very negative at a point with any
differentials, and if one can take away zeros.

## Main definitions

* `CurveField.SplitPair.withZeros`: the pair with given zeros.

## Main results

* `CurveField.SplitPair.mem_of_zeros_eq_zero`: such a set contains the pairs without zeros.
-/

open AlgebraicSet KaehlerDifferential

namespace CurveField.SplitPair

variable {k K M ι : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [CharZero k]
  [IsCurveField k K] [AddCommGroup M] [Fintype ι] {α : ι → M}

omit [IsAlgClosed k] [CharZero k] [IsCurveField k K] in
/-- A sum of simple roots takes values at least `0` on a dominant coweight. -/
theorem nonneg_of_eq_sum {ρ : M} {n : ι → ℕ} (hρ : ρ = ∑ i, n i • α i) {l : M →+ ℤ}
    (hl : ∀ i, 0 ≤ l (α i)) : 0 ≤ l ρ := by
  rw [hρ, map_sum]
  exact Finset.sum_nonneg fun i _ => by rw [map_nsmul]; exact nsmul_nonneg (hl i) _

/-- **The pairs without zeros have the least degree.** -/
theorem degree_le_degree {ρ : M} {n : ι → ℕ} (hρ : ρ = ∑ i, n i • α i) {v : SplitPair k K α}
    (hv : ∀ i y, v.zeros i y = 0) (p : SplitPair k K α) : v.degree ρ ≤ p.degree ρ := by
  have h₀ (p : SplitPair k K α) (i : ι) : CurveField.degree (formDivisor (p.form i) +
      p.divisor.mapRange (fun l => l (α i)) rfl) = 2 * (genus k K : ℤ) - 2 + p.degree (α i) := by
    rw [← degree_formDivisor (p.form_ne_zero i), CurveField.degree, Finsupp.sum_add_index'
      (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_mapRange_index fun _ => rfl]
    rfl
  have h₁ (p : SplitPair k K α) : p.degree ρ = ∑ i, n i • p.degree (α i) := by
    simp only [degree, Finsupp.sum, hρ, map_sum, map_nsmul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.smul_sum.symm
  rw [h₁, h₁]
  refine Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right ?_ _
  have h₂ := (h₀ v i).symm.trans (Finset.sum_eq_zero fun y _ => hv i y)
  have h₃ := (Finset.sum_nonneg fun y _ => p.nonneg i y).trans_eq (h₀ p i)
  omega

/-- The pair with the differentials of a pair without zeros and prescribed zeros. -/
noncomputable def withZeros (v : SplitPair k K α) (hv : ∀ i y, v.zeros i y = 0)
    (E : Place k K →₀ (M →+ ℤ)) (hE : ∀ y i, 0 ≤ E y (α i)) : SplitPair k K α where
  divisor := v.divisor + E
  form := v.form
  form_ne_zero := v.form_ne_zero
  nonneg i y := by
    have h₁ := hv i y
    have h₂ := hE y i
    rw [zeros] at h₁
    rw [Finsupp.add_apply, AddMonoidHom.add_apply]
    omega

/-- **Removing zeros**: a set of split pairs contains a pair without zeros if it contains one with
the same differentials and more dominant values. -/
theorem mem_of_divisor_eq_add {ρ : M} {n : ι → ℕ} (hρ : ρ = ∑ i, n i • α i)
    {Z : Set (SplitPair k K α)}
    (hlower : ∀ p ∈ Z, ∀ (q : SplitPair k K α) (y : Place k K) (l : M →+ ℤ), (∀ i, 0 ≤ l (α i)) →
      p.form = q.form → p.divisor = q.divisor + .single y l → (∀ i, q.zeros i y = 0) →
      q ∈ Z ∨ ∃ q' ∈ Z, ∃ l' : M →+ ℤ, (∀ i, 0 ≤ l' (α i)) ∧ l' ρ < l ρ ∧ q'.form = q.form ∧
        q'.divisor = q.divisor + .single y l')
    {v : SplitPair k K α} (hv : ∀ i y, v.zeros i y = 0) (N : ℕ) :
    ∀ p ∈ Z, p.form = v.form → ∀ E : Place k K →₀ (M →+ ℤ), (∀ y i, 0 ≤ E y (α i)) →
      p.divisor = v.divisor + E → (E.sum fun _ l => l ρ) + E.support.card ≤ N → v ∈ Z := by
  classical
  induction N with
  | zero =>
    intro p hp hform E hE hdiv hN
    have h₀ : 0 ≤ E.sum fun _ l => l ρ := Finset.sum_nonneg fun y _ => nonneg_of_eq_sum hρ (hE y)
    have hE0 : E = 0 := by
      rw [← Finsupp.card_support_eq_zero]
      omega
    obtain ⟨d, f, h₁, h₂⟩ := p
    obtain ⟨d', f', h₁', h₂'⟩ := v
    obtain rfl : f = f' := hform
    obtain rfl : d = d' := by rw [show d = d' + E from hdiv, hE0, add_zero]
    exact hp
  | succ N ih =>
    intro p hp hform E hE hdiv hN
    by_cases hE0 : E = 0
    · refine ih p hp hform E hE hdiv ?_
      rw [hE0]
      simp
    obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.2 hE0
    have hsum : E.sum (fun _ l => l ρ) = (E.erase y).sum (fun _ l => l ρ) + E y ρ := by
      conv_lhs => rw [← Finsupp.erase_add_single y E]
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl]
    have hcard : (E.erase y).support.card + 1 = E.support.card := by
      rw [Finsupp.support_erase]
      exact Finset.card_erase_add_one hy
    have hE' (z : Place k K) (i : ι) : 0 ≤ E.erase y z (α i) := by
      rw [Finsupp.erase_apply]
      split_ifs
      · exact le_rfl
      · exact hE z i
    obtain hq | ⟨q', hq', l', hl', hlt, hform', hdiv'⟩ := hlower p hp (v.withZeros hv _ hE') y
      (E y) (hE y) hform (by rw [hdiv, withZeros, add_assoc, Finsupp.erase_add_single]) fun i => by
        have := hv i y
        rw [zeros] at this ⊢
        rw [withZeros, Finsupp.add_apply, Finsupp.erase_same, add_zero]
        exact this
    · refine ih _ hq rfl _ hE' rfl ?_
      have := nonneg_of_eq_sum hρ (hE y)
      omega
    · refine ih _ hq' hform' (E.erase y + .single y l') (fun z i => ?_) (by rw [hdiv', withZeros,
        add_assoc]) ?_
      · rw [Finsupp.add_apply, AddMonoidHom.add_apply]
        refine add_nonneg (hE' z i) ?_
        rw [Finsupp.single_apply]
        split_ifs
        · exact hl' i
        · exact le_rfl
      · have h₁ := (Finset.card_le_card (Finsupp.support_add (g₁ := E.erase y)
          (g₂ := .single y l'))).trans (Finset.card_union_le _ _)
        have h₂ := Finset.card_le_card (Finsupp.support_single_subset (a := y) (b := l'))
        rw [Finset.card_singleton] at h₂
        rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl]
        omega

/-- **From any split pair to the one without zeros.** -/
theorem mem_of_zeros_eq_zero [Module.Free ℤ M] [Module.Finite ℤ M]
    {ρ : M} {n : ι → ℕ} (hρ : ρ = ∑ i, n i • α i) {μ : M →+ ℤ}
    (hμ : ∀ i, 0 < μ (α i)) {Z : Set (SplitPair k K α)} (hZ : Z.Nonempty)
    (hequiv : ∀ p ∈ Z, ∀ q, p.IsEquivalent q → q ∈ Z)
    (hdeep : ∀ p ∈ Z, (∀ q ∈ Z, p.degree ρ ≤ q.degree ρ) → ∃ x, ∃ c : ℕ, ∀ l : M →+ ℤ,
      (∀ i, c ≤ l (α i)) → ∀ q : SplitPair k K α, q.divisor = p.divisor + .single x l → q ∈ Z)
    (hlower : ∀ p ∈ Z, ∀ (q : SplitPair k K α) (y : Place k K) (l : M →+ ℤ), (∀ i, 0 ≤ l (α i)) →
      p.form = q.form → p.divisor = q.divisor + .single y l → (∀ i, q.zeros i y = 0) →
      q ∈ Z ∨ ∃ q' ∈ Z, ∃ l' : M →+ ℤ, (∀ i, 0 ≤ l' (α i)) ∧ l' ρ < l ρ ∧ q'.form = q.form ∧
        q'.divisor = q.divisor + .single y l')
    {v : SplitPair k K α} (hv : ∀ i y, v.zeros i y = 0) : v ∈ Z := by
  obtain ⟨d, ⟨p, hp, rfl⟩, hd⟩ := Int.exists_least_of_bdd (P := fun d => ∃ p ∈ Z, p.degree ρ = d)
    ⟨_, fun _ ⟨p, _, h⟩ => h ▸ degree_le_degree hρ hv p⟩ (hZ.elim fun p hp => ⟨_, p, hp, rfl⟩)
  obtain ⟨x, c, hxc⟩ := hdeep p hp fun q hq => hd _ ⟨q, hq, rfl⟩
  obtain ⟨l, g, hl, hg⟩ := exists_forall_nonneg_coweight hμ (p.divisor - v.divisor) x c
  let G (y : Place k K) : M →+ ℤ :=
    { toFun m := ord y (g (.ofAdd m) : K)
      map_zero' := by simp
      map_add' a b := by
        rw [ofAdd_add, map_mul, Units.val_mul, ord_mul _ (Units.ne_zero _) (Units.ne_zero _)] }
  have hG : {y | G y ≠ 0}.Finite := by
    let b := Module.Free.chooseBasis ℤ M
    refine (Set.finite_iUnion fun j => finite_setOf_ord_ne_zero (k := k)
      (g (.ofAdd (b j)) : K)).subset fun y hy => Set.mem_iUnion.2 (by_contra fun h => hy ?_)
    rw [not_exists] at h
    exact AddMonoidHom.toIntLinearMap_injective (b.ext fun j => not_not.1 (h j))
  let E := p.divisor - v.divisor + .single x l + .ofSupportFinite G hG
  have hE (y : Place k K) (m : M) : E y m =
      p.divisor y m - v.divisor y m + Finsupp.single x l y m + ord y (g (.ofAdd m) : K) := rfl
  have hE' (y i) : 0 ≤ E y (α i) := hg y i
  let q : SplitPair k K α :=
    { divisor := p.divisor + .single x l
      form i := (g (.ofAdd (α i)) : K) • v.form i
      form_ne_zero i := smul_ne_zero (Units.ne_zero _) (v.form_ne_zero i)
      nonneg i y := by
        have h₁ := hv i y
        have h₂ := hE' y i
        rw [zeros] at h₁
        rw [hE] at h₂
        rw [formDivisor_smul (Units.ne_zero _) (v.form_ne_zero i), Finsupp.add_apply,
          Finsupp.add_apply, principal_apply, AddMonoidHom.add_apply]
        omega }
  refine mem_of_divisor_eq_add hρ hlower hv _ (v.withZeros hv E hE') (hequiv q (hxc l hl q rfl) _
    ⟨g, fun y m => ?_, fun _ => rfl⟩) rfl E hE' rfl (Int.self_le_toNat _)
  show v.divisor y m + E y m = p.divisor y m + Finsupp.single x l y m + _
  rw [hE]
  ring

end CurveField.SplitPair
