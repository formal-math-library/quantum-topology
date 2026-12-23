import Canon.Lemmas.MainEquivalence.HighestParts.WeightForm

/-!
# Cocharacters of a Levi subgroup below a dominant one

Let `M` be the subgroup of a reductive group `G` that a dominant cocharacter `l` fixes, and let `μ`
be dominant for `G`.  A cocharacter `ν` that is dominant for `M` and differs from `μ` by positive
coroots of `M` is dominant for `G`, and it takes the value of `μ` on the sum of the roots on which
`l` is positive.

## Main results

* `MainEquivalence.dominanceLE_of_levi`: the dominance orders.
* `MainEquivalence.isDominant_of_levi`: dominance for `G`.
* `MainEquivalence.apply_twoRho_sub`: the sum of the roots of the unipotent part is dominant.
* `MainEquivalence.sum_apply_root_eq_of_levi`: the values of cocharacters on this sum.
-/

universe u

open HopfAlgebra RootPairing

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}

/-- A root on which a dominant cocharacter is positive is positive. -/
theorem isPos_of_apply_pos {ι Y : Type*} [AddCommGroup Y] {R : RootDatum ι Λ Y} {b : R.Base}
    (hb : T.positiveRoots = R.root '' {i | b.IsPos i}) {l : Λ →+ ℤ} (hl : T.IsDominant l) {i : ι}
    (h : 0 < l (R.root i)) : b.IsPos i := by
  let := R.indexNeg
  refine (Base.IsPos.or_neg b i).resolve_right fun hi => ?_
  have h0 := hl _ (hb.ge ⟨_, hi, rfl⟩)
  rw [show R.root (-i) = -R.root i from
    (R.root_reflectionPerm _ _).trans (R.reflection_apply_self _), map_neg] at h0
  omega

/-- The sum of the roots on which a cocharacter is positive takes a nonnegative value on the coroot
of a root on which the cocharacter is nonnegative. The one value is zero exactly if the other is. -/
theorem coroot_sum_root {ι Y : Type*} [Fintype ι] [AddCommGroup Y] (R : RootDatum ι Λ Y)
    (l : Λ →+ ℤ) {j : ι} (hj : 0 ≤ l (R.root j)) :
    0 ≤ R.coroot' j (∑ i with 0 < l (R.root i), R.root i) ∧
      (R.coroot' j (∑ i with 0 < l (R.root i), R.root i) = 0 ↔ l (R.root j) = 0) := by
  classical
  set v := ∑ i with 0 < l (R.root i), R.root i with hv
  have e := R.reflection_apply j v
  rcases hj.eq_or_lt with h0 | h0
  · have key : R.reflection j v = v := by
      rw [hv, map_sum]
      refine Finset.sum_equiv (R.reflectionPerm j) (fun i => ?_) fun i _ =>
        (R.root_reflectionPerm j i).symm
      simp [R.root_reflectionPerm, R.reflection_apply_root, ← h0]
    rw [key, eq_comm, sub_eq_self] at e
    have e := (smul_eq_zero.1 e).resolve_right (R.ne_zero j)
    exact ⟨e.ge, iff_of_true e h0.symm⟩
  · have key : l (R.reflection j v) < l v :=
      calc l (R.reflection j v) = ∑ i with 0 < l (R.root i), l (R.reflection j (R.root i)) := by
            rw [hv, map_sum, map_sum]
        _ < ∑ i with 0 < l (R.root i), max (l (R.reflection j (R.root i))) 0 :=
            Finset.sum_lt_sum (fun i _ => le_max_left _ _) ⟨j, by simpa, by
              simpa [R.reflection_apply_self] using h0⟩
        _ ≤ ∑ i, max (l (R.reflection j (R.root i))) 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun i => le_max_right _ _
        _ = ∑ i, max (l (R.root i)) 0 := Fintype.sum_equiv (R.reflectionPerm j) _ _ fun i => by
            rw [R.root_reflectionPerm]
        _ = l v := by
            rw [hv, map_sum, Finset.sum_filter]
            exact Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
    rw [e, map_sub, map_zsmul, smul_eq_mul, sub_lt_self_iff] at key
    have h1 := pos_of_mul_pos_left key h0.le
    exact ⟨h1.le, iff_of_false h1.ne' h0.ne'⟩

variable [CharZero k] [Algebra.FiniteType k H] {L : Type u} [CommRing L] [HopfAlgebra k L]
  [Algebra.FiniteType k L] {T' : BorelTorus k L Λ} {φ : H →ₐc[k] L}
  (hT : T'.torus.comp φ = T.torus) {l : Λ →+ ℤ}
  (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0}) {μ ν : Λ →+ ℤ}

include hT hpos

/-- The positive coroots of a Levi subgroup are those of the group that it contains. -/
theorem exists_isCoroot_of_levi {c : Λ →+ ℤ} (hc : c ∈ T'.positiveCoroots) :
    ∃ α ∈ T.positiveRoots, l α = 0 ∧ T.IsCoroot α c := by
  obtain ⟨α, hα, h⟩ := hc
  obtain ⟨hα, h0⟩ := hpos ▸ hα
  exact ⟨α, hα, h0, isCoroot_of_comp_eq hT (T.positiveRoots_subset hα) h⟩

/-- The dominance order of a Levi subgroup is finer than that of the group. -/
theorem dominanceLE_of_levi (h : T'.DominanceLE ν μ) : T.DominanceLE ν μ :=
  AddSubmonoid.closure_mono (fun _ hc => by
    obtain ⟨α, hα, -, h⟩ := exists_isCoroot_of_levi hT hpos hc
    exact ⟨α, hα, h⟩) h

/-- Cocharacters that differ by coroots of a Levi subgroup agree on the characters orthogonal to
them. -/
theorem apply_eq_of_levi (h : T'.DominanceLE ν μ) {χ : Λ}
    (hχ : ∀ α ∈ T.positiveRoots, ∀ c, T.IsCoroot α c → l α = 0 → c χ = 0) : ν χ = μ χ := by
  have h0 : (μ - ν) χ = 0 := (AddSubmonoid.closure_le
    (S := AddMonoidHom.mker (AddMonoidHom.eval χ))).2 (fun c hc => by
      obtain ⟨α, hα, h0, h⟩ := exists_isCoroot_of_levi hT hpos hc
      exact hχ α hα c h h0) h
  exact (sub_eq_zero.1 h0).symm

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (hl : T.IsDominant l)

include hH hl

/-- **Dominant cocharacters of a Levi subgroup below a dominant one of the group** are dominant for
the group. -/
theorem isDominant_of_levi (hμ : T.IsDominant μ) (hν : T'.IsDominant ν) (h : T'.DominanceLE ν μ) :
    T.IsDominant ν := by
  obtain ⟨ι, _, D, b, -, -, -, -, -, hev, -, -, -, hR, hb⟩ := T.exists_cellDatum hH
  suffices key : ∀ (n : ℕ) (i : ι), b.IsPos i → b.height i ≤ n → 0 ≤ ν (D.P.root i) by
    rintro α hα
    obtain ⟨i, hi, rfl⟩ := hb ▸ hα
    exact key _ i hi (Int.self_le_toNat _)
  intro n
  induction n with
  | zero => exact fun i hi h => absurd h (not_le.2 hi)
  | succ n ih =>
    intro i hi hn
    have hmem {j : ι} (hj : b.IsPos j) : D.P.root j ∈ T.positiveRoots :=
      hb ▸ Set.mem_image_of_mem _ hj
    have hM {j : ι} (hj : b.IsPos j) (h0 : l (D.P.root j) = 0) : 0 ≤ ν (D.P.root j) :=
      hν _ (hpos ▸ ⟨hmem hj, h0⟩)
    rcases (hl _ (hmem hi)).eq_or_lt with h0 | h0
    · exact hM hi h0.symm
    by_cases hex : ∃ j, b.IsPos j ∧ l (D.P.root j) = 0 ∧ 0 < D.P.pairing i j
    · obtain ⟨j, hj, hj0, hij⟩ := hex
      have e : D.P.root (D.P.reflectionPerm j i) =
          D.P.root i + (-D.P.pairing i j) • D.P.root j := by
        rw [D.P.root_reflectionPerm, D.P.reflection_apply_root, neg_smul, sub_eq_add_neg]
      have hl' : 0 < l (D.P.root (D.P.reflectionPerm j i)) := by
        rwa [e, map_add, map_zsmul, hj0, smul_zero, add_zero]
      have h1 := ih _ (isPos_of_apply_pos hb hl hl') (by
        have := mul_pos hij (b.isPos_iff.1 hj)
        rw [b.height_add_zsmul e, smul_eq_mul, neg_mul]
        omega)
      have h2 := mul_nonneg hij.le (hM hj hj0)
      rw [e, map_add, map_zsmul, smul_eq_mul, neg_mul] at h1
      omega
    · have h1 : 0 ≤ -(μ - ν) (D.P.root i) := (AddSubmonoid.closure_le
          (S := (AddSubmonoid.nonneg ℤ).comap (-AddMonoidHom.eval (D.P.root i)))).2 (fun c hc => by
        obtain ⟨α, hα, h0, hc⟩ := exists_isCoroot_of_levi hT hpos hc
        obtain ⟨j, hj, rfl⟩ := hb ▸ hα
        refine neg_nonneg.2 (not_lt.1 fun (hlt : 0 < c _) => hex ⟨j, hj, h0, ?_⟩)
        rw [hc.unique T (BorelTorus.isCoroot_coroot hev hR j)] at hlt
        exact hlt.trans_eq (hev _ _).symm) h
      have := hμ _ (hmem hi)
      rw [AddMonoidHom.sub_apply] at h1
      omega

omit [ConnectedSpace (PrimeSpectrum H)] hH hT [CharZero k] [Algebra.FiniteType k H]
  [Algebra.FiniteType k L] in
/-- The sums of the positive roots of a group and of a Levi subgroup. -/
theorem twoRho_eq_add_sum_of_levi {ι Y : Type*} [Fintype ι] [AddCommGroup Y]
    {R : RootDatum ι Λ Y} {b : R.Base} (hb : T.positiveRoots = R.root '' {i | b.IsPos i}) :
    T.twoRho = T'.twoRho + ∑ i with 0 < l (R.root i), R.root i := by
  classical
  have e : T.positiveRoots \ {α | l α = 0} = R.root '' {i | 0 < l (R.root i)} := by
    ext α
    constructor
    · rintro ⟨hα, h0⟩
      obtain ⟨i, -, rfl⟩ := hb ▸ hα
      exact ⟨i, lt_of_le_of_ne (hl _ hα) (Ne.symm h0), rfl⟩
    · rintro ⟨i, h0, rfl⟩
      exact ⟨hb ▸ Set.mem_image_of_mem _ (isPos_of_apply_pos hb hl h0), h0.ne'⟩
  rw [BorelTorus.twoRho, BorelTorus.twoRho, hpos, ← finsum_mem_coe_finset, Finset.coe_filter_univ,
    ← finsum_mem_image (f := fun x => x) R.root.injective.injOn, ← e]
  exact (finsum_mem_inter_add_sdiff _ (hb ▸ (Set.toFinite _).image _)).symm

omit [Algebra.FiniteType k L] hT in
/-- **The sum of the roots of the unipotent part is dominant**, and orthogonal exactly to the roots
of the Levi subgroup. -/
theorem apply_twoRho_sub {α : Λ} (hα : α ∈ T.positiveRoots) {c : Λ →+ ℤ} (hc : T.IsCoroot α c) :
    0 ≤ c (T.twoRho - T'.twoRho) ∧ (c (T.twoRho - T'.twoRho) = 0 ↔ l α = 0) := by
  obtain ⟨ι, _, D, b, -, -, -, -, -, -, -, -, -, hR, hb⟩ := T.exists_cellDatum hH
  have := Fintype.ofFinite ι
  obtain ⟨j, hj, rfl⟩ := hb ▸ hα
  rw [twoRho_eq_add_sum_of_levi hpos hl hb, add_sub_cancel_left, hc.unique T (hR.isCoroot j)]
  exact coroot_sum_root D.P l (hl _ hα)

omit [ConnectedSpace (PrimeSpectrum H)] hH in
/-- The sum of the roots of the unipotent part is orthogonal to the coroots of a Levi subgroup. -/
theorem sum_apply_root_eq_of_levi {ι Y : Type u} [Fintype ι] [AddCommGroup Y] {R : RootDatum ι Λ Y}
    {b : R.Base} (hR : T.HasBasedRootDatum R b) (hb : T.positiveRoots = R.root '' {i | b.IsPos i})
    (h : T'.DominanceLE ν μ) :
    ∑ i with 0 < l (R.root i), ν (R.root i) = μ T.twoRho - μ T'.twoRho := by
  rw [twoRho_eq_add_sum_of_levi hpos hl hb, map_add, add_sub_cancel_left, ← map_sum]
  refine apply_eq_of_levi hT hpos h fun α hα c hc h0 => ?_
  obtain ⟨j, hj, rfl⟩ := hb ▸ hα
  rw [hc.unique T (hR.isCoroot j)]
  exact (coroot_sum_root R l h0.ge).2.2 h0

end MainEquivalence
