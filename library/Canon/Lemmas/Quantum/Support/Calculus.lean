import Canon.Lemmas.Quantum.LocalOperator
import Canon.Lemmas.Quantum.PauliProduct
import Canon.Quantum.SiteOperator

/-!
# The calculus of supports of operators on qubits

An operator is supported on a set `S` of qubits exactly when it commutes with `σˣ` and `σᶻ` at
every qubit outside `S`. It follows that the sets supporting a given operator are closed under
intersection, so that the operator is supported on its support, and that operators supported on
disjoint sets commute. The operators supported on `S` are spanned by the Pauli strings that vanish
outside `S`.

## Main results

* `Quantum.supportedOn_iff_commute`: supports in terms of commutation with Pauli operators.
* `Quantum.supportedOn_iff_support_subset`: the link with `Quantum.support`.
* `Quantum.SupportedOn.mem_span_pauliString`: spanning by Pauli strings.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S T : Finset ι} {O O' : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}

/-- An operator commutes with an `x`-string exactly when its matrix is invariant under translating
both bit strings by the pattern of the string. -/
theorem commute_pauliXString_iff_matrix (a : ι → ZMod 2)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    Commute (pauliXString a) O ↔ ∀ x y : ι → ZMod 2,
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O (x + a) (y + a) =
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y := by
  have hX : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pauliXString a) =
      Matrix.of fun x y : ι → ZMod 2 => if x = y + a then (1 : ℂ) else 0 :=
    StarAlgEquiv.symm_apply_apply _ _
  rw [Commute, SemiconjBy,
    ← (EquivLike.injective (Matrix.toEuclideanCLM (n := ι → ZMod 2) (𝕜 := ℂ)).symm).eq_iff,
    map_mul, map_mul, hX, ← Matrix.ext_iff]
  set M := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O
  have h1 : ∀ x y : ι → ZMod 2,
      ((Matrix.of fun x y : ι → ZMod 2 => if x = y + a then (1 : ℂ) else 0) * M) x y =
        M (x + a) y := fun x y => by
    simp only [Matrix.mul_apply, Matrix.of_apply, eq_add_iff_eq_add (x := x), ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2 : ∀ x y : ι → ZMod 2,
      (M * Matrix.of fun x y : ι → ZMod 2 => if x = y + a then (1 : ℂ) else 0) x y =
        M x (y + a) := fun x y => by
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  simp only [h1, h2]
  refine ⟨fun h x y => ?_, fun h x y => ?_⟩
  · rw [h, add_assoc, ZModModule.add_self, add_zero]
  · rw [← h x (y + a), add_assoc y, ZModModule.add_self, add_zero]

/-- An operator commutes with a `z`-string exactly when its matrix vanishes between bit strings
with different parities on the pattern of the string. -/
theorem commute_pauliZString_iff_matrix (b : ι → ZMod 2)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    Commute (pauliZString b) O ↔ ∀ x y : ι → ZMod 2, b ⬝ᵥ x ≠ b ⬝ᵥ y →
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y = 0 := by
  have hZ : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (pauliZString b) =
      Matrix.diagonal fun x : ι → ZMod 2 => bitSign (b ⬝ᵥ x) :=
    StarAlgEquiv.symm_apply_apply _ _
  rw [Commute, SemiconjBy,
    ← (EquivLike.injective (Matrix.toEuclideanCLM (n := ι → ZMod 2) (𝕜 := ℂ)).symm).eq_iff,
    map_mul, map_mul, hZ, ← Matrix.ext_iff]
  set M := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine forall₂_congr fun x y => ?_
  rw [mul_comm (M x y)]
  rcases bit_eq_zero_or_one (b ⬝ᵥ x) with h | h <;>
    rcases bit_eq_zero_or_one (b ⬝ᵥ y) with h' | h' <;>
    simp [h, h', bitSign, eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero]

/-- An operator supported on `S` commutes with the strings whose patterns vanish on `S`. -/
theorem SupportedOn.commute_strings (h : SupportedOn S O) {t : ι → ZMod 2}
    (ht : ∀ i ∈ S, t i = 0) : Commute (pauliXString t) O ∧ Commute (pauliZString t) O := by
  obtain ⟨h0, h1⟩ := (supportedOn_iff S O).mp h
  refine ⟨(commute_pauliXString_iff_matrix t O).mpr fun x y => h1 x y t ht,
    (commute_pauliZString_iff_matrix t O).mpr fun x y hxy => h0 x y fun hout => hxy ?_⟩
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hi : i ∈ S
    · rw [ht i hi, zero_mul, zero_mul]
    · rw [hout i hi]

/-- An operator is supported on `S` exactly when it commutes with `σˣ` and `σᶻ` at every qubit
outside `S`. -/
theorem supportedOn_iff_commute (S : Finset ι)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    SupportedOn S O ↔ ∀ i ∉ S, Commute (pauliX i) O ∧ Commute (pauliZ i) O := by
  refine ⟨fun h i hi => ?_, fun h => ?_⟩
  · rw [pauliX_eq_pauliXString, pauliZ_eq_pauliZString]
    exact h.commute_strings fun j hj => Pi.single_eq_of_ne (fun e : j = i => hi (e ▸ hj)) _
  · rw [supportedOn_iff]
    refine ⟨fun x y hxy => ?_, fun x y t ht => ?_⟩
    · push Not at hxy
      obtain ⟨i, hi, hne⟩ := hxy
      have hz := (h i hi).2
      rw [pauliZ_eq_pauliZString, commute_pauliZString_iff_matrix] at hz
      exact hz x y (by rwa [single_dotProduct, single_dotProduct, one_mul, one_mul])
    · have hX : Commute (pauliXString t) O := by
        rw [← Finset.univ_sum_single t]
        refine Finset.sum_induction _ (fun s => Commute (pauliXString s) O) ?_ ?_ fun i _ => ?_
        · intro a b ha hb
          rw [← pauliXString_mul]
          exact ha.mul_left hb
        · rw [pauliXString_zero]; exact Commute.one_left O
        · rcases bit_eq_zero_or_one (t i) with h0 | h1
          · rw [h0, Pi.single_zero, pauliXString_zero]; exact Commute.one_left O
          · rw [h1, ← pauliX_eq_pauliXString]
            exact (h i fun hi => by rw [ht i hi] at h1; exact zero_ne_one h1).1
      exact (commute_pauliXString_iff_matrix t O).mp hX x y

/-- The sets supporting an operator are closed under intersection. -/
theorem SupportedOn.inter (hS : SupportedOn S O) (hT : SupportedOn T O) :
    SupportedOn (S ∩ T) O := by
  rw [supportedOn_iff_commute] at *
  intro i hi
  by_cases h : i ∈ S
  · exact hT i fun h' => hi (Finset.mem_inter.mpr ⟨h, h'⟩)
  · exact hS i h

/-- A sum of operators supported on `S` is supported on `S`. -/
theorem SupportedOn.add (hO : SupportedOn S O) (hO' : SupportedOn S O') :
    SupportedOn S (O + O') := by
  rw [supportedOn_iff_commute] at *
  exact fun i hi => ⟨(hO i hi).1.add_right (hO' i hi).1, (hO i hi).2.add_right (hO' i hi).2⟩

/-- A difference of operators supported on `S` is supported on `S`. -/
theorem SupportedOn.sub (hO : SupportedOn S O) (hO' : SupportedOn S O') :
    SupportedOn S (O - O') := by
  rw [supportedOn_iff_commute] at *
  exact fun i hi => ⟨(hO i hi).1.sub_right (hO' i hi).1, (hO i hi).2.sub_right (hO' i hi).2⟩

/-- A multiple of an operator supported on `S` is supported on `S`. -/
theorem SupportedOn.smul (hO : SupportedOn S O) (c : ℂ) : SupportedOn S (c • O) := by
  rw [supportedOn_iff_commute] at *
  exact fun i hi => ⟨(hO i hi).1.smul_right c, (hO i hi).2.smul_right c⟩

/-- A product of operators supported on `S` is supported on `S`. -/
theorem SupportedOn.mul_same (hO : SupportedOn S O) (hO' : SupportedOn S O') :
    SupportedOn S (O * O') := by
  simpa only [Finset.union_self] using hO.mul hO'

/-- A Pauli string is supported on `S` exactly when its flips and signs vanish outside `S`. -/
theorem supportedOn_pauliString_iff (S : Finset ι) (e z : ι → ZMod 2) :
    SupportedOn S (pauliString e z) ↔ ∀ i ∉ S, e i = 0 ∧ z i = 0 := by
  have hne : ∀ e' z' : ι → ZMod 2, pauliString e' z' ≠ 0 := fun e' z' h => by
    have := congrArg (fun A => A (EuclideanSpace.single 0 1)) h
    simp [pauliString_single] at this
  have key : ∀ (A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2))
      (t : ZMod 2),
      pauliString e z * A = bitSign t • (A * pauliString e z) → A * A = 1 →
      (Commute A (pauliString e z) ↔ t = 0) := by
    intro A t hA hA2
    refine ⟨fun hc => ?_, fun ht => ?_⟩
    · rcases bit_eq_zero_or_one t with h | h
      · exact h
      · rw [h, bitSign_one, hc.eq] at hA
        have h0 : pauliString e z * A = 0 := by
          have h2 : (2 : ℂ) • (pauliString e z * A) = 0 := by
            linear_combination (norm := module) hA
          exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
        exact absurd (by rw [← one_mul (pauliString e z), ← hA2, mul_assoc, hc.eq, h0, mul_zero])
          (hne e z)
    · rw [ht, bitSign_zero, one_smul] at hA
      exact hA.symm
  rw [supportedOn_iff_commute]
  refine forall₂_congr fun i _ => ?_
  rw [key _ _ (pauliString_mul_pauliX e z i) (pauliX_mul_self i),
    key _ _ (pauliString_mul_pauliZ e z i) (pauliZ_mul_self i)]
  exact and_comm

/-- An operator is supported on `S` exactly when `S` contains its support. -/
theorem supportedOn_iff_support_subset (S : Finset ι)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    SupportedOn S O ↔ support O ⊆ ↑S := by
  classical
  refine ⟨fun h x hx => hx S h, fun h => ?_⟩
  set F := (Finset.univ : Finset (Finset ι)).filter fun U => SupportedOn U O
  obtain ⟨m, hm, hmin⟩ := F.exists_min_image Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, supportedOn_univ O⟩⟩
  have hmO : SupportedOn m O := (Finset.mem_filter.mp hm).2
  refine hmO.mono fun x hx => h fun U hU => ?_
  have hle := hmin (m ∩ U) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmO.inter hU⟩)
  have heq : m ∩ U = m := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
  rw [← heq] at hx
  exact (Finset.mem_inter.mp hx).2

/-- The support of an operator supported on `S` has at most as many qubits as `S`. -/
theorem SupportedOn.ncard_support_le (h : SupportedOn S O) : (support O).ncard ≤ S.card := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard ((supportedOn_iff_support_subset S O).mp h) S.finite_toSet

/-- The operators supported on `S` are spanned by the Pauli strings that vanish outside `S`. -/
theorem SupportedOn.mem_span_pauliString (h : SupportedOn S O) :
    O ∈ Submodule.span ℂ {E | ∃ e z : ι → ZMod 2,
      (∀ i ∉ S, e i = 0 ∧ z i = 0) ∧ pauliString e z = E} := by
  induction S using Finset.induction_on generalizing O with
  | empty =>
    obtain ⟨c, rfl⟩ := (supportedOn_empty_iff O).mp h
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨0, 0, fun i _ => ⟨rfl, rfl⟩, pauliString_zero⟩
  | @insert j S hj ih =>
    set W := Submodule.span ℂ {E | ∃ e z : ι → ZMod 2,
      (∀ i ∉ insert j S, e i = 0 ∧ z i = 0) ∧ pauliString e z = E}
    have hS : ∀ B, SupportedOn S B → B ∈ W := fun B hB =>
      Submodule.span_mono (fun E hE => by
        obtain ⟨e, z, hez, rfl⟩ := hE
        exact ⟨e, z, fun i hi => hez i fun h' => hi (Finset.mem_insert_of_mem h'), rfl⟩) (ih hB)
    have hgen : ∀ a b : ι → ZMod 2, (∀ i ∉ insert j S, a i = 0 ∧ b i = 0) →
        ∀ B ∈ W, pauliString a b * B ∈ W := by
      intro a b hab B hB
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hB
      · rintro E ⟨e, z, hez, rfl⟩
        rw [pauliString_mul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, fun i hi => ?_, rfl⟩)
        simp [Pi.add_apply, (hab i hi).1, (hab i hi).2, (hez i hi).1, (hez i hi).2]
      · simp
      · intro x y _ _ hx hy
        rw [mul_add]
        exact add_mem hx hy
      · intro c x _ hx
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ _ hx
    have hsingle : ∀ i ∉ insert j S, (Pi.single j 1 : ι → ZMod 2) i = 0 := fun i hi =>
      Pi.single_eq_of_ne (fun e : i = j => hi (e ▸ Finset.mem_insert_self j S)) _
    have hX : SupportedOn (insert j S) (pauliX j) := by
      rw [pauliX_eq_pauliString, supportedOn_pauliString_iff]
      exact fun i hi => ⟨hsingle i hi, rfl⟩
    have hZ : SupportedOn (insert j S) (pauliZ j) := by
      rw [pauliZ_eq_pauliString, supportedOn_pauliString_iff]
      exact fun i hi => ⟨rfl, hsingle i hi⟩
    -- restricting to `S` an operator that commutes with both Pauli operators at `j`
    have hrestrict : ∀ B, SupportedOn (insert j S) B → Commute (pauliX j) B →
        Commute (pauliZ j) B → SupportedOn S B := fun B hB hx hz => by
      rw [supportedOn_iff_commute] at hB ⊢
      intro i hi
      by_cases hij : i = j
      · subst hij; exact ⟨hx, hz⟩
      · exact hB i fun h' => (Finset.mem_insert.mp h').elim hij hi
    -- an operator commuting with `σᶻ` at `j`
    have hcommZ : ∀ B, SupportedOn (insert j S) B → Commute (pauliZ j) B → B ∈ W := by
      intro B hB hz
      set B' := pauliX j * B * pauliX j
      have hB' : SupportedOn (insert j S) B' := (hX.mul_same hB).mul_same hX
      have hx2 := pauliX_mul_self (ι := ι) j
      have hz2 := pauliZ_mul_self (ι := ι) j
      have e1 : pauliZ j * pauliX j = (-1 : ℂ) • (pauliX j * pauliZ j) := by
        rw [pauliZ_eq_pauliString, pauliString_mul_pauliX, Pi.single_eq_same, bitSign_one]
      have e2 : pauliX j * pauliZ j = (-1 : ℂ) • (pauliZ j * pauliX j) := by
        rw [e1, smul_smul]
        norm_num
      have hzB' : Commute (pauliZ j) B' := by
        change pauliZ j * (pauliX j * B * pauliX j) = pauliX j * B * pauliX j * pauliZ j
        rw [← mul_assoc, ← mul_assoc, e1, smul_mul_assoc, smul_mul_assoc, mul_assoc (pauliX j) _ B,
          hz.eq, ← mul_assoc, mul_assoc (pauliX j * B) (pauliZ j), e1, mul_smul_comm, smul_smul,
          ← mul_assoc]
        norm_num
      have hxB : pauliX j * B' = B * pauliX j := by
        simp only [B', ← mul_assoc, hx2, one_mul]
      have hB'x : B' * pauliX j = pauliX j * B := by
        simp only [B', mul_assoc, hx2, mul_one]
      have hsum : Commute (pauliX j) (B + B') := by
        rw [Commute, SemiconjBy, mul_add, add_mul, hxB, hB'x, add_comm]
      have hdX : pauliX j * (B - B') = (-1 : ℂ) • ((B - B') * pauliX j) := by
        rw [mul_sub, sub_mul, hxB, hB'x]
        module
      have hdiff : Commute (pauliX j) (pauliZ j * (B - B')) := by
        rw [Commute, SemiconjBy, ← mul_assoc, e2, smul_mul_assoc, mul_assoc, hdX, mul_smul_comm,
          smul_smul, ← mul_assoc]
        norm_num
      have hdz : Commute (pauliZ j) (pauliZ j * (B - B')) :=
        (Commute.refl _).mul_right (hz.sub_right hzB')
      have m1 : B + B' ∈ W := hS _ (hrestrict _ (hB.add hB') hsum (hz.add_right hzB'))
      have m2 : pauliZ j * (B - B') ∈ W :=
        hS _ (hrestrict _ (hZ.mul_same (hB.sub hB')) hdiff hdz)
      have m3 : B - B' ∈ W := by
        have := hgen 0 (Pi.single j 1) (fun i hi => ⟨rfl, hsingle i hi⟩) _ m2
        rwa [← pauliZ_eq_pauliString, ← mul_assoc, hz2, one_mul] at this
      have e : B = (1 / 2 : ℂ) • ((B + B') + (B - B')) := by
        rw [add_add_sub_cancel, ← two_smul ℂ B, smul_smul]
        norm_num
      rw [e]
      exact W.smul_mem _ (add_mem m1 m3)
    set O' := pauliZ j * O * pauliZ j
    have hO' : SupportedOn (insert j S) O' := (hZ.mul_same h).mul_same hZ
    have hz2 := pauliZ_mul_self (ι := ι) j
    have hx2 := pauliX_mul_self (ι := ι) j
    have hzO : pauliZ j * O' = O * pauliZ j := by simp only [O', ← mul_assoc, hz2, one_mul]
    have hOz : O' * pauliZ j = pauliZ j * O := by simp only [O', mul_assoc, hz2, mul_one]
    have hsum : Commute (pauliZ j) (O + O') := by
      rw [Commute, SemiconjBy, mul_add, add_mul, hzO, hOz, add_comm]
    have hdiff : Commute (pauliZ j) (pauliX j * (O - O')) := by
      have e1 : pauliZ j * pauliX j = (-1 : ℂ) • (pauliX j * pauliZ j) := by
        rw [pauliZ_eq_pauliString, pauliString_mul_pauliX, Pi.single_eq_same, bitSign_one]
      have hdZ : pauliZ j * (O - O') = (-1 : ℂ) • ((O - O') * pauliZ j) := by
        rw [mul_sub, sub_mul, hzO, hOz]
        module
      rw [Commute, SemiconjBy, ← mul_assoc, e1, smul_mul_assoc, mul_assoc, hdZ, mul_smul_comm,
        smul_smul, ← mul_assoc]
      norm_num
    have m2 := hgen (Pi.single j 1) 0 (fun i hi => ⟨hsingle i hi, rfl⟩) _
      (hcommZ _ (hX.mul_same (h.sub hO')) hdiff)
    rw [← pauliX_eq_pauliString, ← mul_assoc, hx2, one_mul] at m2
    have e : O = (1 / 2 : ℂ) • ((O + O') + (O - O')) := by
      rw [add_add_sub_cancel, ← two_smul ℂ O, smul_smul]
      norm_num
    rw [e]
    exact W.smul_mem _ (add_mem (hcommZ _ (h.add hO') hsum) m2)

/-- Operators supported on disjoint sets of qubits commute. -/
theorem SupportedOn.commute_of_disjoint (hO : SupportedOn S O) (hO' : SupportedOn T O')
    (hST : Disjoint S T) : Commute O O' := by
  refine Submodule.span_induction ?_ (Commute.zero_right O)
    (fun x y _ _ hx hy => hx.add_right hy) (fun c x _ hx => hx.smul_right c)
    hO'.mem_span_pauliString
  rintro E ⟨e, z, hez, rfl⟩
  have he : ∀ i ∈ S, e i = 0 := fun i hi => (hez i (Finset.disjoint_left.mp hST hi)).1
  have hz : ∀ i ∈ S, z i = 0 := fun i hi => (hez i (Finset.disjoint_left.mp hST hi)).2
  exact ((hO.commute_strings he).1.mul_left (hO.commute_strings hz).2).symm

end Quantum
