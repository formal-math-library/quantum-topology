/-
The restricted quantum group of type A separates the elements of `O_q(SL_n)`.
-/
import Canon.Lemmas.QuantumMatrix.WordSpanSum
import Canon.Lemmas.VerlindeSL.TiltingModules.Elimination
import Canon.Lemmas.VerlindeSL.TiltingModules.Pairing
import Canon.Lemmas.VerlindeSL.TiltingModules.SortedWords

/-!
# The restricted quantum group separates the elements of `O_q(SL_n)`

At every unit `q` of a field of characteristic zero, a root of unity or not, the homomorphism from
`O_q(SL_(m+1))` to the functionals on the restricted quantum group of type `A_m` is injective.

`O_q(SL_(m+1))` is spanned by the sorted products of the entries `x_ab`, and it suffices to take
those whose contents, the matrices of the numbers of factors `x_ab`, differ by no multiple of the
identity.  The divided powers `E_j^(r)` and `F_j^(r)` act on the coefficients by moving `r` factors
from one column to a neighbouring one.  Applied to a combination of products, with `r` the least
number of factors `x_ab` that occurs, they replace these factors by those of the next column and
kill the products with more such factors, up to products that are killed later.  So one factor after
the other is moved to the diagonal, where the `K_i` and the binomial elements separate the weights.

## Main results

* `QuantumGroup.TypeAVector.isColumnShift_E`, `QuantumGroup.TypeAVector.isColumnShift_F`: the action
  of the divided powers on products of coefficients.
* `QuantumGroup.TypeAVector.separates_univ`: combinations of products are separated.
* `QuantumGroup.TypeAVector.toFunctional_injective`: the homomorphism is injective.
-/

open TensorProduct WithConv Bialgebra

noncomputable section

namespace QuantumGroup.TypeAVector

variable {m : ℕ} {k : Type*} [Field k] [Algebra ℚ k] (q : kˣ)

/-- Translation of a coefficient by `E_j`. -/
theorem translateRight_E_one_coord (j : Fin m) (a b : Fin (m + 1)) :
    translateRight k _ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA m)) k q j 1)
      (coord q a b) = if b = j.succ then coord q a j.castSucc else 0 := by
  rw [translateRight_coord, restrictedAction_E_single]
  split_ifs <;> simp [Pi.single_apply]

/-- Translation of a coefficient by `F_j`. -/
theorem translateRight_F_one_coord (j : Fin m) (a b : Fin (m + 1)) :
    translateRight k _ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA m)) k q j 1)
      (coord q a b) = if b = j.castSucc then coord q a j.succ else 0 := by
  rw [translateRight_coord, restrictedAction_F_single]
  split_ifs <;> simp [Pi.single_apply]

/-- The higher divided powers of `E_j` translate a coefficient to zero. -/
theorem translateRight_E_add_two_coord (j : Fin m) (r : ℕ) (a b : Fin (m + 1)) :
    translateRight k _ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA m)) k q j (r + 2))
      (coord q a b) = 0 := by
  rw [translateRight_coord, restrictedAction_E_eq_zero]
  simp

/-- The higher divided powers of `F_j` translate a coefficient to zero. -/
theorem translateRight_F_add_two_coord (j : Fin m) (r : ℕ) (a b : Fin (m + 1)) :
    translateRight k _ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA m)) k q j (r + 2))
      (coord q a b) = 0 := by
  rw [translateRight_coord, restrictedAction_F_eq_zero]
  simp

/-- Translation of a product with a coefficient by a divided power of `E_j`. -/
theorem translateRight_E_coord_mul (j : Fin m) (r : ℕ) (a b : Fin (m + 1))
    (f : WithConv (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA m)) k q →ₗ[k] k)) :
    translateRight k _ (RestrictedUq.E _ k q j (r + 1)) (coord q a b * f) =
      coord q a b * translateRight k _ (RestrictedUq.E _ k q j (r + 1)) f +
        if b = j.succ then ((q : k)⁻¹ ^ r) • (coord q a j.castSucc *
          translateRight k _ (RestrictedUq.K _ k q
            ((RootDatum.rootLattice (CartanDatum.typeA m)).root j))
              (translateRight k _ (RestrictedUq.E _ k q j r) f)) else 0 := by
  have h := (isRepHom_mul'_translateRight (k := k)
    (U := RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA m)) k q)).apply
      (RestrictedUq.E _ k q j (r + 1)) (coord q a b ⊗ₜ[k] f)
  rw [LinearMap.mul'_apply] at h
  rw [← h, RestrictedUq.tensorRep_E_tmul, map_sum, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero fun s _ => ?_]
  · rw [RestrictedUq.E_zero, map_one, zero_add, zero_add, translateRight_E_one_coord, zero_mul,
      pow_zero, pow_zero, map_one, Nat.sub_zero, Nat.add_sub_cancel, one_mul, pow_one, one_smul,
      Module.End.one_apply, Module.End.one_apply, LinearMap.mul'_apply, add_comm, map_smul,
      LinearMap.mul'_apply, show (CartanDatum.typeA m).d j = 1 from rfl, pow_one,
      Units.val_inv_eq_inv_val, ite_mul, zero_mul, smul_ite, smul_zero]
  · rw [translateRight_E_add_two_coord]
    simp

/-- Translation of a product with a coefficient by a divided power of `F_j`. -/
theorem translateRight_F_coord_mul (j : Fin m) (r : ℕ) (a b : Fin (m + 1))
    (f : WithConv (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA m)) k q →ₗ[k] k)) :
    ∃ u v : kˣ, translateRight k _ (RestrictedUq.F _ k q j (r + 1)) (coord q a b * f) =
      (u : k) • (coord q a b * translateRight k _ (RestrictedUq.F _ k q j (r + 1)) f) +
        if b = j.castSucc then (v : k) • (coord q a j.succ *
          translateRight k _ (RestrictedUq.F _ k q j r) f) else 0 := by
  have h := (isRepHom_mul'_translateRight (k := k)
    (U := RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA m)) k q)).apply
      (RestrictedUq.F _ k q j (r + 1)) (coord q a b ⊗ₜ[k] f)
  rw [LinearMap.mul'_apply] at h
  let z : kˣ := ((q ^ (CartanDatum.typeA m).d j) ^
    (CartanDatum.typeAWeight m (Pi.single b 1) j))⁻¹
  have hK : ∀ s n, translateRight k _ (RestrictedUq.F _ k q j s) (translateRight k _
      (RestrictedUq.K _ k q (-(RootDatum.rootLattice (CartanDatum.typeA m)).root j) ^ n)
        (coord q a b)) =
      ((z ^ n : kˣ) : k) • translateRight k _ (RestrictedUq.F _ k q j s) (coord q a b) :=
    fun s n => by
    rw [RestrictedUq.K_neg_root_pow_apply_of_mem_weightSpace (coord_mem_weightSpace q a b) j,
      map_smul, Units.val_pow_eq_pow_val]
  refine ⟨z ^ (r + 1), (q ^ r * z ^ r : kˣ), ?_⟩
  rw [← h, RestrictedUq.tensorRep_F_tmul, map_sum, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero fun s _ => ?_]
  · rw [hK, hK, RestrictedUq.F_zero, map_one, zero_add, zero_add, translateRight_F_one_coord,
      zero_mul, pow_zero, Nat.sub_zero, Nat.add_sub_cancel, one_mul, one_smul, Module.End.one_apply,
      map_smul, LinearMap.mul'_apply, LinearMap.mul'_apply, add_comm, smul_mul_assoc,
      smul_mul_assoc, show (CartanDatum.typeA m).d j = 1 from rfl, pow_one, smul_smul, ite_mul,
      zero_mul, smul_ite, smul_zero, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  · rw [hK, translateRight_F_add_two_coord]
    simp

/-- Translation by the divided powers of `E_j` moves letters from the column `j + 1` to `j`. -/
theorem isColumnShift_E (j : Fin m) :
    IsColumnShift k (fun p : Fin (m + 1) × Fin (m + 1) => coord q p.1 p.2) j.succ j.castSucc
      fun r w => translateRight k _
        (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA m)) k q j r)
          (w.map fun p => coord q p.1 p.2).prod where
  zero w := by rw [RestrictedUq.E_zero, map_one, Module.End.one_apply]
  nil r := by
    rw [List.map_nil, List.prod_nil, translateRight_one, RestrictedUq.counit_E,
      if_neg r.succ_ne_zero, zero_smul]
  cons_of_ne r a b w hb := ⟨1, by
    rw [List.map_cons, List.prod_cons, translateRight_E_coord_mul, if_neg hb, add_zero,
      Units.val_one, one_smul]⟩
  cons r a w := by
    obtain ⟨y, hy⟩ : ∃ y : kˣ, translateRight k _ (RestrictedUq.K _ k q
        ((RootDatum.rootLattice (CartanDatum.typeA m)).root j)) (translateRight k _
          (RestrictedUq.E _ k q j r) (w.map fun p => coord q p.1 p.2).prod) =
        (y : k) • translateRight k _ (RestrictedUq.E _ k q j r)
          (w.map fun p => coord q p.1 p.2).prod :=
      ⟨_, (RestrictedUq.E_apply_mem_weightSpace_add (prod_coord_mem_weightSpace q w) j r j).1⟩
    refine ⟨1, q⁻¹ ^ r * y, ?_⟩
    rw [List.map_cons, List.prod_cons, translateRight_E_coord_mul, if_pos rfl, hy, mul_smul_comm,
      smul_smul, Units.val_one, one_smul, ← Units.val_inv_eq_inv_val, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul]

/-- Translation by the divided powers of `F_j` moves letters from the column `j` to `j + 1`. -/
theorem isColumnShift_F (j : Fin m) :
    IsColumnShift k (fun p : Fin (m + 1) × Fin (m + 1) => coord q p.1 p.2) j.castSucc j.succ
      fun r w => translateRight k _
        (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA m)) k q j r)
          (w.map fun p => coord q p.1 p.2).prod where
  zero w := by rw [RestrictedUq.F_zero, map_one, Module.End.one_apply]
  nil r := by
    rw [List.map_nil, List.prod_nil, translateRight_one, RestrictedUq.counit_F,
      if_neg r.succ_ne_zero, zero_smul]
  cons_of_ne r a b w hb := by
    obtain ⟨u, v, h⟩ := translateRight_F_coord_mul q j r a b (w.map fun p => coord q p.1 p.2).prod
    exact ⟨u, by rw [List.map_cons, List.prod_cons, h, if_neg hb, add_zero]⟩
  cons r a w := by
    obtain ⟨u, v, h⟩ := translateRight_F_coord_mul q j r a j.castSucc
      (w.map fun p => coord q p.1 p.2).prod
    exact ⟨u, v, by rw [List.map_cons, List.prod_cons, h, if_pos rfl]⟩

/-- Two words with the same letters up to a multiple of the diagonal. -/
def SameContent (w w' : List (Fin (m + 1) × Fin (m + 1))) : Prop :=
  ∃ t : ℤ, ∀ a b, (w.count (a, b) : ℤ) - w'.count (a, b) = if a = b then t else 0

/-- The letters of a word in which one letter is replaced by another. -/
theorem count_map_replace {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α] {p₀ p₁ : α}
    (h : p₀ ≠ p₁) (w : List α) (x : α) : (w.map fun p => if p = p₀ then p₁ else p).count x =
      if x = p₀ then 0 else if x = p₁ then w.count p₁ + w.count p₀ else w.count x := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [List.map_cons, List.count_cons, ih]
    simp only [List.count_cons, beq_iff_eq]
    grind

/-- Replacing a letter that occurs in two words equally often by another keeps the difference of
their contents. -/
theorem SameContent.of_replace {p₀ p₁ : Fin (m + 1) × Fin (m + 1)} (h : p₀ ≠ p₁)
    {w w' : List (Fin (m + 1) × Fin (m + 1))} (hw : w.count p₀ = w'.count p₀)
    (hs : SameContent (w.map fun p => if p = p₀ then p₁ else p)
      (w'.map fun p => if p = p₀ then p₁ else p)) : SameContent w w' := by
  obtain ⟨t, ht⟩ := hs
  refine ⟨t, fun a b => ?_⟩
  have h1 := ht a b
  rw [count_map_replace h, count_map_replace h] at h1
  rw [← h1]
  by_cases h2 : (a, b) = p₀
  · rw [if_pos h2, if_pos h2, h2, hw, sub_self, sub_self]
  · rw [if_neg h2, if_neg h2]
    by_cases h3 : (a, b) = p₁
    · rw [if_pos h3, if_pos h3, h3, hw]
      push_cast
      ring
    · rw [if_neg h3, if_neg h3]

/-- Combinations of products along words with letters in `A` are separated by elements of the
quantum group that kill the products along words with a letter outside `A`. -/
def Separates (A : Set (Fin (m + 1) × Fin (m + 1))) : Prop :=
  ∀ (ι : Type) (S : Finset ι) (c : ι → k) (w : ι → List (Fin (m + 1) × Fin (m + 1))),
    S.Nonempty → (∀ s ∈ S, c s ≠ 0) → (∀ s ∈ S, ∀ p ∈ w s, p ∈ A) →
    (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ¬SameContent (w s) (w s')) →
    ∃ u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA m)) k q,
      (∀ f ∈ offSpan k (fun p : Fin (m + 1) × Fin (m + 1) => coord q p.1 p.2) A, f u = 0) ∧
        ∑ s ∈ S, c s * ((w s).map fun p => coord q p.1 p.2).prod u ≠ 0

variable {q}

/-- Letters of one column in one row can be removed from the set. -/
theorem Separates.of_diff {A : Set (Fin (m + 1) × Fin (m + 1))} {c c' a₀ : Fin (m + 1)}
    {D : ℕ → RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA m)) k q}
    (hD : IsColumnShift k (fun p : Fin (m + 1) × Fin (m + 1) => coord q p.1 p.2) c c'
      fun r w => translateRight k _ (D r) (w.map fun p => coord q p.1 p.2).prod)
    (hc : c ≠ c') (hA : ∀ a, (a, c') ∈ A → (a, c) ∈ A) (ha₀ : (a₀, c') ∈ A)
    (h : Separates q (A \ {(a₀, c)})) : Separates q A := by
  intro ι S x w hS hx hw hne
  have hp : (a₀, c) ≠ (a₀, c') := by simpa using hc
  obtain ⟨s₀, hs₀, hmin⟩ := S.exists_min_image (fun s => (w s).count (a₀, c)) hS
  set r := (w s₀).count (a₀, c)
  let S₀ := S.filter fun s => (w s).count (a₀, c) = r
  have key : ∀ s ∈ S₀, ∃ u : kˣ,
      translateRight k _ (D r) ((w s).map fun p => coord q p.1 p.2).prod -
        (u : k) • (((w s).map fun p => if p = (a₀, c) then (a₀, c') else p).map
          fun p => coord q p.1 p.2).prod ∈
        offSpan k (fun p : Fin (m + 1) × Fin (m + 1) => coord q p.1 p.2) (A \ {(a₀, c)}) :=
    fun s hs => by
      rw [← (Finset.mem_filter.1 hs).2]
      exact hD.exists_sub_mem_offSpan (by simp) (w s)
  choose! u hu using key
  obtain ⟨v, hv0, hv⟩ := h ι S₀ (fun s => x s * u s)
    (fun s => (w s).map fun p => if p = (a₀, c) then (a₀, c') else p)
    ⟨s₀, Finset.mem_filter.2 ⟨hs₀, rfl⟩⟩
    (fun s hs => mul_ne_zero (hx s (Finset.mem_filter.1 hs).1) (u s).ne_zero)
    (fun s hs p hp => by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      split_ifs with h1
      · exact ⟨ha₀, fun h => hc (Prod.mk.inj h).2.symm⟩
      · exact ⟨hw s (Finset.mem_filter.1 hs).1 p' hp', h1⟩)
    (fun s hs s' hs' hss h => hne s (Finset.mem_filter.1 hs).1 s' (Finset.mem_filter.1 hs').1 hss
      (h.of_replace hp ((Finset.mem_filter.1 hs).2.trans (Finset.mem_filter.1 hs').2.symm)))
  refine ⟨v * D r, fun f hf => ?_, ?_⟩
  · rw [← translateRight_apply]
    refine hv0 _ ?_
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨w, hw, rfl⟩ := hf
      exact hD.mem_offSpan hA a₀ r hw
    | zero => simp
    | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
    | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf
  · rw [← Finset.sum_filter_add_sum_filter_not S (fun s => (w s).count (a₀, c) = r),
      Finset.sum_eq_zero (s := S.filter fun s => ¬(w s).count (a₀, c) = r) fun s hs => ?_, add_zero]
    · convert hv using 2 with s hs
      rw [mul_assoc]
      exact congrArg _ (sub_eq_zero.1 (hv0 _ (hu s hs)))
    · have hlt := (hmin s (Finset.mem_filter.1 hs).1).lt_of_ne' (Finset.mem_filter.1 hs).2
      rw [← translateRight_apply, hv0 _ (hD.mem_offSpan_of_lt_count (by simp) hlt), mul_zero]

/-- The value at `1` of a product of coefficients. -/
theorem prod_coord_one (w : List (Fin (m + 1) × Fin (m + 1))) :
    (w.map fun p => coord q p.1 p.2).prod 1 =
      (w.map fun p => if p.1 = p.2 then (1 : k) else 0).prod := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [List.map_cons, List.prod_cons, convMul_one_apply, ih, coord_apply, map_one,
      Module.End.one_apply, Pi.single_apply, List.map_cons, List.prod_cons]

/-- The weight of a word in diagonal letters. -/
theorem sum_weight_eq {w : List (Fin (m + 1) × Fin (m + 1))} (hw : ∀ p ∈ w, p.1 = p.2) :
    (w.map fun p => CartanDatum.typeAWeight m (Pi.single p.2 1)).sum =
      CartanDatum.typeAWeight m fun b => (w.count (b, b) : ℤ) := by
  induction w with
  | nil => simp [← Pi.zero_def]
  | cons p w ih =>
    obtain ⟨a, b⟩ := p
    obtain rfl : a = b := hw _ List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih fun p hp => hw p (List.mem_cons_of_mem _ hp), ← map_add]
    congr 1
    funext b
    rw [List.count_cons, Pi.add_apply, Pi.single_apply]
    by_cases h : b = a
    · subst h
      simp [add_comm]
    · simp [h, Ne.symm h]

/-- Words in diagonal letters of the same weight have the same content. -/
theorem SameContent.of_sum_weight_eq {w w' : List (Fin (m + 1) × Fin (m + 1))}
    (hw : ∀ p ∈ w, p.1 = p.2) (hw' : ∀ p ∈ w', p.1 = p.2)
    (h : (w.map fun p => CartanDatum.typeAWeight m (Pi.single p.2 1)).sum =
      (w'.map fun p => CartanDatum.typeAWeight m (Pi.single p.2 1)).sum) : SameContent w w' := by
  rw [sum_weight_eq hw, sum_weight_eq hw'] at h
  refine ⟨(w.count (0, 0) : ℤ) - w'.count (0, 0), fun a b => ?_⟩
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    induction a using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hi := congrFun h i
      simp only [CartanDatum.typeAWeight_apply] at hi
      omega
  · rw [if_neg hab, List.count_eq_zero_of_not_mem fun h => hab (hw _ h),
      List.count_eq_zero_of_not_mem fun h => hab (hw' _ h), sub_self]

/-- Words in diagonal letters are separated by the torus. -/
theorem separates_diagonal : Separates q {p : Fin (m + 1) × Fin (m + 1) | p.1 = p.2} := by
  intro ι S x w hS hx hw hne
  let C := CartanDatum.typeA m
  let X : Fin m ⊕ Fin m × ℕ → RestrictedUq (RootDatum.rootLattice C) k q :=
    Sum.elim (fun i => RestrictedUq.K _ k q ((RootDatum.rootLattice C).root i))
      (fun p => RestrictedUq.kBinomial _ k q p.1 0 p.2)
  have hX : ∀ j, RestrictedUq.cartanOperator (translateRight k _) j = translateRight k _ (X j) := by
    rintro (i | ⟨i, t⟩) <;> rfl
  let C₀ := Algebra.adjoin k (Set.range X)
  have hwt : ∀ u ∈ C₀, ∀ y, ∀ f ∈ RestrictedUq.weightSpace (translateRight k _) y,
      ∃ c : k, translateRight k _ u f = c • f := by
    intro u hu y f hf
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨j, rfl⟩ := hu
      exact ⟨_, (hX j ▸ (RestrictedUq.mem_weightSpace_iff_cartanOperator _ y f).1 hf j :)⟩
    | algebraMap c => exact ⟨c, by rw [AlgHom.commutes, Module.algebraMap_end_apply]⟩
    | add u v _ _ hu hv =>
      obtain ⟨c, hc⟩ := hu
      obtain ⟨d, hd⟩ := hv
      exact ⟨c + d, by rw [map_add, LinearMap.add_apply, hc, hd, add_smul]⟩
    | mul u v _ _ hu hv =>
      obtain ⟨c, hc⟩ := hu
      obtain ⟨d, hd⟩ := hv
      exact ⟨d * c, by rw [map_mul, Module.End.mul_apply, hd, map_smul, hc, smul_smul]⟩
  obtain ⟨u, hu, hsum⟩ : ∃ u ∈ C₀,
      ∑ s ∈ S, x s * ((w s).map fun p => coord q p.1 p.2).prod u ≠ 0 := by
    by_contra! hcon
    let N : Submodule k (WithConv (RestrictedUq (RootDatum.rootLattice C) k q →ₗ[k] k)) :=
      { carrier := {f | ∀ u ∈ C₀, f u = 0}
        add_mem' := fun hf hg u hu => by simp [hf u hu, hg u hu]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c f hf u hu => by simp [hf u hu] }
    classical
    have h1 := Tilting.mem_of_sum_mem_of_separated N
      (RestrictedUq.cartanOperator (translateRight k _)) (fun j f hf u hu => by
        rw [hX, translateRight_apply]
        exact hf _ (mul_mem hu (Algebra.subset_adjoin ⟨j, rfl⟩)))
      (fun s : S => RestrictedUq.cartanCharacter C q
        ((w s).map fun p => CartanDatum.typeAWeight m (Pi.single p.2 1)).sum)
      (fun s s' hss => RestrictedUq.cartanCharacter_separated C q fun h =>
        hne s s.2 s' s'.2 (fun h => hss (Subtype.ext h))
          (.of_sum_weight_eq (hw s s.2) (hw s' s'.2) h)) Finset.univ
      (fun s => x s • ((w s).map fun p => coord q p.1 p.2).prod)
      (fun s _ j => (RestrictedUq.mem_weightSpace_iff_cartanOperator _ _ _).1
        (Submodule.smul_mem _ _ (prod_coord_mem_weightSpace q (w s))) j) (fun u hu => by
        rw [← hcon u hu, ← Finset.sum_coe_sort S]
        simp)
    obtain ⟨s, hs⟩ := hS
    have h2 : x s * ((w s).map fun p => coord q p.1 p.2).prod 1 = 0 :=
      h1 ⟨s, hs⟩ (Finset.mem_univ _) 1 (one_mem _)
    rw [prod_coord_one, List.prod_eq_one fun y hy => ?_, mul_one] at h2
    · exact hx s hs h2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact if_pos (hw s hs p hp)
  refine ⟨u, fun f hf => ?_, hsum⟩
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w, ⟨p, hp, hpA⟩, rfl⟩ := hf
    obtain ⟨c, hc⟩ := hwt u hu _ _ (prod_coord_mem_weightSpace q w)
    have h1 := congrFun (congrArg DFunLike.coe (congrArg WithConv.ofConv hc)) 1
    rw [translateRight_apply, one_mul] at h1
    rw [h1]
    change c • (w.map fun p => coord q p.1 p.2).prod 1 = 0
    rw [prod_coord_one, List.prod_eq_zero (List.mem_map.2 ⟨p, hp, if_neg hpA⟩), smul_zero]
  | zero => simp
  | add f g _ _ hf hg => simp [hf, hg]
  | smul c f _ hf => simp [hf]

/-- Words in letters on and below the diagonal are separated. -/
theorem separates_lower :
    Separates q {p : Fin (m + 1) × Fin (m + 1) | (p.2 : ℕ) ≤ (p.1 : ℕ)} := by
  let A : ℕ → ℕ → Set (Fin (m + 1) × Fin (m + 1)) := fun i j =>
    {p | (p.1 : ℕ) = (p.2 : ℕ) ∨
      ((p.2 : ℕ) < (p.1 : ℕ) ∧ ((p.1 : ℕ) < i ∨ ((p.1 : ℕ) = i ∧ j ≤ (p.2 : ℕ))))}
  have step : ∀ i j, i ≤ m → j < i → Separates q (A i (j + 1)) → Separates q (A i j) := by
    intro i j hi hj h
    let j' : Fin m := ⟨j, by omega⟩
    refine Separates.of_diff (a₀ := ⟨i, by omega⟩) (isColumnShift_F q j')
      Fin.castSucc_lt_succ.ne (fun a ha => ?_) ?_ ?_
    · simp only [A, Set.mem_ofPred_eq, j', Fin.val_castSucc, Fin.val_succ] at ha ⊢
      omega
    · simp only [A, Set.mem_ofPred_eq, j', Fin.val_succ, true_and]
      omega
    · convert h using 1
      ext ⟨a, b⟩
      simp only [A, Set.mem_sdiff, Set.mem_ofPred_eq, j', Set.mem_singleton_iff, Prod.mk.injEq,
        Fin.ext_iff, Fin.val_castSucc]
      omega
  have row : ∀ i, i ≤ m → Separates q (A i 0) := by
    intro i
    induction i with
    | zero =>
      intro _
      convert separates_diagonal (q := q) (m := m) using 1
      ext ⟨a, b⟩
      simp only [A, Set.mem_ofPred_eq, Fin.ext_iff]
      omega
    | succ i ih =>
      intro hi
      have h : ∀ d, d ≤ i + 1 → Separates q (A (i + 1) (i + 1 - d)) := by
        intro d
        induction d with
        | zero =>
          intro _
          convert ih (by omega) using 1
          ext ⟨a, b⟩
          simp only [A, Set.mem_ofPred_eq]
          omega
        | succ d ihd =>
          intro hd
          have h1 := ihd (by omega)
          rw [show i + 1 - d = i + 1 - (d + 1) + 1 by omega] at h1
          exact step _ _ hi (by omega) h1
      simpa using h (i + 1) le_rfl
  convert row m le_rfl using 1
  ext ⟨a, b⟩
  simp only [A, Set.mem_ofPred_eq]
  omega

/-- **All words are separated.** -/
theorem separates_univ : Separates q (Set.univ : Set (Fin (m + 1) × Fin (m + 1))) := by
  let A : ℕ → ℕ → Set (Fin (m + 1) × Fin (m + 1)) := fun i j =>
    {p | (p.2 : ℕ) ≤ (p.1 : ℕ) ∨ i < (p.1 : ℕ) ∨ ((p.1 : ℕ) = i ∧ (p.2 : ℕ) ≤ j)}
  have step : ∀ i j, i ≤ j → j < m → Separates q (A i j) → Separates q (A i (j + 1)) := by
    intro i j hi hj h
    let j' : Fin m := ⟨j, by omega⟩
    refine Separates.of_diff (a₀ := ⟨i, by omega⟩) (isColumnShift_E q j')
      Fin.castSucc_lt_succ.ne' (fun a ha => ?_) ?_ ?_
    · simp only [A, Set.mem_ofPred_eq, j', Fin.val_castSucc, Fin.val_succ] at ha ⊢
      omega
    · simp only [A, Set.mem_ofPred_eq, j', Fin.val_castSucc, true_and]
      omega
    · convert h using 1
      ext ⟨a, b⟩
      simp only [A, Set.mem_sdiff, Set.mem_ofPred_eq, j', Set.mem_singleton_iff, Prod.mk.injEq,
        Fin.ext_iff, Fin.val_succ]
      omega
  have row : ∀ d, d ≤ m → Separates q (A (m - d) m) := by
    intro d
    induction d with
    | zero =>
      intro _
      convert separates_lower (q := q) (m := m) using 1
      ext ⟨a, b⟩
      simp only [A, Set.mem_ofPred_eq]
      omega
    | succ d ih =>
      intro hd
      have h : ∀ j, m - (d + 1) ≤ j → j ≤ m → Separates q (A (m - (d + 1)) j) := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base =>
          intro _
          convert ih (by omega) using 1
          ext ⟨a, b⟩
          simp only [A, Set.mem_ofPred_eq]
          omega
        | succ j hj ihj => exact fun h => step _ _ hj (by omega) (ihj (by omega))
      exact h m (by omega) le_rfl
  convert row m le_rfl using 1
  ext ⟨a, b⟩
  simp only [A, Set.mem_ofPred_eq, Set.mem_univ, true_iff]
  omega

/-- The length of a word is the sum of the numbers of its letters. -/
theorem sum_count_eq_length (w : List (Fin (m + 1) × Fin (m + 1))) :
    ∑ a, ∑ b, w.count (a, b) = w.length := by
  induction w with
  | nil => simp
  | cons p w ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons, beq_iff_eq]
    rw [← Fintype.sum_prod_type' fun a b => if p = (a, b) then 1 else 0]
    simp

/-- Sorted words of the same content whose lengths differ by less than the rank are equal. -/
theorem SameContent.eq_of_isRowSorted {w w' : List (Fin (m + 1) × Fin (m + 1))}
    (h : SameContent w w') (hw : IsRowSorted w) (hw' : IsRowSorted w') {d : ℕ}
    (hd : d ≤ w.length) (hd' : d ≤ w'.length) (hm : w.length < d + (m + 1))
    (hm' : w'.length < d + (m + 1)) : w = w' := by
  obtain ⟨t, ht⟩ := h
  have hsum : (w.length : ℤ) - w'.length = (m + 1) * t := by
    rw [← sum_count_eq_length w, ← sum_count_eq_length w']
    push_cast
    simp only [← Finset.sum_sub_distrib, ht]
    simp
  obtain rfl : t = 0 := by
    rcases lt_trichotomy t 0 with h0 | h0 | h0
    · nlinarith
    · exact h0
    · nlinarith
  refine List.Perm.eq_of_pairwise (fun p p' _ _ h h' => ?_) hw hw'
    (List.perm_iff_count.2 fun p => ?_)
  · ext <;> omega
  · have := ht p.1 p.2
    simp only [ite_self, Prod.mk.eta] at this
    omega

/-- **The restricted quantum group separates the elements of `O_q(SL_(m+1))`**, at every unit. -/
theorem toFunctional_injective : Function.Injective (toFunctional (m := m) q) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨s, b, hb, rfl⟩ := OqSL.exists_eq_sum_wordSpan (n := m + 1) (Nat.succ_pos m) a
  let P : List (Fin (m + 1) × Fin (m + 1)) → (OqSL k q (m + 1)).1 :=
    fun w => (w.map fun p => OqSL.x p.1 p.2).prod
  have hspan : ∑ r, OqM.toOqSL (b r) ∈ Submodule.span k (P '' {w | IsRowSorted w ∧
      (m + 1) * s ≤ w.length ∧ w.length < (m + 1) * s + (m + 1)}) := by
    refine Submodule.sum_mem _ fun r _ => ?_
    have h := hb r
    rw [OqM.degree_eq_span_mono] at h
    refine (Submodule.map_span_le OqM.toOqSL.toLinearMap _ _).2 ?_ ⟨_, h, rfl⟩
    rintro _ ⟨⟨I, J⟩, rfl⟩
    have h1 : OqM.toOqSL (OqM.mono I J : OqM k q (m + 1)) = P (List.ofFn fun i => (I i, J i)) := by
      simp [P, OqM.mono, map_list_prod, List.map_ofFn, Function.comp_def]
    change OqM.toOqSL (OqM.mono I J : OqM k q (m + 1)) ∈ _
    rw [h1]
    refine Submodule.span_mono ?_ (OqSL.isQMatrix_x.prod_mem_span_sorted _)
    rintro _ ⟨v, hv, hlen, rfl⟩
    rw [List.length_ofFn] at hlen
    exact ⟨v, ⟨hv, by omega, by omega⟩, rfl⟩
  obtain ⟨l, hl, hla⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1 hspan
  rw [← hla] at ha ⊢
  rcases l.support.eq_empty_or_nonempty with h0 | h0
  · rw [Finsupp.support_eq_empty.1 h0, map_zero]
  · have hl' := (Finsupp.mem_supported k l).1 hl
    obtain ⟨u, -, hu⟩ := separates_univ (q := q) (m := m) _ l.support l id h0
      (fun w hw => Finsupp.mem_support_iff.1 hw) (fun _ _ _ _ => trivial)
      fun w hw w' hw' hne h => hne (h.eq_of_isRowSorted (hl' hw).1 (hl' hw').1 (hl' hw).2.1
        (hl' hw').2.1 (hl' hw).2.2 (hl' hw').2.2)
    refine absurd ?_ hu
    have h1 := congrFun (congrArg DFunLike.coe (congrArg WithConv.ofConv ha)) u
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h1
    refine Eq.trans ?_ h1
    have h2 : ∀ w, toFunctional q (P w) = (w.map fun p => coord q p.1 p.2).prod := fun w => by
      simp [P, map_list_prod, List.map_map, Function.comp_def]
    simp only [map_smul, h2, WithConv.ofConv_sum, WithConv.ofConv_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, id_eq]

end QuantumGroup.TypeAVector

end
