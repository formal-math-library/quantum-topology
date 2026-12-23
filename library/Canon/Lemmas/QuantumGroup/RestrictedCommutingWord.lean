/-
The product formula for the R-matrix of the restricted quantum group along the two words of two
orthogonal indices.
-/
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.QuantumGroup.RestrictedRMatrix
import Canon.Lemmas.Tilting.TypeOneDecomposition
import Canon.Lemmas.RootSystem.BraidRelation
import Canon.Lemmas.RootSystem.ReducedWord

/-!
# The product formula along the two words of two orthogonal indices

Let `i ≠ j` be two indices of a Cartan datum with `a i j = 0`, and let `ρ`, `σ` be two modules of
the restricted quantum group at a unit of a field.  No finiteness is asked of the modules.

* `QuantumGroup.RestrictedUq.commute_coordProj_weightProj`: the sum of the weight projections
  with a prescribed `i`-th coordinate commutes with every operator that moves weight vectors to
  weight vectors without changing the `i`-th coordinate of the weight.
* `QuantumGroup.RestrictedUq.braidConjugate_singleton_E`,
  `QuantumGroup.RestrictedUq.braidConjugate_singleton_F`: conjugation by the braid element of
  `i` multiplies the divided powers of `E_j` and `F_j` by its value at the identity; the root
  vectors of the second letter of the word `i j` are the generators of `j` when the braid
  element of `i` has the inverse that the formula writes.
* `QuantumGroup.RestrictedUq.rMatrixAlong_pair_eq`: the product formula along the word `i j` is
  the diagonal factor times the factors of the generators of `i` and of `j`.
* `QuantumGroup.RestrictedUq.rMatrixAlong_pair_comm`,
  `QuantumGroup.RestrictedUq.rMatrix_pair_comm`: the product formula, and the R-matrix, along the
  words `i j` and `j i` are equal.
* `QuantumGroup.CartanDatum.isLongestWord_iff_of_cartan_eq_zero`: for a Cartan datum on two
  orthogonal indices, type `A₁ × A₁`, the reduced words of the longest element are the two words
  `0 1` and `1 0`; `QuantumGroup.RestrictedUq.rMatrix_eq_of_isLongestWord_of_cartan_eq_zero`:
  there the R-matrix is the same along all of them.
-/

namespace QuantumGroup

section General

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {I : Type*}

/-- Lusztig's braid element commutes with every element that commutes with the divided powers
and the projections it is made of. -/
theorem commute_braidElt (v : kˣ) (e f : ℕ → A) (P : ℤ → A) (Y : A)
    (he : ∀ t, Commute (e t) Y) (hf : ∀ t, Commute (f t) Y) (hP : ∀ n, Commute (P n) Y) :
    Commute (braidElt v e f P) Y := by
  unfold braidElt
  refine finsum_induction (fun z => Commute z Y) (Commute.zero_left Y)
    (fun _ _ => Commute.add_left) fun x => ?_
  unfold braidTerm
  exact ((((he _).mul_left (hf _)).mul_left (he _)).mul_left (hP _)).smul_left _

/-- Conjugation by the braid elements along a one-letter word multiplies an element that commutes
with the braid element by the value of the conjugation at `1`. -/
theorem braidConj_singleton_of_commute (v : I → kˣ) (e f : I → ℕ → A) (P : (I → ℤ) → A) (i : I)
    (Y : A) (hY : Commute (braidElt (v i) (e i) (f i) (coordProj P i)) Y) :
    braidConj v e f P [i] Y = Y * braidConj v e f P [i] 1 := by
  change braidElt (v i) (e i) (f i) (coordProj P i) * Y *
      braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) =
    Y * (braidElt (v i) (e i) (f i) (coordProj P i) * 1 *
      braidElt (v i)⁻¹ (f i) (e i) fun n => coordProj P i (-n))
  rw [hY.eq, mul_one, mul_assoc]

/-- Two `finsum`s commute when their terms do. -/
theorem commute_finsum {M : Type*} [Semiring M] {α β : Sort*} (f : α → M) (g : β → M)
    (h : ∀ a b, Commute (f a) (g b)) : Commute (∑ᶠ a, f a) (∑ᶠ b, g b) :=
  finsum_induction (fun z => Commute z (∑ᶠ b, g b)) (Commute.zero_left _)
    (fun _ _ => Commute.add_left) fun a =>
      finsum_induction (fun z => Commute (f a) z) (Commute.zero_right _)
        (fun _ _ => Commute.add_right) fun b => h a b

/-- The product of the list of the values of a function on the positions of a two-letter word. -/
theorem prod_ofFn_pair {M : Type*} [Monoid M] {α : Type*} (a b : α)
    (f : Fin [a, b].length → M) :
    (List.ofFn f).prod = f ⟨0, Nat.succ_pos 1⟩ * f ⟨1, Nat.lt_succ_self 1⟩ := by
  change (List.ofFn (n := 2) f).prod = _
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one]
  rfl

end General

namespace RestrictedUq

open TensorProduct

section CoordProj

variable {I : Type*} {C : CartanDatum I}

/-- A module of the restricted quantum group one of whose weight projections is not zero is the
sum of its weight spaces. -/
theorem isTypeOne_of_weightProj_ne_zero {B : Type*} [CommRing B] {ζ : Bˣ} {V : Type*}
    [AddCommGroup V] [Module B V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) {x : I → ℤ}
    (h : weightProj ρ x ≠ 0) : IsTypeOne ρ := by
  rw [weightProj] at h
  split_ifs at h with hc
  · refine eq_top_iff.2 ?_
    rw [← hc.sup_eq_top]
    exact sup_le (le_iSup (weightSpace ρ) x) (iSup_le fun y => le_iSup (weightSpace ρ) y.1)
  · exact absurd rfl h

variable {k : Type*} [Field k] {ζ : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)

open Classical in
/-- On a module of type 1 over a field, the sum of the weight projections with `i`-th
coordinate `n` fixes the vectors whose weight has `i`-th coordinate `n` and kills the other
weight vectors, or it is zero: the latter when infinitely many weights with that coordinate
occur. -/
theorem exists_coordProj_weightProj_apply (hρ : IsTypeOne ρ) (i : I) (n : ℤ) :
    ∃ p : Prop, ∀ (y : I → ℤ) (u : V), u ∈ weightSpace ρ y →
      coordProj (weightProj ρ) i n u = if p ∧ y i = n then u else 0 := by
  by_cases hfin : ({μ : I → ℤ | μ i = n} ∩ Function.support (weightProj ρ)).Finite
  · refine ⟨True, fun y u hu => ?_⟩
    have hP : ∀ μ, weightProj ρ μ u = if μ = y then u else 0 := by
      intro μ
      split_ifs with h
      · rw [h]
        exact weightProj_apply_of_mem ρ (hρ.isCompl_weightSpace y) hu
      · exact weightProj_apply_of_mem_of_ne ρ (Ne.symm h) hu
    rw [coordProj, ← finsum_mem_inter_support, finsum_mem_eq_finite_toFinset_sum _ hfin,
      LinearMap.sum_apply]
    simp only [hP, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Function.mem_support, true_and]
    by_cases hy : y i = n
    · by_cases h0 : weightProj ρ y = 0
      · have hu0 : u = 0 := by
          rw [← weightProj_apply_of_mem ρ (hρ.isCompl_weightSpace y) hu, h0,
            LinearMap.zero_apply]
        simp [hu0]
      · simp [hy, h0]
    · simp [hy]
  · refine ⟨False, fun y u _ => ?_⟩
    rw [coordProj, finsum_mem_eq_zero_of_infinite hfin, LinearMap.zero_apply]
    simp

/-- Over a field, the sum of the weight projections with a prescribed `i`-th coordinate commutes
with every operator that sends the vectors of each weight `x` to vectors of a weight `φ x` with
the same `i`-th coordinate. -/
theorem commute_coordProj_weightProj (i : I) (n : ℤ) (X : Module.End k V)
    (φ : (I → ℤ) → I → ℤ) (hφ : ∀ x, φ x i = x i)
    (hX : ∀ x, ∀ v ∈ weightSpace ρ x, X v ∈ weightSpace ρ (φ x)) :
    Commute (coordProj (weightProj ρ) i n) X := by
  classical
  by_cases hρ : IsTypeOne ρ
  · obtain ⟨p, hp⟩ := exists_coordProj_weightProj_apply ρ hρ i n
    refine hρ.ext fun x v hv => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, hp _ _ (hX x v hv), hp x v hv, hφ]
    split_ifs
    · rfl
    · rw [map_zero]
  · have h0 : ∀ μ, weightProj ρ μ = 0 := fun μ =>
      by_contra fun h => hρ (isTypeOne_of_weightProj_ne_zero ρ h)
    have hz : coordProj (weightProj ρ) i n = 0 := by
      simp [coordProj, h0]
    rw [hz]
    exact Commute.zero_left X

/-- Over a field, the sum of the weight projections with a prescribed `i`-th coordinate commutes
with the divided powers of `E_j` when `a i j = 0`. -/
theorem commute_coordProj_E {i j : I} (h0 : C.cartan i j = 0) (n : ℤ) (t : ℕ) :
    Commute (coordProj (weightProj ρ) i n) (ρ (E (RootDatum.rootLattice C) k ζ j t)) :=
  commute_coordProj_weightProj ρ i n _ (fun x l => x l + C.cartan l j * (t : ℤ))
    (fun x => by simp [h0]) fun _ _ hv => E_apply_mem_weightSpace_add hv j t

/-- Over a field, the sum of the weight projections with a prescribed `i`-th coordinate commutes
with the divided powers of `F_j` when `a i j = 0`. -/
theorem commute_coordProj_F {i j : I} (h0 : C.cartan i j = 0) (n : ℤ) (t : ℕ) :
    Commute (coordProj (weightProj ρ) i n) (ρ (F (RootDatum.rootLattice C) k ζ j t)) :=
  commute_coordProj_weightProj ρ i n _ (fun x l => x l - C.cartan l j * (t : ℤ))
    (fun x => by simp [h0]) fun _ _ hv => F_apply_mem_weightSpace_sub hv j t

end CoordProj

section Pair

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type*} [Field k]
  (s : kˣ)
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V)
  (σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W)

/-- For `i ≠ j` with `a i j = 0`, conjugation by the braid element of `i` multiplies the divided
powers of `E_j` by its value at the identity. -/
theorem braidConjugate_singleton_E {i j : I} (hij : i ≠ j) (h0 : C.cartan i j = 0) (t : ℕ) :
    braidConjugate C s ρ [i] (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) j t)) =
      ρ (E (RootDatum.rootLattice C) k (s ^ C.index) j t) * braidConjugate C s ρ [i] 1 :=
  braidConj_singleton_of_commute _ _ _ _ i _ (commute_braidElt _ _ _ _ _
    (fun a => (commute_E_E _ k _ hij h0 a t).map ρ)
    (fun a => ((commute_E_F _ k _ hij.symm t a).map ρ).symm)
    fun n => commute_coordProj_E ρ h0 n t)

/-- For `i ≠ j` with `a i j = 0`, conjugation by the braid element of `i` multiplies the divided
powers of `F_j` by its value at the identity. -/
theorem braidConjugate_singleton_F {i j : I} (hij : i ≠ j) (h0 : C.cartan i j = 0) (t : ℕ) :
    braidConjugate C s ρ [i] (ρ (F (RootDatum.rootLattice C) k (s ^ C.index) j t)) =
      ρ (F (RootDatum.rootLattice C) k (s ^ C.index) j t) * braidConjugate C s ρ [i] 1 :=
  braidConj_singleton_of_commute _ _ _ _ i _ (commute_braidElt _ _ _ _ _
    (fun a => (commute_E_F _ k _ hij a t).map ρ)
    (fun a => (commute_F_F _ k _ hij h0 a t).map ρ)
    fun n => commute_coordProj_F ρ h0 n t)

/-- The product formula along the word `i j` of two indices `i ≠ j` with `a i j = 0`, for two
modules on which conjugation by the braid element of `i` fixes the identity: the diagonal factor
times the factor of the generators `E_i^(t) ⊗ F_i^(t)` times the factor of the generators
`E_j^(t) ⊗ F_j^(t)`.  The root vectors of the second letter are the generators of `j`. -/
theorem rMatrixAlong_pair_eq {i j : I} (hij : i ≠ j) (h0 : C.cartan i j = 0)
    (hρ : braidConjugate C s ρ [i] 1 = 1) (hσ : braidConjugate C s σ [i] 1 = 1) :
    rMatrixAlong C s ρ σ [i, j] =
      (∑ᶠ x : (I → ℤ) × (I → ℤ), ((s ^ C.scaledWeightForm x.1 x.2 : kˣ) : k) •
        (weightProj ρ x.1 ⊗ₜ[k] weightProj σ x.2)) *
      ((∑ᶠ t : ℕ, (((qRoot C s i ^ (t * (t + 1) / 2) : kˣ) : k) *
          (1 - ((qRoot C s i ^ (-2 : ℤ) : kˣ) : k)) ^ t * qFactorial (qRoot C s i) t) •
        (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i t) ⊗ₜ[k]
          σ (F (RootDatum.rootLattice C) k (s ^ C.index) i t))) *
      ∑ᶠ t : ℕ, (((qRoot C s j ^ (t * (t + 1) / 2) : kˣ) : k) *
          (1 - ((qRoot C s j ^ (-2 : ℤ) : kˣ) : k)) ^ t * qFactorial (qRoot C s j) t) •
        (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) j t) ⊗ₜ[k]
          σ (F (RootDatum.rootLattice C) k (s ^ C.index) j t))) := by
  rw [rMatrixAlong, prod_ofFn_pair]
  congr 2
  refine finsum_congr fun t => ?_
  change _ • (braidConjugate C s ρ [i] (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) j t)) ⊗ₜ[k]
    braidConjugate C s σ [i] (σ (F (RootDatum.rootLattice C) k (s ^ C.index) j t))) = _
  rw [braidConjugate_singleton_E C s ρ hij h0, braidConjugate_singleton_F C s σ hij h0, hρ, hσ,
    mul_one, mul_one]
  rfl

/-- The factors of the generators of two indices `i ≠ j` with `a i j = 0` in the product formula
commute. -/
theorem commute_generatorFactor {i j : I} (hij : i ≠ j) (h0 : C.cartan i j = 0)
    (c c' : ℕ → k) :
    Commute
      (∑ᶠ t : ℕ, c t • (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i t) ⊗ₜ[k]
        σ (F (RootDatum.rootLattice C) k (s ^ C.index) i t)))
      (∑ᶠ t : ℕ, c' t • (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) j t) ⊗ₜ[k]
        σ (F (RootDatum.rootLattice C) k (s ^ C.index) j t))) := by
  refine commute_finsum _ _ fun a b => Commute.smul_left (Commute.smul_right ?_ _) _
  rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, ((commute_E_E _ k _ hij h0 a b).map ρ).eq,
    ((commute_F_F _ k _ hij h0 a b).map σ).eq]

/-- The product formula along the words `i j` and `j i` of two indices `i ≠ j` with `a i j = 0`
gives the same element, for every pair of modules over a field on which conjugation by the braid
elements of `i` and of `j` fixes the identity. -/
theorem rMatrixAlong_pair_comm {i j : I} (hij : i ≠ j) (h0 : C.cartan i j = 0)
    (hρi : braidConjugate C s ρ [i] 1 = 1) (hρj : braidConjugate C s ρ [j] 1 = 1)
    (hσi : braidConjugate C s σ [i] 1 = 1) (hσj : braidConjugate C s σ [j] 1 = 1) :
    rMatrixAlong C s ρ σ [i, j] = rMatrixAlong C s ρ σ [j, i] := by
  rw [rMatrixAlong_pair_eq C s ρ σ hij h0 hρi hσi,
    rMatrixAlong_pair_eq C s ρ σ hij.symm (C.cartan_eq_zero_symm h0) hρj hσj,
    (commute_generatorFactor C s ρ σ hij h0 _ _).eq]

/-- The R-matrix along the words `i j` and `j i` of two indices `i ≠ j` with `a i j = 0` is the
same element, for every pair of modules over a field on which conjugation by the braid elements
of `i` and of `j` fixes the identity. -/
theorem rMatrix_pair_comm {i j : I} (hij : i ≠ j) (h0 : C.cartan i j = 0)
    (hρi : braidConjugate C s ρ [i] 1 = 1) (hρj : braidConjugate C s ρ [j] 1 = 1)
    (hσi : braidConjugate C s σ [i] 1 = 1) (hσj : braidConjugate C s σ [j] 1 = 1) :
    rMatrix C s ρ σ [i, j] = rMatrix C s ρ σ [j, i] := by
  have hiff : C.IsLongestWord [i, j] ↔ C.IsLongestWord [j, i] := by
    have hprod : C.wordProd [i, j] = C.wordProd [j, i] := by
      refine AddMonoidHom.ext fun μ => ?_
      simp only [CartanDatum.wordProd_cons, CartanDatum.wordProd_nil, AddMonoidHom.comp_apply,
        AddMonoidHom.id_apply]
      exact C.rootLatticeReflection_braid_two h0 μ
    have hred : ∀ a b : I, C.wordProd [a, b] = C.wordProd [b, a] →
        C.IsReducedWord [a, b] → C.IsReducedWord [b, a] := fun a b h hr w' hw' =>
      hr w' (hw'.trans h.symm)
    exact ⟨fun h => ⟨hred i j hprod h.1, h.2⟩, fun h => ⟨hred j i hprod.symm h.1, h.2⟩⟩
  by_cases hw : C.IsLongestWord [i, j]
  · rw [rMatrix_eq_rMatrixAlong s ρ σ hw, rMatrix_eq_rMatrixAlong s ρ σ (hiff.1 hw),
      rMatrixAlong_pair_comm C s ρ σ hij h0 hρi hρj hσi hσj]
  · rw [rMatrix_of_not_isLongestWord s ρ σ hw,
      rMatrix_of_not_isLongestWord s ρ σ fun h => hw (hiff.2 h)]

end Pair

end RestrictedUq

namespace CartanDatum

open RankTwo in
/-- For a Cartan datum on two indices with `a 0 1 = 0`, that is of type `A₁ × A₁` with any
symmetrizers, the reduced words of the longest element of the Weyl group are the two words `0 1`
and `1 0`. -/
theorem isLongestWord_iff_of_cartan_eq_zero (C : CartanDatum (Fin 2)) (h : C.cartan 0 1 = 0)
    (w : List (Fin 2)) : C.IsLongestWord w ↔ w = [0, 1] ∨ w = [1, 0] := by
  have h' : C.cartan 1 0 = 0 := C.cartan_eq_zero_symm h
  have hev : ∀ (w : List (Fin 2)) (p : ℤ × ℤ), evalWord C w p =
      w.foldr (fun i p => if i = 0 then (-p.1, p.2) else (p.1, -p.2)) p := by
    intro w p
    simp only [evalWord, h, h', mul_zero, sub_zero]
  have h01 : C.IsLongestWord [0, 1] := by
    refine isLongestWord_of_forall _ _ (isReducedWord_of_forall _ _ ?_) ?_
    · simp only [hev]
      decide
    · simp only [hev]
      decide
  have h10 : C.IsLongestWord [1, 0] := by
    refine isLongestWord_of_forall _ _ (isReducedWord_of_forall _ _ ?_) ?_
    · simp only [hev]
      decide
    · simp only [hev]
      decide
  constructor
  · intro hw
    have hlen : w.length = 2 := le_antisymm (h01.2 w hw.1) (hw.2 [0, 1] h01.1)
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
    have hab : a ≠ b := by
      rintro rfl
      exact C.not_isReducedWord_of_adjacent [] a [] hw.1
    have key : ∀ a b : Fin 2, a ≠ b → ([a, b] = [0, 1] ∨ [a, b] = [1, 0]) := by decide
    exact key a b hab
  · rintro (rfl | rfl)
    · exact h01
    · exact h10

end CartanDatum

namespace RestrictedUq

open TensorProduct

/-- In type `A₁ × A₁`, for a Cartan datum on two indices with `a 0 1 = 0` and any symmetrizers,
the R-matrix does not depend on the reduced word of the longest element of the Weyl group: along
the two such words it is the same element, for every pair of modules over a field on which
conjugation by the braid element of each index fixes the identity, at every unit `s`. -/
theorem rMatrix_eq_of_isLongestWord_of_cartan_eq_zero (C : CartanDatum (Fin 2))
    (h : C.cartan 0 1 = 0) {k : Type*} [Field k] (s : kˣ) {V W : Type*} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V)
    (σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W)
    (hρ : ∀ i, braidConjugate C s ρ [i] 1 = 1) (hσ : ∀ i, braidConjugate C s σ [i] 1 = 1)
    {w w' : List (Fin 2)} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    rMatrix C s ρ σ w = rMatrix C s ρ σ w' := by
  have h01 : rMatrix C s ρ σ [0, 1] = rMatrix C s ρ σ [1, 0] :=
    rMatrix_pair_comm C s ρ σ (by decide) h (hρ 0) (hρ 1) (hσ 0) (hσ 1)
  rcases (C.isLongestWord_iff_of_cartan_eq_zero h w).1 hw with rfl | rfl <;>
    rcases (C.isLongestWord_iff_of_cartan_eq_zero h w').1 hw' with rfl | rfl
  · rfl
  · exact h01
  · exact h01.symm
  · rfl

end RestrictedUq

end QuantumGroup
