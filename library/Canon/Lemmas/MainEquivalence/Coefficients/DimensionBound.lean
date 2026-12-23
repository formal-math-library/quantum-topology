import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Dimensions and de Rham cohomology

Let `∂₁, …, ∂ₙ` be commuting operators on a complex of modules over polynomials in `x₁, …, xₙ` that
differentiate the polynomials. If the cohomology of the complex in each degree `i` has dimension at
most `i - e`, in the sense that each class is killed by a nonzero polynomial in the `x` of any set
of more than `i - e` variables, then the elements killed by all `∂ᵢ` have no cohomology in degrees
below `e + n`.

## Main results

* `DimensionBound.IsKilled.kernel`: the effect of one operator.
* `DimensionBound.exists_eq_d`: the vanishing.
-/

namespace MvPolynomial

variable {k σ : Type*} [CommRing k] [IsDomain k] [CharZero k]

/-- Derivatives lower the degree, until the variable does not occur. -/
theorem exists_of_pderiv {p : MvPolynomial σ k} (hp : p ≠ 0) (i : σ) {C : MvPolynomial σ k → Prop}
    (hC : ∀ q, C q → C (pderiv i q)) (h : C p) :
    ∃ q, q ≠ 0 ∧ i ∉ q.vars ∧ q.vars ⊆ p.vars ∧ C q := by
  classical
  induction hn : degreeOf i p using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  by_cases hi : i ∈ p.vars
  · obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support i).1 hi
    have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 him)))
    have h₀ : pderiv i p ≠ 0 := fun h₀ => by
      have := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
      rw [h₀, coeff_zero, hm'] at this
      exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) this.symm
    have hs {m : σ →₀ ℕ} (hm : m ∈ (pderiv i p).support) : m + Finsupp.single i 1 ∈ p.support := by
      rw [mem_support_iff, coeff_pderiv] at hm
      exact mem_support_iff.2 (left_ne_zero_of_mul hm)
    have hv : (pderiv i p).vars ⊆ p.vars := fun j hj => by
      obtain ⟨m, hm, hj⟩ := (mem_vars_iff_mem_support j).1 hj
      exact (mem_vars_iff_mem_support j).2 ⟨_, hs hm, Finsupp.mem_support_iff.2 (by
        have := Finsupp.mem_support_iff.1 hj
        rw [Finsupp.add_apply]
        omega)⟩
    have hlt : degreeOf i (pderiv i p) < n := by
      have hpos : 0 < degreeOf i p :=
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 him)).trans_le (monomial_le_degreeOf i hm)
      rw [← hn, degreeOf_lt_iff hpos]
      intro m hm
      have := monomial_le_degreeOf i (hs hm)
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
      omega
    obtain ⟨q, hq, hiq, hqv, hCq⟩ := ih _ hlt h₀ (hC p h) rfl
    exact ⟨q, hq, hiq, hqv.trans hv, hCq⟩
  · exact ⟨p, hp, hi, subset_rfl, h⟩

end MvPolynomial

namespace DimensionBound

variable {D : Type*} [Ring D] {I : ℤ → Type*} [∀ i, AddCommGroup (I i)] [∀ i, Module D (I i)]
  (d : ∀ i j, I i →ₗ[D] I j)

/-- Each class of degree `i` of a subcomplex is killed by an element of `S`. -/
def IsKilled (N : ∀ i, AddSubgroup (I i)) (S : Set D) (i : ℤ) : Prop :=
  ∀ v ∈ N i, (∀ j, d i j v = 0) → ∃ p ∈ S, ∃ u ∈ N (i - 1), d (i - 1) i u = p • v

/-- The elements that an operator kills. -/
def kernel (N : ∀ i, AddSubgroup (I i)) (a : D) (i : ℤ) : AddSubgroup (I i) :=
  N i ⊓ (DistribSMul.toAddMonoidHom (I i) a).ker

theorem mem_kernel {N : ∀ i, AddSubgroup (I i)} {a : D} {i : ℤ} {v : I i} :
    v ∈ kernel N a i ↔ v ∈ N i ∧ a • v = 0 :=
  Iff.rfl

variable {d} {N : ∀ i, AddSubgroup (I i)} {S : Set D} {a : D} {i : ℤ}

/-- **One operator**: the classes of the elements that it kills. -/
theorem IsKilled.kernel (hd₀ : ∀ i j, i + 1 ≠ j → d i j = 0)
    (hd : ∀ h i j u, d i j (d h i u) = 0) (hN : ∀ i j, ∀ v ∈ N i, d i j v ∈ N j)
    (hS : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S) (hSN : ∀ p ∈ S, ∀ i, ∀ v ∈ N i, p • v ∈ N i)
    (ha : ∀ p ∈ S, Commute a p) (haN : ∀ i, ∀ v ∈ N i, a • v ∈ N i)
    (hsurj : ∀ i, ∀ w ∈ N i, ∃ w' ∈ N i, a • w' = w)
    (h : ∀ v ∈ N i, (∀ j, d i j v = 0) → a • v = 0 →
      ∃ p ∈ S, ∃ u ∈ N (i - 1), d (i - 1) i u = p • v) (h' : IsKilled d N S (i - 1)) :
    IsKilled d (kernel N a) S i := by
  rintro v ⟨hv, hav : a • v = 0⟩ hdv
  obtain ⟨p, hp, u, hu, hup⟩ := h v hv hdv hav
  obtain ⟨q, hq, w, hw, hwq⟩ := h' (a • u) (haN _ u hu) fun j => by
    by_cases hj : i - 1 + 1 = j
    · obtain rfl : i = j := (sub_add_cancel i 1).symm.trans hj
      rw [map_smul, hup, smul_smul, (ha p hp).eq, mul_smul, hav, smul_zero]
    · rw [hd₀ _ _ hj, LinearMap.zero_apply]
  obtain ⟨w', hw', rfl⟩ := hsurj _ w hw
  refine ⟨q * p, hS q hq p hp, q • u - d _ _ w', 
    ⟨show _ ∈ N (i - 1) from sub_mem (hSN q hq _ u hu) (hN _ _ w' hw'), ?_⟩, ?_⟩
  · change a • (q • u - d _ _ w') = 0
    rw [smul_sub, smul_smul, (ha q hq).eq, mul_smul, ← hwq, map_smul, sub_self]
  · rw [map_sub, map_smul, hup, hd, sub_zero, mul_smul]

section Coordinates

open MvPolynomial

variable {k σ : Type*} [Field k] [CharZero k] (x : MvPolynomial σ k →+* D)

/-- The nonzero polynomials in some of the variables. -/
def polynomials (T : Finset σ) : Set D :=
  {q | ∃ p : MvPolynomial σ k, p ≠ 0 ∧ p.vars ⊆ T ∧ x p = q}

variable (N) in
/-- The elements that some of the operators kill. -/
def kernels (a : σ → D) (U : Finset σ) (i : ℤ) : AddSubgroup (I i) where
  carrier := {v | v ∈ N i ∧ ∀ j ∈ U, a j • v = 0}
  zero_mem' := ⟨zero_mem _, fun j _ => smul_zero _⟩
  add_mem' hv hw := ⟨add_mem hv.1 hw.1, fun j hj => by
    rw [smul_add, hv.2 j hj, hw.2 j hj, add_zero]⟩
  neg_mem' hv := ⟨neg_mem hv.1, fun j hj => by rw [smul_neg, hv.2 j hj, neg_zero]⟩

variable {x} {a : σ → D} {e : ℤ}

theorem isKilled_kernels (hd₀ : ∀ i j, i + 1 ≠ j → d i j = 0)
    (hd : ∀ h i j u, d i j (d h i u) = 0) (hN : ∀ i j, ∀ v ∈ N i, d i j v ∈ N j)
    (hxN : ∀ p i, ∀ v ∈ N i, x p • v ∈ N i) (haN : ∀ l i, ∀ v ∈ N i, a l • v ∈ N i)
    (ha : ∀ i j, Commute (a i) (a j)) (hax : ∀ i p, a i * x p = x p * a i + x (pderiv i p))
    (hsurj : ∀ (U : Finset σ), ∀ m ∉ U, ∀ i, ∀ w ∈ kernels N a U i, ∃ w' ∈ kernels N a U i,
      a m • w' = w)
    (h : ∀ (i : ℤ) (T : Finset σ), i < e + T.card → IsKilled d N (polynomials x T) i)
    (U : Finset σ) (i : ℤ) (T : Finset σ) (hT : Disjoint T U) (hi : i < e + T.card + U.card) :
    IsKilled d (kernels N a U) (polynomials x T) i := by
  classical
  induction U using Finset.induction_on generalizing i T with
  | empty =>
    have e₀ : kernels N a ∅ = N := funext fun i => AddSubgroup.ext fun v =>
      ⟨fun hv => hv.1, fun hv => ⟨hv, by simp⟩⟩
    rw [e₀]
    exact h i T (by simpa using hi)
  | insert m U hm ih =>
    have e₁ : kernels N a (insert m U) = kernel (kernels N a U) (a m) := funext fun i =>
      AddSubgroup.ext fun v => ⟨fun hv => ⟨⟨hv.1, fun j hj => hv.2 j (Finset.mem_insert_of_mem hj)⟩,
        hv.2 m (Finset.mem_insert_self m U)⟩, fun hv => ⟨hv.1.1, fun j hj =>
          (Finset.mem_insert.1 hj).elim (fun h => h ▸ hv.2) (hv.1.2 j)⟩⟩
    rw [e₁]
    rw [Finset.disjoint_insert_right] at hT
    rw [Finset.card_insert_of_notMem hm] at hi
    have hcomm {l : σ} {p : MvPolynomial σ k} (hl : l ∉ p.vars) : Commute (a l) (x p) := by
      rw [Commute, SemiconjBy, hax, pderiv_eq_zero_of_notMem_vars hl, map_zero, add_zero]
    refine IsKilled.kernel hd₀ hd ?_ ?_ ?_ ?_ ?_ (hsurj U m hm) ?_ ?_
    · exact fun i j v hv => ⟨hN i j v hv.1, fun l hl => by rw [← map_smul, hv.2 l hl, map_zero]⟩
    · rintro _ ⟨p, hp, hpT, rfl⟩ _ ⟨q, hq, hqT, rfl⟩
      exact ⟨p * q, mul_ne_zero hp hq, (vars_mul p q).trans (Finset.union_subset hpT hqT),
        map_mul x p q⟩
    · rintro _ ⟨p, hp, hpT, rfl⟩ i v hv
      refine ⟨hxN p i v hv.1, fun l hl => ?_⟩
      rw [smul_smul, (hcomm fun h => Finset.disjoint_left.1 hT.2 (hpT h) hl).eq, mul_smul,
        hv.2 l hl, smul_zero]
    · rintro _ ⟨p, hp, hpT, rfl⟩
      exact hcomm fun h => hT.1 (hpT h)
    · exact fun i v hv => ⟨haN m i v hv.1, fun l hl => by
        rw [smul_smul, (ha l m).eq, mul_smul, hv.2 l hl, smul_zero]⟩
    · intro v hv hdv hav
      obtain ⟨_, ⟨p, hp, hpT, rfl⟩, u, hu, hup⟩ := ih i (insert m T)
        (Finset.disjoint_insert_left.2 ⟨hm, hT.2⟩)
        (by rw [Finset.card_insert_of_notMem hT.1]; push_cast at hi ⊢; omega) v hv hdv
      obtain ⟨q, hq, hmq, hqv, w, hw, hwq⟩ := exists_of_pderiv hp m
        (C := fun q => ∃ u ∈ kernels N a U (i - 1), d (i - 1) i u = x q • v)
        (fun q ⟨u, hu, huq⟩ => ⟨a m • u, ⟨haN m _ u hu.1, fun l hl => by
          rw [smul_smul, (ha l m).eq, mul_smul, hu.2 l hl, smul_zero]⟩, by
          rw [map_smul, huq, smul_smul, hax, add_smul, mul_smul, hav, smul_zero, zero_add]⟩)
        ⟨u, hu, hup⟩
      refine ⟨x q, ⟨q, hq, fun j hj => ?_, rfl⟩, w, hw, hwq⟩
      exact (Finset.mem_insert.1 (hpT (hqv hj))).resolve_left fun h => hmq (h ▸ hj)
    · exact ih (i - 1) T hT.2 (by push_cast at hi; omega)

/-- **The dimension bound for de Rham cohomology.** -/
theorem exists_eq_d [Fintype σ] (hd₀ : ∀ i j, i + 1 ≠ j → d i j = 0)
    (hd : ∀ h i j u, d i j (d h i u) = 0) (hN : ∀ i j, ∀ v ∈ N i, d i j v ∈ N j)
    (hxN : ∀ p i, ∀ v ∈ N i, x p • v ∈ N i) (haN : ∀ l i, ∀ v ∈ N i, a l • v ∈ N i)
    (ha : ∀ i j, Commute (a i) (a j)) (hax : ∀ i p, a i * x p = x p * a i + x (pderiv i p))
    (hsurj : ∀ (U : Finset σ), ∀ m ∉ U, ∀ i, ∀ w ∈ kernels N a U i, ∃ w' ∈ kernels N a U i,
      a m • w' = w)
    (h : ∀ (i : ℤ) (T : Finset σ), i < e + T.card → IsKilled d N (polynomials x T) i)
    {i : ℤ} (hi : i < e + Fintype.card σ) {v : I i} (hv : v ∈ N i) (hdv : ∀ j, d i j v = 0)
    (hav : ∀ l, a l • v = 0) : ∃ u ∈ N (i - 1), (∀ l, a l • u = 0) ∧ d (i - 1) i u = v := by
  obtain ⟨_, ⟨p, hp, hpT, rfl⟩, u, hu, hup⟩ := isKilled_kernels hd₀ hd hN hxN haN ha hax hsurj h
    Finset.univ i ∅ (Finset.disjoint_empty_left _) (by simpa using hi) v ⟨hv, fun l _ => hav l⟩ hdv
  rw [vars_eq_empty_iff_eq_C.1 (Finset.subset_empty.1 hpT)] at hp hup
  refine ⟨x (C (coeff 0 p)⁻¹) • u, hxN _ _ u hu.1, fun l => ?_, ?_⟩
  · rw [smul_smul, hax, pderiv_C, map_zero, add_zero, mul_smul, hu.2 l (Finset.mem_univ l),
      smul_zero]
  · rw [map_smul, hup, smul_smul, ← map_mul, ← C_mul,
      inv_mul_cancel₀ fun h => hp (by rw [h, C_0]), C_1, map_one, one_smul]

end Coordinates

end DimensionBound
