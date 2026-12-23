import Canon.Lemmas.RingTheory.FittingMatrix
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Orders of direct sums

The zeroth elementary ideal of a block diagonal matrix is the product of the zeroth elementary
ideals of the blocks (`Matrix.elementaryIdeal_zero_fromBlocks`): a maximal minor of the block
diagonal matrix vanishes unless it takes as many rows from the first block as the first block has
columns (`Matrix.det_eq_zero_of_card_ne`), and then it is, up to sign, the product of a maximal
minor of each block.

Hence, over a domain with greatest common divisors, orders multiply on direct sums
(`Module.IsOrderB.prod`), and the order of a direct sum of `k` copies of a module is the `k`-th
power of its order (`Module.IsOrderB.pi_fin`, `Module.IsOrderB.pi_const`).
-/

namespace Matrix

variable {R : Type*} [CommRing R] {m m' n n' : Type*}

/-- A square matrix with rows and columns indexed by a sum type, each of whose rows vanishes on
one of the two kinds of columns, has determinant zero unless as many rows vanish on the columns
of the second kind as there are columns of the first kind: multiplying the rows of the first sort
by `x` is the same as multiplying the columns of the first kind by `x`. -/
theorem det_eq_zero_of_card_ne [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (C : Matrix (n ⊕ n') (n ⊕ n') R) (p : n ⊕ n' → Prop) [DecidablePred p]
    (h₁ : ∀ i, p i → ∀ j, C i (Sum.inr j) = 0) (h₂ : ∀ i, ¬ p i → ∀ j, C i (Sum.inl j) = 0)
    (hcard : Fintype.card {i // p i} ≠ Fintype.card n) : C.det = 0 := by
  classical
  let Dr : n ⊕ n' → Polynomial R := fun i => if p i then Polynomial.X else 1
  let Dc : n ⊕ n' → Polynomial R := fun j => if j.isLeft then Polynomial.X else 1
  have hmul : diagonal Dr * C.map Polynomial.C = C.map Polynomial.C * diagonal Dc := by
    refine Matrix.ext fun i j => ?_
    rw [diagonal_mul, mul_diagonal, map_apply]
    by_cases hi : p i
    · rcases j with j | j
      · simp only [Dr, Dc, hi, if_true, Sum.isLeft_inl]
        rw [mul_comm]
      · simp [Dr, Dc, hi, h₁ i hi j]
    · rcases j with j | j
      · simp [Dr, Dc, hi, h₂ i hi j]
      · simp [Dr, Dc, hi]
  have hdet := congrArg det hmul
  rw [det_mul, det_mul, det_diagonal, det_diagonal] at hdet
  have hr : ∏ i, Dr i = Polynomial.X ^ Fintype.card {i // p i} := by
    simp only [Dr]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Fintype.card_subtype]
  have hc : ∏ j, Dc j = Polynomial.X ^ Fintype.card n := by
    simp [Dc, Fintype.prod_sum_type]
  have hC : (C.map Polynomial.C).det = Polynomial.C C.det :=
    (RingHom.map_det Polynomial.C C).symm
  rw [hr, hc, hC] at hdet
  have h3 := congrArg (fun q => Polynomial.coeff q (Fintype.card {i // p i})) hdet
  simp only [Polynomial.coeff_X_pow_mul', le_refl, if_true, Nat.sub_self, Polynomial.coeff_C_zero,
    Polynomial.coeff_C_mul_X_pow] at h3
  rw [if_neg hcard] at h3
  exact h3

variable [Fintype n] [Fintype n']

/-- The determinant of the square matrix formed by choosing a row of `A` for every column lies in
the zeroth elementary ideal. -/
theorem det_submatrix_id_mem_elementaryIdeal_zero [DecidableEq n] (A : Matrix m n R) (f : n → m) :
    (A.submatrix f id).det ∈ A.elementaryIdeal 0 := by
  let u : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have h1 : A.submatrix f id = (A.submatrix (f ∘ u) u).submatrix u.symm u.symm := by
    ext i j
    simp [submatrix_apply]
  rw [h1, det_submatrix_equiv_self]
  exact det_submatrix_mem_elementaryIdeal_of_eq (by omega) A _ _

/-- Every maximal minor of a block diagonal matrix lies in the product of the zeroth elementary
ideals of the two blocks. -/
theorem elementaryIdeal_zero_fromBlocks_le (A : Matrix m n R) (A' : Matrix m' n' R) :
    (fromBlocks A 0 0 A').elementaryIdeal 0 ≤ A.elementaryIdeal 0 * A'.elementaryIdeal 0 := by
  classical
  refine elementaryIdeal_le_of_forall 0 _ _ fun r hr f g => ?_
  by_cases hg : Function.Injective g
  swap
  · rw [det_submatrix_eq_zero_of_not_injective_right _ f g hg]
    exact Submodule.zero_mem _
  have hcard : Fintype.card (Fin r) = Fintype.card (n ⊕ n') := by
    rw [Fintype.card_fin, hr, Nat.sub_zero]
  let Gq : Fin r ≃ n ⊕ n' :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, hcard⟩)
  set f' : n ⊕ n' → m ⊕ m' := f ∘ Gq.symm with hf'
  set C : Matrix (n ⊕ n') (n ⊕ n') R := (fromBlocks A 0 0 A').submatrix f' id with hC
  have h1 : (fromBlocks A 0 0 A').submatrix f g = C.submatrix Gq Gq := by
    ext i j
    simp [hC, hf', submatrix_apply, Gq]
  rw [h1, det_submatrix_equiv_self]
  have hC₁ : ∀ i, (f' i).isLeft → ∀ j, C i (Sum.inr j) = 0 := by
    intro i hi j
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.1 hi
    simp [hC, submatrix_apply, ha]
  have hC₂ : ∀ i, ¬ (f' i).isLeft → ∀ j, C i (Sum.inl j) = 0 := by
    intro i hi j
    obtain ⟨a, ha⟩ := Sum.isRight_iff.1 (Sum.not_isLeft.1 hi)
    simp [hC, submatrix_apply, ha]
  by_cases hS : Fintype.card {i // (f' i).isLeft} = Fintype.card n
  swap
  · rw [det_eq_zero_of_card_ne C (fun i => (f' i).isLeft) hC₁ hC₂ hS]
    exact Submodule.zero_mem _
  have hS' : Fintype.card {i // ¬ (f' i).isLeft} = Fintype.card n' := by
    have h := Fintype.card_subtype_compl (fun i => ((f' i).isLeft : Prop))
    rw [hS, Fintype.card_sum] at h
    omega
  let e₁ : n ≃ {i // (f' i).isLeft} := (Fintype.equivOfCardEq hS).symm
  let e₂ : n' ≃ {i // ¬ (f' i).isLeft} := (Fintype.equivOfCardEq hS').symm
  let ρ : n ⊕ n' ≃ n ⊕ n' :=
    (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl fun i => ((f' i).isLeft : Prop))
  let f₁ : n → m := fun a => (f' (e₁ a)).getLeft (e₁ a).2
  let f₂ : n' → m' := fun b => (f' (e₂ b)).getRight (Sum.not_isLeft.1 (e₂ b).2)
  have h2 : C.submatrix ρ id = fromBlocks (A.submatrix f₁ id) 0 0 (A'.submatrix f₂ id) := by
    ext i j
    rcases i with a | b
    · have ha : f' (ρ (Sum.inl a)) = Sum.inl (f₁ a) := by
        simp [ρ, f₁]
      rcases j with j | j <;> simp [hC, submatrix_apply, ha]
    · have hb : f' (ρ (Sum.inr b)) = Sum.inr (f₂ b) := by
        simp [ρ, f₂]
      rcases j with j | j <;> simp [hC, submatrix_apply, hb]
  have h3 := det_permute ρ C
  rw [h2, det_fromBlocks_zero₂₁] at h3
  have h4 : C.det
      = (Equiv.Perm.sign ρ : ℤ) * ((A.submatrix f₁ id).det * (A'.submatrix f₂ id).det) := by
    rw [h3, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [h4]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul
    (det_submatrix_id_mem_elementaryIdeal_zero A f₁)
    (det_submatrix_id_mem_elementaryIdeal_zero A' f₂))

/-- The product of a maximal minor of `A` and a maximal minor of `A'` is a maximal minor of the
block diagonal matrix. -/
theorem elementaryIdeal_zero_mul_le_fromBlocks (A : Matrix m n R) (A' : Matrix m' n' R) :
    A.elementaryIdeal 0 * A'.elementaryIdeal 0 ≤ (fromBlocks A 0 0 A').elementaryIdeal 0 := by
  classical
  rw [elementaryIdeal, elementaryIdeal, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, ⟨f, g, rfl⟩, _, ⟨f', g', rfl⟩, rfl⟩
  have h1 : (A.submatrix f g).det * (A'.submatrix f' g').det
      = ((fromBlocks A 0 0 A').submatrix (Sum.map f f') (Sum.map g g')).det := by
    rw [← det_fromBlocks_zero₂₁ (A.submatrix f g) 0 (A'.submatrix f' g')]
    congr 1
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [submatrix_apply]
  let u : Fin (Fintype.card n - 0 + (Fintype.card n' - 0)) ≃
      Fin (Fintype.card n - 0) ⊕ Fin (Fintype.card n' - 0) := finSumFinEquiv.symm
  change (A.submatrix f g).det * (A'.submatrix f' g').det ∈ _
  rw [h1, ← det_submatrix_equiv_self u]
  exact det_submatrix_mem_elementaryIdeal_of_eq (by rw [Fintype.card_sum]; omega) _ _ _

/-- The zeroth elementary ideal of a block diagonal matrix is the product of the zeroth
elementary ideals of the blocks. -/
theorem elementaryIdeal_zero_fromBlocks (A : Matrix m n R) (A' : Matrix m' n' R) :
    (fromBlocks A 0 0 A').elementaryIdeal 0 = A.elementaryIdeal 0 * A'.elementaryIdeal 0 :=
  le_antisymm (elementaryIdeal_zero_fromBlocks_le A A')
    (elementaryIdeal_zero_mul_le_fromBlocks A A')

end Matrix
namespace Module

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- An element divides all maximal minors of all presentation matrices of a product `M × N`
exactly when the principal ideal it generates contains the product of the zeroth elementary
ideals of relation matrices of `M` and of `N`. -/
theorem dvdMinors_prod_iff_of_surjective {m m' n n' : Type*} [Finite m] [Finite m'] [Fintype n]
    [Fintype n'] (A : Matrix m n R) (A' : Matrix m' n' R) (π : (n → R) →ₗ[R] M)
    (π' : (n' → R) →ₗ[R] N) (hπ : Function.Surjective π) (hπ' : Function.Surjective π')
    (hker : LinearMap.ker π = Submodule.span R (Set.range A))
    (hker' : LinearMap.ker π' = Submodule.span R (Set.range A')) (d : R) :
    DvdMinors R (M × N) d ↔ A.elementaryIdeal 0 * A'.elementaryIdeal 0 ≤ Ideal.span {d} := by
  rw [← Matrix.elementaryIdeal_zero_fromBlocks]
  let e := LinearEquiv.sumArrowLequivProdArrow n n' R R
  refine dvdMinors_iff_elementaryIdeal_le_of_surjective (Matrix.fromBlocks A 0 0 A')
    ((π.prodMap π') ∘ₗ e.toLinearMap) ((Prod.map_surjective.2 ⟨hπ, hπ'⟩).comp e.surjective) ?_ d
  have hrange : Set.range (Matrix.fromBlocks A 0 0 A')
      = e.symm '' (LinearMap.inl R (n → R) (n' → R) '' Set.range A ∪
        LinearMap.inr R (n → R) (n' → R) '' Set.range A') := by
    ext v
    constructor
    · rintro ⟨i | i, rfl⟩
      · refine ⟨(A i, 0), Or.inl ⟨A i, ⟨i, rfl⟩, rfl⟩, ?_⟩
        funext j
        rcases j with j | j <;> rfl
      · refine ⟨(0, A' i), Or.inr ⟨A' i, ⟨i, rfl⟩, rfl⟩, ?_⟩
        funext j
        rcases j with j | j <;> rfl
    · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
      · refine ⟨Sum.inl i, ?_⟩
        funext j
        rcases j with j | j <;> rfl
      · refine ⟨Sum.inr i, ?_⟩
        funext j
        rcases j with j | j <;> rfl
  rw [LinearMap.ker_comp, LinearMap.ker_prodMap, hker, hker', ← LinearMap.span_inl_union_inr,
    hrange]
  have h := Submodule.map_equiv_eq_comap_symm e.symm (Submodule.span R
    (LinearMap.inl R (n → R) (n' → R) '' Set.range A ∪
      LinearMap.inr R (n → R) (n' → R) '' Set.range A'))
  rw [LinearEquiv.symm_symm] at h
  rw [← h, Submodule.map_span]
  rfl

/-- In a domain with greatest common divisors, let `d'` be a greatest common divisor of the
elements of an ideal `J`. If `e` divides `x b` for every `b` in `J`, then `e` divides `x d'`. -/
theorem dvd_mul_of_forall_mem_dvd_mul [IsDomain R] [IsGCDMonoid R] {J : Ideal R} {d' : R}
    (hJ : ∀ e : R, J ≤ Ideal.span {e} → e ∣ d') {e x : R} (h : ∀ b ∈ J, e ∣ x * b) :
    e ∣ x * d' := by
  obtain ⟨_⟩ := ‹IsGCDMonoid R›
  set g : R := gcd e x with hg
  by_cases hg0 : g = 0
  · obtain ⟨he, hx⟩ := (gcd_eq_zero_iff e x).1 hg0
    rw [he, hx, zero_mul]
  · obtain ⟨e₁, he₁⟩ : g ∣ e := gcd_dvd_left e x
    have h1 : e₁ ∣ d' := by
      refine hJ e₁ fun b hb => Ideal.mem_span_singleton.2 ?_
      have h2 : g * e₁ ∣ g * b := by
        rw [← he₁]
        exact dvd_gcd_mul_of_dvd_mul (h b hb)
      exact (mul_dvd_mul_iff_left hg0).1 h2
    rw [he₁]
    exact mul_dvd_mul (gcd_dvd_right e x) h1

/-- A factor of a finitely presented product is finitely presented. -/
theorem finitePresentation_of_prod (h : Module.FinitePresentation R (M × N)) :
    Module.FinitePresentation R M := by
  have hN : Module.Finite R N :=
    Module.Finite.of_surjective (LinearMap.snd R M N) LinearMap.snd_surjective
  refine Module.finitePresentation_of_surjective (LinearMap.fst R M N) LinearMap.fst_surjective ?_
  rw [LinearMap.ker_fst, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

/-- **Orders multiply on direct sums.** Over a domain with greatest common divisors, for instance
a unique factorisation domain, the product of an order of `M` and an order of `N` is an order of
`M × N`. -/
theorem IsOrderB.prod [IsDomain R] [IsGCDMonoid R] {d d' : R} (hd : IsOrderB R M d)
    (hd' : IsOrderB R N d') : IsOrderB R (M × N) (d * d') := by
  by_cases hM : ∃ (s r : ℕ) (P : Matrix (Fin s) (Fin r) R), IsPresentationMatrix R M P
  swap
  · have h0 : d = 0 := zero_dvd_iff.1 (hd.2 0 fun s r P hP => absurd ⟨s, r, P, hP⟩ hM)
    rw [h0, zero_mul]
    exact isOrder_zero_of_not_finitePresentation fun hfp =>
      hM (exists_isPresentationMatrix_iff.2 (finitePresentation_of_prod hfp))
  by_cases hN : ∃ (s r : ℕ) (P : Matrix (Fin s) (Fin r) R), IsPresentationMatrix R N P
  swap
  · have h0 : d' = 0 := zero_dvd_iff.1 (hd'.2 0 fun s r P hP => absurd ⟨s, r, P, hP⟩ hN)
    rw [h0, mul_zero]
    refine isOrder_zero_of_not_finitePresentation fun hfp => hN ?_
    have : Module.FinitePresentation R (N × M) :=
      Module.FinitePresentation.of_equiv (LinearEquiv.prodComm R M N)
    exact exists_isPresentationMatrix_iff.2 (finitePresentation_of_prod this)
  obtain ⟨s, r, P, p, hp, hkerP⟩ := hM
  obtain ⟨s', r', P', p', hp', hkerP'⟩ := hN
  have hk : LinearMap.ker p = Submodule.span R (Set.range P.transpose) := by
    rw [hkerP, Matrix.range_mulVecLin]
    rfl
  have hk' : LinearMap.ker p' = Submodule.span R (Set.range P'.transpose) := by
    rw [hkerP', Matrix.range_mulVecLin]
    rfl
  have key := dvdMinors_prod_iff_of_surjective P.transpose P'.transpose p p' hp hp' hk hk'
  have hA := dvdMinors_iff_elementaryIdeal_le_of_surjective P.transpose p hp hk
  have hA' := dvdMinors_iff_elementaryIdeal_le_of_surjective P'.transpose p' hp' hk'
  refine ⟨(key _).2 ?_, fun e he => ?_⟩
  · rw [← Ideal.span_singleton_mul_span_singleton]
    exact Ideal.mul_mono ((hA d).1 hd.1) ((hA' d').1 hd'.1)
  · have he' := (key e).1 he
    have h2 : ∀ a ∈ P.transpose.elementaryIdeal 0, e ∣ a * d' := fun a ha =>
      dvd_mul_of_forall_mem_dvd_mul (fun e₁ h => hd'.2 e₁ ((hA' e₁).2 h))
        fun b hb => Ideal.mem_span_singleton.1 (he' (Ideal.mul_mem_mul ha hb))
    have h3 : e ∣ d' * d := dvd_mul_of_forall_mem_dvd_mul (fun e₁ h => hd.2 e₁ ((hA e₁).2 h))
      fun a ha => by
        rw [mul_comm]
        exact h2 a ha
    rwa [mul_comm] at h3

/-- Over a domain with greatest common divisors, the `k`-th power of an order of `M` is an order
of the direct sum of `k` copies of `M`. -/
theorem IsOrderB.pi_fin [IsDomain R] [IsGCDMonoid R] {d : R} (hd : IsOrderB R M d) (k : ℕ) :
    IsOrderB R (Fin k → M) (d ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact IsOrderB.one_of_subsingleton
  | succ k ih =>
    rw [pow_succ']
    exact IsOrderB.map_linearEquiv (Fin.consLinearEquiv R fun _ : Fin (k + 1) => M) (hd.prod ih)

/-- Over a domain with greatest common divisors, an order of `M` raised to the number of elements
of a finite type `ι` is an order of the direct sum of the copies of `M` indexed by `ι`. -/
theorem IsOrderB.pi_const [IsDomain R] [IsGCDMonoid R] {d : R} (hd : IsOrderB R M d) (ι : Type*)
    [Finite ι] : IsOrderB R (ι → M) (d ^ Nat.card ι) :=
  IsOrderB.map_linearEquiv (LinearEquiv.funCongrLeft R M (Finite.equivFin ι))
    (hd.pi_fin (Nat.card ι))

end Module
