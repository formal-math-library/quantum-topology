/-
The derivations of the nilHecke algebras indexed by a residue.
-/
import Canon.Lemmas.NilHecke.StrandPDG

/-!
# The derivations `∂_a` of the nilHecke algebras

For a natural number `c` with image `a` in `k`, the commutator with `D + g` on polynomials, where
`D` squares the variables and `g = ∑ c i x_i`, induces on `NH_n` the derivation with
`x ↦ x²` and `δ ↦ a - (a + 1) x δ + (a - 1) y δ` on a crossing `δ` of the strands `x`, `y`.
In characteristic `p` the operator `D + g` has `p`-th power zero, so the derivation has too.

## Main results

* `StandardForms.NilHeckePDG.existsUnique_derivation`: existence, uniqueness and the p-DG axioms.
* `StandardForms.NilHeckePDG.comp_juxtaposition_eq`: compatibility with juxtaposition.
-/

noncomputable section

open MvPolynomial NilHecke TensorProduct

namespace StandardForms.NilHeckePDG

section Polynomial

variable {R σ : Type*} [CommRing R]

/-- For a derivation `D` that squares every variable and `g` with `g - s g = -a (X u - X v)`, the
commutator of `P ↦ D P + g P` with the divided difference `δ` at `(u, v)` is
`a - (a + 1) x_u δ + (a - 1) x_v δ`. -/
theorem twisted_commutator_dividedDifference [IsDomain R] [DecidableEq σ]
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} (hD : ∀ i, D (X i) = X i ^ 2)
    {u v : σ} (huv : u ≠ v) (a : R) {g : MvPolynomial σ R}
    (hg : g - rename (Equiv.swap u v) g = -(C a * (X u - X v)))
    {f : MvPolynomial σ R → MvPolynomial σ R}
    (hf : ∀ P, (X u - X v) * f P = P - rename (Equiv.swap u v) P) (P : MvPolynomial σ R) :
    D (f P) + g * f P - f (D P + g * P) =
      C a * P - C (a + 1) * (X u * f P) + C (a - 1) * (X v * f P) := by
  refine mul_left_cancel₀ (sub_ne_zero.mpr ((X_injective (R := R)).ne huv)) ?_
  have h := congrArg D (hf P)
  rw [Derivation.leibniz, map_sub, map_sub, hD, hD, MvPolynomial.derivation_rename_of_sq hD hD,
    smul_eq_mul, smul_eq_mul] at h
  have h1 := hf (D P + g * P)
  rw [map_add, map_mul] at h1
  simp only [map_add, map_sub, map_one]
  linear_combination h - h1 + (g + C a * (X u - X v)) * hf P - rename (Equiv.swap u v) P * hg

/-- A derivation that squares every variable multiplies a monomial `∏ x_i ^ (c i)` by
`∑ (c i) x_i`. -/
theorem derivation_prod_X_pow {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (hD : ∀ i, D (X i) = X i ^ 2) (c : σ → ℕ) (s : Finset σ) :
    D (∏ i ∈ s, X i ^ c i) = (∑ i ∈ s, c i • X i) * ∏ i ∈ s, X i ^ c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Derivation.leibniz, ih,
      Derivation.leibniz_pow, hD, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rcases c i with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, nsmul_eq_mul, pow_succ]
      ring

variable (p : ℕ) [Fact p.Prime] [IsDomain R] [CharP R p]

/-- In characteristic `p` the operator `D + ∑ (c i) x_i`, with `D` the derivation squaring the
variables, has `p`-th power zero. -/
theorem twist_pow_char [Fintype σ] {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (hD : ∀ i, D (X i) = X i ^ 2) (c : σ → ℕ) :
    (D.toLinearMap + LinearMap.mulLeft R (∑ i, c i • X i : MvPolynomial σ R)) ^ p = 0 := by
  have : CharP (Module.End R (MvPolynomial σ R)) p :=
    charP_of_injective_algebraMap (R := R) (fun r s h => by
      simpa [Algebra.smul_def] using LinearMap.congr_fun h (1 : MvPolynomial σ R)) p
  have hz : D.toLinearMap ^ p = 0 := by
    have hc : ∀ i, Commute (D.toLinearMap ^ p) (LinearMap.mulLeft R (X i)) := fun i =>
      commute_pow_char_of_sq p (LinearMap.ext fun P => by
        simp [hD, smul_eq_mul]; ring)
    have h1 : (D.toLinearMap ^ p) 1 = 0 := by
      rw [← Nat.sub_add_cancel (Fact.out : p.Prime).one_le, pow_succ, Module.End.mul_apply,
        Derivation.coeFn_coe, Derivation.map_one_eq_zero, map_zero]
    refine LinearMap.ext fun P => ?_
    induction P using MvPolynomial.induction_on with
    | C a => simp [C_eq_smul_one, h1]
    | add P Q hP hQ => simp only [map_add, hP, hQ, LinearMap.zero_apply, add_zero]
    | mul_X P i hP =>
      have h := LinearMap.congr_fun (hc i).eq P
      simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, hP, LinearMap.zero_apply,
        mul_zero] at h
      rw [mul_comm, h, LinearMap.zero_apply]
  set m : MvPolynomial σ R := ∏ i, X i ^ c i
  set e := D.toLinearMap + LinearMap.mulLeft R (∑ i, c i • X i : MvPolynomial σ R)
  have hsemi : SemiconjBy (LinearMap.mulLeft R m) e D.toLinearMap := LinearMap.ext fun P => by
    simp only [m, e, Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
      Derivation.coeFn_coe, Derivation.leibniz, derivation_prod_X_pow hD, smul_eq_mul]
    ring
  refine LinearMap.ext fun P => ?_
  have h := LinearMap.congr_fun (hsemi.pow_right p).eq P
  rw [hz, zero_mul, Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero i))

end Polynomial

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k] [CharP k p] (n : ℕ)

/-- A derivation with the values `x²` and `a - (a + 1) x δ + (a - 1) y δ` has degree `2`. -/
theorem derivation_mem_strandGrading {k : Type*} [CommRing k] {n : ℕ} (a : k)
    {D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n} (hD : PDG.IsLeibniz D)
    (hx : ∀ i, D (dot k i) = dot k i ^ 2)
    (hu : ∀ j, D (crossing k j) = algebraMap k _ a - (a + 1) • (dot k (leftStrand j) * crossing k j)
      + (a - 1) • (dot k (rightStrand j) * crossing k j))
    (d : ℤ) {b : StrandAlgebra k n} (hb : b ∈ strandGrading k n d) :
    D b ∈ strandGrading k n (d + 2) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun r a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) hb
  rintro _ ⟨l, rfl, rfl⟩
  clear hb
  induction l with
  | nil =>
    have h1 : D 1 = 0 := by simpa using hD 1 1
    simp [h1]
  | cons g l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, hD]
    refine add_mem ?_ ?_
    · rw [add_right_comm]
      refine (gradedMonoid_strandGrading k n).mul_mem ?_ (Submodule.subset_span ⟨l, rfl, rfl⟩)
      rcases g with i | j
      · exact Submodule.subset_span ⟨[.inl i, .inl i], by simp [hx, pow_two]⟩
      · simp only [Sum.elim_inr, hu, Algebra.algebraMap_eq_smul_one]
        exact add_mem (sub_mem
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp⟩))
          (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨[.inl (leftStrand j), .inr j], by simp⟩)))
          (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨[.inl (rightStrand j), .inr j], by simp⟩))
    · rw [add_assoc]
      exact (gradedMonoid_strandGrading k n).mul_mem (Submodule.subset_span ⟨[g], by simp⟩) ih

/-- For the image `a` of a natural number there is exactly one derivation of `NH_n` with
`x ↦ x²` and `δ ↦ a - (a + 1) x δ + (a - 1) y δ`, and it makes `NH_n` a p-DG algebra. -/
theorem existsUnique_derivation (c : ℕ) :
    ∃ D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n,
      (∀ i, D (dot k i) = dot k i ^ 2) ∧
      (∀ j, D (crossing k j) = algebraMap k _ (c : k)
        - ((c : k) + 1) • (dot k (leftStrand j) * crossing k j)
        + ((c : k) - 1) • (dot k (rightStrand j) * crossing k j)) ∧
      PDG.IsPDGAlgebra p 2 (strandGrading k n) D ∧
      ∀ D' : StrandAlgebra k n →ₗ[k] StrandAlgebra k n,
        PDG.IsLeibniz D' → (∀ i, D' (dot k i) = dot k i ^ 2) →
        (∀ j, D' (crossing k j) = algebraMap k _ (c : k)
          - ((c : k) + 1) • (dot k (leftStrand j) * crossing k j)
          + ((c : k) - 1) • (dot k (rightStrand j) * crossing k j)) →
        D' = D := by
  obtain ⟨ρ, hρ, hρx, hρu⟩ := exists_strandRep k n
  let E := mkDerivation k fun i : Fin n => (X i ^ 2 : MvPolynomial (Fin n) k)
  have hE : ∀ i, E (X i) = X i ^ 2 := fun i => mkDerivation_X k _ i
  let g : MvPolynomial (Fin n) k := ∑ i : Fin n, (c * (i : ℕ)) • X i
  let e := E.toLinearMap + LinearMap.mulLeft k g
  let v : Fin n ⊕ Fin (n - 1) → StrandAlgebra k n := Sum.elim (fun i => dot k i ^ 2)
    fun j => algebraMap k _ (c : k) - ((c : k) + 1) • (dot k (leftStrand j) * crossing k j)
      + ((c : k) - 1) • (dot k (rightStrand j) * crossing k j)
  have hv : ∀ s, e * ρ (Sum.elim (dot k) (crossing k) s) -
      ρ (Sum.elim (dot k) (crossing k) s) * e = ρ (v s) := by
    rintro (i | j) <;> refine LinearMap.ext fun P => ?_
    · simp only [v, e, Sum.elim_inl, map_pow, hρx, LinearMap.pow_mulLeft, LinearMap.sub_apply,
        Module.End.mul_apply, LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.mulLeft_apply]
      exact MvPolynomial.twisted_commutator_X hE g P i
    · have huv : leftStrand j ≠ rightStrand j :=
        Fin.ne_of_val_ne (by simp [leftStrand, rightStrand])
      have hg : g - rename (Equiv.swap (leftStrand j) (rightStrand j)) g =
          -(C (c : k) * (X (leftStrand j) - X (rightStrand j))) := by
        simp only [g, map_sum, map_nsmul, rename_X, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_add (leftStrand j) (rightStrand j) huv]
        · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, nsmul_eq_mul, map_natCast]
          simp only [leftStrand, rightStrand, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          ring
        · intro i _ hi
          rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2, sub_self]
        · simp
        · simp
      have h := twisted_commutator_dividedDifference hE huv (c : k) hg
        (f := ρ (crossing k j)) (hρu j) P
      simpa only [v, e, Sum.elim_inr, map_add (f := ρ), map_sub (f := ρ), map_smul,
        map_mul (f := ρ),
        AlgHom.commutes, Module.algebraMap_end_apply, hρx, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Derivation.coeFn_coe,
        LinearMap.mulLeft_apply, smul_eq_C_mul] using h
  have hrange : ∀ a, ∃ b, ρ b = e * ρ a - ρ a * e := by
    intro a
    induction (adjoin_range_dot_union_range_crossing k n ▸ Algebra.mem_top :
        a ∈ Algebra.adjoin k (Set.range (dot k) ∪ Set.range (crossing k)))
      using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨_, (hv (.inl i)).symm⟩
      · exact ⟨_, (hv (.inr j)).symm⟩
    | algebraMap r => exact ⟨0, by simp [Algebra.commutes r e]⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha'⟩ := ha
      obtain ⟨b', hb'⟩ := hb
      exact ⟨a' + b', by simp [ha', hb', mul_add, add_mul, add_sub_add_comm]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨a', ha'⟩ := ha
      obtain ⟨b', hb'⟩ := hb
      exact ⟨a' * b + a * b', by simp [ha', hb', commutator_mul_leibniz]⟩
  choose f hf using hrange
  let D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n :=
    { toFun := f
      map_add' := fun a b => hρ (by simp [hf, mul_add, add_mul, add_sub_add_comm])
      map_smul' := fun r a => hρ (by simp [hf, smul_sub]) }
  have hD : PDG.IsLeibniz D := fun a b => hρ (by simp [D, hf, commutator_mul_leibniz])
  have hx : ∀ i, D (dot k i) = dot k i ^ 2 := fun i => hρ ((hf _).trans (hv (.inl i)))
  have hu := fun j => hρ ((hf (crossing k j)).trans (hv (.inr j)))
  refine ⟨D, hx, hu, ⟨gradedMonoid_strandGrading k n, isInternal_strandGrading k n, hD,
    fun d a ha => derivation_mem_strandGrading _ hD hx hu d ha, ?_⟩, fun D' hD' hx' hu' => ?_⟩
  · have : CharP (Module.End k (MvPolynomial (Fin n) k)) p :=
      charP_of_injective_algebraMap (R := k) (fun r s h => by
        simpa [Algebra.smul_def] using
          LinearMap.congr_fun h (1 : MvPolynomial (Fin n) k)) p
    have hiter : ∀ (m : ℕ) a, ρ ((D ^ m) a) = (fun b => e * b - b * e)^[m] (ρ a) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro a
        rw [Function.iterate_succ', Function.comp_apply, ← ih, pow_succ', Module.End.mul_apply]
        exact hf _
    refine LinearMap.ext fun a => hρ ?_
    rw [hiter, iterate_commutator_char e p, twist_pow_char p hE fun i : Fin n => c * (i : ℕ)]
    simp
  · refine linearMap_leibniz_ext (adjoin_range_dot_union_range_crossing k n) hD' hD ?_
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact (hx' i).trans (hx i).symm
    · exact (hu' j).trans (hu j).symm

omit [Fact p.Prime] [CharP k p] [IsDomain k] in
/-- At `a = 1` the value on a crossing is `-(x δ) - δ y`. -/
theorem crossing_value_one (j : Fin (n - 1)) :
    algebraMap k _ (1 : k) - ((1 : k) + 1) • (dot k (leftStrand j) * crossing k j)
        + ((1 : k) - 1) • (dot k (rightStrand j) * crossing k j) =
      -(dot k (leftStrand j) * crossing k j) - crossing k j * dot k (rightStrand j) := by
  have h : dot k (leftStrand j) * crossing k j = crossing k j * dot k (rightStrand j) + 1 := by
    have := RingQuot.mkAlgHom_rel k (StrandRel.dot_crossing (k := k) (n := n) j)
    simpa [dot, crossing] using this
  rw [map_one, sub_self, zero_smul, add_smul, one_smul, h]
  abel

/-- Derivations that agree on the images of the generators are intertwined by the juxtaposition. -/
theorem comp_juxtaposition_eq {k : Type*} [CommRing k] {n m N : ℕ}
    (ι : StrandAlgebra k n ⊗[k] StrandAlgebra k m →ₐ[k] StrandAlgebra k N)
    {Dn : StrandAlgebra k n →ₗ[k] StrandAlgebra k n} (hn : PDG.IsLeibniz Dn)
    {Dm : StrandAlgebra k m →ₗ[k] StrandAlgebra k m} (hm : PDG.IsLeibniz Dm)
    {D : StrandAlgebra k N →ₗ[k] StrandAlgebra k N} (hD : PDG.IsLeibniz D)
    (hl : ∀ g ∈ Set.range (dot k) ∪ Set.range (crossing k),
      D (ι (g ⊗ₜ 1)) = ι (Dn g ⊗ₜ 1))
    (hr : ∀ g ∈ Set.range (dot k) ∪ Set.range (crossing k),
      D (ι (1 ⊗ₜ g)) = ι (1 ⊗ₜ Dm g)) :
    D ∘ₗ ι.toLinearMap =
      ι.toLinearMap ∘ₗ (Dn.rTensor (StrandAlgebra k m) + Dm.lTensor (StrandAlgebra k n)) := by
  let L := ι.comp Algebra.TensorProduct.includeLeft
  let R := ι.comp Algebra.TensorProduct.includeRight
  have hL : ∀ a, D (L a) = L (Dn a) := Algebra.map_derivation_eq_of_adjoin_eq_top
    (adjoin_range_dot_union_range_crossing k n) hn hD L hl
  have hR : ∀ b, D (R b) = R (Dm b) := Algebra.map_derivation_eq_of_adjoin_eq_top
    (adjoin_range_dot_union_range_crossing k m) hm hD R hr
  refine TensorProduct.ext' fun a b => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  rw [show a ⊗ₜ[k] b = (a ⊗ₜ 1) * (1 ⊗ₜ b) by simp, map_mul, hD]
  change D (L a) * R b + L a * D (R b) = _
  rw [hL, hR]
  simp [L, R, ← map_mul]

end StandardForms.NilHeckePDG
