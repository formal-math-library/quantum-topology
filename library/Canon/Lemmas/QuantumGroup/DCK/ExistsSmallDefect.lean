/-
Every character of the root lattice has a multiple with small defect.
-/
import Canon.Lemmas.QuantumGroup.DCK.SmallDefect
import Canon.Lemmas.RootSystem.LongestLength
import Canon.Lemmas.RootSystem.RootSum
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Characters with small defect exist

Let `χ` be a character of the root lattice of a Cartan datum of finite type and `ζ` a root of unity
of order `l` prime to the lengths of the roots. The product of `χ` and the character `ζ ^ (m, ·)`
has a small defect for some element `m` of the root lattice, a minimum of the sum of the form and a
linear function. If an automorphism of the roots preserves the datum, it has such a minimum among
its fixed elements.

## Main results

* `IsPrimitiveRoot.exists_rationalExponent`: characters with values in the roots of unity are powers
  with additive exponents.
* `QuantumGroup.exists_hasSmallDefect_fixed`
* `QuantumGroup.exists_hasSmallDefect`
-/

noncomputable section

open Finsupp

/-- A function that `v` preserves is preserved by the iterates of `v`. -/
private theorem apply_iterate_eq {α β : Type*} {f : α → β} {v : α → α} (h : ∀ x, f (v x) = f x)
    (i : ℕ) (x : α) : f (v^[i] x) = f x := by
  simpa using Function.Semiconj.iterate_right (ga := v) (gb := id) h i x

/-- The sum over a period of a sequence may start one step later. -/
private theorem sum_range_add_one_eq {B : Type*} [AddCommGroup B] {f : ℕ → B} {n : ℕ}
    (h : f n = f 0) : ∑ i ∈ Finset.range n, f (i + 1) = ∑ i ∈ Finset.range n, f i := by
  have h' := (Finset.sum_range_succ' f n).symm.trans (Finset.sum_range_succ f n)
  rw [h] at h'
  exact add_right_cancel h'

/-- The sums of an additive function over the orbits of an automorphism of finite order form an
invariant additive function. -/
private theorem exists_sum_iterate {Q B : Type*} [AddCommGroup Q] [AddCommGroup B] (f : Q →+ B)
    {v : Q ≃+ Q} {n : ℕ} (hvn : ∀ x, v^[n] x = x) : ∃ g : Q →+ B, (∀ x, g (v x) = g x) ∧
      ∀ x, g x = ∑ i ∈ Finset.range n, f (v^[i] x) :=
  ⟨.mk' (fun x => ∑ i ∈ Finset.range n, f (v^[i] x)) fun x y => by
    simp only [iterate_map_add, map_add, Finset.sum_add_distrib],
    fun x => sum_range_add_one_eq (f := fun i => f (v^[i] x)) (congrArg f (hvn x)),
    fun _ => rfl⟩

/-- Where the values of a character of a lattice are `l`-th roots of unity, they are powers of a
primitive one, with exponents that come from an additive function and are multiples of a number
prime to `l`. -/
theorem IsPrimitiveRoot.exists_rationalExponent {R : Type*} [CommRing R] [IsDomain R] {ζ : Rˣ}
    {l : ℕ} [NeZero l] (hζ : IsPrimitiveRoot ζ l) {N : ℕ} (hN : N.Coprime l) {Q : Type*}
    [AddCommGroup Q] [Module.Free ℤ Q] [Module.Finite ℤ Q] (ψ : Multiplicative Q →* Rˣ) :
    ∃ A : Q →+ ℚ, ∀ x, ψ (.ofAdd x) ^ l = 1 →
      ∃ a : ℤ, A x = ((N * a : ℤ) : ℚ) ∧ ψ (.ofAdd x) = ζ ^ (N * a) := by
  let M : Submodule ℤ Q := AddSubgroup.toIntSubmodule (ψ ^ l).toAdditiveRight.ker
  let b := Module.Free.chooseBasis ℤ M
  have hb (j) : ∃ n : ℤ, (ζ ^ N) ^ n = ψ (.ofAdd (b j : Q)) := by
    have h : ψ (.ofAdd (b j : Q)) ∈ rootsOfUnity l R := (b j).2
    rwa [← (hζ.pow_of_coprime N hN).zpowers_eq, Subgroup.mem_zpowers_iff] at h
  choose n hn using hb
  let A₀ : M →ₗ[ℤ] ℤ := b.constr ℤ n
  have hA (x : M) : ψ (.ofAdd (x : Q)) = ζ ^ (N * A₀ x) := by
    have h : (ψ.toAdditiveRight.toIntLinearMap).comp M.subtype =
        (zmultiplesHom (Additive Rˣ) (.ofMul (ζ ^ N))).toIntLinearMap.comp A₀ :=
      b.ext fun j => by simpa [A₀] using congrArg Additive.ofMul (hn j).symm
    rw [zpow_mul, zpow_natCast]
    exact congrArg Additive.toMul (DFunLike.congr_fun h x)
  obtain ⟨A, hA'⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom
    M.subtype.toAddMonoidHom M.subtype_injective ((Int.castAddHom ℚ).comp (N • A₀).toAddMonoidHom)
  refine ⟨A, fun x hx => ⟨A₀ ⟨x, hx⟩, ?_, hA ⟨x, hx⟩⟩⟩
  refine (DFunLike.congr_fun hA' ⟨x, hx⟩).trans ?_
  simp

/-- If an automorphism of finite order prime to `l` preserves the character, it preserves the
exponents for a suitable choice of them. -/
theorem IsPrimitiveRoot.exists_rationalExponent_fixed {R : Type*} [CommRing R] [IsDomain R] {ζ : Rˣ}
    {l : ℕ} (hl : 1 < l) (hζ : IsPrimitiveRoot ζ l) {N : ℕ} (hN : N.Coprime l) {Q : Type*}
    [AddCommGroup Q] [Module.Free ℤ Q] [Module.Finite ℤ Q] {ψ : Multiplicative Q →* Rˣ}
    {v : Q ≃+ Q} {n : ℕ} (hn : n.Coprime l) (hvn : ∀ x, v^[n] x = x)
    (hv : ∀ x, ψ (.ofAdd (v x)) = ψ (.ofAdd x)) :
    ∃ A : Q →+ ℚ, (∀ x, A (v x) = A x) ∧ ∀ x, ψ (.ofAdd x) ^ l = 1 →
      ∃ a : ℤ, A x = ((N * a : ℤ) : ℚ) ∧ ψ (.ofAdd x) = ζ ^ (N * a) := by
  have : NeZero l := ⟨by omega⟩
  obtain ⟨A, hA⟩ := hζ.exists_rationalExponent hN ψ
  obtain ⟨B, hBv, hB⟩ := exists_sum_iterate A hvn
  obtain ⟨r, -, hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime hn hl
  refine ⟨r • B, fun x => congrArg (r • ·) (hBv x), fun x hx => ?_⟩
  have hψ (i) : ψ (.ofAdd (v^[i] x)) = ψ (.ofAdd x) :=
    apply_iterate_eq (f := fun x => ψ (.ofAdd x)) hv i x
  choose a ha hψa using fun i => hA (v^[i] x) (by rwa [hψ])
  refine ⟨r * ∑ i ∈ Finset.range n, a i, ?_, ?_⟩
  · simp only [AddMonoidHom.nsmul_apply, hB, ha, nsmul_eq_mul]
    push_cast
    rw [← Finset.mul_sum]
    ring
  · have h : ψ (.ofAdd x) ^ n = ζ ^ (N * ∑ i ∈ Finset.range n, a i) := by
      have h := map_prod (zpowersHom Rˣ ζ) (fun i => .ofAdd (N * a i)) (Finset.range n)
      simp only [zpowersHom_apply, toAdd_prod, toAdd_ofAdd, ← hψa, hψ, Finset.prod_const,
        Finset.card_range] at h
      rw [← h, Finset.mul_sum]
    rw [← pow_one (ψ _), ← hr, ← pow_eq_pow_mod _ hx, pow_mul, h, ← zpow_natCast, ← zpow_mul]
    ring_nf

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType)

include hC

/-- The sum of the form of a Cartan datum of finite type and a linear function is positive at almost
all elements of the root lattice. -/
theorem IsFiniteType.finite_setOf_latticeForm_add_le (L : (I →₀ ℤ) →+ ℚ) :
    {m : I →₀ ℤ | (C.latticeForm m m : ℚ) + L m ≤ 0}.Finite := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun i : I => L (single i 1)
  choose w hw using hb
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  let D : ℕ := ∏ i, C.d i
  have hx (i) : ∃ x : ℤ, (C.d i : ℤ) * x = -(D * b * w i) := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem C.d (Finset.mem_univ i)
    exact ⟨-(c * b * w i), by rw [show D = C.d i * c from hc]; push_cast; ring⟩
  choose x hx using hx
  refine ((hC.finite_setOf_rootNorm_le x 0).preimage DFunLike.coe_injective.injOn).subset
    fun m hm => ?_
  have h₁ : C.form m x = -(D * b * ∑ i, m i * w i) := by
    rw [form, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hx]; ring
  have h₂ : (b : ℚ) * L m = ((∑ i, m i * w i : ℤ) : ℚ) := by
    conv_lhs => rw [← Finsupp.univ_sum_single m, map_sum, Finset.mul_sum]
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : ((w i : ℤ) : ℚ) = (b : ℤ) • L (single i 1) := hw i
    rw [← smul_single_one, map_zsmul, Int.cast_mul, h, zsmul_eq_mul, zsmul_eq_mul]
    ring
  have h₃ : C.rootNorm m = C.latticeForm m m := C.rootNorm_coe m
  have h₄ := hC.rootNorm_nonneg m
  have h₅ : (D * (b : ℤ) ^ 2 * C.rootNorm m : ℤ) ≤ C.form m x := by
    have hm' : (C.latticeForm m m : ℚ) + L m ≤ 0 := hm
    have h := mul_nonneg (by positivity : (0 : ℚ) ≤ D * (b : ℤ) ^ 2) (neg_nonneg.2 hm')
    have h' : ((D * (b : ℤ) ^ 2 * C.rootNorm m : ℤ) : ℚ) ≤ (C.form m x : ℤ) := by
      rw [h₁, h₃]
      push_cast at h₂ ⊢
      linear_combination h - D * b * h₂
    exact_mod_cast h'
  have h₆ : 1 ≤ D * (b : ℤ) ^ 2 := by
    have hD : 0 < D := Finset.prod_pos fun i _ => C.d_pos i
    exact Int.add_one_le_iff.2 (mul_pos (by exact_mod_cast hD) (by positivity))
  show C.rootNorm m ≤ 2 * C.form m x + 0
  nlinarith

/-- The sum of the form of a Cartan datum of finite type and a linear function that an isometry `v`
of finite order preserves has a minimum `m` among the elements that `v` fixes. It is not smaller at
`m + β` if the other members of the orbit of `β` have no positive form with `β`. -/
theorem IsFiniteType.exists_forall_nonneg {v : (I →₀ ℤ) ≃+ (I →₀ ℤ)} {n : ℕ} (hn : n ≠ 0)
    (hvn : ∀ μ, v^[n] μ = μ) (hvf : ∀ μ ν, C.latticeForm (v μ) (v ν) = C.latticeForm μ ν)
    {L : (I →₀ ℤ) →+ ℚ} (hL : ∀ μ, L (v μ) = L μ) : ∃ m : I →₀ ℤ, v m = m ∧
      ∀ β, (∀ j, v^[j] β ≠ β → C.latticeForm β (v^[j] β) ≤ 0) →
        0 ≤ ((C.latticeForm β β + 2 * C.latticeForm m β : ℤ) : ℚ) + L β := by
  obtain ⟨m, ⟨hm, hvm⟩, h⟩ := Set.exists_min_image
    ({m | (C.latticeForm m m : ℚ) + L m ≤ 0} ∩ {m | v m = m})
    (fun m => (C.latticeForm m m : ℚ) + L m)
    ((hC.finite_setOf_latticeForm_add_le L).inter_of_left _) ⟨0, by simp⟩
  refine ⟨m, hvm, fun β hβ => ?_⟩
  -- the sum `S` of the orbit
  have hp : 0 < Function.minimalPeriod v β :=
    Function.IsPeriodicPt.minimalPeriod_pos (Nat.pos_of_ne_zero hn) (hvn β)
  generalize hpe : Function.minimalPeriod v β = p at hp
  have hper : v^[p] β = β := hpe ▸ Function.iterate_minimalPeriod
  let S := ∑ i ∈ Finset.range p, v^[i] β
  have hS : v S = S := by
    simp only [S, map_sum, ← Function.iterate_succ_apply' v]
    exact sum_range_add_one_eq (f := fun i => v^[i] β) hper
  have hf {B : Type} [AddCommMonoid B] {f : (I →₀ ℤ) →+ B} (hf : ∀ μ, f (v μ) = f μ) :
      f S = p • f β := by
    simp only [S, map_sum, apply_iterate_eq hf, Finset.sum_const, Finset.card_range]
  have hmS : C.latticeForm m S = p • C.latticeForm m β := hf fun μ => by
    conv_lhs => rw [← hvm]
    exact hvf m μ
  have hSS : C.latticeForm S S = p • C.latticeForm β S :=
    hf (f := C.latticeForm.flip S) fun μ => by
      change C.latticeForm (v μ) S = C.latticeForm μ S
      conv_lhs => rw [← hS]
      exact hvf μ S
  have hβS : C.latticeForm β S ≤ C.latticeForm β β := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have h : C.latticeForm β S = ∑ i ∈ Finset.range (q + 1), C.latticeForm β (v^[i] β) :=
      map_sum _ _ _
    rw [h, Finset.sum_range_succ', Function.iterate_zero, id_eq, add_le_iff_nonpos_left]
    refine Finset.sum_nonpos fun i hi => hβ _ fun h0 => ?_
    exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero i)
      (hpe ▸ Nat.succ_lt_succ (Finset.mem_range.1 hi)) h0
  have h' : (C.latticeForm m m : ℚ) + L m ≤ C.latticeForm (m + S) (m + S) + L (m + S) :=
    (le_or_gt (C.latticeForm (m + S) (m + S) + L (m + S)) 0).elim
      (fun h0 => h _ ⟨h0, (map_add v m S).trans (congrArg₂ (· + ·) hvm hS)⟩) fun h => hm.trans h.le
  simp only [map_add, AddMonoidHom.add_apply, C.latticeForm_comm S m, hmS, hSS, hf hL,
    nsmul_eq_mul] at h'
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have h3 : (C.latticeForm β S : ℚ) ≤ C.latticeForm β β := by exact_mod_cast hβS
  refine nonneg_of_mul_nonneg_right (a := (p : ℚ)) ?_ hp'
  push_cast at h' ⊢
  linear_combination h' + mul_le_mul_of_nonneg_left h3 hp'.le

/-- Let an automorphism `v` of finite order permute the roots in a subgroup `M` of the root lattice
and the positive ones among them. There is an invariant additive function that is positive at the
positive roots in `M`, and different roots in `M` of one orbit have no positive form. -/
theorem IsFiniteType.exists_invariant_height {v : (I →₀ ℤ) ≃+ (I →₀ ℤ)} {n : ℕ} (hn : n ≠ 0)
    (hvn : ∀ μ, v^[n] μ = μ) {M : AddSubgroup (I →₀ ℤ)}
    (hv : ∀ β ∈ M, ⇑β ∈ C.roots → v β ∈ M ∧ ⇑(v β) ∈ C.roots ∧ (0 ≤ β → 0 ≤ v β)) :
    ∃ ht : (I →₀ ℤ) →+ ℤ, (∀ μ, ht (v μ) = ht μ) ∧ ∀ β ∈ M, ⇑β ∈ C.roots →
      (0 ≤ β → 0 < ht β) ∧ ∀ j, v^[j] β ≠ β → C.latticeForm β (v^[j] β) ≤ 0 := by
  obtain ⟨ht, htv, hht⟩ := exists_sum_iterate
    (liftAddHom fun _ => AddMonoidHom.id ℤ : (I →₀ ℤ) →+ ℤ) hvn
  have hvj {β : I →₀ ℤ} (hM : β ∈ M) (hβ : ⇑β ∈ C.roots) (j : ℕ) :
      v^[j] β ∈ M ∧ ⇑(v^[j] β) ∈ C.roots ∧ (0 ≤ β → 0 ≤ v^[j] β) := by
    induction j with
    | zero => exact ⟨hM, hβ, id⟩
    | succ j hj =>
      obtain ⟨h₁, h₂, h₃⟩ := hv _ hj.1 hj.2.1
      rw [Function.iterate_succ_apply']
      exact ⟨h₁, h₂, h₃ ∘ hj.2.2⟩
  have hpos {β : I →₀ ℤ} (hM : β ∈ M) (hβ : ⇑β ∈ C.roots) (h0 : 0 ≤ β) : 0 < ht β := by
    rw [hht]
    refine Finset.sum_pos (fun j _ => ?_) (Finset.nonempty_range_iff.2 hn)
    obtain ⟨-, h₁, h₂⟩ := hvj hM hβ j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (C.ne_zero_of_mem_roots h₁)
    exact (Finset.sum_pos' (fun i _ => h₂ h0 i)
      ⟨i, Finset.mem_univ i, (h₂ h0 i).lt_of_ne' hi⟩).trans_eq
      (sum_fintype _ (fun _ n => n) fun _ => rfl).symm
  refine ⟨ht, htv, fun β hM hβ => ⟨hpos hM hβ, fun j hj => not_lt.1 fun h => ?_⟩⟩
  obtain ⟨h₁, h₂, -⟩ := hvj hM hβ j
  have hr : ⇑(β - v^[j] β) ∈ C.roots :=
    hC.sub_mem_roots hβ h₂ (h.trans_eq (C.latticeForm_eq_form _ _))
      (DFunLike.coe_injective.ne hj.symm)
  have h0 : ht (β - v^[j] β) = 0 := by rw [map_sub, apply_iterate_eq htv, sub_self]
  obtain h' | h' := hC.nonneg_or_nonpos_of_mem_roots hr
  · exact (hpos (sub_mem hM h₁) hr h').ne' h0
  · exact (hpos (neg_mem (sub_mem hM h₁)) (neg_mem_roots hr) (neg_nonneg.2 h')).ne'
      (by rw [map_neg, h0, neg_zero])

end CartanDatum

/-- An inequality of rational numbers without the denominator. -/
private theorem nonneg_of_nonneg_add_inv_mul {K : ℕ} {x y t : ℤ}
    (h : 0 ≤ (x : ℚ) + (y + ((K : ℚ) + 1)⁻¹ * t)) : 0 ≤ (K + 1) * (x + y) + t := by
  have h' := mul_nonneg (by positivity : (0 : ℚ) ≤ K + 1) h
  have e : ((K : ℚ) + 1) * (x + (y + ((K : ℚ) + 1)⁻¹ * t)) = (((K + 1) * (x + y) + t : ℤ) : ℚ) := by
    push_cast
    field_simp
    ring
  rw [e] at h'
  exact_mod_cast h'

/-- **Characters with small defect that an automorphism fixes.** Let `v` be an isometry of finite
order prime to `l` that permutes the roots and the positive ones among the integral roots. If it
preserves the function `χ ^ 2 * ζ ^ (2 (ρ, ·))`, the shift `m` may be chosen fixed by `v`. -/
theorem exists_hasSmallDefect_fixed {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) {l : ℕ} (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    {k : Type} [Field k] {ζ : kˣ} (hζ : IsPrimitiveRoot (ζ : k) l)
    (χ : Multiplicative (I →₀ ℤ) →* kˣ) (v : (I →₀ ℤ) ≃+ (I →₀ ℤ)) {n : ℕ} (hn : n.Coprime l)
    (hvn : ∀ μ, v^[n] μ = μ) (hvr : ∀ β : I →₀ ℤ, ⇑β ∈ C.roots → ⇑(v β) ∈ C.roots)
    (hvf : ∀ μ ν, C.latticeForm (v μ) (v ν) = C.latticeForm μ ν)
    (hvχ : ∀ μ, χ (.ofAdd (v μ)) ^ 2 * ζ ^ (2 * C.rhoForm (v μ)) =
      χ (.ofAdd μ) ^ 2 * ζ ^ (2 * C.rhoForm μ))
    (hv : ∀ β, IsIntegralRoot C l (fun μ => (χ (.ofAdd μ) : k)) β → 0 ≤ β → 0 ≤ v β) :
    ∃ m : I →₀ ℤ, v m = m ∧ HasSmallDefect C ζ l fun μ =>
      ((χ (.ofAdd μ) * ζ ^ C.latticeForm m μ : kˣ) : k) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hl.ne' ((Nat.coprime_zero_left l).1 hn)
  have hζ' : IsPrimitiveRoot ζ l := IsPrimitiveRoot.coe_units_iff.1 hζ
  have hz (n : ℤ) : (ζ ^ n) ^ l = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ'.pow_eq_one, one_zpow]
  let D : ℕ := 2 * ∏ i, C.d i
  have hD : D.Coprime l := (hodd.coprime_two_left).mul_left
    (Nat.Coprime.prod_left fun i _ => (hd i).symm)
  let ψ := χ ^ 2 * (zpowersHom kˣ (ζ ^ 2)).comp C.rhoForm.toMultiplicative
  have hψ (μ : I →₀ ℤ) : ψ (.ofAdd μ) = χ (.ofAdd μ) ^ 2 * ζ ^ (2 * C.rhoForm μ) := by
    rw [zpow_mul]
    rfl
  have hψv (μ : I →₀ ℤ) : ψ (.ofAdd (v μ)) = ψ (.ofAdd μ) := by rw [hψ, hψ, hvχ]
  have hχ (μ : I →₀ ℤ) : χ (.ofAdd μ) ^ (2 * l) = ψ (.ofAdd μ) ^ l := by
    rw [hψ, mul_pow, hz, mul_one, pow_mul]
  obtain ⟨A, hAv, hA⟩ := hζ'.exists_rationalExponent_fixed hl hD hn hvn hψv
  obtain ⟨ht, htv, hht⟩ := hC.exists_invariant_height hn0 hvn (M := (ψ ^ l).toAdditiveRight.ker)
    fun β hβ hr => ⟨(congrArg (· ^ l) (hψv β)).trans hβ, hvr β hr, hv β ⟨hr, by
      rw [← Units.val_pow_eq_pow_val, hχ, ← Units.val_one]
      exact congrArg Units.val hβ⟩⟩
  obtain ⟨K, hK⟩ := ((hC.finite_roots.preimage DFunLike.coe_injective.injOn).image
    fun β : I →₀ ℤ => (ht β).natAbs).bddAbove
  obtain ⟨m, hvm, hm⟩ := hC.exists_forall_nonneg hn0 hvn hvf
    (L := A + ((K : ℚ) + 1)⁻¹ • (Int.castAddHom ℚ).comp ht) fun μ => by
      change A (v μ) + ((K : ℚ) + 1)⁻¹ * ht (v μ) = A μ + ((K : ℚ) + 1)⁻¹ * ht μ
      rw [hAv, htv]
  refine ⟨m, hvm, A + (Int.castAddHom ℚ).comp (2 • C.latticeForm m), fun β ⟨hβ, hβl⟩ => ?_⟩
  have hψβ : ψ (.ofAdd β) ^ l = 1 := by
    have h : (χ (.ofAdd β) * ζ ^ C.latticeForm m β) ^ (2 * l) = 1 := Units.ext hβl
    rwa [mul_pow, mul_comm 2, pow_mul (ζ ^ _), hz, one_pow, mul_one, mul_comm, hχ] at h
  obtain ⟨hpos, hform⟩ := hht β hψβ hβ
  have hKβ : (ht β).natAbs ≤ K := hK ⟨β, hβ, rfl⟩
  obtain ⟨w, i, hi⟩ := C.mem_roots_iff_exists_wordProd.1 hβ
  obtain rfl := DFunLike.coe_injective hi
  set β := C.wordProd w (single i 1)
  have hββ : C.latticeForm β β = 2 * C.d i := by
    rw [C.latticeForm_wordProd, C.latticeForm_single_single, C.cartan_diag]
    ring
  obtain ⟨c, hc⟩ : ∃ c : ℤ, C.latticeForm m β = C.d i * c := by
    refine ⟨C.simpleCoroot i (C.wordProd w.reverse m), ?_⟩
    conv_lhs => rw [← C.wordProd_apply_reverse w m]
    rw [C.latticeForm_wordProd, C.latticeForm_single_right, one_mul]
  obtain ⟨c', hc'⟩ := Finset.dvd_prod_of_mem C.d (Finset.mem_univ i)
  obtain ⟨a, hAβ, hψβ⟩ := hA β hψβ
  rw [hψ] at hψβ
  have hD' : (D : ℤ) * a + 2 * C.latticeForm m β = (c' * a + c) * C.latticeForm β β := by
    rw [hββ, hc, show D = 2 * (C.d i * c') from congrArg (2 * ·) hc']
    push_cast
    ring
  have hL (β' : I →₀ ℤ) : (A + ((K : ℚ) + 1)⁻¹ • (Int.castAddHom ℚ).comp ht) β' =
      A β' + ((K : ℚ) + 1)⁻¹ * ht β' := rfl
  have h₁ : 0 ≤ (K + 1) * ((1 + (c' * a + c)) * (2 * C.d i : ℤ)) + ht β := by
    have h := hm β hform
    rw [hL, hAβ] at h
    exact (nonneg_of_nonneg_add_inv_mul h).trans_eq (by
      rw [← hββ]
      linear_combination (K + 1 : ℤ) * hD')
  have h₂ : 0 ≤ (K + 1) * ((1 - (c' * a + c)) * (2 * C.d i : ℤ)) - ht β := by
    have h := hm (-β) fun j => by simpa using hform j
    rw [hL, map_neg A, hAβ, ← Int.cast_neg] at h
    refine (nonneg_of_nonneg_add_inv_mul h).trans_eq ?_
    simp only [map_neg, AddMonoidHom.neg_apply]
    rw [← hββ]
    linear_combination -(K + 1 : ℤ) * hD'
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hht : |ht β| ≤ K := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hKβ
  rw [abs_le] at hht
  refine ⟨c' * a + c, abs_le.2 ⟨?_, ?_⟩, fun h0 => ?_, ?_, ?_⟩
  · by_contra hlt
    nlinarith
  · by_contra hlt
    nlinarith
  · have hβ0 := hpos h0
    by_contra hlt
    nlinarith
  · show A β + ((2 • C.latticeForm m β : ℤ) : ℚ) = _
    rw [hAβ, ← Int.cast_add, ← Int.cast_mul, ← hD', nsmul_eq_mul]
    rfl
  · rw [← hD', ← Units.val_pow_eq_pow_val]
    refine congrArg Units.val ?_
    rw [add_sub_right_comm, zpow_add, zpow_sub, ← hψβ, mul_inv_cancel_right, mul_pow, mul_comm 2,
      zpow_mul (ζ : kˣ) _ 2]
    rfl

/-- **Characters with small defect exist.** -/
theorem exists_hasSmallDefect {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) {l : ℕ} (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    {k : Type} [Field k] {ζ : kˣ} (hζ : IsPrimitiveRoot (ζ : k) l)
    (χ : Multiplicative (I →₀ ℤ) →* kˣ) :
    ∃ m : I →₀ ℤ, HasSmallDefect C ζ l fun μ =>
      ((χ (.ofAdd μ) * ζ ^ C.latticeForm m μ : kˣ) : k) :=
  (exists_hasSmallDefect_fixed hC hl hodd hd hζ χ (.refl _) (Nat.coprime_one_left l)
    (fun _ => rfl) (fun _ => id) (fun _ _ => rfl) (fun _ => rfl) fun _ _ => id).imp
      fun _ => And.right

end QuantumGroup
