import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.BarSymmetrisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.OrthonormalBasis
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Balanced triples from a bar-invariant basis

A basis over `ℚ(q)` fixed by a semilinear involution gives the balanced triple of its spans over
`ℚ[q, q⁻¹]` and `A₀` and the image of the latter, with the basis vectors as global elements of
their classes.

## Main statements

* `Canon.CrystalLattice.barQ_mem_regularAtInfty_iff`
* `Canon.CrystalLattice.isBalanced_of_basis`
* `Canon.CrystalLattice.IsGlobalElement.eq`
* `Canon.CrystalLattice.exists_globalFamily`
-/

noncomputable section

open Finsupp (linearCombination)
open scoped Polynomial

namespace Canon.CrystalLattice

/-! ### The conjugate of `A₀` -/

lemma intDegree_barQ_algebraMap {p : ℚ[X]} (hp : p ≠ 0) :
    (barQ (algebraMap ℚ[X] (RatFunc ℚ) p)).intDegree = -(p.natTrailingDegree : ℤ) := by
  let : Invertible (RatFunc.X : RatFunc ℚ)⁻¹ := invertibleOfNonzero (inv_ne_zero RatFunc.X_ne_zero)
  have hbar : ∀ r : ℚ[X], barQ (algebraMap ℚ[X] (RatFunc ℚ) r) =
      r.eval₂ RatFunc.C RatFunc.X⁻¹ :=
    RingHom.congr_fun (Polynomial.ringHom_ext
      (f := (barQ : RatFunc ℚ →+* RatFunc ℚ).comp (algebraMap ℚ[X] (RatFunc ℚ)))
      (g := Polynomial.eval₂RingHom RatFunc.C RatFunc.X⁻¹)
      (fun c => by simp [RatFunc.algebraMap_C]) (by simp [RatFunc.algebraMap_X]))
  have hX : p.reverse.eval₂ RatFunc.C RatFunc.X = algebraMap ℚ[X] (RatFunc ℚ) p.reverse :=
    (RingHom.congr_fun (Polynomial.ringHom_ext (f := algebraMap ℚ[X] (RatFunc ℚ))
      (g := Polynomial.eval₂RingHom RatFunc.C RatFunc.X) (by simp [RatFunc.algebraMap_C])
      (by simp [RatFunc.algebraMap_X])) _).symm
  have hpow : ((RatFunc.X : RatFunc ℚ)⁻¹ ^ p.natDegree).intDegree = -(p.natDegree : ℤ) := by
    rw [inv_pow, RatFunc.intDegree_inv, ← RatFunc.algebraMap_X, ← map_pow,
      RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow]
  rw [hbar, ← Polynomial.eval₂_reverse_mul_pow, invOf_eq_inv, inv_inv, hX,
    RatFunc.intDegree_mul ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).2
      (Polynomial.reverse_eq_zero.not.2 hp)) (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)),
    RatFunc.intDegree_polynomial, hpow, Polynomial.reverse_natDegree,
    Nat.cast_sub p.natTrailingDegree_le_natDegree]
  ring

/-- The bar involution exchanges `A₀` and `A_∞`. -/
theorem barQ_mem_regularAtInfty_iff {x : RatFunc ℚ} :
    barQ x ∈ regularAtInfty ↔ x ∈ regularAtZero := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn := RatFunc.num_ne_zero hx
  have hb : ∀ p : ℚ[X], p ≠ 0 → barQ (algebraMap ℚ[X] (RatFunc ℚ) p) ≠ 0 := fun p hp =>
    (map_ne_zero_iff _ barQ.injective).2 ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).2 hp)
  have hdeg : (barQ x).intDegree = (x.denom.natTrailingDegree : ℤ) - x.num.natTrailingDegree := by
    conv_lhs => rw [← RatFunc.num_div_denom x, map_div₀, div_eq_mul_inv,
      RatFunc.intDegree_mul (hb _ hn) (inv_ne_zero (hb _ x.denom_ne_zero)), RatFunc.intDegree_inv,
      intDegree_barQ_algebraMap hn, intDegree_barQ_algebraMap x.denom_ne_zero]
    ring
  show (barQ x).intDegree ≤ 0 ↔ x.denom.eval 0 ≠ 0
  rw [hdeg, ← Polynomial.coeff_zero_eq_eval_zero]
  refine ⟨fun h hd => ?_, fun h => ?_⟩
  · have h1 : 0 < x.denom.natTrailingDegree := Nat.pos_of_ne_zero fun e =>
      (Polynomial.natTrailingDegree_eq_zero.1 e).elim x.denom_ne_zero fun h0 => h0 hd
    have h2 : x.num.coeff 0 = 0 := Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom x
    simpa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.mul_coeff_zero, h2, hd] using
      congrArg (fun p : ℚ[X] => p.coeff 0) hab
  · rw [Polynomial.natTrailingDegree_eq_zero.2 (Or.inr h)]
    omega

/-! ### Triples from a basis -/

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M] {σ : Type*}
  (b : Module.Basis σ (RatFunc ℚ) M)

lemma mem_span_basis_iff {A : Subalgebra ℚ (RatFunc ℚ)} {x : M} :
    x ∈ Submodule.span A (Set.range b) ↔ ∀ s, b.repr x s ∈ A := by
  rw [b.mem_span_iff_repr_mem A]
  exact forall_congr' fun s => ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

lemma mem_qMul_span_basis_iff {x : M} :
    x ∈ qMul (Submodule.span regularAtZero (Set.range b)) ↔ ∀ s, IsSmall (b.repr x s) := by
  rw [mem_qMul, mem_span_basis_iff]
  refine forall_congr' fun s => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  rfl

variable {β : M →+ M} (hβ : ∀ (c : RatFunc ℚ) x, β (c • x) = barQ c • β x)
  (hb : ∀ s, β (b s) = b s)
include hβ hb

lemma repr_apply_of_fixed (x : M) (s : σ) : b.repr (β x) s = barQ (b.repr x s) := by
  classical
  induction b.mem_span x using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, rfl⟩ := hy
    simp [hb, Finsupp.single_apply, apply_ite barQ]
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | smul c u _ hu => simp [hβ, hu]

lemma involutive_of_fixed : Function.Involutive β := fun x =>
  b.repr.injective <| Finsupp.ext fun s => by
    rw [repr_apply_of_fixed b hβ hb, repr_apply_of_fixed b hβ hb, barQ_barQ]

/-- The image of the `A₀`-span of a fixed basis is its span over `A_∞`. -/
lemma image_span_regularAtZero :
    β '' (Submodule.span regularAtZero (Set.range b) : Set M) =
      Submodule.span regularAtInfty (Set.range b) := by
  ext x
  rw [SetLike.mem_coe, mem_span_basis_iff]
  refine ⟨?_, fun h => ⟨β x, ?_, involutive_of_fixed b hβ hb x⟩⟩
  · rintro ⟨y, hy, rfl⟩ s
    rw [repr_apply_of_fixed b hβ hb, barQ_mem_regularAtInfty_iff]
    exact (mem_span_basis_iff b).1 hy s
  · refine (mem_span_basis_iff b).2 fun s => ?_
    rw [repr_apply_of_fixed b hβ hb, ← barQ_mem_regularAtInfty_iff, barQ_barQ]
    exact h s

/-- An element of the `ℚ[q, q⁻¹]`-span of a fixed basis in the lattice and its image has constant
coordinates. -/
lemma exists_repr_eq_algebraMap {x : M} (hA : x ∈ Submodule.span rationalLaurent (Set.range b))
    (hL : x ∈ Submodule.span regularAtZero (Set.range b))
    (hL' : x ∈ β '' (Submodule.span regularAtZero (Set.range b) : Set M)) (s : σ) :
    ∃ r : ℚ, b.repr x s = algebraMap ℚ (RatFunc ℚ) r := by
  rw [image_span_regularAtZero b hβ hb, SetLike.mem_coe, mem_span_basis_iff] at hL'
  refine exists_eq_algebraMap_of_mem_regularAtZero ((mem_span_basis_iff b).1 hA s)
    ((mem_span_basis_iff b).1 hL s) ?_
  rw [← barQ_mem_regularAtInfty_iff, barQ_barQ]
  exact hL' s

/-- The triple of the spans of a fixed basis is balanced. -/
theorem isBalanced_of_basis :
    IsBalanced (Submodule.span rationalLaurent (Set.range b))
      (Submodule.span regularAtZero (Set.range b))
      (β '' (Submodule.span regularAtZero (Set.range b) : Set M)) := by
  refine ⟨free_and_isBaseChange_span_basis b _, ?_,
    ⟨_, (image_span_regularAtZero b hβ hb).symm, free_and_isBaseChange_span_basis b _⟩, ?_, ?_⟩
  · rw [Submodule.span_span_of_tower, b.span_eq]
  · rintro ⟨⟨x, hx⟩, hxA, hx'⟩ ⟨⟨y, hy⟩, hyA, hy'⟩ hxy
    refine Subtype.ext (Subtype.ext (b.repr.injective (Finsupp.ext fun s => ?_)))
    obtain ⟨r, hr⟩ := exists_repr_eq_algebraMap b hβ hb hxA hx hx' s
    obtain ⟨t, ht⟩ := exists_repr_eq_algebraMap b hβ hb hyA hy hy' s
    have h1 : IsSmall (b.repr (x - y) s) :=
      (mem_qMul_span_basis_iff b).1 (reduce_eq_reduce_iff.1 hxy) s
    rw [map_sub, Finsupp.sub_apply, hr, ht, ← map_sub, isSmall_algebraMap_iff, sub_eq_zero] at h1
    simp only at hr ht ⊢
    rw [hr, ht, h1]
  · intro z
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    choose r hr using fun s => exists_sub_algebraMap_isSmall ((mem_span_basis_iff b).1 hv s)
    let c : σ →₀ RatFunc ℚ :=
      Finsupp.onFinset (b.repr v).support (fun s => algebraMap ℚ (RatFunc ℚ) (r s)) fun s hs => by
        by_contra hns
        refine hs ?_
        have := hr s
        rw [Finsupp.notMem_support_iff.1 hns, zero_sub] at this
        have h0 : r s = 0 := isSmall_algebraMap_iff.1 (by simpa using this.neg)
        rw [h0, map_zero]
    have hc : ∀ s, b.repr (linearCombination (RatFunc ℚ) b c) s =
        algebraMap ℚ (RatFunc ℚ) (r s) := fun s => by simp [c]
    have hmem : ∀ A : Subalgebra ℚ (RatFunc ℚ),
        linearCombination (RatFunc ℚ) b c ∈ Submodule.span A (Set.range b) := fun A =>
      (mem_span_basis_iff b).2 fun s => hc s ▸ A.algebraMap_mem (r s)
    refine ⟨⟨⟨_, hmem _⟩, hmem _, ?_⟩, ?_⟩
    · rw [image_span_regularAtZero b hβ hb]
      exact hmem _
    · refine reduce_eq_reduce_iff.2 ((mem_qMul_span_basis_iff b).2 fun s => ?_)
      rw [map_sub, Finsupp.sub_apply, hc, ← neg_sub]
      exact (hr s).neg

omit b hβ hb

/-- The global element of a class is unique. -/
lemma IsGlobalElement.eq {bar : M → M} {VA : Set M} {L : Submodule regularAtZero M}
    {z : Reduction L} {x y : M} (hx : IsGlobalElement bar VA L z x)
    (hy : IsGlobalElement bar VA L z y) : x = y := by
  obtain ⟨-, hbal, hxA, hxb, hxL, hxr⟩ := hx
  obtain ⟨-, -, hyA, hyb, hyL, hyr⟩ := hy
  exact congrArg (fun v => (v.1 : M)) (hbal.bijective.injective
    (a₁ := ⟨⟨x, hxL⟩, Submodule.subset_span hxA, x, hxL, hxb⟩)
    (a₂ := ⟨⟨y, hyL⟩, Submodule.subset_span hyA, y, hyL, hyb⟩) (hxr.trans hyr.symm))

/-- A fixed basis whose classes are the members of `S` gives the balanced triple and the global
bases of its spans. -/
theorem exists_globalFamily (b : Module.Basis σ (RatFunc ℚ) M) {β : M →+ M}
    (hβ : ∀ (c : RatFunc ℚ) x, β (c • x) = barQ c • β x) (hb : ∀ s, β (b s) = b s)
    {VA : Submodule rationalLaurent M} (hVA : Submodule.span rationalLaurent (Set.range b) = VA)
    {L : Submodule regularAtZero M} (hL : Submodule.span regularAtZero (Set.range b) = L)
    {S : Set (Reduction L)} (hmem : ∀ s, b s ∈ L)
    (hS : Set.range (fun s => reduce (⟨b s, hmem s⟩ : L)) = S) :
    IsBalanced VA L (β '' (L : Set M)) ∧
      ∃ G : S → M,
        (∀ z : S, IsGlobalElement β (VA : Set M) L z.1 (G z) ∧
          ∀ x, IsGlobalElement β (VA : Set M) L z.1 x → x = G z) ∧
        (LinearIndependent rationalLaurent G ∧
          Submodule.span rationalLaurent (Set.range G) = VA) ∧
        LinearIndependent (RatFunc ℚ) G ∧
          Submodule.span (RatFunc ℚ) (Set.range G) = ⊤ := by
  subst hVA hL hS
  have hbal := isBalanced_of_basis b hβ hb
  have hinj : Function.Injective fun s => reduce
      (⟨b s, hmem s⟩ : Submodule.span regularAtZero (Set.range b)) := by
    intro s t hst
    by_contra hne
    have h1 := (mem_qMul_span_basis_iff b).1 (reduce_eq_reduce_iff.1 hst) s
    exact not_isSmall_one (by simpa [Finsupp.single_eq_of_ne hne] using h1)
  let G := b.reindex (Equiv.ofInjective _ hinj)
  have hG : ∀ z : Set.range fun s => reduce
      (⟨b s, hmem s⟩ : Submodule.span regularAtZero (Set.range b)), IsGlobalElement β
      (Submodule.span rationalLaurent (Set.range b) : Set M) _ z.1 (G z) := by
    rintro ⟨_, s, rfl⟩
    have e : G ⟨_, s, rfl⟩ = b s := by
      rw [Module.Basis.reindex_apply]
      exact congrArg b ((Equiv.symm_apply_eq _).2 rfl)
    rw [e]
    exact ⟨⟨involutive_of_fixed b hβ hb, fun c u v => by rw [map_add, hβ]⟩,
      by rwa [Submodule.span_eq], Submodule.subset_span ⟨s, rfl⟩, hb s, hmem s, rfl⟩
  refine ⟨hbal, G, fun z => ⟨hG z, fun x hx => hx.eq (hG z)⟩, ⟨?_, ?_⟩, G.linearIndependent,
    G.span_eq⟩
  · exact G.linearIndependent.restrict_scalars' rationalLaurent
  · rw [b.range_reindex]

end Canon.CrystalLattice

end
