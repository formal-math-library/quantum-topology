import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RingTheory.Ideal.Operations

/-!
# Semilinear automorphisms of a twisted lattice

A semilinear automorphism `τ` of a module `N` gives one of `I ^ n N` if the ideal `I` is spanned by
a family `h` that the automorphism of the ring moves, up to a common factor, to another family `h'`
that spans `I`: the product of `n` members of `h` with `m` goes to the product of the same members
of `h'` with `τ m`.

## Main result

* `StatementNotions.GenusOne.exists_semilinear_pow_smul`
-/

namespace StatementNotions.GenusOne

/-- Two homomorphisms onto groups that have the same kernel differ by an isomorphism. -/
theorem exists_addEquiv_of_ker {M P P' : Type*} [AddGroup M] [AddGroup P] [AddGroup P']
    {f : M →+ P} {f' : M →+ P'} (hf : Function.Surjective f) (hf' : Function.Surjective f')
    (h : ∀ x, f x = 0 ↔ f' x = 0) : ∃ e : P ≃+ P', ∀ x, e (f x) = f' x := by
  refine ⟨(QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.ext h)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f' hf')), fun x => ?_⟩
  have hx : (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm (f x) =
      QuotientAddGroup.mk x := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  rw [AddEquiv.trans_apply, hx]
  rfl

variable {H N : Type*} [CommRing H] [AddCommGroup N] [Module H N] {ι : Type*}

/-- The products of `n` members of a family span the power of the ideal that the family spans. -/
private theorem span_range_pow (h : ι → H) (n : ℕ) :
    Ideal.span (Set.range h) ^ n = Ideal.span (Set.range fun f : Fin n → ι => ∏ l, h (f l)) := by
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ', ih, Ideal.span_mul_span']
    congr 1
    ext a
    simp only [Set.mem_mul, Set.mem_range, exists_exists_eq_and, Fin.prod_univ_succ]
    exact ⟨fun ⟨i, f, h⟩ => ⟨Fin.cons i f, by simpa using h⟩,
      fun ⟨f, h⟩ => ⟨f 0, Fin.tail f, h⟩⟩

/-- An element that all products of `n` members of a family kill is zero, if this holds for
`n = 1`. -/
private theorem eq_zero_of_forall_prod_smul {h : ι → H} (h₀ : ∀ m : N, (∀ i, h i • m = 0) → m = 0)
    {n : ℕ} {m : N} (hm : ∀ f : Fin n → ι, (∏ l, h (f l)) • m = 0) : m = 0 := by
  induction n generalizing m with
  | zero => simpa using hm Fin.elim0
  | succ n ih =>
    refine h₀ m fun i => ih fun f => ?_
    simpa [Fin.prod_univ_succ, smul_smul, mul_comm] using hm (Fin.cons i f)

/-- The multiples of the elements of a module by the members of a family span the multiple of the
module by the ideal that the family spans. -/
private theorem range_lsum_lsmul (g : ι → H) :
    LinearMap.range (Finsupp.lsum H fun i => LinearMap.lsmul H N (g i)) =
      Ideal.span (Set.range g) • ⊤ := by
  refine le_antisymm ?_ (Submodule.smul_le.2 fun r hr m _ => ?_)
  · rintro - ⟨x, rfl⟩
    rw [Finsupp.lsum_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) Submodule.mem_top
  · induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨i, rfl⟩ := hr
      exact ⟨Finsupp.single i m, by simp⟩
    | zero => simp
    | add r s _ _ hr hs => rw [add_smul]; exact add_mem hr hs
    | smul c r _ hr => rw [smul_assoc]; exact Submodule.smul_mem _ c hr

/-- A semilinear automorphism of a module gives one of `I N`, if it moves the generators of the
ideal `I` by a common factor. -/
private theorem exists_semilinear_smul {κ : H ≃+* H} {τ : N ≃+ N}
    (hτ : ∀ (c : H) m, τ (c • m) = κ c • τ m) {g g' : ι → H}
    (hs : Ideal.span (Set.range g') = Ideal.span (Set.range g))
    (hg : ∀ i j, κ (g i) * g' j = κ (g j) * g' i)
    (h₀ : ∀ m : N, (∀ i, g i • m = 0) → m = 0) (h₁ : ∀ m : N, (∀ i, κ (g i) • m = 0) → m = 0) :
    ∃ τ' : ↥(Ideal.span (Set.range g) • (⊤ : Submodule H N)) ≃+
        ↥(Ideal.span (Set.range g) • (⊤ : Submodule H N)),
      ∀ i (m : N) (z : ↥(Ideal.span (Set.range g) • (⊤ : Submodule H N))),
        (z : N) = g i • m → (τ' z : N) = g' i • τ m := by
  set P := Ideal.span (Set.range g) • (⊤ : Submodule H N)
  set F := (Finsupp.lsum H fun i => LinearMap.lsmul H N (g i) : (ι →₀ N) →ₗ[H] N) with hF
  set F' := (Finsupp.lsum H fun i => LinearMap.lsmul H N (g' i) : (ι →₀ N) →ₗ[H] N) with hF'
  have hr : LinearMap.range F = P := range_lsum_lsmul g
  have hr' : LinearMap.range F' = P := by rw [range_lsum_lsmul, hs]
  let t := Finsupp.mapRange.addEquiv (ι := ι) τ
  have key (i : ι) (x : ι →₀ N) : κ (g i) • F' (t x) = g' i • τ (F x) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | single j m => simp [hF, hF', t, hτ, smul_smul, hg i j, mul_comm]
  have hker (x : ι →₀ N) : F x = 0 ↔ F' (t x) = 0 := by
    refine ⟨fun hx => h₁ _ fun i => by rw [key, hx, map_zero, smul_zero], fun hx => ?_⟩
    refine τ.injective ((h₀ _ fun i => ?_).trans (map_zero τ).symm)
    have hi : g i ∈ Ideal.span (Set.range g') := hs ▸ Ideal.subset_span ⟨i, rfl⟩
    have hle : Ideal.span (Set.range g') ≤ (LinearMap.toSpanSingleton H N (τ (F x))).ker :=
      Ideal.span_le.2 <| by
        rintro - ⟨j, rfl⟩
        simpa [hx] using (key j x).symm
    simpa using hle hi
  let A : (ι →₀ N) →+ P := F.toAddMonoidHom.codRestrict P fun x => hr ▸ ⟨x, rfl⟩
  let A' : (ι →₀ N) →+ P :=
    (F'.toAddMonoidHom.comp t.toAddMonoidHom).codRestrict P fun x => hr' ▸ ⟨t x, rfl⟩
  have hA : Function.Surjective A := fun z => by
    obtain ⟨x, hx⟩ := hr.ge z.2
    exact ⟨x, Subtype.ext hx⟩
  have hA' : Function.Surjective A' := fun z => by
    obtain ⟨x, hx⟩ := hr'.ge z.2
    exact ⟨t.symm x, Subtype.ext <| by simpa [A'] using hx⟩
  obtain ⟨τ', hτ'⟩ := exists_addEquiv_of_ker hA hA' fun x => by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact hker x
  refine ⟨τ', fun i m z hz => ?_⟩
  have hz' : z = A (Finsupp.single i m) := Subtype.ext <| by simp [A, hF, hz]
  rw [hz', hτ']
  change F' (t (Finsupp.single i m)) = _
  simp [hF', t]

/-- A semilinear automorphism of a module gives one of `I ^ n N`, if it moves the generators of the
ideal `I` by a common factor. -/
theorem exists_semilinear_pow_smul {κ : H ≃+* H} {τ : N ≃+ N}
    (hτ : ∀ (c : H) m, τ (c • m) = κ c • τ m) {h h' : ι → H}
    (hs : Ideal.span (Set.range h') = Ideal.span (Set.range h))
    (hh : ∀ i j, κ (h i) * h' j = κ (h j) * h' i)
    (h₀ : ∀ m : N, (∀ i, h i • m = 0) → m = 0) (h₁ : ∀ m : N, (∀ i, κ (h i) • m = 0) → m = 0)
    (n : ℕ) : ∃ τ' : ↥(Ideal.span (Set.range h) ^ n • (⊤ : Submodule H N)) ≃+
        ↥(Ideal.span (Set.range h) ^ n • (⊤ : Submodule H N)),
      ∀ (f : Fin n → ι) (m : N) (z : ↥(Ideal.span (Set.range h) ^ n • (⊤ : Submodule H N))),
        (z : N) = (∏ l, h (f l)) • m → (τ' z : N) = (∏ l, h' (f l)) • τ m := by
  rw [span_range_pow]
  refine exists_semilinear_smul hτ ?_ (fun f f' => ?_)
    (fun m hm => eq_zero_of_forall_prod_smul h₀ hm) fun m hm =>
    eq_zero_of_forall_prod_smul h₁ fun f => by simpa using hm f
  · rw [← span_range_pow, ← span_range_pow, hs]
  · simp only [map_prod, ← Finset.prod_mul_distrib, hh (f _)]

end StatementNotions.GenusOne
