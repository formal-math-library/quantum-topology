/-
No torsion on a slice.
-/
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.LinearCombination

/-!
# No torsion on a slice

Lemmas only.  Let `M` be a finite torsion-free module over a noetherian domain of characteristic
zero, with a connection along a field that maps a prime element `y` to one.  Then `M / y M` has no
torsion: if `r m` is divisible by `y`, then the connection shows that up to multiples of `y` the
element `m` is divisible by all powers of `y`, with denominators prime to `y`; as `M` is a submodule
of a free module, the lemma of Artin and Rees makes `m` a multiple of `y`.

## Main results

* `StatementNotions.GenusOne.exists_injective_linearMap_pi`: a finite torsion-free module is a
  submodule of a free module.
* `StatementNotions.GenusOne.eq_zero_of_map_smul_eq_zero`: flat extensions of such a module.
* `StatementNotions.GenusOne.exists_eq_smul_of_smul_eq`: **no torsion** on the slice.
-/

open Module TensorProduct

namespace StatementNotions.GenusOne

variable {O M : Type*} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M] [Module.Finite O M]
  [IsTorsionFree O M]

variable (O M) in
/-- **A finite torsion-free module over a domain is a submodule of a free module.** -/
theorem exists_injective_linearMap_pi :
    ∃ (ι : Type) (_ : Finite ι) (f : M →ₗ[O] ι → O), Function.Injective f := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := O) (M := M)
  obtain ⟨I, hI, hI'⟩ := exists_maximal_linearIndepOn O s
  have key (i : Fin n) : ∃ a : O, a ≠ 0 ∧ a • s i ∈ Submodule.span O (s '' I) := by
    by_cases hi : i ∈ I
    · exact ⟨1, one_ne_zero, by
        rw [one_smul]
        exact Submodule.subset_span (Set.mem_image_of_mem s hi)⟩
    · exact hI' i hi
  choose a ha ha' using key
  have hA : ∏ i, a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ha i
  have hN (m : M) :
      LinearMap.lsmul O M (∏ i, a i) m ∈ Submodule.span O (Set.range fun i : I => s i) := by
    rw [← Set.image_eq_range]
    have hm : m ∈ Submodule.span O (Set.range s) := hs ▸ Submodule.mem_top
    refine (Submodule.span_le
      (p := (Submodule.span O (s '' I)).comap (LinearMap.lsmul O M _))).2 ?_ hm
    rintro _ ⟨i, rfl⟩
    obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    change (∏ i, a i) • s i ∈ Submodule.span O (s '' I)
    rw [hb, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (ha' i)
  let e := (Basis.span hI).equivFun
  refine ⟨I, inferInstance, e.toLinearMap ∘ₗ (LinearMap.lsmul O M (∏ i, a i)).codRestrict _ hN,
    e.injective.comp fun x y hxy => smul_right_injective M hA (congrArg Subtype.val hxy)⟩

/-- **A flat extension of a finite torsion-free module over a domain** has no torsion with respect
to the images of the domain by an automorphism. -/
theorem eq_zero_of_map_smul_eq_zero {S : Type*} [CommRing S] [Algebra O S] [Module.Flat O S]
    (ψ : S ≃+* S) {r : O} (hr : r ≠ 0) {x : S ⊗[O] M} (h : ψ (algebraMap O S r) • x = 0) :
    x = 0 := by
  classical
  obtain ⟨ι, _, f, hf⟩ := exists_injective_linearMap_pi O M
  have := Fintype.ofFinite ι
  let j := (piScalarRight O S S ι).toLinearMap ∘ₗ f.baseChange S
  have hj : Function.Injective j := (piScalarRight O S S ι).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap f hf)
  refine hj (funext fun i => ?_)
  have hi : r • ψ.symm (j x i) = 0 := ψ.injective <| by
    simpa [Algebra.smul_def] using congrFun (congrArg j h) i
  rw [map_zero]
  exact (map_eq_zero_iff ψ.symm ψ.symm.injective).1 ((smul_eq_zero.1 hi).resolve_left hr)

/-- **No torsion on a slice**: a finite torsion-free module with a connection along a field that
moves `y` has no torsion modulo `y`. -/
theorem exists_eq_smul_of_smul_eq [IsNoetherianRing O] [Algebra ℚ O] (ξ : Derivation ℤ O O) {y : O}
    (hy : Prime y) (hξ : ξ y = 1) (D : M →+ M)
    (hD : ∀ (r : O) (m : M), D (r • m) = ξ r • m + r • D m) {r : O} (hr : ¬ y ∣ r) {m m' : M}
    (h : r • m = y • m') : ∃ m'', m = y • m'' := by
  -- up to multiples of `y` the element is divisible by all powers of `y`, with such denominators
  have key (k : ℕ) : ∃ (a m' : M) (s : O), ¬ y ∣ s ∧ s • (m - y • a) = y ^ (k + 1) • m' := by
    induction k with
    | zero => exact ⟨0, m', r, hr, by simpa using h⟩
    | succ k ih =>
      obtain ⟨a, m', s, hs, h1⟩ := ih
      set m₁ := m - y • a
      obtain ⟨c, hc⟩ : ∃ c : O, c * (k + 1) = 1 := ⟨algebraMap ℚ O (k + 1)⁻¹, by
        rw [show ((k : O) + 1) = algebraMap ℚ O (k + 1) by simp, ← map_mul,
          inv_mul_cancel₀ (by positivity), map_one]⟩
      have h2 : ξ s • m₁ + s • D m₁ = ((k + 1) * y ^ k) • m' + y ^ (k + 1) • D m' := by
        rw [← hD, h1, hD, ξ.leibniz_pow, hξ]
        simp
      refine ⟨a + c • D m₁, (c * ξ s) • m' - (c * s) • D m', s * s,
        fun h => (hy.dvd_or_dvd h).elim hs hs, ?_⟩
      have h3 : m - y • (a + c • D m₁) = m₁ - (c * y) • D m₁ := by
        simp only [m₁]
        module
      rw [h3]
      linear_combination (norm := module) (s + c * y * ξ s) • h1 - (c * y * s) • h2 -
        congrArg (fun a : O => (s * y ^ (k + 1) * a) • m') hc
  -- by Artin and Rees high powers of `y` give multiples in the module
  obtain ⟨ι, _, f, hf⟩ := exists_injective_linearMap_pi O M
  obtain ⟨k, hk⟩ := (Ideal.span {y}).exists_pow_inf_eq_pow_smul (LinearMap.range f)
  obtain ⟨a, m₁, s, hs, h1⟩ := key k
  have h2 : f (m - y • a) ∈ Ideal.span {y} ^ (k + 1) • (⊤ : Submodule O (ι → O)) := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    have h3 (i : ι) : y ^ (k + 1) ∣ f (m - y • a) i := by
      refine hy.pow_dvd_of_dvd_mul_left _ hs ⟨f m₁ i, ?_⟩
      exact congrFun ((f.map_smul _ _).symm.trans ((congrArg f h1).trans (f.map_smul _ _))) i
    choose b hb using h3
    exact ⟨b, trivial, funext fun i => (hb i).symm⟩
  have h3 := (hk (k + 1) k.le_succ).le ⟨h2, LinearMap.mem_range_self f _⟩
  rw [Nat.add_sub_cancel_left, pow_one] at h3
  replace h3 := Submodule.smul_mono le_rfl inf_le_right h3
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h3
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := h3
  refine ⟨a + b, ?_⟩
  rw [smul_add, hf ((f.map_smul y b).trans hb), add_sub_cancel]

end StatementNotions.GenusOne
