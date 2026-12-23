/-
Torsion in the twisted cocentre near a commuting pair is seen on the blocks that the twist fixes.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BlockTwist
import Canon.Lemmas.StatementNotions.GenusOne.ExtendedBlocks

/-!
# The permutation of the blocks by a twist

The blocks of an algebra over a point of a torus are permuted by the twist that belongs to a
commuting pair.  Torsion in the twisted cocentre is seen on the blocks that it fixes.

## Main results

* `StatementNotions.GenusOne.mem_twistedCommutators_of_fixed_blocks`: torsion in terms of the blocks.
* `StatementNotions.GenusOne.exists_perm_twist_tmul_single_eq`: the permutation of the blocks.
-/

noncomputable section

open AddMonoidAlgebra Multiplicative TensorProduct

namespace StatementNotions.GenusOne

/-- **Torsion in the twisted cocentre** of an algebra with central idempotents that the automorphism
permutes is seen on the blocks that it fixes. -/
theorem mem_twistedCommutators_of_fixed_blocks {ι : Type*} [Finite ι] [DecidableEq ι]
    {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring A] [Algebra R A] {K : ι → Type*}
    [∀ i, CommRing (K i)] {γ : (∀ i, K i) →+* Subring.center A} {F : ι → Type*} [∀ i, Ring (F i)]
    [∀ i, Algebra R (F i)] {p : ∀ i, A →ₐ[R] F i} (hp : ∀ i, Function.Surjective (p i))
    (hpγ : ∀ i a, p i a = 0 ↔ (γ (Pi.single i 1) : A) * a = 0) {θ : S ⊗[R] A ≃+* S ⊗[R] A}
    {π : ι → ι} (hπ : ∀ i, θ (1 ⊗ₜ (γ (Pi.single i 1) : A)) = 1 ⊗ₜ (γ (Pi.single (π i) 1) : A))
    {f : S} (hf : ∀ i, π i = i → ∀ θ' : S ⊗[R] F i ≃+* S ⊗[R] F i,
      (∀ a, θ' (Algebra.TensorProduct.map (.id S S) (p i) a) =
        Algebra.TensorProduct.map (.id S S) (p i) (θ a)) →
      ∀ m, f • m ∈ twistedCommutators S (θ' : S ⊗[R] F i →+* S ⊗[R] F i) →
        m ∈ twistedCommutators S (θ' : S ⊗[R] F i →+* S ⊗[R] F i))
    {m : S ⊗[R] A} (hm : f • m ∈ twistedCommutators S (θ : S ⊗[R] A →+* S ⊗[R] A)) :
    m ∈ twistedCommutators S (θ : S ⊗[R] A →+* S ⊗[R] A) := by
  have := Fintype.ofFinite ι
  refine mem_twistedCommutators_of_blocks_baseChange (e := fun i => (γ (Pi.single i 1) : A))
    (fun i a => (Subring.mem_center_iff.1 (γ (Pi.single i 1)).2 a).symm) ?_ ?_ hπ p hp hpγ hf hm
  · refine (AddSubmonoidClass.coe_finsetSum _ _).symm.trans ?_
    rw [← map_sum, show ∑ i, Pi.single i (1 : K i) = 1 from Finset.univ_sum_single 1, map_one,
      Subring.coe_one]
  · intro i j
    rw [← Subring.coe_mul, ← map_mul]
    split_ifs with h
    · subst h
      rw [← Pi.single_mul, one_mul]
    · rw [← Pi.single_mul_left, Pi.single_eq_of_ne h, mul_zero, Pi.single_zero, map_zero,
        Subring.coe_zero]

variable {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {W : Subgroup (M ≃ₗ[ℤ] M)} [Finite W] {L : AddSubgroup M} {s : Multiplicative M →* ℂˣ}
  {l m : ℕ} {ι : Type*} [DecidableEq ι] {c : ι → Multiplicative M →* ℂˣ}

/-- **The permutation of the blocks** by the twist that acts on the germs at the point by an element
`v` of the Weyl group.  On the blocks whose point `v` fixes, the twist acts on the germs by `v`. -/
theorem exists_perm_twist_tmul_single_eq (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L) {N : ℕ}
    (hNl : N.Coprime l) (hL : ∀ x : M, N • x ∈ L) (hl : l ≠ 0) (hm : m ≠ 0)
    (hc : ∀ i, c i ^ l = s) (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)
    -- the algebra
    {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring A] [Algebra R A] [Module.Flat R A]
    {κ : stableGerms W s →+* R} (hκ : ∀ y, y ≠ 0 → algebraMap R S (κ y) ∈ nonZeroDivisors S)
    {h : torusInvariants ℂ W → A} {γ : (∀ i, stableGerms W (c i)) →+* Subring.center A}
    (hγκ : ∀ y, (γ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y : A) =
      algebraMap R A (κ y))
    (hγh : ∀ f, (γ fun i => expandInvariants W (c i) m f : A) = h f)
    -- the twist
    {v : M ≃ₗ[ℤ] M} (hv : v ∈ W) (hvs : ∀ x ∈ L, s (.ofAdd (v x)) = s (.ofAdd x))
    {θ : S ⊗[R] A ≃+* S ⊗[R] A} {ψ : S → S} (hθψ : ∀ a, θ (a ⊗ₜ 1) = ψ a ⊗ₜ 1)
    (hψ : ∀ y y' : stableGerms W s, (y' : torusGerm ℂ M) = v • (y : torusGerm ℂ M) →
      ψ (algebraMap R S (κ y)) = algebraMap R S (κ y'))
    (hθ : ∀ f : torusInvariants ℂ W, f.1 ∈ (mapDomainAlgHom ℂ ℂ L.subtype).range →
      θ (1 ⊗ₜ h f) = 1 ⊗ₜ h f) :
    ∃ π : Equiv.Perm ι,
      (∀ i, ∃ u ∈ pointStabiliser W s,
        ∀ x ∈ L, movePoint (v * u) (c i) (.ofAdd x) = c (π i) (.ofAdd x)) ∧
      (∀ i, θ (1 ⊗ₜ (γ (Pi.single i 1) : A)) = 1 ⊗ₜ (γ (Pi.single (π i) 1) : A)) ∧
      ∀ i, (∀ x ∈ L, c i (.ofAdd (v x)) = c i (.ofAdd x)) →
        ∀ z z' : stableGerms W (c i), (z' : torusGerm ℂ M) = v • (z : torusGerm ℂ M) →
          θ (1 ⊗ₜ (γ (Pi.single i z) : A)) = 1 ⊗ₜ (γ (Pi.single i z') : A) := by
  obtain ⟨π, hπ⟩ := exists_perm_forall_movePoint_eq hW hNl hL hc hinj hsurj hv hvs
  refine ⟨π, fun i => ?_, fun i => ?_, fun i hi z z' hz => ?_⟩
  · obtain ⟨u, hu, hui, -⟩ := hπ i
    exact ⟨u, hu, hui⟩
  · obtain ⟨u, hu, hui, -⟩ := hπ i
    exact twist_tmul_single_eq hW hNl hL hl hm hc hinj hsurj hκ hγκ hγh hv hvs hθψ hψ hθ hu hui
      (smul_one _).symm
  · refine twist_tmul_single_eq hW hNl hL hl hm hc hinj hsurj hκ hγκ hγh hv hvs hθψ hψ hθ
      (one_mem _) (fun x hx => ?_) ((mul_one v).symm ▸ hz)
    have h2 : v⁻¹ x ∈ L := by
      have h := L.add_mem (hW v⁻¹ (W.inv_mem hv) x) hx
      rwa [sub_add_cancel] at h
    rw [mul_one]
    exact (hi _ h2).symm.trans (congrArg (fun y => c i (.ofAdd y)) (v.apply_symm_apply x))

end StatementNotions.GenusOne

end
