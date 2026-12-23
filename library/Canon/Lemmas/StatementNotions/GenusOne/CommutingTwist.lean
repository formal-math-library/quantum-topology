/-
Two commuting actions on a module whose dual is free over one of them.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Trace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The twist of two commuting actions

Let `P` be a module over a commutative ring `S` on which an algebra `F` acts through `l`, such that
every functional on `P` is `p ∘ l f` for exactly one `f` in `F`. Then every endomorphism of `P` acts
on `p` as an element of `F`. If a Hopf algebra `U` acts on `P` through `r` and the two actions
commute, this gives an algebra homomorphism `θ` from `U` to `F`, the twist of the two actions.

## Main results

* `StatementNotions.GenusOne.exists_dualProjection`: endomorphisms act on `p` as elements of `F`.
* `StatementNotions.GenusOne.exists_algHom_antipode_eq`: the twist `θ` of two commuting actions.
* `StatementNotions.GenusOne.mem_twistedCommutators_iff`: the twisted commutators with the elements
  of `U` span all twisted commutators of `F`.
-/

open HopfAlgebra Module

namespace StatementNotions.GenusOne

variable {k S P F U : Type*} [CommRing S] [AddCommGroup P] [Module S P] [Ring F] [Algebra S F]
  {p : Dual S P} {l : F →ₐ[S] End S P}

/-- **Endomorphisms act on a free functional**: if the dual of `P` is free over `F` with the
generator `p`, every endomorphism of `P` acts on `p` as an element of `F`. -/
theorem exists_dualProjection (hp : Function.Bijective fun f : F => p ∘ₗ l f) :
    ∃ π : End S P →ₗ[S] F, (∀ b, p ∘ₗ l (π b) = p ∘ₗ b) ∧ (∀ f, π (l f) = f) ∧
      ∀ b c, π (b * c) = π (l (π b) * c) := by
  let C : End S P →ₗ[S] Dual S P := LinearMap.llcomp S P P S p
  let e : F ≃ₗ[S] Dual S P := LinearEquiv.ofBijective (C ∘ₗ l.toLinearMap) hp
  have h (b : End S P) : p ∘ₗ l (e.symm (C b)) = p ∘ₗ b := e.apply_symm_apply (C b)
  refine ⟨e.symm.toLinearMap ∘ₗ C, h, fun f => e.symm_apply_apply f, fun b c => ?_⟩
  refine congrArg e.symm ?_
  exact congrArg (· ∘ₗ c) (h b).symm

/-- **The twist of two commuting actions**: if the action of a Hopf algebra with bijective antipode
on `P` commutes with that of `F`, its action on the generator `p` is an algebra homomorphism to `F`
after the antipode. -/
theorem exists_algHom_antipode_eq [CommRing k] [Algebra k S] [Module k P] [IsScalarTower k S P]
    [Algebra k F] [IsScalarTower k S F] [Ring U] [HopfAlgebra k U]
    (hS : Function.Bijective (antipode k (A := U))) {π : End S P →ₗ[S] F} (hπl : ∀ f, π (l f) = f)
    (hπ : ∀ b c, π (b * c) = π (l (π b) * c)) {r : U →ₐ[k] End S P}
    (hr : ∀ f u, Commute (l f) (r u)) : ∃ θ : U →ₐ[k] F, ∀ u, π (r u) = θ (antipode k u) := by
  let e : U ≃ₗ[k] U := LinearEquiv.ofBijective (antipode k) hS
  have hmul (u v : U) : π (r (u * v)) = π (r v) * π (r u) := by
    rw [map_mul, hπ, (hr _ _).eq, hπ, ← map_mul, hπl]
  let L : U →ₗ[k] F := π.restrictScalars k ∘ₗ r.toLinearMap ∘ₗ e.symm.toLinearMap
  refine ⟨AlgHom.ofLinearMap L ?_ fun u v => ?_, fun u => ?_⟩
  · have h : e.symm 1 = 1 := (LinearEquiv.symm_apply_eq e).2 (antipode_one (R := k)).symm
    change π (r (e.symm 1)) = 1
    rw [h, map_one, ← map_one l, hπl]
  · have h : e.symm (u * v) = e.symm v * e.symm u := (LinearEquiv.symm_apply_eq e).2 (by
      refine Eq.trans ?_ (antipode_mul_antidistrib (R := k) _ _).symm
      exact congrArg₂ (· * ·) (e.apply_symm_apply u).symm (e.apply_symm_apply v).symm)
    exact (congrArg (fun u => π (r u)) h).trans (hmul _ _)
  · exact congrArg (fun u => π (r u)) (e.symm_apply_apply u).symm

/-- The twisted commutators with the generators of `F` are enough: already over `k` they span all
twisted commutators. -/
theorem mem_twistedCommutators_iff [CommRing k] [Algebra k S] [Algebra k F] [IsScalarTower k S F]
    [Ring U] [Algebra k U] {j θ : U →ₐ[k] F} (hj : Submodule.span S (Set.range j) = ⊤) {ψ : S →+* S}
    {θ' : F →+* F} (hθ : ∀ u, θ' (j u) = θ u)
    (hψ : ∀ s, θ' (algebraMap S F s) = algebraMap S F (ψ s))
    (hJ : ∀ s, ψ s - s ∈ Ideal.span {t | ∃ u, θ u - j u = algebraMap S F t ∧
      j u ∈ Subalgebra.center S F}) (f : F) :
    f ∈ twistedCommutators S θ' ↔ f ∈ Submodule.span k {x | ∃ f u, θ u * f - f * j u = x} := by
  let N := Submodule.span k {x | ∃ f u, θ u * f - f * j u = x}
  have hN (s : S) {x : F} (hx : x ∈ N) : s • x ∈ N := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨f, u, rfl⟩ := h
      exact Submodule.subset_span ⟨s • f, u, by
        rw [mul_smul_comm, smul_mul_assoc, smul_sub]⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ h h' => rw [smul_add]; exact add_mem h h'
    | smul c x _ h => rw [smul_comm]; exact Submodule.smul_mem _ c h
  have hid (t : S) (ht : t ∈ Ideal.span {t | ∃ u, θ u - j u = algebraMap S F t ∧
      j u ∈ Subalgebra.center S F}) (c : F) : t • c ∈ N := by
    induction ht using Submodule.span_induction with
    | mem t h =>
      obtain ⟨u, hu, hc⟩ := h
      refine Submodule.subset_span ⟨c, u, ?_⟩
      rw [Algebra.smul_def, ← hu, sub_mul, Subalgebra.mem_center_iff.1 hc c]
    | zero => rw [zero_smul]; exact zero_mem _
    | add s t _ _ h h' => rw [add_smul]; exact add_mem h h'
    | smul s t _ h => rw [smul_assoc]; exact hN s h
  have key (a b : F) : θ' a * b - b * a ∈ N := by
    have ha : a ∈ Submodule.span S (Set.range j) := hj ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a h =>
      obtain ⟨u, rfl⟩ := h
      exact Submodule.subset_span ⟨b, u, by rw [hθ]⟩
    | zero => simp
    | add a c _ _ h h' =>
      have := add_mem h h'
      rwa [← add_sub_add_comm, ← add_mul, ← mul_add, ← map_add] at this
    | smul s a _ h =>
      have hs : θ' (s • a) * b - b * (s • a) =
          ψ s • (θ' a * b - b * a) + (ψ s - s) • (b * a) := by
        rw [Algebra.smul_def s a, map_mul, hψ, ← Algebra.smul_def, ← Algebra.smul_def,
          smul_mul_assoc, mul_smul_comm, smul_sub, sub_smul, sub_add_sub_cancel]
      exact hs ▸ add_mem (hN (ψ s) h) (hid _ (hJ s) (b * a))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x h =>
      obtain ⟨⟨a, b⟩, rfl⟩ := h
      exact key a b
    | zero => exact zero_mem _
    | add x y _ _ h h' => exact add_mem h h'
    | smul s x _ h => exact hN s h
  · induction h using Submodule.span_induction with
    | mem x h =>
      obtain ⟨b, u, rfl⟩ := h
      exact Submodule.subset_span ⟨(j u, b), by simp only [hθ]⟩
    | zero => exact zero_mem _
    | add x y _ _ h h' => exact add_mem h h'
    | smul c x _ h => exact Submodule.smul_of_tower_mem _ c h

end StatementNotions.GenusOne
