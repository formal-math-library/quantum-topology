/-
The action of an element of the Weyl group on an extension of the functions near a point of a torus.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CoveringWeyl
import Canon.Lemmas.StatementNotions.GenusOne.FixedChamber
import Canon.Lemmas.StatementNotions.GenusOne.GermTwist
import Canon.Lemmas.StatementNotions.GenusOne.PointStabiliser
import Canon.Lemmas.StatementNotions.GenusOne.SemilinearExtension
import Canon.Lemmas.StatementNotions.GenusOne.TorusTrace

/-!
# A twist of the functions on pairs of a point and an eigenvalue

Lemmas only: an automorphism of a ring `S` over the germs at a point of a torus that the stabiliser
of the point fixes, and an element `v` of the Weyl group with the same action on these germs.

## Main results

* `StatementNotions.GenusOne.exists_ringEquiv_forall_smul`: both give an automorphism of the extension
  of `S` by all germs.
* `StatementNotions.GenusOne.FixesRegular.exists_basis_isUnit_trace`: **its trace** over the germs
  that the stabiliser of a root fixes is a unit, for a root that `v` fixes.
-/

noncomputable section

open ChainFactorization Module Multiplicative QuantumGroup
open FurtherNotions.QuantumGroup.ReductiveDatum
open scoped TensorProduct

namespace StatementNotions.GenusOne

/-- An automorphism of an extension `S` of the germs that the stabiliser of a point fixes, which is
there the action of an element `v` of the group, extends to `S ⊗ K`. -/
theorem exists_ringEquiv_forall_smul {k M : Type*} [Field k] [AddCommGroup M]
    {W : Subgroup (M ≃ₗ[ℤ] M)} {L : AddSubgroup M} (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L)
    {s : Multiplicative M →* kˣ} {v : M ≃ₗ[ℤ] M} (hv : v ∈ W)
    (hvs : ∀ x ∈ L, s (ofAdd (v x)) = s (ofAdd x)) {R S : Type*} [CommRing R] [CommRing S]
    [Algebra (stableGerms W s) R] [Algebra R S] {ψ : S ≃+* S}
    (hψ : ∀ b b' : stableGerms W s, (b' : torusGerm k M) = v • (b : torusGerm k M) →
      ψ (algebraMap R S (algebraMap _ R b)) = algebraMap R S (algebraMap _ R b')) :
    ∃ κ : S ⊗[R] (R ⊗[stableGerms W s] torusGerm k M) ≃+*
        S ⊗[R] (R ⊗[stableGerms W s] torusGerm k M),
      ∀ a r y, κ (a ⊗ₜ (r ⊗ₜ y)) = ψ (a * algebraMap R S r) ⊗ₜ (1 ⊗ₜ (v • y)) := by
  have hvs' (x : M) (hx : x ∈ L) : s (ofAdd (v⁻¹ x)) = s (ofAdd x) := by
    have h := L.add_mem (hW v⁻¹ (W.inv_mem hv) x) hx
    rw [sub_add_cancel] at h
    rw [← hvs _ h]
    exact congrArg (fun y => s (ofAdd y)) (v.apply_symm_apply x)
  let σ : stableGerms W s ≃+* stableGerms W s :=
    { toFun := fun z => ⟨v • (z : torusGerm k M), smul_mem_stableGerms hW hv hvs z.2⟩
      invFun := fun z => ⟨v⁻¹ • (z : torusGerm k M),
        smul_mem_stableGerms hW (W.inv_mem hv) hvs' z.2⟩
      left_inv := fun z => Subtype.ext (inv_smul_smul v (z : torusGerm k M))
      right_inv := fun z => Subtype.ext (smul_inv_smul v (z : torusGerm k M))
      map_mul' := fun z z' => Subtype.ext (smul_mul' v (z : torusGerm k M) z')
      map_add' := fun z z' => Subtype.ext (smul_add v (z : torusGerm k M) z') }
  exact exists_ringEquiv_forall_tmul (σ := σ) (v := MulSemiringAction.toRingEquiv _ _ v)
    (fun b => hψ b (σ b) rfl) fun b => rfl

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ M : Type*} [AddCommGroup Λ] [Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup M] [Free ℤ M] [Module.Finite ℤ M]
  {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M} {f : Λ →+ M}

/-- **The trace of the twist** over the germs that the stabiliser of a root `c` of the point fixes
is a unit if `v` fixes the image of `c`. -/
theorem FixesRegular.exists_basis_isUnit_trace (hC : G'.cartan = G.cartan)
    (hroot : ∀ i, f (G.root i) = G'.root i) (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)
    (hG' : ∀ μ : I → ℤ, ∃ x, ∀ i, G'.coroot i x = μ i) {s : Multiplicative M →* ℂˣ} {v : Λ ≃ₗ[ℤ] Λ}
    (hv : FixesRegular G (s.comp (AddMonoidHom.toMultiplicative f)) v)
    {W : Subgroup (M ≃ₗ[ℤ] M)} (hW : W = Subgroup.closure (Set.range (rootDatum G').reflection))
    {v' : M ≃ₗ[ℤ] M} (hv'W : v' ∈ W) (hv' : ∀ x, v' (f x) = f (v x))
    {c : Multiplicative M →* ℂˣ} {l : ℕ} (hc : c ^ l = s)
    (hvc : ∀ x, c (ofAdd (f (v x))) = c (ofAdd (f x))) {R S : Type*} [CommRing R] [CommRing S]
    [Algebra (stableGerms W s) R] [Algebra R S]
    {κ : S ⊗[R] (R ⊗[stableGerms W s] torusGerm ℂ M) →+*
      S ⊗[R] (R ⊗[stableGerms W s] torusGerm ℂ M)}
    (hκ : ∀ y, κ (1 ⊗ₜ (1 ⊗ₜ y)) = 1 ⊗ₜ (1 ⊗ₜ (v' • y))) :
    ∃ (n : ℕ) (e : Basis (Fin n) (stableGerms W c) (torusGerm ℂ M)) (T : Fin n → Fin n → S),
      (∀ i, κ (1 ⊗ₜ (1 ⊗ₜ e i)) = ∑ j, T i j ⊗ₜ (1 ⊗ₜ e j)) ∧ IsUnit (∑ i, T i i) := by
  obtain ⟨ε, hε⟩ := exists_equiv_forall_root_eq hC hroot hcoroot
  obtain ⟨-, -, x, hx, -, hxs, -⟩ := hv.exists_dominant
  have hP : stableGerms W c = FixedPoints.subalgebra ℂ (torusGerm ℂ M) (pointWeylGroup G' c) := by
    have h := pointStabiliser_eq_pointWeylGroup hG' c
    rw [← hW] at h
    generalize pointWeylGroup G' c = B at h
    subst h
    rfl
  obtain ⟨n, e, T, hT, hT0⟩ : ∃ (n : ℕ) (e : Basis (Fin n) (stableGerms W c) (torusGerm ℂ M))
      (T : Matrix (Fin n) (Fin n) ℂ), (∀ j, v' • e j = ∑ i, T i j • e i) ∧ T.trace ≠ 0 := by
    rw [hP]
    refine exists_basis_torusGerm_trace_ne_zero (hW ▸ hv'W) (fun β hβ => ?_) (l := f x)
      (by rw [hv', hx]) fun β hβ => ?_
    · obtain ⟨β, rfl⟩ := ε.surjective β
      rw [(hε β).1] at hβ ⊢
      rw [hv', hvc, hβ]
    · obtain ⟨β, rfl⟩ := ε.surjective β
      rw [(hε β).1] at hβ
      rw [(hε β).2]
      refine hxs β ?_
      rw [← hc]
      exact (congrArg (· ^ l) hβ).trans (one_pow l)
  let g : ℂ →+* S := (algebraMap R S).comp ((algebraMap _ R).comp (algebraMap ℂ (stableGerms W s)))
  refine ⟨n, e, fun i j => g (T j i), fun i => ?_, ?_⟩
  · rw [hκ, hT, TensorProduct.tmul_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h (z : ℂ) (y : torusGerm ℂ M) : (1 : R) ⊗ₜ[stableGerms W s] (z • y) =
        algebraMap _ R (algebraMap ℂ (stableGerms W s) z) • 1 ⊗ₜ y := by
      rw [← algebraMap_smul (stableGerms W s) z y, ← TensorProduct.smul_tmul,
        TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
    rw [h, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  · rw [← map_sum]
    exact (isUnit_iff_ne_zero.2 hT0).map g

end StatementNotions.GenusOne

end
