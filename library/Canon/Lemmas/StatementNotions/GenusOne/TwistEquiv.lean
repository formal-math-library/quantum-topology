/-
Twists that extend to automorphisms of an algebra over a local ring.
-/
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Semilinear automorphisms over a local ring

Let `S` be a noetherian local ring with an automorphism `ψ`, and `F` the base change to `S` of a
finite algebra `U`.  A homomorphism `θ : U → F` over `ψ` that is injective on the fibre of `F` at
the closed point extends to a `ψ`-semilinear automorphism of `F`.

## Main results

* `StatementNotions.GenusOne.injective_of_surjective_semilinear`,
  `StatementNotions.GenusOne.surjective_of_injective_semilinear`: semilinear endomorphisms of
  noetherian and of artinian modules.
* `StatementNotions.GenusOne.exists_ringEquiv_apply_eq`: the extension.
-/

open IsLocalRing TensorProduct

namespace StatementNotions.GenusOne

section Semilinear

variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M] {ψ : S ≃+* S} {f : M →+ M}
  (hf : ∀ s x, f (s • x) = ψ s • f x)
include hf

/-- The iterates of a semilinear map are semilinear. -/
theorem iterate_apply_smul (n : ℕ) (s : S) (x : M) : f^[n] (s • x) = ψ^[n] s • f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hf, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- A surjective semilinear endomorphism of a noetherian module is injective. -/
theorem injective_of_surjective_semilinear [IsNoetherian S M] (h : Function.Surjective f) :
    Function.Injective f := by
  let K : ℕ →o Submodule S M :=
    { toFun := fun n =>
        { carrier := {x | f^[n] x = 0}
          add_mem' := fun {x y} hx hy => by
            rw [Set.mem_ofPred_eq, iterate_map_add, hx, hy, add_zero]
          zero_mem' := iterate_map_zero f n
          smul_mem' := fun s x hx => by
            rw [Set.mem_ofPred_eq, iterate_apply_smul hf, hx, smul_zero] }
      monotone' := monotone_nat_of_le_succ fun n x hx => by
        change f^[n + 1] x = 0
        rw [Function.iterate_succ_apply', show f^[n] x = 0 from hx, map_zero] }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherian S M› K
  refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := h.iterate n x
  have h1 : y ∈ K (n + 1) := by
    change f^[n + 1] y = 0
    rw [Function.iterate_succ_apply', hx]
  rwa [← hn _ n.le_succ] at h1

/-- An injective semilinear endomorphism of an artinian module is surjective. -/
theorem surjective_of_injective_semilinear [IsArtinian S M] (h : Function.Injective f) :
    Function.Surjective f := by
  let N : ℕ →o (Submodule S M)ᵒᵈ :=
    { toFun := fun n => OrderDual.toDual
        { carrier := Set.range f^[n]
          add_mem' := by
            rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
            exact ⟨x + y, iterate_map_add f n x y⟩
          zero_mem' := ⟨0, iterate_map_zero f n⟩
          smul_mem' := by
            rintro s _ ⟨x, rfl⟩
            obtain ⟨t, rfl⟩ := ψ.surjective.iterate n s
            exact ⟨t • x, iterate_apply_smul hf n t x⟩ }
      monotone' := monotone_nat_of_le_succ fun n => by
        rintro _ ⟨x, rfl⟩
        exact ⟨f x, rfl⟩ }
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes N
  intro x
  have h1 : f^[n] x ∈ OrderDual.ofDual (N n) := ⟨x, rfl⟩
  rw [hn _ n.le_succ] at h1
  obtain ⟨y, hy⟩ := h1
  exact ⟨y, h.iterate n hy⟩

end Semilinear

/-- **A twist extends to an automorphism** of the algebra over a local ring, if it is injective on
the fibre. -/
theorem exists_ringEquiv_apply_eq {Z R S U A : Type*} [CommRing Z] [CommRing R] [Algebra Z R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Algebra R S] [Algebra Z S]
    [IsScalarTower Z R S] [Ring U] [Algebra Z U] [Module.Finite Z U] [Ring A] [Algebra R A]
    [Algebra Z A] [IsScalarTower Z R A] {j : U →ₐ[Z] A} (hj : IsBaseChange R j.toLinearMap)
    (hS : ∀ s : S, ∃ z : Z, s - algebraMap Z S z ∈ maximalIdeal S) {ψ : S ≃+* S}
    {θ : U →+* S ⊗[R] A} (hθ : ∀ z, θ (algebraMap Z U z) = ψ (algebraMap Z S z) ⊗ₜ 1)
    (h : ∀ u, θ u ∈ maximalIdeal S • (⊤ : Submodule S (S ⊗[R] A)) →
      1 ⊗ₜ j u ∈ maximalIdeal S • (⊤ : Submodule S (S ⊗[R] A))) :
    ∃ θ' : S ⊗[R] A ≃+* S ⊗[R] A, (∀ s, θ' (s ⊗ₜ 1) = ψ s ⊗ₜ 1) ∧ ∀ u, θ' (1 ⊗ₜ j u) = θ u := by
  have hF := hj.comp (TensorProduct.isBaseChange R A S)
  let m : Submodule S (S ⊗[R] A) := maximalIdeal S • ⊤
  have hone (s : S) (x : S ⊗[R] A) : (s ⊗ₜ 1) * x = s • x := (Algebra.smul_def s x).symm
  -- the semilinear extension
  let θ₀ : S ⊗[Z] U →+ S ⊗[R] A := TensorProduct.liftAddHom
    { toFun := fun s => (DistribSMul.toAddMonoidHom (S ⊗[R] A) (ψ s)).comp θ.toAddMonoidHom
      map_zero' := by
        ext u
        simp
      map_add' := fun s t => by
        ext u
        simp [add_smul] } fun z s u => by
      change ψ (z • s) • θ u = ψ s • θ (z • u)
      rw [Algebra.smul_def z s, Algebra.smul_def z u, map_mul, map_mul, hθ, hone, smul_smul,
        mul_comm]
  have hθ₀ (s : S) (u : U) : θ₀ (s ⊗ₜ u) = ψ s • θ u := rfl
  let g : S ⊗[R] A →ₛₗ[(ψ : S →+* S)] S ⊗[R] A :=
    { toFun := fun x => θ₀ (hF.equiv.symm x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun s x => by
        rw [map_smul]
        induction hF.equiv.symm x with
        | zero => simp
        | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
        | tmul t u =>
          rw [smul_tmul', hθ₀, hθ₀, smul_eq_mul, map_mul, mul_smul]
          rfl }
  have hgj (u : U) : g (1 ⊗ₜ j u) = θ u := by
    change θ₀ (hF.equiv.symm _) = _
    rw [show (1 : S) ⊗ₜ[R] j u =
      (((TensorProduct.mk R S A 1).restrictScalars Z) ∘ₗ j.toLinearMap) u from rfl,
      hF.equiv_symm_apply, hθ₀, map_one, one_smul]
  have hg1 : g 1 = 1 := by
    have h1 := hgj 1
    rwa [map_one, map_one] at h1
  have hf (u : U) : (((TensorProduct.mk R S A 1).restrictScalars Z) ∘ₗ j.toLinearMap) u =
    1 ⊗ₜ j u := rfl
  have hmul (x y) : g (x * y) = g x * g y := by
    refine hF.inductionOn x _ (by simp) (fun u => ?_) (fun s x hx => ?_) fun x x' hx hx' => ?_
    · refine hF.inductionOn y _ (by simp) (fun u' => ?_) (fun s y hy => ?_) fun y y' hy hy' => ?_
      · rw [hf, hf, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul, hgj, hgj, hgj, map_mul]
      · rw [mul_smul_comm, map_smulₛₗ, map_smulₛₗ, hy, mul_smul_comm]
      · rw [mul_add, map_add, map_add, mul_add, hy, hy']
    · rw [smul_mul_assoc, map_smulₛₗ, map_smulₛₗ, hx, smul_mul_assoc]
    · rw [add_mul, map_add, map_add, add_mul, hx, hx']
  -- the fibre
  have hgm (x) (hx : x ∈ m) : g x ∈ m := by
    refine Submodule.smul_induction_on hx (fun a ha x _ => ?_) fun x y hx hy => ?_
    · rw [map_smulₛₗ]
      refine Submodule.smul_mem_smul ?_ trivial
      rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
      exact fun h => ha ((MulEquiv.isUnit_map ψ).1 h)
    · rw [map_add]
      exact add_mem hx hy
  have hfib (x) : ∃ u, x - 1 ⊗ₜ j u ∈ m := by
    refine hF.inductionOn x _ ⟨0, by simp⟩ (fun u => ⟨u, by simp⟩) ?_ ?_
    · rintro s x ⟨u, hu⟩
      obtain ⟨z, hz⟩ := hS s
      refine ⟨z • u, ?_⟩
      have h1 : s • x - 1 ⊗ₜ j (z • u) =
          s • (x - 1 ⊗ₜ j u) + (s - algebraMap Z S z) • (1 ⊗ₜ[R] j u) := by
        rw [smul_sub, sub_smul, sub_add_sub_cancel, algebraMap_smul, map_smul, tmul_smul]
      rw [h1]
      exact add_mem (m.smul_mem s hu) (Submodule.smul_mem_smul hz trivial)
    · rintro x y ⟨u, hu⟩ ⟨v, hv⟩
      refine ⟨u + v, ?_⟩
      rw [map_add, tmul_add, add_sub_add_comm]
      exact add_mem hu hv
  have : Module.Finite S (S ⊗[R] A) := Module.Finite.equiv hF.equiv
  have hsurj : Function.Surjective g := by
    let gV : (S ⊗[R] A) ⧸ m →ₛₗ[(ψ : S →+* S)] (S ⊗[R] A) ⧸ m := m.mapQ m g hgm
    have h1 : IsArtinianRing (S ⧸ maximalIdeal S) :=
      inferInstanceAs (IsArtinianRing (ResidueField S))
    have h2 : Module.Finite (S ⧸ maximalIdeal S)
        ((S ⊗[R] A) ⧸ (maximalIdeal S • ⊤ : Submodule S (S ⊗[R] A))) :=
      Module.Finite.of_restrictScalars_finite S _ _
    have h3 : IsArtinian S ((S ⊗[R] A) ⧸ (maximalIdeal S • ⊤ : Submodule S (S ⊗[R] A))) :=
      isArtinian_of_surjective_algebraMap (R := S ⧸ maximalIdeal S) Ideal.Quotient.mk_surjective
    have h4 : Function.Surjective gV := by
      refine surjective_of_injective_semilinear (ψ := ψ) (f := gV.toAddMonoidHom)
        (fun s x => map_smulₛₗ gV s x) ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
      obtain ⟨x, rfl⟩ := m.mkQ_surjective x
      have hx' : g x ∈ m := (Submodule.Quotient.mk_eq_zero m).1 hx
      obtain ⟨u, hu⟩ := hfib x
      have h5 := sub_mem hx' (hgm _ hu)
      rw [map_sub, sub_sub_cancel, hgj] at h5
      refine (Submodule.Quotient.mk_eq_zero m).2 ?_
      rw [← sub_add_cancel x (1 ⊗ₜ j u)]
      exact add_mem hu (h u h5)
    have : RingHomSurjective (ψ : S →+* S) := ⟨ψ.surjective⟩
    refine LinearMap.range_eq_top.1 (top_le_iff.1
      (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
        (maximalIdeal_le_jacobson ⊥) fun x _ => ?_))
    obtain ⟨y, hy⟩ := h4 (m.mkQ x)
    obtain ⟨y, rfl⟩ := m.mkQ_surjective y
    have h5 : g y - x ∈ m := (Submodule.Quotient.eq m).1 hy
    rw [← sub_sub_cancel (g y) x]
    exact Submodule.sub_mem_sup ⟨y, rfl⟩ h5
  have hinj : Function.Injective g := injective_of_surjective_semilinear (ψ := ψ)
    (f := g.toAddMonoidHom) (fun s x => map_smulₛₗ g s x) hsurj
  let g' : S ⊗[R] A →+* S ⊗[R] A :=
    { toFun := g
      map_one' := hg1
      map_mul' := hmul
      map_zero' := map_zero g
      map_add' := map_add g }
  refine ⟨RingEquiv.ofBijective g' ⟨hinj, hsurj⟩, fun s => ?_, hgj⟩
  change g (s ⊗ₜ 1) = _
  have h1 := map_smulₛₗ g s 1
  rw [hg1, ← hone, mul_one, ← hone, mul_one] at h1
  exact h1

end StatementNotions.GenusOne
