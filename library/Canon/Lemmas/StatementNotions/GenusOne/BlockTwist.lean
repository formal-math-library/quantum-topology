/-
The twist by a commuting pair permutes the blocks over a point of a torus.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BlockAction
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The twist on the blocks over a point of a torus

Let the germs on the blocks over a point of a torus be central elements of an algebra `F` over a
domain `S`.  An automorphism of `F` over one of `S` that fixes the class functions of a quotient
group, and acts on the germs at the point by an element of the Weyl group, acts on the blocks by
this element.

## Main results

* `StatementNotions.GenusOne.twist_single_eq`
* `StatementNotions.GenusOne.twist_tmul_single_eq`: the same after a base change.
-/

noncomputable section

open AddMonoidAlgebra Multiplicative TensorProduct

namespace StatementNotions.GenusOne

variable {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {W : Subgroup (M ≃ₗ[ℤ] M)} [Finite W] {L : AddSubgroup M} {s : Multiplicative M →* ℂˣ}
  {l m : ℕ} {ι : Type*} [DecidableEq ι] {c : ι → Multiplicative M →* ℂˣ}

/-- **The twist on the blocks** of an algebra over a domain. -/
theorem twist_single_eq (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L) {N : ℕ} (hNl : N.Coprime l)
    (hL : ∀ x : M, N • x ∈ L) (hl : l ≠ 0) (hm : m ≠ 0) (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)
    -- the algebra
    {S F : Type*} [CommRing S] [Ring F] [Algebra S F] [Module.Flat S F]
    {κ : stableGerms W s →+* S} (hκ : ∀ y, y ≠ 0 → κ y ∈ nonZeroDivisors S)
    {h : torusInvariants ℂ W → F} {γ : (∀ i, stableGerms W (c i)) →+* Subring.center F}
    (hγκ : ∀ y, (γ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y : F) =
      algebraMap S F (κ y))
    (hγh : ∀ f, (γ fun i => expandInvariants W (c i) m f : F) = h f)
    -- the twist
    {v : M ≃ₗ[ℤ] M} (hv : v ∈ W) (hvs : ∀ x ∈ L, s (.ofAdd (v x)) = s (.ofAdd x)) {θ : F ≃+* F}
    {ψ : S → S} (hθψ : ∀ a, θ (algebraMap S F a) = algebraMap S F (ψ a))
    (hψ : ∀ y y' : stableGerms W s, (y' : torusGerm ℂ M) = v • (y : torusGerm ℂ M) →
      ψ (κ y) = κ y')
    (hθ : ∀ f : torusInvariants ℂ W, f.1 ∈ (mapDomainAlgHom ℂ ℂ L.subtype).range →
      θ (h f) = h f)
    {i j : ι} {u : M ≃ₗ[ℤ] M} (hu : u ∈ pointStabiliser W s)
    (hij : ∀ x ∈ L, movePoint (v * u) (c i) (.ofAdd x) = c j (.ofAdd x)) {z : stableGerms W (c i)}
    {z' : stableGerms W (c j)} (hz : (z' : torusGerm ℂ M) = (v * u) • (z : torusGerm ℂ M)) :
    θ (γ (Pi.single i z)) = γ (Pi.single j z') := by
  have h1 := apply_single_eq hW hNl hL hl hm hc hinj hsurj (γ := γ) (fun y hy z hz => ?_) hv hvs
    (θ := (Subring.centerCongr θ : Subring.center F →+* Subring.center F)) (fun y y' hy => ?_)
    (fun f hf => ?_) hu hij hz
  · exact congrArg Subtype.val h1
  · refine Subtype.ext (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := F) (hκ y hy) ?_)
    change κ y • (z : F) = κ y • 0
    rw [smul_zero, Algebra.smul_def, ← hγκ]
    exact congrArg Subtype.val hz
  · refine Subtype.ext ?_
    change θ (γ _) = _
    rw [hγκ, hγκ, hθψ, hψ y y' hy]
  · refine Subtype.ext ?_
    change θ (γ _) = _
    rw [hγh, hθ f hf]

/-- **The twist on the blocks** after a base change. -/
theorem twist_tmul_single_eq (hW : ∀ w ∈ W, ∀ x, w x - x ∈ L) {N : ℕ} (hNl : N.Coprime l)
    (hL : ∀ x : M, N • x ∈ L) (hl : l ≠ 0) (hm : m ≠ 0) (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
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
      θ (1 ⊗ₜ h f) = 1 ⊗ₜ h f)
    {i j : ι} {u : M ≃ₗ[ℤ] M} (hu : u ∈ pointStabiliser W s)
    (hij : ∀ x ∈ L, movePoint (v * u) (c i) (.ofAdd x) = c j (.ofAdd x)) {z : stableGerms W (c i)}
    {z' : stableGerms W (c j)} (hz : (z' : torusGerm ℂ M) = (v * u) • (z : torusGerm ℂ M)) :
    θ (1 ⊗ₜ (γ (Pi.single i z) : A)) = 1 ⊗ₜ (γ (Pi.single j z') : A) := by
  let γ' : (∀ i, stableGerms W (c i)) →+* Subring.center (S ⊗[R] A) :=
    ((Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom.comp
      ((Subring.center A).subtype.comp γ)).codRestrict _ fun y => by
        refine Subring.mem_center_iff.2 fun a => ?_
        change a * 1 ⊗ₜ (γ y : A) = 1 ⊗ₜ (γ y : A) * a
        induction a using TensorProduct.induction_on with
        | zero => rw [zero_mul, mul_zero]
        | tmul a b => rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul, Subring.mem_center_iff.1 (γ y).2]
        | add a b ha hb => rw [add_mul, mul_add, ha, hb]
  refine twist_single_eq hW hNl hL hl hm hc hinj hsurj (κ := (algebraMap R S).comp κ) hκ
    (γ := γ') (h := fun f => 1 ⊗ₜ h f) (fun y => ?_) (fun f => congrArg (1 ⊗ₜ ·) (hγh f)) hv hvs
    hθψ hψ hθ hu hij hz
  refine (congrArg ((1 : S) ⊗ₜ[R] ·) (hγκ y)).trans ?_
  rw [Algebra.algebraMap_eq_smul_one, ← smul_tmul, ← Algebra.algebraMap_eq_smul_one]
  rfl

end StatementNotions.GenusOne
