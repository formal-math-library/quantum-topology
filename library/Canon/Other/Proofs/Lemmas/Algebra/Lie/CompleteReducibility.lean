import Canon.Other.Proofs.Lemmas.Algebra.Lie.Whitehead
import Mathlib.LinearAlgebra.Projection

/-!
# Complete reducibility

Over a field of characteristic zero every invariant subspace of a finite-dimensional
representation of a Lie algebra with non-degenerate Killing form has an invariant complement
(Weyl's theorem), from Whitehead's first lemma.

## Main results

* `Canon.Whitehead.exists_isCompl_invariant`
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule

namespace Canon.Whitehead

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L] {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- Weyl's theorem: an invariant subspace has an invariant complement. -/
theorem exists_isCompl_invariant (π : L →ₗ⁅K⁆ Module.End K M) (N : Submodule K M)
    (hN : ∀ x, ∀ n ∈ N, π x n ∈ N) :
    ∃ C : Submodule K M, IsCompl N C ∧ ∀ x, ∀ c ∈ C, π x c ∈ C := by
  let : LieRingModule L (Module.End K M) := LieRingModule.compLieHom (Module.End K M) π
  have : LieModule K L (Module.End K M) := LieModule.compLieHom (Module.End K M) π
  have hbr : ∀ (x : L) (f : Module.End K M), ⁅x, f⁆ = π x * f - f * π x := fun x f => rfl
  let W : LieSubmodule K L (Module.End K M) :=
    { carrier := {f | (∀ m, f m ∈ N) ∧ ∀ n ∈ N, f n = 0}
      add_mem' := fun {f g} hf hg =>
        ⟨fun m => add_mem (hf.1 m) (hg.1 m), fun n hn => by simp [hf.2 n hn, hg.2 n hn]⟩
      zero_mem' := ⟨fun m => by simp, fun n _ => by simp⟩
      smul_mem' := fun c f hf =>
        ⟨fun m => N.smul_mem c (hf.1 m), fun n hn => by simp [hf.2 n hn]⟩
      lie_mem := fun {x f} hf => by
        refine ⟨fun m => ?_, fun n hn => ?_⟩
        · simpa [hbr] using sub_mem (hN x _ (hf.1 m)) (hf.1 (π x m))
        · simp [hbr, hf.2 n hn, hf.2 _ (hN x n hn)] }
  obtain ⟨P, hP⟩ := N.subtype.exists_leftInverse_of_injective N.ker_subtype
  let Q : Module.End K M := N.subtype ∘ₗ P
  have hQ : ∀ n ∈ N, Q n = n := fun n hn =>
    congrArg Subtype.val (LinearMap.congr_fun hP ⟨n, hn⟩)
  let z₀ : L →ₗ[K] Module.End K M :=
    { toFun := fun x => ⁅x, Q⁆
      map_add' := fun x y => add_lie x y Q
      map_smul' := fun c x => smul_lie c x Q }
  have hz₀ : ∀ x, z₀ x ∈ W := fun x =>
    ⟨fun m => by simpa [z₀, hbr, Q] using sub_mem (hN x _ (P m).2) (P (π x m)).2,
      fun n hn => by simp [z₀, hbr, hQ n hn, hQ _ (hN x n hn)]⟩
  obtain ⟨⟨R, hR⟩, h⟩ := exists_lie_eq (M := W) (z₀.codRestrict W.toSubmodule hz₀) fun x y =>
    Subtype.ext (lie_lie x y Q)
  have hcomm : ∀ x m, π x ((Q - R) m) = (Q - R) (π x m) := fun x m => by
    have e : π x * Q - Q * π x = π x * R - R * π x := congrArg Subtype.val (h x)
    have e' := LinearMap.congr_fun e m
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at e'
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact e'
  let T : M →ₗ[K] N := (Q - R).codRestrict N fun m => sub_mem (P m).2 (hR.1 m)
  have hT : ∀ n : N, T n = n := fun n => Subtype.ext (by simp [T, hQ n n.2, hR.2 n n.2])
  refine ⟨LinearMap.ker T, LinearMap.isCompl_of_proj hT, fun x c hc => ?_⟩
  rw [LinearMap.mem_ker] at hc ⊢
  refine Subtype.ext ?_
  change (Q - R) (π x c) = 0
  rw [← hcomm, show (Q - R) c = 0 from congrArg Subtype.val hc, map_zero]

end Canon.Whitehead

end
