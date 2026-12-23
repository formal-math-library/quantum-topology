import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Semilinear maps of invertible modules

A semilinear map between invertible modules whose image generates differs from any other such map
by a unique unit, which is congruent to one modulo an ideal exactly when the two maps agree modulo
that ideal.

## Main results

* `Module.Invertible.exists_unit_smul_eq`: two generating semilinear maps differ by a unit.
* `Module.Invertible.eq_of_smul_eq`: the scalar is unique.
* `Module.Invertible.sub_one_mem_of_smul_sub_mem`: congruent maps differ by a congruent scalar.
-/

universe u

open TensorProduct

namespace Module.Invertible

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] [Module.Invertible S N]

/-- **A generating semilinear map determines scalars.** -/
theorem eq_of_smul_eq {f : M →ₛₗ[σ] N} (hf : Submodule.span S (Set.range f) = ⊤) {a b : S}
    (h : ∀ m, a • f m = b • f m) : a = b := by
  refine FaithfulSMul.eq_of_smul_eq_smul (α := N) fun n => ?_
  have hn : n ∈ Submodule.span S (Set.range f) := hf ▸ Submodule.mem_top
  induction hn using Submodule.span_induction with
  | mem n hn =>
    obtain ⟨m, rfl⟩ := hn
    exact h m
  | zero => rw [smul_zero, smul_zero]
  | add x y _ _ hx hy => rw [smul_add, smul_add, hx, hy]
  | smul c x _ hx => rw [smul_comm a, smul_comm b, hx]

/-- A scalar moving a generating semilinear map into an ideal lies in the ideal. -/
theorem mem_of_smul_mem {f : M →ₛₗ[σ] N} (hf : Submodule.span S (Set.range f) = ⊤) {a : S}
    {I : Ideal S} (h : ∀ m, a • f m ∈ I • (⊤ : Submodule S N)) : a ∈ I := by
  have hall : ∀ n, a • n ∈ I • (⊤ : Submodule S N) := fun n => by
    have hn : n ∈ Submodule.span S (Set.range f) := hf ▸ Submodule.mem_top
    induction hn using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨m, rfl⟩ := hn
      exact h m
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [smul_comm a]; exact Submodule.smul_mem _ c hx
  have key : ∀ z : Module.Dual S N ⊗[S] N, a * contractLeft S N z ∈ I := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero]; exact I.zero_mem
    | add x y hx hy => rw [map_add, mul_add]; exact I.add_mem hx hy
    | tmul φ n =>
      rw [contractLeft_apply, ← smul_eq_mul, ← map_smul]
      have hn := Submodule.mem_map_of_mem (f := φ) (hall n)
      rw [Submodule.map_smul''] at hn
      refine Submodule.smul_le.2 (fun i hi x _ => ?_) hn
      exact I.mul_mem_right x hi
  obtain ⟨z, hz⟩ := (Module.Invertible.bijective (R := S) (M := N)).2 1
  simpa [hz] using key z

variable [Module.Invertible R M]

/-- **Two generating semilinear maps of invertible modules differ by a unit.** -/
theorem exists_unit_smul_eq {f g : M →ₛₗ[σ] N} (hf : Submodule.span S (Set.range f) = ⊤)
    (hg : Submodule.span S (Set.range g) = ⊤) : ∃ u : Sˣ, ∀ m, g m = (u : S) • f m := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let lin (h : M →ₛₗ[σ] N) : M →ₗ[R] N :=
    { toFun := h, map_add' := h.map_add, map_smul' := fun r m => h.map_smulₛₗ r m }
  let F (h : M →ₛₗ[σ] N) : S ⊗[R] M →ₗ[S] N := (lin h).liftBaseChange S
  have hF1 : ∀ (h : M →ₛₗ[σ] N) (m : M), F h ((1 : S) ⊗ₜ[R] m) = h m := fun h m =>
    ((lin h).liftBaseChange_tmul S (1 : S) m).trans (one_smul S (h m))
  have hF : ∀ (h : M →ₛₗ[σ] N), Submodule.span S (Set.range h) = ⊤ →
      Function.Bijective (F h) := fun h hh => by
    refine Module.Invertible.bijective_of_surjective (LinearMap.range_eq_top.1 ?_)
    refine eq_top_iff.2 (hh ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨m, rfl⟩
    exact ⟨1 ⊗ₜ m, hF1 h m⟩
  let e := LinearEquiv.ofBijective (F f) (hF f hf)
  obtain ⟨a, ha⟩ := (Module.Invertible.toModuleEnd_bijective S N).2 (F g ∘ₗ e.symm.toLinearMap)
  have hag : ∀ m, g m = a • f m := fun m => by
    have h₁ : e.symm (f m) = 1 ⊗ₜ m := by
      rw [LinearEquiv.symm_apply_eq]
      exact (hF1 _ _).symm
    refine Eq.trans ?_ (LinearMap.congr_fun ha (f m)).symm
    change _ = F g (e.symm (f m))
    rw [h₁]
    exact (hF1 _ _).symm
  obtain ⟨b, hb⟩ := (Module.Invertible.toModuleEnd_bijective S N).2
    (F f ∘ₗ (LinearEquiv.ofBijective (F g) (hF g hg)).symm.toLinearMap)
  have hbf : ∀ m, f m = b • g m := fun m => by
    have h₁ : (LinearEquiv.ofBijective (F g) (hF g hg)).symm (g m) = 1 ⊗ₜ m := by
      rw [LinearEquiv.symm_apply_eq]
      exact (hF1 _ _).symm
    refine Eq.trans ?_ (LinearMap.congr_fun hb (g m)).symm
    change _ = F f ((LinearEquiv.ofBijective (F g) (hF g hg)).symm (g m))
    rw [h₁]
    exact (hF1 _ _).symm
  have hab : b * a = 1 := eq_of_smul_eq hf fun m => by
    rw [mul_smul, ← hag, ← hbf, one_smul]
  exact ⟨⟨a, b, by rw [mul_comm, hab], hab⟩, hag⟩

omit [Module.Invertible R M] in
/-- **Congruent maps differ by a congruent scalar.** -/
theorem sub_one_mem_of_smul_sub_mem {f : M →ₛₗ[σ] N} (hf : Submodule.span S (Set.range f) = ⊤)
    {a : S} {I : Ideal S} (h : ∀ m, a • f m - f m ∈ I • (⊤ : Submodule S N)) : a - 1 ∈ I :=
  mem_of_smul_mem hf fun m => by rw [sub_smul, one_smul]; exact h m

end Module.Invertible
