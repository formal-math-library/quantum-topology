/-
The Jacobian criterion at a point, by derivations into a field.
-/
import Mathlib.RingTheory.Smooth.Local
import Mathlib.RingTheory.Smooth.Locus

/-!
# The Jacobian criterion by derivations

Let `C = P ⧸ (f_i)` for a smooth `k`-algebra `P` and finitely many `f_i`, and let `C → K` be a point
in a field. If no nonzero combination of the `f_i` is killed by all derivations from `P` to `K`,
then `C` is smooth over `k` at the point.

## Main results

* `Algebra.IsSmoothAt.of_forall_derivation`
-/

open TensorProduct IsLocalRing KaehlerDifferential

namespace Algebra

variable {k P C K ι : Type*} [CommRing k] [CommRing P] [CommRing C] [Field K]
  [Algebra k P] [Algebra k C] [Algebra P C] [IsScalarTower k P C] [Algebra k K] [Algebra P K]
  [Algebra C K] [IsScalarTower k P K] [IsScalarTower P C K] [Fintype ι] {f : ι → P}

/-- The **Jacobian criterion** for a local algebra `C = P ⧸ (f_i)` with a local map to a field `K`,
by derivations from `P` to `K`. -/
theorem FormallySmooth.of_forall_derivation [IsLocalRing C] [FormallySmooth k P]
    [Module.Free P Ω[P⁄k]] [Module.Finite P Ω[P⁄k]] (hs : Function.Surjective (algebraMap P C))
    (hK : maximalIdeal C ≤ RingHom.ker (algebraMap C K))
    (hf : RingHom.ker (algebraMap P C) = Ideal.span (Set.range f))
    (h : ∀ ξ : ι → K, (∀ D : Derivation k P K, ∑ i, ξ i * D (f i) = 0) → ξ = 0) :
    FormallySmooth k C := by
  rw [FormallySmooth.iff_injective_cotangentComplexBaseChange P K hs
    (hf ▸ Submodule.fg_span (Set.finite_range f)) hK, ← LinearMap.ker_eq_bot,
    Submodule.eq_bot_iff]
  let F (i : ι) : RingHom.ker (algebraMap P C) :=
    ⟨f i, hf ▸ Ideal.subset_span (Set.mem_range_self i)⟩
  have hspan : Submodule.span P (Set.range F) = ⊤ := by
    refine Submodule.map_injective_of_injective (RingHom.ker (algebraMap P C)).injective_subtype ?_
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hf.symm
  intro z hz
  have hz' : z ∈ Submodule.span K (Set.range fun i => (1 : K) ⊗ₜ[P] F i) := by
    have h1 := Submodule.baseChange_span (A := K) (R := P) (Set.range F)
    rw [hspan, Submodule.baseChange_top, ← Set.range_comp] at h1
    exact h1 ▸ Submodule.mem_top
  obtain ⟨ξ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hz'
  suffices hξ : ξ = 0 by simp [hξ]
  refine h ξ fun D => ?_
  simpa [F, cotangentComplexBaseChange_tmul] using
    congrArg (D.liftKaehlerDifferential.liftBaseChange K) (LinearMap.mem_ker.1 hz)

/-- A derivation from `P` to a field extends to a localization of `P`. -/
theorem exists_derivation_localization {Q : Type*} [CommRing Q] [Algebra k Q] [Algebra P Q]
    [IsScalarTower k P Q] [Algebra Q K] [IsScalarTower P Q K] [FormallyEtale P Q]
    (D : Derivation k P K) : ∃ D' : Derivation k Q K, ∀ x, D' (algebraMap P Q x) = D x := by
  have : IsScalarTower k Q K := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k P Q, ← IsScalarTower.algebraMap_apply P Q K,
      ← IsScalarTower.algebraMap_apply k P K]
  let e := tensorKaehlerEquivOfFormallyEtale k P Q
  refine ⟨((D.liftKaehlerDifferential.liftBaseChange Q) ∘ₗ e.symm.toLinearMap).compDer
    (KaehlerDifferential.D k Q), fun x => ?_⟩
  have h : e.symm (KaehlerDifferential.D k Q (algebraMap P Q x)) =
      1 ⊗ₜ KaehlerDifferential.D k P x := by
    rw [LinearEquiv.symm_apply_eq]
    simp [e]
  simp [h]

/-- The **Jacobian criterion** for `C = P ⧸ (f_i)` at the kernel `q` of a map to a field `K`: `C` is
smooth at `q` if no nonzero combination of the `f_i` is killed by all derivations `P → K`. -/
theorem IsSmoothAt.of_forall_derivation [Smooth k P] (hs : Function.Surjective (algebraMap P C))
    (hf : RingHom.ker (algebraMap P C) = Ideal.span (Set.range f))
    (h : ∀ ξ : ι → K, (∀ D : Derivation k P K, ∑ i, ξ i * D (f i) = 0) → ξ = 0)
    (q : Ideal C) [q.IsPrime] (hq : q = RingHom.ker (algebraMap C K)) : IsSmoothAt k q := by
  let p := q.under P
  let Pp := Localization.AtPrime p
  let Cq := Localization.AtPrime q
  let _ : Algebra Pp Cq := Localization.AtPrime.algebraOfLiesOver p q
  let g : Cq →ₐ[C] K := IsLocalization.liftAlgHom (M := q.primeCompl) (f := Algebra.ofId C K)
    fun y => isUnit_iff_ne_zero.2 fun h0 => y.2 (hq ▸ h0)
  let _ : Algebra Cq K := g.toAlgebra
  have : IsScalarTower C Cq K := .of_algHom g
  let _ : Algebra Pp K := ((algebraMap Cq K).comp (algebraMap Pp Cq)).toAlgebra
  have : IsScalarTower Pp Cq K := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower P Pp K := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply Pp Cq K, ← IsScalarTower.algebraMap_apply P Pp Cq,
      IsScalarTower.algebraMap_apply P C Cq, ← IsScalarTower.algebraMap_apply C Cq K,
      ← IsScalarTower.algebraMap_apply P C K]
  have : IsScalarTower k Pp K := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k P Pp, ← IsScalarTower.algebraMap_apply P Pp K,
      ← IsScalarTower.algebraMap_apply k P K]
  have : FormallyEtale P Pp := .of_isLocalization p.primeCompl
  have : FormallySmooth k Pp := .comp k P Pp
  let e := tensorKaehlerEquivOfFormallyEtale k P Pp
  have : Module.Finite Pp Ω[Pp⁄k] := .equiv e
  have : Module.Projective Pp Ω[Pp⁄k] := .of_equiv e
  have : Module.Free Pp Ω[Pp⁄k] := Module.free_of_flat_of_isLocalRing
  have hT : p.primeCompl.map (algebraMap P C) = q.primeCompl := by
    refine SetLike.ext fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · obtain ⟨x, rfl⟩ := hs y
      exact ⟨x, hy, rfl⟩
  refine FormallySmooth.of_forall_derivation (P := Pp) (K := K) (f := algebraMap P Pp ∘ f)
    ?_ ?_ ?_ fun ξ hξ => h ξ fun D => ?_
  · have : IsLocalization (p.primeCompl.map (algebraMap P C)) Cq := by
      rw [hT]
      exact Localization.isLocalization
    exact IsLocalization.map_surjective_of_surjective p.primeCompl Pp Cq hs
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply]
    exact RingHom.mem_ker.1 (hq ▸ hx)
  · refine (IsLocalization.ker_map Cq (algebraMap P C) hT).trans ?_
    rw [hf, Ideal.map_span, ← Set.range_comp]
  · obtain ⟨D', hD'⟩ := exists_derivation_localization (Q := Pp) D
    simpa [hD'] using hξ D'

end Algebra
