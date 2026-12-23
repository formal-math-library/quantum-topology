/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.Irreducible
import Canon.Lemmas.SatakeTheory.PinningPart2.DistributionsPoints
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer

/-!
# Functionals commuting with the principal nilpotent

A functional that commutes with the principal nilpotent `e` and has degree `c` for `2ρ^∨` vanishes
unless `c` is natural, as in every representation it would be a primitive vector of the principal
`sl₂` among the endomorphisms. A functional of degree zero keeps the line of a singular vector, as
that is the only part of top degree of the representation it generates.

## Main results

* `SatakeTheory.eq_zero_of_commute_principalNilpotent`.
* `SatakeTheory.exists_act_eq_smul_of_isSingular`.
-/

noncomputable section

open HopfAlgebra RootPairing Set Module WithConv

universe u w v

namespace SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] {ι : Type w} [Fintype ι] {Y : Type u} [AddCommGroup Y]
  {R : RootDatum ι X Y} {b : R.Base}

omit [CharZero k] in
/-- The action on a representation, as a map of algebras, sends a vector to its action. -/
theorem convAction_toConvLieHom (V : FDComod k H) (ξ : PointDerivation k H) :
    V.toRightComodule.convAction (PointDerivation.toConvLieHom k H ξ) = V.lieAction ξ :=
  rfl

/-- The value `2ρ^∨` at a character. -/
def twoRhoCheckInt (b : R.Base) : X →+ ℤ :=
  (R.toLinearMap.flip b.flip.twoRho).toAddMonoidHom

section Primitive

variable [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] {P : Pinning k H X}

/-- A functional commuting with the principal nilpotent and of a degree that is not natural
vanishes. -/
theorem eq_zero_of_commute_principalNilpotent (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) {c : k} (hc : ∀ n : ℕ, c ≠ n)
    {ψ : WithConv (H →ₗ[k] k)}
    (he : Commute (PointDerivation.toConvLieHom k H P.principalNilpotent) ψ)
    (hh : PointDerivation.toConvLieHom k H (torusLie P.torus (twoRhoCheckMap k b)) * ψ -
      ψ * PointDerivation.toConvLieHom k H (torusLie P.torus (twoRhoCheckMap k b)) = c • ψ) :
    ψ = 0 := by
  refine ofConv_injective (FDComod.act_injective fun V => ?_)
  rw [ofConv_zero, FDComod.act_zero]
  set A := V.toRightComodule.convAction
  show A ψ = 0
  have hA : V.lieAction (torusLie P.torus (twoRhoCheckMap k b)) * A ψ -
      A ψ * V.lieAction (torusLie P.torus (twoRhoCheckMap k b)) = c • A ψ := by
    rw [← convAction_toConvLieHom, ← map_mul, ← map_mul, ← map_sub, hh, map_smul]
  have hAe : ⁅V.lieAction P.principalNilpotent, A ψ⁆ = 0 := by
    rw [Ring.lie_def, ← convAction_toConvLieHom, ← map_mul, ← map_mul, he.eq, sub_self]
  by_contra h0
  by_cases hd : V.lieAction (torusLie P.torus (twoRhoCheckMap k b)) = 0
  · rw [hd, zero_mul, mul_zero, sub_zero, eq_comm, smul_eq_zero] at hA
    exact h0 (hA.resolve_left (by simpa using hc 0))
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    refine hd ?_
    rw [show twoRhoCheckMap k b = (0 : X →+ k) by
      ext x; simp [twoRhoCheckMap, Base.twoRho, Finset.univ_eq_empty], ← torusLieHom_apply,
      map_zero, map_zero]
  obtain ⟨f, t⟩ := exists_principal_triple hH hR
  have t' : IsSl2Triple (V.lieAction (torusLie P.torus (twoRhoCheckMap k b)))
      (V.lieAction P.principalNilpotent) (V.lieAction f) :=
    ⟨hd, by rw [← LieHom.map_lie, t.lie_e_f],
      by rw [← LieHom.map_lie, t.lie_h_e_nsmul, map_nsmul],
      by rw [← LieHom.map_lie, t.lie_h_f_nsmul, map_neg, map_nsmul]⟩
  have hP : t'.HasPrimitiveVectorWith (A ψ) c := ⟨h0, hA, hAe⟩
  obtain ⟨n, hn⟩ := hP.exists_nat
  exact hc n hn

/-- A map with values in an algebra, commuting with the principal nilpotent and of a degree that
is not natural, vanishes. -/
theorem eq_zero_of_commute_baseConv_principalNilpotent {A : Type v} [CommRing A] [Algebra k A]
    (hH : IsReductive k H) (hR : P.HasBasedRootDatum R b) {c : k} (hc : ∀ n : ℕ, c ≠ n)
    {F : WithConv (H →ₗ[k] A)}
    (he : Commute (baseConv k H A (PointDerivation.toConvLieHom k H P.principalNilpotent)) F)
    (hh : baseConv k H A
        (PointDerivation.toConvLieHom k H (torusLie P.torus (twoRhoCheckMap k b))) * F -
      F * baseConv k H A
        (PointDerivation.toConvLieHom k H (torusLie P.torus (twoRhoCheckMap k b))) = c • F) :
    F = 0 := by
  refine ext_compForm fun φ => ?_
  rw [map_zero]
  refine eq_zero_of_commute_principalNilpotent hH hR hc (commute_compForm he φ) ?_
  rw [← compForm_baseConv_mul, ← compForm_mul_baseConv, ← map_sub, hh, map_smul]

end Primitive

variable [IsAlgClosed k] [Module.Free ℤ X] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [R.IsReduced] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {F : TriangularFrame φ b}

/-- **A functional of degree zero keeps the line of a singular vector.** -/
theorem exists_act_eq_smul_of_isSingular {M : FDComod k H} {s : X} {v : M}
    (hv : (F.weightRep M).IsSingular s v) {ψ : WithConv (H →ₗ[k] k)}
    (hψ : Commute (PointDerivation.toConvLieHom k H (torusLie φ (twoRhoCheckMap k b))) ψ) :
    ∃ t : k, FDComod.act ψ.ofConv M v = t • v := by
  set l := twoRhoCheckMap k b
  set E : k → Submodule k M := Module.End.eigenspace (M.lieAction (torusLie φ l))
  set y := FDComod.act ψ.ofConv M v with hydef
  have hy : y ∈ E (l s) := by
    refine Module.End.mem_eigenspace_iff.2 ?_
    have h := congrArg (fun T => T v) (congrArg M.toRightComodule.convAction hψ.eq)
    simp only [map_mul, Module.End.mul_apply, convAction_toConvLieHom] at h
    refine h.trans ?_
    rw [M.lieAction_torusLie_of_mem hv.mem, map_smul]
    rfl
  have hle : (F.weightRep M).lowerSpan v ≤
      Submodule.span k {v} ⊔ ⨆ (c : k) (_ : c ≠ l s), E c := Submodule.span_le.2 (by
    rintro _ ⟨w, rfl⟩
    cases w with
    | nil => exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)
    | cons i w =>
      refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (l (s - b.rootSum (i :: w)))
        (Submodule.mem_iSup_of_mem ?_ (Module.End.mem_eigenspace_iff.2
          (M.lieAction_torusLie_of_mem ((F.weightRep M).lowerVec_mem hv.mem _) l))))
      intro h
      rw [map_sub, sub_eq_self] at h
      have h2 : ((2 * ((i :: w).length : ℤ) : ℤ) : k) = 0 := by
        rw [← h, ← b.rootSum_height (i :: w)]
        rfl
      rw [Int.cast_eq_zero, List.length_cons] at h2
      omega)
  obtain ⟨_, hx, z, hz, hxz⟩ := Submodule.mem_sup.1
    (hle (TriangularFrame.isStable_iff.1 hv.isStable_lowerSpan ψ.ofConv v
      ((F.weightRep M).self_mem_lowerSpan v)))
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have hzE : z ∈ E (l s) := by
    rw [← add_sub_cancel_left (t • v) z, hxz]
    exact (E (l s)).sub_mem hy ((E (l s)).smul_mem t
      (Module.End.mem_eigenspace_iff.2 (M.lieAction_torusLie_of_mem hv.mem l)))
  have hz0 := Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep _ (l s)) z hzE hz
  exact ⟨t, hxz.symm.trans (by rw [hz0, add_zero])⟩

/-- A map with values in an algebra of degree zero acts on each singular vector by an element. -/
theorem exists_actsBy_of_isSingular {A : Type v} [CommRing A] [Algebra k A]
    {G : WithConv (H →ₗ[k] A)} {M : FDComod k H} {s : X} {v : M}
    (hv : (F.weightRep M).IsSingular s v) (hv0 : v ≠ 0)
    (hG : Commute (baseConv k H A
      (PointDerivation.toConvLieHom k H (torusLie φ (twoRhoCheckMap k b)))) G) :
    ∃ r, ActsBy G M v r :=
  exists_actsBy hv0 fun η => exists_act_eq_smul_of_isSingular hv (commute_compForm hG η)

end SatakeTheory
