import Canon.Lemmas.MainEquivalence.Groups.Isogeny

/-!
# Semisimple groups have a nondegenerate Killing form

The Lie algebra of a pinned connected reductive group has a nondegenerate Killing form if no
cocharacter of the torus is orthogonal to all simple roots.

## Main results

* `MainEquivalence.isKilling_of_forall_simpleRoots`
-/

noncomputable section

open HopfAlgebra

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H X : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X]

/-- Additive maps to a field vanish if they do on a subset on which no non-zero integral map
vanishes. -/
theorem eq_zero_of_forall_int {k X : Type*} [Field k] [CharZero k] [AddCommGroup X]
    [Module.Finite ℤ X] {S : Set X}
    (hS : ∀ l : X →+ ℤ, (∀ x ∈ S, l x = 0) → l = 0) {l : X →+ k} (hl : ∀ x ∈ S, l x = 0) :
    l = 0 := by
  let R := LinearMap.range l.toIntLinearMap
  have : Module.Finite ℤ R := inferInstance
  have : Module.Free ℤ R := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ R
  refine AddMonoidHom.ext fun x => ?_
  have h (i) : b.coord i (l.toIntLinearMap.rangeRestrict x) = 0 :=
    DFunLike.congr_fun (hS ((b.coord i).comp l.toIntLinearMap.rangeRestrict).toAddMonoidHom
      fun y hy => (congrArg (b.coord i) (Subtype.ext (hl y hy))).trans (map_zero _)) x
  exact congrArg Subtype.val ((b.forall_coord_eq_zero_iff).1 h)

/-- **Semisimple groups have a nondegenerate Killing form.** -/
theorem isKilling_of_forall_simpleRoots (h : IsReductive k H) (P : Pinning k H X)
    (hP : ∀ l : X →+ ℤ, (∀ α ∈ P.simpleRoots, l α = 0) → l = 0) :
    LieAlgebra.IsKilling k (PointDerivation k H) := by
  have : Algebra.Smooth k H := h.1
  obtain ⟨ι, _, R, b, _, hb, T, hT, -⟩ := exists_triangularFrame h P
  suffices LieAlgebra.HasTrivialRadical k (PointDerivation k H) from inferInstance
  refine ⟨h.radical_eq_center.trans ((LieSubmodule.eq_bot_iff _).2 fun ξ hξ => ?_)⟩
  have hξ' (x : PointDerivation k H) : ⁅x, ξ⁆ = 0 := (LieModule.mem_maxTrivSubmodule k _ _ ξ).1 hξ x
  obtain ⟨l, rfl⟩ := IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective
    P.isMaximalTorus h fun l => hξ' _
  suffices l = 0 by rw [this, map_zero]
  refine eq_zero_of_forall_int hP fun α hα => ?_
  have h₀ : P.rootVector α ≠ 0 := (P.rootVector_ne_zero_iff α).2 hα
  rw [← hb.image_support] at hα
  obtain ⟨i, hi, rfl⟩ := hα
  have h₁ := T.lie_torus_e l ⟨i, hi⟩
  rw [hT, ← lie_skew] at h₁
  exact (smul_eq_zero.1 (h₁.symm.trans (neg_eq_zero.2 (hξ' _)))).resolve_right h₀

end MainEquivalence

end
