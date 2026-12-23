import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.DegreeBridge

/-!
# The principal nilpotent is injective on negative degrees

In a representation of a pinned group a vector of degree `c` for `2ρ^∨` killed by the principal
nilpotent is a primitive vector of the principal `sl₂`, so it vanishes unless `c` is natural. In
the dual group the degree of a weight is its value at the sum `2ρ` of the positive roots.

## Main results

* `SatakeTheory.eq_zero_of_lieAction_principalNilpotent_eq_zero`: the vanishing.
* `SatakeTheory.eq_zero_of_principalNilpotent_of_neg`: on the weights of negative degree of the dual
  group.
-/

noncomputable section

open HopfAlgebra RootPairing Set Module

universe u v w

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [ConnectedSpace (PrimeSpectrum H)]

section Base

variable {ι : Type w} [Fintype ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base}

variable [Algebra.FiniteType k H] {P : Pinning k H X}

/-- **A vector of degree `c` killed by the principal nilpotent vanishes unless `c` is natural.** -/
theorem eq_zero_of_lieAction_principalNilpotent_eq_zero (hH : IsReductive k H)
    (hR : P.HasBasedRootDatum R b) {c : k} (hc : ∀ n : ℕ, c ≠ n) (V : FDComod k H) {v : V}
    (hv : V.lieAction (torusLie P.torus (twoRhoCheckMap k b)) v = c • v)
    (he : V.lieAction P.principalNilpotent v = 0) : v = 0 := by
  by_contra h0
  by_cases hd : V.lieAction (torusLie P.torus (twoRhoCheckMap k b)) = 0
  · rw [hd, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hv
    exact h0 (hv.resolve_left (by simpa using hc 0))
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
  have hP : t'.HasPrimitiveVectorWith v c := ⟨h0, hv, he⟩
  obtain ⟨n, hn⟩ := hP.exists_nat
  exact hc n hn

end Base

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)}

/-- **The principal nilpotent of the dual group is injective on negative degrees.** A vector in
the weights of value `e < 0` at `2ρ` killed by it vanishes. -/
theorem eq_zero_of_principalNilpotent_of_neg (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hdual : P.IsDual Pd) {e : ℤ} (he : e < 0) (V : FDComod k Hd) {v : V}
    (hv : v ∈ ⨆ (χ : Module.Dual ℤ X) (_ : χ P.twoRho = e), FDComod.weightSpace Pd.torus V χ)
    (h : PointDerivation.differential V Pd.principalNilpotent v = 0) : v = 0 := by
  obtain ⟨ι, _, R, b, hR, hdeg⟩ := exists_dualBasedRootDatum_evalDegree_eq hG hdual
  have := hGd.1
  have : Algebra.FiniteType k Hd := inferInstance
  refine eq_zero_of_lieAction_principalNilpotent_eq_zero hGd hR (c := (e : k))
    (fun n hn => by
      have : e = n := Int.cast_injective (α := k) (hn.trans (Int.cast_natCast n).symm)
      omega) V ?_ h
  have hle : (⨆ (χ : Module.Dual ℤ X) (_ : χ P.twoRho = e), FDComod.weightSpace Pd.torus V χ) ≤
      Module.End.eigenspace (V.lieAction (torusLie Pd.torus (twoRhoCheckMap k b))) (e : k) :=
    iSup₂_le fun χ hχ w hw => Module.End.mem_eigenspace_iff.2 (by
      rw [V.lieAction_torusLie_of_mem hw, ← hdeg, ← hχ]
      rfl)
  exact Module.End.mem_eigenspace_iff.1 (hle hv)

end SatakePackage.SatakeTheory

end
