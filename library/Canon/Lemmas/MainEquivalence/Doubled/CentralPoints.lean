import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie
import Canon.Lemmas.MainEquivalence.Groups.Lifts
import Canon.Lemmas.MainEquivalence.LeviDatum.InnerMaps
import Canon.Lemmas.MainEquivalence.LeviWeights.GroupContraction
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism

/-!
# Central points of a maximal Levi subgroup

A central point of a maximal Levi subgroup acts on the group by conjugation as a value of the
central one-parameter group of the Levi subgroup.

## Main results

* `SatakeTheory.MainEquivalence.IsCentralCocharacter.pointConjugationHom_eq`: the values of a central
  one-parameter group are central.
* `MainEquivalence.exists_pointConjugationHom_eq`: central points act as such values.
-/

noncomputable section

open HopfAlgebra PositiveGradedBialgebra DerivedGeometry WithConv SatakeTheory.Parabolic
  SatakeTheory.MainEquivalence

universe u

namespace SatakeTheory.MainEquivalence

/-- Conjugation by a value of a central one-parameter group is trivial. -/
theorem IsCentralCocharacter.pointConjugationHom_eq {k B : Type u} [Field k] [CommRing B]
    [HopfAlgebra k B] {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hζ : IsCentralCocharacter ζ)
    (p : AddMonoidAlgebra k ℤ →ₐ[k] k) :
    pointConjugationHom (p.comp (ζ : B →ₐ[k] AddMonoidAlgebra k ℤ)) = BialgHom.id k B := by
  refine BialgHom.ext fun b => ?_
  have h := _root_.MainEquivalence.pointsPrecomp_pointConjugationHom
    (p.comp (ζ : B →ₐ[k] AddMonoidAlgebra k ℤ)) (.of k B) (universalPoint k B)
  have h' := (hζ (.of k B) (constantPoint B p) (universalPoint k B)).eq
  have h'' : constantPoint B (p.comp (ζ : B →ₐ[k] AddMonoidAlgebra k ℤ)) =
    pointsPrecomp ζ (.of k B) (constantPoint B p) :=
      Units.ext (WithConv.ext (AlgHom.ext fun _ => rfl))
  rw [h'', h', mul_inv_cancel_right] at h
  exact congrArg (pointHom · b) h

end SatakeTheory.MainEquivalence

namespace MainEquivalence

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The root space of a simple root is the line of its pinning vector. -/
theorem exists_smul_rootVector_eq (hH : IsReductive k H) (P : Pinning k H X) {α : X}
    (hα : α ∈ P.simpleRoots) {ξ : PointDerivation k H} (hξ : ξ ∈ P.weightSpace α) :
    ∃ c : k, c • P.rootVector α = ξ := by
  obtain ⟨ι, _, R, b, F, -, -, -, hR, -⟩ := exists_decomposition hH P
  obtain ⟨i, rfl⟩ := hR.range_root.superset (P.positiveRoots_subset (P.simpleRoots_subset hα))
  have h {ξ} (hξ : ξ ∈ P.weightSpace (R.root i)) : ∃ c : k, c • F.rootVec i = ξ := by
    rw [P.mem_weightSpace_iff_forall_lie, ← mem_weightSpace_adjointComodule_iff,
      F.weightSpace_root] at hξ
    exact Submodule.mem_span_singleton.1 hξ
  obtain ⟨a, ha⟩ := h (P.rootVector_mem _)
  obtain ⟨c, rfl⟩ := h hξ
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact (P.rootVector_ne_zero_iff _).2 hα (ha.symm.trans (zero_smul ..))
  exact ⟨c * a⁻¹, by rw [← ha, smul_smul, mul_assoc, inv_mul_cancel₀ ha₀, mul_one]⟩

/-- **Central points of a maximal Levi subgroup** act on the group as values of its one-parameter
group. -/
theorem exists_pointConjugationHom_eq (hH : IsReductive k H) (P : Pinning k H X) {l : X →+ ℤ}
    (hl : P.IsDominant l) {α : X} (hα : α ∈ P.simpleRoots) (h₀ : 0 < l α)
    (h : ∀ β ∈ P.simpleRoots, β ≠ α → l β = 0) {z : H →ₐ[k] k}
    (hz : (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) l)).comp
      (pointConjugationHom z) = Bialgebra.Quotient.mkBialgHom (R := k) _) :
    ∃ p : AddMonoidAlgebra k ℤ →ₐ[k] k, pointConjugationHom ((p.comp
      (leviCocharacter P.torus l : H ⧸ fixedIdeal (innerAction P.torus) l →ₐ[k] _)).comp
        (Ideal.Quotient.mkₐ k (fixedIdeal (innerAction P.torus) l))) = pointConjugationHom z := by
  let π := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) l)
  have hπ {ξ η} (hξ : PointDerivation.map π η = ξ) :
      PointDerivation.map (pointConjugationHom z) ξ = ξ := by
    rw [← hξ, ← map_comp, hz]
  have ht (m : X →+ k) : PointDerivation.map (pointConjugationHom z) (torusLie P.torus m) =
      torusLie P.torus m :=
    hπ (map_torusLie_eq (leviTorus P.torus l) π m)
  obtain ⟨c, hc⟩ := exists_smul_rootVector_eq hH P hα
    (ξ := PointDerivation.map (pointConjugationHom z) (P.rootVector α))
    (P.mem_weightSpace_iff_forall_lie.2 fun m => by
      rw [← ht m, ← LieHom.map_lie, P.mem_weightSpace_iff_forall_lie.1 (P.rootVector_mem α),
        map_smul])
  have hc₀ : c ≠ 0 := by
    rintro rfl
    refine (P.rootVector_ne_zero_iff _).2 hα (map_injective (pointConjugationEquiv z) ?_)
    exact hc.symm.trans ((zero_smul ..).trans (map_zero _).symm)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq c (n := (l α).toNat) (by omega)
  have hy₀ : y ≠ 0 := by
    rintro rfl
    exact hc₀ (hy.symm.trans (zero_pow (by omega)))
  let t : Multiplicative ℤ →* k := (Units.coeHom k).comp (zpowersHom kˣ (Units.mk0 y hy₀))
  have ht' (n : ℤ) : t (.ofAdd n) = y ^ n := by simp [t]
  refine ⟨AddMonoidAlgebra.lift k k ℤ t, ?_⟩
  have hs : ((AddMonoidAlgebra.lift k k ℤ t).comp
      (leviCocharacter P.torus l : H ⧸ fixedIdeal (innerAction P.torus) l →ₐ[k] _)).comp
        (Ideal.Quotient.mkₐ k _) = P.torusPoint (t.comp l.toMultiplicative) := by
    have h : (AddMonoidAlgebra.lift k k ℤ t).comp
        (AddMonoidAlgebra.mapDomainBialgHom k l : AddMonoidAlgebra k X →ₐ[k] _) =
          AddMonoidAlgebra.lift k k X (t.comp l.toMultiplicative) := by
      refine algHom_ext_single fun x => ?_
      rw [AddMonoidAlgebra.lift_single, one_smul]
      refine (congrArg (AddMonoidAlgebra.lift k k ℤ t)
        (AddMonoidAlgebra.mapDomainBialgHom_single l x 1)).trans ?_
      rw [AddMonoidAlgebra.lift_single, one_smul]
      rfl
    have h₂ : (leviCocharacter P.torus l).comp π =
      (AddMonoidAlgebra.mapDomainBialgHom k l).comp P.torus := rfl
    refine AlgHom.ext fun a => ?_
    refine (congrArg (AddMonoidAlgebra.lift k k ℤ t) (DFunLike.congr_fun h₂ a)).trans ?_
    exact DFunLike.congr_fun h (P.torus a)
  have hs' {β ξ} (hξ : ξ ∈ P.weightSpace β) :
      PointDerivation.map (pointConjugationHom (P.torusPoint (t.comp l.toMultiplicative))) ξ =
        y ^ l β • ξ :=
    (P.mem_weightSpace.1 hξ _).trans (congrArg (· • ξ) (ht' _))
  rw [hs]
  refine bialgHom_ext_pinning (P := P) hH (fun m => ?_) fun β hβ => ?_
  · rw [ht, hs' (β := 0) (P.mem_weightSpace_iff_forall_lie.2 fun m' => by
      rw [lie_torusLie_torusLie, map_zero, zero_smul]), map_zero, zpow_zero, one_smul]
  · rw [hs' (P.rootVector_mem β)]
    rcases eq_or_ne β α with rfl | hβα
    · rw [← hc, ← hy, ← zpow_natCast, Int.toNat_of_nonneg h₀.le]
    · rw [h β hβ hβα, zpow_zero, one_smul, hπ (map_rootVector_leviPinning hH P hl (h β hβ hβα))]

end MainEquivalence

end
