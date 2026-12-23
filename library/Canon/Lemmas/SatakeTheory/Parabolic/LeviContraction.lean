import Canon.Lemmas.AffineGroup.ContainsCentraliser
import Canon.Lemmas.SatakeTheory.Parabolic.ContractionFamily

/-!
# The contraction of a homomorphism to a Levi subgroup

The centraliser of a cocharacter `l` of a maximal torus in a connected reductive group is a Levi
subgroup, and it contains the centraliser of its centre.  A homomorphism to the attractor of `l`, or
to a conjugate of it, is a member of a family over the affine line with another member that maps to
the Levi subgroup.

## Main results

* `SatakeTheory.Parabolic.containsCentraliser_levi`: the centre of a Levi subgroup.
* `SatakeTheory.Parabolic.exists_contraction_of_attractor`: the family.
-/

noncomputable section

universe u

open HopfAlgebra Module PositiveGradedBialgebra Polynomial WithConv

namespace SatakeTheory.Parabolic

variable {k M : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing M] [HopfAlgebra k M]
  [Algebra.FiniteType k M]

section Levi

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : M →ₐc[k] AddMonoidAlgebra k X}
  {ι : Type*} [Finite ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}
  (F : RootDecomposition φ R) (l : X →+ ℤ)

include F

omit [IsAlgClosed k] in
/-- The Lie algebra of a Levi subgroup in that of the group. -/
theorem mem_range_map_levi {ξ : PointDerivation k M} :
    ξ ∈ (PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction φ) l))).range ↔ ξ ∈ F.torusRootSpan {i | l (R.root i) = 0} := by
  rw [← toSubmodule_idealLie_fixed F]
  exact ⟨fun ⟨η, hη⟩ => hη ▸ map_mkBialgHom_mem _ η, exists_map_mkBialgHom_eq _⟩

omit [IsAlgClosed k] in
/-- The cocharacter of a Levi subgroup is central. -/
theorem torusLie_mem_center_levi : torusLie (leviTorus φ l) ((Int.castAddHom k).comp l) ∈
    LieAlgebra.center k (PointDerivation k (M ⧸ fixedIdeal (innerAction φ) l)) := by
  let m : X →+ k := (Int.castAddHom k).comp l
  have h0 : F.torusRootSpan {i | l (R.root i) = 0} ≤
      LinearMap.ker (LieAlgebra.ad k (PointDerivation k M) (torusLie φ m)) := by
    refine sup_le ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨b, rfl⟩
      exact lie_torusLie_torusLie m b
    · rintro _ ⟨i, hi : l (R.root i) = 0, rfl⟩
      simp [F.lie_torus, m, hi]
  refine (LieModule.mem_maxTrivSubmodule k _ _ _).2 fun η => map_mkBialgHom_injective _ ?_
  rw [LieHom.map_lie, map_torusLie_leviTorus, map_zero, ← lie_skew, neg_eq_zero]
  exact h0 ((mem_range_map_levi F l).1 ⟨η, rfl⟩)

omit [IsAlgClosed k] [Algebra.FiniteType k M] in
/-- The vectors that the cocharacter carries into the Lie algebra of a Levi subgroup. -/
theorem mem_torusRootSpan_of_lie {ξ : PointDerivation k M}
    (h : ⁅torusLie φ ((Int.castAddHom k).comp l), ξ⁆ ∈ F.torusRootSpan {i | l (R.root i) = 0}) :
    ξ ∈ F.torusRootSpan {i | l (R.root i) = 0} := by
  have := Fintype.ofFinite ι
  obtain ⟨b, c, rfl⟩ := F.exists_eq_add_sum ξ
  have hs : ∑ i, (c i * l (R.root i)) • F.rootVec i ∈ F.torusRootSpan {i | l (R.root i) = 0} := by
    rw [lie_add, lie_torusLie_torusLie, zero_add, lie_sum] at h
    simp only [lie_smul, F.lie_torus, smul_smul] at h
    exact h
  have hc := mem_of_sum_mem (w := R.root) R.root.injective.injOn (fun i _ m => by
    rw [lie_smul, F.lie_torus, smul_comm]) (fun m u hu => ?_) hs
  · refine add_mem (F.torusLie_mem _ b) (sum_mem fun i hi => ?_)
    by_cases h0 : l (R.root i) = 0
    · exact Submodule.smul_mem _ _ (F.rootVec_mem_torusRootSpan_iff.2 h0)
    · have hi' := hc i hi
      by_cases hci : c i = 0
      · rw [hci, zero_smul]
        exact zero_mem _
      · exact absurd (F.rootVec_mem_torusRootSpan_iff.1 ((Submodule.smul_mem_iff _
          (mul_ne_zero hci (Int.cast_ne_zero.2 h0))).1 hi')) h0
  · obtain ⟨_, ⟨b', rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1 hu
    rw [lie_add, torusLieHom_apply, lie_torusLie_torusLie, zero_add]
    exact Submodule.mem_sup_right (F.lie_torus_mem_rootSpan m hv)

omit [IsAlgClosed k] in
/-- **A Levi subgroup contains the centraliser of its centre.** -/
theorem containsCentraliser_levi : ContainsCentraliser
    (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction φ) l)) := by
  intro ξ hξ
  have hm := hξ _ (torusLie_mem_center_levi F l)
  rw [map_torusLie_leviTorus, mem_range_map_levi F l] at hm
  exact (mem_range_map_levi F l).2 (mem_torusRootSpan_of_lie F l hm)

omit [IsAlgClosed k] in
/-- A Levi subgroup is smaller than the group if the cocharacter does not vanish on the roots. -/
theorem finrank_levi_lt {i : ι} (hi : l (R.root i) ≠ 0) :
    finrank k (PointDerivation k (M ⧸ fixedIdeal (innerAction φ) l)) <
      finrank k (PointDerivation k M) := by
  let f := (PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k)
    (fixedIdeal (innerAction φ) l))).toLinearMap
  have h : LinearMap.range f ≠ ⊤ := fun h => hi (F.rootVec_mem_torusRootSpan_iff.1
    ((mem_range_map_levi F l).1 (h.ge trivial : F.rootVec i ∈ _)))
  exact (LinearMap.finrank_range_of_inj (map_mkBialgHom_injective _)).symm.trans_lt
    (Submodule.finrank_lt h)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum M)]
  [R.IsReduced]

/-- **The contraction to a Levi subgroup** of a homomorphism to an attractor. -/
theorem exists_contraction_of_attractor {i : ι} (hi : l (R.root i) ≠ 0) (ρ : M →ₐc[k] H)
    (θ : M ≃ₐc[k] M) (hρ : ∀ a ∈ attractorIdeal (innerAction φ) l, ρ (θ a) = 0) :
    ∃ (L : Type u) (_ : CommRing L) (_ : HopfAlgebra k L) (π : M →ₐc[k] L) (ρ' : L →ₐc[k] H)
      (χ : HomFamily k H M k[X]), Function.Surjective π ∧ IsReductive k L ∧
      ConnectedSpace (PrimeSpectrum L) ∧ ContainsCentraliser π ∧
      finrank k (PointDerivation k L) < finrank k (PointDerivation k M) ∧
      (∀ {T : Type u} [CommRing T] [Algebra k T] (δ : k[X] →ₐ[k] T) g, δ Polynomial.X = 1 →
        χ.hom δ g = pointsComap ρ T g) ∧
      ∀ {T : Type u} [CommRing T] [Algebra k T] (δ : k[X] →ₐ[k] T) g, δ Polynomial.X = 0 →
        χ.hom δ g = pointsComap (ρ'.comp π) T g := by
  let T := innerAction φ
  let ρP : M ⧸ attractorIdeal T l →ₐc[k] H := quotientHom (ρ.comp (θ : M →ₐc[k] M)) hρ
  let p := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal T l)
  let χ : HomFamily k H M k[X] :=
    { hom {B} _ _ δ := (pointsComap (θ.symm : M →ₐc[k] M) B).comp
        (((contractionFamily T l (Polynomial.X : k[X])).hom δ).comp (pointsComap ρP B))
      pointsMap_hom f δ g := congrArg (pointsComap (θ.symm : M →ₐc[k] M) _)
        ((contractionFamily T l (Polynomial.X : k[X])).pointsMap_hom f δ (pointsComap ρP _ g)) }
  refine ⟨M ⧸ fixedIdeal T l, inferInstance, inferInstance, p.comp (θ.symm : M →ₐc[k] M),
    ρP.comp (leviHom T l), χ, Ideal.Quotient.mk_surjective.comp θ.symm.surjective,
    isReductive_fixed F l, connectedSpace_fixed _ l, ?_, finrank_levi_lt F l hi, ?_, ?_⟩
  · refine ContainsCentraliser.comp θ.symm.surjective Ideal.Quotient.mk_surjective (fun ξ _ =>
      ⟨PointDerivation.map (θ : M →ₐc[k] M) ξ, PointDerivation.ext fun a => ?_⟩)
      (containsCentraliser_levi F l)
    exact congrArg (PointDerivation.toForm k M ξ) (θ.apply_symm_apply a)
  · intro B _ _ δ g hδ
    refine (congrArg (fun s => pointsComap (θ.symm : M →ₐc[k] M) B (subgroupPoints _
      (contract T l s (pointsComap ρP B g)))) hδ).trans ?_
    rw [contract_one_left]
    exact Units.ext (WithConv.ext (AlgHom.ext fun a =>
      congrArg (fun a => pointHom g (ρ a)) (θ.apply_symm_apply a)))
  · intro B _ _ δ g hδ
    refine (congrArg (fun s => pointsComap (θ.symm : M →ₐc[k] M) B (subgroupPoints _
      (contract T l s (pointsComap ρP B g)))) hδ).trans ?_
    exact Units.ext (WithConv.ext (AlgHom.ext fun a =>
      (pointHom_leviAlgHom T l (pointsComap ρP B g) (θ.symm a)).symm))

end Levi

end SatakeTheory.Parabolic

end
