import Canon.Lemmas.SatakeTheory.PrincipalCentralizer

/-!
# The degrees of the centraliser of the principal nilpotent

In a pinned connected reductive group let `e` be the sum of the pinning vectors. The centraliser of
`e` in the Lie algebra is graded by the sum `2ρ^∨` of the positive coroots. Its part of degree
`2m > 0` has as many dimensions as the roots of height `m` are more than those of height `m + 1`
(Kostant), so that the exponents of the group are the halves of the degrees.

## Main results

* `SatakeTheory.finrank_principalCentralizer_inf`: the dimensions.
-/

open HopfAlgebra RootPairing Set Module LieModule

universe u w

namespace SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

/-- In a representation of an `sl₂`-triple the raising operator maps the eigenspace `a` onto the
eigenspace `a + 2`, for a natural number `a`. This gives the dimension of its kernel there. -/
theorem Sl2.finrank_ker_toEnd_e_inf {K L M : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] {h e f : L} (t : IsSl2Triple h e f) (a : ℕ) :
    finrank K ↥(LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (a : K)) +
        finrank K ((toEnd K L M h).eigenspace ((a : K) + 2)) =
      finrank K ((toEnd K L M h).eigenspace (a : K)) := by
  set E := toEnd K L M e with hE
  set V := (toEnd K L M h).eigenspace (a : K) with hV
  have hmap : V.map E = (toEnd K L M h).eigenspace ((a : K) + 2) := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => ?_) fun x hx => ?_
    · exact Sl2.lie_e_mem_eigenspace t hx
    · obtain ⟨v, hv, hev⟩ := Sl2.exists_lie_e_eq t hx
      exact ⟨v, hv, hev⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (E.domRestrict V)
  rw [LinearMap.range_domRestrict, hmap, LinearMap.ker_domRestrict, add_comm] at h1
  rw [← h1, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm]

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] {ι : Type w} [Fintype ι] {Y : Type u}
  [AddCommGroup Y] {R : RootDatum ι X Y} [R.IsReduced] {b : R.Base} [Module.Free ℤ X]
  [Module.Finite ℤ X] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H]
  {P : Pinning k H X}

omit [R.IsReduced] in
open Classical in
/-- The part of degree `2m ≠ 0` of the Lie algebra has the root vectors of height `m` as a basis. -/
theorem finrank_rhoEigenspace (hH : IsReductive k H) (hR : P.HasBasedRootDatum R b) {m : ℤ}
    (hm : m ≠ 0) :
    finrank k (rhoEigenspace P.torus (twoRhoCheckMap k b) ((2 * m : ℤ) : k)) =
      (Finset.univ.filter fun i => b.height i = m).card := by
  obtain ⟨_, ι₀, _, R₀, _, ⟨F₀⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hH hR
  obtain ⟨F⟩ := RootDecomposition.exists_ofHasBasedRootDatum F₀ hR
  set h := twoRhoCheckMap k b
  have hzero (c : ι → k) (h0 : ∑ i, c i • F.rootVec i = 0) : c = 0 :=
    (F.eq_zero_of_torusLie_add_sum_eq_zero (l := (0 : X →+ k)) (c := c) (by
      rw [← torusLieHom_apply, map_zero, zero_add, h0])).2
  have hind : LinearIndependent k F.rootVec :=
    Fintype.linearIndependent_iff.2 fun c h0 i => congrFun (hzero c h0) i
  have hmem (ξ : PointDerivation k H) : ξ ∈ rhoEigenspace P.torus h ((2 * m : ℤ) : k) ↔
      ⁅torusLie P.torus h, ξ⁆ = ((2 * m : ℤ) : k) • ξ := Module.End.mem_eigenspace_iff
  have hspan : rhoEigenspace P.torus h ((2 * m : ℤ) : k) =
      Submodule.span k (range fun i : {i // b.height i = m} => F.rootVec i) := by
    refine le_antisymm (fun ξ hξ => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum ξ
      have hne : ((2 * m : ℤ) : k) ≠ 0 := Int.cast_ne_zero.2 (mul_ne_zero two_ne_zero hm)
      rw [hmem, lie_add, lie_torusLie_torusLie, zero_add, lie_sum, smul_add, Finset.smul_sum,
        eq_comm, ← sub_eq_zero, add_sub_assoc, ← Finset.sum_sub_distrib, ← torusLieHom_apply,
        ← map_smul, torusLieHom_apply] at hξ
      obtain ⟨hl, hc⟩ := F.eq_zero_of_torusLie_add_sum_eq_zero
        (c := fun i => (((2 * m : ℤ) : k) - ((2 * b.height i : ℤ) : k)) * c i) (by
          rw [← hξ]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lie_smul, F.lie_torus, twoRhoCheckMap_root, smul_smul, smul_smul, ← sub_smul]
          ring_nf)
      rw [← torusLieHom_apply, map_smul, smul_eq_zero, or_iff_right hne, torusLieHom_apply] at hl
      rw [hl, zero_add]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : b.height i = m
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · have h0 := (mul_eq_zero.1 (congrFun hc i)).resolve_left (sub_ne_zero.2 fun heq => hi (by
          have := Int.cast_injective heq
          omega))
        rw [h0, zero_smul]
        exact zero_mem _
    · rintro _ ⟨⟨i, hi⟩, rfl⟩
      exact (hmem _).2 (by rw [F.lie_torus, twoRhoCheckMap_root, hi])
  rw [hspan, ← Fintype.card_subtype]
  exact finrank_span_eq_card (hind.comp _ Subtype.val_injective)

omit [R.IsReduced] in
open Classical in
/-- **The degrees of the centraliser of the principal nilpotent** (Kostant): its part of degree
`2m > 0` has as many dimensions as the roots of height `m` are more than those of height
`m + 1`. -/
theorem finrank_principalCentralizer_inf (hH : IsReductive k H) (hR : P.HasBasedRootDatum R b)
    {m : ℕ} (hm : m ≠ 0) :
    finrank k ↥(principalCentralizer P ⊓
        rhoEigenspace P.torus (twoRhoCheckMap k b) ((2 * m : ℕ) : k)) +
        (Finset.univ.filter fun i => b.height i = (m : ℤ) + 1).card =
      (Finset.univ.filter fun i => b.height i = m).card := by
  have hpos : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hm
  rw [← finrank_rhoEigenspace hH hR hpos, ← finrank_rhoEigenspace hH hR (m := (m : ℤ) + 1)
    (by omega)]
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 (m : ℤ) (hm : m ≠ 0) :
        finrank k (rhoEigenspace P.torus (twoRhoCheckMap k b) ((2 * m : ℤ) : k)) = 0 := by
      rw [finrank_rhoEigenspace hH hR hm, Finset.univ_eq_empty, Finset.filter_empty,
        Finset.card_empty]
    have hle : principalCentralizer P ⊓
        rhoEigenspace P.torus (twoRhoCheckMap k b) ((2 * m : ℕ) : k) ≤
          rhoEigenspace P.torus (twoRhoCheckMap k b) ((2 * m : ℤ) : k) := by
      push_cast
      exact inf_le_right
    have := Submodule.finrank_mono hle
    have := h0 m hpos
    have := h0 (m + 1) (by omega)
    omega
  · obtain ⟨f, t⟩ := exists_principal_triple hH hR
    have h := Sl2.finrank_ker_toEnd_e_inf (K := k) (M := PointDerivation k H) t (2 * m)
    have h1 : ((2 * ((m : ℤ) + 1) : ℤ) : k) = ((2 * m : ℕ) : k) + 2 := by
      push_cast
      ring
    have h2 : ((2 * (m : ℤ) : ℤ) : k) = ((2 * m : ℕ) : k) := by
      push_cast
      rfl
    rw [h1, h2]
    exact h

end SatakeTheory
