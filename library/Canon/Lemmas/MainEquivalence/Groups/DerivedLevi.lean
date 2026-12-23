import Canon.Lemmas.LanglandsStatement.Whittaker.TorusGroup
import Canon.Lemmas.MainEquivalence.Groups.Cover
import Canon.Lemmas.MainEquivalence.Groups.Killing
import Canon.Lemmas.MainEquivalence.Groups.Swap

/-!
# The derived group of a Levi subgroup

A cocharacter of the torus of a reductive group comes from the derived group of a Levi subgroup if
some multiple of it is a sum of coroots of the Levi subgroup.

## Main results

* `MainEquivalence.isKilling_of_forall_positiveCoroots`: groups whose characters are determined by
  their values on coroots are semisimple.
* `SatakeTheory.MainEquivalence.exists_derived_levi`: the derived group.
-/

noncomputable section

open HopfAlgebra SatakeTheory.Parabolic TensorProduct

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- A connected reductive group is semisimple if the characters of its torus are determined by their
values on the coroots. -/
theorem isKilling_of_forall_positiveCoroots (h : IsReductive k H) (P : Pinning k H X)
    (hP : ∀ x : X, (∀ c ∈ P.positiveCoroots, c x = 0) → x = 0) :
    LieAlgebra.IsKilling k (PointDerivation k H) := by
  have : Algebra.Smooth k H := h.1
  obtain ⟨ι, _, R, b, _, hb, -⟩ := exists_triangularFrame h P
  refine isKilling_of_forall_simpleRoots h P fun l hl => AddMonoidHom.ext fun x => ?_
  obtain ⟨n, hn, r, hr, hx⟩ := exists_smul_sub_mem (R := R.flip) x
  obtain rfl : n • x = r := sub_eq_zero.1 <| hP _ fun c ⟨α, hα, hc⟩ => by
    obtain ⟨i, rfl⟩ := hb.range_root.ge hc.1
    rw [← (hb.isCoroot i).unique P.toBorelTorus hc]
    exact hx i
  have hle : Submodule.span ℤ (Set.range R.root) ≤ LinearMap.ker l.toIntLinearMap := by
    rw [← b.span_int_root_support, hb.image_support]
    exact Submodule.span_le.2 hl
  have h₀ : l (n • x) = 0 := hle hr
  rw [map_zsmul] at h₀
  exact (smul_eq_zero.1 h₀).resolve_left hn

end MainEquivalence

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **The derived group of a Levi subgroup** is semisimple, and every cocharacter of which some
multiple is a sum of coroots of the Levi subgroup comes from it. -/
theorem exists_derived_levi (hH : IsReductive k H) (P : Pinning k H Λ) {l : Λ →+ ℤ}
    (hl : P.IsDominant l) :
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (Λ' : Type u) (_ : AddCommGroup Λ')
      (_ : Module.Free ℤ Λ') (_ : Module.Finite ℤ Λ') (P' : Pinning k H' Λ')
      (φ : H ⧸ fixedIdeal (innerAction P.torus) l →ₐc[k] H') (f : Λ →+ Λ'),
      IsReductive k H' ∧ ConnectedSpace (PrimeSpectrum H') ∧
      LieAlgebra.IsKilling k (PointDerivation k H') ∧
      (∀ a : H, P'.torus (φ (Ideal.Quotient.mk _ a)) =
        AddMonoidAlgebra.mapDomainBialgHom k f (P.torus a)) ∧
      ∀ (d : Λ →+ ℤ) (n : ℤ), n ≠ 0 → n • d ∈ AddSubgroup.closure
        {c | ∃ β ∈ P.simpleRoots, l β = 0 ∧ P.IsCoroot β c} → ∃ e : Λ' →+ ℤ, e.comp f = d := by
  obtain ⟨H', _, _, Λ', Z, _, _, _, _, _, _, P', T, Q, φ, f, hH', _, hT, hQ, hφ, hP', hf⟩ :=
    exists_derived (isReductive_levi hH P.toBorelTorus l) (leviPinning hH P hl)
  refine ⟨H', _, _, Λ', _, _, _, P', (leftFactor k H' (AddMonoidAlgebra k Z)).comp φ,
    (AddMonoidHom.fst _ _).comp f, hH', inferInstance,
    isKilling_of_forall_positiveCoroots hH' P' hP', fun a => ?_, fun d n hn hd => ?_⟩
  · have h (y : H' ⊗[k] AddMonoidAlgebra k Z) : P'.torus (leftFactor k H' _ y) =
        AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.fst _ _) (Q.torus y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        rw [hQ.torus_tmul, leftFactor_tmul, map_smul, map_mul,
          AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom, AddMonoidHom.fst_comp_inl,
          AddMonoidAlgebra.mapDomainBialgHom_id, BialgHom.id_apply,
          AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom, AddMonoidHom.fst_comp_inr,
          mapDomainBialgHom_zero, CoalgHomClass.counit_comp_apply, Algebra.smul_def, mul_comm]
    exact (h _).trans ((congrArg _ (hφ.torus_apply _)).trans
      (AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom ..))
  · have : Algebra.Smooth k H := hH.1
    have : Algebra.Smooth k H' := hH'.1
    have hZ := isReductive_addMonoidAlgebra k Z
    have : Algebra.Smooth k (AddMonoidAlgebra k Z) := hZ.1
    have := connectedSpace_addMonoidAlgebra k Z
    obtain ⟨hG, _⟩ := isReductive_tensorProduct hH' hZ
    have : Algebra.Smooth k (H' ⊗[k] AddMonoidAlgebra k Z) := hG.1
    obtain ⟨ι, _, R, b, _, hb, -⟩ := exists_triangularFrame hH' P'
    let g : Λ →+ Λ' := (AddMonoidHom.fst _ _).comp f
    have hd' : n • d ∈ (AddMonoidHom.compHom.flip g.ker.subtype).ker := by
      refine (AddSubgroup.closure_le _).2 ?_ hd
      rintro c ⟨β, hβ, hl₀, hc⟩
      obtain ⟨c₀, hc₀, hc₁⟩ := exists_isCoroot_leviPinning hH hl hc.1 hl₀
      obtain rfl := hc₀.unique P.toBorelTorus hc
      have hβ' : f β ∈ Q.simpleRoots := hφ.image_simpleRoots hG ▸ Set.mem_image_of_mem f
        ((simpleRoots_leviBorelTorus hH P.toBorelTorus hl).ge ⟨hβ, hl₀⟩)
      rw [hQ.simpleRoots_eq, Set.subset_eq_empty (T.simpleRoots_subset.trans
        T.positiveRoots_subset) (BorelTorus.roots_eq_empty_of_injective hT), Set.image_empty,
        Set.union_empty, ← hb.image_support] at hβ'
      obtain ⟨_, ⟨i, hi, rfl⟩, hiβ⟩ := hβ'
      obtain rfl := (hφ.isCoroot_comp hc₁.1 (hiβ ▸ hQ.isCoroot_left (hb.isCoroot i)
        (c' := (R.toLinearMap.flip (R.coroot i)).toAddMonoidHom.comp (AddMonoidHom.fst _ _))
        (by ext; simp) (by ext; simp))).unique _ hc₁
      exact AddMonoidHom.ext fun x =>
        (congrArg (R.toLinearMap.flip (R.coroot i)) x.2).trans (map_zero _)
    refine ⟨g.liftOfRightInverse _ (Function.rightInverse_surjInv hf) ⟨d, fun x hx => ?_⟩,
      g.liftOfRightInverse_comp _ _ _⟩
    exact (smul_eq_zero.1 (DFunLike.congr_fun hd' ⟨x, hx⟩)).resolve_left hn

end SatakeTheory.MainEquivalence

end
