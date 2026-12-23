import Canon.Lemmas.MainEquivalence.Push.BorelContraction

/-!
# The cocharacter of a contraction is dominant

A group with a contraction is the attractor of its cocharacter.  So the cocharacter is dominant if
the group is a Borel subgroup.

## Main results

* `MainEquivalence.Contraction.attractorIdeal_eq_bot`: the group is the attractor.
* `MainEquivalence.Contraction.isDominant`: the cocharacter is dominant.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open LanglandsSpectral PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [Field k] {H Λ : Type u} [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]

/-- **A group with a contraction is the attractor** of its cocharacter. -/
theorem Contraction.attractorIdeal_eq_bot {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ}
    {c : Contraction ((Spec (.of H)).asOver (Spec (.of k)))}
    (hc : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)) :
    attractorIdeal (innerAction φ) l = ⊥ := by
  refine Ideal.span_eq_bot.2 fun a ⟨x, hx, ha⟩ => ?_
  let e : AddMonoidAlgebra H ℕ →ₐ[k] AddMonoidAlgebra H ℤ :=
    AddMonoidAlgebra.mapDomainAlgHom k H (Nat.castAddMonoidHom ℤ)
  let δ : AddMonoidAlgebra k ℕ →ₐ[k] AddMonoidAlgebra H ℕ :=
    AddMonoidAlgebra.lift k _ ℕ (AddMonoidAlgebra.of H ℕ)
  let g : H →ₐ[k] AddMonoidAlgebra H ℕ := (Algebra.ofId H (AddMonoidAlgebra H ℕ)).restrictScalars k
  obtain ⟨α, hα⟩ := algHomEquivSpec.surjective
    (lift (algHomEquivSpec δ) (algHomEquivSpec g) ≫ c.act)
  let v : (AddMonoidAlgebra H ℤ)ˣ := (AddMonoidAlgebra.of H ℤ).toHomUnits (.ofAdd 1)
  have hv (n : ℤ) : ((v ^ n : (AddMonoidAlgebra H ℤ)ˣ) : AddMonoidAlgebra H ℤ) = .single n 1 := by
    rw [← map_zpow, ← ofAdd_zsmul]
    simp
  let δ' : AddMonoidAlgebra k ℤ →ₐ[k] AddMonoidAlgebra H ℤ :=
    AddMonoidAlgebra.lift k _ ℤ (AddMonoidAlgebra.of H ℤ)
  have h₁ : e.comp δ = δ'.comp (AddMonoidAlgebra.mapDomainAlgHom k k (Nat.castAddMonoidHom ℤ)) := by
    refine AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)
    have h : δ (.single n 1) = .single n 1 := (AddMonoidAlgebra.lift_single ..).trans (one_smul k _)
    have h' : δ' (.single (n : ℤ) 1) = .single (n : ℤ) 1 :=
      (AddMonoidAlgebra.lift_single ..).trans (one_smul k _)
    exact (congrArg e h).trans (AddMonoidAlgebra.mapDomain_single.trans
      (h'.symm.trans (congrArg δ' AddMonoidAlgebra.mapDomain_single.symm)))
  have h₂ : algHomEquivSpec δ' ≫ c.cocharacter = pointsHom k H _
      (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k Λ) (cocharacterAt l v)) := by
    rw [hc]
    refine (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext fun b => ?_))
    refine DFunLike.congr_fun (f := δ'.comp (AddMonoidAlgebra.mapDomainBialgHom k l : _ →ₐ[k] _))
      (g := AddMonoidAlgebra.lift k _ Λ (cocharacterAt l v)) (algHom_ext_single fun y => ?_) (φ b)
    rw [AddMonoidAlgebra.lift_single, one_smul]
    exact (congrArg δ' (AddMonoidAlgebra.mapDomainBialgHom_single l y 1)).trans
      ((AddMonoidAlgebra.lift_single ..).trans ((one_smul k _).trans (hv _).symm))
  have h₃ : algHomEquivSpec (e.comp α) = pointsHom k H _ ((innerAction φ).act (cocharacterAt l v)
      (Points.ofAlgHom k H (e.comp g))) := by
    rw [algHomEquivSpec_comp, hα, comp_lift_assoc, ← algHomEquivSpec_comp, h₁, algHomEquivSpec_comp]
    refine (c.units_act _ _).trans ?_
    have h : algHomEquivSpec e ≫ algHomEquivSpec g = pointsHom k H _ (Points.ofAlgHom k H
      (e.comp g)) := (algHomEquivSpec_comp _ _).symm
    rw [h₂, h, ← map_inv, ← map_mul, ← map_mul]
    rfl
  have h₄ : e (α a) = pointHom ((innerAction φ).act (cocharacterAt l v)
    (Points.ofAlgHom k H (e.comp g))) a := DFunLike.congr_fun (algHomEquivSpec.injective h₃) a
  rw [CharacterAction.pointHom_act_apply, (innerAction φ).mem_grading.1 ha,
    AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)] at h₄
  have h₅ : e (α a) = .single (l x) a := by
    refine h₄.trans
      ((congrArg₂ (· * ·) (AddMonoidAlgebra.mapDomain_single (a := 0)) (hv _)).trans ?_)
    rw [AddMonoidAlgebra.single_mul_single, map_zero, zero_add, mul_one]
    rfl
  have h₆ : (e (α a)).coeff (l x) = 0 := Finsupp.mapDomain_of_notMem_range _ _ fun ⟨n, hn⟩ =>
    hx.not_ge (hn ▸ Int.natCast_nonneg n)
  rwa [h₅, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h₆

/-- **The cocharacter of a contraction** of a Borel subgroup is dominant. -/
theorem Contraction.isDominant [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hH : IsReductive k H) {P : BorelTorus k H Λ} {l : Λ →+ ℤ} {c : Contraction P.borelGroup}
    (hc : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k l).comp
      P.torusRestriction)) : P.IsDominant l := by
  refine (attractorIdeal_le_borel_iff hH P l).1 (Ideal.span_le.2 fun a ⟨x, hx, ha⟩ => ?_)
  have h : Ideal.Quotient.mk P.borel a ∈ attractorIdeal (innerAction P.torusRestriction) l :=
    Ideal.subset_span ⟨x, hx, map_mem_grading (φ := P.torus) (φ' := P.torusRestriction)
      (s := .id Λ) (c := Bialgebra.Quotient.mkBialgHom (R := k) P.borel)
      (by rw [AddMonoidAlgebra.mapDomainBialgHom_id]; rfl) ha⟩
  rw [c.attractorIdeal_eq_bot hc] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 h

end MainEquivalence
