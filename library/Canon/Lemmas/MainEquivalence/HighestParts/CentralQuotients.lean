import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.MainEquivalence.HighestParts.CentralInvariants
import Canon.Lemmas.MainEquivalence.HighestParts.CoefficientAlgebra
import Canon.Lemmas.MainEquivalence.HighestParts.LiftedHoms
import Canon.Lemmas.RingTheory.HopfSubalgebraRestrict
import Canon.Lemmas.SatakeCategory.DualGroup.Reductive
import Canon.Lemmas.ShortProofs.GoodLocus.HopfFiniteType
import Canon.Lemmas.Unicity.Density

/-!
# Quotients of reductive groups by central subgroups

Let `A` be the functions on a monoid that contains a reductive group, and `l` a character of
infinite order of the centre of the group. The quotients of the monoid and of the group by the
kernel of `l` are again a monoid and a reductive group. The representations of the quotient of the
monoid are those whose central characters are multiples of `l`.

## Main results

* `MainEquivalence.exists_centralQuotient`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra FDComod
open LanglandsStatement (IsCentreInclusion)
open scoped TensorProduct

namespace MainEquivalence

variable {k A H : Type u} {Γ : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A]
  [Bialgebra k A] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Γ] {i : A →ₐc[k] H} {g : A}

/-- **The quotient of a reductive group by the kernel of a character of its centre.** -/
theorem exists_centralQuotient (hH : IsReductive k H) (hi : Function.Injective i)
    (hg : IsGroupLikeElem k g) (hloc : ∀ h : H, ∃ (n : ℕ) (a : A), i a = h * i g ^ n)
    {φ : H →ₐc[k] AddMonoidAlgebra k Γ} (hφ : IsCentreInclusion φ) {l : Γ}
    (hl : ∀ n : ℤ, n • l = 0 → n = 0) (hgl : φ (i g) = AddMonoidAlgebra.single l 1) :
    ∃ (A' H' : Type u) (_ : CommRing A') (_ : Bialgebra k A') (_ : CommRing H')
      (_ : HopfAlgebra k H') (i' : A' →ₐc[k] H') (j : A' →ₐc[k] A) (j' : H' →ₐc[k] H) (g' : A')
      (ζ : A' →ₐc[k] AddMonoidAlgebra k ℤ),
      IsReductive k H' ∧ Algebra.FiniteType k H' ∧ ConnectedSpace (PrimeSpectrum H') ∧
      Function.Injective i' ∧ Function.Injective j ∧ (∀ a, j' (i' a) = i (j a)) ∧
      (∀ h : H, (φ : H →ₐ[k] AddMonoidAlgebra k Γ).toLinearMap.lTensor H
        (Coalgebra.comul (R := k) h) = h ⊗ₜ[k] (1 : AddMonoidAlgebra k Γ) → ∃ h', j' h' = h) ∧
      (∀ q : H' →ₐ[k] k, ∃ p : H →ₐ[k] k, ∀ h, p (j' h) = q h) ∧
      IsGroupLikeElem k g' ∧ ζ g' = AddMonoidAlgebra.single 1 1 ∧
      (∀ h : H', ∃ (n : ℕ) (a : A'), i' a = h * i' g' ^ n) ∧
      (∀ (M : FDComod k A') (x : ℤ), weightSpace ζ M x =
        weightSpace (φ.comp i) ((corestrict j.toCoalgHom).obj M) (x • l)) ∧
      ∀ (M : FDComod k A) (x : ℤ), weightSpace (φ.comp i) M (x • l) = ⊤ →
        ∃ M' : FDComod k A', Nonempty ((corestrict j.toCoalgHom).obj M' ≅ M) := by
  have := HopfAlgebra.isDomain_of_connectedSpace k H
  let m := AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' (AddSubgroup.zmultiples l))
  let ψ : H →ₐc[k] AddMonoidAlgebra k (Γ ⧸ AddSubgroup.zmultiples l) := m.comp φ
  have hψ : ActsCentrally ψ := (actsCentrally_of_isCentreInclusion hφ).comp m
  have hψ' : ActsCentrally (ψ.comp i) := hψ.of_injective hi
  have hi₀ {a : A} : a ∈ invariantFunctions (ψ.comp i) ↔ i a ∈ invariantFunctions ψ :=
    ⟨fun ha => invariantPart_eq ha ▸ map_invariantPart (ψ := ψ) i a ▸ invariantPart_mem (i a),
      fun ha => by
        have h := (map_invariantPart i a).trans (invariantPart_eq ha)
        rw [← hi h]
        exact invariantPart_mem a⟩
  obtain ⟨H', _, _, j', hj', hr'⟩ : ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H')
      (j' : H' →ₐc[k] H), Function.Injective j' ∧
        ∀ h, (∃ h', j' h' = h) ↔ h ∈ invariantFunctions ψ := by
    obtain ⟨S, j', hj'⟩ := (isHopfSubalgebra_invariantFunctions hψ).exists_hopfAlgebra_bialgHom
    exact ⟨_, _, S, j', fun x y h => Subtype.ext ((hj' x).1.symm.trans (h.trans (hj' y).1)),
      fun h => ⟨fun ⟨x, hx⟩ => hx ▸ (hj' x).1 ▸ x.2, fun hh => ⟨⟨h, hh⟩, (hj' _).1⟩⟩⟩
  obtain ⟨A', _, _, j, hj, hr⟩ := (invariantFunctions (ψ.comp i)).exists_bialgebra
    fun a => comul_mem_invariantFunctions hψ'
  replace hr (a : A) : (∃ a', j a' = a) ↔ a ∈ invariantFunctions (ψ.comp i) := hr ▸ Iff.rfl
  obtain ⟨i', hi'⟩ := BialgHom.exists_lift hj' (i.comp j)
    fun a => (hr' _).2 (hi₀.1 ((hr _).1 ⟨a, rfl⟩))
  have hψl (x : ℤ) : m (AddMonoidAlgebra.single (x • l) 1) = 1 := by
    have h : QuotientAddGroup.mk' (AddSubgroup.zmultiples l) (x • l) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩
    exact (AddMonoidAlgebra.mapDomain_single).trans (h ▸ rfl)
  have hg₀ : i g ∈ invariantFunctions ψ := by
    rw [mem_invariantFunctions, (hg.map i).comul_eq_tmul_self]
    refine congrArg (i g ⊗ₜ[k] ·) ((congrArg m hgl).trans ?_)
    rw [← hψl 1, one_smul]
  obtain ⟨g', hg'⟩ := (hr g).2 (hi₀.2 hg₀)
  have := hj'.isDomain (j' : H' →+* H)
  have := ShortProofs.GoodLocus.finiteType_of_injective (j' : H' →ₐ[k] H) hj'
  let θ := AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom Γ l)
  have hθ : Function.Injective θ := AddMonoidAlgebra.mapDomain_injective fun x y h =>
    sub_eq_zero.1 (hl _ ((sub_smul x y l).trans (sub_eq_zero.2 h)))
  have hm (x : AddMonoidAlgebra k Γ) : ∃ b, θ b = invariantPart m x := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add x y hx hy =>
      obtain ⟨b, hb⟩ := hx
      obtain ⟨c, hc⟩ := hy
      exact ⟨b + c, by rw [map_add, map_add, hb, hc]⟩
    | single γ r =>
      have h : invariantPart m (AddMonoidAlgebra.single γ r) =
          weightFunctional m 0 (AddMonoidAlgebra.single γ r) • AddMonoidAlgebra.single γ 1 := by
        simp [invariantPart]
      by_cases hγ : γ ∈ AddSubgroup.zmultiples l
      · obtain ⟨x, rfl⟩ := hγ
        exact ⟨_, (map_smul θ _ (AddMonoidAlgebra.single x 1)).trans
          ((congrArg _ AddMonoidAlgebra.mapDomain_single).trans h.symm)⟩
      · refine ⟨0, (map_zero θ).trans (h.trans ?_).symm⟩
        have h₁ : weightFunctional m 0 (AddMonoidAlgebra.single γ r) = 0 := by
          have h₂ : m (AddMonoidAlgebra.single γ r) = AddMonoidAlgebra.single (γ : Γ ⧸ _) r :=
            AddMonoidAlgebra.mapDomain_single
          refine (congrArg (fun y : AddMonoidAlgebra k _ => y.coeff 0) h₂).trans ?_
          exact Finsupp.single_eq_of_ne fun h₃ => hγ ((QuotientAddGroup.eq_zero_iff γ).1 h₃.symm)
        rw [h₁, zero_smul]
  obtain ⟨ζ, hζ⟩ := BialgHom.exists_lift hθ (φ.comp (i.comp j)) fun a => by
    obtain ⟨b, hb⟩ := hm (φ (i (j a)))
    refine ⟨b, hb.trans ((map_invariantPart φ _).symm.trans (congrArg φ (invariantPart_eq ?_)))⟩
    exact hi₀.1 ((hr _).1 ⟨a, rfl⟩)
  have hH' : IsReductive k H' := SatakeCategory.isReductive_of_isActSemisimple fun M =>
    isActSemisimple_of_corestrictObj (i := j'.toCoalgHom) hj' (hH.isActSemisimple _)
  refine ⟨A', H', _, _, _, _, i', j, j', g', ζ, hH', this, inferInstance, ?_, hj, hi',
    fun h hh => (hr' h).2 ?_, fun q => ?_, ?_, hθ ?_, fun h => ?_, fun M x => ?_, fun M x hM => ?_⟩
  · exact fun x y h => hj (hi ((hi' x).symm.trans ((congrArg j' h).trans (hi' y))))
  · have h₁ := LinearMap.lTensor_comp_apply H m.toCoalgHom.toLinearMap
      (φ : H →ₐ[k] AddMonoidAlgebra k Γ).toLinearMap (Coalgebra.comul (R := k) h)
    rw [hh] at h₁
    exact h₁.trans (congrArg (h ⊗ₜ[k] ·) (map_one m))
  · have h₁ : (RingHom.ker q).map (j' : H' →ₐ[k] H) ≠ ⊤ := fun h => by
      have h₂ {h : H} (hh : h ∈ (RingHom.ker q).map (j' : H' →ₐ[k] H)) :
          ∀ b, ∃ x ∈ RingHom.ker q, j' x = invariantPart ψ (b * h) := by
        induction hh using Submodule.span_induction with
        | zero => exact fun b => ⟨0, zero_mem _, by rw [mul_zero, map_zero, map_zero]⟩
        | add x y _ _ hx hy =>
          intro b
          obtain ⟨x', hx', hx⟩ := hx b
          obtain ⟨y', hy', hy⟩ := hy b
          exact ⟨x' + y', add_mem hx' hy', by rw [map_add, mul_add, map_add, hx, hy]⟩
        | smul x y _ hy => exact fun b => mul_assoc b x y ▸ hy (b * x)
        | mem x hx =>
          obtain ⟨x, hx, rfl⟩ := hx
          intro b
          obtain ⟨y, hy⟩ := (hr' _).2 (invariantPart_mem (ψ := ψ) b)
          refine ⟨x * y, Ideal.mul_mem_right _ _ hx, ?_⟩
          rw [map_mul, hy, mul_comm b]
          exact (invariantPart_mul ((hr' _).1 ⟨x, rfl⟩) b).symm
      obtain ⟨x, hx, hx'⟩ := h₂ (h ▸ Submodule.mem_top : (1 : H) ∈ _) 1
      rw [one_mul, invariantPart_eq (one_mem _), ← map_one j'] at hx'
      exact one_ne_zero ((map_one q).symm.trans (hj' hx' ▸ hx))
    obtain ⟨M, hM, hM'⟩ := Ideal.exists_le_maximal _ h₁
    obtain ⟨p, rfl⟩ := Unicity.exists_algHom_ker_eq (k := k) M
    refine ⟨p, fun h => ?_⟩
    have h₂ : p (j' (h - algebraMap k H' (q h))) = 0 := hM' (Ideal.mem_map_of_mem _ (by simp))
    rw [map_sub, map_sub, sub_eq_zero] at h₂
    exact h₂.trans ((congrArg p ((j' : H' →ₐ[k] H).commutes _)).trans (p.commutes _))
  · exact isGroupLikeElem_of_injective hj (hg'.symm ▸ hg)
  · refine (hζ g').trans ((congrArg (fun a => φ (i a)) hg').trans (hgl.trans ?_))
    refine Eq.trans ?_ AddMonoidAlgebra.mapDomain_single.symm
    rw [zmultiplesHom_apply, one_smul]
  · obtain ⟨n, a, ha⟩ := hloc (j' h)
    have h₁ : i a ∈ invariantFunctions ψ := ha ▸ mul_mem ((hr' _).1 ⟨h, rfl⟩) (pow_mem hg₀ n)
    obtain ⟨a', rfl⟩ := (hr a).2 (hi₀.2 h₁)
    refine ⟨n, a', hj' ?_⟩
    rw [hi', map_mul, map_pow, hi', BialgHom.comp_apply, BialgHom.comp_apply, ha, hg']
  · have h : θ.comp ζ = (φ.comp i).comp j := DFunLike.ext _ _ hζ
    refine Eq.trans ?_ (LanglandsSatake.weightSpace_corestrictObj_comp j (φ.comp i) M _).symm
    rw [← h]
    ext v
    have h₁ := LinearMap.lTensor_comp_apply M θ.toCoalgHom.toLinearMap ζ.toCoalgHom.toLinearMap
      (M.coact v)
    have h₂ : θ (AddMonoidAlgebra.single x 1) = AddMonoidAlgebra.single (x • l) 1 :=
      AddMonoidAlgebra.mapDomain_single
    rw [mem_weightSpace, mem_weightSpace, ← h₂]
    exact (Module.Flat.lTensor_preserves_injective_linearMap (M := M) θ.toCoalgHom.toLinearMap
      hθ).eq_iff.symm.trans (h₁ ▸ Iff.rfl)
  · let b := Module.finBasis k M
    have h₁ (v : M) : act (weightFunctional (ψ.comp i) 0) M v = v := by
      refine (act_weightFunctional_eq (ψ.comp i) M (χ := 0) ?_ 0).trans (if_pos rfl)
      have h₂ := LinearMap.lTensor_comp_apply M m.toCoalgHom.toLinearMap
        (φ.comp i).toCoalgHom.toLinearMap (M.coact v)
      rw [mem_weightSpace.1 (hM ▸ Submodule.mem_top : v ∈ weightSpace (φ.comp i) M (x • l))] at h₂
      exact h₂.trans (congrArg (v ⊗ₜ[k] ·) (hψl x))
    have h₂ (p q) : ∃ a', j a' = coeff M b p q := (hr _).2 (by
      have h₃ (r) : weightFunctional (ψ.comp i) 0 (coeff M b r q) = if r = q then 1 else 0 := by
        have h := congrArg (b.coord r) (h₁ (b q))
        rw [act_apply, coact_basis M b] at h
        simpa [Finsupp.single_apply, eq_comm] using h
      have h₃ : invariantPart (ψ.comp i) (coeff M b p q) = coeff M b p q := by
        refine (congrArg (fun t => TensorProduct.rid k A ((weightFunctional (ψ.comp i) 0).lTensor A
          t)) ((isComatrix_coeff M b).1 p q)).trans ?_
        simp [h₃]
      exact h₃ ▸ invariantPart_mem _)
    choose c hc using h₂
    exact exists_corestrictObj_iso hj M b c hc

end MainEquivalence
