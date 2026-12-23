import Canon.Lemmas.MainEquivalence.Doubled.Proofs.KernelValues

/-!
# Central points lift along isogenies

An isogeny of pinned groups embeds the characters of the centre of its target into those of the
centre of its source.  So central points lift along it.

## Main results

* `SatakeTheory.MainEquivalence.exists_centrePoints_lift`: central points lift.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra _root_.MainEquivalence
open scoped MonObj

namespace SatakeTheory.MainEquivalence

/-- Characters with values in an algebraically closed field extend from subgroups. -/
theorem exists_hom_units_comp_eq {k : Type*} [Field k] [IsAlgClosed k] {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] {g : A →+ B} (hg : Function.Injective g)
    (c : A →+ Additive kˣ) : ∃ c' : B →+ Additive kˣ, c'.comp g = c := by
  let _ : DivisibleBy (Additive kˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn z => by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z.toMul : k) (Nat.pos_of_ne_zero hn)
    have hw0 : w ≠ 0 := fun h => z.toMul.ne_zero (by rw [← hw, h, zero_pow hn])
    exact ⟨.ofMul (Units.mk0 w hw0), congrArg Additive.ofMul (Units.ext hw)⟩
  let _ : DivisibleBy (Additive kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  exact (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom g hg c

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ Λ₁ Λ₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁}
  {f : Λ₂ →+ Λ₁}

/-- **Central points lift along isogenies.** -/
theorem exists_centrePoints_lift (h₁ : IsReductive k H₁) (h : IsIsogeny P₁ P₂ φ f)
    (z : CentrePoints P₂) :
    ∃ z₁ : CentrePoints P₁, z₁ ≫ centreMap P₁ ≫ isogenyHom φ = z ≫ centreMap P₂ ∧
      ∀ x : Λ₂, centreCharacter P₁ (f x) z₁ = centreCharacter P₂ x z := by
  have hf : (AddSubgroup.closure P₂.simpleRoots).map f = AddSubgroup.closure P₁.simpleRoots := by
    rw [AddMonoidHom.map_closure, h.image_simpleRoots h₁]
  let g : Λ₂ ⧸ AddSubgroup.closure P₂.simpleRoots →+ Λ₁ ⧸ AddSubgroup.closure P₁.simpleRoots :=
    QuotientAddGroup.map _ _ f (AddSubgroup.map_le_iff_le_comap.1 hf.le)
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun a ha => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    have hx : f x ∈ AddSubgroup.closure P₁.simpleRoots := (QuotientAddGroup.eq_zero_iff _).1 ha
    rw [← hf, AddSubgroup.mem_map_iff_mem h.injective] at hx
    exact (QuotientAddGroup.eq_zero_iff _).2 hx
  obtain ⟨c, hc⟩ := exists_hom_units_comp_eq hg (AddMonoidHom.mk'
    (fun a => Additive.ofMul (pointCharacter (k := k) a z)) fun a b =>
      congrArg Additive.ofMul (DFunLike.congr_fun (pointCharacter_add a b) z))
  obtain ⟨z₁, hz₁⟩ := exists_pointCharacter_eq (AddMonoidHom.toMultiplicativeLeft c)
  have hz (a) : pointCharacter (g a) z₁ = pointCharacter a z :=
    (hz₁ _).trans (congrArg Additive.toMul (DFunLike.congr_fun hc a))
  refine ⟨z₁, ?_, fun x => hz x⟩
  have e : z₁ ≫ isogenyHom (AddMonoidAlgebra.mapDomainBialgHom k g) = z :=
    mul_inv_eq_one.1 (eq_one_of_forall_pointCharacter fun a => by
      rw [map_mul, map_inv, pointCharacter_comp, hz, mul_inv_cancel])
  rw [← e, Category.assoc]
  refine congrArg (z₁ ≫ ·) ?_
  rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
  refine congrArg _ (AlgHom.ext fun a => ?_)
  change AddMonoidAlgebra.mapDomainBialgHom k _ (P₁.torus (φ a)) =
    AddMonoidAlgebra.mapDomainBialgHom k g (AddMonoidAlgebra.mapDomainBialgHom k _ (P₂.torus a))
  rw [h.torus_apply]
  simp only [AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
  rfl

end SatakeTheory.MainEquivalence

end
