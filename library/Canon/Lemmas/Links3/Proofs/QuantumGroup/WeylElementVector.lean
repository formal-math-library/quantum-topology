import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeylCanonicalBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylTensor

/-!
# The vectors of the global elements in a Weyl module

The proof that tensor products of Weyl modules have Weyl filtrations uses the Weyl module of highest
weight `n` as an object of a category of finite-dimensional modules, and in it the vectors `G(b) v`,
where `v` is the highest weight vector and `G(b)` runs over the global elements of Lusztig's
algebra `f`. The object is the official Weyl module, and the vectors that are not zero are its
official canonical basis.

## Main results

* `Published3.Links.WeylElementVector.exists_weylModuleObject_equiv`: the object is the official
  Weyl module.
* `Published3.Links.WeylElementVector.image_weylCanonicalBasis`: the vectors are its canonical
  basis.
-/

universe u

open QuantumGroup StandardForms.CanonicalBasis
open Canon.NegativeHalf (GlobalLabel globalElement toQuantumGroup)
open Canon.QuantumGroup (projHighestWeight crystalLabelling crystalLabelling_isCompatible)
open Canon.LusztigSpecialisation (ofForm weylElementVector weylModuleObject weylObjectVector)

namespace Published3.Links.WeylElementVector

variable {I : Type} (C : CartanDatum I)

/-- The official canonical basis of the negative part consists of the global elements. -/
theorem mem_negCanonicalBasis_iff
    (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    u ∈ negCanonicalBasis (RootDatum.rootLattice C) ↔ ∃ b : GlobalLabel C.toOther,
      Uq.genericEquiv C u = toQuantumGroup C.toOther.rootLattice (globalElement C.toOther b) := by
  rw [negCanonicalBasis_eq_image _ (CrystalPresentation.toNeg_theta _)]
  constructor
  · rintro ⟨P, hP, rfl⟩
    rw [← CanonicalBasis.image_canonicalBasis, CanonicalBasis.canonicalBasis_eq_range] at hP
    obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := hP
    exact ⟨b, WeylCanonicalBasis.genericEquiv_toNeg_ofOther C _⟩
  · rintro ⟨b, hb⟩
    refine ⟨LusztigAlgebraB.ofOther C (globalElement C.toOther b),
      CanonicalBasis.ofOther_mem_canonicalBasis C
        ((CanonicalBasis.canonicalBasis_eq_range C.toOther).ge ⟨b, rfl⟩),
      (Uq.genericEquiv C).injective ?_⟩
    rw [WeylCanonicalBasis.genericEquiv_toNeg_ofOther, hb]

/-- A global element kills the highest weight vector of the simple module exactly when its label
does not survive in the module. -/
theorem projHighestWeight_globalElement_eq_zero_iff {D : Canon.CartanDatum I} {n : I → ℕ}
    {c : GlobalLabel D} :
    projHighestWeight D n (globalElement D c) = 0 ↔ c ∉ (crystalLabelling D).surviving n := by
  have H := crystalLabelling_isCompatible D
  refine ⟨fun h hc => ?_, fun hc => (crystalLabelling D).projHighestWeight_globalVec H hc⟩
  exact ((crystalLabelling D).isNearlyOrthonormal_projHighestWeight_globalVec H
    n).linearIndependent.ne_zero (⟨c, hc⟩ : (crystalLabelling D).surviving n) h

variable {C} {k : Type u} [Field k] [CharZero k] {ζ : kˣ} {n : I → ℕ}

/-- The isomorphism of the Weyl modules carries the vector of an official element of the canonical
basis to the vector of a global element. -/
theorem apply_ofLusztigForm_smul
    {e : Tilting.WeylModule C k ζ (fun i => (n i : ℤ)) ≃ₗ[k]
      Canon.LusztigSpecialisation.WeylModule C.toOther ζ n}
    (he : e (weylVector C k ζ fun i => (n i : ℤ)) =
      Canon.LusztigSpecialisation.weylVector C.toOther ζ n)
    (hu : ∀ u w, e (u • w) = RestrictedUq.otherEquiv C k ζ u • e w)
    {b : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)} {c : GlobalLabel C.toOther}
    (hb : Uq.genericEquiv C b.1 =
      toQuantumGroup C.toOther.rootLattice (globalElement C.toOther c)) :
    e (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k ζ b •
        Tilting.WeylModule.highestWeightVector C k ζ fun i => (n i : ℤ)) =
      weylElementVector C.toOther ζ n c := by
  refine (hu _ _).trans ?_
  rw [RestrictedUq.otherEquiv_ofLusztigForm]
  refine congrArg₂ (· • ·) (congrArg _ (Subtype.ext (hb.trans ?_))) he
  exact (Canon.lusztigForm.coe_globalFormElement c).symm

/-- A global element comes from an official element of Lusztig's integral form. -/
theorem exists_mem_lusztigForm (c : GlobalLabel C.toOther) :
    ∃ b : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C), Uq.genericEquiv C b.1 =
      toQuantumGroup C.toOther.rootLattice (globalElement C.toOther c) := by
  have h : CrystalPresentation.toNeg (RootDatum.rootLattice C)
      (LusztigAlgebraB.ofOther C (globalElement C.toOther c)) ∈
        Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) := by
    rw [← SetLike.mem_coe, ← image_integralForm _ (CrystalPresentation.toNeg_theta _)]
    exact ⟨_, (LusztigAlgebraB.ofOther_mem_integralForm_iff C _).2
      ((crystalLabelling C.toOther).isGlobal_globalVec _ c).mem_integralForm, rfl⟩
  exact ⟨⟨_, (Algebra.adjoin_mono fun x hx => Or.inl (Or.inr hx) :
    Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ≤
      Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) h⟩,
    WeylCanonicalBasis.genericEquiv_toNeg_ofOther C _⟩

/-- **The canonical basis of a Weyl module** consists of the vectors of the global elements whose
labels survive in the simple module. -/
theorem image_weylCanonicalBasis
    {e : Tilting.WeylModule C k ζ (fun i => (n i : ℤ)) ≃ₗ[k]
      Canon.LusztigSpecialisation.WeylModule C.toOther ζ n}
    (he : e (weylVector C k ζ fun i => (n i : ℤ)) =
      Canon.LusztigSpecialisation.weylVector C.toOther ζ n)
    (hu : ∀ u w, e (u • w) = RestrictedUq.otherEquiv C k ζ u • e w) :
    e '' QuantumGroup.weylCanonicalBasis C k ζ (fun i => (n i : ℤ)) =
      weylElementVector C.toOther ζ n '' (crystalLabelling C.toOther).surviving n := by
  ext w
  constructor
  · rintro ⟨_, ⟨b, hb, h0, rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := (mem_negCanonicalBasis_iff C _).1 hb
    rw [Ne, WeylCanonicalBasis.smul_genericVector_eq_zero_iff hc,
      projHighestWeight_globalElement_eq_zero_iff, not_not] at h0
    exact ⟨c, h0, (apply_ofLusztigForm_smul he hu hc).symm⟩
  · rintro ⟨c, h0, rfl⟩
    obtain ⟨b, hb⟩ := exists_mem_lusztigForm c
    refine ⟨_, ⟨b, (mem_negCanonicalBasis_iff C _).2 ⟨c, hb⟩, ?_, rfl⟩,
      apply_ofLusztigForm_smul he hu hb⟩
    rw [Ne, WeylCanonicalBasis.smul_genericVector_eq_zero_iff hb,
      projHighestWeight_globalElement_eq_zero_iff, not_not]
    exact h0

variable (C ζ n)

/-- **The Weyl module as an object.** In finite type a linear bijection of the official Weyl module
with the object of the proofs carries the highest weight vector to the highest weight vector and the
action of the restricted quantum group to the action. -/
theorem exists_weylModuleObject_equiv (hD : C.toOther.IsFiniteType) :
    ∃ e : Tilting.WeylModule C k ζ (fun i => (n i : ℤ)) ≃ₗ[k] weylModuleObject C.toOther ζ hD n,
      e (Tilting.WeylModule.highestWeightVector C k ζ fun i => (n i : ℤ)) =
        weylObjectVector C.toOther ζ hD n ∧
      ∀ u w, e (u • w) =
        (weylModuleObject C.toOther ζ hD n).action (RestrictedUq.otherEquiv C k ζ u) (e w) :=
  Tilting.exists_weylModuleOtherEquiv C k ζ n

end Published3.Links.WeylElementVector
