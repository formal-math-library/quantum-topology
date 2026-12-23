import Canon.Lemmas.Links3.Proofs.QuantumGroup.LowBasis
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeylVector
import Canon.Lemmas.StandardForms.CanonicalBasis.Presented
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleGlobal
import Canon.Published3.QuantumGroup.WeylCanonicalBasis

/-!
# The canonical basis of a Weyl module

`Canon.LusztigSpecialisation.weylGlobalBasis` is the basis of a Weyl module at a value of the
parameter that consists of the vectors `G(b)* v`, where `v` is the highest weight vector, `*` is the
anti-involution of Lusztig's algebra `f` that fixes the generators and `b` runs over the labels with
`ε_i(b) ≤ ⟨h_i, λ⟩` for all `i`.  Because `*` permutes the canonical basis of `f`, this is the
official canonical basis of the Weyl module, with other labels.

## Main results

* `Published3.Links.WeylCanonicalBasis.image_weylCanonicalBasis`: the bases agree.
* `Published3.Links.WeylCanonicalBasis.image_weylCanonicalBasis_eq_nonzero`: the official basis
  consists of the nonzero vectors `Canon.LusztigSpecialisation.weylGlobalVector`.
-/

open QuantumGroup StandardForms.CanonicalBasis
open Canon.NegativeHalf (GlobalLabel revGlobal toQuantumGroup)
open Canon.QuantumGroup (projHighestWeight)
open Canon.LusztigSpecialisation (ofForm weylGlobalBasis weylGlobalVector weylLabels)

namespace Published3.Links.WeylCanonicalBasis

variable {I : Type} (C : CartanDatum I)

/-- The embeddings of the two versions of `f` in the quantum group agree. -/
theorem genericEquiv_toNeg_ofOther (x : Canon.NegativeHalf C.toOther) :
    Uq.genericEquiv C (CrystalPresentation.toNeg (RootDatum.rootLattice C)
      (LusztigAlgebraB.ofOther C x)) = toQuantumGroup C.toOther.rootLattice x := by
  induction x using LusztigBialgebra.induction_theta_mul with
  | one => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul c a ha => simp only [map_smul, ha]
  | theta_mul i a ha =>
    simp only [map_mul, ha]
    congr 1
    rw [LusztigAlgebraB.ofOther_theta, CrystalPresentation.toNeg_theta,
      Canon.NegativeHalf.toQuantumGroup_theta]
    exact Uq.genericEquiv_F C i

/-- The official canonical basis of the negative part consists of the reversed global elements. -/
theorem mem_negCanonicalBasis_iff
    (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    u ∈ negCanonicalBasis (RootDatum.rootLattice C) ↔
      ∃ b : GlobalLabel C.toOther,
        Uq.genericEquiv C u = toQuantumGroup C.toOther.rootLattice (revGlobal b) := by
  rw [negCanonicalBasis_eq_image _ (CrystalPresentation.toNeg_theta _)]
  constructor
  · rintro ⟨P, hP, rfl⟩
    rw [← star_mem_canonicalBasis_iff, ← CanonicalBasis.image_canonicalBasis,
      CanonicalBasis.canonicalBasis_eq_range] at hP
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hP
    refine ⟨b, ?_⟩
    rw [← genericEquiv_toNeg_ofOther, revGlobal, CanonicalBasis.ofOther_rev, hb,
      LusztigAlgebraB.star_star]
  · rintro ⟨b, hb⟩
    refine ⟨LusztigAlgebraB.ofOther C (revGlobal b), ?_, (Uq.genericEquiv C).injective ?_⟩
    · rw [revGlobal, CanonicalBasis.ofOther_rev, star_mem_canonicalBasis_iff]
      exact CanonicalBasis.ofOther_mem_canonicalBasis C
        ((CanonicalBasis.canonicalBasis_eq_range C.toOther).ge ⟨b, rfl⟩)
    · rw [genericEquiv_toNeg_ofOther, hb]

variable {C} {k : Type*} [Field k] [CharZero k] {ζ : kˣ} {n : I → ℕ}

/-- A reversed global element kills the highest weight vector of the official simple module exactly
when it kills that of the simple module of the proofs. -/
theorem smul_genericVector_eq_zero_iff {x : Canon.NegativeHalf C.toOther}
    {u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    (hu : Uq.genericEquiv C u = toQuantumGroup C.toOther.rootLattice x) :
    u • Tilting.WeylModule.genericVector C (fun i => (n i : ℤ)) = 0 ↔
      projHighestWeight C.toOther n x = 0 := by
  rw [Tilting.smul_genericVector_eq_zero_iff, hu, Canon.QuantumGroup.projHighestWeight_apply,
    ← Canon.QuantumGroup.HighestWeightModule.mk_eq_smul]
  exact (Submodule.Quotient.mk_eq_zero _).symm

/-- A reversed global element kills the highest weight vector of the simple module of the proofs
exactly when its label has some `ε_i` more than `n i`. -/
theorem projHighestWeight_revGlobal_eq_zero_iff {D : Canon.CartanDatum I} {c : GlobalLabel D} :
    projHighestWeight D n (revGlobal c) = 0 ↔ c ∉ weylLabels D n := by
  have H := Canon.QuantumGroup.crystalLabelling_isCompatible D
  unfold revGlobal
  refine ⟨fun h hc => ?_, fun hc => ?_⟩
  · exact ((Canon.QuantumGroup.crystalLabelling D).linearIndependent_proj_rev_globalVec H
      n).ne_zero (⟨c, hc⟩ : weylLabels D n) h
  · exact (Canon.QuantumGroup.crystalLabelling D).projHighestWeight_rev_globalVec H hc

/-- The isomorphism of the Weyl modules carries the vector of an official element of the canonical
basis to the vector of a reversed global element. -/
theorem apply_ofLusztigForm_smul
    {e : Tilting.WeylModule C k ζ (fun i => (n i : ℤ)) ≃ₗ[k]
      Canon.LusztigSpecialisation.WeylModule C.toOther ζ n}
    (he : e (weylVector C k ζ fun i => (n i : ℤ)) =
      Canon.LusztigSpecialisation.weylVector C.toOther ζ n)
    (hu : ∀ u w, e (u • w) = RestrictedUq.otherEquiv C k ζ u • e w)
    {b : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)} {c : GlobalLabel C.toOther}
    (hb : Uq.genericEquiv C b.1 = toQuantumGroup C.toOther.rootLattice (revGlobal c)) :
    e (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k ζ b •
        Tilting.WeylModule.highestWeightVector C k ζ fun i => (n i : ℤ)) =
      weylGlobalVector C.toOther ζ n c := by
  refine (hu _ _).trans ?_
  rw [RestrictedUq.otherEquiv_ofLusztigForm]
  refine congrArg₂ (· • ·) (congrArg _ (Subtype.ext (hb.trans ?_))) he
  exact (Canon.lusztigForm.coe_globalMonomial c).symm

/-- A reversed global element comes from an official element of Lusztig's integral form. -/
theorem exists_mem_lusztigForm (c : GlobalLabel C.toOther) :
    ∃ b : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      Uq.genericEquiv C b.1 = toQuantumGroup C.toOther.rootLattice (revGlobal c) := by
  have h : CrystalPresentation.toNeg (RootDatum.rootLattice C)
      (LusztigAlgebraB.ofOther C (revGlobal c)) ∈
        Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) := by
    rw [← SetLike.mem_coe, ← image_integralForm _ (CrystalPresentation.toNeg_theta _)]
    exact ⟨_, (LusztigAlgebraB.ofOther_mem_integralForm_iff C _).2
      (Canon.NegativeHalf.rev_mem_integralForm
        ((Canon.QuantumGroup.crystalLabelling C.toOther).isGlobal_globalVec _ c).mem_integralForm),
      rfl⟩
  exact ⟨⟨_, (Algebra.adjoin_mono fun x hx => Or.inl (Or.inr hx) :
    Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ≤
      Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) h⟩, genericEquiv_toNeg_ofOther C _⟩

/-- **The bases agree**: the isomorphism of the Weyl modules carries the official canonical basis to
the basis of the proofs. -/
theorem image_weylCanonicalBasis
    {e : Tilting.WeylModule C k ζ (fun i => (n i : ℤ)) ≃ₗ[k]
      Canon.LusztigSpecialisation.WeylModule C.toOther ζ n}
    (he : e (weylVector C k ζ fun i => (n i : ℤ)) =
      Canon.LusztigSpecialisation.weylVector C.toOther ζ n)
    (hu : ∀ u w, e (u • w) = RestrictedUq.otherEquiv C k ζ u • e w) :
    e '' QuantumGroup.weylCanonicalBasis C k ζ (fun i => (n i : ℤ)) =
      Set.range (weylGlobalBasis C.toOther ζ n) := by
  ext w
  constructor
  · rintro ⟨_, ⟨b, hb, h0, rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := (mem_negCanonicalBasis_iff C _).1 hb
    rw [Ne, smul_genericVector_eq_zero_iff hc, projHighestWeight_revGlobal_eq_zero_iff,
      not_not] at h0
    rw [apply_ofLusztigForm_smul he hu hc]
    exact ⟨(⟨c, h0⟩ : weylLabels C.toOther n),
      Canon.LusztigSpecialisation.weylGlobalBasis_apply _⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨b, hb⟩ := exists_mem_lusztigForm c.1
    rw [Canon.LusztigSpecialisation.weylGlobalBasis_apply]
    refine ⟨_, ⟨b, (mem_negCanonicalBasis_iff C _).2 ⟨c.1, hb⟩, ?_, rfl⟩,
      apply_ofLusztigForm_smul he hu hb⟩
    rw [Ne, smul_genericVector_eq_zero_iff hb, projHighestWeight_revGlobal_eq_zero_iff, not_not]
    exact c.2

/-- The official canonical basis of a Weyl module consists of the vectors `G(b)* v` that are not
zero. -/
theorem image_weylCanonicalBasis_eq_nonzero
    {e : Tilting.WeylModule C k ζ (fun i => (n i : ℤ)) ≃ₗ[k]
      Canon.LusztigSpecialisation.WeylModule C.toOther ζ n}
    (he : e (weylVector C k ζ fun i => (n i : ℤ)) =
      Canon.LusztigSpecialisation.weylVector C.toOther ζ n)
    (hu : ∀ u w, e (u • w) = RestrictedUq.otherEquiv C k ζ u • e w) :
    e '' QuantumGroup.weylCanonicalBasis C k ζ (fun i => (n i : ℤ)) =
      Set.range (weylGlobalVector C.toOther ζ n) \ {0} := by
  rw [image_weylCanonicalBasis he hu]
  ext w
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c, (Canon.LusztigSpecialisation.weylGlobalBasis_apply c).symm⟩,
      Module.Basis.ne_zero _ c⟩
  · rintro ⟨⟨c, rfl⟩, h0⟩
    have hl : c ∈ weylLabels C.toOther n := by
      by_contra hl
      exact h0 (Canon.LusztigSpecialisation.globalMonomial_smul_eq_zero
        (fun i r hr => Canon.LusztigSpecialisation.dividedF_smul_weylVector i hr) hl)
    exact ⟨(⟨c, hl⟩ : weylLabels C.toOther n), Canon.LusztigSpecialisation.weylGlobalBasis_apply _⟩

end Published3.Links.WeylCanonicalBasis
