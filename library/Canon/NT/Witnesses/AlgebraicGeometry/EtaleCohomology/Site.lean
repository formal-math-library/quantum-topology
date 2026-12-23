import Canon.AlgebraicGeometry.EtaleCohomology.Site

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace NT.Witnesses.AlgebraicGeometry.EtaleCohomology.Site

/-- The ring `ℤ[1/2]`, the localisation of `ℤ` away from `2`. -/
abbrev ZHalf : Type := Localization.Away (2 : ℤ)

instance : IsDomain ZHalf :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)

/-- The open immersion `Spec ℤ[1/2] → Spec ℤ`, an étale morphism. -/
abbrev specZHalfHom : Spec (.of ZHalf) ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ ZHalf))

/-- `Spec ℤ[1/2]` as an étale `Spec ℤ`-scheme. -/
abbrev specZHalf : (Spec (.of ℤ)).Etale :=
  Scheme.Etale.mk specZHalfHom

/-- The generic point `(0)` of `Spec ℤ[1/2]`. -/
def genPt : Spec (.of ZHalf) :=
  genericPoint (Spec (.of ZHalf))

/-- An étale neighbourhood of the generic point of `Spec ℤ`: the open immersion
`Spec ℤ[1/2] → Spec ℤ` (an étale morphism) with the generic point `(0)` of `Spec ℤ[1/2]`, which
maps to the generic point `(0)` of `Spec ℤ`.
Original citation: Milne, Lectures on Étale Cohomology, p. 12.
See more: Stacks Project, Tag 02LE (étale neighbourhood of a point). -/
def e : (Spec (.of ℤ)).EtaleNeighborhood (specZHalfHom genPt) where
  U := specZHalf
  pt := genPt
  hom_pt := rfl

/-- The point of `Spec ℤ` that `e` is a neighbourhood of is the generic point `(0)` of `Spec ℤ`:
the open immersion `Spec ℤ[1/2] → Spec ℤ` has dense image, so it carries generic point to generic
point. -/
theorem specZHalfHom_genPt : specZHalfHom genPt = genericPoint (Spec (.of ℤ)) := by
  have hd : DenseRange specZHalfHom := by
    refine (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
      (algebraMap ℤ ZHalf)).2 ?_
    intro a ha
    have : a = 0 := IsLocalization.injective ZHalf
      (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero) (by simpa using ha)
    simp [this]
  have h := (genericPoint_spec (Spec (.of ZHalf))).image specZHalfHom.continuous
  rw [Set.image_univ, hd.closure_eq] at h
  exact h.eq (genericPoint_spec _)

end NT.Witnesses.AlgebraicGeometry.EtaleCohomology.Site

