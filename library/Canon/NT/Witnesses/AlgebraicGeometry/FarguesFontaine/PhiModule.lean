import Canon.AlgebraicGeometry.FarguesFontaine.PhiModule
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

noncomputable section

open CategoryTheory FarguesFontaine

namespace NT.Witnesses.AlgebraicGeometry.FarguesFontaine.PhiModule

variable (p : ℕ) [Fact p.Prime]

/-- A concrete perfect ring of characteristic `p`: the perfection `𝔽_p[t^{1/p^∞}]` of `𝔽_p[t]`. -/
abbrev PerfO : Type := PerfectClosure (Polynomial (ZMod p)) p

/-- The element `ϖ = t` of `𝔽_p[t^{1/p^∞}]`. -/
abbrev unif : PerfO p := PerfectClosure.of (Polynomial (ZMod p)) p Polynomial.X

example : CharP (PerfO p) p := inferInstance

example : PerfectRing (PerfO p) p := inferInstance

/-- `O(Y_[0,r](S)) = W(O)⟨pᵃ/[ϖ]ᵇ⟩[1/[ϖ]]` for `O = 𝔽_p[t^{1/p^∞}]`, `ϖ = t`
(the `ring` half of a would-be `LatticeData` at one `S`). -/
abbrev ringY (r : Set.Ioi (0 : ℚ)) : CommRingCat.{0} :=
  CommRingCat.of (YIci.sections p (unif p) r)

/-- `φ⁻¹` on `O(Y_[0,r](S))` (the `frobInv` half of a would-be `LatticeData` at one `S`). -/
def frobInvY (r : Set.Ioi (0 : ℚ)) : ringY p r ⟶ ringY p r :=
  CommRingCat.ofHom (YIci.frobInv p (unif p) r)

/-- The restriction `O(Y_[0,1]) → O(Y_[0,1/2])` along the cofinal radii. -/
def restrictY : ringY p (YIci.radiusSeq 0) ⟶ ringY p (YIci.radiusSeq 1) :=
  CommRingCat.ofHom (YIci.restrictSucc p (unif p) 0)

/-- The integral Robba ring `R̃^{int}` of `O = 𝔽_p[t^{1/p^∞}]`. -/
abbrev robbaInt : CommRingCat.{0} := integralRobbaRing p (unif p)

/-- The unit `φ⁻¹`-module `O_{Y_[0,1/2](S)}` for `p = 2`, `O = 𝔽₂[t^{1/2^∞}]`, `ϖ = t`:
`E = H⁰(Y_[0,1/2], O)`, free of rank one, with the canonical isomorphism `(φ⁻¹)^*O ≅ O`
(`A ⊗_{φ⁻¹,A} A ≅ A`, `a ⊗ b ↦ a · φ⁻¹(b)`), the trivial vector bundle with its `φ⁻¹`-structure. -/
def unitPhiInvModule : PhiInvModule (YIci.frobInv 2 (unif 2) (YIci.radiusSeq 1)) where
  carrier := ModuleCat.of _ (YIci.sections 2 (unif 2) (YIci.radiusSeq 1))
  finite := inferInstance
  projective := inferInstance
  iso := (Functor.Monoidal.εIso
    (ModuleCat.extendScalars (YIci.frobInv 2 (unif 2) (YIci.radiusSeq 1)))).symm

/-- `W(O)[1/[ϖ]] → W(O)[1/(p[ϖ])]`, toward the restriction `O(Y_[0,r]) → O(Y_[s,r])`. -/
def awayPT : Localization.Away (WittVector.teichmuller p (unif p)) →+*
    Localization.Away ((p : WittVector p (PerfO p)) * WittVector.teichmuller p (unif p)) :=
  IsLocalization.Away.lift _ (g := algebraMap _ _) <|
    isUnit_of_mul_isUnit_right (x := algebraMap _ _ (p : WittVector p (PerfO p))) <| by
      rw [← map_mul]
      exact IsLocalization.Away.algebraMap_isUnit
        ((p : WittVector p (PerfO p)) * WittVector.teichmuller p (unif p))

/-- The ring of definition `W(O)[pᵃ/[ϖ]ᵇ, [ϖ]ᵈ/pᶜ] ⊆ W(O)[1/(p[ϖ])]` of `Y_[s,r]`
(`r = a/b`, `s = c/d`). -/
abbrev sectionsIntIcc (s r : Set.Ioi (0 : ℚ)) :
    Subalgebra (WittVector p (PerfO p))
      (Localization.Away ((p : WittVector p (PerfO p)) * WittVector.teichmuller p (unif p))) :=
  Algebra.adjoin _ {awayPT p (YIci.ratio p (unif p) r.1),
    algebraMap _ _ (WittVector.teichmuller p (unif p) ^ s.1.den) *
      IsLocalization.Away.invSelf ((p : WittVector p (PerfO p)) *
        WittVector.teichmuller p (unif p)) ^ s.1.num.toNat *
      algebraMap _ _ (WittVector.teichmuller p (unif p) ^ s.1.num.toNat)}

end NT.Witnesses.AlgebraicGeometry.FarguesFontaine.PhiModule
