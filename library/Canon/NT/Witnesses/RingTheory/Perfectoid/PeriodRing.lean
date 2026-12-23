import Canon.RingTheory.Perfectoid.PeriodRing
import Canon.RingTheory.Perfectoid.PeriodRing.Sanity

universe u

open CategoryTheory

noncomputable section

namespace NT.Witnesses.RingTheory.Perfectoid.PeriodRing

/-- Multiplication by a `φ`-fixed scalar `c ∈ B` is an endomorphism of any Dieudonné module
`(M, φ_M)` over `(B, φ)`. -/
def smulHom {B : Type u} [CommRing B] {φ : B →+* B} (M : DieudonneModule φ) (c : B)
    (hc : φ c = c) : DieudonneModule.Hom M M where
  hom := c • 𝟙 M.carrier
  comm := by
    ext x
    simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id]
    erw [LinearMap.comp_apply, LinearMap.comp_apply, ModuleCat.ExtendScalars.map_tmul]
    erw [DieudonneModule.frob_one_tmul_smul, hc]
    rfl

/-- Inhabitant: multiplication by `p = 3` (fixed by `φ`, a unit of `B_crys⁺ = A_crys[1/p]`) as an
automorphism of the rank-one Dieudonné module `(B_crys⁺, p·φ)` over `B_crys⁺(O_C/p)`, `C = ℂ_p`. -/
def mulP : DieudonneModule.Hom bCrysTwist bCrysTwist :=
  smulHom bCrysTwist 3 (map_natCast _ 3)

end NT.Witnesses.RingTheory.Perfectoid.PeriodRing

