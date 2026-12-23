import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AwayChart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenUnits

/-!
# Sections of direct images of Weil sheaves

The sections of the direct image of a Weil sheaf on an open substack are the sections of the sheaf
on the open part of a scheme.

## Main results

* `WebsterWilliamson.Weil.nonempty_sections_directImage_iso`
-/

open CategoryTheory Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (c : SemiInvariant S)

namespace QuotientStack.LisseEtale

instance (p : LisseEtale S F) : Algebra.Etale p.ring (Localization.Away (c.value p.point)) :=
  .of_isLocalizationAway (c.value p.point)

/-- The open part of a scheme over a quotient stack where `c` is invertible. -/
abbrev away (p : LisseEtale S F) : LisseEtale S F := p.ofEtale (Localization.Away (c.value p.point))

/-- The chart of the open part of a scheme is the open part of its chart. -/
theorem nonempty_away_toChart_iso (p : LisseEtale S F) (m : ℕ) :
    Nonempty ((p.toChart m).away c ≅ (p.away c).toChart m) := by
  let X := (p.toChart m).away c
  let Y := (p.away c).toChart m
  have h (r : k) : algebraMap k Y.ring r = algebraMap k X.ring r :=
    IsScalarTower.algebraMap_apply k p.ring (Localization.Away (c.value p.point)) r
  let f : Y.ring →ₐ[k] X.ring := ⟨RingHom.id _, h⟩
  let g : X.ring →ₐ[k] Y.ring := ⟨RingHom.id _, fun r ↦ (h r).symm⟩
  let a : p.ring →ₐ[k] X.ring := ((p.toChart m).awayMap c).algHom
  let b : p.ring →ₐ[k] Y.ring := (p.ofEtaleMap (Localization.Away (c.value p.point))).algHom
  have hf : (1 : S.Group X.ring) • X.point = mapPoint f Y.point :=
    (one_smul _ _).trans (mapPoint_comp f b p.point)
  have hg : (1 : S.Group Y.ring) • Y.point = mapPoint g X.point :=
    (one_smul _ _).trans (mapPoint_comp g a p.point)
  let φ : X ⟶ Y := .mk f 0 (fun _ ↦ rfl) 1 hf le_rfl
  let ψ : Y ⟶ X := .mk g 0 (fun _ ↦ rfl) 1 hg le_rfl
  exact ⟨φ, ψ, Chart.Hom.ext rfl rfl ((mul_one _).trans (map_one _)),
    Chart.Hom.ext rfl rfl ((mul_one _).trans (map_one _))⟩

end QuotientStack.LisseEtale

namespace Weil

/-- The sections of Weil sheaves on a scheme, in a level of the projective systems. -/
def sections (p : LisseEtale S F) (m : ℕ) : WeilSystem S F R ⥤ ModuleCat.{0} R where
  obj V := (V.obj.a.obj (op m)).obj.obj (op p)
  map f := (f.hom.f.app (op m)).hom.app (op p)

/-- The sections of a direct image on a scheme are the sections on its open part. -/
theorem nonempty_sections_directImage_iso (V : WeilSystem S F R) (p : LisseEtale S F) (m : ℕ) :
    Nonempty ((sections p m).obj ((restriction F c.openPart R).rightAdjoint.obj
      ((restriction F c.openPart R).obj V)) ≅ (sections (p.away c) m).obj V) := by
  let T := toSystem S F R
  let M := T.objPreimage V
  let e : T.obj M ≅ V := T.objObjPreimageIso V
  let G := restriction F c.openPart R ⋙ (restriction F c.openPart R).rightAdjoint
  obtain ⟨i⟩ := p.nonempty_away_toChart_iso c m
  let e₁ : G.obj V ≅ T.obj ((directImage F R c.openPart).obj
      ((Charts.restriction F R c.openPart).obj M)) :=
    G.mapIso e.symm ≪≫ ((unitSquare (restrictionIso F R c.openPart)
      (restrictionAdjunction F R c.openPart)
      (Adjunction.ofIsLeftAdjoint (restriction F c.openPart R))).app M).symm
  let e₂ := ((restrictionAdjunction F R c.openPart).rightAdjointUniq
    (awaySectionsAdjunction F c R)).app ((Charts.restriction F R c.openPart).obj M)
  exact ⟨(sections p m).mapIso (e₁ ≪≫ T.mapIso e₂) ≪≫ M.obj.mapIso i.symm.op ≪≫
    (sections (p.away c) m).mapIso e⟩

end Weil

end WebsterWilliamson
