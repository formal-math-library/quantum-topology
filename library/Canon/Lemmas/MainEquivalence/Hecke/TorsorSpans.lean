import Canon.ClassicalLanglands.TorsorMap
import Canon.ClassicalLanglands.TrivialisedTorsor

/-!
# Classes of pairs of torsors with a common part

Two torsors with a common part have a class at a disc with an open part: the first one has a section
on the disc, which trivialises the second one on the open part.  The classes do not change under
inverse images of the torsors.

## Main definitions and results

* `SatakeTheory.MainEquivalence.HasRelativeClass`: the class.
* `SatakeTheory.MainEquivalence.hasRelativeClass_iff_of_mapOver`: inverse images.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.MainEquivalence

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {U W Y Y' Z Z' V V' : Over S}

/-- Let a torsor on a common part map to two torsors `P` and `Q`.  They *have the class* `c` along
maps of a disc with an open part when `P` has a section on the disc whose image in `Q` on the open
part is a trivialisation of class `c`. -/
def HasRelativeClass {P : SchemeTorsor G Y} {M : SchemeTorsor G V} {Q : SchemeTorsor G Z}
    (p : M.tot ⟶ P.tot) (q : M.tot ⟶ Q.tot) (y : W ⟶ Y) (v : U ⟶ V) (z : W ⟶ Z) {i : U ⟶ W}
    (c : TrivialisedTorsor.Class G i) : Prop :=
  ∃ (f : W ⟶ P.tot) (t : U ⟶ M.tot) (a : TrivialisedTorsor G i) (m : MapOver z a.torsor Q),
    f ≫ P.proj = y ∧ t ≫ M.proj = v ∧ t ≫ p = i ≫ f ∧ t ≫ q = a.triv ≫ m.hom ∧ a.toClass = c

/-- **Classes are those of inverse images.** -/
theorem hasRelativeClass_iff_of_mapOver {P : SchemeTorsor G Y} {M : SchemeTorsor G V}
    {Q : SchemeTorsor G Z} {P' : SchemeTorsor G Y'} {M' : SchemeTorsor G V'}
    {Q' : SchemeTorsor G Z'} {p : M.tot ⟶ P.tot} {q : M.tot ⟶ Q.tot} {p' : M'.tot ⟶ P'.tot}
    {q' : M'.tot ⟶ Q'.tot}
    {f : Y' ⟶ Y} {g : V' ⟶ V} {h : Z' ⟶ Z} (a : MapOver f P' P) (b : MapOver g M' M)
    (c : MapOver h Q' Q) (hp : p' ≫ a.hom = b.hom ≫ p) (hq : q' ≫ c.hom = b.hom ≫ q)
    {r : V' ⟶ Y'} {s : V' ⟶ Z'} (hr : p' ≫ P'.proj = M'.proj ≫ r) (hs : q' ≫ Q'.proj = M'.proj ≫ s)
    {y : W ⟶ Y'} {v : U ⟶ V'} {z : W ⟶ Z'} {i : U ⟶ W} (hy : v ≫ r = i ≫ y) (hz : v ≫ s = i ≫ z)
    {d : TrivialisedTorsor.Class G i} :
    HasRelativeClass p q (y ≫ f) (v ≫ g) (z ≫ h) d ↔ HasRelativeClass p' q' y v z d := by
  constructor
  · rintro ⟨w, t, e, m, hw, ht, h₀, h₁, he⟩
    refine ⟨a.isPullback.lift w y hw, b.isPullback.lift t v ht, e, c.lift m z rfl,
      a.isPullback.lift_snd _ _ _, b.isPullback.lift_snd _ _ _, a.isPullback.hom_ext ?_ ?_,
      c.isPullback.hom_ext ?_ ?_, he⟩
    · rw [Category.assoc, Category.assoc, hp, IsPullback.lift_fst, IsPullback.lift_fst_assoc, h₀]
    · rw [Category.assoc, Category.assoc, hr, IsPullback.lift_snd, IsPullback.lift_snd_assoc, hy]
    · rw [Category.assoc, Category.assoc, hq, MapOver.lift_hom_fst, IsPullback.lift_fst_assoc, h₁]
    · rw [Category.assoc, Category.assoc, hs, IsPullback.lift_snd_assoc, hz,
        (c.lift m z rfl).isPullback.w, e.triv_proj_assoc]
  · rintro ⟨w, t, e, m, hw, ht, h₀, h₁, he⟩
    refine ⟨w ≫ a.hom, t ≫ b.hom, e, m.comp c, ?_, ?_, ?_, ?_, he⟩
    · rw [Category.assoc, a.isPullback.w, reassoc_of% hw]
    · rw [Category.assoc, b.isPullback.w, reassoc_of% ht]
    · rw [Category.assoc, ← hp, reassoc_of% h₀]
    · rw [Category.assoc, ← hq, reassoc_of% h₁]
      rfl

end SatakeTheory.MainEquivalence

end
