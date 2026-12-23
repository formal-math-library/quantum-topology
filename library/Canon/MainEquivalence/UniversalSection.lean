import Canon.MainEquivalence.LinePush

/-!
# Universal sections of a line

Let `ℓ` be a line on the product of a curve with an affine scheme `S`. If the first cohomology of
the members of `ℓ` vanishes, their sections are the points of a vector bundle on `S`. On the line
over this bundle there is a universal section, from which every section of a base change of `ℓ` is
obtained in one way.

## Main definitions

* `MainEquivalence.IsUniversalSection`: universal sections.
* `MainEquivalence.IsSectionCoordinates`: linear coordinates of the sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A function on an affine scheme, as a map to the affine line. -/
def lineFunction {A : CommAlgCat.{u} k} (a : A) : (algSpec (.of k)).obj (op A) ⟶ lineMonoid k :=
  algHomEquivSpec (AddMonoidAlgebra.lift k A ℕ (powersHom A a))

/-- The product of a section of a line with a function on the base. -/
def SectionOfLine.smul {v : BunPoint X (lineUnits k)} (a : v.algebra)
    (s : SectionOfLine v.torsor) : SectionOfLine v.torsor where
  toFun := (v.torsor.proj ≫ snd _ _ ≫ lineFunction a) * s.toFun
  act_mul := by
    rw [MonObj.comp_mul, mul_assoc, s.act_mul, MonObj.comp_mul, reassoc_of% v.torsor.act_proj]

/-- A section `s` of a base change of a line `ℓ` is *universal* if every section of a base change of
`ℓ` comes from it in exactly one way. -/
def IsUniversalSection {ℓ v : BunPoint X (lineUnits k)} (m : ℓ ⟶ v) (s : SectionOfLine v.torsor) :
    Prop :=
  ∀ {w : BunPoint X (lineUnits k)} (f : ℓ ⟶ w) (t : SectionOfLine w.torsor),
    ∃! g : v ⟶ w, m ≫ g = f ∧ g.torsor.hom ≫ s.toFun = t.toFun

/-- Coordinates of a universal section `s` that are linear in the section. -/
structure IsSectionCoordinates {ℓ v : BunPoint X (lineUnits k)} (m : ℓ ⟶ v)
    (s : SectionOfLine v.torsor) {n : ℕ} (x : Fin n → v.algebra) : Prop where
  isFreeExtension : BunUnipotent.IsFreeExtension m.map x
  map_smul {w : BunPoint X (lineUnits k)} {f g : v ⟶ w} {t : SectionOfLine w.torsor} {a : w.algebra}
    (hfg : m ≫ f = m ≫ g) (hf : f.torsor.hom ≫ s.toFun = t.toFun)
    (hg : g.torsor.hom ≫ s.toFun = (t.smul a).toFun) (i : Fin n) : g.map (x i) = a * f.map (x i)

end MainEquivalence

end
