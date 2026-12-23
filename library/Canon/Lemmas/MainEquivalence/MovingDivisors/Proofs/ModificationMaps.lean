import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushedImages

/-!
# Maps of modifications

A modification of a bundle at the zeros of a section is an arrow between bundles on the part where
the section has no zeros. The maps of modifications are the maps of bundles that respect the arrows.

## Main results

* `MainEquivalence.modificationArrow_comp`: maps of modifications respect the arrows.
* `MainEquivalence.exists_modificationHom`: maps that respect the arrows.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ} {E : BunPoint X G} {g : E.algebra ⟶ S} {a b : (s.modifications E g).obj}

/-- The map of algebras under the arrow of a modification. -/
theorem map_modificationArrow (a : (s.modifications E g).obj) :
    (modificationArrow a).map = modificationBase a :=
  (Category.id_comp _).symm.trans (modificationArrow a).base_map

/-- Maps of modifications lie over `S`. -/
theorem modificationBase_comp (f : a ⟶ b) :
    modificationBase a ≫ f.fst.fst.map = modificationBase b :=
  (congrArg (· ≫ f.fst.fst.map) (map_modificationArrow a).symm).trans
    ((congrArg PartialBundle.Hom.map (pairArrow_comp f)).trans (map_modificationArrow b))

/-- Maps of modifications respect the arrows. -/
theorem modificationArrow_comp (f : a ⟶ b) : modificationArrow a ≫
    PartialBundle.restrictionMap s.partToCurve f.fst.fst (modificationBase_comp f) =
      modificationArrow b :=
  pairArrow_comp f

/-- **Maps of bundles that respect the arrows** are maps of modifications. -/
theorem exists_modificationHom (l : a.fst.fst ⟶ b.fst.fst)
    (h : modificationBase a ≫ l.map = modificationBase b)
    (h' : modificationArrow a ≫ PartialBundle.restrictionMap s.partToCurve l h =
      modificationArrow b) : ∃ f : a ⟶ b, f.fst.fst = l := by
  obtain ⟨n, rfl⟩ := exists_hom_affineBase (w := a.fst) (w' := b.fst) l h
  obtain ⟨f, rfl⟩ := exists_pairHom (a := a) (a' := b) n h'
  exact ⟨f, rfl⟩

end MainEquivalence

end
