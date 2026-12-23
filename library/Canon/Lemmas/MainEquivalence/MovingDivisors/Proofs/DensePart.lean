import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.DegreeBaseChange
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RegularSections
import Canon.Lemmas.MainEquivalence.Push.PartPoints

/-!
# The part where a section has no zeros is dense

A section of a line on the product of a curve with an affine scheme `S` with finitely many zeros in
each fibre is invertible on a part that is dense over every `S`-algebra: maps to affine schemes and
to torsors are determined there.

## Main results

* `MainEquivalence.SectionOfLine.HasDegree.hom_ext`: maps to affine schemes.
* `MainEquivalence.SectionOfLine.HasDegree.torsor_hom_ext`: maps to torsors under affine groups.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ} {m : ℕ} (hs : s.HasDegree m) {A : CommAlgCat.{u} k} (f : S ⟶ A)
  {Z : Over (Spec (CommRingCat.of k))} (q : Z ⟶ X ⊗ (algSpec (.of k)).obj (op A)) [Flat q.left]

include hs

/-- A flat family is covered by one with a function that is invertible only over the part where the
section has no zeros, and whose zeros have regular equations. -/
theorem SectionOfLine.HasDegree.exists_regular_cover :
    ∃ (N : SchemeTorsor (lineUnits k) Z) (w : N.tot ⟶ lineMonoid k),
      HasRegularEquations ((lineZero k).comap w.left) ∧
        ∀ {T : Over (Spec (CommRingCat.of k))} (y : T ⟶ N.tot) (u : T ⟶ lineUnits k),
          y ≫ w = u ≫ lineUnitsInclusion k → ∃ x, x ≫ s.partMap f = y ≫ N.proj ≫ q := by
  let e := MapOver.ofPullback ℓ (X ◁ (algSpec (.of k)).map f.op)
  let L := ℓ.pullback (X ◁ (algSpec (.of k)).map f.op)
  let s' : SectionOfLine L := s.pullback _
  have : Flat (L.pullbackFst q).left := MorphismProperty.of_isPullback
    ((L.isPullback_pullbackFst q).flip.map (Over.forget _)) ‹Flat q.left›
  refine ⟨L.pullback q, L.pullbackFst q ≫ s'.toFun, ?_, fun {T} y u h => ?_⟩
  · have hs' : s'.HasDegree m := hs.of_mapOver e rfl
    have h := hs'.hasRegularEquations.comap (L.pullbackFst q).left
    rwa [← Scheme.IdealSheafData.comap_comp, ← Over.comp_left] at h
  · obtain ⟨x, hx⟩ := SectionOfLine.exists_partMap_eq e rfl (s' := s')
      ((Category.assoc y _ _).trans h)
    exact ⟨x, by rw [hx, Category.assoc, L.pullbackFst_proj]⟩

variable {q}

/-- **Maps from flat families to affine schemes** are determined on the part where the section has
no zeros. -/
theorem SectionOfLine.HasDegree.hom_ext {W : Over (Spec (CommRingCat.of k))} [IsAffine W.left]
    {a b : Z ⟶ W} (h : ∀ {V : Over (Spec (CommRingCat.of k))} (z : V ⟶ Z) (x : V ⟶ _),
      z ≫ q = x ≫ s.partMap f → z ≫ a = z ≫ b) : a = b := by
  obtain ⟨N, w, hw, hN⟩ := hs.exists_regular_cover f q
  obtain ⟨u, hu⟩ := exists_openInclusion_comp_eq w
  obtain ⟨x, hx⟩ := hN _ u hu
  refine N.cancel_proj (Over.OverMorphism.ext (hw.isFlatlyDense.hom_ext (𝟙 _) ?_))
  have h₁ := h _ x ((Category.assoc _ _ _).trans hx.symm)
  rw [Category.assoc, Category.assoc] at h₁
  exact congrArg CommaMorphism.left h₁

/-- **Maps from flat families to torsors** are determined on the part where the section has no
zeros. -/
theorem SectionOfLine.HasDegree.torsor_hom_ext {G Y : Over (Spec (CommRingCat.of k))} [GrpObj G]
    [IsAffineHom G.hom] {P : SchemeTorsor G Y} {a b : Z ⟶ P.tot} (hab : a ≫ P.proj = b ≫ P.proj)
    (h : ∀ {V : Over (Spec (CommRingCat.of k))} (z : V ⟶ Z) (x : V ⟶ _),
      z ≫ q = x ≫ s.partMap f → z ≫ a = z ≫ b) : a = b := by
  obtain ⟨N, w, hw, hN⟩ := hs.exists_regular_cover f q
  refine N.cancel_proj (hw.torsor_hom_ext ?_ fun {T} y u hy => ?_)
  · rw [Category.assoc, Category.assoc, hab]
  · obtain ⟨x, hx⟩ := hN y u hy
    rw [← Category.assoc, ← Category.assoc]
    exact h _ x ((Category.assoc _ _ _).trans hx.symm)

end MainEquivalence

end
