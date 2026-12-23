import Canon.Lemmas.MainEquivalence.Hecke.DeformedSections
import Canon.Lemmas.MainEquivalence.Uniformisation.NearDiscs

/-!
# Frames of sections on moving discs

A bundle on a curve may have a section on the disc at a moving point.  Where the point is a rational
point `y`, this is a frame of the bundle on the disc at `y`.

## Main results

* `SatakeTheory.MainEquivalence.exists_discFrame`: the frame.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)}
  (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage y)}
  (ht : IsUniformizerAt y t) {H : Type u} [CommRing H] [HopfAlgebra k H]
  {P E : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X} (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  (σ : PointSection P x) {hy : ratPointImage y ∈ V} (hst : X.left.presheaf.germ V _ hy s = t)

include hst

/-- **The frame of a section at a point.** -/
theorem exists_discFrame (n : P ⟶ E) (hn : testHom n.map ≫ x = toUnit _ ≫ y) :
    ∃ r : DiscFrame ht E, r.hom ≫ n.torsor.hom = discOverMap n.map ≫ σ.series hV hs hx := by
  have hE : ⊤ ≤ (toUnit (testScheme E.algebra) ≫ y).left ⁻¹ᵁ V := by
    rw [← hn]
    exact fun _ _ => hx trivial
  let f : (⟨P.algebra, x, hx⟩ : MovingPoint V) ⟶ ⟨E.algebra, toUnit _ ≫ y, hE⟩ := ⟨n.map, hn.symm⟩
  have h₁ : σ.series hV hs hx ≫ P.torsor.proj = movingι hV hs ⟨P.algebra, x, hx⟩ :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (discToCurve_eq σ.isDiscToCurve (isDiscToCurve_pointDiscι x)))
  have h₂ : (discOverMap n.map ≫ σ.series hV hs hx) ≫ P.torsor.proj =
      discMapOver ht E.algebra ≫ X ◁ testHom n.map := by
    rw [Category.assoc, h₁, ← movingι_toUnit hV hs ht hst hE]
    exact movingι_naturality hV hs f
  exact ⟨⟨n.torsor.isPullback.lift _ _ h₂, n.torsor.isPullback.lift_snd _ _ h₂⟩,
    n.torsor.isPullback.lift_fst _ _ h₂⟩

end SatakeTheory.MainEquivalence

end
