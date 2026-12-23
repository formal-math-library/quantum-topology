import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CoverCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.FrameCovectors

/-!
# Covectors of framed crystals on products

A crystal on the product of a prestack with a smooth affine scheme may have frames over a crystal on
the prestack, one for each map from the free crystal of the scheme to the unit.  Then its covectors
are inverse images of covectors of the other crystal.

## Main results

* `SatakeTheory.Transforms.IsProduct.exists_pullback_of_frames`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
  MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint TensorProduct

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k]

/-- The universal point of an affine scheme maps in one way to each point. -/
theorem eq_universalHom {S : CommAlgCat.{u} k} {z : (affinePoints S).obj}
    (f : universalPoint S ⟶ z) : f = universalHom z := by
  rw [← universalHom_comp f, show universalHom (universalPoint S) = 𝟙 _ from
    CategoryOfElements.ext _ _ _ (universalHom_universalPoint S), Category.id_comp]

/-- The universal point lifts along thickenings. -/
theorem hasInfinitesimalLifting_universalPoint (S : CommAlgCat.{u} k) :
    (affinePoints S).HasInfinitesimalLifting (universalPoint S) := fun t _ p _ _ f =>
  ⟨universalHom t, (universalHom_comp p).trans (eq_universalHom f).symm⟩

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S : CommAlgCat.{u} k} [Algebra.Smooth k S] {d : ℕ} (a : CoordinateSystem k S (Fin d))
  {X B : ClassicalPrestack k} {t : X.toBasedCategory ⥤ᵇ (affinePoints S).toBasedCategory}
  {q : X.toBasedCategory ⥤ᵇ B.toBasedCategory} (hq : IsProduct q t) {N : Crystals B} {A : Type u}
  [CommRing A] [Algebra k A] {ν : A →ₐ[k] End N} {Ψ : Crystals (affinePoints S) ⥤ Crystals X}
  {V : Crystals X} (ψ : Ψ ≅ Crystals.pull t ⋙ tensorRight V) {α : A →ₐ[k] End (Ψ.obj (𝟙_ _))}

include a ψ hq in
/-- **Covectors of crystals with frames** on a product with a smooth affine scheme. -/
theorem IsProduct.exists_pullback_of_frames
    (h : ∀ ε : freeCrystal S ⟶ 𝟙_ _, ∃ (n : ℕ) (f : Fin n →
        ((Crystals.pull t).obj (freeCrystal S) ⊗ (Crystals.pull q).obj N ⟶ Ψ.obj (𝟙_ _)))
      (y : Fin n → (Ψ.obj (freeCrystal S) ⟶
        (Crystals.pull t).obj (freeCrystal S) ⊗ (Crystals.pull q).obj N)),
      IsFrame t q ν α f ∧ ∑ i, y i ≫ f i = Ψ.map ε) [IsNoetherianRing A] {x : X.obj}
    [IsDomain (X.p.obj x)] [IsDomain (B.p.obj (q.obj x))] {χ : A →ₐ[k] X.p.obj x} {b : B.obj}
    [Algebra.Smooth k (B.p.obj b)] (hb : B.HasInfinitesimalLifting b) (g : b ⟶ q.obj x)
    (hX : X.HasFibreProducts) (hB : B.HasFibreProducts) (hx : IsField (X.p.obj x)) {ξ : Covector x}
    (hξ : Crystals.IsCharacteristic α χ ξ) :
    ∃ η : Covector (q.obj x), η.pullback q = ξ ∧
      Crystals.IsCharacteristic ν ((algebraIso q x).symm.toAlgHom.comp χ) η := by
  have hqx : IsField (B.p.obj (q.obj x)) := MulEquiv.isField hx (algebraIso q x).toMulEquiv
  obtain ⟨b', m, g', n, c, -, hm, -⟩ := exists_coordinates_near hqx g
  have := smooth_of_smooth_map hm
  have hb' := hasInfinitesimalLifting_of_smooth hb m hm
  obtain ⟨w, j, u, φ, -, -, hj, hu, hw, hws, ⟨e⟩⟩ := hq.exists_chart hb'
    (hasInfinitesimalLifting_universalPoint S) c (n := d) (by exact a) g' (universalHom (t.obj x))
  obtain rfl := eq_universalHom u
  exact Transforms.exists_pullback_of_frames a ψ h hu e j hj c φ hX hB hx hw hb' hξ

end SatakeTheory.Transforms

end
