import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenClassicalPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.CartesianPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.OpenParameters
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ProductFibres
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts

/-!
# Covectors of crystals that are framed over small open parts of a smooth scheme

Let a crystal on the product of a prestack with a smooth scheme have frames over a crystal on the
prestack, after restriction to the affine open sets of the scheme that have coordinates.  Then all
its covectors are inverse images of covectors of the other crystal.

## Main definitions and results

* `SatakeTheory.Transforms.exists_mem_range_schemeMap`: points lie in such open sets.
* `SatakeTheory.Transforms.HasOpenFrames`: frames over these sets.
* `SatakeTheory.Transforms.HasOpenFrames.exists_pullback`: covectors are pullbacks.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral Opposite
  MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint TensorProduct
open AlgebraicGeometry (Spec Scheme IsOpenImmersion IsSeparated algSpec IsAffineOpen)
open DerivedGeometry.SmoothCrystals (openPoint)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {C : Over (Spec (.of k))} [AlgebraicGeometry.Smooth C.hom]

/-- **Points of a smooth scheme** with values in a field lie in affine open sets with
coordinates. -/
theorem exists_mem_range_schemeMap {x : (schemePoints C).obj}
    (hx : IsField ((schemePoints C).p.obj x)) :
    ∃ (S : CommAlgCat.{u} k) (_ : Algebra.Smooth k S) (d : ℕ) (_ : CoordinateSystem k S (Fin d))
      (i : (algSpec (.of k)).obj (op S) ⟶ C), IsOpenImmersion i.left ∧
        x ∈ Set.range (schemeMap i).obj := by
  obtain ⟨K, x⟩ := x
  change (algSpec (.of k)).obj (op K) ⟶ C at x
  change IsField K at hx
  let := hx.toField
  let z : PrimeSpectrum K := ⊥
  obtain ⟨U, hxU, hU, d, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem C (x.left z)
  let i := openPoint (X := C) hU
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  obtain ⟨g, hg⟩ := exists_hom_of_range_subset i x (by
    rintro _ ⟨z', rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum K) z' z]
    exact hU.range_fromSpec.symm ▸ hxU)
  refine ⟨_, (smooth_iff_algSpec _).2 ?_, d, c, i, hi, ⟨⟨K, (algSpec (.of k)).map g.op⟩, ?_⟩⟩
  · rw [← Over.w i]
    infer_instance
  · exact Sigma.ext rfl (heq_of_eq hg)

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {A : Type u} [CommRing A]
  [Algebra k A] {E B : ClassicalPrestack k} (q : E.toBasedCategory ⥤ᵇ B.toBasedCategory)
  (s : E.toBasedCategory ⥤ᵇ (schemePoints C).toBasedCategory) {N : Crystals B} (ν : A →ₐ[k] End N)
  {V : Crystals E} (α : A →ₐ[k] End V)

omit [AlgebraicGeometry.Smooth C.hom] in
/-- **Frames of a crystal** over all affine open sets with coordinates of a scheme. -/
def HasOpenFrames : Prop :=
  ∀ (S : CommAlgCat.{u} k) [Algebra.Smooth k S] {d : ℕ} (_ : CoordinateSystem k S (Fin d))
    (i : (algSpec (.of k)).obj (op S) ⟶ C) [IsOpenImmersion i.left], ∃ (E' : ClassicalPrestack k)
      (H : E'.toBasedCategory ⥤ᵇ E.toBasedCategory)
      (t : E'.toBasedCategory ⥤ᵇ (affinePoints S).toBasedCategory), IsProduct (H.comp q) t ∧
        H.comp s = t.comp (schemeMap i) ∧
          HasFrames t (H.comp q) ν (mapAction (Crystals.pull H) α)

variable {q s ν α} (hq : IsProduct q s) [IsSeparated C.hom] [IsNoetherianRing A] {x : E.obj}
  [IsDomain (E.p.obj x)] [IsDomain (B.p.obj (q.obj x))] {χ : A →ₐ[k] E.p.obj x}
  (hc : Crystals.HasChartAt (q.obj x)) (hB : B.HasFibreProducts) (hx : IsField (E.p.obj x))

include hq hc hB hx in
/-- **Covectors of crystals with frames over small open sets** are inverse images of covectors of
the other crystal. -/
theorem HasOpenFrames.exists_pullback (h : HasOpenFrames q s ν α) {ζ : Covector x}
    (hζ : Crystals.IsCharacteristic α χ ζ) :
    ∃ η : Covector (q.obj x), η.pullback q = ζ ∧
      Crystals.IsCharacteristic ν ((algebraIso q x).symm.toAlgHom.comp χ) η := by
  have hsx : IsField ((schemePoints C).p.obj (s.obj x)) :=
    MulEquiv.isField hx (algebraIso s x).toMulEquiv
  obtain ⟨S, _, d, a, i, _, hi⟩ := exists_mem_range_schemeMap hsx
  obtain ⟨E', H, t, hq', hH, h⟩ := h S a i
  have hr := (hq.isCartesian hq' rfl hH).range_obj
  obtain ⟨x, rfl⟩ : x ∈ Set.range H.obj := hr ▸ hi
  obtain ⟨b, hb, _, ⟨g⟩⟩ := hc
  have : IsDomain (E'.p.obj x) := MulEquiv.isDomain _ (algebraIso H x).symm.toMulEquiv
  have hC := hasFibreProducts_schemePoints C
  have hS : (affinePoints S).HasFibreProducts :=
    have : IsSeparated ((algSpec (.of k)).obj (op S)).hom :=
      inferInstanceAs (IsSeparated (Spec.map _))
    hasFibreProducts_schemePoints _
  exact h.exists_pullback a hq hq' hH (hasInfinitesimalLifting_of_isOpenImmersion i) hb g
    (hq.hasFibreProducts hB hC) (hq'.hasFibreProducts hB hS) hB hx hζ

end SatakeTheory.Transforms

end
