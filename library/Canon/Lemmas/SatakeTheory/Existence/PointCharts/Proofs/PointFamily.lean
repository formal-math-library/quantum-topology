import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.LevelWindow
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.WindowFamilies
import Canon.Lemmas.SatakeTheory.PointFibre.OrbitClass
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion

/-!
# The windows of the Grassmannian at a rational point exhaust it

## Main results

* `SatakeTheory.areExhausting_pointWindow`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)
  {ρ : MatrixRealisation k H}

/-- **The windows exhaust the charted points.** -/
theorem areExhausting_pointWindow (hρ : IsSelfDual ρ) (N₀ : ℕ) :
    AreExhausting fun N : {N // N₀ ≤ N} => pointWindow hH P 𝒜 F ht hρ N := fun a hdom hft hfin => by
  let c := chartedClass hH 𝒜 F ht
  obtain ⟨N, hN⟩ := c.exists_level ρ (exists_loopTorsorClass_eq_chartedClass hH 𝒜 F ht a)
  have h : (chartedFibre 𝒜 F x hH).p.map (𝟙 a) = 𝟙 _ := (chartedFibre 𝒜 F x hH).p.map_id a
  exact ⟨⟨max N N₀, le_max_right N N₀⟩, ⟨a, hN _ (le_max_left N N₀)⟩, 𝟙 a, hdom, hft,
    hasFiniteRationalFibres_of_obj (restrictPointsι _ (c.level ρ (max N N₀)) c.level_of_hom) hfin,
    rfl, h ▸ Function.injective_id⟩

end SatakeTheory

end
