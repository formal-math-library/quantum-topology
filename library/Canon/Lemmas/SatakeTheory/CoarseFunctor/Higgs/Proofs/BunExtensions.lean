import Canon.Lemmas.DerivedGeometry.Covectors.Extension
import Canon.Lemmas.DerivedGeometry.Covectors.SmoothLocal
import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bundles
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DeformationValue

/-!
# Covectors of the stack of bundles over a field extend to families

A bundle over an algebraically closed field receives a map from a chart of the stack of bundles with
coordinates. So the covectors at the bundle extend to all families to which it maps.

## Main results

* `SatakeTheory.CoarseFunctor.exists_bunPoint_chart`: the chart.
* `SatakeTheory.CoarseFunctor.exists_extensions_bunPoint`: the extensions.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {F : Type u} [Field F] [IsAlgClosed F] [Algebra k F]

/-- A nonzero smooth algebra over an algebraically closed field has a rational point. -/
theorem exists_retraction {C : CommAlgCat.{u} k} [Nontrivial C] {f : CommAlgCat.of k F ⟶ C}
    (hf : f.hom.toRingHom.Smooth) : ∃ r : C ⟶ .of k F, f ≫ r = 𝟙 _ := by
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k F C := .of_algebraMap_eq fun a => (f.hom.commutes a).symm
  have : Algebra.Smooth F C := hf
  obtain ⟨r⟩ : Nonempty (C →ₐ[F] F) := by
    by_contra h
    exact not_isNilpotent_one (HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := F) (S := C) F
      fun φ => (h ⟨φ⟩).elim)
  exact ⟨CommAlgCat.ofHom (r.restrictScalars k), CommAlgCat.hom_ext (AlgHom.ext r.commutes)⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))}
  [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [CharZero k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (.of k F))}

variable (E) in
/-- A bundle over an algebraically closed field receives a map from a chart with coordinates. -/
theorem exists_bunPoint_chart (hG : HopfAlgebra.IsReductive k (A := H)) :
    ∃ (w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (n : ℕ)
      (_ : CoordinateSystem k w.algebra (Fin n)),
      (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting w ∧
        Nonempty (w ⟶ bunPoint (.of k F) E) := by
  let _ : HasDerivedCategory.{u + 1} X.left.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory.{u + 1} (ModuleCat.{u} (CommRingCat.of k)) :=
    HasDerivedCategory.standard _
  obtain ⟨-, -, hΔ, hd, -⟩ := bunG_isSmooth_algebraicStack_proved X H hG
  obtain ⟨ι, a, hsm, hlift, ha⟩ := exists_smooth_bunCharts hΔ hd
  obtain ⟨c, m, hm, ⟨q, -⟩, i, ⟨f⟩⟩ := ha (bunPoint (.of k F) E) (⊥ : PrimeSpectrum F)
  let Y := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))
  have : Nontrivial (Y.p.obj c) := q.nontrivial
  obtain ⟨r, hr⟩ := exists_retraction (C := Y.p.obj c) (f := Y.p.map m) hm
  obtain ⟨g, -, -⟩ := Y.exists_factor m (𝟙 _) r ((Y.p.map_id _).trans hr.symm)
  have : Algebra.Smooth k (Y.p.obj (a i)) := hsm i
  obtain ⟨w, -, g', n, c, -, -, hw⟩ :=
    exists_coordinates_near (X := Y) (x := bunPoint (.of k F) E) (Field.toIsField F) (f ≫ g)
  exact ⟨w, n, c, hw (hlift i), ⟨g'⟩⟩

/-- **Covectors of the stack of bundles over an algebraically closed field extend**, compatibly, to
all points to which the bundle maps. -/
theorem exists_extensions_bunPoint (hG : HopfAlgebra.IsReductive k (A := H))
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint (.of k F) E)) :
    ∃ ζ : ∀ ⦃y : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj⦄,
        (bunPoint (.of k F) E ⟶ y) → Covector y, ζ (𝟙 _) = ξ ∧
      ∀ ⦃y z⦄ (m : bunPoint (.of k F) E ⟶ y) (n : y ⟶ z), (ζ m).IsExtension n (ζ (m ≫ n)) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  obtain ⟨w, n, c, hw, ⟨g⟩⟩ := exists_bunPoint_chart E hG
  refine Covector.exists_extensions (x := bunPoint (.of k F) E) c hw (fun b => ?_)
    (Field.toIsField F) g ξ
  obtain ⟨v, m, n, hv, -⟩ := BunPoint.exists_coproduct w b
  exact ⟨v, m, n, fun _ f g => hv f g⟩

end SatakeTheory.CoarseFunctor
