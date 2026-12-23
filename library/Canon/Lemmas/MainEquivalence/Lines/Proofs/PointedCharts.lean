import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.GroundLocalSystem
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientBound
import Canon.MainEquivalence.LinePush

/-!
# Charts of the stack of lines through a line

Each line on a smooth projective curve over an algebraically closed field is a point of a smooth
chart of the stack of lines.

## Main results

* `DerivedGeometry.ClassicalPrestack.IsLocallyReached.exists_hom`: geometric points and charts.
* `MainEquivalence.exists_smooth_chart_hom`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement DerivedGeometry

/-- **Geometric points lie on charts**: a family of points that reaches a point over an
algebraically closed field locally has a member with a map to it. -/
theorem DerivedGeometry.ClassicalPrestack.IsLocallyReached.exists_hom {k : Type u} [Field k]
    [IsAlgClosed k] {Y : ClassicalPrestack k} {ι : Type*} {a : ι → Y.obj} {v : Y.obj}
    (h : Y.IsLocallyReached RingHom.Smooth a v)
    (hv : Function.Bijective (algebraMap k (Y.p.obj v))) : ∃ i, Nonempty (a i ⟶ v) := by
  let e : k ≃ₐ[k] Y.p.obj v := .ofBijective (Algebra.ofId k _) hv
  have : Nontrivial (Y.p.obj v) := e.symm.toRingEquiv.nontrivial
  obtain ⟨c, m, hm, ⟨s, -⟩, i, ⟨n⟩⟩ := h (Classical.arbitrary _)
  have : Algebra.Smooth k (Y.p.obj v) := .of_equiv e
  have : Algebra.Smooth k (Y.p.obj c) := SatakeTheory.CoarseFunctor.smooth_of_hom (V := Y) m hm
  have : Nontrivial (Y.p.obj c) := PrimeSpectrum.nontrivial s
  obtain ⟨q, hq⟩ := Ideal.exists_maximal (Y.p.obj c)
  obtain ⟨χ, -⟩ := OpenOrbit.exists_ker_eq (k := k) q
  obtain ⟨r, -⟩ := Y.exists_factor m (𝟙 v) (CommAlgCat.ofHom ((e : k →ₐ[k] _).comp χ))
    (CommAlgCat.hom_ext (AlgHom.ext fun x => by
      obtain ⟨x, rfl⟩ := e.surjective x
      rw [Y.p.map_id]
      exact congrArg e ((χ.comp ((Y.p.map m).hom.comp e.toAlgHom)).commutes x).symm))
  exact ⟨i, ⟨n ≫ r⟩⟩

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Each line on the curve lies on a smooth chart** of the stack of lines. -/
theorem MainEquivalence.exists_smooth_chart_hom
    (T : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))) :
    ∃ (ℓ : BunPoint X (lineUnits k)) (_ : Algebra.Smooth k ℓ.algebra),
      (bunStack X (lineUnits k)).HasInfinitesimalLifting ℓ ∧ Nonempty (ℓ ⟶ ⟨.of k k, T⟩) := by
  let _ : HasDerivedCategory.{u + 1} X.left.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory.{u + 1} (ModuleCat.{u} (CommRingCat.of k)) :=
    HasDerivedCategory.standard _
  obtain ⟨-, -, hΔ, hd, -⟩ := bunG_isSmooth_algebraicStack_proved X (AddMonoidAlgebra k ℤ)
    (LanglandsSpectral.isReductive_multiplicative k)
  obtain ⟨I, a, ha, hl, hr⟩ := exists_smooth_bunCharts hΔ hd
  obtain ⟨i, hi⟩ := (hr ⟨.of k k, T⟩).exists_hom Function.bijective_id
  exact ⟨a i, ha i, hl i, hi⟩

end
