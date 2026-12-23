import Canon.Lemmas.SatakeTheory.VacuumChart.DeepFamily
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusReductions
import Canon.Lemmas.SatakeTheory.VacuumChart.TwistHom

/-!
# The induced torsors of a deep family

Where the parameters of the exponentials vanish, the torsors of a deep family are induced from
torsors of the torus. These are determined by the induced torsors if their line bundles have no maps
that lower the degrees.

## Main results

* `SatakeTheory.CoarseFunctor.DeepFamily.exists_familyAlong_of_hom`
* `SatakeTheory.CoarseFunctor.DeepFamily.base_eq_of_hasNoMaps`
-/

noncomputable section

open TensorProduct CategoryTheory
open HopfAlgebra (PointDerivation adjointCoact BorelTorus IsReductive)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong ChartFamily)

universe u

namespace SatakeTheory.CoarseFunctor.DeepFamily

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [IsAddTorsionFree Λ] {C : TwoChartCurve k} {P : BorelTorus k H Λ} {n : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} (D : DeepFamily C P hd)
  {y : ChartFamily H C}

/-- Where the parameters vanish the family is induced from the family of torsors of the torus. -/
theorem exists_familyAlong_of_hom (f : D.family ⟶ y)
    (hf : ∀ i, f.base.hom (.X i : MvPolynomial (Fin D.rank) D.Base) = 0) :
    ∃ U : TwoChartTorsor (AddMonoidAlgebra k Λ) C y.base,
      Nonempty (FamilyAlong P.torus y.family U) ∧ Nonempty (TwoChartTorsor.Hom (f.base.hom.comp
        (IsScalarTower.toAlgHom k D.Base (MvPolynomial (Fin D.rank) D.Base))) D.torus U) := by
  obtain ⟨q, -⟩ := exists_hom_of_twist (fun p hp ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    exact hf i) f.map
  obtain ⟨U, ⟨u⟩⟩ := D.torus.exists_hom (f.base.hom.comp
    (IsScalarTower.toAlgHom k D.Base (MvPolynomial (Fin D.rank) D.Base)))
  obtain ⟨r, -⟩ := D.reduction.exists_familyAlong_hom (q.comp D.inclusion) u
  exact ⟨U, ⟨r⟩, ⟨u⟩⟩

/-- **The torsors of the torus are determined by the induced torsors**, if their line bundles have
no maps that lower the degrees. -/
theorem base_eq_of_hasNoMaps [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    {f g : D.family ⟶ y} (hf : ∀ i, f.base.hom (.X i : MvPolynomial (Fin D.rank) D.Base) = 0)
    (hg : ∀ i, g.base.hom (.X i : MvPolynomial (Fin D.rank) D.Base) = 0)
    (h : ∀ U V : TwoChartTorsor (AddMonoidAlgebra k Λ) C y.base,
      Nonempty (TwoChartTorsor.Hom (f.base.hom.comp
        (IsScalarTower.toAlgHom k D.Base (MvPolynomial (Fin D.rank) D.Base))) D.torus U) →
      Nonempty (TwoChartTorsor.Hom (g.base.hom.comp
        (IsScalarTower.toAlgHom k D.Base (MvPolynomial (Fin D.rank) D.Base))) D.torus V) →
      ∀ χ ψ, D.degree ψ < D.degree χ → HasNoMaps U V χ ψ) : f.base = g.base := by
  obtain ⟨U, ⟨r⟩, ⟨u⟩⟩ := D.exists_familyAlong_of_hom f hf
  obtain ⟨V, ⟨s⟩, ⟨v⟩⟩ := D.exists_familyAlong_of_hom g hg
  obtain ⟨θ⟩ := nonempty_hom_of_familyAlong hG P (fun α hα ↦ (D.degree_pos α hα).ne') r s
    (h U V ⟨u⟩ ⟨v⟩) (TwoChartTorsor.Hom.id _)
  have e := D.eq_of_nonempty_hom _ _ _ V ⟨θ.comp u⟩ ⟨v⟩
  rw [AlgHom.id_comp] at e
  exact CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext
    (fun x ↦ DFunLike.congr_fun e x) fun i ↦ (hf i).trans (hg i).symm))

end SatakeTheory.CoarseFunctor.DeepFamily
