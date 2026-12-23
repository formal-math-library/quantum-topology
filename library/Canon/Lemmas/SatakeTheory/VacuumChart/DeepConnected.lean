import Canon.Lemmas.LanglandsStatement.Whittaker.ConnectedCharts
import Canon.Lemmas.SatakeTheory.VacuumChart.UnramifiedFamily
import Canon.Lemmas.SatakeTheory.VacuumChart.UnramifiedWeights

/-!
# Deep families are connected along the induced torsors

A torsor of a deep family that is isomorphic to an induced torsor is an induced torsor, from the
same torsor of the torus, and the isomorphism is joined to the identity.

## Main result

* `SatakeTheory.CoarseFunctor.DeepFamily.isConnectedAlong`
-/

noncomputable section

open TensorProduct CategoryTheory
open HopfAlgebra (PointDerivation adjointCoact antipode BorelTorus IsReductive)
open ClassicalLanglands.BunG DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong chartFamilies ChartFamily)

universe u

namespace SatakeTheory.CoarseFunctor.DeepFamily

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [IsAddTorsionFree Λ] (hG : IsReductive k H) {C : TwoChartCurve k}
  {P : BorelTorus k H Λ} {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d : Fin n → Fin n → H} {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
  (D : DeepFamily C P hd)

include hG in
/-- A torsor of the family that is isomorphic to an induced torsor is joined to it. -/
theorem exists_path {T₀ : TwoChartTorsor H C k}
    (f g : D.family ⟶ (⟨.of k k, T₀⟩ : ChartFamily H C))
    (hg : ∀ i, g.base.hom (.X i : MvPolynomial (Fin D.rank) D.Base) = 0) :
    ∃ (t : ChartFamily H C) (i a : (⟨.of k k, T₀⟩ : ChartFamily H C) ⟶ t)
      (ρ₀ ρ₁ : t ⟶ ⟨.of k k, T₀⟩), IsDomain t.base ∧ i ≫ ρ₀ = 𝟙 _ ∧ i ≫ ρ₁ = 𝟙 _ ∧
        a ≫ ρ₀ = 𝟙 _ ∧ g ≫ a ≫ ρ₁ = f := by
  have hdeg (i) : D.degree (D.weight i) < 0 := by
    simpa using D.degree_pos _ (D.neg_weight_mem i)
  obtain ⟨⟨N, cm, σ, hcm, hσ, -, htop⟩, -, ⟨μ, hμ⟩, hH⟩ := hG.exists_representation
  obtain ⟨s, hs, -⟩ := exists_scaling_twist D.reduction hd hσ hcm hμ htop D.weight_ne_zero D.row_mem
    D.inclusion D.field_map
  obtain ⟨c, -⟩ := D.coordinates.exists_mvPolynomial D.rank
  have hf₀ := IsUnramifiedAt.of_coordinates (X := chartFamilies H C) (w := D.family)
    (w' := D.family) (y := ⟨.of k k, T₀⟩) c c D.hasInfinitesimalLifting (Field.toIsField k)
      (D.isUnramifiedAt hG g hg) f
  have hf (i) : f.base.hom (.X i : MvPolynomial (Fin D.rank) D.Base) = 0 :=
    (s D.degree).eq_zero_of_isUnramifiedAt hf₀ (hdeg i).ne (hs D.degree i)
  have e := D.base_eq_of_hasNoMaps hG hf hg fun U V hU hV ↦ D.hasNoMaps k _ _ U V hU hV
  obtain ⟨⟨_, θ⟩, rfl, hθ⟩ := (chartFamilies H C).exists_factor g f (𝟙 _)
    (e.trans (Category.comp_id _).symm)
  obtain ⟨U, ⟨r⟩, hU⟩ := D.exists_familyAlong_of_hom g hg
  obtain ⟨t, i, a, ρ₀, ρ₁, ht, -, -, h₀, h₁, h₂, h₃⟩ := exists_automorphism_path hG P
    (fun α hα ↦ (D.degree_pos α hα).ne') r (D.hasNoMaps k _ _ U U hU hU) θ
  exact ⟨t, i, a, ρ₀, ρ₁, ht, h₀, h₁, h₂, (congrArg (g ≫ ·) h₃).trans hθ⟩

include hG in
/-- A torsor of the family that is isomorphic to an induced torsor is joined to it, over any algebra
that is the base field. -/
theorem exists_path_of_bijective {y : ChartFamily H C}
    (hy : Function.Bijective (algebraMap k y.base)) (f g : D.family ⟶ y)
    (hg : ∀ i, g.base.hom (.X i : MvPolynomial (Fin D.rank) D.Base) = 0) :
    ∃ (t : ChartFamily H C) (f' g' : D.family ⟶ t) (r₁ r₀ : t ⟶ y), IsDomain t.base ∧
      (∀ i, g'.base.hom (.X i : MvPolynomial (Fin D.rank) D.Base) = 0) ∧ f' ≫ r₁ = f ∧
        g' ≫ r₁ = g ∧ f' ≫ r₀ = g' ≫ r₀ := by
  let e : y.base ≃ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k y.base) hy).symm
  obtain ⟨T₀, ⟨h⟩⟩ := y.family.exists_hom (e : y.base →ₐ[k] k)
  let ε : y ⟶ (⟨.of k k, T₀⟩ : ChartFamily H C) := ⟨(CommAlgCat.isoMk e).hom, h⟩
  have : IsIso ε.base := (CommAlgCat.isoMk e).isIso_hom
  have := ChartFamily.isIso_of_isIso_base ε
  obtain ⟨t, i, a, ρ₀, ρ₁, ht, h₀, h₁, h₂, h₃⟩ := D.exists_path hG (f ≫ ε) (g ≫ ε) fun i ↦
    (congrArg e (hg i)).trans (map_zero e)
  refine ⟨t, g ≫ ε ≫ a, g ≫ ε ≫ i, ρ₁ ≫ inv ε, ρ₀ ≫ inv ε, ht,
    fun j ↦ (congrArg (ε ≫ i).base.hom (hg j)).trans (map_zero (ε ≫ i).base.hom), ?_, ?_, ?_⟩
  · rw [← cancel_mono ε, ← h₃]
    simp
  · simp [reassoc_of% h₁]
  · simp [reassoc_of% h₀, reassoc_of% h₂]

include hG in
/-- **The torsors of the family that are isomorphic to an induced torsor** are connected to it. -/
theorem isConnectedAlong : IsConnectedAlong (X := chartFamilies H C) D.family
    (Ideal.span (Set.range (.X : _ → MvPolynomial (Fin D.rank) D.Base))) := fun _ hy f g hg ↦ by
  obtain ⟨t, f', g', r₁, r₀, ht, h, h'⟩ := D.exists_path_of_bijective hG hy f g fun i ↦
    hg (Ideal.subset_span ⟨i, rfl⟩)
  exact ⟨t, f', g', r₁, r₀, ht, Ideal.span_le.2 (Set.range_subset_iff.2 h), h'⟩

end SatakeTheory.CoarseFunctor.DeepFamily
