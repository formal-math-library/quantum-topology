import Canon.Lemmas.MainEquivalence.DeepBundles.LeviPoints
import Canon.Lemmas.MainEquivalence.PrincipalSteps.AttractorCoefficients
import Canon.Lemmas.MainEquivalence.PrincipalSteps.ReducedCohomology
import Canon.Lemmas.MainEquivalence.Reduction.TriangularBounds

/-!
# Degrees of bundles for a parabolic subgroup

A representation of a parabolic subgroup `P` is triangular, and its diagonal blocks come from the
Levi subgroup `M`. So the first cohomology of a bundle under `P` is at most that of its bundle under
`M`, and the bundle that it induces has all bounds on the degrees that its bundle under `M` has.

## Main results

* `SatakeTheory.Parabolic.cohomologyLE_of_levi`: the first cohomology.
* `MainEquivalence.cohomologyLE_of_leviBundle`: bundles on a curve.
* `HopfAlgebra.CellDatum.HasDegreesLE.of_leviBundle`: degrees.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra
open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open SatakeTheory.Parabolic MainEquivalence

/-- **The first cohomology of a bundle of an attractor** is at most that of its bundle of the fixed
subgroup. -/
theorem SatakeTheory.Parabolic.cohomologyLE_of_levi {k H X : Type u} [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup X]
    {T : CharacterAction k H X} {l : X →+ ℤ} {n : ℕ} {x : Fin n → X} {a : Fin n → Fin n → H}
    (ha : ∀ i j, a i j ∈ T.grading (x i - x j))
    (hc : FDComod.IsComatrix (k := k) fun i j ↦ Ideal.Quotient.mk (attractorIdeal T l) (a i j))
    {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
    {V : TwoChartTorsor (H ⧸ fixedIdeal T l) C R} {E : TwoChartTorsor (H ⧸ attractorIdeal T l) C R}
    (v : FamilyAlong (leviHom T l) V E) {m : ℤ} {q : ℕ}
    (h : V.CohomologyLE (fun i j ↦ Ideal.Quotient.mk (fixedIdeal T l) (a i j)) m q) :
    E.CohomologyLE (fun i j ↦ Ideal.Quotient.mk (attractorIdeal T l) (a i j)) m q := by
  obtain ⟨deg, hd⟩ := isTriangular_attractor ha hc
  have hc' := isComatrix_comp (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l)) hc
  obtain ⟨I, hI⟩ := E.exists_ideal_cohomologyLE hc m q
  suffices hI' : I = ⊤ from (hI (.id E)).2 (by
    rw [hI']
    exact Ideal.map_top _)
  by_contra hI'
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hI'
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  obtain ⟨E', ⟨e⟩⟩ := E.exists_hom (Ideal.Quotient.mkₐ k M)
  obtain ⟨V', ⟨w⟩⟩ := V.exists_hom (Ideal.Quotient.mkₐ k M)
  obtain ⟨v', -⟩ := v.exists_familyAlong_hom w e
  obtain ⟨σ₀, -⟩ := exists_homAlong_comp_eq_id T v'.hom₀
  obtain ⟨σ₁, -⟩ := exists_homAlong_comp_eq_id T v'.hom₁
  obtain ⟨σ, -⟩ := exists_homAlong_comp_eq_id T v'.hom
  have h₁ := (hI e).1 (hd.cohomologyLE_of_field σ₀ σ₁ σ
    ((v'.cohomologyLE_iff hc').2 (h.of_hom hc' _ w)))
  have h₂ : I.map (Ideal.Quotient.mkₐ k M) ≤ ⊥ := Ideal.map_le_iff_le_comap.2 fun r hr ↦
    (Ideal.Quotient.eq_zero_iff_mem.2 (hle hr) : Ideal.Quotient.mk M r = 0)
  exact one_ne_zero (h₂ ((Ideal.eq_top_iff_one _).1 h₁))

variable {k H Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [AddCommGroup Y] {l : Y →+ ℤ}
  [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **The first cohomology of a bundle for a parabolic subgroup** is at most that of the bundle
induced from its Levi bundle. -/
theorem MainEquivalence.cohomologyLE_of_leviBundle {T : CharacterAction k H Y} {n : ℕ}
    {x : Fin n → Y} {c : Fin n → Fin n → H} (hcx : ∀ i j, c i j ∈ T.grading (x i - x j))
    (hc : FDComod.IsComatrix (k := k) c) {E : BunPoint X (parabolicGroup T l)} {m : ℤ} {q : ℕ}
    (h : (restriction C (leviBundle ((inducedFunctor X (parabolicToLevi T l)).obj
      E))).family.CohomologyLE c m q) :
    (restriction C ((inducedFunctor X (parabolicInclusion T l)).obj E)).family.CohomologyLE c m
      q := by
  let Q := (inducedFunctor X (parabolicToLevi T l)).obj E
  let E₀ := (inducedFunctor X (leviToParabolic T l)).obj Q
  have hcP := isComatrix_comp (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l)) hc
  obtain ⟨r₁⟩ : Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l))
      (restriction C (leviBundle Q)).family (restriction C E₀).family) :=
    nonempty_familyAlong_inducedFunctor (restriction C E₀) _
  obtain ⟨r₂⟩ : Nonempty (FamilyAlong (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l))
      (restriction C E₀).family (restriction C Q).family) :=
    nonempty_familyAlong_inducedFunctor (restriction C Q) _
  obtain ⟨r₃⟩ : Nonempty (FamilyAlong (leviHom T l) (restriction C Q).family
      (restriction C E).family) :=
    nonempty_familyAlong_inducedFunctor (restriction C E) _
  obtain ⟨r₄⟩ : Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l))
      (restriction C ((inducedFunctor X (parabolicInclusion T l)).obj E)).family
      (restriction C E).family) :=
    nonempty_familyAlong_inducedFunctor (restriction C E) _
  exact (r₄.cohomologyLE_iff hc).1 (cohomologyLE_of_levi hcx hcP r₃
    ((r₂.cohomologyLE_iff hcP).2 ((r₁.cohomologyLE_iff hc).2 h)))

/-- **The degrees of a bundle for a parabolic subgroup** are bounded by those of its Levi bundle. -/
theorem HopfAlgebra.CellDatum.HasDegreesLE.of_leviBundle {ι Y' : Type*} [AddCommGroup Y']
    {D : CellDatum k H ι Y Y'} {b : D.P.Base} {n : b.support → ℕ}
    {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {r : ℕ} {κ : Fin r → H} {χ : Fin r → Y}
    (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
    (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1) {δ g : ℕ} {θ : b.support → ℤ}
    {d : Fin r → ℤ} {E : BunPoint X (parabolicGroup (innerAction D.torus) l)}
    (h : D.HasDegreesLE V κ δ g θ d (restriction C (leviBundle ((inducedFunctor X
      (parabolicToLevi (innerAction D.torus) l)).obj E))).family) :
    D.HasDegreesLE V κ δ g θ d (restriction C ((inducedFunctor X
      (parabolicInclusion (innerAction D.torus) l)).obj E)).family where
  weight_le i := cohomologyLE_of_leviBundle (V i).mem_grading (V i).isComatrix (h.weight_le i)
  character_le a := cohomologyLE_of_leviBundle (comatrix_mem_grading (hκ a) fun i j ↦ by
    rw [if_pos (Subsingleton.elim i j)]
    exact hκχ a) (hκ a) (h.character_le a)
  le_character a := cohomologyLE_of_leviBundle (comatrix_mem_grading (χ := fun _ ↦ -χ a)
    (hκ a).transpose_antipode fun i j ↦ by
      rw [if_pos (Subsingleton.elim i j), map_antipode, hκχ, AddMonoidAlgebra.antipode_single,
        HopfAlgebra.antipode_one]) (hκ a).transpose_antipode (h.le_character a)

end
