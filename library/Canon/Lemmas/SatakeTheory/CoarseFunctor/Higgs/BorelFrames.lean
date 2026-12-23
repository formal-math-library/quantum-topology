import Canon.Lemmas.ClassicalLanglands.BunBorel.InducedExists
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartPresentation
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CoordinateCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ChartFrames
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.GluedReductions

/-!
# Frames of bundles with a reduction to a Borel subgroup, on two charts

A bundle of a Borel subgroup on a curve has frames on two charts: its torus bundle has, and sections
of the torus bundle lift over affine schemes.  So a bundle with a reduction to a Borel subgroup has
a transition in this subgroup.

## Main results

* `SatakeTheory.CoarseFunctor.exists_larger_reduction`: reductions to larger subgroups.
* `SatakeTheory.CoarseFunctor.exists_chartFrames_along`: transitions in a subgroup.
* `SatakeTheory.CoarseFunctor.exists_borelFrames`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement
open BunUnipotent
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (TorsorMapAlong)

namespace SatakeTheory.CoarseFunctor

section Reductions

variable {k H H₁ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁] [HopfAlgebra k H₁]
  {π : H →ₐc[k] H₁}

variable (π) in
/-- **A reduction to a subgroup gives a reduction to every larger subgroup.** -/
theorem exists_larger_reduction {H₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂]
    [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k H₁] (σ : H₁ →ₐc[k] H₂)
    {π₂ : H →ₐc[k] H₂} (hπ : ∀ a, π₂ a = σ (π a)) {Y : Over (Spec (CommRingCat.of k))}
    {Z : SchemeTorsor (hopfGroup k H₂) Y} {E : SchemeTorsor (hopfGroup k H) Y}
    (z : TorsorMapAlong π₂ Z E) : ∃ (Z₁ : SchemeTorsor (hopfGroup k H₁) Y)
      (t : TorsorMapAlong σ Z Z₁) (z₁ : TorsorMapAlong π Z₁ E), z.hom = t.hom ≫ z₁.hom := by
  obtain ⟨Z₁, ⟨t⟩⟩ := DiscCover.exists_induced σ Z
  obtain ⟨E₁, ⟨u⟩⟩ := DiscCover.exists_induced π Z₁
  have hσ : algHomEquivSpec (σ : H₁ →ₐ[k] H₂) ≫ algHomEquivSpec (π : H →ₐ[k] H₁) =
      algHomEquivSpec (π₂ : H →ₐ[k] H₂) := (algHomEquivSpec_comp _ _).symm.trans
    (congrArg algHomEquivSpec (AlgHom.ext fun a ↦ (hπ a).symm))
  let w : TorsorMapAlong π₂ Z E₁ := ⟨t.hom ≫ u.hom, by
    rw [Category.assoc, u.hom_proj, t.hom_proj], by
    rw [← Category.assoc, t.act_hom, Category.assoc, u.act_hom, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc, Category.assoc, Category.assoc, hσ]⟩
  obtain ⟨n, hn⟩ := exists_mapOver_along w z (MapOver.idMap Z rfl)
  refine ⟨Z₁, t, ⟨u.hom ≫ n.hom, ?_, ?_⟩, ?_⟩
  · rw [Category.assoc, n.isPullback.w, ← Category.assoc, u.hom_proj, Category.comp_id]
  · rw [← Category.assoc, u.act_hom, Category.assoc, n.act_hom, comp_lift_assoc, lift_fst_assoc,
      lift_snd, Category.assoc]
  · exact ((Category.id_comp _).symm.trans hn.symm).trans (Category.assoc _ _ _)

/-- **Frames of a reduction on two charts** give frames with a transition in the subgroup. -/
theorem exists_chartFrames_along {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {D : TwoChartCover X.hom} {R : CommAlgCat.{u} k}
    {Z : SchemeTorsor (hopfGroup k H₁) (X ⊗ testScheme R)}
    {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)} (z : TorsorMapAlong π Z E)
    {ρ₀ : (chartCover D R).off ⟶ Z.tot} {ρ₁ : (chartCover D R).disc ⟶ Z.tot}
    (h₀ : ρ₀ ≫ Z.proj = (chartCover D R).offι) (h₁ : ρ₁ ≫ Z.proj = (chartCover D R).discι) :
    ∃ (b : H₁ →ₐ[k] overlapAlg D R)
      (s : ChartFrames D E (Points.ofAlgHom k H (b.comp (π : H →ₐ[k] H₁)))),
      s.frame₁ = ρ₁ ≫ z.hom := by
  obtain ⟨c, hc, -⟩ := Z.existsUnique_translation ((chartCover D R).toOff ≫ ρ₀)
    ((chartCover D R).toDisc ≫ ρ₁) (by
      rw [Category.assoc, h₀, Category.assoc, h₁, (chartCover D R).isPullback.w])
  obtain ⟨b, rfl⟩ := algHomEquivSpec.surjective c
  refine ⟨b, ⟨ρ₀ ≫ z.hom, ρ₁ ≫ z.hom, ?_, ?_, ?_⟩, rfl⟩
  · rw [Category.assoc, z.hom_proj, h₀]
  · rw [Category.assoc, z.hom_proj, h₁]
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z.hom) hc.symm).trans
      ((act_lift_along z _ _).trans ?_))
    rw [Category.assoc]
    exact congrArg (lift _ · ≫ E.act) (algHomEquivSpec_comp _ _).symm

end Reductions

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **A bundle of a Borel subgroup has frames on two charts**, over the constants. -/
theorem exists_borelFrames (hG : IsReductive k H) (P : BorelTorus k H Λ) {R : CommAlgCat.{u} k}
    (hR : Function.Bijective (algebraMap k R))
    (Z : SchemeTorsor P.borelGroup (X ⊗ testScheme R)) :
    ∃ (D : TwoChartCover X.hom) (ρ₀ : (chartCover D R).off ⟶ Z.tot)
      (ρ₁ : (chartCover D R).disc ⟶ Z.tot), ρ₀ ≫ Z.proj = (chartCover D R).offι ∧
        ρ₁ ≫ Z.proj = (chartCover D R).discι := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  -- the curve with parameters is the curve
  have : IsIso (fst X (testScheme R)) := by
    have h₁ : IsIso (CommRingCat.ofHom (algebraMap k R)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 hR
    have h₂ : IsIso (toUnit (testScheme R)) := by
      have h : (toUnit (testScheme R)).left = Spec.map (CommRingCat.ofHom (algebraMap k R)) :=
        (Category.comp_id _).symm.trans (Over.w (toUnit (testScheme R)))
      have : IsIso ((Over.forget _).map (toUnit (testScheme R))) := by
        rw [Over.forget_map, h]
        exact inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap k R))))
      exact isIso_of_reflects_iso _ (Over.forget _)
    have h₃ : X ◁ toUnit (testScheme R) ≫ (ρ_ X).hom = fst X (testScheme R) := by
      rw [rightUnitor_hom, whiskerLeft_fst]
    rw [← h₃]
    infer_instance
  -- the torus bundle
  obtain ⟨⟨b, T, t, ht, -, -, -⟩, rfl⟩ := exists_bunInduced_bundle_eq hinj hr ⟨_, Z⟩
  obtain ⟨ht₁, ht₂⟩ := (inducesTorusTorsor_iff hinj hr).1 ht
  let q := inv (fst X (testScheme R))
  let F := T.pullback q
  let j : MapOver (fst X (testScheme R)) T F :=
    (MapOver.ofPullback T q).lift (MapOver.idMap T rfl) _ (by simp [q])
  have hj : InducesTorusTorsor (fst X (testScheme R)) Z F (t ≫ j.hom) :=
    (inducesTorusTorsor_iff hinj hr).2 ⟨by
      rw [Category.assoc, j.isPullback.w, ← Category.assoc, ht₁, Category.comp_id], by
      rw [← Category.assoc, ht₂, Category.assoc, j.act_hom, comp_lift_assoc, lift_fst_assoc,
        lift_snd, Category.assoc]⟩
  obtain ⟨D, c, h₀, h₁⟩ := exists_coordinateTwoCharts F
  obtain ⟨ρ₀, hρ₀, -⟩ := exists_radical_lift hA hinj hr hj (c.frame R).incl₀ (c.frame R).sect₀
    (c.frame R).sect₀_proj
  obtain ⟨ρ₁, hρ₁, -⟩ := exists_radical_lift hA hinj hr hj (c.frame R).incl₁ (c.frame R).sect₁
    (c.frame R).sect₁_proj
  exact ⟨D, ρ₀, ρ₁, hρ₀.trans (congrArg (chartIncl · R) h₀),
    hρ₁.trans (congrArg (chartIncl · R) h₁)⟩

end SatakeTheory.CoarseFunctor

end
