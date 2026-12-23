import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Exists
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramDet
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.LanglandsSpectral.ICN.BundleEtaleLift
import Canon.Lemmas.LanglandsStatement.Whittaker.BunCharts

/-!
# Charts of the stack of bundles through a family

A family of bundles over an affine scheme comes, étale locally, from one smooth affine chart of the
stack of bundles: the family has, locally on its base, frames of finitely many kinds.

## Main results

* `ClassicalLanglands.BunG.exists_chart_meeting`: a chart that meets all bundles of the family.
* `ClassicalLanglands.exists_smooth_bunChart`: the family comes from it étale locally.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands.Picard (TwoChartCover)

namespace ClassicalLanglands

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **A chart that meets all bundles of a family.** -/
theorem BunG.exists_chart_meeting (hG : HopfAlgebra.IsReductive k (A := H)) {T : Type u}
    [CommRing T] [Algebra k T] (Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of T)).asOver (Spec (.of k)))) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))),
      let z : Bun X ((Spec (.of H)).asOver (Spec (.of k))) :=
        ⟨(Spec (.of R)).asOver (Spec (.of k)), P⟩
      Bun.toBase.IsSchematicAt (@IsAffineHom ⊓ @Smooth) z ∧
        ∀ y : Spec (CommRingCat.of T), ∃ (b : Bun X ((Spec (.of H)).asOver (Spec (.of k))))
          (g : b ⟶ ⟨(Spec (.of T)).asOver (Spec (.of k)), Q⟩) (_ : b ⟶ z),
            y ∈ Set.range g.base.left := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨N, c, σ, hc, hσ, -, htop⟩ := HopfAlgebra.exists_isSelfPairing_det_eq_one k H
  obtain ⟨T₀, M₀, v, hv⟩ := exists_model_hom C
    (⟨(Spec (.of T)).asOver (Spec (.of k)), Q⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k))))
    (R := T) (𝟙 _)
  -- frames of finitely many kinds
  obtain ⟨m₀, hm₀⟩ := T₀.exists_surjective_cech hc
  obtain ⟨S, hS, hfr⟩ := T₀.exists_localFrame (m := m₀ + 1) hc
    (hm₀ _ (le_add_of_nonneg_right zero_le_one))
  obtain ⟨S', hS', hspan⟩ := (Ideal.span_eq_top_iff_finite S).1 hS
  choose a ha using fun g : S' ↦ hfr g (hS' g.2)
  choose F hF using fun g : S' ↦ exists_universalFrames (C := C.toTwoChartCurve) hσ hc hμ htop
    (m₀ + 1) (a g)
  have (i : Σ g : S', (F g).ι) : Algebra.Smooth k ((F i.1).B i.2) :=
    ⟨(F i.1).formallySmooth i.2 hc hμ, (F i.1).finitePresentation i.2⟩
  let M (i : Σ g : S', (F g).ι) : Model ((F i.1).U i.2) := (nonempty_model _).some
  obtain ⟨R, _, _, _, P, hz, hM⟩ := exists_affine_union M fun i t ↦ by
    obtain ⟨c, φ, ψ, h, hψ⟩ := (F i.1).isSchematicAt hc (M i) t
    exact ⟨c, φ, ψ, h, hψ.smooth⟩
  refine ⟨R, _, _, inferInstance, P, hz, fun y ↦ ?_⟩
  -- the bundle over the residue field of a point
  have : y.asIdeal.IsPrime := y.2
  let K := y.asIdeal.ResidueField
  let f : T →ₐ[k] K := IsScalarTower.toAlgHom k T K
  obtain ⟨T', ⟨h⟩⟩ := T₀.exists_hom f
  obtain ⟨M'⟩ := nonempty_model (C := C) T'
  obtain ⟨g, hg, hgy⟩ : ∃ g ∈ S', g ∉ y.asIdeal := by
    by_contra! h
    exact y.2.ne_top (top_unique (hspan ▸ Ideal.span_le.2 h))
  have hu : IsUnit (f g) := isUnit_iff_ne_zero.2 fun h ↦
    hgy (Ideal.algebraMap_residueField_eq_zero.1 h)
  obtain ⟨w, hw⟩ := ha ⟨g, hg⟩ K f T' h hu
  obtain ⟨g', hg', hcov⟩ := (F ⟨g, hg⟩).cover _ T' w
    (h.surjective_cech hc (hm₀ _ (le_of_eq (add_sub_cancel_right m₀ 1).symm))) hw
  obtain ⟨i, hi⟩ : ∃ i, g' i ≠ 0 := by
    by_contra! h
    exact one_ne_zero (Ideal.mem_bot.1 ((hg' ▸ Ideal.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      exact Ideal.mem_bot.2 (h x)) : ⊤ ≤ (⊥ : Ideal K)) (Submodule.mem_top (x := 1))))
  obtain ⟨ψ, h', -⟩ := (hcov i _ (AlgHom.id k _) T' (TwoChartTorsor.Hom.id T')).1
    (isUnit_iff_ne_zero.2 hi)
  obtain ⟨e⟩ := hM ⟨⟨g, hg⟩, i⟩
  refine ⟨M'.obj, M₀.map M' h ≫ v, (M ⟨⟨g, hg⟩, i⟩).map M' h' ≫ e, (⊥ : PrimeSpectrum K), ?_⟩
  have e₁ : (M₀.map M' h ≫ v).base = algHomEquivSpec f := by
    show _ ≫ v.base = _
    rw [hv]
    exact Category.comp_id _
  rw [e₁]
  exact PrimeSpectrum.ext (Ideal.ext fun r ↦ Ideal.algebraMap_residueField_eq_zero)

/-- **A smooth chart of the stack of bundles** from which a given family comes étale locally. -/
theorem exists_smooth_bunChart (hG : HopfAlgebra.IsReductive k (A := H))
    (b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
    ∃ (a c : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (m : b ⟶ c) (_ : a ⟶ c),
      Algebra.Smooth k a.algebra ∧ (bunStack X _).HasInfinitesimalLifting a ∧
        m.map.hom.toRingHom.Etale ∧ m.map.hom.toRingHom.FaithfullyFlat := by
  obtain ⟨R, _, _, hR, P, hz, hP⟩ := BunG.exists_chart_meeting hG (T := b.algebra) b.torsor
  obtain ⟨T', _, _, g, hg, hg', Q', r, hr, ⟨χ⟩⟩ :=
    LanglandsSpectral.exists_etale_map_of_isSchematicAt hz hP
  let a : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k R, P⟩
  let c : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k T', Q'⟩
  obtain ⟨m, hm⟩ := BunPoint.exists_familyMap_eq (A := b) (D := c) r
  have χ' : c.family ⟶ a.family := χ
  obtain ⟨n, -⟩ := BunPoint.exists_familyMap_eq χ'
  have hmg : m.map.hom = g := algHomEquivSpec.injective ((congrArg Bun.Hom.base hm).trans hr)
  refine ⟨a, c, m, n, hR, ?_, hmg ▸ hg, hmg ▸ hg'⟩
  intro (t : BunPoint X _) (t₀ : BunPoint X _) (p : t ⟶ t₀) hs hz' (f : a ⟶ t₀)
  obtain ⟨f', hf⟩ := BunG.exists_lift_of_isSchematicAt hz p.map.hom hs
    ⟨2, (pow_two _).trans (le_bot_iff.1 (Ideal.mul_le.2 fun z hz w hw ↦
      Ideal.mem_bot.2 (hz' z w hz hw)))⟩ (BunPoint.familyMap p) rfl (BunPoint.familyMap f)
  obtain ⟨γ, rfl⟩ := BunPoint.exists_familyMap_eq (A := a) (D := t) f'
  exact ⟨γ, BunPoint.comp_eq_of_familyMap γ p f hf⟩

end ClassicalLanglands
