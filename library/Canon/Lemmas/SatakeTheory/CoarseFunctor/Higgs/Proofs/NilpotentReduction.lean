import Canon.ClassicalLanglands.BunBorel
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TwoChartTorsor
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Uniqueness
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.OffPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Expansion
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.HiggsField
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.NilpotentFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.NilpotentResidues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.OpenParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointFormRules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.BunExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Reductions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.SectionCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.SectionReduction
import Canon.Lemmas.SatakeTheory.Parabolic.Triangular

/-!
# Covectors with nilpotent residues vanish on a reduction

Let the residues of a covector of the stack of bundles be nilpotent at the points of the curve.  Its
Higgs field is nilpotent, so over an open part of the curve it is orthogonal to a conjugate of a
Borel subalgebra.  This gives a reduction of the bundle, and the covector vanishes on its
deformations.

## Main results

* `SatakeTheory.CoarseFunctor.HasNilpotentResidues.exists_borelReduction`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open ClassicalLanglands.CurveBridge DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsSpectral (TorsorMapAlong)
open scoped PowerSeries LaurentSeries TensorProduct

attribute [local instance] CategoryTheory.Hom.monoid

/-- Tangent vectors of a subgroup. -/
theorem HopfAlgebra.tangentAlgHom_comp {k H H' R : Type*} [CommRing k] [CommRing H]
    [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] [CommRing R] [Algebra k R] {π : H →ₐc[k] H'}
    {u : tangentSpace k H R} {u' : tangentSpace k H' R} (h : ∀ a, u.1 a = u'.1 (π a)) :
    (tangentAlgHom u').comp (π : H →ₐ[k] H') = tangentAlgHom u :=
  AlgHom.ext fun c ↦ TrivSqZeroExt.ext (by simp) (by simp [h])

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [CharZero k]
  [Algebra.FinitePresentation k H] {F : Type u} [Field F] [Algebra k F]
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (.of k F))}
  {η : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint (.of k F) E)}

/-- **A covector with nilpotent residues vanishes on the deformations of a reduction** of the bundle
to a Borel subgroup.  Every loop is a product of an arc and a loop of this subgroup. -/
theorem HasNilpotentResidues.exists_borelReduction [IsAlgClosed F] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hη : HasNilpotentResidues η) (hG : IsReductive k H)
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) :
    ∃ (Z : SchemeTorsor P.borelGroup (X ⊗ testScheme (.of k F)))
      (z : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) Z E),
      (∀ g : puncturedDiscOver k F ⟶ (Spec (.of H)).asOver (Spec (.of k)),
        ∃ (b : puncturedDiscOver k F ⟶ P.borelGroup)
          (a : discOver k F ⟶ (Spec (.of H)).asOver (Spec (.of k))),
          g * (b ≫ algHomEquivSpec (Bialgebra.Quotient.mkBialgHom (R := k) P.borel :
            H →ₐ[k] H ⧸ P.borel)) = puncturedDiscInclusion k F ≫ a) ∧
      ∀ {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (dual (.of k F)))}
        {W : SchemeTorsor P.borelGroup (X ⊗ testScheme (dual (.of k F)))}
        (w : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) W N)
        (m : MapOver (X ◁ testHom (dualπ (.of k F))) Z W)
        (n : MapOver (X ◁ testHom (dualπ (.of k F))) E N),
        z.hom ≫ n.hom = m.hom ≫ w.hom → deformationValue η n = 0 := by
  obtain ⟨ι, _, D, b, F', hD, -, hsurj, _, hev, -, hb, -⟩ := P.exists_cellDatum hG
  obtain ⟨n, -, M, hM⟩ := exists_weightRep D.torus
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  let π : H →ₐc[k] H ⧸ P.borel := Bialgebra.Quotient.mkBialgHom (R := k) P.borel
  have hπM {R : Type u} [CommRing R] [Algebra k R] (g : H →ₐ[k] R) :
      (∃ p : H ⧸ P.borel →ₐ[k] R, p.comp (π : H →ₐ[k] H ⧸ P.borel) = g) ↔
        ∀ i j, M.exps r i < M.exps r j → g (M.c i j) = 0 := by
    refine Iff.trans ⟨?_, fun h ↦ ⟨Ideal.Quotient.liftₐ _ g h, AlgHom.ext fun a ↦ rfl⟩⟩
      (P.forall_borel_iff F' hb hD hev M hr g)
    rintro ⟨p, rfl⟩ a ha
    exact (congrArg p (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans (map_zero p)
  have hπT {R : Type u} [CommRing R] [Algebra k R] {u : tangentSpace k H R}
      {u' : tangentSpace k (H ⧸ P.borel) R} (hu : ∀ a, u.1 a = u'.1 (π a)) (i j : Fin n)
      (hij : M.exps r i < M.exps r j) :
      M.tangentMat u i j = 0 :=
    (snd_tangentAlgHom u (M.c i j)).symm.trans (congrArg TrivSqZeroExt.snd
      ((hπM (tangentAlgHom u)).1 ⟨_, tangentAlgHom_comp hu⟩ i j hij))
  obtain ⟨ζ, hζ1, hζ⟩ := exists_extensions_bunPoint hG η
  obtain ⟨V, hV, s, hs, B, _, f, x, hx, hopen, t, ht, hdense⟩ := exists_sectionChart E hG
  obtain ⟨v, hv⟩ := exists_higgsField (D := D) hV hs f hG hM hx ζ hζ ht
  simp only [hζ1] at hv
  have hy (y : B ⟶ .of k F) : ⊤ ≤ (testHom y ≫ x).left ⁻¹ᵁ V := fun p _ ↦ hx (Set.mem_univ _)
  have hσ {y : B ⟶ .of k F} (hfy : f ≫ y = 𝟙 _) {τ : B ⟶ CommAlgCat.of k F⟦X⟧}
      (hτ : IsDiscExpansion hV hs f y (hy y) τ) :
      (testHom τ ≫ t) ≫ E.proj = (pointCover (hy y) hV hs).discι := by
    rw [Category.assoc, ht]
    refine hτ.trans ?_
    rw [hfy, PuncturedDiscData.testHom_id, MonoidalCategory.whiskerLeft_id]
    exact Category.comp_id _
  have hnil : IsNilpotent (M.tangentMat v) := M.isNilpotent_tangentMat_of_dense fun b hb ↦ by
    obtain ⟨x₀, y, hfy, hyx, hyb, -⟩ := hdense b hb ∅ Set.finite_empty
    obtain ⟨τ, hτ⟩ := exists_isDiscExpansion hV hs f y (hy y)
    refine ⟨y.hom, hyb, ?_⟩
    have hx₀ : ⊤ ≤ (testHom (CommAlgCat.ofHom (Algebra.ofId k F)) ≫ x₀).left ⁻¹ᵁ V := hyx ▸ hy y
    have hσ₀ : (testHom τ ≫ t) ≫ E.proj = (pointCover hx₀ hV hs).discι :=
      (hσ hfy hτ).trans (pointCover_discι_congr hV hs hyx _ _)
    obtain ⟨a, ha, hav⟩ := hη hV hs x₀ hx₀ hσ₀
    refine (hG.isNilpotentCoadjoint_iff hM (LinearMap.ext fun d ↦ ?_)).1 ha
    rw [hav d, ← pointForm_congr hV hs hyx (hy y) hx₀ (hσ hfy hτ) hσ₀,
      hv y hfy (hy y) τ hτ _ (hσ hfy hτ) rfl, M.coeff_trace_mul_pole _ (y := constantAlgHom k F)
        fun _ ↦ rfl, tangentBaseChange_comp]
    exact congrArg (fun y ↦ traceDual M (tangentBaseChange y v) d)
      (AlgHom.ext fun b ↦ hτ.constantCoeff b)
  -- a conjugate of the section over an open set
  obtain ⟨a, ha, g, hg⟩ := M.exists_away_forall_trace_eq_zero b hr hnil
  let L : CommAlgCat.{u} k := .of k (Localization.Away a)
  let j : B ⟶ L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Localization.Away a))
  let i : testScheme L ⟶ X ⊗ testScheme (.of k F) := testHom j ≫ lift x (testHom f)
  have hi : IsOpenImmersion i.left := by
    have := isOpenImmersion_localization a
    rw [Over.comp_left]
    infer_instance
  let tL : testScheme L ⟶ E.tot := lift (testHom j ≫ t) (groupPoint (A := L) g) ≫ E.act
  have htL : tL ≫ E.proj = i := by
    rw [Category.assoc, lift_act_proj, Category.assoc, ht]
  have : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  have : Nonempty (testScheme L).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum (Localization.Away a)))
  obtain ⟨J, _, z, l, hl⟩ := exists_graphsComplement_lift i
  have : Algebra.FiniteType k (H ⧸ P.borel) :=
    .of_surjective (π : H →ₐ[k] H ⧸ P.borel) Ideal.Quotient.mk_surjective
  obtain ⟨Z, z', τ', hτ'⟩ := exists_reduction_of_section M hr (fun g hg ↦ (hπM g).2 hg)
    (t := l ≫ tL) (by rw [Category.assoc, htL, hl])
  refine ⟨Z, z', exists_loop_mul_eq M hr fun g hg ↦ (hπM g).2 hg,
    fun {N W} w m e h ↦ ?_⟩
  -- a point over the ground field in this open set
  obtain ⟨x₀, y, hfy, hyx, hya, hyS⟩ :=
    hdense a ha _ (finite_setOf_notMem_graphsComplementOpens z)
  obtain ⟨τ, hτ⟩ := exists_isDiscExpansion hV hs f y (hy y)
  have hτy : τ ≫ CommAlgCat.ofHom (constantAlgHom k F) = y :=
    CommAlgCat.hom_ext (AlgHom.ext fun b ↦ hτ.constantCoeff b)
  have hτy' : testHom (CommAlgCat.ofHom (constantAlgHom k F)) ≫ testHom τ = testHom y :=
    (algHomEquivSpec_comp _ _).symm.trans (congrArg testHom hτy)
  obtain ⟨δ, hδ⟩ : ∃ δ : discOver k F ⟶ graphsComplement z,
      δ ≫ graphsComplementι z = testHom τ ≫ lift x (testHom f) :=
    exists_lift_graphsComplement _ (left_disc_mem (F := F) (Y := X ⊗ testScheme (.of k F))
      (W := graphsComplementOpens z) (testHom τ ≫ lift x (testHom f)) fun p ↦ by
        have h2 := not_not.1 (hyS p)
        rwa [← hτy', Category.assoc] at h2)
  -- the frame of the reduction, and that of the bundle
  obtain ⟨τL, hτL⟩ : ∃ τL : L ⟶ CommAlgCat.of k F⟦X⟧, testHom τL = δ ≫ l :=
    ⟨CommAlgCat.ofHom (algHomEquivSpec.symm (δ ≫ l)), algHomEquivSpec.apply_symm_apply _⟩
  have hjτ : j ≫ τL = τ := by
    have : Mono (lift x (testHom f)) := Over.mono_of_mono_left _
    have h1 : testHom (j ≫ τL) = testHom τ := by
      rw [← cancel_mono (lift x (testHom f)), ← hδ, ← hl, ← Category.assoc, ← hτL]
      exact (congrArg (· ≫ _) (algHomEquivSpec_comp _ _)).trans (Category.assoc _ _ _)
    exact CommAlgCat.hom_ext (algHomEquivSpec.injective h1)
  have hρ : (δ ≫ τ') ≫ Z.proj = (pointCover (hy y) hV hs).discι := by
    have h1 : τ' ≫ Z.proj = graphsComplementι z := by
      rw [← z'.hom_proj, ← Category.assoc, hτ', Category.assoc, htL, hl]
    rw [Category.assoc, h1, hδ, ← hσ hfy hτ, Category.assoc, ht]
  have hσ' : ((δ ≫ τ') ≫ z'.hom) ≫ E.proj = (pointCover (hy y) hV hs).discι := by
    rw [Category.assoc, z'.hom_proj, hρ]
  have := isAffine_pointCover_off hV hs (hy y) x₀ hyx
  have : Algebra.Smooth k (H ⧸ P.borel) := smooth_of_finiteType_of_charZero k _
  obtain ⟨u, u', hu, hval⟩ := exists_deformationValue_eq_pointForm hV hs (hy y) η z' w m e h hρ hσ'
    rfl
  have hframe : (δ ≫ τ') ≫ z'.hom = lift (testHom τ ≫ t) (groupPoint (A := CommAlgCat.of k F⟦X⟧)
      (pointsMap k H τL.hom g)) ≫ E.act := by
    have h1 : testHom τL ≫ testHom j = testHom τ :=
      (algHomEquivSpec_comp _ _).symm.trans (congrArg testHom hjτ)
    have h2 : testHom τL ≫ groupPoint (A := L) g =
        groupPoint (A := CommAlgCat.of k F⟦X⟧) (pointsMap k H τL.hom g) :=
      (algHomEquivSpec_comp _ _).symm
    have h3 : testHom τL ≫ tL = lift (testHom τ ≫ t) (groupPoint (A := CommAlgCat.of k F⟦X⟧)
        (pointsMap k H τL.hom g)) ≫ E.act := by
      rw [← Category.assoc, comp_lift, h2, ← Category.assoc, h1]
    rw [Category.assoc, hτ', ← Category.assoc, ← hτL]
    exact h3
  rw [hval, pointForm_translate hV hs (hy y) (hσ hfy hτ) η _ hσ' hframe,
    hv y hfy (hy y) τ hτ _ (hσ hfy hτ) rfl]
  have h3 := hg ((LaurentSeries.ofPowerSeriesAlgHom k F).comp τL.hom) u (hπT hu)
  have h4 : ((LaurentSeries.ofPowerSeriesAlgHom k F).comp τL.hom).comp
      (IsScalarTower.toAlgHom k B (Localization.Away a)) =
        (LaurentSeries.ofPowerSeriesAlgHom k F).comp τ.hom := by
    rw [← hjτ]
    rfl
  rw [h4] at h3
  exact congrArg (fun q : F⸨X⸩ ↦ q.coeff (-1)) h3

end SatakeTheory.CoarseFunctor

end
