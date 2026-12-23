import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartPresentation
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ChartFrames
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Reductions
import Canon.Lemmas.SatakeTheory.TorusTorsors.TranslationCharts

/-!
# Frames of a bundle from frames of its reductions

Frames of a reduction of a bundle to a subgroup on two charts of the curve give frames of the bundle,
whose transition lies in the subgroup.  For a Borel subgroup it is the transition of the torus bundle
times a point of the unipotent radical.

## Main results

* `SatakeTheory.CoarseFunctor.exists_chartFrames_of_reduction`
* `SatakeTheory.CoarseFunctor.exists_chartFrames_of_inducesTorusTorsor`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SplitTorus HopfAlgebra HopfAlgebra.BorelTorus ClassicalLanglands
open ClassicalLanglands.CurveBridge BunUnipotent BunUnipotent.Cospan LanglandsStatement
open LanglandsSpectral (TorsorMapAlong)
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {D : TwoChartCover X.hom}

/-- The point of a composite of maps of algebras. -/
theorem groupPoint_comp {A : CommAlgCat.{u} k} {B : Type u} [CommRing B] [Algebra k B]
    (f : B →ₐ[k] A) (g : H →ₐ[k] B) : groupPoint (A := A) (Points.ofAlgHom k H (f.comp g)) =
      algHomEquivSpec f ≫ algHomEquivSpec g :=
  algHomEquivSpec_comp f g

/-- **Frames of a reduction give frames of the bundle**, with a transition in the subgroup. -/
theorem exists_chartFrames_of_reduction {R : CommAlgCat.{u} k} {H' : Type u} [CommRing H']
    [HopfAlgebra k H'] {π : H →ₐc[k] H'} {Z : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme R)}
    {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)} (q : TorsorMapAlong π Z E)
    {ρ₀ : (chartCover D R).off ⟶ Z.tot} (h₀ : ρ₀ ≫ Z.proj = (chartCover D R).offι)
    {ρ₁ : (chartCover D R).disc ⟶ Z.tot} (h₁ : ρ₁ ≫ Z.proj = (chartCover D R).discι) :
    ∃ (p : Points k H' (overlapAlg D R)) (g : Points k H (overlapAlg D R)) (s : ChartFrames D E g),
      (chartCover D R).toDisc ≫ ρ₁ = lift ((chartCover D R).toOff ≫ ρ₀) (groupPoint p) ≫ Z.act ∧
      (∀ a, g.toAlgHom a = p.toAlgHom (π a)) ∧ s.frame₀ = ρ₀ ≫ q.hom ∧ s.frame₁ = ρ₁ ≫ q.hom := by
  obtain ⟨γ, hγ, -⟩ := Z.existsUnique_translation ((chartCover D R).toOff ≫ ρ₀)
    ((chartCover D R).toDisc ≫ ρ₁) (by
      rw [Category.assoc, Category.assoc, h₀, h₁, (chartCover D R).isPullback.w])
  obtain ⟨p, rfl⟩ := (groupPoint_bijective (k := k) (H := H') (overlapAlg D R)).2 γ
  let g : Points k H (overlapAlg D R) :=
    Points.ofAlgHom k H (p.toAlgHom.comp (π : H →ₐ[k] H'))
  have hg : groupPoint g = groupPoint p ≫ algHomEquivSpec (π : H →ₐ[k] H') :=
    algHomEquivSpec_comp p.toAlgHom (π : H →ₐ[k] H')
  refine ⟨p, g, ⟨ρ₀ ≫ q.hom, ρ₁ ≫ q.hom, ?_, ?_, ?_⟩, hγ.symm, fun _ => rfl, rfl, rfl⟩
  · rw [Category.assoc, q.hom_proj, h₀]
  · rw [Category.assoc, q.hom_proj, h₁]
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q.hom) hγ.symm).trans ?_)
    refine (act_lift_along q _ _).trans ?_
    rw [hg, Category.assoc]
    rfl

/-- Charts do not change with parameters in the base field. -/
theorem isIso_affineMap_chartLeft (A : CommAlgCat.{u} k) :
    IsIso (affineMap (chartLeft A (.of k k))) := by
  have : IsIso (chartLeft A (.of k k)) := by
    refine ⟨CommAlgCat.ofHom (Algebra.TensorProduct.rid k k A).toAlgHom, ?_, ?_⟩
    · refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
      exact (Algebra.TensorProduct.rid_tmul k (1 : k) a).trans (one_smul k a)
    · refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
      exact (Algebra.TensorProduct.rid k k A).symm_apply_apply a
  exact inferInstanceAs (IsIso ((algSpec (.of k)).map (chartLeft A (.of k k)).op))

/-- Sections over a chart with parameters in the base field, and a map to a torsor over the base,
give a section of this torsor. -/
theorem exists_section_chart {C G Y : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {A : CommAlgCat.{u} k} (j : affineBase A ⟶ C) {F : SchemeTorsor G C}
    {π : Y ⟶ C ⊗ affineBase (.of k k)} {v : Y ⟶ F.tot} (hv : v ≫ F.proj = π ≫ fst _ _)
    {ρ : affineBase ((chartFunctor A).obj (.of k k)) ⟶ Y} (hρ : ρ ≫ π = chartIncl j _) :
    ∃ σ : affineBase A ⟶ F.tot, ρ ≫ v = affineMap (chartLeft _ _) ≫ σ ∧ σ ≫ F.proj = j := by
  have := isIso_affineMap_chartLeft A
  refine ⟨inv (affineMap (chartLeft _ _)) ≫ ρ ≫ v, (IsIso.hom_inv_id_assoc _ _).symm, ?_⟩
  rw [Category.assoc, Category.assoc, hv, reassoc_of% hρ, chartIncl_fst, IsIso.inv_hom_id_assoc]

/-- **The transition of a torus bundle** from that of a torsor over it. -/
theorem act_lift_section_chart {C G T : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj T]
    {A₀ A₁ A : CommAlgCat.{u} k} (a₀ : A₀ ⟶ A) (a₁ : A₁ ⟶ A) {F : SchemeTorsor T C}
    {Z : SchemeTorsor G (C ⊗ affineBase (.of k k))} {v : Z.tot ⟶ F.tot} {β : G ⟶ T}
    (hv : Z.act ≫ v = lift (fst _ _ ≫ v) (snd _ _ ≫ β) ≫ F.act)
    {ρ₀ : affineBase ((chartFunctor A₀).obj (.of k k)) ⟶ Z.tot} {σ₀ : affineBase A₀ ⟶ F.tot}
    (h₀ : ρ₀ ≫ v = affineMap (chartLeft _ _) ≫ σ₀)
    {ρ₁ : affineBase ((chartFunctor A₁).obj (.of k k)) ⟶ Z.tot} {σ₁ : affineBase A₁ ⟶ F.tot}
    (h₁ : ρ₁ ≫ v = affineMap (chartLeft _ _) ≫ σ₁)
    {b : affineBase ((chartFunctor A).obj (.of k k)) ⟶ G} (hb : affineMap ((chartMap a₁).app _) ≫ ρ₁ =
      lift (affineMap ((chartMap a₀).app _) ≫ ρ₀) b ≫ Z.act) {c : affineBase A ⟶ T}
    (hc : affineMap (chartLeft _ _) ≫ c = b ≫ β) :
    lift (affineMap a₀ ≫ σ₀) c ≫ F.act = affineMap a₁ ≫ σ₁ := by
  have := isIso_affineMap_chartLeft A
  have key {A' : CommAlgCat.{u} k} (a : A' ⟶ A) : affineMap (chartLeft A (.of k k)) ≫ affineMap a =
      affineMap ((chartMap a).app (.of k k)) ≫ affineMap (chartLeft A' (.of k k)) := by
    rw [← affineMap_comp, ← affineMap_comp, chartLeft_chartMap]
  rw [← cancel_epi (affineMap (chartLeft A (.of k k))), comp_lift_assoc, reassoc_of% key a₀,
    reassoc_of% key a₁, ← h₀, ← h₁, reassoc_of% hb, hv, comp_lift_assoc, hc]
  simp

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}

/-- **Frames of a reduction to a Borel subgroup**: the transition is that of the torus bundle times a
point of the unipotent radical. -/
theorem exists_chartFrames_of_inducesTorusTorsor (hH : IsReductive k H)
    {F : SchemeTorsor P.torusGroup X}
    {Z : SchemeTorsor P.borelGroup (X ⊗ testScheme (.of k k))} {v : Z.tot ⟶ F.tot}
    (hv : InducesTorusTorsor (fst X _) Z F v)
    {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (.of k k))}
    (q : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom P.borel) Z E)
    {ρ₀ : (chartCover D (.of k k)).off ⟶ Z.tot} (h₀ : ρ₀ ≫ Z.proj = (chartCover D _).offι)
    {ρ₁ : (chartCover D (.of k k)).disc ⟶ Z.tot} (h₁ : ρ₁ ≫ Z.proj = (chartCover D _).discι) :
    ∃ (σ₀ : affineBase (chartAlg X.hom D.U₀) ⟶ F.tot)
      (σ₁ : affineBase (chartAlg X.hom D.U₁) ⟶ F.tot)
      (τ : openOver (D.U₀ ⊓ D.U₁) ⟶ scheme k Λ) (t n : Points k H (overlapAlg D (.of k k)))
      (s : ChartFrames D E (t * n)), σ₀ ≫ F.proj = chartι D.isAffineOpen₀ ∧
      σ₁ ≫ F.proj = chartι D.isAffineOpen₁ ∧ ρ₀ ≫ v = affineMap (chartLeft _ _) ≫ σ₀ ∧
      ρ₁ ≫ v = affineMap (chartLeft _ _) ≫ σ₁ ∧
      lift (openRes inf_le_left ≫ openToChart D.isAffineOpen₀ ≫ σ₀) τ ≫ F.act =
        openRes inf_le_right ≫ openToChart D.isAffineOpen₁ ≫ σ₁ ∧
      (∀ f, t.toAlgHom f = (chartLeft (chartAlg X.hom (D.U₀ ⊓ D.U₁)) (.of k k)).hom
        (AddMonoidAlgebra.lift k (chartAlg X.hom (D.U₀ ⊓ D.U₁)) Λ (charFun _ τ) (P.torus f))) ∧
      (∀ f ∈ P.radical, n.toAlgHom f = 0) ∧ s.frame₀ = ρ₀ ≫ q.hom ∧ s.frame₁ = ρ₁ ≫ q.hom := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨hv₁, hv₂⟩ := (inducesTorusTorsor_iff hinj hr).1 hv
  obtain ⟨p, g, s, hp, hg, hs₀, hs₁⟩ := exists_chartFrames_of_reduction q h₀ h₁
  obtain ⟨ν, hν⟩ := exists_radical_universal hinj hr
  have hU : IsAffineOpen (D.U₀ ⊓ D.U₁) := D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t
  obtain ⟨σ₀, hσ₀, hσ₀'⟩ := exists_section_chart (A := chartAlg X.hom D.U₀) (Y := Z.tot)
    (F := F) (π := Z.proj) (v := v) (chartι D.isAffineOpen₀) hv₁ (ρ := ρ₀) h₀
  obtain ⟨σ₁, hσ₁, hσ₁'⟩ := exists_section_chart (A := chartAlg X.hom D.U₁) (Y := Z.tot)
    (F := F) (π := Z.proj) (v := v) (chartι D.isAffineOpen₁) hv₁ (ρ := ρ₁) h₁
  -- the parts of the transition in the torus and in the radical
  let b : testScheme (overlapAlg D (.of k k)) ⟶ P.torusGroup := groupPoint p ≫ borelProjection r
  let ψ : AddMonoidAlgebra k Λ →ₐ[k] overlapAlg D (.of k k) := algHomEquivSpec.symm b
  have hψ : algHomEquivSpec ψ = b := algHomEquivSpec.apply_symm_apply b
  let φ : AddMonoidAlgebra k Λ →ₐ[k] chartAlg X.hom (D.U₀ ⊓ D.U₁) :=
    (Algebra.TensorProduct.rid k k _).toAlgHom.comp ψ
  have hφ : (chartLeft (chartAlg X.hom (D.U₀ ⊓ D.U₁)) (.of k k)).hom.comp φ = ψ :=
    AlgHom.ext fun f => (Algebra.TensorProduct.rid k k _).symm_apply_apply (ψ f)
  obtain ⟨m, hm⟩ := (groupPoint_bijective (k := k) (H := H ⧸ P.radical) (overlapAlg D (.of k k))).2
    (groupPoint p ≫ ν)
  let t : Points k H (overlapAlg D (.of k k)) :=
    Points.ofAlgHom k H (ψ.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ))
  let n : Points k H (overlapAlg D (.of k k)) :=
    Points.ofAlgHom k H (m.toAlgHom.comp (Ideal.Quotient.mkₐ k P.radical))
  have ht : groupPoint t = b ≫ P.torusInclusion ≫ P.borelInclusion := by
    have h : algHomEquivSpec (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) =
        P.torusInclusion ≫ P.borelInclusion :=
      (Over.OverMorphism.ext (Spec.map_comp _ _).symm).symm
    refine (groupPoint_comp ψ _).trans ?_
    rw [hψ, h]
    rfl
  have hn : groupPoint n = (groupPoint p ≫ ν) ≫ P.radicalInclusion ≫ P.borelInclusion := by
    have h : algHomEquivSpec (Ideal.Quotient.mkₐ k P.radical) =
        P.radicalInclusion ≫ P.borelInclusion :=
      (Over.OverMorphism.ext (Spec.map_comp _ _).symm).symm
    refine (groupPoint_comp m.toAlgHom _).trans ?_
    rw [h, ← hm]
    rfl
  have hgp : groupPoint g = groupPoint p ≫ P.borelInclusion :=
    (congrArg algHomEquivSpec (AlgHom.ext hg)).trans
      (algHomEquivSpec_comp p.toAlgHom (Ideal.Quotient.mkₐ k P.borel))
  have : IsMonHom P.borelInclusion :=
    isMonHom_algHomEquivSpec (Bialgebra.Quotient.mkBialgHom (R := k) P.borel)
  obtain rfl : g = t * n := (groupPoint_bijective (k := k) (H := H) _).1 (by
    have h := groupPoint p ≫= hν
    rw [Category.comp_id, MonObj.comp_mul] at h
    rw [groupPoint_mul, hgp, ht, hn]
    refine (congrArg (· ≫ P.borelInclusion) h).trans ?_
    simp only [MonObj.mul_comp, Category.assoc, b])
  let a := (AddMonoidAlgebra.lift k (chartAlg X.hom (D.U₀ ⊓ D.U₁)) Λ).symm φ
  have ha : AddMonoidAlgebra.lift k (chartAlg X.hom (D.U₀ ⊓ D.U₁)) Λ a = φ :=
    Equiv.apply_symm_apply _ φ
  refine ⟨σ₀, σ₁, openToChart hU ≫ charPoint a, t, n, s, hσ₀', hσ₁', hσ₀, hσ₁, ?_, fun f => ?_,
    fun f hf => ?_, hs₀, hs₁⟩
  · have key : lift (affineMap (chartAlgRes X.hom inf_le_left) ≫ σ₀) (charPoint a) ≫ F.act =
        affineMap (chartAlgRes X.hom inf_le_right) ≫ σ₁ :=
      act_lift_section_chart (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right)
        (Z := Z) hv₂ hσ₀ hσ₁ hp ((algHomEquivSpec_comp _ _).symm.trans
          ((congrArg algHomEquivSpec ((congrArg (AlgHom.comp _) ha).trans hφ)).trans hψ))
    refine Eq.trans ?_ ((congrArg (openToChart hU ≫ ·) key).trans
      (openToChart_chartRes_assoc D.isAffineOpen₁ hU inf_le_right σ₁))
    refine Eq.symm ((comp_lift_assoc _ _ _ _).trans (congrArg (fun z => lift z _ ≫ F.act) ?_))
    exact openToChart_chartRes_assoc D.isAffineOpen₀ hU inf_le_left σ₀
  · have h : AddMonoidAlgebra.lift k (chartAlg X.hom (D.U₀ ⊓ D.U₁)) Λ
        (charFun _ (openToChart hU ≫ charPoint a)) = φ :=
      (congrArg _ (MonoidHom.ext (charFun_openToChart hU a))).trans ha
    rw [h]
    exact (AlgHom.congr_fun hφ _).symm
  · exact (congrArg m.toAlgHom (Ideal.Quotient.eq_zero_iff_mem.2 hf)).trans (map_zero _)

end SatakeTheory.CoarseFunctor

end
