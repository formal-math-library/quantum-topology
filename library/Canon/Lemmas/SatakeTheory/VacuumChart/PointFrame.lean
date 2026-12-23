import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families
import Canon.Lemmas.SatakeTheory.VacuumChart.Frames

/-!
# Frames of the bundle of a point of the unipotent radical

Sections of a torsor on `X × Spec R` over the two charts are sections of its family of torsor
algebras. So the bundle with fixed torus bundle whose transition is a point of the unipotent
radical has a frame with this transition.

## Main results

* `ClassicalLanglands.BunG.IsRealisation.exists_frame`: sections of a torsor on the two charts.
* `SatakeTheory.CoarseFunctor.exists_frame_of_sections`,
  `SatakeTheory.CoarseFunctor.exists_frame_of_isTransition`: the bundle of a point of the radical.
-/

noncomputable section

open TensorProduct CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra HopfAlgebra.BorelTorus BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra
open AlgebraicGeometry.SplitTorus LanglandsStatement
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open BeilinsonDrinfeldGrassmannian (IsBaseChange)
open WithConv (toConv)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  {T : AffineTorsor k H B} {Y : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y} {q : T.torsor.tot ⟶ E.tot}

/-- Points of a torsor over the spectrum of an algebra are sections of its torsor algebra. -/
theorem exists_section (h : IsBaseChange T.torsor E j q)
    {y : (Spec (.of B)).asOver (Spec (.of k)) ⟶ E.tot} (hy : y ≫ E.proj = j) :
    ∃ s : T.A →ₐ[B] B, algHomEquivSpec (s.restrictScalars k) ≫ q = y := by
  obtain ⟨g, hg⟩ : ∃ g : T.A →ₐ[k] B, algHomEquivSpec g =
      h.isPullback.lift y (𝟙 _) (hy.trans (Category.id_comp j).symm) :=
    ⟨algHomEquivSpec.symm _, Equiv.apply_symm_apply _ _⟩
  have hb : g.comp (IsScalarTower.toAlgHom k B T.A) = AlgHom.id k B := by
    refine algHomEquivSpec.injective ?_
    rw [algHomEquivSpec_comp, hg, algHomEquivSpec_id]
    exact h.isPullback.lift_snd _ _ _
  refine ⟨{ g with commutes' := DFunLike.congr_fun hb }, Eq.trans ?_ (h.isPullback.lift_fst y (𝟙 _)
    (hy.trans (Category.id_comp j).symm))⟩
  exact congrArg (· ≫ q) hg

/-- Maps out of a torsor algebra are determined by their points of the torsor. -/
theorem algHom_ext_point (h : IsBaseChange T.torsor E j q) {f f' : T.A →ₐ[k] B'}
    (hb : ∀ b, f (algebraMap B T.A b) = f' (algebraMap B T.A b))
    (hq : algHomEquivSpec f ≫ q = algHomEquivSpec f' ≫ q) : f = f' := by
  refine algHomEquivSpec.injective (h.isPullback.hom_ext hq ?_)
  refine (algHomEquivSpec_comp f (IsScalarTower.toAlgHom k B T.A)).symm.trans (Eq.trans ?_
    (algHomEquivSpec_comp f' (IsScalarTower.toAlgHom k B T.A)))
  exact congrArg algHomEquivSpec (AlgHom.ext hb)

/-- Sections with the same points are compatible with maps of torsors. -/
theorem section_apply {T' : AffineTorsor k H B'} {φ : B →ₐ[k] B'} (f : Hom φ T T')
    (h : IsBaseChange T.torsor E j q) {s : T.A →ₐ[B] B} {s' : T'.A →ₐ[B'] B'}
    (hs : algHomEquivSpec (s'.restrictScalars k) ≫ f.specMap ≫ q =
      algHomEquivSpec φ ≫ algHomEquivSpec (s.restrictScalars k) ≫ q) (a : T.A) :
    s' (f.toAlgHom a) = φ (s a) := by
  refine DFunLike.congr_fun (algHom_ext_point h (f := (s'.restrictScalars k).comp f.toAlgHom)
    (f' := φ.comp (s.restrictScalars k)) (fun b => ?_) ?_) a
  · exact (congrArg s' (f.map_algebraMap b)).trans ((s'.commutes _).trans
      (congrArg φ (s.commutes b)).symm)
  · have e (g : T'.A →ₐ[k] B') : algHomEquivSpec (g.comp f.toAlgHom) =
        (algHomEquivSpec g ≫ f.specMap : _ ⟶ T.torsor.tot) := algHomEquivSpec_comp _ _
    have e' (g : T.A →ₐ[k] B) : algHomEquivSpec (φ.comp g) =
        (algHomEquivSpec φ ≫ algHomEquivSpec g : _ ⟶ T.torsor.tot) := algHomEquivSpec_comp _ _
    refine (congrArg (· ≫ q) (e _)).trans ((Category.assoc _ _ _).trans (hs.trans ?_))
    exact ((congrArg (· ≫ q) (e' _)).trans (Category.assoc _ _ _)).symm

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.IsRealisation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R : Type u} [CommRing R] [Algebra k R]
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {T : TwoChartTorsor H C.toTwoChartCurve R} {q₀ : T.P₀.torsor.tot ⟶ E.tot}
  {q₁ : T.P₁.torsor.tot ⟶ E.tot}

/-- **Sections of a torsor on the two charts** are sections of its family. -/
theorem exists_frame (h : IsRealisation E T q₀ q₁)
    {y₀ : (Spec (.of (R ⊗[k] C.toTwoChartCurve.A₀))).asOver (Spec (.of k)) ⟶ E.tot}
    {y₁ : (Spec (.of (R ⊗[k] C.toTwoChartCurve.A₁))).asOver (Spec (.of k)) ⟶ E.tot}
    (hy₀ : y₀ ≫ E.proj = C.chart₀ R) (hy₁ : y₁ ≫ E.proj = C.chart₁ R)
    {γ : H →ₐ[k] R ⊗[k] C.toTwoChartCurve.A}
    (hγ : algHomEquivSpec ((C.toTwoChartCurve.res₁ R).restrictScalars k) ≫ y₁ =
      lift (algHomEquivSpec ((C.toTwoChartCurve.res₀ R).restrictScalars k) ≫ y₀)
        (algHomEquivSpec γ) ≫ E.act) :
    ∃ F : T.Frame γ, algHomEquivSpec (F.over₀.restrictScalars k) ≫ T.ι₀.specMap ≫ q₀ =
      algHomEquivSpec ((C.toTwoChartCurve.res₀ R).restrictScalars k) ≫ y₀ := by
  have b₀ := T.ι₀.isBaseChange.comp h.isBaseChange₀
  have b₁ := T.ι₁.isBaseChange.comp h.isBaseChange₁
  obtain ⟨s₀, hs₀⟩ := AffineTorsor.exists_section h.isBaseChange₀ hy₀
  obtain ⟨s₁, hs₁⟩ := AffineTorsor.exists_section h.isBaseChange₁ hy₁
  obtain ⟨o₀, ho₀⟩ := AffineTorsor.exists_section b₀ (y := algHomEquivSpec _ ≫ y₀)
    (by rw [Category.assoc, hy₀])
  obtain ⟨o₁, ho₁⟩ := AffineTorsor.exists_section b₁ (y := algHomEquivSpec _ ≫ y₁)
    (by rw [Category.assoc, hy₁])
  refine ⟨⟨s₀, s₁, o₀, o₁, fun a => ?_, fun a => ?_, fun a => ?_⟩, ho₀⟩
  · exact AffineTorsor.section_apply T.ι₀ h.isBaseChange₀ (by rw [hs₀]; exact ho₀) a
  · exact AffineTorsor.section_apply T.ι₁ h.isBaseChange₁ (by rw [hs₁]; exact ho₁) a
  · refine DFunLike.congr_fun (AffineTorsor.algHom_ext_point b₀ (f := o₁.restrictScalars k)
      (f' := T.P.isAlgebraCoaction.act (o₀.restrictScalars k) (toConv γ)) (fun b => ?_) ?_) a
    · exact (o₁.commutes b).trans ((T.P.isAlgebraCoaction.act_algebraMap
        T.P.isTorsor.isInvariantOver _ _ b).trans (o₀.commutes b)).symm
    · have e : algHomEquivSpec (T.P.isAlgebraCoaction.act (o₀.restrictScalars k) (toConv γ)) =
          lift (algHomEquivSpec (o₀.restrictScalars k)) (algHomEquivSpec γ) ≫ T.P.torsor.act :=
        (SchemeTorsor.lift_specAct T.P.isAlgebraCoaction _ _).symm
      have e' (x : _ ⟶ T.P.torsor.tot) : (lift x (algHomEquivSpec γ) ≫ T.P.torsor.act) ≫
          T.ι₀.specMap ≫ q₀ = lift (x ≫ T.ι₀.specMap ≫ q₀) (algHomEquivSpec γ) ≫ E.act := by
        rw [Category.assoc, b₀.act, comp_lift_assoc, lift_fst_assoc, lift_snd]
      refine Eq.trans ?_ ((congrArg (· ≫ T.ι₀.specMap ≫ q₀) e).trans (e' _)).symm
      refine Eq.trans ?_ (hγ.trans (congrArg (lift · (algHomEquivSpec γ) ≫ E.act) ho₀.symm))
      exact (congrArg (algHomEquivSpec (o₁.restrictScalars k) ≫ ·) h.comm).trans ho₁

end ClassicalLanglands.BunG.IsRealisation

namespace SatakeTheory.CoarseFunctor

section Swap

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))} {R R' : CommAlgCat.{u} k}

/-- The exchange of the factors of a chart times an affine scheme. -/
def chartSwap (R A : CommAlgCat.{u} k) :
    (Spec (.of (A ⊗[k] R))).asOver (Spec (.of k)) ⟶ affineBase ((chartFunctor R).obj A) :=
  algHomEquivSpec (Algebra.TensorProduct.comm k R A : R ⊗[k] A →ₐ[k] A ⊗[k] R)

/-- It identifies the two charts of the product. -/
theorem chartSwap_chartIncl (j : affineBase R ⟶ C) (A : CommAlgCat.{u} k) :
    chartSwap R A ≫ chartIncl j A = prodChart j A := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, chartIncl_fst]
    refine Eq.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) ?_))
      (prodChart_fst j A).symm
    refine (algHomEquivSpec_comp (Algebra.TensorProduct.comm k R A : R ⊗[k] A →ₐ[k] A ⊗[k] R)
      Algebra.TensorProduct.includeLeft).symm.trans (congrArg algHomEquivSpec ?_)
    exact AlgHom.ext fun _ => rfl
  · rw [Category.assoc, chartIncl_snd]
    refine Eq.trans ?_ (prodChart_snd j A).symm
    refine (algHomEquivSpec_comp (Algebra.TensorProduct.comm k R A : R ⊗[k] A →ₐ[k] A ⊗[k] R)
      Algebra.TensorProduct.includeRight).symm.trans (congrArg algHomEquivSpec ?_)
    exact AlgHom.ext fun _ => rfl

/-- It commutes with restriction. -/
theorem chartSwap_chartMap (f : R ⟶ R') (A : CommAlgCat.{u} k) :
    chartSwap R' A ≫ affineMap ((chartMap f).app A) =
      algHomEquivSpec (Algebra.TensorProduct.map (.id k A) f.hom) ≫ chartSwap R A := by
  refine (algHomEquivSpec_comp (Algebra.TensorProduct.comm k R' A : R' ⊗[k] A →ₐ[k] A ⊗[k] R')
      ((chartMap f).app A).hom).symm.trans (Eq.trans (congrArg algHomEquivSpec ?_)
    (algHomEquivSpec_comp _ _))
  exact Algebra.TensorProduct.ext' fun _ _ => rfl

/-- It commutes with a change of the affine scheme. -/
theorem chartSwap_chartFunctor (R : CommAlgCat.{u} k) {A A' : CommAlgCat.{u} k} (f : A ⟶ A') :
    chartSwap R A' ≫ affineMap ((chartFunctor R).map f) =
      algHomEquivSpec (Algebra.TensorProduct.map f.hom (.id k R)) ≫ chartSwap R A := by
  refine (algHomEquivSpec_comp (Algebra.TensorProduct.comm k R A' : R ⊗[k] A' →ₐ[k] A' ⊗[k] R)
      ((chartFunctor R).map f).hom).symm.trans (Eq.trans (congrArg algHomEquivSpec ?_)
    (algHomEquivSpec_comp _ _))
  exact Algebra.TensorProduct.ext' fun _ _ => rfl

/-- It takes the transition of a torus bundle to that of its family. -/
theorem chartSwap_charPoint {Λ : Type u} [AddCommGroup Λ] (R A : CommAlgCat.{u} k)
    (t : Multiplicative Λ →* R) : chartSwap R A ≫ affineMap (chartLeft R A) ≫ charPoint t =
      algHomEquivSpec ((Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R).comp
        (AddMonoidAlgebra.lift k R Λ t)) := by
  refine (congrArg (chartSwap R A ≫ ·) (algHomEquivSpec_comp (chartLeft R A).hom
    (AddMonoidAlgebra.lift k R Λ t)).symm).trans ((algHomEquivSpec_comp
      (Algebra.TensorProduct.comm k R A).toAlgHom ((chartLeft R A).hom.comp
        (AddMonoidAlgebra.lift k R Λ t))).symm.trans (congrArg algHomEquivSpec ?_))
  exact AlgHom.ext fun _ ↦ rfl

end Swap

section Sections

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [AddCommGroup Λ] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor ((Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (.of k))) X}
  {D : TwoChartCover X.hom}
  (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
    (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι D.isAffineOpen₀) (hc₁ : c.chart₁ = chartι D.isAffineOpen₁)

include hc₀ hc₁ in
/-- Sections of a bundle on the charts are sections of its family. -/
theorem exists_frame_of_sections {A : CommAlgCat.{u} k}
    {G : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ affineBase A)}
    (W : Restriction (H := H) D ⟨A, G⟩) {x₀ : (c.frame A).piece₀ ⟶ G.tot}
    {x₁ : (c.frame A).piece₁ ⟶ G.tot} (h₀ : x₀ ≫ G.proj = (c.frame A).incl₀)
    (h₁ : x₁ ≫ G.proj = (c.frame A).incl₁)
    {β : (c.frame A).overlap ⟶ (Spec (.of H)).asOver (Spec (.of k))}
    (hβ : (c.frame A).res₁ ≫ x₁ = lift ((c.frame A).res₀ ≫ x₀) β ≫ G.act)
    {γ : H →ₐ[k] A ⊗[k] D.toTwoChartCurve.A} (hγ : chartSwap _ A ≫ β = algHomEquivSpec γ) :
    ∃ F : W.family.Frame γ, algHomEquivSpec (F.over₀.restrictScalars k) ≫
      W.family.ι₀.specMap ≫ W.map₀ = chartSwap _ A ≫ (c.frame A).res₀ ≫ x₀ := by
  have h₀ : (chartSwap _ A ≫ x₀) ≫ G.proj = D.chart₀ A := by
    rw [Category.assoc, h₀]
    refine (chartSwap_chartIncl c.chart₀ A).trans ?_
    rw [hc₀]
    rfl
  have h₁ : (chartSwap _ A ≫ x₁) ≫ G.proj = D.chart₁ A := by
    rw [Category.assoc, h₁]
    refine (chartSwap_chartIncl c.chart₁ A).trans ?_
    rw [hc₁]
    rfl
  have e₀ := chartSwap_chartMap (chartAlgRes X.hom (inf_le_left : D.U₀ ⊓ D.U₁ ≤ D.U₀)) A
  have e₁ := chartSwap_chartMap (chartAlgRes X.hom (inf_le_right : D.U₀ ⊓ D.U₁ ≤ D.U₁)) A
  obtain ⟨F, hF⟩ := W.isRealisation.exists_frame h₀ h₁ (γ := γ) (((reassoc_of% e₁) x₁).symm.trans
    ((congrArg (chartSwap _ A ≫ ·) hβ).trans ((comp_lift_assoc _ _ _ _).trans
      (congrArg (· ≫ G.act) (congrArg₂ lift ((reassoc_of% e₀) x₀) hγ)))))
  exact ⟨F, hF.trans ((reassoc_of% e₀) x₀).symm⟩

end Sections

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {D : TwoChartCover X.hom}
  (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
    (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι D.isAffineOpen₀) (hc₁ : c.chart₁ = chartι D.isAffineOpen₁)

open scoped MonObj in
omit [Algebra.FinitePresentation k H] in
/-- The transition of a bundle, as a point of the ambient group. -/
theorem chartSwap_transition {R A : CommAlgCat.{u} k} (g : Points k (H ⧸ P.radical) (R ⊗[k] A))
    (t : Multiplicative Λ →* R) {δ : H →ₐ[k] A ⊗[k] R}
    (hδ : ∀ h, δ h = Algebra.TensorProduct.comm k R A
      (Algebra.TensorProduct.lift ((pointHom g).comp (Ideal.Quotient.mkₐ k P.radical))
        ((Algebra.TensorProduct.includeLeft.comp (AddMonoidAlgebra.lift k _ Λ t)).comp
          (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)) (fun _ _ ↦ .all _ _) (Coalgebra.comul h))) :
    chartSwap R A ≫ ((radicalPoint ((chartFunctor R).obj A) g ≫ P.radicalInclusion) *
      ((affineMap (chartLeft R A) ≫ charPoint t) ≫ P.torusInclusion)) ≫ P.borelInclusion =
        algHomEquivSpec δ := by
  rw [affineMap_charPoint, MonObj.mul_comp, Category.assoc, Category.assoc,
    radicalPoint_borelInclusion, charPoint_borelInclusion, ← map_mul]
  have ht : AddMonoidAlgebra.lift k (R ⊗[k] A) Λ
      ((chartLeft R A).hom.toRingHom.toMonoidHom.comp t) =
        Algebra.TensorProduct.includeLeft.comp (AddMonoidAlgebra.lift k R Λ t) :=
    AddMonoidAlgebra.algHom_ext (fun x => by simp) (Subsingleton.elim _ _)
  refine (algHomEquivSpec_comp (Algebra.TensorProduct.comm k R A : R ⊗[k] A →ₐ[k] A ⊗[k] R)
    (pointHom (subgroupPoints P.radical g * torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
      ((chartLeft R A).hom.toRingHom.toMonoidHom.comp t)))).symm.trans
      (congrArg algHomEquivSpec (AlgHom.ext fun h => ?_))
  refine Eq.trans (congrArg (Algebra.TensorProduct.comm k R A) ?_) (hδ h).symm
  rw [← ht]
  exact pointHom_mul _ _ h

include hc₀ hc₁ in
/-- **The bundle of a point of the unipotent radical has sections on the charts** that differ by the
product of this point and the transition of the torus bundle. -/
theorem exists_frame_of_isTransition {A : CommAlgCat.{u} k}
    {g : Points k (H ⧸ P.radical) (chartAlg X.hom (D.U₀ ⊓ D.U₁) ⊗[k] A)}
    {E : SchemeTorsor P.borelGroup (X ⊗ affineBase A)} {u : E.tot ⟶ F.tot}
    {x₀ : (c.frame A).piece₀ ⟶ E.tot} {x₁ : (c.frame A).piece₁ ⟶ E.tot}
    (hE : (c.frame A).IsTransition (borelProjection r) P.torusInclusion P.radicalInclusion E u x₀ x₁
      (radicalPoint ((chartFunctor (chartAlg X.hom (D.U₀ ⊓ D.U₁))).obj A) g))
    {G : SchemeTorsor P.ambientGroup (X ⊗ affineBase A)} {w : E.tot ⟶ G.tot}
    (hw : InducesGroupTorsor (𝟙 _) E G w) (W : Restriction (H := H) D ⟨A, G⟩)
    {γ : H →ₐ[k] A ⊗[k] D.toTwoChartCurve.A}
    (hγ : ∀ h, γ h = Algebra.TensorProduct.comm k (chartAlg X.hom (D.U₀ ⊓ D.U₁)) A
      (Algebra.TensorProduct.lift ((pointHom g).comp (Ideal.Quotient.mkₐ k P.radical))
        ((Algebra.TensorProduct.includeLeft.comp (AddMonoidAlgebra.lift k _ Λ c.point)).comp
          (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)) (fun _ _ ↦ .all _ _) (Coalgebra.comul h))) :
    ∃ F : W.family.Frame γ, algHomEquivSpec (F.over₀.restrictScalars k) ≫
      W.family.ι₀.specMap ≫ W.map₀ = chartSwap _ A ≫ (c.frame A).res₀ ≫ x₀ ≫ w := by
  have h {S : Over (Spec (CommRingCat.of k))} (x : S ⟶ E.tot) (b : S ⟶ P.borelGroup) :
      (lift x b ≫ E.act) ≫ w = lift (x ≫ w) (b ≫ P.borelInclusion) ≫ G.act := by
    rw [Category.assoc, hw.equivariant, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]
  refine exists_frame_of_sections c hc₀ hc₁ W (x₁ := x₁ ≫ w) ?_ ?_ ?_
    (chartSwap_transition g c.point hγ)
  · rw [Category.assoc, hw.comp_proj, Category.comp_id, hE.lift₀_proj]
  · rw [Category.assoc, hw.comp_proj, Category.comp_id, hE.lift₁_proj]
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) hE.transition).trans
      ((h _ _).trans ?_))
    rw [Category.assoc]

end SatakeTheory.CoarseFunctor
