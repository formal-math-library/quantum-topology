/-
Reductions of bundles as reductions of families on two charts.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Realisation
import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction

/-!
# Reductions of bundles as reductions of families on two charts

A map of torsors along a map of groups is a map of the families on the two charts of a cover that
are their restrictions.

## Main definitions

* `LanglandsSpectral.HomAlong.torsorMapAlong`: the map of torsors of a map of torsor algebras.
* `ClassicalLanglands.BunG.IsRealisationAlong`: a map of torsors and its restrictions to the charts.

## Main results

* `ClassicalLanglands.BunG.IsRealisation.exists_familyAlong`,
  `ClassicalLanglands.BunG.IsRealisation.exists_torsorMapAlong`: maps of torsors and of families
  along a map of groups correspond.
* `ClassicalLanglands.BunG.IsRealisationAlong.commutes_iff`: squares of maps of torsors commute
  when those of families do.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry WithConv
open ClassicalLanglands.Picard (TwoChartCover)
open BeilinsonDrinfeldGrassmannian (IsBaseChange)
open LanglandsSpectral (FamilyAlong TorsorMapAlong HomAlong)
open HopfAlgebra (AffineTorsor)
open scoped TensorProduct

namespace AlgebraicGeometry.SchemeTorsor

variable {k H H' A A' : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
  {ρ : RightComodule k H A} (hρ : ρ.IsAlgebraCoaction) {ρ' : RightComodule k H' A'}
  (hρ' : ρ'.IsAlgebraCoaction)

/-- A map of comodule algebras lies along a map of Hopf algebras exactly when the map of spectra
intertwines the actions along the map of groups. -/
theorem coact_comp_iff_specAct (π : H →ₐc[k] H') (f : A →ₐ[k] A') :
    (∀ a, ρ'.coact (f a) = Algebra.TensorProduct.map f (π : H →ₐ[k] H') (ρ.coact a)) ↔
      specAct hρ' ≫ algHomEquivSpec f =
        lift (fst _ _ ≫ algHomEquivSpec f) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫
          specAct hρ := by
  have e := lift_specAct hρ ((Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H').comp f)
    (toConv (Algebra.TensorProduct.includeRight.comp (π : H →ₐ[k] H')))
  rw [← cancel_epi (specTensorIso A' H').hom, specAct, Category.assoc, Iso.hom_inv_id_assoc,
    ← algHomEquivSpec_comp, comp_lift_assoc, specTensorIso_hom_fst_assoc,
    specTensorIso_hom_snd_assoc, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
  have h : ∀ z : A ⊗[k] H, Algebra.TensorProduct.map f (π : H →ₐ[k] H') z =
      Algebra.TensorProduct.productMap
        ((Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H').comp f)
        (Algebra.TensorProduct.includeRight.comp (π : H →ₐ[k] H')) z :=
    DFunLike.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp)
  refine Iff.trans ?_ (algHomEquivSpec.injective.eq_iff.symm.trans
    ⟨fun he ↦ he.trans e.symm, fun he ↦ he.trans e⟩)
  exact ⟨fun hf ↦ AlgHom.ext fun a ↦ (hf a).trans (h _), fun hf a ↦
    (DFunLike.congr_fun hf a).trans (h _).symm⟩

end AlgebraicGeometry.SchemeTorsor

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

namespace TorsorMapAlong

variable {Y Y' : Over (Spec (CommRingCat.of k))}

/-- A map of torsors along a map of groups restricts to base changes. -/
theorem exists_lift {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    {P' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}
    {Q' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y'} (w : TorsorMapAlong π P' P)
    {f : Y' ⟶ Y} {q : Q.tot ⟶ P.tot} {q' : Q'.tot ⟶ P'.tot} (h : IsBaseChange Q P f q)
    (h' : IsBaseChange Q' P' f q') :
    ∃ v : TorsorMapAlong π Q' Q, v.hom ≫ q = q' ≫ w.hom := by
  have hw : (q' ≫ w.hom) ≫ P.proj = Q'.proj ≫ f := by
    rw [Category.assoc, w.hom_proj, h'.isPullback.w]
  refine ⟨⟨h.isPullback.lift _ _ hw, IsPullback.lift_snd _ _ _ _, h.isPullback.hom_ext ?_ ?_⟩,
    IsPullback.lift_fst _ _ _ _⟩
  · simp only [Category.assoc, IsPullback.lift_fst, h.act, w.act_hom, comp_lift_assoc,
      lift_fst_assoc, lift_snd, reassoc_of% h'.act, lift_snd_assoc]
  · simp only [Category.assoc, IsPullback.lift_snd, Q.act_proj, lift_fst_assoc, Q'.act_proj]

end TorsorMapAlong

variable [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k H'] {B : Type u}
  [CommRing B] [Algebra k B] {T : AffineTorsor k H B} {U : AffineTorsor k H' B}

/-- A map of torsors on an affine scheme along a map of groups comes from a map of algebras. -/
theorem TorsorMapAlong.exists_homAlong (w : TorsorMapAlong π U.torsor T.torsor) :
    ∃ φ : HomAlong π (AlgHom.id k B) T U, algHomEquivSpec φ.toAlgHom = w.hom := by
  obtain ⟨g, hg⟩ : ∃ g : T →ₐ[k] U, algHomEquivSpec g = w.hom :=
    ⟨algHomEquivSpec.symm w.hom, Equiv.apply_symm_apply _ _⟩
  refine ⟨⟨g, (SchemeTorsor.coact_comp_iff_specAct T.isAlgebraCoaction U.isAlgebraCoaction π
    g).2 ?_, DFunLike.congr_fun (f := g.comp (IsScalarTower.toAlgHom k B T))
      (g := IsScalarTower.toAlgHom k B U) (algHomEquivSpec.injective ?_)⟩, hg⟩
  · rw [hg]
    exact w.act_hom
  · rw [algHomEquivSpec_comp, hg]
    exact w.hom_proj

/-- The map of torsors on an affine scheme of a map of algebras along a map of groups. -/
def HomAlong.torsorMapAlong (φ : HomAlong π (AlgHom.id k B) T U) :
    TorsorMapAlong π U.torsor T.torsor where
  hom := algHomEquivSpec φ.toAlgHom
  hom_proj := (algHomEquivSpec_comp _ _).symm.trans
    (congrArg algHomEquivSpec (AlgHom.ext φ.map_algebraMap))
  act_hom := (SchemeTorsor.coact_comp_iff_specAct T.isAlgebraCoaction U.isAlgebraCoaction π _).1
    φ.coact_apply

/-- A square of maps of algebras of torsors, two of them along a map of groups, commutes when that
of the torsors does after a base change. -/
theorem HomAlong.comp_eq_iff {B' : Type u} [CommRing B'] [Algebra k B'] {χ : B →ₐ[k] B'}
    {T' : AffineTorsor k H B'} {U' : AffineTorsor k H' B'} {Y : Over (Spec (CommRingCat.of k))}
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y} {q : T.torsor.tot ⟶ E.tot}
    (h : IsBaseChange T.torsor E j q) (r : HomAlong π (AlgHom.id k B) T U)
    (r' : HomAlong π (AlgHom.id k B') T' U') (φ : AffineTorsor.Hom χ T T')
    (ψ : AffineTorsor.Hom χ U U') :
    r'.toAlgHom.comp φ.toAlgHom = ψ.toAlgHom.comp r.toAlgHom ↔
      r'.torsorMapAlong.hom ≫ φ.specMap ≫ q = ψ.specMap ≫ r.torsorMapAlong.hom ≫ q := by
  have e : r'.toAlgHom.comp φ.toAlgHom = ψ.toAlgHom.comp r.toAlgHom ↔
      r'.torsorMapAlong.hom ≫ φ.specMap = ψ.specMap ≫ r.torsorMapAlong.hom :=
    ⟨fun e ↦ (algHomEquivSpec_comp _ _).symm.trans
      ((congrArg _ e).trans (algHomEquivSpec_comp _ _)), fun e ↦ algHomEquivSpec.injective
        ((algHomEquivSpec_comp _ _).trans (e.trans (algHomEquivSpec_comp _ _).symm))⟩
  refine e.trans ⟨fun e ↦ by rw [reassoc_of% e], fun e ↦ h.isPullback.hom_ext (by simpa using e) ?_⟩
  rw [Category.assoc, φ.isBaseChange.isPullback.w, reassoc_of% r'.torsorMapAlong.hom_proj,
    Category.assoc, r.torsorMapAlong.hom_proj, ψ.isBaseChange.isPullback.w]

end LanglandsSpectral

namespace ClassicalLanglands.BunG

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FinitePresentation k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R : Type u} [CommRing R]
  [Algebra k R]
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {T : TwoChartTorsor H C.toTwoChartCurve R} {U : TwoChartTorsor H' C.toTwoChartCurve R}
  {q₀ : T.P₀.torsor.tot ⟶ E.tot} {q₁ : T.P₁.torsor.tot ⟶ E.tot}
  {z₀ : U.P₀.torsor.tot ⟶ Z.tot} {z₁ : U.P₁.torsor.tot ⟶ Z.tot}

variable (q₀ q₁ z₀ z₁) in
/-- The restriction of a map of torsors along a map of groups to the two charts. -/
structure IsRealisationAlong (z : TorsorMapAlong π Z E) (r : FamilyAlong π T U) : Prop where
  comm₀ : (algHomEquivSpec r.hom₀.toAlgHom : U.P₀.torsor.tot ⟶ T.P₀.torsor.tot) ≫ q₀ =
    z₀ ≫ z.hom
  comm₁ : (algHomEquivSpec r.hom₁.toAlgHom : U.P₁.torsor.tot ⟶ T.P₁.torsor.tot) ≫ q₁ =
    z₁ ≫ z.hom

/-- **Reductions of bundles restrict to reductions of families.** -/
theorem IsRealisation.exists_familyAlong (h : IsRealisation E T q₀ q₁)
    (h' : IsRealisation Z U z₀ z₁) (z : TorsorMapAlong π Z E) :
    ∃ r : FamilyAlong π T U, IsRealisationAlong q₀ q₁ z₀ z₁ z r := by
  obtain ⟨v₀, hv₀⟩ := z.exists_lift h.isBaseChange₀ h'.isBaseChange₀
  obtain ⟨v₁, hv₁⟩ := z.exists_lift h.isBaseChange₁ h'.isBaseChange₁
  obtain ⟨v, hv⟩ := v₀.exists_lift T.ι₀.isBaseChange U.ι₀.isBaseChange
  have hv' : v.hom ≫ T.ι₁.specMap = U.ι₁.specMap ≫ v₁.hom := by
    refine h.isBaseChange₁.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, ← h.comm, reassoc_of% hv, hv₀, Category.assoc, hv₁,
        reassoc_of% h'.comm]
    · rw [Category.assoc, T.ι₁.isBaseChange.isPullback.w, reassoc_of% v.hom_proj,
        Category.assoc, v₁.hom_proj, U.ι₁.isBaseChange.isPullback.w]
  obtain ⟨r₀, hr₀⟩ := v₀.exists_homAlong
  obtain ⟨r₁, hr₁⟩ := v₁.exists_homAlong
  obtain ⟨r, hr⟩ := v.exists_homAlong
  refine ⟨⟨r₀, r₁, r, algHomEquivSpec.injective ?_, algHomEquivSpec.injective ?_⟩,
    ⟨hr₀ ▸ hv₀, hr₁ ▸ hv₁⟩⟩
  · rw [algHomEquivSpec_comp, algHomEquivSpec_comp, hr, hr₀]
    exact hv
  · rw [algHomEquivSpec_comp, algHomEquivSpec_comp, hr, hr₁]
    exact hv'

/-- **Reductions of families are those of reductions of bundles.** -/
theorem IsRealisation.exists_torsorMapAlong (h : IsRealisation E T q₀ q₁)
    (h' : IsRealisation Z U z₀ z₁) (r : FamilyAlong π T U) :
    ∃ z : TorsorMapAlong π Z E, IsRealisationAlong q₀ q₁ z₀ z₁ z r := by
  let v₀ := r.hom₀.torsorMapAlong
  let v₁ := r.hom₁.torsorMapAlong
  have e₀ : r.hom.torsorMapAlong.hom ≫ T.ι₀.specMap = U.ι₀.specMap ≫ v₀.hom :=
    (algHomEquivSpec_comp _ _).symm.trans ((congrArg _ r.comm₀).trans (algHomEquivSpec_comp _ _))
  have e₁ : r.hom.torsorMapAlong.hom ≫ T.ι₁.specMap = U.ι₁.specMap ≫ v₁.hom :=
    (algHomEquivSpec_comp _ _).symm.trans ((congrArg _ r.comm₁).trans (algHomEquivSpec_comp _ _))
  have hp := h'.isBaseChange₀.isOpenPair h'.isBaseChange₁ (C.isOpenPair_chart R)
  obtain ⟨g, hg₀, hg₁⟩ := hp.exists_desc (h'.isBaseChange₀.isPullback_inter h'.isBaseChange₁
    U.ι₀.isBaseChange U.ι₁.isBaseChange (C.isPullback_chart R) h'.comm) (v₀.hom ≫ q₀) (v₁.hom ≫ q₁)
    (by rw [← reassoc_of% e₀, h.comm, reassoc_of% e₁])
  refine ⟨⟨g, hp.hom_ext ?_ ?_, (hp.of_isPullback (isPullback_map_fst z₀ _)
    (isPullback_map_fst z₁ _)).hom_ext ?_ ?_⟩, ⟨hg₀.symm, hg₁.symm⟩⟩
  · rw [reassoc_of% hg₀, h.isBaseChange₀.isPullback.w, reassoc_of% v₀.hom_proj,
      h'.isBaseChange₀.isPullback.w]
  · rw [reassoc_of% hg₁, h.isBaseChange₁.isPullback.w, reassoc_of% v₁.hom_proj,
      h'.isBaseChange₁.isPullback.w]
  · rw [← reassoc_of% h'.isBaseChange₀.act, hg₀, reassoc_of% v₀.act_hom, h.isBaseChange₀.act]
    simp [comp_lift_assoc, hg₀]
  · rw [← reassoc_of% h'.isBaseChange₁.act, hg₁, reassoc_of% v₁.act_hom, h.isBaseChange₁.act]
    simp [comp_lift_assoc, hg₁]

variable {R' : Type u} [CommRing R'] [Algebra k R']
  {E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
  {Z' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
  {T' : TwoChartTorsor H C.toTwoChartCurve R'} {U' : TwoChartTorsor H' C.toTwoChartCurve R'}
  {q₀' : T'.P₀.torsor.tot ⟶ E'.tot} {q₁' : T'.P₁.torsor.tot ⟶ E'.tot}
  {z₀' : U'.P₀.torsor.tot ⟶ Z'.tot} {z₁' : U'.P₁.torsor.tot ⟶ Z'.tot} {f : R →ₐ[k] R'}
  {z : TorsorMapAlong π Z E} {z' : TorsorMapAlong π Z' E'} {r : FamilyAlong π T U}
  {r' : FamilyAlong π T' U'}

/-- **Maps of bundles that commute with reductions** are maps of families that do so. -/
theorem IsRealisationAlong.commutes_iff (hE : IsRealisation E T q₀ q₁)
    (hZ' : IsRealisation Z' U' z₀' z₁') (h : IsRealisationAlong q₀ q₁ z₀ z₁ z r)
    (h' : IsRealisationAlong q₀' q₁' z₀' z₁' z' r') {m : E'.tot ⟶ E.tot} {n : Z'.tot ⟶ Z.tot}
    {φ : TwoChartTorsor.Hom f T T'} {ψ : TwoChartTorsor.Hom f U U'}
    (h₀ : φ.hom₀.specMap ≫ q₀ = q₀' ≫ m) (h₁ : φ.hom₁.specMap ≫ q₁ = q₁' ≫ m)
    (k₀ : ψ.hom₀.specMap ≫ z₀ = z₀' ≫ n) (k₁ : ψ.hom₁.specMap ≫ z₁ = z₁' ≫ n) :
    r.Commutes r' φ ψ ↔ n ≫ z.hom = z'.hom ≫ m := by
  have e₀ := HomAlong.comp_eq_iff hE.isBaseChange₀ r.hom₀ r'.hom₀ φ.hom₀ ψ.hom₀
  have e₁ := HomAlong.comp_eq_iff hE.isBaseChange₁ r.hom₁ r'.hom₁ φ.hom₁ ψ.hom₁
  rw [h₀, show r.hom₀.torsorMapAlong.hom ≫ q₀ = _ from h.comm₀, reassoc_of% k₀,
    reassoc_of% show r'.hom₀.torsorMapAlong.hom ≫ q₀' = _ from h'.comm₀] at e₀
  rw [h₁, show r.hom₁.torsorMapAlong.hom ≫ q₁ = _ from h.comm₁, reassoc_of% k₁,
    reassoc_of% show r'.hom₁.torsorMapAlong.hom ≫ q₁' = _ from h'.comm₁] at e₁
  refine ⟨fun hc ↦ (hZ'.isBaseChange₀.isOpenPair hZ'.isBaseChange₁
    (C.isOpenPair_chart R')).hom_ext (e₀.1 hc.comp₀).symm (e₁.1 hc.comp₁).symm, fun e ↦ ?_⟩
  have c₀ := e₀.2 (by rw [e])
  refine ⟨c₀, e₁.2 (by rw [e]), LanglandsSpectral.algHom_ext_of_hom T.ι₀ (fun b ↦ ?_) ?_⟩
  · simp [φ.map_algebraMap, ψ.map_algebraMap, r.hom.map_algebraMap, r'.hom.map_algebraMap]
  · rw [AlgHom.comp_assoc, φ.comm₀, ← AlgHom.comp_assoc, r'.comm₀, AlgHom.comp_assoc,
      AlgHom.comp_assoc, r.comm₀, ← AlgHom.comp_assoc ψ.map, ψ.comm₀, AlgHom.comp_assoc]
    exact congrArg _ c₀

end ClassicalLanglands.BunG

end
