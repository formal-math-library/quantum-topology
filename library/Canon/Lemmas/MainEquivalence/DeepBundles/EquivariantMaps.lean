import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Realisation
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalFamily

/-!
# Equivariant maps of torsors along a homomorphism of groups, on two charts

On a curve with two affine charts the maps of torsors that are equivariant along a homomorphism of
groups are given by their restrictions to the charts.

## Main results

* `BeilinsonDrinfeldGrassmannian.IsBaseChange.exists_desc_along`: equivariant maps glue.
* `LanglandsSpectral.exists_familyHomAlong`: they restrict to the charts.
* `LanglandsSpectral.exists_equivariant_of_familyHomAlong`: every map on the charts is such a
  restriction.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open BeilinsonDrinfeldGrassmannian (IsBaseChange)

namespace BeilinsonDrinfeldGrassmannian

/-- **Equivariant maps along a homomorphism of groups glue along an open pair of the base.** -/
theorem IsBaseChange.exists_desc_along {S : Scheme.{u}} {G G' : Over S} [GrpObj G] [GrpObj G']
    (π : G ⟶ G') {Y Y' V₁ V₂ D : Over S} {P : SchemeTorsor G Y} {Q : SchemeTorsor G' Y'}
    {g : Y ⟶ Y'} {P₁ : SchemeTorsor G V₁} {P₂ : SchemeTorsor G V₂} {R : SchemeTorsor G D}
    {j₁ : V₁ ⟶ Y} {j₂ : V₂ ⟶ Y} {i₁ : D ⟶ V₁} {i₂ : D ⟶ V₂} {q₁ : P₁.tot ⟶ P.tot}
    {q₂ : P₂.tot ⟶ P.tot} {a : R.tot ⟶ P₁.tot} {b : R.tot ⟶ P₂.tot}
    (h₁ : IsBaseChange P₁ P j₁ q₁) (h₂ : IsBaseChange P₂ P j₂ q₂)
    (ha : IsBaseChange R P₁ i₁ a) (hb : IsBaseChange R P₂ i₂ b) (hD : IsPullback i₁ i₂ j₁ j₂)
    (w : a ≫ q₁ = b ≫ q₂) (hV : IsOpenPair j₁ j₂) (f₁ : P₁.tot ⟶ Q.tot) (f₂ : P₂.tot ⟶ Q.tot)
    (hp₁ : f₁ ≫ Q.proj = P₁.proj ≫ j₁ ≫ g) (hp₂ : f₂ ≫ Q.proj = P₂.proj ≫ j₂ ≫ g)
    (he₁ : P₁.act ≫ f₁ = lift (fst _ _ ≫ f₁) (snd _ _ ≫ π) ≫ Q.act)
    (he₂ : P₂.act ≫ f₂ = lift (fst _ _ ≫ f₂) (snd _ _ ≫ π) ≫ Q.act)
    (wf : a ≫ f₁ = b ≫ f₂) :
    ∃ f : P.tot ⟶ Q.tot, f ≫ Q.proj = P.proj ≫ g ∧
      P.act ≫ f = lift (fst _ _ ≫ f) (snd _ _ ≫ π) ≫ Q.act ∧ q₁ ≫ f = f₁ ∧ q₂ ≫ f = f₂ := by
  have hp := h₁.isOpenPair h₂ hV
  obtain ⟨f, hf₁, hf₂⟩ := hp.exists_desc (h₁.isPullback_inter h₂ ha hb hD w) f₁ f₂ wf
  have hpG : IsOpenPair (lift (fst P₁.tot G ≫ q₁) (snd P₁.tot G))
      (lift (fst P₂.tot G ≫ q₂) (snd P₂.tot G)) :=
    hp.of_isPullback (isPullback_map_fst q₁ G) (isPullback_map_fst q₂ G)
  refine ⟨f, hp.hom_ext ?_ ?_, hpG.hom_ext ?_ ?_, hf₁, hf₂⟩
  · rw [reassoc_of% hf₁, hp₁, reassoc_of% h₁.isPullback.w]
  · rw [reassoc_of% hf₂, hp₂, reassoc_of% h₂.isPullback.w]
  · rw [← Category.assoc, ← h₁.act, Category.assoc, hf₁, he₁, comp_lift_assoc]
    simp [hf₁]
  · rw [← Category.assoc, ← h₂.act, Category.assoc, hf₂, he₂, comp_lift_assoc]
    simp [hf₂]

end BeilinsonDrinfeldGrassmannian

namespace LanglandsSpectral

section

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {r : L →ₐc[k] H} {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]

/-- Equivariant maps along a map of groups restrict to affine schemes. -/
theorem existsUnique_homAlong {Y Y' : Over (Spec (CommRingCat.of k))}
    {E : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k))) Y}
    {E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'} {f : Y' ⟶ Y}
    {q : E'.tot ⟶ E.tot} (hq : q ≫ E.proj = E'.proj ≫ f)
    (ha : E'.act ≫ q =
      lift (fst _ _ ≫ q) (snd _ _ ≫ algHomEquivSpec (r : L →ₐ[k] H)) ≫ E.act)
    {ψ : B →ₐ[k] B'} {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y}
    {j' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ Y'} (hj : j' ≫ f = algHomEquivSpec ψ ≫ j)
    {V : AffineTorsor k L B} {T : AffineTorsor k H B'} {p : V.torsor.tot ⟶ E.tot}
    {p' : T.torsor.tot ⟶ E'.tot} (h : IsBaseChange V.torsor E j p)
    (h' : IsBaseChange T.torsor E' j' p') :
    ∃! κ : HomAlong r ψ V T, κ.specMap ≫ p = p' ≫ q := by
  let l : T.torsor.tot ⟶ V.torsor.tot := h.isPullback.lift (p' ≫ q)
    (T.torsor.proj ≫ algHomEquivSpec ψ) (by
      rw [Category.assoc, hq, Category.assoc, ← hj, reassoc_of% h'.isPullback.w])
  have hl : l ≫ p = p' ≫ q := h.isPullback.lift_fst _ _ _
  have hl' : l ≫ V.torsor.proj = T.torsor.proj ≫ algHomEquivSpec ψ := h.isPullback.lift_snd _ _ _
  obtain ⟨κ, hκ⟩ := exists_specMap_eq (π := r) l hl' (h.isPullback.hom_ext (by
      rw [Category.assoc, hl, reassoc_of% h'.act, ha, Category.assoc, h.act, comp_lift_assoc,
        comp_lift_assoc]
      simp [hl]) (by
      rw [Category.assoc, hl', Category.assoc, V.torsor.act_proj, lift_fst_assoc, Category.assoc,
        hl', ← Category.assoc, T.torsor.act_proj, Category.assoc]))
  have hκ' : κ.specMap ≫ p = p' ≫ q := (congrArg (· ≫ p) hκ).trans hl
  exact ⟨κ, hκ', fun κ' h' ↦ HomAlong.ext (algHomEquivSpec.injective
    (h.isPullback.hom_ext (h'.trans hκ'.symm) (κ'.specMap_proj.trans κ.specMap_proj.symm)))⟩

omit [Algebra.FinitePresentation k H] in
/-- Points of an affine restriction of a torsor are determined by their images in the torsor and in
the base. -/
theorem algHom_eq_of_isBaseChange {Y : Over (Spec (CommRingCat.of k))}
    {E : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k))) Y}
    {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y} {V : AffineTorsor k L B}
    {p : V.torsor.tot ⟶ E.tot} (h : IsBaseChange V.torsor E j p) {x y : V.A →ₐ[k] B'}
    (hb : ∀ a, x (algebraMap B V.A a) = y (algebraMap B V.A a))
    (hp : algHomEquivSpec x ≫ p = algHomEquivSpec y ≫ p) : x = y := by
  refine algHomEquivSpec.injective (h.isPullback.hom_ext hp ?_)
  exact (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec (AlgHom.ext hb)).trans
    (algHomEquivSpec_comp _ _))

end

open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)

variable {k H L : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {r : L →ₐc[k] H} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {f : R →ₐ[k] R'}
  {E : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
  {T : TwoChartTorsor L C.toTwoChartCurve R} {T' : TwoChartTorsor H C.toTwoChartCurve R'}
  {q₀ : T.P₀.torsor.tot ⟶ E.tot} {q₁ : T.P₁.torsor.tot ⟶ E.tot}
  {q₀' : T'.P₀.torsor.tot ⟶ E'.tot} {q₁' : T'.P₁.torsor.tot ⟶ E'.tot}

/-- **Equivariant maps along a homomorphism of groups restrict to the charts.** -/
theorem exists_familyHomAlong (h : IsRealisation E T q₀ q₁) (h' : IsRealisation E' T' q₀' q₁')
    {t : E'.tot ⟶ E.tot} (ht : t ≫ E.proj = E'.proj ≫ X ◁ algHomEquivSpec f)
    (ha : E'.act ≫ t =
      lift (fst _ _ ≫ t) (snd _ _ ≫ algHomEquivSpec (r : L →ₐ[k] H)) ≫ E.act) :
    ∃ κ : FamilyHomAlong r f T T',
      κ.hom₀.specMap ≫ q₀ = q₀' ≫ t ∧ κ.hom₁.specMap ≫ q₁ = q₁' ≫ t := by
  obtain ⟨κ₀, h₀, -⟩ := existsUnique_homAlong ht ha (C.map_chart₀ f).symm
    h.isBaseChange₀ h'.isBaseChange₀
  obtain ⟨κ₁, h₁, -⟩ := existsUnique_homAlong ht ha (C.map_chart₁ f).symm
    h.isBaseChange₁ h'.isBaseChange₁
  obtain ⟨κ, hκ, -⟩ := existsUnique_homAlong ht ha
    (ψ := Algebra.TensorProduct.map f (AlgHom.id k C.toTwoChartCurve.A)) (by
      rw [Category.assoc, ← C.map_chart₀, ← algHomEquivSpec_comp_assoc,
        ← algHomEquivSpec_comp_assoc, IsRealisation.map_res])
    (T.ι₀.isBaseChange.comp h.isBaseChange₀) (T'.ι₀.isBaseChange.comp h'.isBaseChange₀)
  have e {A₀ A₁ A₂ : Type u} [CommRing A₀] [Algebra k A₀] [CommRing A₁] [Algebra k A₁] [CommRing A₂]
      [Algebra k A₂] (u : A₁ →ₐ[k] A₂) (v : A₀ →ₐ[k] A₁) {Z : Over (Spec (CommRingCat.of k))}
      (p : (Spec (.of A₀)).asOver (Spec (.of k)) ⟶ Z) :
      algHomEquivSpec (u.comp v) ≫ p = algHomEquivSpec u ≫ algHomEquivSpec v ≫ p :=
    algHomEquivSpec_comp_assoc _ _ _
  refine ⟨⟨κ₀, κ₁, κ, algHom_eq_of_isBaseChange h.isBaseChange₀ (fun a ↦ ?_) ?_,
    algHom_eq_of_isBaseChange h.isBaseChange₁ (fun a ↦ ?_) ?_⟩, h₀, h₁⟩
  · rw [AlgHom.comp_apply, T.ι₀.map_algebraMap, κ.map_algebraMap, AlgHom.comp_apply,
      κ₀.map_algebraMap, T'.ι₀.map_algebraMap]
    exact congrArg _ (TwoChartTorsor.map_res C.toTwoChartCurve.i₀ f a)
  · exact (e _ _ _).trans (hκ.trans ((Category.assoc _ _ _).trans
      ((congrArg (T'.ι₀.specMap ≫ ·) h₀.symm).trans (e _ _ _).symm)))
  · rw [AlgHom.comp_apply, T.ι₁.map_algebraMap, κ.map_algebraMap, AlgHom.comp_apply,
      κ₁.map_algebraMap, T'.ι₁.map_algebraMap]
    exact congrArg _ (TwoChartTorsor.map_res C.toTwoChartCurve.i₁ f a)
  · exact (e _ _ _).trans ((congrArg (κ.specMap ≫ ·) h.comm.symm).trans (hκ.trans
      ((congrArg (· ≫ t) h'.comm).trans ((Category.assoc _ _ _).trans
        ((congrArg (T'.ι₁.specMap ≫ ·) h₁.symm).trans (e _ _ _).symm)))))

/-- **Maps of families along a homomorphism of groups glue to equivariant maps.** -/
theorem exists_equivariant_of_familyHomAlong (h : IsRealisation E T q₀ q₁)
    (h' : IsRealisation E' T' q₀' q₁') (κ : FamilyHomAlong r f T T') :
    ∃ t : E'.tot ⟶ E.tot, t ≫ E.proj = E'.proj ≫ X ◁ algHomEquivSpec f ∧
      E'.act ≫ t = lift (fst _ _ ≫ t) (snd _ _ ≫ algHomEquivSpec (r : L →ₐ[k] H)) ≫ E.act ∧
      q₀' ≫ t = κ.hom₀.specMap ≫ q₀ ∧ q₁' ≫ t = κ.hom₁.specMap ≫ q₁ := by
  refine IsBaseChange.exists_desc_along (algHomEquivSpec (r : L →ₐ[k] H)) h'.isBaseChange₀
    h'.isBaseChange₁ T'.ι₀.isBaseChange T'.ι₁.isBaseChange (C.isPullback_chart R') h'.comm
    (C.isOpenPair_chart R') (κ.hom₀.specMap ≫ q₀) (κ.hom₁.specMap ≫ q₁) ?_ ?_ ?_ ?_ ?_
  · rw [Category.assoc, h.isBaseChange₀.isPullback.w, reassoc_of% κ.hom₀.specMap_proj, C.map_chart₀]
  · rw [Category.assoc, h.isBaseChange₁.isPullback.w, reassoc_of% κ.hom₁.specMap_proj, C.map_chart₁]
  · rw [reassoc_of% κ.hom₀.act_specMap, h.isBaseChange₀.act, comp_lift_assoc]
    simp
  · rw [reassoc_of% κ.hom₁.act_specMap, h.isBaseChange₁.act, comp_lift_assoc]
    simp
  · have e₀ : κ.hom.specMap ≫ T.ι₀.specMap = T'.ι₀.specMap ≫ κ.hom₀.specMap :=
      (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec κ.comm₀).trans
        (algHomEquivSpec_comp _ _))
    have e₁ : κ.hom.specMap ≫ T.ι₁.specMap = T'.ι₁.specMap ≫ κ.hom₁.specMap :=
      (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec κ.comm₁).trans
        (algHomEquivSpec_comp _ _))
    rw [← reassoc_of% e₀, h.comm, reassoc_of% e₁]

end LanglandsSpectral
