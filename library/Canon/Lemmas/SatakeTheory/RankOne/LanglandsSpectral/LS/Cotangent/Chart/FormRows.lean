import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.FormValues
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.NeighbourhoodRows
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.SectionRowsMaps

/-!
# Rows of one-forms on a chart of the first neighbourhood

Let `T` be the algebra of a torsor over a chart `j₀` and `T₁` that of its inverse image over a chart
of the first neighbourhood, an algebra over the dual numbers.  The one-forms with values in an
associated bundle are the rows of `T₁` killed on the diagonal, so the multiples of `ε` of the rows
of `T`.

## Main definitions

* `LanglandsSpectral.formRows`: the rows of a one-form.

## Main results

* `LanglandsSpectral.exists_formsEquiv`: one-forms are rows of the torsor.
* `LanglandsSpectral.formRows_covariantDerivative`, `LanglandsSpectral.formRows_map`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace Opposite
  AlgebraicGeometry TrivSqZeroExt BeilinsonDrinfeldGrassmannian
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag
  preimage_firstSnd_whisker)
open AlgebraicGeometry.SchemeTorsor (ConnectionAlongFst MapOver pullSection)
open HopfAlgebra (AffineTorsor)

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X Z : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ Z)}
  {A : CommRingCat.{u}} {sA : Z.left ⟶ Spec A}
  {B₁ : Type u} [CommRing B₁] [Algebra k B₁] {T₁ : AffineTorsor k H B₁}
  {j₁ : (Spec (.of B₁)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ Z}
  {q₁ : (Spec (.of T₁)).asOver (Spec (.of k)) ⟶ (P.pullback (firstFst X ▷ Z)).tot}
  (hq₁ : BeilinsonDrinfeldGrassmannian.IsBaseChange T₁.torsor (P.pullback (firstFst X ▷ Z)) j₁ q₁)
  {W : (X ⊗ Z).left.Opens}
  (hU₁ : ∀ x, j₁.left x ∈ (firstFst X ▷ Z).left ⁻¹ᵁ W)
  {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V)

variable (sA) in
/-- The rows of a one-form on a chart of the neighbourhood. -/
def formRows : ((ConnectionAlongFst.oneForms P sA V).obj.obj (op W) : ModuleCat.{u} A) →+
    T₁.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i) :=
  (bundleRows hq₁ hU₁ b).comp (formValueMap P sA V W)

/-- The rows of one-forms are injective. -/
theorem formRows_injective (ho₁ : IsOpenImmersion j₁.left)
    (hr₁ : (firstFst X ▷ Z).left ⁻¹ᵁ W ≤ j₁.left.opensRange) :
    Function.Injective (formRows sA hq₁ hU₁ b) :=
  (bijective_bundleRows hq₁ hU₁ b ho₁ hr₁).1.comp (formValueMap_injective sA V W)

/-- Constants act on rows of one-forms through their value in the chart. -/
theorem formRows_smul (a : A)
    (x : ((ConnectionAlongFst.oneForms P sA V).obj.obj (op W) : ModuleCat.{u} A)) :
    formRows sA hq₁ hU₁ b (a • x) =
      chartFunction j₁ hU₁ ((firstFst X ▷ Z).left.appLE W _ le_rfl (bundleConstant sA W a)) •
        formRows sA hq₁ hU₁ b x :=
  (congrArg (bundleRows hq₁ hU₁ b) (formValueMap_smul sA V a x)).trans
    (bundleRows_smul hq₁ hU₁ b _ _)

/-- Rows of one-forms restrict by maps of algebras. -/
theorem formRows_map {B₁' : Type u} [CommRing B₁'] [Algebra k B₁'] {φ : B₁ →ₐ[k] B₁'}
    {T₁' : AffineTorsor k H B₁'}
    {j₁' : (Spec (.of B₁')).asOver (Spec (.of k)) ⟶ firstOver X ⊗ Z}
    {q₁' : (Spec (.of T₁')).asOver (Spec (.of k)) ⟶ (P.pullback (firstFst X ▷ Z)).tot}
    (hq₁' : BeilinsonDrinfeldGrassmannian.IsBaseChange T₁'.torsor (P.pullback (firstFst X ▷ Z)) j₁'
      q₁')
    {W' : (X ⊗ Z).left.Opens} (hU₁' : ∀ x, j₁'.left x ∈ (firstFst X ▷ Z).left ⁻¹ᵁ W')
    (F : AffineTorsor.Hom φ T₁ T₁') (hF : F.specMap ≫ q₁ = q₁') (h : W' ≤ W)
    (x : ((ConnectionAlongFst.oneForms P sA V).obj.obj (op W) : ModuleCat.{u} A)) :
    formRows sA hq₁' hU₁' b
        (((ConnectionAlongFst.oneForms P sA V).obj.map (homOfLE h).op).hom x) =
      F.mapRows (formRows sA hq₁ hU₁ b x) :=
  (congrArg (bundleRows hq₁' hU₁' b) (formValueMap_map sA V h x)).trans
    (bundleRows_map hq₁ hU₁ b hq₁' hU₁' F hF _ _)

variable {B : Type u} [CommRing B] [Algebra k B] {T : AffineTorsor k H B}
  {j₀ : (Spec (.of B)).asOver (Spec (.of k)) ⟶ X ⊗ Z}
  {q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot}
  (hq : BeilinsonDrinfeldGrassmannian.IsBaseChange T.torsor P j₀ q)

/-- Inside a chart of the neighbourhood the diagonal is the chart. -/
theorem mem_preimage_firstDiag (hU : ∀ x, j₀.left x ∈ W)
    (x : ((Spec (.of B)).asOver (Spec (.of k))).left) :
    j₀.left x ∈ (firstDiag X ▷ Z).left ⁻¹ᵁ (firstFst X ▷ Z).left ⁻¹ᵁ W :=
  (preimage_preimage_eq_of_comp_eq_id SchemeTorsor.firstDiag_whisker_fst W).ge (hU x)

include hq in
/-- The rows of one-forms vanish on the diagonal. -/
theorem mapRows_formRows (hU : ∀ x, j₀.left x ∈ W) {ε : B₁ →ₐ[k] B}
    {f₀ : AffineTorsor.Hom ε T₁ T}
    (hf₀ : f₀.specMap ≫ q₁ = q ≫ (ConnectionAlongFst.onDiagonal P).hom)
    (x : ((ConnectionAlongFst.oneForms P sA V).obj.obj (op W) : ModuleCat.{u} A)) :
    f₀.mapRows (formRows sA hq₁ hU₁ b x) = 0 :=
  ((bundleRows_pullSection_preimage hq₁ hU₁ b hq (ConnectionAlongFst.onDiagonal P) f₀ hf₀
      (mem_preimage_firstDiag hU) _).symm.trans
    (congrArg (bundleRows hq (mem_preimage_firstDiag hU) b)
      (pullSection_onDiagonal_formValueMap sA V x))).trans (map_zero _)

include hq in
/-- Rows killed on the diagonal are rows of one-forms. -/
theorem exists_formRows_eq (hU : ∀ x, j₀.left x ∈ W) (ho : IsOpenImmersion j₀.left)
    (hr : W ≤ j₀.left.opensRange) (ho₁ : IsOpenImmersion j₁.left)
    (hr₁ : (firstFst X ▷ Z).left ⁻¹ᵁ W ≤ j₁.left.opensRange) {ε : B₁ →ₐ[k] B}
    {f₀ : AffineTorsor.Hom ε T₁ T}
    (hf₀ : f₀.specMap ≫ q₁ = q ≫ (ConnectionAlongFst.onDiagonal P).hom)
    {y : T₁.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)}
    (hy : f₀.mapRows y = 0) : ∃ x, formRows sA hq₁ hU₁ b x = y := by
  obtain ⟨z, hz⟩ := (bijective_bundleRows hq₁ hU₁ b ho₁ hr₁).2 y
  have hzero : pullSection (ConnectionAlongFst.onDiagonal P) V z = 0 := by
    refine (bijective_bundleRows hq (mem_preimage_firstDiag hU) b ho
      ((preimage_preimage_eq_of_comp_eq_id SchemeTorsor.firstDiag_whisker_fst W).le.trans hr)).1 ?_
    rw [bundleRows_pullSection_preimage hq₁ hU₁ b hq (ConnectionAlongFst.onDiagonal P) f₀ hf₀
      (mem_preimage_firstDiag hU) z, hz, hy, map_zero]
  obtain ⟨x, hx⟩ := exists_formValueMap_eq sA V z hzero
  exact ⟨x, (congrArg (bundleRows hq₁ hU₁ b) hx).trans hz⟩

/-- The rows of the covariant derivative. -/
theorem formRows_covariantDerivative (C : P.ConnectionAlongFst) (hU : ∀ x, j₀.left x ∈ W)
    {ι φ : B →ₐ[k] B₁} {f₁ : AffineTorsor.Hom ι T T₁} {f₂ : AffineTorsor.Hom φ T T₁}
    (hf₁ : f₁.specMap ≫ q = q₁ ≫ P.pullbackFst _) (hf₂ : f₂.specMap ≫ q = q₁ ≫ C.transport.hom)
    (s : (((ConnectionAlongFst.scalars sA).obj (P.associatedBundle V)).obj.obj (op W) :
      ModuleCat.{u} A)) :
    formRows sA hq₁ hU₁ b (((C.covariantDerivative sA V).hom.app (op W)).hom s) =
      f₂.mapRows (bundleRows hq hU b (sectionValueMap P sA V W s)) -
        f₁.mapRows (bundleRows hq hU b (sectionValueMap P sA V W s)) :=
  ((congrArg (bundleRows hq₁ hU₁ b) (formValueMap_covariantDerivative sA V C s)).trans
    (map_sub _ _ _)).trans (congrArg₂ (· - ·)
      (bundleRows_pullSection hq hU b hq₁ C.transport f₂ hf₂ hU₁ (preimage_firstSnd_whisker _)
        (sectionValueMap P sA V W s))
      (bundleRows_pullSection_preimage hq hU b hq₁ (MapOver.ofPullback P _) f₁ hf₁ hU₁
        (sectionValueMap P sA V W s)))

section DualNumber

variable {T₂ : AffineTorsor k H (DualNumber B)}
  {j₂ : (Spec (.of (DualNumber B))).asOver (Spec (.of k)) ⟶ firstOver X ⊗ Z}
  {q₂ : (Spec (.of T₂)).asOver (Spec (.of k)) ⟶ (P.pullback (firstFst X ▷ Z)).tot}
  (hq₂ : BeilinsonDrinfeldGrassmannian.IsBaseChange T₂.torsor (P.pullback (firstFst X ▷ Z)) j₂ q₂)
  (hU₂ : ∀ x, j₂.left x ∈ (firstFst X ▷ Z).left ⁻¹ᵁ W)

include hq in
/-- Rows of one-forms are the multiples of `ε` of the rows of the torsor. -/
theorem exists_formRows_eq_smul (hU : ∀ x, j₀.left x ∈ W)
    {f₁ : AffineTorsor.Hom (inlAlgHom k B B) T T₂}
    {f₀ : AffineTorsor.Hom (fstHom k B B) T₂ T}
    (hf₀ : f₀.specMap ≫ q₂ = q ≫ (ConnectionAlongFst.onDiagonal P).hom)
    (hf₀₁ : ∀ a, f₀.toAlgHom (f₁.toAlgHom a) = a)
    (x : ((ConnectionAlongFst.oneForms P sA V).obj.obj (op W) : ModuleCat.{u} A)) :
    ∃ v, formRows sA hq₂ hU₂ b x = (-inr 1 : DualNumber B) • f₁.mapRows v :=
  exists_eq_neg_inr_smul_mapRows f₁ (FDComod.isComatrix_coeff V b).transpose_antipode hf₀₁
    (mapRows_formRows hq₂ hU₂ b hq hU hf₀ x)

include hq in
/-- **One-forms on a chart are the rows of the torsor.** -/
theorem exists_formsEquiv (hU : ∀ x, j₀.left x ∈ W) (ho : IsOpenImmersion j₀.left)
    (hr : W ≤ j₀.left.opensRange) (ho₂ : IsOpenImmersion j₂.left)
    (hr₂ : (firstFst X ▷ Z).left ⁻¹ᵁ W ≤ j₂.left.opensRange)
    (w : algHomEquivSpec (inlAlgHom k B B) ≫ j₀ = j₂ ≫ firstFst X ▷ Z)
    {f₁ : AffineTorsor.Hom (inlAlgHom k B B) T T₂}
    {f₀ : AffineTorsor.Hom (fstHom k B B) T₂ T}
    (hf₀ : f₀.specMap ≫ q₂ = q ≫ (ConnectionAlongFst.onDiagonal P).hom)
    (hf₀₁ : ∀ a, f₀.toAlgHom (f₁.toAlgHom a) = a) :
    ∃ e : (T.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)) ≃+
        ((ConnectionAlongFst.oneForms P sA V).obj.obj (op W) : ModuleCat.{u} A),
      (∀ v, formRows sA hq₂ hU₂ b (e v) = (-inr 1 : DualNumber B) • f₁.mapRows v) ∧
        ∀ (a : A) v, e (chartFunction j₀ hU (bundleConstant sA W a) • v) = a • e v := by
  have hc := (FDComod.isComatrix_coeff V b).transpose_antipode
  have hi := formRows_injective (sA := sA) hq₂ hU₂ b ho₂ hr₂
  choose e he using fun v => exists_formRows_eq (sA := sA) hq₂ hU₂ b hq hU ho hr ho₂ hr₂ hf₀
    (mapRows_neg_inr_smul (f₀ := f₀) (f₁.mapRows v))
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' e fun v w => hi ?_)
    ⟨fun v w h => ?_, fun x => ?_⟩, he, fun a v => hi ?_⟩
  · exact (((he (v + w)).trans (congrArg _ (map_add f₁.mapRows v w))).trans
      (smul_add _ _ _)).trans
      ((congrArg₂ (· + ·) (he v) (he w)).symm.trans (map_add _ _ _).symm)
  · have h' : e v = e w := h
    have h'' := congrArg (formRows sA hq₂ hU₂ b) h'
    rw [he, he] at h''
    exact eq_of_neg_inr_smul_mapRows_eq f₁ hc h''
  · obtain ⟨v, hv⟩ := exists_formRows_eq_smul b hq hq₂ hU₂ hU hf₀ hf₀₁ x
    exact ⟨v, hi ((he v).trans hv.symm)⟩
  · show formRows sA hq₂ hU₂ b (e _) = formRows sA hq₂ hU₂ b (a • e v)
    rw [he, formRows_smul, he, chartFunction_appLE w hU hU₂ le_rfl]
    exact (inl_smul_smul_mapRows f₁ _ _ v).symm

end DualNumber

end SatakeTheory.RankOne.LanglandsSpectral

end
