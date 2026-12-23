import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Affine
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Induced
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.InducedExists
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Along

/-!
# Induced torsors on affine schemes

Along every map of affine algebraic groups the torsors on an affine scheme have induced torsors,
and maps of torsors extend uniquely to the induced ones.

## Main results

* `LanglandsSpectral.exists_homAlong`: induced torsors exist.
* `LanglandsSpectral.HomAlong.existsUnique_comp_eq`: maps along the map of groups factor through
  them.
* `LanglandsSpectral.HomAlong.existsUnique_hom`: maps of torsors extend to them.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv AlgebraicGeometry
open HopfAlgebra TensorProduct

namespace AlgebraicGeometry.SchemeTorsor

variable {k H H' A A' : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
  {ρ : RightComodule k H A} (hρ : ρ.IsAlgebraCoaction) {ρ' : RightComodule k H' A'}
  (hρ' : ρ'.IsAlgebraCoaction) (π : H →ₐ[k] H')

/-- A map of comodule algebras intertwines the coactions along a map of groups exactly when the map
of spectra intertwines the actions. -/
theorem coact_apply_iff_specAct (f : A →ₐ[k] A') :
    (∀ a, ρ'.coact (f a) = Algebra.TensorProduct.map f π (ρ.coact a)) ↔
      specAct hρ' ≫ algHomEquivSpec f =
        lift (fst _ _ ≫ algHomEquivSpec f) (snd _ _ ≫ algHomEquivSpec π) ≫ specAct hρ := by
  have h : specAct hρ' ≫ algHomEquivSpec f =
      lift (fst _ _ ≫ algHomEquivSpec f) (snd _ _ ≫ algHomEquivSpec π) ≫ specAct hρ ↔
      hρ'.algHom.comp f = hρ.act ((Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H').comp f)
        (toConv (Algebra.TensorProduct.includeRight.comp π)) := by
    rw [← cancel_epi (specTensorIso A' H').hom, specAct, Category.assoc, Iso.hom_inv_id_assoc,
      ← algHomEquivSpec_comp, comp_lift_assoc, specTensorIso_hom_fst_assoc,
      specTensorIso_hom_snd_assoc, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    have e := lift_specAct hρ ((Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H').comp f)
      (toConv (Algebra.TensorProduct.includeRight.comp π))
    exact ⟨fun he ↦ algHomEquivSpec.injective (he.trans e),
      fun he ↦ (congrArg _ he).trans e.symm⟩
  have h' : ∀ a, hρ.act ((Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H').comp f)
      (toConv (Algebra.TensorProduct.includeRight.comp π)) a =
        Algebra.TensorProduct.map f π (ρ.coact a) := fun a ↦ by
    rw [RightComodule.IsAlgebraCoaction.act_apply]
    exact DFunLike.congr_fun (Algebra.TensorProduct.ext' fun x c ↦ by simp) (ρ.coact a)
  rw [h]
  exact ⟨fun hf ↦ AlgHom.ext fun a ↦ (hf a).trans (h' a).symm,
    fun hf a ↦ (DFunLike.congr_fun hf a).trans (h' a)⟩

end AlgebraicGeometry.SchemeTorsor

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} [Algebra.FinitePresentation k H]
  [Algebra.FinitePresentation k H'] {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
  [Algebra k B']

namespace HomAlong

variable {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {U : AffineTorsor k H' B'}

/-- The map of schemes of a map of torsor algebras along a map of groups. -/
def specMap (f : HomAlong π ψ T U) : U.torsor.tot ⟶ T.torsor.tot :=
  algHomEquivSpec f.toAlgHom

/-- The map of schemes lies over the map of bases. -/
theorem specMap_proj (f : HomAlong π ψ T U) :
    f.specMap ≫ T.torsor.proj = U.torsor.proj ≫ algHomEquivSpec ψ :=
  (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
    (AlgHom.ext f.map_algebraMap)).trans (algHomEquivSpec_comp _ _))

/-- The map of schemes is equivariant along the map of groups. -/
theorem act_specMap (f : HomAlong π ψ T U) : U.torsor.act ≫ f.specMap =
    lift (fst _ _ ≫ f.specMap) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫ T.torsor.act :=
  (SchemeTorsor.coact_apply_iff_specAct _ _ _ _).1 f.coact_apply

end HomAlong

/-- An equivariant map of schemes along a map of groups comes from a map of torsor algebras. -/
theorem exists_specMap_eq {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {U : AffineTorsor k H' B'}
    (q : U.torsor.tot ⟶ T.torsor.tot)
    (hw : q ≫ T.torsor.proj = U.torsor.proj ≫ algHomEquivSpec ψ)
    (ha : U.torsor.act ≫ q =
      lift (fst _ _ ≫ q) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫ T.torsor.act) :
    ∃ f : HomAlong π ψ T U, f.specMap = q := by
  obtain ⟨g, rfl⟩ : ∃ g : T.A →ₐ[k] U.A, algHomEquivSpec g = q :=
    ⟨algHomEquivSpec.symm q, Equiv.apply_symm_apply _ _⟩
  have hmap : g.comp (IsScalarTower.toAlgHom k B T) =
      (IsScalarTower.toAlgHom k B' U).comp ψ := by
    refine algHomEquivSpec.injective ?_
    rw [algHomEquivSpec_comp, algHomEquivSpec_comp]
    exact hw
  exact ⟨⟨g, (SchemeTorsor.coact_apply_iff_specAct _ _ _ _).2 ha, DFunLike.congr_fun hmap⟩, rfl⟩

/-- **Induced torsors on affine schemes exist.** -/
theorem exists_homAlong (π : H →ₐc[k] H') (U : AffineTorsor k H' B) :
    ∃ T : AffineTorsor k H B, Nonempty (HomAlong π (AlgHom.id k B) T U) := by
  have := BorelTorus.isMonHom_algHomEquivSpec π
  have : LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k H))))
  obtain ⟨T, t, ht, ht'⟩ :=
    SchemeTorsor.exists_induced_of_monHom (algHomEquivSpec (π : H →ₐ[k] H')) U.torsor
  obtain ⟨T', ⟨e⟩⟩ := AffineTorsor.exists_torsor_iso T
  obtain ⟨f, -⟩ := exists_specMap_eq (π := π) (ψ := AlgHom.id k B) (T := T') (U := U)
    (t ≫ e.inv.hom)
    (by rw [Category.assoc, SchemeTorsor.Hom.hom_proj, ht, algHomEquivSpec_id, Category.comp_id])
    (by rw [reassoc_of% ht', e.inv.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
      Category.assoc])
  exact ⟨T', ⟨f⟩⟩

variable {χ : B →ₐ[k] B'} {T : AffineTorsor k H B} {U : AffineTorsor k H' B}
  {T' : AffineTorsor k H B'} {U' : AffineTorsor k H' B'}

/-- **Maps along a map of groups factor uniquely through the induced torsor.** -/
theorem HomAlong.existsUnique_comp_eq (r : HomAlong π (AlgHom.id k B') T' U')
    (g : HomAlong π χ T U') :
    ∃! h : AffineTorsor.Hom χ T T', r.toAlgHom.comp h.toAlgHom = g.toAlgHom := by
  have hr := r.specMap_proj
  rw [algHomEquivSpec_id, Category.comp_id] at hr
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, hθ⟩ := SchemeTorsor.existsUnique_induced_desc
    (algHomEquivSpec (π : H →ₐ[k] H')) r.specMap hr r.act_specMap (F := T.torsor)
    (q := algHomEquivSpec χ) g.specMap g.specMap_proj g.act_specMap
  obtain ⟨h, rfl, -⟩ := AffineTorsor.existsUnique_hom (φ := χ) θ h₂ h₃
  have key (f : AffineTorsor.Hom χ T T') : r.toAlgHom.comp f.toAlgHom = g.toAlgHom ↔
      r.specMap ≫ f.specMap = g.specMap :=
    ⟨fun e ↦ (algHomEquivSpec_comp _ _).symm.trans (congrArg _ e),
      fun e ↦ algHomEquivSpec.injective ((algHomEquivSpec_comp _ _).trans e)⟩
  exact ⟨h, (key h).2 h₁, fun f hf ↦ AffineTorsor.Hom.specMap_injective
    (hθ _ ⟨(key f).1 hf, f.isBaseChange.isPullback.w, f.isBaseChange.act⟩)⟩

/-- **Maps of torsors extend uniquely to the induced torsors.** -/
theorem HomAlong.existsUnique_hom (r : HomAlong π (AlgHom.id k B) T U)
    (r' : HomAlong π (AlgHom.id k B') T' U') (h' : AffineTorsor.Hom χ U U') :
    ∃! h : AffineTorsor.Hom χ T T', r'.toAlgHom.comp h.toAlgHom = h'.toAlgHom.comp r.toAlgHom :=
  r'.existsUnique_comp_eq (r.homComp h' fun _ ↦ rfl)

end LanglandsSpectral
