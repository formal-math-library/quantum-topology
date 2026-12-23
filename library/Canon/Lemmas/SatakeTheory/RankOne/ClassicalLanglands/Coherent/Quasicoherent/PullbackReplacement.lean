import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.KFlatPullback
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.CechReplacement

/-!
# Inverse images of the Čech complexes of sections

For a morphism `f : X ⟶ Y` to a separated scheme with a finite affine cover, the inverse image of
the map of a complex with quasi-coherent terms to the Čech complex of its sections is a
quasi-isomorphism, for every complex: over a member of the cover the transition maps of the
augmented system are bijective on sections, and so are their inverse images.

## Main results

* `Scheme.Modules.bijective_pullback_app_of_le`;
* `Scheme.quasiIso_pullback_toCechSections`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
  SatakeTheory.RankOne.AlgebraicGeometry.AffineSystem

variable {X Y : Scheme.{u}}

/-- A map of quasi-coherent modules bijective on sections over an affine open has an inverse image
bijective on sections over the affine opens lying over it. -/
theorem Scheme.Modules.bijective_pullback_app_of_le (f : X ⟶ Y) {M N : Y.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) {V : Y.Opens} (hV : IsAffineOpen V)
    {W : X.Opens} (hW : IsAffineOpen W) (h : W ≤ f ⁻¹ᵁ V) (hφ : Function.Bijective (φ.app V)) :
    Function.Bijective (((Scheme.Modules.pullback f).map φ).app W) := by
  let e : Γ(M, V) ≃+ Γ(N, V) := AddEquiv.ofBijective (φ.app V).hom hφ
  let lin : Γ((Scheme.Modules.pullback f).obj M, W) →ₗ[Γ(X, W)] Γ((Scheme.Modules.pullback f).obj N,
    W) :=
    { toFun := ((Scheme.Modules.pullback f).map φ).app W
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun r x ↦ Hom.app_smul _ r x }
  refine (isBaseChangeMap_pullbackSection f M hV hW h).bijective_of_comp
    ((isBaseChangeMap_pullbackSection f N hV hW h).of_addEquiv
      (u' := (pullbackSectionHom f N h).comp e.toAddMonoidHom) (RingEquiv.refl _) (RingEquiv.refl _)
      (fun _ ↦ rfl) e.symm (AddEquiv.refl _) (fun r x ↦ e.injective ?_) (fun _ _ ↦ rfl)
      fun x ↦ ?_) lin fun x ↦ ?_
  · rw [e.apply_symm_apply]
    exact ((Hom.app_smul φ r (e.symm x)).trans (congrArg (r • ·) (e.apply_symm_apply x))).symm
  · exact congrArg (pullbackSectionHom f N h) (e.apply_symm_apply x)
  · exact pullbackSection_naturality φ h x

namespace Scheme

open _root_.AlgebraicGeometry.Scheme

variable [Y.IsSeparated] {ι : Type u} [LinearOrder ι] [Fintype ι] {U : ι → Y.Opens}
  (hU : ∀ i, IsAffineOpen (U i))

/-- The terms of the Čech complex of sections are quasi-coherent. -/
theorem hasQuasicoherentTerms_cechSections (K : (Y.hasQuasicoherentTerms).FullSubcategory) :
    Y.hasQuasicoherentTerms ((cechSections hU).obj K) := by
  intro n
  have (s : AlternatingCech.nonemptyFamily ι) :
      ((((augmentedDiagram hU).obj K).obj s.1).X (n + 1 - (s.1.card : ℤ))).IsQuasicoherent := by
    change ((augmentedObj hU K (index ι s.1)).X _).IsQuasicoherent
    rcases index ι s.1 with _ | t
    · exact K.property _
    · exact (isAffineOpen_finset_inf hU t.2).isQuasicoherent_moduleOn _
  exact isQuasicoherent_pi fun s : AlternatingCech.nonemptyFamily ι ↦
    (((augmentedDiagram hU).obj K).obj s.1).X (n + 1 - (s.1.card : ℤ))

/-- For a cover, the inverse image of the map to the Čech complex of sections is a
quasi-isomorphism, whatever the complex. -/
theorem quasiIso_pullback_toCechSections (f : X ⟶ Y) (hcov : ⨆ i, U i = ⊤)
    (K : (Y.hasQuasicoherentTerms).FullSubcategory) :
    QuasiIso (((Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((toCechSections hU).app K)) := by
  have hcov' : ⨆ i, f ⁻¹ᵁ U i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hcov, Scheme.Hom.preimage_top]
  refine quasiIso_of_moduleSections_of_cover (fun i ↦ f ⁻¹ᵁ U i) hcov' _
    (fun n ↦ have : (K.obj.X n).IsQuasicoherent := K.property n;
      isQuasicoherent_pullback_obj f (K.obj.X n))
    (fun n ↦
      have : (((cechSections hU).obj K).X n).IsQuasicoherent :=
        hasQuasicoherentTerms_cechSections hU K n;
      isQuasicoherent_pullback_obj f (((cechSections hU).obj K).X n)) fun W hW ⟨j, hj⟩ ↦ ?_
  let F := Modules.pullback f ⋙ openModuleSections W
  have hne (s : Finset ι) : (insert j s).Nonempty := Finset.insert_nonempty j s
  have key (s : Finset ι) : ∀ (a b : WithBot {s : Finset ι // s.Nonempty}) (h : a ≤ b),
      a = index ι s → b = some ⟨insert j s, hne s⟩ →
      IsIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (augmentedMap hU K h)) := by
    rintro a _ h ha rfl
    have (n : ℤ) : IsIso (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (augmentedMap hU K h)).f n) := by
      change IsIso (F.map ((augmentedMap hU K h).f n))
      have hb : Function.Bijective (((augmentedMap hU K h).f n).app (U j)) := by
        refine bijective_augmentedMap_app hU K h (hU j) (fun x hx ↦ ?_) n
        rcases s.eq_empty_or_nonempty with rfl | hs
        · left
          change x ∈ (insert j (∅ : Finset ι)).inf U
          simpa using hx
        · by_cases hxs : x ∈ s.inf U
          · left
            change x ∈ (insert j s).inf U
            rw [Finset.inf_insert]
            exact ⟨hx, hxs⟩
          · exact Or.inr ⟨⟨s, hs⟩, ha.trans (index_of_nonempty hs), hxs⟩
      have : ((augmentedObj hU K a).X n).IsQuasicoherent := by
        rcases a with _ | t
        · exact K.property n
        · exact (isAffineOpen_finset_inf hU t.2).isQuasicoherent_moduleOn _
      have : ((augmentedObj hU K (some ⟨insert j s, hne s⟩)).X n).IsQuasicoherent :=
        (isAffineOpen_finset_inf hU (hne s)).isQuasicoherent_moduleOn _
      exact (ConcreteCategory.isIso_iff_bijective _).2
        (bijective_pullback_app_of_le f _ (hU j) hW hj hb :)
    exact HomologicalComplex.Hom.isIso_of_components _
  let G := (augmentedDiagram hU).obj K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)
  have : QuasiIso (AlternatingCech.augmentation G) := by
    refine AlternatingCech.quasiIso_augmentation G j fun s _ ↦ ?_
    have := key s _ _ (monotone_index (Finset.subset_insert j s)) rfl (index_of_nonempty (hne s))
    exact (inferInstance : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (augmentedMap hU K (monotone_index (Finset.subset_insert j s)))))
  suffices QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((toCechSections hU).app K)) from this
  rw [← quasiIso_iff_comp_right _
    (AlternatingCech.mapTotalIso F (AlternatingCech.isUpperFamily_nonemptyFamily ι) _).hom]
  exact (Scheme.Modules.map_augmentation (ι := ι) F ((augmentedDiagram hU).obj K)).symm ▸ this

end Scheme

end SatakeTheory.RankOne.AlgebraicGeometry
