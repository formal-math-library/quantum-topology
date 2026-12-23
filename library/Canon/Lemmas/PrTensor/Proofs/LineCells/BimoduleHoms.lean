import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleTransformations
import Canon.PrTensor.Presentation.Proofs.Model.CellFunctorFull

/-!
# Bimodule functors as morphisms of level diagrams

The morphisms between the level diagrams of two bimodule categories that are identities over
the two ends are those of bimodule functors, up to icons that are identities over the ends, and
these icons are the bimodule transformations.

## Main definitions and results

* `PrTensor.moritaHom`: the morphisms of bimodule functors.
* `PrTensor.exists_moritaHom_iso`: every morphism is isomorphic to one of these.
* `PrTensor.existsUnique_moritaHom_map`: every icon is that of one transformation.
-/

universe w

noncomputable section

open CategoryTheory Simplicial BraidedDualizability.TensModel
open BraidedDualizability.TensModel.LevelCondition
open BraidedDualizability.TensModel.TensorCatBimodule
open ComparisonTheorems.TCPresentation (heq_id_iff)
open BraidedDualizability.BrTensModel.Universe

namespace PrTensor

variable {k : Type w} [Field k]

section Icons

variable {L L' : (moritaCondition k).Obj 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1))}
  {F G : LevelHom L.1 L'.1}

/-- An icon is an identity over the two ends. -/
def IsEndsIcon (u : F ⟶ G) : Prop :=
  ∀ i : Fin 2, (LevelHom.pullbackFunctor (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom).map u ≍
    𝟙 (F.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)

/-- Every morphism of the strings of morphisms of level diagrams is that of an icon. -/
theorem exists_homStringMap_eq (η : homString L L' F ⟶ homString L L' G) :
    ∃ (u : F ⟶ G) (hu : LevelHom.IsIsoDiag u), homStringMap u hu = η := by
  obtain ⟨η, rfl⟩ := ((moritaCondition k).stringIncl ![L, L']).map_surjective η
  refine ⟨η.app (Fin.zero_le (1 : Fin 2)), η.isIso_diag _, congrArg _
    (LevelString.hom_ext fun {β γ} h ↦ ?_)⟩
  fin_cases β <;> fin_cases γ
  · exact (LevelString.app_refl _ _).trans (LevelString.app_refl η _).symm
  · rfl
  · exact absurd h (by decide)
  · exact (LevelString.app_refl _ _).trans (LevelString.app_refl η _).symm

/-- Icons with the same morphism of strings are equal. -/
theorem eq_of_homStringMap_eq {u v : F ⟶ G} {hu : LevelHom.IsIsoDiag u} {hv : LevelHom.IsIsoDiag v}
    (h : homStringMap (L := L) (L' := L') u hu = homStringMap v hv) : u = v :=
  congrArg (fun η : LevelString.Icon _ _ ↦ η.app (Fin.zero_le (1 : Fin 2)))
    (((moritaCondition k).stringIncl ![L, L']).map_injective h)

/-- A morphism of equal strings that is an identity is one at every edge. -/
theorem heq_id_app_of_heq {C : LevelCondition k} {m : ℕ} {P : Type} [Preorder P]
    {V : Fin 2 → C.Obj m P} {s t : C.StringsWith V} {η : s ⟶ t}
    (e : (⟨V, s⟩ : C.StringCat m P (Fin 2)) = ⟨V, t⟩)
    (h : (C.stringIncl V).map η ≍ 𝟙 (⟨V, s⟩ : C.StringCat m P (Fin 2))) {β γ : Fin 2} (hh : β ≤ γ) :
    η.app hh ≍ 𝟙 (s.map hh) := by
  obtain rfl : s = t := eq_of_heq (Sigma.mk.inj e).2
  obtain rfl : η = 𝟙 s := (C.stringIncl V).map_injective
    ((eq_of_heq h).trans ((C.stringIncl V).map_id s).symm)
  rfl

/-- A morphism of equal strings that is an identity at the edge is one. -/
theorem heq_id_of_heq_app {C : LevelCondition k} {m : ℕ} {P : Type} [Preorder P]
    {V : Fin 2 → C.Obj m P} {s t : C.StringsWith V} {η : s ⟶ t}
    (e : (⟨V, s⟩ : C.StringCat m P (Fin 2)) = ⟨V, t⟩)
    (h : η.app (Fin.zero_le (1 : Fin 2)) ≍ 𝟙 (s.map (Fin.zero_le (1 : Fin 2)))) :
    (C.stringIncl V).map η ≍ 𝟙 (⟨V, s⟩ : C.StringCat m P (Fin 2)) := by
  obtain rfl : s = t := eq_of_heq (Sigma.mk.inj e).2
  suffices η = 𝟙 s by
    subst this
    exact heq_of_eq ((C.stringIncl V).map_id s)
  refine LevelString.hom_ext fun {β γ} hh ↦ ?_
  fin_cases β <;> fin_cases γ
  · exact (LevelString.app_refl η _).trans (LevelString.app_refl (𝟙 s) _).symm
  · exact eq_of_heq h
  · exact absurd hh (by decide)
  · exact (LevelString.app_refl η _).trans (LevelString.app_refl (𝟙 s) _).symm

/-- An icon is an identity over the ends if its morphism of strings fixes the ends. -/
theorem isEndsIcon_of_fixesEnds (hFG : ∀ i : Fin 2,
      ((moritaStrings k).restrA 1 (SimplexCategory.δ i) 1).obj (homString L L' F) =
        ((moritaStrings k).restrA 1 (SimplexCategory.δ i) 1).obj (homString L L' G))
    {u : F ⟶ G} {hu : LevelHom.IsIsoDiag u}
    (h : TensorMoritaDiagram.FixesEnds (P := moritaStrings k)
      (homStringMap (L := L) (L' := L') u hu)) : IsEndsIcon u := fun i ↦
  heq_id_app_of_heq (hFG i) (h i).1 (Fin.zero_le (1 : Fin 2))

/-- The morphism of strings of an icon that is an identity over the ends fixes the ends. -/
theorem fixesEnds_of_isEndsIcon (hFG : ∀ i : Fin 2,
      ((moritaStrings k).restrA 1 (SimplexCategory.δ i) 1).obj (homString L L' F) =
        ((moritaStrings k).restrA 1 (SimplexCategory.δ i) 1).obj (homString L L' G))
    {u : F ⟶ G} (hu : LevelHom.IsIsoDiag u) (h : IsEndsIcon u) :
    TensorMoritaDiagram.FixesEnds (P := moritaStrings k)
      (homStringMap (L := L) (L' := L') u hu) := fun i ↦ by
  refine ⟨heq_id_of_heq_app (hFG i) (h i), ?_⟩
  fin_cases i
  · exact @heq_id_of_isThin _ _ (isThin_stringCat (R := Fin 1)) _ _ _
      ((homString_target F).trans (homString_target G).symm)
  · exact @heq_id_of_isThin _ _ (isThin_stringCat (R := Fin 1)) _ _ _
      ((homString_source F).trans (homString_source G).symm)

/-- An icon that is an identity over the ends has invertible diagonal components. -/
theorem isIsoDiag_of_isEndsIcon {u : F ⟶ G}
    (hFG : ∀ i : Fin 2, F.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom =
      G.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)
    (h : IsEndsIcon u) : LevelHom.IsIsoDiag u := fun S p X ↦ by
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2,
      (SimplexCategory.δ i : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌).toOrderHom 0 = p :=
    ⟨![1, 0] p, by fin_cases p <;> rfl⟩
  have : IsIso ((LevelHom.pullbackFunctor (ColourMap.id 1)
      (SimplexCategory.δ i).toOrderHom).map u) := by
    rw [(heq_id_iff (hFG i)).1 (h i)]
    exact (eqToIso (hFG i)).isIso_hom
  exact LevelHom.isIsoDiag_of_isIso ((LevelHom.pullbackFunctor (ColourMap.id 1)
    (SimplexCategory.δ i).toOrderHom).map u) S (0 : Fin 1) X

end Icons

variable {C D : Canon.TensorCat.{w, w, w + 1} k} (M N : Canon.TensorCatBimodule C D)

/-- The morphisms of level diagrams of bimodule functors and the icons of their transformations. -/
abbrev moritaHom : BimHom k C.carrier D.carrier M.carrier N.carrier ⥤
    LevelHom (moritaLevel M).1 (moritaLevel N).1 :=
  collageMap M N ⋙ LevelHom.ofCollageHomFunctor

variable {M N}

section Ends

variable {G : LevelHom (moritaLevel M).1 (moritaLevel N).1}

/-- A string that is an identity over the source is degenerate there. -/
theorem restrA_source_homString (h : G.pullback (ColourMap.id 1) (SimplexCategory.δ 1).toOrderHom ≍
      LevelHom.id (LevelData.ofCollage (TensorCat.collage C))) :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj
      (homString (moritaLevel M) (moritaLevel N) G) =
        ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj (TensorCat.moritaObj C) :=
  have e := (restrictStrings_homString (C := moritaCondition k) (L := moritaLevel M)
    (L' := moritaLevel N) G (ColourMap.id 1) (SimplexCategory.δ 1).toOrderHom).trans
      ((homString_congr (C := moritaCondition k) moritaLevel_pullback_source
        moritaLevel_pullback_source h).trans (homString_id _))
  Eq.trans e (restrB_constString (C := moritaCondition k) (b := 0) (b' := 1)
    (moritaCondition.ofCollage (TensorCat.collage C) (TensorCat.isMoritaDiagram_collage C))
      (SimplexCategory.σ 0)).symm

/-- A string that is an identity over the target is degenerate there. -/
theorem restrA_target_homString (h : G.pullback (ColourMap.id 1) (SimplexCategory.δ 0).toOrderHom ≍
      LevelHom.id (LevelData.ofCollage (TensorCat.collage D))) :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj
      (homString (moritaLevel M) (moritaLevel N) G) =
        ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj (TensorCat.moritaObj D) :=
  have e := (restrictStrings_homString (C := moritaCondition k) (L := moritaLevel M)
    (L' := moritaLevel N) G (ColourMap.id 1) (SimplexCategory.δ 0).toOrderHom).trans
      ((homString_congr (C := moritaCondition k) moritaLevel_pullback_target
        moritaLevel_pullback_target h).trans (homString_id _))
  Eq.trans e (restrB_constString (C := moritaCondition k) (b := 0) (b' := 1)
    (moritaCondition.ofCollage (TensorCat.collage D) (TensorCat.isMoritaDiagram_collage D))
      (SimplexCategory.σ 0)).symm

/-- A morphism of the level diagrams of two bimodule categories that is an identity over the ends is
that of a bimodule functor, up to an icon that is an identity over the ends. -/
theorem exists_moritaHom_iso
    (h₁ : G.pullback (ColourMap.id 1) (SimplexCategory.δ 1).toOrderHom ≍
      LevelHom.id (LevelData.ofCollage (TensorCat.collage C)))
    (h₀ : G.pullback (ColourMap.id 1) (SimplexCategory.δ 0).toOrderHom ≍
      LevelHom.id (LevelData.ofCollage (TensorCat.collage D))) :
    ∃ (F : BimHom k C.carrier D.carrier M.carrier N.carrier)
      (u : G ≅ (moritaHom M N).obj F), IsEndsIcon u.hom := by
  have hl := restrA_source_homString h₁
  have hr := restrA_target_homString h₀
  obtain ⟨F, e, he⟩ := exists_moritaFunctor_iso
    (homString (moritaLevel M) (moritaLevel N) G) (homString_source G) (homString_target G) hl hr
  obtain ⟨u, hu, hu'⟩ := exists_homStringMap_eq (L := moritaLevel M) (L' := moritaLevel N)
    (F := G) (G := (moritaHom M N).obj F) e.hom
  obtain ⟨v, hv, hv'⟩ := exists_homStringMap_eq (L := moritaLevel M) (L' := moritaLevel N)
    (F := (moritaHom M N).obj F) (G := G) e.inv
  refine ⟨F, ⟨u, v, ?_, ?_⟩, isEndsIcon_of_fixesEnds (L := moritaLevel M) (L' := moritaLevel N)
    (hu := hu) (fun i ↦ ?_) ?_⟩
  · exact eq_of_homStringMap_eq (L := moritaLevel M) (L' := moritaLevel N)
      ((homStringMap_comp (C := moritaCondition k) u v hu hv).trans
        ((congrArg₂ (· ≫ ·) hu' hv').trans (e.hom_inv_id.trans
          (homStringMap_id (C := moritaCondition k) G).symm)))
  · exact eq_of_homStringMap_eq (L := moritaLevel M) (L' := moritaLevel N)
      ((homStringMap_comp (C := moritaCondition k) v u hv hu).trans
        ((congrArg₂ (· ≫ ·) hv' hu').trans (e.inv_hom_id.trans
          (homStringMap_id (C := moritaCondition k) ((moritaHom M N).obj F)).symm)))
  · fin_cases i
    · exact hr.trans (moritaFunctor_right M N F).symm
    · exact hl.trans (moritaFunctor_left M N F).symm
  · exact (congrArg (TensorMoritaDiagram.FixesEnds (P := moritaStrings k)) hu').mpr he

/-- The icons between the morphisms of bimodule functors that are identities over the ends are those
of the transformations. -/
theorem existsUnique_moritaHom_map
    {F F' : BimHom k C.carrier D.carrier M.carrier N.carrier}
    {u : (moritaHom M N).obj F ⟶ (moritaHom M N).obj F'} (hu : IsEndsIcon u) :
    ∃! t : F ⟶ F', (moritaHom M N).map t = u := by
  have hu' := isIsoDiag_of_isEndsIcon (L := moritaLevel M) (L' := moritaLevel N) (fun i ↦ by
    fin_cases i
    · exact eq_of_heq ((heq_pullback_target F).trans (heq_pullback_target F').symm)
    · exact eq_of_heq ((heq_pullback_source F).trans (heq_pullback_source F').symm)) hu
  have h := fixesEnds_of_isEndsIcon (L := moritaLevel M) (L' := moritaLevel N) (fun i ↦ by
      fin_cases i
      · exact (moritaFunctor_right M N F).trans (moritaFunctor_right M N F').symm
      · exact (moritaFunctor_left M N F).trans (moritaFunctor_left M N F').symm) hu' hu
  obtain ⟨t, ht⟩ := (moritaFunctor_map_bijective F F').2 ⟨_, h⟩
  have key : ∀ t' : F ⟶ F', (moritaHom M N).map t' = u → t' = t := fun t' ht' ↦ by
    subst ht'
    exact (moritaFunctor_map_bijective F F').1 (Subtype.ext (congrArg Subtype.val ht).symm)
  exact ⟨t, eq_of_homStringMap_eq (L := moritaLevel M) (L' := moritaLevel N)
    (hu := isIsoDiag_collageMap M N t) (hv := hu') (congrArg Subtype.val ht), key⟩

end Ends

end PrTensor
