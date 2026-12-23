import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.CechResolution
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.SectionsSystem

/-!
# Functorial K-flat replacement of complexes of quasi-coherent sheaves

Let `X` be a separated scheme with a finite cover by affine opens. A complex `K` with
quasi-coherent terms maps by a natural quasi-isomorphism to the Čech complex of its sections over
the intersections, and so does, naturally, the Čech complex of their semifree resolutions, which
is a K-flat complex of quasi-coherent sheaves. If `K` is K-flat, so is the Čech complex of its
sections. So the K-flat complexes see the whole derived category, functorially.

## Main results

* `AlgebraicGeometry.Scheme.quasiIso_toCechSections`, `quasiIso_resolutionToCechSections`;
* `AlgebraicGeometry.Scheme.isKFlatQuasicoherent_cechSections`,
  `isKFlatQuasicoherent_cechResolution`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup

universe u

open CategoryTheory Limits Opposite ZeroObject

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.AffineSystem

/-- The components of a composite of two families of quasi-isomorphisms. -/
private lemma quasiIso_comp_app {J S V : Type*} [Category J] [Category S] [Category V] [Abelian V]
    {F G H : J ⥤ S ⥤ CochainComplex V ℤ} (α : F ⟶ G) (β : G ⟶ H) (j : J) (s : S)
    {F' G' : S ⥤ CochainComplex V ℤ} {α' : F' ⟶ G'} (hF : F.obj j = F') (hG : G.obj j = G')
    (hα : α.app j ≍ α') (hα' : QuasiIso (α'.app s)) (hβ : QuasiIso ((β.app j).app s)) :
    QuasiIso (((α ≫ β).app j).app s) := by
  subst hF hG
  rw [NatTrans.comp_app, NatTrans.comp_app, eq_of_heq hα]
  exact quasiIso_comp _ _

variable {X : Scheme.{u}}

variable (X) in
/-- The complexes of modules with quasi-coherent terms. -/
def Scheme.hasQuasicoherentTerms : ObjectProperty (CochainComplex X.Modules ℤ) :=
  fun K ↦ ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n)

/-- The complexes with quasi-coherent terms. -/
private abbrev QCplx (X : Scheme.{u}) :=
  ObjectProperty.FullSubcategory (Scheme.hasQuasicoherentTerms X)

instance (K : (X.hasQuasicoherentTerms).FullSubcategory) (n : ℤ) :
    (K.obj.X n).IsQuasicoherent :=
  K.property n

variable [X.IsSeparated] {ι : Type u} {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i))

/-- A complex maps to the sheaves of its sections over an intersection. -/
def toSectionsSheaf (K : QCplx X) (s : {s : Finset ι // s.Nonempty}) :
    K.obj ⟶ (sheafFunctor hU s).obj (((sectionsSystem U).obj K.obj).obj s) where
  f n := (isAffineOpen_index_inf hU s).toModuleOn (K.obj.X n)
  comm' i j _ :=
    ((isAffineOpen_index_inf hU s).toModuleOn_naturality (K.obj.d i j)).symm

/-- The maps to the sheaves of sections commute with the restrictions. -/
lemma toSectionsSheaf_comp_sheafMap (K : QCplx X) {s t : {s : Finset ι // s.Nonempty}}
    (h : s ≤ t) :
    toSectionsSheaf hU K s ≫ ((sectionsSystem U).obj K.obj).sheafMap hU h =
      toSectionsSheaf hU K t :=
  HomologicalComplex.hom_ext _ _ fun n ↦
    (isAffineOpen_index_inf hU s).toModuleOn_comp_moduleOnMap (K.obj.X n)
      (inf_le_inf_of_le h) _ fun _ ↦ rfl

/-- The maps to the sheaves of sections are natural. -/
lemma toSectionsSheaf_naturality {K L : QCplx X} (φ : K ⟶ L) (s : {s : Finset ι // s.Nonempty}) :
    φ.hom ≫ toSectionsSheaf hU L s =
      toSectionsSheaf hU K s ≫ (sheafFunctor hU s).map (((sectionsSystem U).map φ.hom).app s) :=
  HomologicalComplex.hom_ext _ _ fun n ↦
    (isAffineOpen_index_inf hU s).toModuleOn_naturality (φ.hom.f n)

/-- The complexes of the augmented diagram of sections. -/
def augmentedObj (K : QCplx X) :
    WithBot {s : Finset ι // s.Nonempty} → CochainComplex X.Modules ℤ
  | none => K.obj
  | some s => (sheafFunctor hU s).obj (((sectionsSystem U).obj K.obj).obj s)

/-- The maps of the augmented diagram of sections. -/
def augmentedMap (K : QCplx X) : ∀ {a b : WithBot {s : Finset ι // s.Nonempty}}, a ≤ b →
    (augmentedObj hU K a ⟶ augmentedObj hU K b)
  | none, none, _ => 𝟙 _
  | none, some t, _ => toSectionsSheaf hU K t
  | some _, some _, h => ((sectionsSystem U).obj K.obj).sheafMap hU (WithBot.coe_le_coe.1 h)
  | some s, none, h => absurd h (WithBot.not_coe_le_bot s)

/-- The diagram of sections with the complex at the bottom. -/
def augmentedIndexed (K : QCplx X) :
    WithBot {s : Finset ι // s.Nonempty} ⥤ CochainComplex X.Modules ℤ where
  obj := augmentedObj hU K
  map f := augmentedMap hU K (leOfHom f)
  map_id := by
    rintro (_ | s)
    · rfl
    · exact ((sectionsSystem U).obj K.obj).sheafMap_id s
  map_comp := by
    rintro (_ | r) (_ | s) (_ | t) f g
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact absurd (leOfHom g) (WithBot.not_coe_le_bot s)
    · exact (toSectionsSheaf_comp_sheafMap hU K _).symm
    · exact absurd (leOfHom f) (WithBot.not_coe_le_bot r)
    · exact absurd (leOfHom f) (WithBot.not_coe_le_bot r)
    · exact absurd (leOfHom g) (WithBot.not_coe_le_bot s)
    · exact (((sectionsSystem U).obj K.obj).sheafMap_comp (WithBot.coe_le_coe.1 (leOfHom f))
        (WithBot.coe_le_coe.1 (leOfHom g))).symm

/-- The natural map of augmented diagrams. -/
def augmentedNatTrans {K L : QCplx X} (φ : K ⟶ L) :
    augmentedIndexed hU K ⟶ augmentedIndexed hU L where
  app
    | none => φ.hom
    | some s => (sheafFunctor hU s).map (((sectionsSystem U).map φ.hom).app s)
  naturality := by
    rintro (_ | s) (_ | t) f
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (toSectionsSheaf_naturality hU φ t).symm
    · exact absurd (leOfHom f) (WithBot.not_coe_le_bot s)
    · exact sheafMap_naturality ((sectionsSystem U).map φ.hom) (WithBot.coe_le_coe.1 (leOfHom f))

/-- The diagram of sections on finite sets of indices, with the complex at the empty set. -/
def augmentedDiagram : QCplx X ⥤ Finset ι ⥤ CochainComplex X.Modules ℤ where
  obj K := (monotone_index (ι := ι)).functor ⋙ augmentedIndexed hU K
  map φ := Functor.whiskerLeft (monotone_index (ι := ι)).functor (augmentedNatTrans hU φ)
  map_id K := by
    refine NatTrans.ext (funext fun s ↦ ?_)
    change (augmentedNatTrans hU (𝟙 K)).app (index ι s) = 𝟙 (augmentedObj hU K (index ι s))
    rcases index ι s with _ | s
    · rfl
    · exact (sheafFunctor hU s).map_id _
  map_comp {K L M} φ ψ := by
    refine NatTrans.ext (funext fun s ↦ ?_)
    change (augmentedNatTrans hU (φ ≫ ψ)).app (index ι s) =
      (augmentedNatTrans hU φ).app (index ι s) ≫ (augmentedNatTrans hU ψ).app (index ι s)
    rcases index ι s with _ | s
    · rfl
    · exact (sheafFunctor hU s).map_comp (((sectionsSystem U).map φ.hom).app s)
        (((sectionsSystem U).map ψ.hom).app s)

/-- The inclusion of the diagram of sections into the augmented one. -/
def toAugmentedIndexed (K : QCplx X) :
    ((sectionsSystem U).obj K.obj).indexed hU ⟶ augmentedIndexed hU K where
  app
    | none => 0
    | some _ => 𝟙 _
  naturality := by
    rintro (_ | s) (_ | t) f
    · exact (isZero_zero _).eq_of_src _ _
    · exact (isZero_zero _).eq_of_src _ _
    · exact absurd (leOfHom f) (WithBot.not_coe_le_bot s)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The inclusion of the diagram of sections into the augmented one is natural. -/
lemma toAugmentedIndexed_naturality {K L : QCplx X} (φ : K ⟶ L) :
    indexedNatTrans hU ((sectionsSystem U).map φ.hom) ≫ toAugmentedIndexed hU L =
      toAugmentedIndexed hU K ≫ augmentedNatTrans hU φ := by
  refine NatTrans.ext (funext fun s ↦ ?_)
  rcases s with _ | s
  · exact (isZero_zero _).eq_of_src _ _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The inclusion of the diagrams of sections into the augmented ones, naturally. -/
def toAugmentedDiagram :
    (X.hasQuasicoherentTerms).ι ⋙ sectionsSystem U ⋙ toModules hU ⟶ augmentedDiagram hU where
  app K := Functor.whiskerLeft (monotone_index (ι := ι)).functor (toAugmentedIndexed hU K)
  naturality _ _ φ := (Functor.whiskerLeft_comp _ _ _).symm.trans
    ((congrArg (Functor.whiskerLeft (monotone_index (ι := ι)).functor)
      (toAugmentedIndexed_naturality hU φ)).trans (Functor.whiskerLeft_comp _ _ _))

omit [X.IsSeparated] in
/-- A map of sheaves of modules is bijective on the sections over an open if a composite with it
and its first factor are bijective over a smaller open to which the sections restrict
bijectively. -/
private lemma bijective_app_of_res {M A B : X.Modules} {a : M ⟶ A} {b : M ⟶ B} {f : A ⟶ B}
    (hf : a ≫ f = b) {V W : X.Opens} (h : V ≤ W) (ha : Function.Bijective (a.app V))
    (hb : Function.Bijective (b.app V)) (hA : Function.Bijective (A.res h))
    (hB : Function.Bijective (B.res h)) : Function.Bijective (f.app W) := by
  subst hf
  have hV : Function.Bijective (f.app V) := (Function.Bijective.of_comp_iff _ ha).1 hb
  refine (Function.Bijective.of_comp_iff' hB _).1 ?_
  exact (funext fun x ↦ (res_app f h x).symm : (f.app V) ∘ _ = _ ∘ (f.app W)) ▸ hV.comp hA

/-- The restrictions of the augmented diagram towards an index are bijective on sections over the
affine opens inside its member. -/
lemma bijective_augmentedMap_app (K : QCplx X) {a : WithBot {s : Finset ι // s.Nonempty}}
    {t : {s : Finset ι // s.Nonempty}} (h : a ≤ some t) {W : X.Opens} (hW : IsAffineOpen W)
    (ht : ∀ x ∈ W, x ∈ t.1.inf U ∨ ∃ s, a = some s ∧ x ∉ s.1.inf U) (n : ℤ) :
    Function.Bijective (((augmentedMap hU K h).f n).app W) := by
  rcases a with _ | s
  · refine (isAffineOpen_index_inf hU t).bijective_toModuleOn_app (K.obj.X n) hW fun x hx ↦ ?_
    exact (ht x hx).resolve_right fun ⟨_, e, _⟩ ↦ by simp at e
  · have hs := isAffineOpen_index_inf hU s
    have htU := isAffineOpen_index_inf hU t
    have hle : t.1.inf U ≤ s.1.inf U := inf_le_inf_of_le (WithBot.coe_le_coe.1 h)
    let V := t.1.inf U ⊓ W
    have hsV : s.1.inf U ⊓ W ≤ V := fun x ⟨hxs, hxW⟩ ↦ ⟨(ht x hxW).resolve_right fun ⟨_, e, hx⟩ ↦
      hx (Option.some_injective _ e ▸ hxs), hxW⟩
    let M := K.obj.X n
    let g := (((sectionsSystem U).obj K.obj).map (WithBot.coe_le_coe.1 h) n)
    let f := hs.moduleOnMap htU hle g
    have hg : hs.toModuleOn M ≫ f = htU.toModuleOn M :=
      hs.toModuleOn_comp_moduleOnMap M hle g fun _ ↦ rfl
    exact bijective_app_of_res hg (inf_le_right : V ≤ W)
      (hs.bijective_toModuleOn_app M (htU.inf hW) (inf_le_left.trans hle))
      (htU.bijective_toModuleOn_app M (htU.inf hW) inf_le_left)
      (hs.bijective_res_moduleOn inf_le_right hsV)
      (htU.bijective_res_moduleOn inf_le_right le_rfl)

namespace Scheme

open _root_.AlgebraicGeometry.Scheme

variable [LinearOrder ι] [Fintype ι]

/-- The Čech complex of the sections over the intersections. -/
def cechSections : QCplx X ⥤ CochainComplex X.Modules ℤ :=
  augmentedDiagram hU ⋙ AlternatingCech.cech ι X.Modules

/-- The Čech complex of the semifree resolutions of the sections over the intersections. -/
def cechResolution : QCplx X ⥤ CochainComplex X.Modules ℤ :=
  (X.hasQuasicoherentTerms).ι ⋙ resolutionSystem U ⋙ toModules hU ⋙
    AlternatingCech.cech ι X.Modules

/-- A complex maps to the Čech complex of its sections. -/
def toCechSections : (X.hasQuasicoherentTerms).ι ⟶ cechSections hU where
  app K := AlternatingCech.augmentation ((augmentedDiagram hU).obj K)
  naturality _ _ φ := (AlternatingCech.augmentation_naturality ((augmentedDiagram hU).map φ)).symm

/-- The Čech complex of the resolutions maps to that of the sections. -/
def resolutionToCechSections : cechResolution hU ⟶ cechSections hU :=
  Functor.whiskerRight
    (Functor.whiskerLeft (X.hasQuasicoherentTerms).ι
        (Functor.whiskerRight (resolutionSystemπ U) (toModules hU)) ≫ toAugmentedDiagram hU)
    (AlternatingCech.cech ι X.Modules)

/-- The Čech complex of the resolutions is a K-flat complex of quasi-coherent sheaves. -/
theorem isKFlatQuasicoherent_cechResolution (K : QCplx X) :
    isKFlatQuasicoherent X ((cechResolution hU).obj K) :=
  AffineSystem.isKFlatQuasicoherent_cech ((resolutionSystem U).obj K.obj)
    (isKFlat_resolutionSystem U K.obj)

/-- The Čech complex of the sections of a K-flat complex of quasi-coherent sheaves is one. -/
theorem isKFlatQuasicoherent_cechSections (K : QCplx X) (hK : isKFlatQuasicoherent X K.obj) :
    isKFlatQuasicoherent X ((cechSections hU).obj K) := by
  refine isKFlatQuasicoherent_total (AlternatingCech.isUpperFamily_nonemptyFamily ι) _
    fun s hs ↦ ?_
  have hs' := AlternatingCech.mem_nonemptyFamily.1 hs
  change isKFlatQuasicoherent X (augmentedObj hU K (index ι s))
  rw [index_of_nonempty hs']
  exact isKFlatQuasicoherent_sheafFunctor_obj hU ⟨s, hs'⟩
    (hK.2 _ (isAffineOpen_finset_inf hU hs'))

/-- The Čech complex of the resolutions is quasi-isomorphic to that of the sections. -/
theorem quasiIso_resolutionToCechSections (K : QCplx X) :
    QuasiIso ((resolutionToCechSections hU).app K) := by
  refine AlternatingCech.quasiIso_mapTotal _ _ fun s hs ↦ ?_
  have hs' := AlternatingCech.mem_nonemptyFamily.1 hs
  have h₀ : QuasiIso ((indexedNatTrans hU ((resolutionSystemπ U).app K.obj)).app (index ι s)) := by
    rw [index_of_nonempty hs']
    have := quasiIso_resolutionSystemπ U K.obj ⟨s, hs'⟩
    exact quasiIso_sheafFunctor_map hU ⟨s, hs'⟩ (((resolutionSystemπ U).app K.obj).app ⟨s, hs'⟩)
  have h₁ : QuasiIso (((toModules hU).map ((resolutionSystemπ U).app K.obj)).app s) := h₀
  have h₂ : QuasiIso ((toAugmentedIndexed hU K).app (index ι s)) := by
    rw [index_of_nonempty hs']
    exact inferInstanceAs (QuasiIso (𝟙 _))
  exact quasiIso_comp_app _ (toAugmentedDiagram hU) K s
    (F' := (toModules hU).obj ((resolutionSystem U).obj K.obj))
    (G' := (toModules hU).obj ((sectionsSystem U).obj K.obj))
    (α' := (toModules hU).map ((resolutionSystemπ U).app K.obj)) rfl rfl .rfl h₁ h₂

/-- For a cover, a complex with quasi-coherent terms is quasi-isomorphic to the Čech complex of
its sections. -/
theorem quasiIso_toCechSections (hcov : ⨆ i, U i = ⊤) (K : QCplx X) :
    QuasiIso ((toCechSections hU).app K) := by
  have hqc (s : Finset ι) : X.hasQuasicoherentTerms (((augmentedDiagram hU).obj K).obj s) := by
    change X.hasQuasicoherentTerms (augmentedObj hU K (index ι s))
    rcases index ι s with _ | s
    · exact K.property
    · exact fun n ↦ (isAffineOpen_index_inf hU s).isQuasicoherent_moduleOn _
  refine quasiIso_of_moduleSections_of_cover U hcov _ K.property (fun n ↦ ?_) fun W hW ⟨j, hj⟩ ↦ ?_
  · have (s : AlternatingCech.nonemptyFamily ι) :
        ((((augmentedDiagram hU).obj K).obj s.1).X (n + 1 - (s.1.card : ℤ))).IsQuasicoherent :=
      hqc s.1 _
    exact isQuasicoherent_pi fun s : AlternatingCech.nonemptyFamily ι ↦
      (((augmentedDiagram hU).obj K).obj s.1).X (n + 1 - (s.1.card : ℤ))
  let F := openModuleSections W
  let G := (augmentedDiagram hU).obj K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)
  have : QuasiIso (AlternatingCech.augmentation G) := by
    refine AlternatingCech.quasiIso_augmentation G j fun s _ ↦ ?_
    have hne : (insert j s).Nonempty := Finset.insert_nonempty j s
    have key : ∀ (a b : WithBot {s : Finset ι // s.Nonempty}) (h : a ≤ b), a = index ι s →
        b = some ⟨insert j s, hne⟩ →
        IsIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (augmentedMap hU K h)) := by
      rintro a _ h ha rfl
      have (n : ℤ) : IsIso (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (augmentedMap hU K h)).f n) := by
        change IsIso (F.map ((augmentedMap hU K h).f n))
        refine (ConcreteCategory.isIso_iff_bijective _).2
          (bijective_augmentedMap_app hU K h hW (fun x hx ↦ ?_) n)
        by_cases hs : s.Nonempty
        · by_cases hxs : x ∈ s.inf U
          · left
            change x ∈ (insert j s).inf U
            rw [Finset.inf_insert]
            exact ⟨hj hx, hxs⟩
          · exact Or.inr ⟨⟨s, hs⟩, ha.trans (index_of_nonempty hs), hxs⟩
        · left
          change x ∈ (insert j s).inf U
          rw [Finset.not_nonempty_iff_eq_empty.1 hs]
          simpa using hj hx
      exact HomologicalComplex.Hom.isIso_of_components _
    have := key _ _ (monotone_index (Finset.subset_insert j s)) rfl (index_of_nonempty hne)
    exact (inferInstance : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (augmentedMap hU K (monotone_index (Finset.subset_insert j s)))))
  rw [← quasiIso_iff_comp_right _
    (AlternatingCech.mapTotalIso F (AlternatingCech.isUpperFamily_nonemptyFamily ι) _).hom]
  exact (Scheme.Modules.map_augmentation (ι := ι) F ((augmentedDiagram hU).obj K)).symm ▸ this

end Scheme

end SatakeTheory.RankOne.AlgebraicGeometry
