/-
Pushforwards of direct images along contracting sections of a projection.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ComorphismPairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardSupport
import Canon.Lemmas.StatementNotions.KernelCalculus.Abstract.Pointwise

/-!
# Pushforwards of direct images along contracting sections of a projection

Let `ρ` be an affine morphism `V ⟶ Y × V` that is a section of the second projection, such as the
graph of a morphism to `Y`.  Over an open `T` of `V` the Čech complex in the charts of `Y` of a
direct image along `ρ` has the values on the opens `ρ.base (S, T)`.  If some chart `j` pulls back
to all of `T`, it contracts, so the derived pushforward of a direct image is the identity.

## Main results

*
  `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Comorphism.IsSectionOf.derivedPushforwardImageIso`
  -/

open CategoryTheory KernelCalculus.CategoryTheory CategoryTheory.Linear
  CategoryTheory.Linear.RightModule Limits ComplexShape

open LaurentCoaction

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {Q : Type} [Preorder Q] {V : GradedRingDiagram Q}

/-- Restriction between mutually contained opens is invertible. -/
theorem isIso_map_homComponent (M : V.Modules) {T T' : Q} (h : T ≤ T') (h' : T' ≤ T) (d : ℤ) :
    IsIso (M.obj.map (homComponent (X := V) h d d 1)) := by
  have e {T T' : Q} (h : T ≤ T') (h' : T' ≤ T) :
      homComponent (X := V) h d d 1 ≫ homComponent h' d d 1 = 𝟙 (⟨T, d⟩ : V.Site) := by
    refine Subtype.ext ((Site.comp_coe_eq _ _ h').trans ?_)
    rw [homComponent_coe h (by rw [sub_self]; exact one_mem_piece _),
      homComponent_coe h' (by rw [sub_self]; exact one_mem_piece _), map_one, mul_one]
    rfl
  have : IsIso (homComponent (X := V) h d d 1) := ⟨homComponent h' d d 1, e h h', e h' h⟩
  infer_instance

/-- Restrictions compose. -/
theorem homComponent_comp {T T' T'' : Q} (h : T ≤ T') (h' : T' ≤ T'') (d : ℤ) :
    homComponent (X := V) h d d 1 ≫ homComponent h' d d 1 =
      homComponent (h.trans h') d d 1 := by
  refine Subtype.ext ((Site.comp_coe_eq _ _ h').trans ?_)
  rw [homComponent_coe h (by rw [sub_self]; exact one_mem_piece _),
    homComponent_coe h' (by rw [sub_self]; exact one_mem_piece _),
    homComponent_coe (h.trans h') (by rw [sub_self]; exact one_mem_piece _), map_one, mul_one]

/-- Restrictions commute with maps of sites that have the same functions. -/
theorem comp_homComponent {B B' : V.Site} {T T' : Q} (f : B ⟶ B')
    (g : (⟨T, B.wt⟩ : V.Site) ⟶ ⟨T', B'.wt⟩) (h : B.pos ≤ T) (h' : B'.pos ≤ T')
    (hg : g.1 = V.res h' f.1) (hmono : f ≠ 0 → T ≤ T') :
    f ≫ (homComponent h' B'.wt B'.wt 1 : B' ⟶ ⟨T', B'.wt⟩) =
      (homComponent h B.wt B.wt 1 : B ⟶ ⟨T, B.wt⟩) ≫ g := by
  by_cases hf : f = 0
  · subst hf
    obtain rfl : g = 0 := Subtype.ext (hg.trans (map_zero _))
    rw [zero_comp, comp_zero]
  · refine Subtype.ext ((Site.comp_coe_eq _ _ h').trans
      (Eq.trans ?_ (Site.comp_coe_eq _ _ (hmono hf)).symm))
    rw [homComponent_coe h (by rw [sub_self]; exact one_mem_piece _),
      homComponent_coe h' (by rw [sub_self]; exact one_mem_piece _), map_one, one_mul, mul_one]
    exact hg.symm

namespace Comorphism

open _root_.AlgebraicGeometry.GradedRingDiagram.Comorphism

/-- Enlarging opens, with restriction of functions. -/
def enlarge (σ : Q → Q) (hσ : Monotone σ) (le : ∀ T, T ≤ σ T) : Comorphism V V where
  base := σ
  base_monotone := hσ
  app T := V.res (le T)
  natural h f := by rw [V.res_trans, V.res_trans]
  app_mem_piece h := res_mem_piece _ h

/-- Enlarging opens more. -/
def enlargeHom {σ τ : Q → Q} {hσ : Monotone σ} {hτ : Monotone τ} {le : ∀ T, T ≤ σ T}
    {le' : ∀ T, T ≤ τ T} (h : ∀ T, σ T ≤ τ T) :
    (enlarge (V := V) σ hσ le).siteFunctor ⟶ (enlarge (V := V) τ hτ le').siteFunctor where
  app B := homComponent (h B.pos) B.wt B.wt 1
  naturality B B' f := by
    let g : (⟨τ B.pos, B.wt⟩ : V.Site) ⟶ ⟨τ B'.pos, B'.wt⟩ :=
      (enlarge (V := V) τ hτ le').siteFunctor.map f
    refine comp_homComponent ((enlarge (V := V) σ hσ le).siteFunctor.map f) g (h B.pos) (h B'.pos)
      (V.res_trans _ _ f.1).symm fun hf => ?_
    refine hτ (Classical.byContradiction fun hB => hf ?_)
    exact Subtype.ext ((congrArg (V.res (le B'.pos)) (f.2.2 hB)).trans (map_zero _))

variable {P : Type} [Preorder P] {W : GradedRingDiagram P}

/-- A map of direct images from one of functors of opens and weights. -/
def directImageMap {ρ ρ' : Comorphism W V} (η : ρ.siteFunctor ⟶ ρ'.siteFunctor) :
    ρ.directImage ⟶ ρ'.directImage where
  app M := ObjectProperty.homMk (Functor.whiskerRight η M.obj)
  naturality _ _ φ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    (φ.hom.naturality (η.app B)).symm

namespace IsSectionOf

variable {ι : Type} [LinearOrder ι] {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  [Fintype ι] [Nonempty ι] {ρ : Comorphism (Y.prod V) V} (hρ : ρ.IsSectionOf (Map.snd Y V))

variable (ρ) in
/-- The open over `T` of a set of charts, `T` itself for the empty set. -/
def chartImage (S : Finset ι) (T : Q) : Q :=
  if S.Nonempty then ρ.base (chartPos S, T) else T

omit [LinearOrder ι] in
include hρ in
theorem le_chartImage (S : Finset ι) (T : Q) : T ≤ chartImage ρ S T := by
  unfold chartImage
  split_ifs
  · exact hρ.base_le (chartPos S, T)
  · exact le_rfl

omit [LinearOrder ι] in
include hρ in
theorem chartImage_mono {S S' : Finset ι} (h : S ⊆ S') (T : Q) :
    chartImage ρ S T ≤ chartImage ρ S' T := by
  by_cases hS : S.Nonempty
  · rw [chartImage, chartImage, if_pos hS, if_pos (hS.mono h)]
    exact ρ.base_monotone ⟨chartPos_mono hS h, le_rfl⟩
  · exact (if_neg hS).le.trans (le_chartImage hρ S' T)

omit [LinearOrder ι] in
theorem chartImage_monotone (S : Finset ι) : Monotone (chartImage ρ S) := fun T T' h => by
  unfold chartImage
  split_ifs
  · exact ρ.base_monotone ⟨le_rfl, h⟩
  · exact h

/-- Enlarging opens to those over a set of charts. -/
@[reducible] def chartComorphism (S : Finset ι) : Comorphism V V :=
  enlarge (chartImage ρ S) (chartImage_monotone S) (le_chartImage hρ S)

/-- Adding charts. -/
@[reducible] def chartHom {S S' : Finset ι} (h : S ⊆ S') :
    (chartComorphism hρ S).siteFunctor ⟶ (chartComorphism hρ S').siteFunctor :=
  enlargeHom (chartImage_mono hρ h)

/-- The direct images over the sets of charts, with the identity at the empty set. -/
def chartSystem : V.Modules ⥤ Finset ι ⥤ V.Modules where
  obj M :=
    { obj := fun S => (chartComorphism hρ S).directImage.obj M
      map := fun h => (directImageMap (chartHom hρ (leOfHom h))).app M
      map_id := fun S => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B => by
        refine (congrArg M.obj.map (Subtype.ext ?_)).trans (M.obj.map_id _)
        exact homComponent_coe _ (by rw [sub_self]; exact one_mem_piece _)
      map_comp := fun h h' => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
        (congrArg M.obj.map (homComponent_comp _ _ B.wt).symm).trans (M.obj.map_comp _ _) }
  map {M N} φ :=
    { app := fun S => (chartComorphism hρ S).directImage.map φ
      naturality := fun S S' h =>
        ((directImageMap (chartHom hρ (leOfHom h))).naturality φ).symm }

instance : (chartSystem hρ).Additive where
  map_add := NatTrans.ext <| funext fun _ => rfl

/-- The identity to the value at the empty set. -/
def toChartSystem : 𝟭 V.Modules ⟶ chartSystem hρ ⋙ (evaluation _ _).obj ∅ where
  app M := ObjectProperty.homMk
    { app := fun B => M.obj.map (homComponent (le_chartImage hρ ∅ B.pos) B.wt B.wt 1)
      naturality := fun B B' f =>
        (M.obj.map_comp _ _).symm.trans ((congrArg M.obj.map (comp_homComponent f
          ((chartComorphism hρ ∅).siteFunctor.map f) (le_chartImage hρ ∅ B.pos)
          (le_chartImage hρ ∅ B'.pos) rfl fun hf => chartImage_monotone (ρ := ρ) ∅
            (Classical.byContradiction fun hB => hf (Subtype.ext (f.2.2 hB))))).trans
            (M.obj.map_comp _ _)) }
  naturality _ _ φ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
    (φ.hom.naturality _).symm

instance isIso_toChartSystem : IsIso (toChartSystem hρ) := by
  have (M : V.Modules) : IsIso ((toChartSystem hρ).app M) := by
    have : ∀ B, IsIso ((valueAt ℂ B).map ((toChartSystem hρ).app M)) := fun B =>
      isIso_map_homComponent M (le_chartImage hρ ∅ B.pos) (if_neg Finset.not_nonempty_empty).le _
    exact (jointlyReflectIsomorphisms_valueAt (k := ℂ) (D := V.Site)).isIso _
  exact NatIso.isIso_of_isIso_app _

omit [LinearOrder ι] in
theorem app_siteHom {S S' : Finset ι} (hS : S.Nonempty) (h : S ⊆ S') {B B' : V.Site}
    (f : B ⟶ B') :
    ρ.app (chartPos S', B'.pos) (siteHom (X := Y) (chartPos_mono hS h) f).1 =
      V.res (hρ.base_le (chartPos S', B'.pos)) f.1 :=
  hρ.app_app (chartPos S', B'.pos) f.1

/-- The transition map from an open over the charts to the chosen one. -/
def toChartImage {S : Finset ι} (hS : S.Nonempty) (B : V.Site) :
    ρ.siteFunctor.obj (siteAt Y V (chartPos S) B) ⟶
      (chartComorphism hρ S).siteFunctor.obj B :=
  homComponent (show ρ.base (chartPos S, B.pos) ≤ chartImage ρ S B.pos from (if_pos hS).ge)
    B.wt B.wt 1

omit [LinearOrder ι] in
theorem toChartImage_naturality {S S' : Finset ι} (hS : S.Nonempty) (h : S ⊆ S') {B B' : V.Site}
    (f : B ⟶ B') :
    ρ.siteFunctor.map (siteHom (X := Y) (chartPos_mono hS h) f) ≫
        toChartImage hρ (hS.mono h) B' =
      toChartImage hρ hS B ≫ (chartComorphism hρ S).siteFunctor.map f ≫
        (chartHom hρ h).app B' := by
  have hle : ρ.base (chartPos S', B'.pos) ≤ chartImage ρ S' B'.pos := (if_pos (hS.mono h)).ge
  let g : (⟨chartImage ρ S B.pos, B.wt⟩ : V.Site) ⟶ ⟨chartImage ρ S' B'.pos, B'.wt⟩ :=
    (chartComorphism hρ S).siteFunctor.map f ≫
      (chartHom hρ h).app B'
  have hg : g.1 = V.res (le_chartImage hρ S' B'.pos) f.1 :=
    (Site.comp_coe_eq _ _ (chartImage_mono hρ h B'.pos)).trans <|
      (congrArg₂ (· * ·) (V.res_trans (le_chartImage hρ S B'.pos) _ f.1)
        (homComponent_coe _ (by rw [sub_self]; exact one_mem_piece _))).trans (mul_one _)
  refine comp_homComponent (ρ.siteFunctor.map (siteHom (X := Y) (chartPos_mono hS h) f)) g
    (show ρ.base (chartPos S, B.pos) ≤ chartImage ρ S B.pos from (if_pos hS).ge) hle
    (hg.trans ((congrArg (V.res hle) (app_siteHom hρ hS h f)).trans (V.res_trans _ _ _)).symm)
    fun hf => ?_
  refine (chartImage_monotone S (Classical.byContradiction fun hB => hf ?_)).trans
    (chartImage_mono hρ h B'.pos)
  exact Subtype.ext ((app_siteHom hρ hS h f).trans
    ((congrArg (V.res _) (f.2.2 hB)).trans (map_zero _)))

/-- The value of the system of a direct image at a non-empty set of charts. -/
def imageSystemApp (M : V.Modules) {S : Finset ι} (hS : S.Nonempty) :
    sndObj chartPos (ρ.directImage.obj M) S ⟶ (chartComorphism hρ S).directImage.obj M :=
  ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom
        ((M.obj.map (toChartImage hρ hS B)).hom ∘ₗ LinearMap.proj ⟨hS⟩)
      naturality := fun B B' f => ModuleCat.hom_ext <| LinearMap.ext fun x => by
        show M.obj.map (toChartImage hρ hS B')
            (M.obj.map (ρ.siteFunctor.map (siteHom le_rfl f)) (sndAt x hS)) =
          M.obj.map ((chartComorphism hρ S).siteFunctor.map f)
            (M.obj.map (toChartImage hρ hS B) (sndAt x hS))
        refine (map_comp_elem M _ _ _).trans (Eq.trans ?_ (map_comp_elem M _ _ _).symm)
        refine congrArg (fun g => M.obj.map g (sndAt x hS)) ?_
        refine (toChartImage_naturality hρ hS (Finset.Subset.refl S) f).trans ?_
        refine congrArg (toChartImage hρ hS B ≫ ·)
          (Eq.trans (congrArg (_ ≫ ·) (Subtype.ext ?_)) (Category.comp_id _))
        exact homComponent_coe _ (by rw [sub_self]; exact one_mem_piece _) }

/-- The system of a direct image to the direct images over the sets of charts. -/
def imageSystemMap :
    ρ.directImage ⋙ sndSystem chartPos (fun hS h => chartPos_mono hS h) ⟶ chartSystem hρ where
  app M :=
    { app := fun S => if hS : S.Nonempty then imageSystemApp hρ M hS else 0
      naturality := fun S S' h => by
        by_cases hS : S.Nonempty
        · refine (congrArg (_ ≫ ·) (dif_pos (hS.mono (leOfHom h)))).trans
            (Eq.trans ?_ (congrArg (· ≫ _) (dif_pos hS).symm))
          refine ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
            ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
          show M.obj.map (toChartImage hρ (hS.mono (leOfHom h)) B)
              (sndAt ((sndTrans chartPos (fun hS h => chartPos_mono hS h)
                (ρ.directImage.obj M) (leOfHom h)).hom.app B x) (hS.mono (leOfHom h))) =
            M.obj.map ((chartHom hρ (leOfHom h)).app B)
              (M.obj.map (toChartImage hρ hS B) (sndAt x hS))
          refine (congrArg _ (sndTrans_apply chartPos (fun hS h => chartPos_mono hS h)
            (ρ.directImage.obj M) (leOfHom h) hS _ _ x)).trans ?_
          refine (map_comp_elem M _ _ _).trans (Eq.trans ?_ (map_comp_elem M _ _ _).symm)
          refine congrArg (fun g => M.obj.map g (sndAt x hS)) ?_
          refine (toChartImage_naturality hρ hS (leOfHom h) (𝟙 B)).trans ?_
          refine congrArg (toChartImage hρ hS B ≫ ·) ?_
          rw [CategoryTheory.Functor.map_id, Category.id_comp]
        · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hS
          exact (isZero_sndObj_empty (ρ.directImage.obj M)).eq_of_src _ _ }
  naturality M N φ := NatTrans.ext <| funext fun S => by
    by_cases hS : S.Nonempty
    · show sndMap chartPos (ρ.directImage.map φ) S ≫
          (if hS : S.Nonempty then imageSystemApp hρ N hS else 0) =
        (if hS : S.Nonempty then imageSystemApp hρ M hS else 0) ≫
          (chartComorphism hρ S).directImage.map φ
      rw [dif_pos hS, dif_pos hS]
      exact ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
        ModuleCat.hom_ext <| LinearMap.ext fun x =>
          (app_map φ (toChartImage hρ hS B) (sndAt x hS)).symm
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hS
      exact (isZero_sndObj_empty (ρ.directImage.obj M)).eq_of_src _ _

omit [LinearOrder ι] in
theorem isIso_imageSystemMap_app (M : V.Modules) {S : Finset ι} (hS : S.Nonempty) :
    IsIso (((imageSystemMap hρ).app M).app S) := by
  rw [show ((imageSystemMap hρ).app M).app S = imageSystemApp hρ M hS from dif_pos hS]
  have : ∀ B, IsIso ((valueAt ℂ B).map (imageSystemApp hρ M hS)) := fun B => by
    have hle : ρ.base (chartPos S, B.pos) ≤ chartImage ρ S B.pos := (if_pos hS).ge
    have : IsIso (M.obj.map (toChartImage hρ hS B)) :=
      isIso_map_homComponent M hle (if_pos hS).le B.wt
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    exact (ConcreteCategory.bijective_of_isIso (M.obj.map (toChartImage hρ hS B))).comp
      ⟨fun x y hxy => sndAt_ext fun _ => hxy, fun y => ⟨fun _ => y, rfl⟩⟩
  exact (jointlyReflectIsomorphisms_valueAt (k := ℂ) (D := V.Site)).isIso
    (imageSystemApp hρ M hS)

/-- Some chart pulls back to all of every open. -/
def HasWholeChart (ρ : Comorphism (Y.prod V) V) : Prop :=
  ∀ T : Q, ∃ j : ι, ∀ S : Finset ι, chartImage ρ (insert j S) T ≤ chartImage ρ S T

/-- The complexes to the Čech complexes of the system of charts. -/
def contractionMap :
    𝟭 (CochainComplex V.Modules ℤ) ⟶
      AlternatingCech.totalOn (chartSystem hρ) (AlternatingCech.isUpperFamily_nonemptyFamily ι) :=
  (Functor.mapHomologicalComplexIdIso V.Modules (up ℤ)).inv ≫
    NatTrans.mapHomologicalComplex (toChartSystem hρ) (up ℤ) ≫
    { app := fun K => AlternatingCech.augmentation ((AlternatingCech.system (chartSystem hρ)).obj K)
      naturality := fun _ _ f =>
        (AlternatingCech.augmentation_naturality
          ((AlternatingCech.system (chartSystem hρ)).map f)).symm }

include hρ in
theorem quasiIso_contractionMap (hj : HasWholeChart ρ) (K : CochainComplex V.Modules ℤ) :
    QuasiIso ((contractionMap hρ).app K) := by
  let G := (AlternatingCech.system (chartSystem hρ)).obj K
  have : QuasiIso (AlternatingCech.augmentation G) := quasiIso_of_valueAt _ fun B => by
    let F := valueAt ℂ B
    obtain ⟨j, hj⟩ := hj B.pos
    have : QuasiIso (AlternatingCech.augmentation (G ⋙ F.mapHomologicalComplex (up ℤ))) := by
      refine AlternatingCech.quasiIso_augmentation _ j fun S _ => ?_
      have hcomp (p : ℤ) : IsIso (((F.mapHomologicalComplex (up ℤ)).map
          (FinsetComplex.trans G (Finset.subset_insert j S))).f p) :=
        isIso_map_homComponent (K.X p) (chartImage_mono hρ (Finset.subset_insert j S) B.pos)
          (hj S) B.wt
      have : IsIso ((F.mapHomologicalComplex (up ℤ)).map
          (FinsetComplex.trans G (Finset.subset_insert j S))) :=
        HomologicalComplex.Hom.isIso_of_components _
      exact inferInstanceAs (QuasiIso ((F.mapHomologicalComplex (up ℤ)).map
        (FinsetComplex.trans G (Finset.subset_insert j S))))
    have h := AlternatingCech.map_augmentation_mapTotalIso F G
    rw [← HomologicalComplex.mem_quasiIso_iff] at this ⊢
    rw [← h] at this
    exact (MorphismProperty.cancel_right_of_respectsIso (HomologicalComplex.quasiIso _ _) _ _).1
      this
  show QuasiIso ((Functor.mapHomologicalComplexIdIso V.Modules (up ℤ)).inv.app K ≫
    (NatIso.mapHomologicalComplex (asIso (toChartSystem hρ)) (up ℤ)).hom.app K ≫
      AlternatingCech.augmentation G)
  have hs : IsIso ((NatIso.mapHomologicalComplex (asIso (toChartSystem hρ)) (up ℤ)).hom.app K) :=
    ((NatIso.mapHomologicalComplex (asIso (toChartSystem hρ)) (up ℤ)).app K).isIso_hom
  exact quasiIso_comp _ _ (hφ' := quasiIso_comp _ _ (hφ := quasiIso_of_isIso _) (hφ' := this))

/-- The Čech complexes of the direct images to those of the system of charts. -/
def imageTotalMap :
    ρ.directImage.mapHomologicalComplex (up ℤ) ⋙ pushforwardComplex Y V ⟶
      AlternatingCech.totalOn (chartSystem hρ) (AlternatingCech.isUpperFamily_nonemptyFamily ι) :=
  (AlternatingCech.totalOnPrecompIso
      (sndSystem chartPos (fun hS h => chartPos_mono hS h))
      (AlternatingCech.isUpperFamily_nonemptyFamily ι) ρ.directImage).hom ≫
    AlternatingCech.totalOnMap _ (imageSystemMap hρ)

include hρ in
theorem quasiIso_imageTotalMap :
    (HomologicalComplex.quasiIso V.Modules (up ℤ)).functorCategory _ (imageTotalMap hρ) :=
  quasiIso_functorCategory_comp (γ := imageTotalMap hρ)
    (α := (AlternatingCech.totalOnPrecompIso (sndSystem chartPos (fun hS h => chartPos_mono hS h))
      (AlternatingCech.isUpperFamily_nonemptyFamily ι) ρ.directImage).hom)
    (β := AlternatingCech.totalOnMap _ (imageSystemMap hρ)) rfl inferInstance
    (AlternatingCech.quasiIso_totalOnMap _ _ fun M _ hS =>
      isIso_imageSystemMap_app hρ M (AlternatingCech.mem_nonemptyFamily.1 hS))

/-- **The derived pushforward of direct images along a contracting section is the identity.** -/
def derivedPushforwardImageIso (hj : HasWholeChart ρ) :
    ρ.directImage.mapDerivedCategory ⋙ derivedPushforwardSnd Y V ≅
      𝟭 (DerivedCategory V.Modules) :=
  have : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso V.Modules (up ℤ))
      ((ρ.directImage.mapHomologicalComplex (up ℤ) ⋙ pushforwardComplex Y V) ⋙ DerivedCategory.Q)
      (ρ.directImage.mapDerivedCategory ⋙ derivedPushforwardSnd Y V) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ρ.directImage.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (CochainComplex.descendFactors (pushforwardComplex Y V)) ≪≫
      (Functor.associator _ _ _).symm⟩
  have := isIso_whiskerRight_Q (quasiIso_imageTotalMap hρ)
  have := isIso_whiskerRight_Q (α := contractionMap hρ) fun K =>
    (HomologicalComplex.mem_quasiIso_iff _).2 (quasiIso_contractionMap hρ hj K)
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso V.Modules (up ℤ))
    ((ρ.directImage.mapHomologicalComplex (up ℤ) ⋙ pushforwardComplex Y V) ⋙ DerivedCategory.Q)
    DerivedCategory.Q _ _
    (asIso (Functor.whiskerRight (imageTotalMap hρ) DerivedCategory.Q) ≪≫
    (asIso (Functor.whiskerRight (contractionMap hρ) DerivedCategory.Q)).symm ≪≫
    Functor.leftUnitor _)

end IsSectionOf

end Comorphism

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
