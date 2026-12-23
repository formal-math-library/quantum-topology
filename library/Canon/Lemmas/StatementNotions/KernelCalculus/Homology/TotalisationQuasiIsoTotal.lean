/-
Totalised transformations at total complexes.
-/
import Canon.Lemmas.Algebra.Homology.BifunctorRows
import Canon.Lemmas.Algebra.Homology.IteratedTotal
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.TwoSidedBar.CompositeTensor

/-!
# Totalised transformations at total complexes

If a transformation of complex-valued functors preserving coproducts totalises to a
quasi-isomorphism at every column of a bicomplex, it does so at the total complex, provided the
bicomplex is bounded above or its columns depend functorially on the terms of a complex and the
functors preserve monomorphisms.

## Main results

* `KernelCalculus.HomologicalComplex₂.totalisesToQuasiIso_total_of_le`
* `KernelCalculus.HomologicalComplex₂.totalisesToQuasiIso_totalisation`
* `KernelCalculus.HomologicalComplex₂.preservesMonomorphisms_totalisation_of_jointlyReflect`
-/

noncomputable section

open CategoryTheory Limits ComplexShape

universe v u v' u'

namespace KernelCalculus.HomologicalComplex₂

open _root_.HomologicalComplex₂

/-- A natural transformation is a quasi-isomorphism at isomorphic objects together. -/
theorem quasiIso_app_of_iso {A B : Type*} [Category* A] [Category* B] [Abelian B]
    {F G : A ⥤ CochainComplex B ℤ} (τ : F ⟶ G) {E E' : A} (e : E ≅ E') (h : QuasiIso (τ.app E)) :
    QuasiIso (τ.app E') :=
  (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (F.mapIso e) (G.mapIso e) (τ.naturality e.hom))).1 h

variable {A₂ : Type*} [Category* A₂] [Abelian A₂]
  {B : Type u'} [Category.{v'} B] [Abelian B]
  [∀ K : HomologicalComplex₂ A₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {Φ Φ' : A₂ ⥤ CochainComplex B ℤ} [Φ.Additive] [Φ'.Additive]

omit [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)] in
/-- The comparison of totals is natural in the functor. -/
theorem totalMapComparison_comp_app (τ : Φ ⟶ Φ') (W : HomologicalComplex₂ A₂ (up ℤ) (up ℤ)) :
    total.map ((NatTrans.mapHomologicalComplex (NatTrans.mapHomologicalComplex τ (up ℤ))
        (up ℤ)).app W) (up ℤ) ≫ totalMapComparison Φ' W =
      totalMapComparison Φ W ≫
        (NatTrans.mapHomologicalComplex τ (up ℤ)).app (W.total (up ℤ)) := by
  refine HomologicalComplex.hom_ext _ _ fun n => total.hom_ext _ fun p q h => ?_
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker (ιTotal_map _ _ _ (up ℤ) p q n h) _).trans
    ((Category.assoc _ _ _).trans ?_))
  refine (whisker_eq _ (ι_totalMapComparison_f Φ' W p q n h)).trans ?_
  refine Eq.trans ?_ ((eq_whisker (ι_totalMapComparison_f Φ W p q n h) _).symm.trans
    (Category.assoc _ _ _))
  exact (τ.naturality _).symm

variable [∀ J : Type, HasColimitsOfShape (Discrete J) B]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) Φ]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) Φ']

omit [∀ K : HomologicalComplex₂ A₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ J : Type, HasColimitsOfShape (Discrete J) B]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) Φ]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) Φ'] in
/-- The totalised transformation is a quasi-isomorphism at a complex. -/
def TotalisesToQuasiIso (τ : Φ ⟶ Φ') (E : CochainComplex A₂ ℤ) : Prop :=
  QuasiIso ((totalisationMap τ).app E)

omit [∀ K : HomologicalComplex₂ A₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ J : Type, HasColimitsOfShape (Discrete J) B]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) Φ]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) Φ'] in
theorem TotalisesToQuasiIso.of_iso {τ : Φ ⟶ Φ'} {E E' : CochainComplex A₂ ℤ} (e : E ≅ E')
    (h : TotalisesToQuasiIso τ E) : TotalisesToQuasiIso τ E' :=
  quasiIso_app_of_iso (totalisationMap τ) e h

/-- The map of totals of the columns, as one of totals of totals. -/
theorem quasiIso_totalisationMap_app_total (τ : Φ ⟶ Φ')
    (W : HomologicalComplex₂ A₂ (up ℤ) (up ℤ))
    (h : QuasiIso (total.map ((NatTrans.mapHomologicalComplex (totalisationMap τ) (up ℤ)).app W)
      (up ℤ))) :
    QuasiIso ((totalisationMap τ).app (W.total (up ℤ))) := by
  let τW := (NatTrans.mapHomologicalComplex (NatTrans.mapHomologicalComplex τ (up ℤ)) (up ℤ)).app W
  have h₁ : QuasiIso (total.map (((totalFunctor B (up ℤ) (up ℤ) (up ℤ)).mapHomologicalComplex
      (up ℤ)).map τW) (up ℤ)) := h
  have h₂ : QuasiIso (total.map (total.map τW (up ℤ)) (up ℤ)) :=
    (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (iteratedTotalIso.app (mapEntries Φ W))
      (iteratedTotalIso.app (mapEntries Φ' W)) (iteratedTotalIso.hom.naturality τW).symm)).1 h₁
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    ((totalFunctor B (up ℤ) (up ℤ) (up ℤ)).mapIso (mapTotalIso Φ W))
    ((totalFunctor B (up ℤ) (up ℤ) (up ℤ)).mapIso (mapTotalIso Φ' W))
    (((totalFunctor B (up ℤ) (up ℤ) (up ℤ)).map_comp _ _).symm.trans
      ((congrArg _ (totalMapComparison_comp_app τ W).symm).trans
        ((totalFunctor B (up ℤ) (up ℤ) (up ℤ)).map_comp _ _))))).1 h₂

variable {R : Type u} [Ring R]
  [∀ L : HomologicalComplex₂ (ModuleCat.{v} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)] {σ : Type*}
  {G : σ → B ⥤ ModuleCat.{v} R} [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
  [∀ i, PreservesFiniteColimits (G i)]
  [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)]

/-- **At the total of a bicomplex bounded above it is enough to look at the columns.** -/
theorem totalisesToQuasiIso_total_of_le (hG : JointlyReflectIsomorphisms G)
    (τ : Φ ⟶ Φ') (W : HomologicalComplex₂ A₂ (up ℤ) (up ℤ)) (b : ℤ)
    (hW : ∀ p, b < p → IsZero (W.X p))
    (h : ∀ p, p ≤ b → TotalisesToQuasiIso τ (W.X p)) :
    TotalisesToQuasiIso τ (W.total (up ℤ)) := by
  refine quasiIso_totalisationMap_app_total τ W ((hG.quasiIso_iff _).2 fun i => ?_)
  let V := (G i).mapHomologicalComplex (up ℤ)
  refine quasiIso_map_totalMap (G i) _
    (quasiIso_totalMap_of_bounded _ b (fun p hp => ?_) (fun p hp => ?_) fun p => ?_)
  · exact Functor.map_isZero V (Functor.map_isZero (totalisation Φ) (hW p hp))
  · exact Functor.map_isZero V (Functor.map_isZero (totalisation Φ') (hW p hp))
  · show QuasiIso (V.map ((totalisationMap τ).app (W.X p)))
    by_cases hp : p ≤ b
    · have : QuasiIso ((totalisationMap τ).app (W.X p)) := h p hp
      exact (hG.quasiIso_iff _).1 this i
    · have : IsIso (V.map ((totalisationMap τ).app (W.X p))) := IsZero.isIso
        (Functor.map_isZero V (Functor.map_isZero (totalisation Φ) (hW p (not_le.1 hp))))
        (Functor.map_isZero V (Functor.map_isZero (totalisation Φ') (hW p (not_le.1 hp)))) _
      infer_instance

omit [∀ K : HomologicalComplex₂ A₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ J : Type, HasColimitsOfShape (Discrete J) B]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) Φ]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) Φ'] in
/-- At a complex bounded above it is enough to look at the terms. -/
theorem totalisesToQuasiIso_of_le (hG : JointlyReflectIsomorphisms G) (τ : Φ ⟶ Φ')
    (L : CochainComplex A₂ ℤ) (b : ℤ) (hL : ∀ p, b < p → IsZero (L.X p))
    (h : ∀ p, p ≤ b → QuasiIso (τ.app (L.X p))) : TotalisesToQuasiIso τ L :=
  quasiIso_totalisationMap_app_of_le hG τ L b hL h

/-- **At a totalisation it is enough to look at the values of the functor**, if the composites
preserve monomorphisms. -/
theorem totalisesToQuasiIso_totalisation {A : Type*} [Category* A] [Abelian A]
    (hG : JointlyReflectIsomorphisms G) (τ : Φ ⟶ Φ') (Γ : A ⥤ CochainComplex A₂ ℤ) [Γ.Additive]
    [(Γ ⋙ totalisation Φ).PreservesMonomorphisms] [(Γ ⋙ totalisation Φ').PreservesMonomorphisms]
    (h : ∀ M, TotalisesToQuasiIso τ (Γ.obj M)) (K : CochainComplex A ℤ) :
    TotalisesToQuasiIso τ ((totalisation Γ).obj K) :=
  quasiIso_totalisationMap_app_total τ _ (quasiIso_totalisationMap_app_of_jointlyReflect hG
    (Functor.whiskerLeft Γ (totalisationMap τ)) h K)

section Augmentation

variable {A A₁ : Type*} [Category* A] [Abelian A] [Category* A₁] [Abelian A₁]
  [∀ K : HomologicalComplex₂ A₁ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {T : A₂ ⥤ B} [T.Additive] [∀ J : Type, PreservesColimitsOfShape (Discrete J) T]
  (hG : JointlyReflectIsomorphisms G) (τ : Φ ⟶ T ⋙ HomologicalComplex.single B (up ℤ) 0)
  (C : A ⥤ CochainComplex A₁ ℤ) [C.Additive] (K : CochainComplex A ℤ)

omit [∀ J : Type, PreservesColimitsOfShape (Discrete J) Φ'] in
include hG in
/-- An augmentation at the image of a totalised resolution under a functor preserving
coproducts. -/
theorem totalisesToQuasiIso_map_totalisation (H : A₁ ⥤ A₂) [H.Additive]
    [∀ J : Type, PreservesColimitsOfShape (Discrete J) H]
    [((C ⋙ H.mapHomologicalComplex (up ℤ)) ⋙ totalisation Φ).PreservesMonomorphisms]
    [((C ⋙ H.mapHomologicalComplex (up ℤ)) ⋙
      T.mapHomologicalComplex (up ℤ)).PreservesMonomorphisms]
    (h : ∀ M, TotalisesToQuasiIso τ ((H.mapHomologicalComplex (up ℤ)).obj (C.obj M))) :
    TotalisesToQuasiIso τ ((H.mapHomologicalComplex (up ℤ)).obj ((totalisation C).obj K)) := by
  have := Functor.PreservesMonomorphisms.of_iso
    (Functor.isoWhiskerLeft (C ⋙ H.mapHomologicalComplex (up ℤ)) (totalisationSingleIso T)).symm
  exact TotalisesToQuasiIso.of_iso ((totalisationMapIso H C).app K)
    (totalisesToQuasiIso_totalisation hG τ (C ⋙ H.mapHomologicalComplex (up ℤ)) h K)

variable [∀ W : HomologicalComplex₂ (CochainComplex A₂ ℤ) (up ℤ) (up ℤ), W.HasTotal (up ℤ)]
  [∀ J : Type, HasColimitsOfShape (Discrete J) A₂]

omit [∀ J : Type, PreservesColimitsOfShape (Discrete J) Φ'] in
include hG in
/-- An augmentation at a totalisation of a totalised resolution. -/
theorem totalisesToQuasiIso_totalisation_totalisation (Γ : A₁ ⥤ CochainComplex A₂ ℤ)
    [Γ.Additive] [∀ J : Type, PreservesColimitsOfShape (Discrete J) Γ]
    [((C ⋙ totalisation Γ) ⋙ totalisation Φ).PreservesMonomorphisms]
    [((C ⋙ totalisation Γ) ⋙ T.mapHomologicalComplex (up ℤ)).PreservesMonomorphisms]
    (h : ∀ M, TotalisesToQuasiIso τ ((totalisation Γ).obj (C.obj M))) :
    TotalisesToQuasiIso τ ((totalisation Γ).obj ((totalisation C).obj K)) := by
  have := Functor.PreservesMonomorphisms.of_iso
    (Functor.isoWhiskerLeft (C ⋙ totalisation Γ) (totalisationSingleIso T)).symm
  exact TotalisesToQuasiIso.of_iso ((totalisationTotalisationIso C Γ).app K).symm
    (totalisesToQuasiIso_totalisation hG τ (C ⋙ totalisation Γ) h K)

omit [∀ J : Type, PreservesColimitsOfShape (Discrete J) Φ'] in
include hG in
/-- An augmentation at a bifunctor of a totalised resolution and a complex. -/
theorem totalisesToQuasiIso_mapBifunctor {A₁' : Type*} [Category* A₁'] [Abelian A₁']
    (F : A₁ ⥤ A₁' ⥤ A₂) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (J : Type) (Y : A₁'), PreservesColimitsOfShape (Discrete J) (F.flip.obj Y)]
    (L : CochainComplex A₁' ℤ)
    [((C ⋙ totalisation (F.bifunctorRows L)) ⋙ totalisation Φ).PreservesMonomorphisms]
    [((C ⋙ totalisation (F.bifunctorRows L)) ⋙
      T.mapHomologicalComplex (up ℤ)).PreservesMonomorphisms]
    (h : ∀ M, TotalisesToQuasiIso τ ((totalisation (F.bifunctorRows L)).obj (C.obj M))) :
    TotalisesToQuasiIso τ (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (totalFunctor A₂ (up ℤ) (up ℤ) (up ℤ))).obj ((totalisation C).obj K)).obj L) :=
  TotalisesToQuasiIso.of_iso ((F.mapBifunctorRowsIso L).app _).symm
    (totalisesToQuasiIso_totalisation_totalisation hG τ C K (F.bifunctorRows L) h)

omit [∀ W : HomologicalComplex₂ (CochainComplex A₂ ℤ) (up ℤ) (up ℤ), W.HasTotal (up ℤ)]
  [∀ J : Type, HasColimitsOfShape (Discrete J) A₂]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) T]
  [∀ K : HomologicalComplex₂ A₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ J : Type, HasColimitsOfShape (Discrete J) B]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) Φ] in
/-- A totalised augmentation that is a quasi-isomorphism is inverted on derived categories. -/
theorem TotalisesToQuasiIso.isIso_Q_map [HasDerivedCategory B] {E : CochainComplex A₂ ℤ}
    (h : TotalisesToQuasiIso τ E) :
    IsIso (DerivedCategory.Q.map ((totalAugmentation τ).app E)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (by
    have : QuasiIso ((totalisationMap τ).app E) := h
    exact inferInstanceAs (QuasiIso ((totalisationMap τ).app E ≫
      (totalisationSingleIso T).hom.app E)))

end Augmentation

omit [∀ K : HomologicalComplex₂ A₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ J : Type, HasColimitsOfShape (Discrete J) B]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) Φ] in
/-- **Totalisations keep monomorphisms of complexes** if the functor does. -/
theorem preservesMonomorphisms_totalisation_of_jointlyReflect
    (hG : JointlyReflectIsomorphisms G) (Ψ : A₂ ⥤ CochainComplex B ℤ) [Ψ.Additive]
    [Ψ.PreservesMonomorphisms] : (totalisation Ψ).PreservesMonomorphisms := by
  refine ⟨fun {M M'} f _ => @HomologicalComplex.mono_of_mono_f _ _ _ _ _ _ _ _ fun n => ?_⟩
  refine (hG.jointlyReflectMonomorphisms.mono_iff _).2 fun i => ?_
  let Ψ' := Ψ ⋙ (G i).mapHomologicalComplex (up ℤ)
  have := preservesMonomorphisms_comp_map (G := G) Ψ i
  have : HasFiniteLimits (ModuleCat.{v} R) := Abelian.hasFiniteLimits
  let e₀ := totalisationMapIso (G i) Ψ
  have e : Arrow.mk ((G i).map (((totalisation Ψ).map f).f n)) ≅
      Arrow.mk (((totalisation Ψ').map f).f n) :=
    Arrow.isoMk (HomologicalComplex.Hom.isoApp (e₀.symm.app M) n)
      (HomologicalComplex.Hom.isoApp (e₀.symm.app M') n)
      (HomologicalComplex.congr_hom (e₀.inv.naturality f) n).symm
  refine ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff e).2
    ((ModuleCat.mono_iff_injective _).2 (totalMap_injective _ (fun p q => ?_) n))
  exact (ModuleCat.mono_iff_injective _).1 (inferInstanceAs
    (Mono ((HomologicalComplex.eval _ (up ℤ) q).map (Ψ'.map (f.f p)))))

end KernelCalculus.HomologicalComplex₂

end
