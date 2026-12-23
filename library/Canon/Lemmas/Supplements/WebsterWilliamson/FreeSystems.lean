import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.ScaledSystem

/-!
# Weil systems of free modules

The free modules on the sections of a Weil system form a Weil system without torsion. The given
system is a quotient of it.

## Main result

* `Supplements.WebsterWilliamson.exists_epi_free`
-/

open CategoryTheory Limits Opposite WebsterWilliamson QuotientStack LisseEtale

noncomputable section

namespace Supplements.WebsterWilliamson

/-- The free modules on the elements of modules. -/
abbrev freeOn (R : Type) [CommRing R] : ModuleCat.{0} R ⥤ ModuleCat.{0} R :=
  forget _ ⋙ ModuleCat.free R

instance (R : Type) [CommRing R] : PreservesFilteredColimitsOfSize.{0, 0} (freeOn R) where
  preserves_filtered_colimits J _ _ :=
    have : PreservesColimitsOfSize.{0, 0} (ModuleCat.free.{0} R) :=
      (ModuleCat.adj R).leftAdjoint_preservesColimits
    inferInstanceAs (PreservesColimitsOfShape J (forget (ModuleCat.{0} R) ⋙ ModuleCat.free.{0} R))

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- Every Weil system is a quotient of the system of the free modules on its sections. -/
theorem exists_epi_free {c : ℕ} (hc : ∀ x : R, c • x = 0 → x = 0) (V : WeilSystem S F R) :
    ∃ (P : WeilSystem S F R) (p : P ⟶ V)
      (η : ∀ m, (V.obj.a.obj m).obj ⋙ freeOn R ⟶ (P.obj.a.obj m).obj), Epi p ∧ Mono (c • 𝟙 P) ∧
        (∀ m, (lisseEtaleTopology S F).W (η m)) ∧ ∀ {i j} (f : i ⟶ j), η i ≫ (P.obj.a.map f).hom =
          Functor.whiskerRight (V.obj.a.map f).hom (freeOn R) ≫ η j := by
  let M := (toSystem S F R).objPreimage V
  let e : (toSystem S F R).obj M ≅ V := (toSystem S F R).objObjPreimageIso V
  let G := M.obj ⋙ freeOn R
  let P := (presheafToSheaf (etaleTopology S F) _).obj G
  let π : G ⟶ M.obj := Functor.whiskerLeft M.obj (ModuleCat.adj R).counit
  have (U : (S.Chart F)ᵒᵖ) : Epi (π.app U) := (ModuleCat.epi_iff_surjective _).2 fun x ↦
    ⟨_, congr($((ModuleCat.adj R).right_triangle_components (M.obj.obj U)) x)⟩
  have : Epi π := NatTrans.epi_of_epi_app _
  have (U : (S.Chart F)ᵒᵖ) : Mono ((c • 𝟙 G : G ⟶ G).app U) := (ModuleCat.mono_iff_injective _).2
    ((injective_iff_map_eq_zero ((c • 𝟙 G : G ⟶ G).app U).hom).2
      fun (x : M.obj.obj U →₀ R) (hx : c • x = 0) ↦
        Finsupp.ext fun a ↦ hc _ (DFunLike.congr_fun hx a))
  have : Mono (c • 𝟙 G) := NatTrans.mono_of_mono_app _
  let p : P ⟶ M := (presheafToSheaf _ _).map π ≫ (sheafificationAdjunction _ _).counit.app M
  have hP : Mono (c • 𝟙 P) := by
    rw [← (presheafToSheaf _ _).map_id, ← Functor.map_nsmul]
    infer_instance
  refine ⟨(toSystem S F R).obj P, (toSystem S F R).map p ≫ e.hom,
    fun m ↦ Functor.whiskerRight (e.inv.hom.f.app m).hom (freeOn R) ≫
      Functor.whiskerLeft (charts S F m.unop).op (toSheafify _ G), inferInstance, ?_, fun m ↦ ?_,
        fun {i j} f ↦ ?_⟩
  · rw [← (toSystem S F R).map_id, ← Functor.map_nsmul]
    infer_instance
  · have : IsIso (e.inv.hom.f.app m) :=
      inferInstanceAs (IsIso ((forgetSystem S F R ⋙ (evaluation _ _).obj m).map e.inv))
    have : IsIso (e.inv.hom.f.app m).hom :=
      inferInstanceAs (IsIso ((sheafToPresheaf _ _).map (e.inv.hom.f.app m)))
    let i := ((charts S F m.unop).pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} R)
      (lisseEtaleTopology S F) (etaleTopology S F)).app G
    have : IsIso i.hom.hom := inferInstanceAs (IsIso ((sheafToPresheaf _ _).map i.hom))
    refine (MorphismProperty.cancel_left_of_respectsIso (lisseEtaleTopology S F).W _ _).2 ?_
    rw [← Functor.toSheafify_pullbackSheafificationCompatibility _ _ (lisseEtaleTopology S F)]
    exact (MorphismProperty.cancel_right_of_respectsIso (lisseEtaleTopology S F).W _ i.hom.hom).2
      (GrothendieckTopology.W_toSheafify _ _)
  · have h₁ : (V.obj.a.map f).hom ≫ (e.inv.hom.f.app j).hom =
        (e.inv.hom.f.app i).hom ≫ ((levelSystem M).map f).hom :=
      congr(($(e.inv.hom.f.naturality f)).hom)
    have h₂ : Functor.whiskerLeft (charts S F i.unop).op (toSheafify _ G) ≫
        ((levelSystem P).map f).hom = Functor.whiskerRight ((levelSystem M).map f).hom (freeOn R) ≫
          Functor.whiskerLeft (charts S F j.unop).op (toSheafify _ G) :=
      NatTrans.ext (funext fun q ↦ ((toSheafify _ G).naturality _).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
    refine (Functor.whiskerRight_comp _ _ _).symm.trans ((congrArg (Functor.whiskerRight · _)
      h₁.symm).trans (Functor.whiskerRight_comp _ _ _))

/-- The transition maps of the system of free modules are isomorphisms, if those of the given system
are. -/
theorem isIso_map_of_free {V P : WeilSystem S F R}
    {η : ∀ m, (V.obj.a.obj m).obj ⋙ freeOn R ⟶ (P.obj.a.obj m).obj}
    (hη : ∀ m, (lisseEtaleTopology S F).W (η m)) (hη' : ∀ {i j} (f : i ⟶ j),
      η i ≫ (P.obj.a.map f).hom = Functor.whiskerRight (V.obj.a.map f).hom (freeOn R) ≫ η j)
    {i j : ℕᵒᵖ} (f : i ⟶ j) (hf : IsIso (V.obj.a.map f)) : IsIso (P.obj.a.map f) := by
  have : IsIso (V.obj.a.map f).hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map (V.obj.a.map f)))
  refine ((lisseEtaleTopology S F).W_sheafToPresheaf_map_iff_isIso _).1
    ((lisseEtaleTopology S F).W.of_precomp (η i) (P.obj.a.map f).hom (hη i) ?_)
  rw [hη' f]
  exact (MorphismProperty.cancel_left_of_respectsIso (lisseEtaleTopology S F).W _ _).2 (hη j)

end Supplements.WebsterWilliamson
